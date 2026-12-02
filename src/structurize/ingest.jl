#=============================================================================
 ingest: IRCode -> MCFG  (phi -> block-arg + edge-operands)
=============================================================================#

const _NOLOC = (Int32(0), Int32(0), Int32(0))

# Per-statement debug location, captured at ingest into each `MStmt.codeloc`.
# On 1.12+ this is the `(line, inlined_at, ?)` triple from the `DebugInfoStream`.
# `getdebugidx` is being phased out upstream for location *resolution*
# (JuliaLang/julia#61979), but we copy the raw codeloc triples verbatim so the
# reconstructed IR keeps its inlining provenance — the replacement API
# (`source_location`/`prev_debuginfo`/`edge_debuginfo`) cannot express that.
# On 1.11 it is the single linetable index `stmts.line[pc]` stashed in slot 1
# (slots 2/3 unused), which `capture_debuginfo` uses to rebuild the SCI line map.
@static if VERSION >= v"1.12-"
    _codeloc(ir::IRCode, pc::Int) = CC.getdebugidx(ir.debuginfo, pc)::NTuple{3, Int32}
else
    _codeloc(ir::IRCode, pc::Int) = (Int32(ir.stmts.line[pc]), Int32(0), Int32(0))
end

"""
    ingest(ir::IRCode; exceptions=:error) -> MCFG

Convert dense `IRCode` into the explicit-edge mutable form. Leading phi nodes of
each block become block arguments; the values they carry per predecessor become
that predecessor edge's operands. Stable ids == original SSA positions. A block
ends at a statement that never returns (typed `Union{}`), and blocks unreachable
from the entry are dropped (see `prune_unreachable!`).

A live `EnterNode` throws `UnstructuredControlFlowError` unless `exceptions` is
`:structured`. Then it becomes an `MEnter` terminator, each `Expr(:leave, ...)` is
split into blocks of its own that pop one handler each (`split_leaves!`), and the
`pop_exception`s are moved to where their catch's handler runs. See
`structurize/exceptions.jl`.
"""
function ingest(ir::IRCode; exceptions::Symbol=:error)
    exceptions in (:error, :structured) ||
        throw(ArgumentError("exceptions must be :error or :structured, got :$exceptions"))
    di = @static VERSION >= v"1.12-" ? ir.debuginfo : ir.linetable
    nb = length(ir.cfg.blocks)
    blocks = [MBlock() for _ in 1:nb]
    types = Dict{Int, Any}()
    codelocs = Dict{Int, NTuple{3, Int32}}()

    # Per block: parallel to args, the phi's (pred_bb -> value) map. Transient,
    # consumed below to fill edge operands.
    phivals = [Dict{Int, Dict{Int, Any}}() for _ in 1:nb]  # arg_id -> (pred -> value)

    # Pass 1: split each block into args / body / terminator. Edges get empty
    # operand vectors here, filled in pass 2.
    for i in 1:nb
        bb = ir.cfg.blocks[i]
        mb = blocks[i]
        term_stmt = nothing
        last_loc = _NOLOC
        for si in first(bb.stmts):last(bb.stmts)
            stmt = ir.stmts.stmt[si]
            loc = _codeloc(ir, si)
            last_loc = loc
            if stmt isa Core.EnterNode
                # A terminator: falls through into the protected region, with an
                # implicit edge to the catch block (`_ingest_term`). Ingesting it
                # as a plain statement would silently drop the handler block.
                term_stmt = stmt
                mb.term_codeloc = loc
                mb.term_id = si
            elseif is_leave(stmt)
                # Keep only the pops of live handlers: an optimized-away enter
                # leaves a `nothing` argument. `split_leaves!` gives each pop a
                # block of its own.
                enters = Any[a for a in stmt.args
                             if a isa SSAValue && ir.stmts.stmt[a.id] isa Core.EnterNode]
                isempty(enters) && continue
                push!(mb.body, MStmt(si, Expr(:leave, enters...), ir.stmts.type[si], loc,
                                     ir.stmts.flag[si]))
            elseif stmt isa PhiNode
                push!(mb.args, si)
                types[si] = ir.stmts.type[si]
                codelocs[si] = loc
                ev = Dict{Int, Any}()
                for (k, edge) in enumerate(stmt.edges)
                    if isassigned(stmt.values, k)
                        ev[Int(edge)] = stmt.values[k]
                    end
                end
                phivals[i][si] = ev
            elseif stmt isa GotoNode || stmt isa GotoIfNot || stmt isa ReturnNode
                term_stmt = stmt
                mb.term_codeloc = loc
                mb.term_id = si
            else
                push!(mb.body, MStmt(si, stmt, ir.stmts.type[si], loc, ir.stmts.flag[si]))
                if ir.stmts.type[si] === Union{} && !never_returns_exempt(stmt)
                    # The rest of the block is dead. Optimized IR usually has an
                    # `unreachable` here, but union splitting a call whose every
                    # member throws branches on to a `Union{}` phi of the calls,
                    # which the lift would make a `Union{}` carry. End the block, as
                    # Compiler's `convert_to_ircode` does, so that dead successors
                    # are pruned with their phis. `prune_unreachable!` also drops
                    # the upsilons cut off here from their PhiCs.
                    term_stmt = ReturnNode()
                    mb.term_codeloc = loc
                    break
                end
            end
        end
        if term_stmt === nothing            # fallthrough block: goto-next, or
            mb.term_codeloc = last_loc      # unreachable dead-end if last (MReturn)
        end
        mb.term = _ingest_term(term_stmt, i, bb, nb, mb.term_id)
    end

    # Pass 2: fill each edge's operands from the target block's phi values.
    for i in 1:nb
        _fill_edge_operands!(blocks[i].term, i, blocks, phivals, types)
    end

    valid_worlds = @static VERSION >= v"1.12-" ? ir.valid_worlds : nothing
    m = MCFG(blocks, 1, types, codelocs,
             length(ir.stmts.stmt) + 1,
             copy(ir.argtypes), copy(ir.sptypes), di, valid_worlds, false)
    # Only a live try is rejected or lifted: unoptimized IR can hold dead ones.
    prune_unreachable!(m)
    k = findfirst(b -> b.term isa MEnter, m.blocks)
    if k !== nothing
        exceptions === :structured || throw(UnstructuredControlFlowError(
            "exception handling is not supported (EnterNode at statement $(m.blocks[k].term.id))"))
        m.has_eh = true
        hoist_pops_over_leaves!(m)
        split_leaves!(m)
        split_pops_across_catches!(m)
        sink_pops_below_leaves!(m)
        undef_bottom_values!(m)
    end
    return m
end

# Statements typed `Union{}` that do return: a `Union{}` PhiC or upsilon carries a
# variable that is undefined on that path, and `nothing` is a deleted statement.
never_returns_exempt(@nospecialize(stmt)) =
    stmt isa Core.PhiCNode || stmt isa Core.UpsilonNode || stmt === nothing

_term_edges(t::MGoto) = (t.edge,)
_term_edges(t::MCondBr) = (t.t, t.f)
_term_edges(t::MReturn) = ()
_term_edges(t::MEnter) = (t.body,)   # (its catch block is `catch_dest`, a block index)

"""Drop the blocks unreachable from the entry, which unoptimized IR can contain,
and renumber the rest in order. Normalization and the lift would otherwise count
the edges out of them as predecessors, and Compiler's `CFGReachability` leaves
their `irreducible` bits uninitialized. A phi operand for a dead predecessor
lives on that predecessor's edge, so it goes with the block. A `PhiCNode` names
its upsilons instead, so those no longer in the IR are dropped from it, as
Compiler's compaction does: those in dead blocks, and those after a statement that
never returns. A catch block is reachable through its enter."""
function prune_unreachable!(m::MCFG)
    live = falses(length(m.blocks))
    worklist = [m.entry]
    while !isempty(worklist)
        b = pop!(worklist)
        live[b] && continue
        live[b] = true
        append!(worklist, _term_targets(m.blocks[b].term))
    end
    if !all(live)
        newid = cumsum(live)
        keepat!(m.blocks, live)
        for b in m.blocks
            t = b.term
            for e in _term_edges(t)
                e.target = newid[e.target]
            end
            t isa MEnter && t.catch_dest != 0 && (t.catch_dest = newid[t.catch_dest])
        end
        m.entry = newid[m.entry]
    end
    upsilons = Set{Int}(s.id for b in m.blocks for s in b.body if s.stmt isa Core.UpsilonNode)
    isgone(@nospecialize(v)) = v isa SSAValue && !(v.id in upsilons)
    for b in m.blocks
        for (i, s) in enumerate(b.body)
            stmt = s.stmt
            stmt isa Core.PhiCNode && any(isgone, stmt.values) || continue
            b.body[i] = MStmt(s.id, Core.PhiCNode(filter(!isgone, stmt.values)), s.type,
                              s.codeloc, s.flag)
        end
    end
    return m
end

function _ingest_term(term_stmt, i::Int, bb, nb::Int, term_id::Int=0)
    if term_stmt isa Core.EnterNode
        # The protected region is the fallthrough block; `catch_dest` is a block
        # index in `IRCode` (0: scope-only enter, no handler).
        isdefined(term_stmt, :scope) &&
            return MEnter(term_id, MEdge(i + 1), term_stmt.catch_dest, term_stmt.scope)
        return MEnter(term_id, MEdge(i + 1), term_stmt.catch_dest)
    elseif term_stmt isa ReturnNode
        return isdefined(term_stmt, :val) ? MReturn(term_stmt.val, true) : MReturn()
    elseif term_stmt isa GotoNode
        return MGoto(MEdge(term_stmt.label))
    elseif term_stmt isa GotoIfNot
        false_dest = term_stmt.dest
        true_dest = length(bb.succs) == 1 ? only(bb.succs) :
                    first(s for s in bb.succs if s != false_dest)
        return MCondBr(term_stmt.cond, MEdge(true_dest), MEdge(false_dest))
    else
        # Fallthrough: no terminator. Goto next block, or unreachable if last.
        return i < nb ? MGoto(MEdge(i + 1)) : MReturn()
    end
end

# For each edge i->B, fill operands = [phivals[B][arg].get(i, Undef) for arg in B.args].
# A predecessor with no phi value (a dead/undef edge) carries Undef, becoming an
# unassigned phi slot at emit.
function _fill_edge_operands!(term::MTerm, i::Int, blocks, phivals, types)
    if term isa MGoto
        _fill_edge!(term.edge, i, blocks, phivals, types)
    elseif term isa MEnter
        # The protected region's entry can be a loop header with block args. The
        # exceptional edge carries none (handler inputs are PhiC/Upsilon).
        _fill_edge!(term.body, i, blocks, phivals, types)
    elseif term isa MCondBr
        _fill_edge!(term.t, i, blocks, phivals, types)
        _fill_edge!(term.f, i, blocks, phivals, types)
    end
end

function _fill_edge!(e::MEdge, src::Int, blocks, phivals, types)
    B = e.target
    1 <= B <= length(blocks) || return
    tgt = blocks[B]
    resize!(e.args, length(tgt.args))
    for (j, arg) in enumerate(tgt.args)
        ev = phivals[B][arg]
        e.args[j] = get(ev, src, Undef(get(types, arg, Any)))
    end
end

#=============================================================================
 capture_debuginfo: MCFG -> (debuginfo table, line_map)

 The SCI resolves a statement's source location from `line_map[ssa_idx]` (negative
 means a direct PC into the table, positive means an anchor to another id to
 follow) plus the table. Both are built from the `MBlock` codelocs, where each
 statement keeps its location at its own stable id.
=============================================================================#

@static if VERSION >= v"1.12-"
    function capture_debuginfo(m::MCFG)
        maxid = m.next_id - 1
        line = fill(Int32(0), max(maxid, 0) * 3)
        line_map = Dict{Int, Int}()
        setloc!(id, loc) = (off = 3 * (id - 1);
                            line[off + 1] = loc[1]; line[off + 2] = loc[2]; line[off + 3] = loc[3])
        for b in m.blocks
            for s in b.body
                setloc!(s.id, s.codeloc); line_map[s.id] = -s.id
            end
            for a in b.args
                setloc!(a, get(m.codelocs, a, _NOLOC)); line_map[a] = -a
            end
            # The terminator (e.g. a `GotoIfNot`) is not a body statement, but it
            # carries the source location for the lifted control-flow op (IfOp,
            # YieldOp, …). Anchor it at its own PC so the op resolves a location
            # even when the block has no body (e.g. `if arg`).
            if b.term_id != 0 && b.term_codeloc[1] != 0
                setloc!(b.term_id, b.term_codeloc); line_map[b.term_id] = -b.term_id
            end
        end
        di = CC.DebugInfoStream(line)
        if m.debuginfo isa CC.DebugInfoStream
            di.def = m.debuginfo.def
            di.linetable = m.debuginfo.linetable
            di.edges = copy(m.debuginfo.edges)
        end
        return di, line_map
    end
else
    function capture_debuginfo(m::MCFG)
        line_map = Dict{Int, Int}()
        for b in m.blocks
            for s in b.body
                li = Int(s.codeloc[1]); li != 0 && (line_map[s.id] = -li)
            end
            for a in b.args
                li = Int(get(m.codelocs, a, _NOLOC)[1]); li != 0 && (line_map[a] = -li)
            end
            if b.term_id != 0
                li = Int(b.term_codeloc[1]); li != 0 && (line_map[b.term_id] = -li)
            end
        end
        debuginfo_table = m.debuginfo isa Vector ? copy(m.debuginfo) : Core.LineInfoNode[]
        return debuginfo_table, line_map
    end
end

#=============================================================================
 Duplicate-edge split (run by `lift_mcfg` before the lift)
=============================================================================#

"""A trampoline block `Tr: goto target(args)`. Reached only by an explicit
`GotoNode`/`GotoIfNot`-dest edge, so it has a single predecessor."""
_new_trampoline(target::Int, args::Vector{Any}) =
    MBlock(Int[], MStmt[], MGoto(MEdge(target, args)), _NOLOC)

"""Split any `GotoIfNot` whose two edges target the same block: route the false
edge through a trampoline so the target has two distinct predecessor blocks (a
Julia phi can't list one predecessor twice). Returns the trampolines, each with the
block whose edge it splits."""
function split_duplicate_edges!(m::MCFG)
    trampolines = Pair{Int, Int}[]
    for id in 1:length(m.blocks)        # range fixed before trampolines are appended
        t = m.blocks[id].term
        t isa MCondBr || continue
        if t.t.target == t.f.target
            tr = add_block!(m, _new_trampoline(t.f.target, copy(t.f.args)))
            t.f.target = tr
            empty!(t.f.args)
            push!(trampolines, id => tr)
        end
    end
    return trampolines
end

