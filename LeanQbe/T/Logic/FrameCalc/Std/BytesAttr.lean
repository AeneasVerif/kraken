module

public meta import Lean.Meta.Sym.Simp

/-!
# `framecalc` Byte-Slice Attribute & Options (`FrameCalc.Std.BytesAttr`)

Declares the `@[fc_bytes]` `SymSimpExtension` (`FC.Bytes.fcBytesExt`) and the lightweight
`framecalc.*` trace classes and options in a zero-`LeanQbe`-dep module, so `BytesBase`,
`RecordBytesElab`, and generated `HdrRecord` specs do not export `FrameCalc.Tactic`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC

open Lean

@[noinline] private def regBoolOpt (name : Name) (defValue : Bool) (descr : String) :
    IO (Lean.Option Bool) :=
  Lean.Option.register name { defValue, descr }

initialize do
  registerTraceClass `framecalc
  registerTraceClass `framecalc.search (inherited := true)
  registerTraceClass `framecalc.match (inherited := true)
  registerTraceClass `framecalc.solver (inherited := true)
  registerTraceClass `framecalc.ctx (inherited := true)
  registerTraceClass `framecalc.repack (inherited := true)
  registerTraceClass `framecalc.check (inherited := true)
  registerTraceClass `framecalc.addr (inherited := true)

end FC

end

public meta section

namespace FC

open Lean

initialize framecalc.check : Lean.Option Bool ←
  regBoolOpt `framecalc.check false
    "framecalc: type-check every proof at the kernel step that built it (gate G1)"

initialize framecalc.fastProp : Lean.Option Bool ←
  regBoolOpt `framecalc.fastProp true
    "use fast E-graph Nat/BitVec decision path before Grind solvers"

initialize framecalc.addr.prune : Lean.Option Bool ←
  regBoolOpt `framecalc.addr.prune true
    "framecalc: prune address-disjoint candidates via CanonAddr and relevance components"

initialize framecalc.addr.pruneCheck : Lean.Option Bool ←
  regBoolOpt `framecalc.addr.pruneCheck false
    "framecalc: debug check that pruned address candidates are never provable by solver"

initialize framecalc.addr.fullSolverFallback : Lean.Option Bool ←
  regBoolOpt `framecalc.addr.fullSolverFallback true
    "framecalc: allow full solver (splits enabled) in .addr mode"

initialize framecalc.addr.boundedFirst : Lean.Option Bool ←
  regBoolOpt `framecalc.addr.boundedFirst false
    "framecalc: try bounded addrGrindConfig before full solver in .addr mode"

initialize framecalc.canonAddr : Lean.Option Bool ←
  regBoolOpt `framecalc.canonAddr false
    "framecalc: use canonical Sym.Arith address focusing, ring certs, and wnf normalization"

initialize framecalc.normIdx : Lean.Option Bool ←
  regBoolOpt `framecalc.normIdx false
    "framecalc: normalize new non-spatial u64/shift index hypotheses in C0Stepper"

initialize framecalc.foldPk : Lean.Option Bool ←
  regBoolOpt `framecalc.foldPk true
    "framecalc: fold post-store pk chains into targets and pure postconditions at fsteps exit"

initialize framecalc.pruneDeadConts : Lean.Option Bool ←
  regBoolOpt `framecalc.pruneDeadConts true
    "framecalc: prune dead join-continuation (`Cont`) decls and their guard hyps at fsteps exit"

initialize framecalc.rankHyps : Lean.Option Bool ←
  regBoolOpt `framecalc.rankHyps false
    "framecalc: pick strictly dominant spatial hypothesis by similarity on multi-hyp matches"

initialize framecalc.compactSteps : Lean.Option Bool ←
  regBoolOpt `framecalc.compactSteps true
    "framecalc: use compact fused store lemmas and single-hoist postconditions in C0Stepper"

initialize framecalc.bytesWord : Lean.Option Bool ←
  regBoolOpt `framecalc.bytesWord false
    "framecalc: decode/fold multi-byte LE/BE BytesWord loads and stores over raw bytes buffers"

end FC

namespace FC.Bytes

open Lean Meta

/-- `Sym.Simp` theorem set for record-to-bytes slice and update rewrites in `bytesSlice`. -/
initialize fcBytesExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `fc_bytes
    "Sym.Simp theorem set for record-to-bytes slice and update rewrites in `FC.Bytes.bytesSlice`"

end FC.Bytes

end
