module

public meta import Lean.Meta.Sym.Simp

/-!
# `framecalc` Byte-Slice Attribute & Options (`FrameCalc.Std.BytesAttr`)

Declares the `@[fc_bytes]` `SymSimpExtension` (`FC.Bytes.fcBytesExt`) and the lightweight
`framecalc.*` trace classes and options in a zero-`LeanQbe`-dep module, so `BytesBase`,
`RecordBytesElab`, and generated `HdrRecord` specs do not export `FrameCalc.Tactic`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean

initialize registerTraceClass `framecalc
initialize registerTraceClass `framecalc.search (inherited := true)
initialize registerTraceClass `framecalc.match (inherited := true)
initialize registerTraceClass `framecalc.solver (inherited := true)
initialize registerTraceClass `framecalc.ctx (inherited := true)
initialize registerTraceClass `framecalc.repack (inherited := true)
initialize registerTraceClass `framecalc.check (inherited := true)
initialize registerTraceClass `framecalc.addr (inherited := true)

register_option framecalc.check : Bool := {
  defValue := false
  descr := "framecalc: type-check every proof at the kernel step that built it (gate G1)"
}

register_option framecalc.fastProp : Bool := {
  defValue := true
  descr := "use fast E-graph Nat/BitVec decision path before Grind solvers"
}

register_option framecalc.addr.prune : Bool := {
  defValue := true
  descr := "framecalc: prune address-disjoint candidates via CanonAddr and relevance components"
}

register_option framecalc.addr.pruneCheck : Bool := {
  defValue := false
  descr := "framecalc: debug check that pruned address candidates are never provable by solver"
}

register_option framecalc.addr.fullSolverFallback : Bool := {
  defValue := true
  descr := "framecalc: allow full solver (splits enabled) in .addr mode"
}

register_option framecalc.addr.boundedFirst : Bool := {
  defValue := false
  descr := "framecalc: try bounded addrGrindConfig before full solver in .addr mode"
}

register_option framecalc.canonAddr : Bool := {
  defValue := false
  descr :=
    "framecalc: use canonical Sym.Arith address focusing, ring certs, and wnf normalization"
}

register_option framecalc.normIdx : Bool := {
  defValue := false
  descr :=
    "framecalc: normalize new non-spatial u64/shift index hypotheses in C0Stepper"
}

register_option framecalc.foldPk : Bool := {
  defValue := true
  descr :=
    "framecalc: fold post-store pk chains into targets and pure postconditions at fsteps exit"
}

register_option framecalc.pruneDeadConts : Bool := {
  defValue := true
  descr :=
    "framecalc: prune dead join-continuation (`Cont`) decls and their guard hyps at fsteps exit"
}

register_option framecalc.rankHyps : Bool := {
  defValue := false
  descr :=
    "framecalc: pick strictly dominant spatial hypothesis by similarity on multi-hyp matches"
}

register_option framecalc.compactSteps : Bool := {
  defValue := true
  descr :=
    "framecalc: use compact fused store lemmas and single-hoist postconditions in C0Stepper"
}

register_option framecalc.bytesWord : Bool := {
  defValue := false
  descr :=
    "framecalc: decode/fold multi-byte LE/BE BytesWord loads and stores over raw bytes buffers"
}

end FC

namespace FC.Bytes

open Lean Meta

/-- `Sym.Simp` theorem set for record-to-bytes slice and update rewrites in `bytesSlice`. -/
initialize fcBytesExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `fc_bytes
    "Sym.Simp theorem set for record-to-bytes slice and update rewrites in `FC.Bytes.bytesSlice`"

end FC.Bytes
