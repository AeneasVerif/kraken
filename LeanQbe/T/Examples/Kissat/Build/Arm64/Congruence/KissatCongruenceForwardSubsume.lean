module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

/-!
# Isolated Heavy Function Cert `Congruence.kissat_congruence_forward_subsume` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

private meta instance : Lean.ToExpr ArmBrCond where
  toTypeExpr := Lean.mkConst ``ArmBrCond
  toExpr
    | .cond c => Lean.mkApp (Lean.mkConst ``ArmBrCond.cond) (Lean.toExpr c)
    | .cbz w r => Lean.mkApp2 (Lean.mkConst ``ArmBrCond.cbz) (Lean.toExpr w) (Lean.toExpr r)
    | .cbnz w r => Lean.mkApp2 (Lean.mkConst ``ArmBrCond.cbnz) (Lean.toExpr w) (Lean.toExpr r)
    | .tbz w r b =>
      Lean.mkApp3 (Lean.mkConst ``ArmBrCond.tbz) (Lean.toExpr w) (Lean.toExpr r) (Lean.toExpr b)
    | .tbnz w r b =>
      Lean.mkApp3 (Lean.mkConst ``ArmBrCond.tbnz) (Lean.toExpr w) (Lean.toExpr r) (Lean.toExpr b)

set_option maxRecDepth 2048 in
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Congruence.inl.flat.f28
  (hints := Oracle.Arm64.Congruence.hint_kissat_congruence_forward_subsume)
  (ext := Oracle.Arm64.Congruence.ext_kissat_congruence_forward_subsume) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume
