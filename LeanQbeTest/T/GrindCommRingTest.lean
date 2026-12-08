/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.CommRing.Proc
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.GrindCheckers.CommRing.Proc
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verified C0 `CommRing` Direct Normalizer & Ideal Checker Test Suite (`GrindCommRingTest`)

Exercises and audits BOTH Profile A (`BitVec 64` native wrapping `u64`, zero BigNum) and Profile B
(general `[Lean.Grind.CommRing α]` / `Int` + `LcnfC0BigNum` arbitrary-precision fallback) across:
1. Module WF, acyclicity, `0` externs/exits, `fiSupported`, `FastInterp.compile`, & `Pack64`.
2. **Mode 0 (`RING_EQ` direct verified C0 polynomial normalizer)**:
   - `RingProd_{BV64,Int}` (`4v, 8v, 12v`)
   - `RingPow_BV64` (`6v_d4`, `8v_d4` — crossing `grind`'s 150× Kronecker cliff)
   - `Geo_CommRing` (`6v_d4`, `8v_d4` — crossing `grind`'s `>45,000 ms` Kronecker timeout cliff!)
   - Multi-limb `LcnfC0BigNum` (`> 2^150` coefficients) & `2^64` char separation.
3. **Mode 1 (`IDEAL_EQ` opaque-certificate Nullstellensatz & `Stepwise` Gröbner chains)**:
   - `RingIdeal_BV64` (`m = 4, 10, 20, 40, 80` — where `grind` builds `927,380` DAG nodes!)
   - `RingIdeal_Int` (`m = 10, 20` nonlinear chains + `2^90` BigNum cofactor) & spoof rejection.
4. **Mode 2 (`IDEAL_UNSAT` Nullstellensatz refutation)** on Profile A & Profile B + rejection.
5. End-to-end `<= std3` theorem instantiations & `#print axioms` audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindCommRingTest

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.CommRing

/-! ## 1. Structural, Lowering, & `Pack64` Compilation Checks -/

#guard crpBv64Module.fns.length == 22
#guard crpBv64Module.externs.isEmpty
#guard crpBv64Module.exits.isEmpty
#guard crpBv64Module.checkAcyclic == true
#guard crpBv64Module.fiSupported == true
#guard (FastInterp.compile crpBv64Module).isOk == true

#guard crpIntModule.fns.length == 35
#guard crpIntModule.externs.isEmpty
#guard crpIntModule.exits.isEmpty
#guard crpIntModule.checkAcyclic == true
#guard crpIntModule.fiSupported == true
#guard (FastInterp.compile crpIntModule).isOk == true

/-- Batch-execute Profile A cases sharing a single compiled `PackedProg` (`Pack64`). -/
def runBatchBv64 (cap : Nat) (cases : List (ByteArray × ByteArray × UInt64)) : Bool :=
  match hc : FastInterp.compile crpBv64Module with
  | .error _ => false
  | .ok P =>
    let V := crpBv64_verified6 cap hc
    let pp := V.pack64
    checkPacked P pp &&
      cases.all fun (prob, cert, expected) =>
        if hdom : crpDom cap #[prob.data.toList, cert.data.toList] = true then
          if hFit : prob.size + cert.size + cap < USize.size then
            runFastInterpPackedRc V pp prob cert cap ⟨rfl, hdom⟩ hFit == expected
          else false
        else false

/-- Batch-execute Profile B cases sharing a single compiled `PackedProg` (`Pack64`+`LimbKernel`). -/
def runBatchInt (cap : Nat) (cases : List (ByteArray × ByteArray × UInt64)) : Bool :=
  match hc : FastInterp.compile crpIntModule with
  | .error _ => false
  | .ok P =>
    let V := crpInt_verified6 cap hc
    let pp := V.pack64
    checkPacked P pp &&
      cases.all fun (prob, cert, expected) =>
        if hdom : crpDom cap #[prob.data.toList, cert.data.toList] = true then
          if hFit : prob.size + cert.size + cap < USize.size then
            runFastInterpPackedRc V pp prob cert cap ⟨rfl, hdom⟩ hFit == expected
          else false
        else false

/-! ## 2. Scaling Problem & Certificate Generators -/

private def sumExprAux : Nat → List CommRing.Expr → CommRing.Expr
  | _, [] => .num 0
  | _, [e] => e
  | 0, h :: t => t.foldl .add h
  | fuel + 1, es =>
    let mid := es.length / 2
    .add (sumExprAux fuel (es.take mid)) (sumExprAux fuel (es.drop mid))

private def sumExpr (es : List CommRing.Expr) : CommRing.Expr :=
  sumExprAux es.length es

/-- `RingProd_v`: `(∑_{i=0}^{v-1} x_i) * (∑_{i=0}^{v-1} (i+2)*x_i) = expanded`. -/
private def mkRingProd (v : Nat) (perturb : Int := 0) : ByteArray :=
  let lhs1 := sumExpr ((List.range v).map fun i => .var i)
  let lhs2 := sumExpr ((List.range v).map fun i => .mul (.num (Int.ofNat (i + 2))) (.var i))
  let pairs := (List.range v).flatMap fun i =>
    (List.range v).map fun j =>
      .mul (.num (Int.ofNat (j + 2))) (.mul (.var i) (.var j))
  let rhs := if perturb == 0 then sumExpr pairs else .add (sumExpr pairs) (.num perturb)
  encodeProbEq (.mul lhs1 lhs2) rhs

/-- `RingPow_v_d4`: `(x_0 + ... + x_{v-1})^4 = ((lo + hi)^2)^2`. -/
private def mkRingPowD4 (v : Nat) (perturb : Int := 0) : ByteArray :=
  let half := v / 2
  let lo := sumExpr ((List.range half).map .var)
  let hi := sumExpr ((List.range (v - half)).map fun k => .var (half + k))
  let all := sumExpr ((List.range v).map .var)
  let sq := CommRing.Expr.add (.add (.pow lo 2) (.mul (.num 2) (.mul lo hi))) (.pow hi 2)
  let rhs0 := CommRing.Expr.mul sq sq
  let rhs := if perturb == 0 then rhs0 else .add rhs0 (.num perturb)
  encodeProbEq (.pow all 4) rhs

/-- `Geo_CommRing_v_d4` (`(A - B)(A^3 + A^2 B + A B^2 + B^3) = A^4 - B^4` over `v` vars). -/
private def mkGeoD4 (v : Nat) (perturb : Int := 0) : ByteArray :=
  let half := v / 2
  let a := sumExpr ((List.range half).map .var)
  let b := sumExpr ((List.range (v - half)).map fun k => .var (half + k))
  let cyc := sumExpr [
    .pow a 3, .mul (.pow a 2) b, .mul a (.pow b 2), .pow b 3]
  let lhs := CommRing.Expr.mul (.sub a b) cyc
  let rhs0 := CommRing.Expr.sub (.pow a 4) (.pow b 4)
  let rhs := if perturb == 0 then rhs0 else .add rhs0 (.num perturb)
  encodeProbEq lhs rhs

/-- `RingIdeal_m`: nonlinear telescoping chain `x_i - x_{i+1} - (i+1)*x_m^2 = 0` (`i = 0..m-1`)
proving `x_0 - x_m = (∑_{i=0}^{m-1} (i+1)) * x_m^2` via `Stepwise` certificate. -/
private def mkRingIdeal (m : Nat) (perturb : Int := 0) : ByteArray × ByteArray :=
  let xm2 := CommRing.Expr.pow (.var m) 2
  let hyps := (Array.range m).map fun i =>
    CommRing.Expr.sub (.sub (.var i) (.var (i + 1))) (.mul (.num (Int.ofNat (i + 1))) xm2)
  let tot : Int := Int.ofNat (m * (m + 1) / 2) + perturb
  let goalLhs := CommRing.Expr.sub (.var 0) (.var m)
  let goalRhs := CommRing.Expr.mul (.num tot) xm2
  -- Build a `Stepwise` chain: step 0 = hyp 0; step k = step (k-1) + hyp k (`k = 1..m-2`),
  -- final = step (m-2) + hyp (m-1) (or hyp 0 when m = 1).
  let steps : Array CertExpr :=
    if m ≤ 1 then #[]
    else
      (Array.range (m - 1)).map fun k =>
        if k == 0 then .hyp 0 else .add (.step (k - 1)) (.hyp k)
  let final : CertExpr :=
    if m == 0 then .expr (.num 0)
    else if m == 1 then .hyp 0
    else .add (.step (m - 2)) (.hyp (m - 1))
  (encodeProbIdealEq hyps goalLhs goalRhs, encodeCertSteps steps final)

/-! ## 3. Mode 0 (`RING_EQ`), Mode 1 (`IDEAL_EQ`), & Mode 2 (`IDEAL_UNSAT`) Stress Suite -/

-- Arbitrary-precision multi-limb `LcnfC0BigNum` (`> 2^150` 3-limb coefficients!)
private def bigSquareProb (perturb : Int := 0) : ByteArray :=
  let c80 : Int := (2 : Int) ^ 80
  let c75 : Int := (2 : Int) ^ 75
  let lhs := CommRing.Expr.pow (.add (.mul (.num c80) (.var 0)) (.mul (.num c75) (.var 1))) 2
  let rhs0 := sumExpr [
    .mul (.num ((2 : Int) ^ 160)) (.pow (.var 0) 2),
    .mul (.num ((2 : Int) ^ 156)) (.mul (.var 0) (.var 1)),
    .mul (.num ((2 : Int) ^ 150)) (.pow (.var 1) 2)]
  encodeProbEq lhs (if perturb == 0 then rhs0 else .add rhs0 (.num perturb))

-- Characteristic separation: `2^64 * x_0 = 0` holds in `BitVec 64` (char `2^64`), fails in `Int`!
private def char2Pow64Prob : ByteArray :=
  encodeProbEq (.mul (.num ((2 : Int) ^ 64)) (.var 0)) (.num 0)

-- Profile A (`BitVec 64`): `RingProd` (4v,8v,12v), `RingPow` (6v_d4, 8v_d4), `Geo` (6v_d4, 8v_d4),
-- `RingIdeal_BV64` (m = 4, 10, 20, 40, 80), Mode 2 `IDEAL_UNSAT`, char `2^64`, & spoof rejections!
#guard
  let e := ByteArray.empty
  let (ip4, ic4) := mkRingIdeal 4
  let (ip10, ic10) := mkRingIdeal 10
  let (ip20, ic20) := mkRingIdeal 20
  let (ip40, ic40) := mkRingIdeal 40
  let (ip80, ic80) := mkRingIdeal 80
  let (ipBad, icBad) := mkRingIdeal 40 1
  let spoofP := encodeProbIdealEq #[.sub (.var 0) (.var 1)] (.var 0) (.var 2)
  let spoofC := encodeCertSteps #[] (.expr (.sub (.var 0) (.var 2)))
  let unsatP := encodeProbIdealUnsat #[.sub (.mul (.var 0) (.var 1)) (.num 1), .var 0]
  let unsatC := encodeCertSteps #[] (.sub (.mul (.expr (.var 1)) (.hyp 1)) (.hyp 0))
  let unsatBad := encodeCertSteps #[] (.hyp 1)
  runBatchBv64 1572864 [
    (mkRingProd 4, e, 1), (mkRingProd 8, e, 1), (mkRingProd 12, e, 1), (mkRingProd 8 1, e, 0),
    (mkRingPowD4 6, e, 1), (mkRingPowD4 8, e, 1), (mkRingPowD4 8 1, e, 0),
    (mkGeoD4 6, e, 1), (mkGeoD4 8, e, 1), (mkGeoD4 8 1, e, 0),
    (char2Pow64Prob, e, 1),
    (ip4, ic4, 1), (ip10, ic10, 1), (ip20, ic20, 1), (ip40, ic40, 1), (ip80, ic80, 1),
    (ipBad, icBad, 0), (spoofP, spoofC, 0),
    (unsatP, unsatC, 1), (unsatP, unsatBad, 0)
  ]

-- Profile B (`[CommRing α]` / `Int` + `LcnfC0BigNum`): `RingProd` (4v,8v,12v), `Geo` (6v_d4,
-- 8v_d4 Kronecker cliff!), 3-limb `> 2^150` BigNum square, char `2^64` rejection, `RingIdeal_Int`
-- (m = 10, 20 + `2^90` BigNum cofactor), Mode 2 `IDEAL_UNSAT`, & spoof rejections!
#guard
  let e := ByteArray.empty
  let (ip10, ic10) := mkRingIdeal 10
  let (ip20, ic20) := mkRingIdeal 20
  let (ipBad, icBad) := mkRingIdeal 20 1
  let spoofP := encodeProbIdealEq #[.sub (.var 0) (.var 1)] (.var 0) (.var 2)
  let spoofC := encodeCertSteps #[] (.expr (.sub (.var 0) (.var 2)))
  let k90 : Int := (2 : Int) ^ 90
  let bnP := encodeProbIdealEq #[.sub (.var 0) (.mul (.num 3) (.var 1))]
    (.mul (.num k90) (.var 0)) (.mul (.num (3 * k90)) (.var 1))
  let bnC := encodeCertSteps #[] (.mul (.expr (.num k90)) (.hyp 0))
  let unsatP := encodeProbIdealUnsat #[.sub (.mul (.num 2) (.var 0)) (.num 1),
    .sub (.var 0) (.num 1)]
  let unsatC := encodeCertSteps #[] (.sub (.mul (.expr (.num 2)) (.hyp 1)) (.hyp 0))
  let unsatBad := encodeCertSteps #[] (.sub (.hyp 1) (.hyp 1))
  runBatchInt 524288 [
    (mkRingProd 4, e, 1), (mkRingProd 8, e, 1), (mkRingProd 12, e, 1), (mkRingProd 12 (-1), e, 0),
    (mkGeoD4 6, e, 1), (mkGeoD4 8, e, 1), (mkGeoD4 8 1, e, 0),
    (bigSquareProb 0, e, 1), (bigSquareProb 1, e, 0),
    (char2Pow64Prob, e, 0),
    (ip10, ic10, 1), (ip20, ic20, 1), (ipBad, icBad, 0), (spoofP, spoofC, 0),
    (bnP, bnC, 1),
    (unsatP, unsatC, 1), (unsatP, unsatBad, 0)
  ]

/-! ## 5. End-to-End `<= std3` Soundness Bridge Instantiations & Axiom Audit -/

/-- Pure-Lean `FastInterp` (`Pack64` + `LimbKernel`) end-to-end polymorphic `[CommRing α]` Mode 0
bridge (`<= std3`, `0` custom axioms): any `probBA` accepted by `runFastInterpPackedRc` satisfies
`denoteLhsK = denoteRhsK` across ALL `[CommRing α]`. -/
theorem crpInt_fastinterp_eq_sound {P : Prog}
    (hc : FastInterp.compile crpIntModule = .ok P)
    (probBA certBA : ByteArray) (cap : Nat)
    (hdom : crpDom cap #[probBA.data.toList, certBA.data.toList] = true)
    (hFit : probBA.size + certBA.size + cap < USize.size)
    (hrc : (let V := crpInt_verified6 cap hc
            runFastInterpPackedRc V V.pack64 probBA certBA cap ⟨rfl, hdom⟩ hFit) = 1)
    (hmode : probModeK (SizedBytes.ofByteArray probBA).toNat = 0)
    {α : Type} [CommRing α] (ctx : Context α) :
    denoteLhsK ctx (SizedBytes.ofByteArray probBA).toNat =
      denoteRhsK ctx (SizedBytes.ofByteArray probBA).toNat := by
  let V := crpInt_verified6 cap hc
  obtain ⟨_, _, _, _, out, _, hpost⟩ :=
    runFastInterpPackedRc_post V V.pack64 probBA certBA cap ⟨rfl, hdom⟩ hFit
  have hrcBV : (runFastInterpPackedRc V V.pack64 probBA certBA cap ⟨rfl, hdom⟩ hFit).toBitVec =
      1#64 := by rw [hrc]; rfl
  rw [hrcBV] at hpost
  have hpostS : (crpIntProc cap).post
      (sizedInputs #[SizedBytes.ofByteArray probBA, SizedBytes.ofByteArray certBA])
      ⟨1#64, #[out]⟩ := by
    simpa only [crpIntProc, sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
      SizedBytes.toList_ofByteArray] using hpost
  exact crp_eq_sound hpostS hmode ctx

/-- Pure-Lean `FastInterp` (`Pack64`) end-to-end `BitVec 64` Mode 1 ideal bridge (`<= std3`). -/
theorem crpBv64_fastinterp_ideal_sound {P : Prog}
    (hc : FastInterp.compile crpBv64Module = .ok P)
    (probBA certBA : ByteArray) (cap : Nat)
    (hdom : crpDom cap #[probBA.data.toList, certBA.data.toList] = true)
    (hFit : probBA.size + certBA.size + cap < USize.size)
    (hrc : (let V := crpBv64_verified6 cap hc
            runFastInterpPackedRc V V.pack64 probBA certBA cap ⟨rfl, hdom⟩ hFit) = 1)
    (hmode : probModeK (SizedBytes.ofByteArray probBA).toNat = 1)
    (ctx : Context (BitVec 64))
    (hhyps : denoteHypsK ctx (probNExprsK (SizedBytes.ofByteArray probBA).toNat - 2)
      (SizedBytes.ofByteArray probBA).toNat) :
    denoteGoalLhsK ctx (probNExprsK (SizedBytes.ofByteArray probBA).toNat - 2)
        (SizedBytes.ofByteArray probBA).toNat =
      denoteGoalRhsK ctx (probNExprsK (SizedBytes.ofByteArray probBA).toNat - 2)
        (SizedBytes.ofByteArray probBA).toNat := by
  let V := crpBv64_verified6 cap hc
  obtain ⟨_, _, _, _, out, _, hpost⟩ :=
    runFastInterpPackedRc_post V V.pack64 probBA certBA cap ⟨rfl, hdom⟩ hFit
  have hrcBV : (runFastInterpPackedRc V V.pack64 probBA certBA cap ⟨rfl, hdom⟩ hFit).toBitVec =
      1#64 := by rw [hrc]; rfl
  rw [hrcBV] at hpost
  have hpostS : (crpBv64Proc cap).post
      (sizedInputs #[SizedBytes.ofByteArray probBA, SizedBytes.ofByteArray certBA])
      ⟨1#64, #[out]⟩ := by
    simpa only [crpBv64Proc, sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
      SizedBytes.toList_ofByteArray] using hpost
  exact crp_bv64_ideal_sound hpostS hmode ctx hhyps

#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crpBv64_moduleOk
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crpInt_moduleOk
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crpBv64_callSpec
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crpInt_callSpec
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crp_bv64_eq_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crp_bv64_ideal_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crp_bv64_unsat_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crp_eq_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crp_ideal_eq_sound
#assert_std3 LeanQbe.T.Examples.GrindCheckers.CommRing.crp_ideal_unsat_sound

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbeTest.T.GrindCommRingTest.crpInt_fastinterp_eq_sound,
  ``LeanQbeTest.T.GrindCommRingTest.crpBv64_fastinterp_ideal_sound]
end LeanQbeTest.T.GrindCommRingTest
