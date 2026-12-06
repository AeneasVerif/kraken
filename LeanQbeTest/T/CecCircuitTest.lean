/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Native.CecCircuit
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.NvKit.InterpPin
meta import Lean
meta import LeanQbe.T.Examples.Native.CecCircuit
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.ExecConfig

/-!
# End-to-End Tests & Audits for In-Lean Combinational Circuit Bridge (`CecCircuitTest`)

Exercises `LeanQbe.T.Examples.Native.CecCircuit`:
1. Pure-Lean `#guard` checks over `BoolExpr`, `CombCircuit`, `BvExpr` (up to 4-bit adders,
   ALUs, barrel shifts, comparisons, extract/concat, and 4×4 multipliers), and `ElabNetlist`.
2. Live `556`-function `.interp` (`cecInterpRealization` + `interpFlatCallBA`) proofs lifting
   verified `20#64` / `10#64` observations to `BitVec` / `evalNetlistOut` theorems (`<= 4 GiB`):
   - 4-bit ripple-carry vs Kogge-Stone CLA adder (`∀ ρ, evalBv ripple4 ρ = evalBv cla4 ρ`)
   - 4-bit mux / ALU identity (two's complement subtraction & De Morgan AND)
   - 4×4 combinational multiplier equivalence (`bvMul` shift-add vs `bvMulArray` 3:2 CSA array)
   - Combinational `ElabNetlist` gate-level equivalence (`evalNetlistOut`)
   - Buggy 3-bit adder non-equivalence counterexample
     (`10#64 → ∃ ρ, good.evalBv ρ ≠ buggy.evalBv ρ`)
3. Strict `#assert_std3`, `#print axioms`, and `run_meta Std3Guard` audits (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecCircuitTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Native.CecCircuit

/-! ## 1. Pure-Lean `CombCircuit` & `BvExpr` Fixtures + `#guard` Semantics & Lowering -/

private def dmExpr0 : BoolExpr :=
  .ite (.input 0) (.and (.input 1) (.input 2)) (.not (.or (.not (.input 1)) (.not (.input 2))))
private def dmExpr1 : BoolExpr := .and (.input 1) (.input 2)
private def dmCirc0 : CombCircuit := dmExpr0.toCombCircuit
private def dmCirc1 : CombCircuit := dmExpr1.toCombCircuit

private def bvIn2A : BvExpr 2 := bvInput 0 2
private def bvIn2B : BvExpr 2 := bvInput 2 2
private def aluSel2 : CombCircuit := CombCircuit.input 4
private def alu2Gold : BvExpr 2 := bvMux aluSel2 (bvSub bvIn2A bvIn2B) (bvAnd bvIn2A bvIn2B)
private def alu2Alt : BvExpr 2 :=
  bvMux aluSel2
    (bvAdd bvIn2A (bvAdd (bvNot bvIn2B) (bvConst 1#2)))
    (bvNot (bvOr (bvNot bvIn2A) (bvNot bvIn2B)))
private def mul2ShiftAdd : BvExpr 2 := bvMul bvIn2A bvIn2B
private def mul2Array : BvExpr 2 := bvMulArray bvIn2A bvIn2B

private def bvIn3A : BvExpr 3 := bvInput 0 3
private def bvIn3B : BvExpr 3 := bvInput 3 3
private def adder3Ripple : BvExpr 3 := bvAddRipple bvIn3A bvIn3B
private def adder3Cla : BvExpr 3 := bvAddCla bvIn3A bvIn3B
private def adder3Buggy : BvExpr 3 := bvAddCla bvIn3A (bvAnd bvIn3B (bvConst 0x6#3))
private def adder3BuggyHints : List UInt8 := encodeCecHints [.cexPi #[0x09]]

private def bvIn4A : BvExpr 4 := bvInput 0 4
private def bvIn4B : BvExpr 4 := bvInput 4 4
private def aluSel4 : CombCircuit := CombCircuit.input 8
private def adder4Ripple : BvExpr 4 := bvAddRipple bvIn4A bvIn4B
private def adder4Cla : BvExpr 4 := bvAddCla bvIn4A bvIn4B
private def alu4Gold : BvExpr 4 := bvMux aluSel4 (bvSub bvIn4A bvIn4B) (bvAnd bvIn4A bvIn4B)
private def alu4Alt : BvExpr 4 :=
  bvMux aluSel4
    (bvAdd bvIn4A (bvAdd (bvNot bvIn4B) (bvConst 1#4)))
    (bvNot (bvOr (bvNot bvIn4A) (bvNot bvIn4B)))
private def mul4ShiftAdd : BvExpr 4 := bvMul bvIn4A bvIn4B
private def mul4Array : BvExpr 4 := bvMulArray bvIn4A bvIn4B
private def shiftDemoL : BvExpr 4 := bvShl bvIn4A bvIn4B
private def shiftDemoR : BvExpr 4 := bvShr bvIn4A bvIn4B
private def eqDemo : CombCircuit := bvEq bvIn4A bvIn4B
private def ultDemo : CombCircuit := bvUlt bvIn4A bvIn4B
private def extConcatDemo : BvExpr 4 := bvConcat (bvExtract 0 2 bvIn4B) (bvExtract 1 2 bvIn4A)

private def rhoPair {w : Nat} (a b : BitVec w) : Nat → Bool := fun k =>
  if k < w then a.getLsbD k else b.getLsbD (k - w)

private def rhoWithSel2 (sel : Bool) (a b : BitVec 2) : Nat → Bool := fun k =>
  if k == 4 then sel else rhoPair a b k

private def unitSanityBool : Bool :=
  let inputs3 : List (Nat → Bool) :=
    [fun k => k == 0, fun k => k == 1 || k == 2, fun k => k == 1]
  let okDm := inputs3.all fun ρ =>
    dmExpr0.eval ρ == dmCirc0.eval ρ && dmCirc0.eval ρ == dmCirc1.eval ρ
  let vecs2 : List (BitVec 2 × BitVec 2) := [(0#2, 1#2), (2#2, 3#2), (3#2, 2#2), (1#2, 1#2)]
  let okBv2 := vecs2.all fun (a, b) =>
    let ρ := rhoPair a b
    let ρT := rhoWithSel2 true a b
    let ρF := rhoWithSel2 false a b
    alu2Gold.evalBv ρT == a - b && alu2Alt.evalBv ρT == a - b &&
    alu2Gold.evalBv ρF == (a &&& b) && alu2Alt.evalBv ρF == (a &&& b) &&
    mul2ShiftAdd.evalBv ρ == a * b && mul2Array.evalBv ρ == a * b
  let vecs3 : List (BitVec 3 × BitVec 3) := [(0#3, 5#3), (3#3, 6#3), (7#3, 7#3), (1#3, 1#3)]
  let okBv3 := vecs3.all fun (a, b) =>
    adder3Ripple.evalBv (rhoPair a b) == a + b && adder3Cla.evalBv (rhoPair a b) == a + b
  let okBug := adder3Ripple.evalBv (rhoPair 1#3 1#3) != adder3Buggy.evalBv (rhoPair 1#3 1#3)
  let vecs4 : List (BitVec 4 × BitVec 4) := [(0#4, 0#4), (3#4, 5#4), (9#4, 7#4), (15#4, 15#4)]
  let okBv4 := vecs4.all fun (a, b) =>
    let ρ := rhoPair a b
    adder4Ripple.evalBv ρ == a + b && adder4Cla.evalBv ρ == a + b &&
    mul4ShiftAdd.evalBv ρ == a * b && mul4Array.evalBv ρ == a * b &&
    shiftDemoL.evalBv ρ == a <<< b && shiftDemoR.evalBv ρ == a >>> b &&
    eqDemo.eval ρ == (a == b) && ultDemo.eval ρ == (a < b) &&
    extConcatDemo.evalBv ρ == (b.extractLsb' 0 2 ++ a.extractLsb' 1 2)
  let okWfLarge :=
    checkBvPairWf adder4Ripple adder4Cla && checkBvPairWf mul4ShiftAdd mul4Array
  okDm && okBv2 && okBv3 && okBug && okBv4 && okWfLarge

#guard unitSanityBool

/-! ## 2. Combinational `ElabNetlist` Fixtures -/

private abbrev goldAdd2Elab : ElabNetlist where
  numNets := 8
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 4, .net 7]
  flops := #[]
  drivers :=
    [ { outId := 4, expr := .xor (.net 0) (.net 2) }
    , { outId := 5, expr := .and (.net 0) (.net 2) }
    , { outId := 6, expr := .xor (.net 1) (.net 3) }
    , { outId := 7, expr := .xor (.net 6) (.net 5) } ]

private abbrev implAdd2Elab : ElabNetlist where
  numNets := 8
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 6, .net 7]
  flops := #[]
  drivers :=
    [ { outId := 4, expr := .not (.and (.net 0) (.net 2)) }
    , { outId := 5, expr := .or (.net 0) (.net 2) }
    , { outId := 6, expr := .and (.net 5) (.net 4) }
    , { outId := 7, expr := (.ite (.net 4) (.xor (.net 1) (.net 3))
        (.not (.xor (.net 1) (.net 3)))) } ]

private def elabSanityBool : Bool :=
  let inp : Bits 4 := fun i => i.val == 0 || i.val == 2 || i.val == 3
  let st : Bits 0 := fun i => Fin.elim0 i
  evalCombOut goldAdd2Elab inp 0 == evalCombOut implAdd2Elab inp 0 &&
    evalNetlistOut goldAdd2Elab inp st 1 == evalNetlistOut implAdd2Elab inp st 1

#guard elabSanityBool

/-! ## 3. Machine-Checked `<= std3` End-to-End Equivalence & CEX Theorems -/

private theorem dm_pairWf : checkCombCircuitPairWf dmCirc0 dmCirc1 = true := rfl
private theorem adder3_pairWf : checkBvPairWf adder3Ripple adder3Cla = true := rfl
private theorem alu2_pairWf : checkBvPairWf alu2Gold alu2Alt = true := by t_kernel_rfl
private theorem mul2_pairWf : checkBvPairWf mul2ShiftAdd mul2Array = true := by t_kernel_rfl
private theorem adder3Buggy_pairWf : checkBvPairWf adder3Ripple adder3Buggy = true := rfl
private theorem adder4_pairWf : checkBvPairWf adder4Ripple adder4Cla = true := rfl
private theorem alu4_pairWf : checkBvPairWf alu4Gold alu4Alt = true := by t_kernel_rfl
private theorem mul4_pairWf : checkBvPairWf mul4ShiftAdd mul4Array = true := by t_kernel_rfl
private theorem elabAdd2_pairWf : checkElabCombPairWf goldAdd2Elab implAdd2Elab = true := by decide

private theorem adder4_domKitten :
    cecDom cecWorkCapKitten #[bvMiterBytes adder4Ripple adder4Cla, []] = true :=
  cecDom_bvMiter_of_wf adder4_pairWf (by decide)

private theorem alu4_domKitten :
    cecDom cecWorkCapKitten #[bvMiterBytes alu4Gold alu4Alt, []] = true :=
  cecDom_bvMiter_of_wf alu4_pairWf (by decide)

private theorem mul4_domKitten :
    cecDom cecWorkCapKitten #[bvMiterBytes mul4ShiftAdd mul4Array, []] = true :=
  cecDom_bvMiter_of_wf mul4_pairWf (by decide)

private theorem adder3Buggy_domDefault :
    cecDom cecWorkCapDefault #[bvMiterBytes adder3Ripple adder3Buggy, adder3BuggyHints] = true :=
  cecDom_bvMiter_of_wf adder3Buggy_pairWf (by decide)

private theorem elabAdd2_domKitten :
    cecDom cecWorkCapKitten #[elabCombMiterBytes goldAdd2Elab implAdd2Elab, []] = true :=
  cecDom_elabCombMiter_of_wf elabAdd2_pairWf (by decide)

theorem adder4_equiv_of_sizedPost (sb0 sb1 : SizedBytes)
    (hsb0 : sb0.toList = bvMiterBytes adder4Ripple adder4Cla)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, sizedOutputs #[]⟩) :
    ∀ ρ : Nat → Bool, adder4Ripple.evalBv ρ = adder4Cla.evalBv ρ :=
  cecProveBvEquivOfSized adder4_pairWf hsb0 hpost

theorem mul4_equiv_of_sizedPost (sb0 sb1 : SizedBytes)
    (hsb0 : sb0.toList = bvMiterBytes mul4ShiftAdd mul4Array)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, sizedOutputs #[]⟩) :
    ∀ ρ : Nat → Bool, mul4ShiftAdd.evalBv ρ = mul4Array.evalBv ρ :=
  cecProveBvEquivOfSized mul4_pairWf hsb0 hpost

theorem adder4_equiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapKitten)
      (inputsToByteArrays #[bvMiterBytes adder4Ripple adder4Cla, []]) fuel).toCallResult =
      .ok ⟨cecAccept64, #[]⟩) :
    ∀ ρ : Nat → Bool, adder4Ripple.evalBv ρ = adder4Cla.evalBv ρ :=
  cecProveBvEquivOfInterpBA cecInterpRealization hdec adder4_pairWf adder4_domKitten hrun

theorem alu4_equiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapKitten)
      (inputsToByteArrays #[bvMiterBytes alu4Gold alu4Alt, []]) fuel).toCallResult =
      .ok ⟨cecAccept64, #[]⟩) :
    ∀ ρ : Nat → Bool, alu4Gold.evalBv ρ = alu4Alt.evalBv ρ :=
  cecProveBvEquivOfInterpBA cecInterpRealization hdec alu4_pairWf alu4_domKitten hrun

theorem mul4_equiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapKitten)
      (inputsToByteArrays #[bvMiterBytes mul4ShiftAdd mul4Array, []]) fuel).toCallResult =
      .ok ⟨cecAccept64, #[]⟩) :
    ∀ ρ : Nat → Bool, mul4ShiftAdd.evalBv ρ = mul4Array.evalBv ρ :=
  cecProveBvEquivOfInterpBA cecInterpRealization hdec mul4_pairWf mul4_domKitten hrun

theorem elabAdd2_equiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapKitten)
      (inputsToByteArrays #[elabCombMiterBytes goldAdd2Elab implAdd2Elab, []]) fuel).toCallResult =
      .ok ⟨cecAccept64, #[]⟩) :
    ElabCombEquiv goldAdd2Elab implAdd2Elab :=
  cecProveElabEquivOfInterpBA cecInterpRealization hdec elabAdd2_pairWf elabAdd2_domKitten hrun

theorem adder3Buggy_nonequiv_of_interpBA {fm : FlatModule} {fuel : Nat}
    (hdec : decodeFlatModule cecInterpRealization.flatNat = some fm)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapDefault)
      (inputsToByteArrays #[bvMiterBytes adder3Ripple adder3Buggy, adder3BuggyHints])
      fuel).toCallResult = .ok ⟨cecSat64, #[]⟩) :
    ∃ ρ : Nat → Bool, adder3Ripple.evalBv ρ ≠ adder3Buggy.evalBv ρ :=
  cecProveBvNonEquivOfInterpBA cecInterpRealization hdec adder3Buggy_pairWf
    adder3Buggy_domDefault hrun

theorem adder3_equiv_of_sizedPost (sb0 sb1 : SizedBytes)
    (hsb0 : sb0.toList = bvMiterBytes adder3Ripple adder3Cla)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, sizedOutputs #[]⟩) :
    ∀ ρ : Nat → Bool, adder3Ripple.evalBv ρ = adder3Cla.evalBv ρ :=
  cecProveBvEquivOfSized adder3_pairWf hsb0 hpost

theorem alu2_equiv_of_post {hintsBs : List UInt8}
    (hpost : cecPost #[bvMiterBytes alu2Gold alu2Alt, hintsBs] ⟨cecAccept64, sizedOutputs #[]⟩) :
    ∀ ρ : Nat → Bool, alu2Gold.evalBv ρ = alu2Alt.evalBv ρ :=
  cecProveBvEquivOfPost alu2_pairWf hpost

theorem mul2_equiv_of_post {hintsBs : List UInt8}
    (hpost : cecPost #[bvMiterBytes mul2ShiftAdd mul2Array, hintsBs]
      ⟨cecAccept64, sizedOutputs #[]⟩) :
    ∀ ρ : Nat → Bool, mul2ShiftAdd.evalBv ρ = mul2Array.evalBv ρ :=
  cecProveBvEquivOfPost mul2_pairWf hpost

theorem dm_comb_equiv_of_returns
    (hret : cecProcKitten.Returns #[combCircuitMiterBytes dmCirc0 dmCirc1, []] ⟨cecAccept64, #[]⟩) :
    ∀ (ρ : Nat → Bool) (i : Nat), i < dmCirc0.outs.length →
      dmCirc0.evalOut ρ i = dmCirc1.evalOut ρ i :=
  cecProveCombEquivOfPost dm_pairWf (NativeProc.post_of_returns hret)

/-! ## 4. Strict `#assert_std3`, `#print axioms` & `Std3Guard` Meta Audits -/

#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.elabCombMiterProb
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.elabCombMiterBytes
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.checkElabCombPairWf
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecDom_elabCombMiter_of_wf
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveElabEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveElabEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveElabEquivOfSized
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveElabEquivOfInterpBA
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveElabNonEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveElabNonEquivOfInterpBA
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.CombCircuit.lowerToAig
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.lowerToAig_size_le
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.lowerToAig_ok_of_wf
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.lowerToAig_wf
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.lowerToAig_evalLit
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.BvExpr.evalBv
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.BvExpr.lowerToAig_evalBv
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecDom_combCircuitMiter_of_wf
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecDom_bvMiter_of_wf
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveCombEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvEquivOfSized
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvEquivOfInterpBA
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveCombNonEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvNonEquivOfPost
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvNonEquiv
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvNonEquivOfSized
#assert_std3 LeanQbe.T.Examples.Native.CecCircuit.cecProveBvNonEquivOfInterpBA
#assert_std3 adder4_equiv_of_sizedPost
#assert_std3 mul4_equiv_of_sizedPost
#assert_std3 adder4_equiv_of_interpBA
#assert_std3 alu4_equiv_of_interpBA
#assert_std3 mul4_equiv_of_interpBA
#assert_std3 adder3_equiv_of_sizedPost
#assert_std3 alu2_equiv_of_post
#assert_std3 mul2_equiv_of_post
#assert_std3 elabAdd2_equiv_of_interpBA
#assert_std3 adder3Buggy_nonequiv_of_interpBA
#assert_std3 dm_comb_equiv_of_returns

#print axioms adder4_equiv_of_interpBA
#print axioms alu4_equiv_of_interpBA
#print axioms mul4_equiv_of_interpBA
#print axioms elabAdd2_equiv_of_interpBA
#print axioms adder3Buggy_nonequiv_of_interpBA

run_meta do
  let env := (← Lean.getEnv).setExporting false
  let procKitten := Lean.mkConst ``cecProcKitten
  LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfType procKitten (Lean.mkConst ``NativeProc)
  let abiE := Lean.mkApp (Lean.mkConst ``NativeProc.abi) procKitten
  let maxE := Lean.mkConst ``maxNativeArenaBytes
  let bsE ← mkSizedBytesArray
    #[ByteArray.mk (bvMiterBytes adder4Ripple adder4Cla).toArray, ByteArray.empty]
  kBoolTrue env "nativeArenaDomSized rejected 4-bit adder payload"
    (Lean.mkApp3 (Lean.mkConst ``nativeArenaDomSized) abiE bsE maxE)

/-! ## 5. Live `.interp` Execution of `556`-Fn `cecInterpRealization` -/

meta def checkCircuitInterp (label : String) (fm : FlatModule) (workCap : Nat)
    (probBs hintsBs : List UInt8) (wantRc : UInt64) (fuel : Nat := 30000000) : IO Unit := do
  let inputs := inputsToByteArrays #[probBs, hintsBs]
  let t0 ← IO.monoNanosNow
  let rBA := interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) inputs fuel
  let t1 ← IO.monoNanosNow
  let ms := (t1 - t0).toFloat / 1000000.0
  match rBA with
  | .ok rc outs =>
    if rc != wantRc || !outs.isEmpty then
      throw <| IO.userError s!"{label}: expected rc={wantRc} outs=[], got rc={rc} outs={outs.size}"
    IO.println s!"[cec-circuit-interp {label}] rc={rc} ({ms} ms)"
  | .outOfFuel => throw <| IO.userError s!"{label}: interpFlatCallBA ran out of fuel ({fuel})"
  | .ub => throw <| IO.userError s!"{label}: interpFlatCallBA hit UB"
  | .badAbi => throw <| IO.userError s!"{label}: interpFlatCallBA returned badAbi"

#eval show IO Unit from do
  let some fm := decodeFlatModule cecInterpRealization.flatNat
    | throw <| IO.userError "decodeFlatModule cecInterpRealization.flatNat failed"
  if fm.fns.size != 556 then
    throw <| IO.userError s!"expected 556 fns in cecUnit FlatModule, got {fm.fns.size}"
  checkCircuitInterp "Comb DeMorgan BoolExpr" fm cecWorkCapKitten
    (combCircuitMiterBytes dmCirc0 dmCirc1) [] 20
  checkCircuitInterp "4-bit Adder (Ripple vs Kogge-Stone CLA)" fm cecWorkCapKitten
    (bvMiterBytes adder4Ripple adder4Cla) [] 20
  checkCircuitInterp "4-bit ALU Mux Identity (sub vs twos-comp)" fm cecWorkCapKitten
    (bvMiterBytes alu4Gold alu4Alt) [] 20
  checkCircuitInterp "4x4 Multiplier (Shift-Add vs 3:2 CSA Array)" fm cecWorkCapKitten
    (bvMiterBytes mul4ShiftAdd mul4Array) [] 20
  checkCircuitInterp "ElabNetlist Comb 2-bit Adder" fm cecWorkCapKitten
    (elabCombMiterBytes goldAdd2Elab implAdd2Elab) [] 20
  checkCircuitInterp "Buggy 3-bit Adder Counterexample" fm cecWorkCapDefault
    (bvMiterBytes adder3Ripple adder3Buggy) adder3BuggyHints 10

end LeanQbeTest.T.CecCircuitTest
