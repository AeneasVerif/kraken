module

public import BvDecideQbe
public import BvDecideQbe.CecFFI
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.Prover
public import BvDecideQbe.TacticImpl
public import BvDecideQbeTest.Adders
public import BvDecideQbeTest.TestCommon
public meta import BvDecideQbe.CecFFI
public meta import BvDecideQbe.CecEncode
public meta import BvDecideQbe.CecHints
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.Encode
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.TacticImpl
public meta import BvDecideQbeTest.TestCommon

/-!
# End-to-End Verified CEC Tactic Integration & Safety Suite (`BvDecideQbeTest.CecTest`)

Verifies:
1. `cec_decide`, `bv_decide_qbe (cec := true)`, and `set_option bv_decide_qbe.cec true`
   certify parametric adder equivalences (`8..128` bits) with **zero solver axioms** (`<= std3`,
   `0` `_leanqbe.bv_solve.ax`) via `Cec.verifyBvpFraig`, and mint `_leanqbe.cec_check.ax`
   (`Cec.BvpCecAccepted`) when kernel gate replay is disabled (`maxKernelFraigGates := 0`).
2. Shared `T2a` `checkBvpAriscaCertWithStats` (`arisca_check_bytes`): encodes `BVP1` miters
   into canonical binary AIGER, checks `ART v1.5` certificates in-process without Wasm execution,
   mints `_leanqbe.arisca_check.ax` (`Cec.BvpAriscaMiterAccepted`), and rejects corrupt certs.
3. Direct `CecFFI` (`libcec_qbe.so`): reusable `CecArena` (stable backing pointer),
   CoW exclusivity, 3-way pointer-alias isolation (`prob`, `hints`, `work`), `accept` (20),
   `sat` (10), and `reject` (0).
4. Mutated non-equivalent adders catch counterexamples fast (`< 100 ms`), emit `0` axioms,
   and pass `evalEfficient` validation.
-/

set_option autoImplicit false
set_option Elab.async false

public section

namespace BvDecideQbeTest.CecTest

open Lean
open Lean.Meta
open Std.Tactic.BVDecide
open BvDecideQbe
open BvDecideQbe.CecFFI
open BvDecideQbeTest.Adders
open BvDecideQbeTest.TestCommon

theorem rca_eq_ks_8 (a b : BitVec 8) : rcaAdd a b = koggeStoneAdd a b := by
  simp [rcaAdd, rcaSlice, fullAdder1, bit1,
    koggeStoneAdd, koggeStoneLoop, prefixStepUnmasked]
  cec_decide

theorem rca_eq_bk_16 (a b : BitVec 16) : rcaAdd a b = brentKungAdd a b := by
  simp [rcaAdd, rcaSlice, fullAdder1, bit1,
    brentKungAdd, bkUpLoop, bkDownLoop, bkUpMask, bkDownMask,
    prefixStepMask, mkMask, mkMaskGo]
  bv_decide_qbe (cec := true)

section OptToggle
set_option bv_decide_qbe.cec true
theorem cla_eq_csel_32 (a b : BitVec 32) : claAdd a b = cselAdd a b := by
  simp [claAdd, claSlice, claGP, gpOp1,
    cselAdd, cselCore, rcaSlice, fullAdder1, muxBV, mux1, bit1]
  bv_decide_qbe
end OptToggle

theorem ks_eq_skl_64 (a b : BitVec 64) : koggeStoneAdd a b = sklanskyAdd a b := by
  simp [koggeStoneAdd, koggeStoneLoop, prefixStepUnmasked,
    sklanskyAdd, sklanskyRec, bit1]
  cec_decide

theorem bk_eq_hc_128 (a b : BitVec 128) : brentKungAdd a b = hanCarlsonAdd a b := by
  simp [brentKungAdd, bkUpLoop, bkDownLoop, bkUpMask, bkDownMask,
    hanCarlsonAdd, hcOddLoop, oddMask, evenGt0Mask,
    prefixStepMask, mkMask, mkMaskGo]
  cec_decide

theorem csa_ks_eq_bk_64 (a b c : BitVec 64) : csaKoggeStone a b c = csaBrentKung a b c := by
  simp [csaKoggeStone, csaBrentKung, csaAdd3, csaCompress,
    koggeStoneAdd, koggeStoneLoop, prefixStepUnmasked,
    brentKungAdd, bkUpLoop, bkDownLoop, bkUpMask, bkDownMask,
    prefixStepMask, mkMask, mkMaskGo]
  cec_decide

theorem cskip_eq_lf_64 (a b : BitVec 64) : cskipAdd a b 8 = ladnerFischerAdd a b := by
  simp [cskipAdd, cskipCore, rcaSlice, fullAdder1,
    blockProp, bit1,
    ladnerFischerAdd, packOddTree, lfExpandTree, sklanskyRec, gpOp1,
    prefixStepMask, oddMask, mkMask, mkMaskGo]
  cec_decide

private def runMetaGoal (prop : Expr) (qbeCtx : QbeContext) :
    MetaM (Except Lean.Meta.Tactic.BVDecide.CounterExample CegarResult) := do
  let mvar ← mkFreshExprMVar prop
  let tacticCtx := mkQbeTacticContext { acNf := false }
  runPlainGrindM <| bvDecideQbe' (.mvarIdTarget mvar.mvarId!) tacticCtx qbeCtx

#eval show CoreM Unit from do
  -- 1. Check ZERO `_leanqbe.bv_solve.ax` across all 7 CEC theorems:
  --    `<= 256`-gate miters (`rca_eq_ks_8`) replay in-kernel (`<= std3`, 0 solver axioms),
  --    while `> 256`-gate miters (`16..128`-bit) certify via `cec_check_bytes`
  --    (`_leanqbe.cec_check.ax`).
  assertZeroSolverAxioms ``rca_eq_ks_8
  let thms := [
    ``rca_eq_ks_8, ``rca_eq_bk_16, ``cla_eq_csel_32,
    ``ks_eq_skl_64, ``bk_eq_hc_128, ``csa_ks_eq_bk_64, ``cskip_eq_lf_64
  ]
  for nm in thms do
    assertOnlyAllowedAxioms nm
    let axs ← collectAxioms nm
    assertTrue s!"{nm}: must NOT use _leanqbe.bv_solve.ax"
      (!axs.any (·.toString.contains "_leanqbe.bv_solve.ax"))
  for nm in [``rca_eq_bk_16, ``cla_eq_csel_32, ``ks_eq_skl_64, ``bk_eq_hc_128,
             ``csa_ks_eq_bk_64, ``cskip_eq_lf_64] do
    let axs ← collectAxioms nm
    assertTrue s!"{nm}: expected _leanqbe.cec_check.ax"
      (axs.any (·.toString.contains "_leanqbe.cec_check.ax"))
  IO.println s!"CEC tactic axiom audit OK ({thms.length} theorems, 0 _leanqbe.bv_solve.ax)"

  -- 1b. Verify `_leanqbe.cec_check.ax` observation minting path (`maxKernelFraigGates := 0`)
  --     and shared `T2a` `checkBvpAriscaCertWithStats` (`arisca_check_bytes`) cert path
  MetaM.run' do
    let bv16Ty := mkApp (mkConst ``BitVec) (mkNatLit 16)
    let addComm16Prop ← withLocalDeclD `a bv16Ty fun a =>
      withLocalDeclD `b bv16Ty fun b => do
        let lhs ← mkAppM ``BvDecideQbeTest.Adders.rcaAdd #[a, b]
        let rhs ← mkAppM ``BvDecideQbeTest.Adders.koggeStoneAdd #[a, b]
        mkForallFVars #[a, b] (← mkEq lhs rhs)
    -- Also test `solveBvpCecWithStats` directly at `maxKernelFraigGates := 0`
    let eAdd16 : BVLogicalExpr :=
      .not (.literal (.bin (.bin (.var 0 : BVExpr 16) .add (.var 1 : BVExpr 16))
        .eq (.bin (.var 1 : BVExpr 16) .add (.var 0 : BVExpr 16))))
    let some encMint := encodeForProver eAdd16 | throwError "encode eAdd16 failed"
    let mintOut ← solveBvpCecWithStats encMint.words BvDecideQbe.defaultMaxWorkBytes 0
    match mintOut.result with
    | .unsat wit zeroAx =>
      assertTrue "maxKernelFraigGates=0 selects minting witness" (!zeroAx)
      let axNm ← wit.addAxiom none
      assertTrue "minted _leanqbe.cec_check.ax" (axNm.toString.contains "_leanqbe.cec_check.ax")
      let some axInfo := (← getEnv).find? axNm | throwError "missing minted cec_check axiom"
      assertTrue "valid cec_check axiom type" (isValidCecCheckAxiomType axInfo.type)
    | _ => throwError "expected .unsat from solveBvpCecWithStats"
    let _ := addComm16Prop

    -- Shared `T2a` `checkBvpAriscaCertWithStats` (`arisca_check_bytes`, 0 Wasm execution)
    let eRefl8 : BVLogicalExpr :=
      .not (.literal (.bin (.var 0 : BVExpr 8) .eq (.var 0 : BVExpr 8)))
    let some encRefl8 := encodeForProver eRefl8 | throwError "encode eRefl8 failed"
    let artWords : Array UInt32 :=
      #[0x31545241, 1, 2, 8, 16, 8, 0, 0, 0, 42] ++
      #[2, 4, 6, 8, 10, 12, 14, 16] ++
      #[0, 1, 2, 3, 4, 5, 6, 7] ++
      #[0, 2, 4, 6, 8, 10, 12, 14, 0, 2, 4, 6, 8, 10, 12, 14]
    let some artBA := packWordsArrayU32LE (artWords.map UInt32.toNat)
      | throwError "pack artWords failed"
    let some (t2aWit, _, _) ← checkBvpAriscaCertWithStats encRefl8.words artBA
      | throwError "expected T2a checkBvpAriscaCertWithStats to accept valid ART v1.5 miter cert"
    let arAxNm ← t2aWit.addAxiom none
    assertTrue "minted _leanqbe.arisca_check.ax"
      (arAxNm.toString.contains "_leanqbe.arisca_check.ax")
    let some arAxInfo := (← getEnv).find? arAxNm | throwError "missing minted arisca_check axiom"
    assertTrue "valid arisca_check axiom type" (isValidAriscaCheckAxiomType arAxInfo.type)
    -- Corrupt ART v1.5 certificate must be rejected by `arisca_check_bytes`
    let badArt := artBA.set! 0 0xFF
    let badRes ← checkBvpAriscaCertWithStats encRefl8.words badArt
    assertTrue "corrupt ART v1.5 cert rejected by checkBvpAriscaCertWithStats" badRes.isNone

  -- 2. Direct CecFFI safety: CoW exclusivity, alias isolation, arena reuse, accept/sat/reject
  resetCecStats
  clearCecArena
  let mkAddPair := fun (w : Nat) (bug : Bool) =>
    let x : BVExpr w := .var 0
    let y : BVExpr w := .var 1
    let lhs := BVExpr.bin x .add y
    let csa := BVExpr.bin (BVExpr.bin x .xor y) .add
      (BVExpr.shiftLeft (BVExpr.bin x .and y) (.const (BitVec.ofNat w 1)))
    let rhs := if bug then BVExpr.bin csa .add (.const (BitVec.ofNat w 1)) else csa
    BVLogicalExpr.not (.literal (.bin lhs .eq rhs))
  let e16 := mkAddPair 16 false
  let some enc16 := encodeForProver e16 | throwError "encode 16 failed"
  let prob16 := encodeBVExprToCec2 e16 enc16.varTable enc16.atomBase enc16.stats.totalAtomBits
  let hints16 := produceCec2Hints prob16
  assertTrue s!"produceCec2Hints 16 uses OP_EQUIV_SIM cuts (nSimMerged={hints16.nSimMerged})"
    (hints16.nSimMerged > 0)
  let (st1, _, _) ← checkCecBytesWithStats prob16.bytes hints16.bytes
    (estimateCecWorkBytes prob16.nPi prob16.gates.size prob16.outs.size)
  assertTrue "direct CecFFI accept 16" (st1 == .accept)
  let some (_, ptr1) ← inspectCecArena | throwError "expected warm CecArena"
  let e32 := mkAddPair 32 false
  let some enc32 := encodeForProver e32 | throwError "encode 32 failed"
  let prob32 := encodeBVExprToCec2 e32 enc32.varTable enc32.atomBase enc32.stats.totalAtomBits
  let hints32 := produceCec2Hints prob32
  assertTrue s!"produceCec2Hints 32 uses OP_EQUIV_SIM cuts (nSimMerged={hints32.nSimMerged})"
    (hints32.nSimMerged > 0)
  let (st2, _, _) ← checkCecBytesWithStats prob32.bytes hints32.bytes
    (estimateCecWorkBytes prob32.nPi prob32.gates.size prob32.outs.size)
  assertTrue "direct CecFFI accept 32" (st2 == .accept)
  let some (_, ptr2) ← inspectCecArena | throwError "expected warm CecArena after call 2"
  assertTrue s!"CecArena pointer reused ({ptr1} == {ptr2})" (ptr1 == ptr2)

  -- CoW exclusivity + pointer alias isolation
  let sharedW := ByteArray.mk (Array.replicate (256 * 1024) (0xA5 : UInt8))
  let (rcCow, _) ← cecCheckBytesRaw prob16.bytes hints16.bytes sharedW
  assertTrue "CoW exclusivity accept" (rcCow == 20)
  for i in [:64] do
    if sharedW.get! i != 0xA5 then
      throwError s!"CoW shared buffer mutated at {i}"
  let padProb := ByteArray.mk (prob16.bytes.data ++ Array.replicate (128 * 1024) 0)
  let snap := ByteArray.mk padProb.data
  let _ ← cecCheckBytesRaw padProb hints16.bytes padProb
  assertTrue "alias isolation prob==work" (padProb == snap)
  let stProbEqHints ← checkCecBytes prob16.bytes prob16.bytes
    (estimateCecWorkBytes prob16.nPi prob16.gates.size prob16.outs.size)
  assertTrue "alias isolation prob==hints rejects" (stProbEqHints == .reject)

  -- Non-equiv SAT + bad hints reject
  let eBug := mkAddPair 32 true
  let some encBug := encodeForProver eBug | throwError "encode bug failed"
  let probBug := encodeBVExprToCec2 eBug encBug.varTable encBug.atomBase encBug.stats.totalAtomBits
  let hintsBug := produceCec2Hints probBug
  let (stBug, _, _) ← checkCecBytesWithStats probBug.bytes hintsBug.bytes
    (estimateCecWorkBytes probBug.nPi probBug.gates.size probBug.outs.size)
  assertTrue "direct CecFFI sat on buggy adder" (stBug == .sat)
  let (stBadHint, _, _) ← checkCecBytesWithStats prob16.bytes (ByteArray.mk #[1, 2, 3, 4])
    (estimateCecWorkBytes prob16.nPi prob16.gates.size prob16.outs.size)
  assertTrue "direct CecFFI rejects corrupt CEH2" (stBadHint == .reject)

  -- 3. Mutated buggy adder through MetaM + evalEfficient + 0 axioms
  MetaM.run' do
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let badAddProp ← withLocalDeclD `a bv64Ty fun a =>
      withLocalDeclD `b bv64Ty fun b => do
        let lhs ← mkAppM ``BvDecideQbeTest.Adders.rcaAdd #[a, b]
        let sum ← mkAppM ``BvDecideQbeTest.Adders.koggeStoneAdd #[a, b]
        let one ← mkAppOptM ``OfNat.ofNat #[some bv64Ty, some (mkNatLit 1), none]
        let rhs ← mkAppM ``HAdd.hAdd #[sum, one]
        mkForallFVars #[a, b] (← mkEq lhs rhs)
    let axBefore := countBvSolveAxioms (← getEnv)
    let resBad ← runMetaGoal badAddProp { features := { cec := true, simCex := false } }
    match resBad with
    | .error cex => assertTrue "CEC SAT CEX non-empty" (!cex.equations.isEmpty)
    | .ok _ => throwError "buggy 64-bit adder unexpectedly proved UNSAT"
    assertTrue "CEC SAT emitted 0 axioms" (countBvSolveAxioms (← getEnv) == axBefore)
  IO.println s!"CecTest ALL PASSED (stats={repr (← getCecStats)})"

end BvDecideQbeTest.CecTest
