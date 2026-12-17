module

public import BvDecideQbe
public import BvDecideQbe.CecFFI
public import BvDecideQbe.AriscaRunExec
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.Prover
public import BvDecideQbe.TacticImpl
public import BvDecideQbeTest.Adders
public import BvDecideQbeTest.TestCommon
public meta import LeanQbeAttest
public meta import BvDecideQbe.CecFFI
public meta import BvDecideQbe.AriscaRunExec
public meta import BvDecideQbe.BvSolveRunExec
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
   certify parametric adder equivalences (`8..128` bits) with **zero per-goal conclusion axioms**
   (`0` `_leanqbe.bv_solve.ax`): `<= 256`-gate miters close in-kernel
   via `Cec.verifyBvpFraig` (`<= std3`), while `> 256`-gate miters certify via
   `LeanQbe.Attest.runExec` over `cecProc` (`Tier1.Host.Cec{X64,Arm64}` or `.interp` fallback,
   strictly `<= std3 + LeanQbeAttest`).
2. Shared `T2a` `checkBvpAriscaCertWithStats` (`arisca_check_bytes` via `runExec` on `ariscaProc`):
   encodes `BVP1` miters into canonical binary AIGER, checks `ART v1.5` certificates without Wasm
   execution, kernel-checks `Unsat` (`<= std3 + LeanQbeAttest`, `0` per-goal conclusion axioms),
   and rejects corrupt certs with `0` axioms.
3. Direct `CecFFI` (`probeExec` over `cecProc`): `Code.load` image cache reuse (`loadedImages`
   stable across repeated calls), `.interpOnly` fallback via `runExec`, `accept` (20), `sat` (10),
   and `reject` (0) with `0` axioms minted during probing.
4. Mutated non-equivalent adders catch counterexamples fast, emit `0` axioms, and pass
   `evalEfficient` validation.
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

end BvDecideQbeTest.CecTest

end

meta section

namespace BvDecideQbeTest.CecTest

open Lean
open Lean.Meta
open Std.Tactic.BVDecide
open BvDecideQbe
open BvDecideQbe.CecFFI
open BvDecideQbeTest.Adders
open BvDecideQbeTest.TestCommon

private def runMetaGoal (prop : Expr) (qbeCtx : QbeContext) :
    MetaM (Except Lean.Meta.Tactic.BVDecide.CounterExample CegarResult) := do
  let mvar ← mkFreshExprMVar prop
  let tacticCtx := mkQbeTacticContext { acNf := false }
  withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
    withCecRunExecHook cecRunExecProverHook <|
      runPlainGrindM <| bvDecideQbe' (.mvarIdTarget mvar.mvarId!) tacticCtx qbeCtx

private def verifyWitnessKernelUnsat (label : String) (e : BVLogicalExpr)
    (wit : UnsatWitness) : MetaM Name := do
  let some buildFn := wit.buildUnsatProof?
    | throwError "{label}: expected buildUnsatProof? on runExec witness"
  let exprDef ← Lean.mkAuxDeclName `_cec_test_expr
  Lean.addDecl <| .defnDecl {
    name := exprDef
    levelParams := []
    type := mkConst ``BVLogicalExpr
    value := toExpr e
    hints := .abbrev
    safety := .safe
  }
  let reflected := mkConst exprDef
  let (axNm, unsatPrf) ← buildFn reflected none
  let thmNm ← Lean.mkAuxDeclName `_cec_test_unsat
  Lean.addDecl <| .thmDecl {
    name := thmNm
    levelParams := []
    type := mkApp (mkConst ``BVLogicalExpr.Unsat) reflected
    value := unsatPrf
  }
  return axNm

private def runAllCore : CoreM Unit := do
  -- 1. Check ZERO per-goal conclusion axioms across all 7 CEC theorems:
  --    `<= 256`-gate miters (`rca_eq_ks_8`) replay in-kernel (`<= std3`, 0 custom axioms),
  --    while `> 256`-gate miters (`16..128`-bit) certify via `runExec` (`cecProc`:
  --    `_native_obs` when host realization is registered, else `_interp_obs`).
  let thms : Array Name := #[
    ``rca_eq_ks_8, ``rca_eq_bk_16, ``cla_eq_csel_32,
    ``ks_eq_skl_64, ``bk_eq_hc_128, ``csa_ks_eq_bk_64, ``cskip_eq_lf_64
  ]
  let vk ← isVerifiedKernelModeCore
  let hasNatCec ← MetaM.run' hostHasNativeCecRealization
  let allAxs ← collectAxiomsBatch thms
  for ax in allAxs[0]! do
    if !stdAxioms.contains ax then
      throwError "expected 0 solver axioms (<= std3) in {thms[0]!}, found {ax}"
  for i in [:thms.size] do
    let nm := thms[i]!
    let axs := allAxs[i]!
    checkAttestOrStd3AxiomList nm axs
    if vk then
      for ax in axs do
        if !stdAxioms.contains ax then
          throwError "expected 0 minted axioms (<= std3) in {nm}, found {ax}"
    else if i > 0 then
      if hasNatCec then
        assertTrue s!"{nm}: expected LeanQbeAttest _native_obs (got {axs.toList})"
          (axs.any (·.toString.contains "_native_obs"))
      else
        assertTrue s!"{nm}: expected LeanQbeAttest _interp_obs (got {axs.toList})"
          (axs.any (·.toString.contains "_interp_obs"))
  IO.println s!"CEC tactic axiom audit OK (vk={vk}, {thms.size} theorems)"

  -- 1b. Verify `runExec` `cecProc` attestation (`maxKernelFraigGates := 0`), `.interpOnly`
  --     fallback via `runExec`, and shared `T2a` `checkBvpAriscaCertWithStats` (`ariscaProc`)
  MetaM.run' do
    let eAdd16 : BVLogicalExpr :=
      .not (.literal (.bin (.bin (.var 0 : BVExpr 16) .add (.var 1 : BVExpr 16))
        .eq (.bin (.var 1 : BVExpr 16) .add (.var 0 : BVExpr 16))))
    let some encMint := encodeForProver eAdd16 | throwError "encode eAdd16 failed"
    let mintOut ← solveBvpCecWithStats encMint.words BvDecideQbe.defaultMaxWorkBytes 0
    match mintOut.result with
    | .unsat wit zeroAx =>
      assertTrue "maxKernelFraigGates=0 selects runExec witness" (!zeroAx)
      let axNm ← verifyWitnessKernelUnsat "cec_auto_16" eAdd16 wit
      if vk then
        assertTrue "cec runExec minted 0 observation axioms (<= std3)" (axNm == .anonymous)
      else
        assertTrue s!"cec runExec minted observation axiom (got {axNm})"
          (axNm.toString.contains "_native_obs" || axNm.toString.contains "_interp_obs")
    | _ => throwError "expected .unsat from solveBvpCecWithStats"

    -- Explicit `.interpOnly` fallback on `cecProc` via `runExec` (`0` Code.load calls)
    let eAdd4 : BVLogicalExpr :=
      .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .add (.var 1 : BVExpr 4))
        .eq (.bin (.var 1 : BVExpr 4) .add (.var 0 : BVExpr 4))))
    let some encAdd4 := encodeForProver eAdd4 | throwError "encode eAdd4 failed"
    let imgsPreInterp ← LeanQbe.Attest.loadedImages
    let interpOut ← solveBvpCecWithStats encAdd4.words BvDecideQbe.defaultMaxWorkBytes 0
      { policy := some .interpOnly }
    assertTrue ".interpOnly cec made 0 new Code.load calls"
      ((← LeanQbe.Attest.loadedImages) == imgsPreInterp)
    match interpOut.result with
    | .unsat witInterp zeroAxInterp =>
      assertTrue ".interpOnly maxKernelFraigGates=0 selects runExec witness" (!zeroAxInterp)
      let axInterp ← verifyWitnessKernelUnsat "cec_interp_4" eAdd4 witInterp
      if vk then
        assertTrue ".interpOnly cec minted 0 observation axioms (<= std3)"
          (axInterp == .anonymous)
      else
        assertTrue s!".interpOnly cec minted _interp_obs (got {axInterp})"
          (axInterp.toString.contains "_interp_obs")
    | _ => throwError "expected .unsat from .interpOnly solveBvpCecWithStats"

    -- Shared `T2a` `checkBvpAriscaCertWithStats` (`ariscaProc`, 0 Wasm execution)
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
    let arAxNm ← verifyWitnessKernelUnsat "arisca_check_refl8" eRefl8 t2aWit
    if vk then
      assertTrue "T2a arisca_check runExec minted 0 observation axioms (<= std3)"
        (arAxNm == .anonymous)
    else
      assertTrue s!"T2a arisca_check minted obs axiom (got {arAxNm})"
        (arAxNm.toString.contains "_native_obs" || arAxNm.toString.contains "_interp_obs")
    -- Corrupt ART v1.5 certificate must be rejected with 0 minted axioms
    let attPreBad := countAttestObsAxioms (← getEnv)
    let badArt := artBA.set! 0 0xFF
    let badRes ← checkBvpAriscaCertWithStats encRefl8.words badArt
    assertTrue "corrupt ART v1.5 cert rejected by checkBvpAriscaCertWithStats" badRes.isNone
    assertTrue "corrupt ART v1.5 cert minted 0 axioms"
      (countAttestObsAxioms (← getEnv) == attPreBad)

    -- 2. Direct CecFFI (`probeExec` over `cecProc`): image cache reuse, accept/sat/reject, 0 axioms
    resetCecStats
    let mkAddPair := fun (w : Nat) (bug : Bool) =>
      let x : BVExpr w := .var 0
      let y : BVExpr w := .var 1
      let lhs := BVExpr.bin x .add y
      let csa := BVExpr.bin (BVExpr.bin x .xor y) .add
        (BVExpr.shiftLeft (BVExpr.bin x .and y) (.const (BitVec.ofNat w 1)))
      let rhs := if bug then BVExpr.bin csa .add (.const (BitVec.ofNat w 1)) else csa
      BVLogicalExpr.not (.literal (.bin lhs .eq rhs))
    let attPreProbe := countAttestObsAxioms (← getEnv)
    let e16 := mkAddPair 16 false
    let some enc16 := encodeForProver e16 | throwError "encode 16 failed"
    let prob16 := encodeBVExprToCec2 e16 enc16.varTable enc16.atomBase enc16.stats.totalAtomBits
    let hints16 := produceCec2Hints prob16
    assertTrue s!"produceCec2Hints 16 uses OP_EQUIV_SIM cuts (nSimMerged={hints16.nSimMerged})"
      (hints16.nSimMerged > 0)
    let (st1, _, _) ← checkCecBytesWithStats prob16.bytes hints16.bytes
      (estimateCecWorkBytes prob16.nPi prob16.gates.size prob16.outs.size)
    assertTrue "direct CecFFI accept 16" (st1 == .accept)
    let imgsAfter1 ← LeanQbe.Attest.loadedImages
    let e32 := mkAddPair 32 false
    let some enc32 := encodeForProver e32 | throwError "encode 32 failed"
    let prob32 := encodeBVExprToCec2 e32 enc32.varTable enc32.atomBase enc32.stats.totalAtomBits
    let hints32 := produceCec2Hints prob32
    assertTrue s!"produceCec2Hints 32 uses OP_EQUIV_SIM cuts (nSimMerged={hints32.nSimMerged})"
      (hints32.nSimMerged > 0)
    let (st2, _, _) ← checkCecBytesWithStats prob32.bytes hints32.bytes
      (estimateCecWorkBytes prob32.nPi prob32.gates.size prob32.outs.size)
    assertTrue "direct CecFFI accept 32" (st2 == .accept)
    let imgsAfter2 ← LeanQbe.Attest.loadedImages
    assertTrue s!"Code.load image cache reused ({imgsAfter1} == {imgsAfter2})"
      (imgsAfter1 == imgsAfter2)

    -- Aliased / invalid hints (`prob == hints`) rejected cleanly without mutating `prob`
    let snap16 := ByteArray.mk prob16.bytes.data
    let stProbEqHints ← checkCecBytes prob16.bytes prob16.bytes
      (estimateCecWorkBytes prob16.nPi prob16.gates.size prob16.outs.size)
    assertTrue "prob==hints invalid CEH2 magic rejected" (stProbEqHints == .reject)
    assertTrue "prob buffer untouched across aliased call" (prob16.bytes == snap16)

    -- Non-equiv SAT + bad hints reject
    let eBug := mkAddPair 32 true
    let some encBug := encodeForProver eBug | throwError "encode bug failed"
    let probBug :=
      encodeBVExprToCec2 eBug encBug.varTable encBug.atomBase encBug.stats.totalAtomBits
    let hintsBug := produceCec2Hints probBug
    let (stBug, _, _) ← checkCecBytesWithStats probBug.bytes hintsBug.bytes
      (estimateCecWorkBytes probBug.nPi probBug.gates.size probBug.outs.size)
    assertTrue "direct CecFFI sat on buggy adder" (stBug == .sat)
    let (stBadHint, _, _) ← checkCecBytesWithStats prob16.bytes (ByteArray.mk #[1, 2, 3, 4])
      (estimateCecWorkBytes prob16.nPi prob16.gates.size prob16.outs.size)
    assertTrue "direct CecFFI rejects corrupt CEH2" (stBadHint == .reject)
    assertTrue "probeExec calls minted 0 attest axioms"
      (countAttestObsAxioms (← getEnv) == attPreProbe)

    -- 3. Mutated buggy adder through MetaM + evalEfficient + 0 axioms
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let badAddProp ← withLocalDeclD `a bv64Ty fun a =>
      withLocalDeclD `b bv64Ty fun b => do
        let lhs ← mkAppM ``BvDecideQbeTest.Adders.rcaAdd #[a, b]
        let sum ← mkAppM ``BvDecideQbeTest.Adders.koggeStoneAdd #[a, b]
        let one ← mkAppOptM ``OfNat.ofNat #[some bv64Ty, some (mkNatLit 1), none]
        let rhs ← mkAppM ``HAdd.hAdd #[sum, one]
        mkForallFVars #[a, b] (← mkEq lhs rhs)
    let axBefore := countBvSolveAxioms (← getEnv)
    let attBefore := countAttestObsAxioms (← getEnv)
    let resBad ← runMetaGoal badAddProp { features := { cec := true, simCex := false } }
    match resBad with
    | .error cex => assertTrue "CEC SAT CEX non-empty" (!cex.equations.isEmpty)
    | .ok _ => throwError "buggy 64-bit adder unexpectedly proved UNSAT"
    assertTrue "CEC SAT emitted 0 bv_solve axioms" (countBvSolveAxioms (← getEnv) == axBefore)
    assertTrue "CEC SAT emitted 0 attest axioms" (countAttestObsAxioms (← getEnv) == attBefore)

  IO.println s!"CecTest ALL PASSED (stats={repr (← getCecStats)})"

#eval withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) runAllCore

end BvDecideQbeTest.CecTest

end
