/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.ObsCt
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Fabricated `1,202`-FF Quartz `qPicoRv32` Stream Lifter (`BioCrypto.Pqc.MlDsa1Bio.PicoLift`)

Generic, zero-Kraken-TCB `CoreIoExec` → fabricated `1,202`-FF Quartz `qPicoRv32`
(`runPicoCoreStream` + `CoreBoundaryRel`) lifting infrastructure shared across ALL **12** ML-DSA
1-BIO binaries:
1. `checkMlDsaNoQuantaWord`, `checkMlDsaNoQuantaAt`, `checkMlDsaPicoPc`: static `decodeStage1Eval`
   checkers proving `bioRefinableInstr`, `NoQuantaRdAt`, store non-self-modification, branch-target
   safety, and `.word 0` halt-trap safety.
2. `stepPrecondStream_of_check`: bridges `checkMlDsaPicoPc` directly to `StepPrecondStream`.
3. `coreIoExec_to_qPicoRv32_of_trapped` & `coreIoExec_to_qPicoRv32_of_prefix`: lifts any
   clock-polymorphic `CoreIoExec` family directly onto `runPicoCoreStream` + `CoreBoundaryRel`
   under arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-- Static `NoQuantaRdWord` check via `picoDecodeDirect` (`picoDecodeAll_eq_direct`). -/
noncomputable def checkMlDsaNoQuantaWord (m : BitVec 32) : Bool :=
  let dec := picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

/-- Static `NoQuantaRdAt` check at even address `a` in `img`. -/
noncomputable def checkMlDsaNoQuantaAt (img : BioCryptoImage) (a : BitVec 32) : Bool :=
  let ws := bioImageTextWords img
  let wIdx := a.toNat / 4
  decide (a.toNat % 2 = 0 ∧ wIdx + 1 < 1024) &&
  match ws[wIdx]? with
  | none => false
  | some w0 =>
    if a.getLsbD 1 then
      match ws[wIdx + 1]? with
      | none => false
      | some w1 =>
        let lo16 := w0.extractLsb' 16 16
        let latched :=
          if lo16.extractLsb' 0 2 == 3#2 then w1.extractLsb' 0 16 ++ lo16 else 0#16 ++ lo16
        checkMlDsaNoQuantaWord latched
    else checkMlDsaNoQuantaWord w0

/-- Inner per-instruction check body shared between `checkMlDsaPicoPc` and its soundness proof. -/
noncomputable def checkMlDsaPicoBody (img : BioCryptoImage) (minStack : Nat)
    (pc : BitVec 32) (lo16 : BitVec 16) (full32 w0 : BitVec 32) : Bool :=
  match bioDecode lo16 full32 with
  | none => !pc.getLsbD 1 && (w0 == 0#32)
  | some d =>
    let nextPc := pc + BitVec.ofNat 32 d.size
    let storeOk := match d.instr.op with
      | .SB _ _ | .SH _ _ => false
      | .SW _ dst =>
        match dst.offset with
        | .int64 imm =>
          decide (dst.base = Reg.sp ∧ 0 ≤ imm.toInt ∧ imm.toInt < 256 ∧
            nextPc.toNat + 8 ≤ minStack)
        | _ => false
      | _ => true
    let branchOk := match d.instr.op with
      | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
      | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
        let tgtPc := (pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
        checkMlDsaNoQuantaAt img tgtPc &&
        if tgtPc.getLsbD 1 then
          match (bioImageTextWords img)[nextPc.toNat / 4]? with
          | some wn => checkMlDsaNoQuantaWord (0#16 ++ wn.extractLsb' 16 16)
          | none => false
        else true
      | _ => true
    bioRefinableInstr d && checkMlDsaNoQuantaAt img nextPc && storeOk && branchOk

/-- Static per-PC `StepPrecondStream` check for `qPicoRv32` refinement of `img` with stack base
`minStack` (`nextPc + 8 ≤ minStack` for any store at `sp + imm ≥ minStack`). -/
noncomputable def checkMlDsaPicoPc (img : BioCryptoImage) (minStack : Nat)
    (pc : BitVec 32) : Bool :=
  let ws := bioImageTextWords img
  let wIdx := pc.toNat / 4
  decide (pc.toNat % 2 = 0 ∧ wIdx + 1 < 1024) &&
  match ws[wIdx]? with
  | none => false
  | some w0 =>
    if pc.getLsbD 1 then
      match ws[wIdx + 1]? with
      | some w1 => checkMlDsaPicoBody img minStack pc (w0.extractLsb' 16 16)
          (w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16) w0
      | none => false
    else checkMlDsaPicoBody img minStack pc (w0.extractLsb' 0 16) w0 w0

private theorem bioReadWord32_imem_even {cid : CoreId} {img : BioCryptoImage}
    {sh : BioSharedState} {a w0 : BitVec 32}
    (hIm : BioImemLoaded img (sh.imems.get cid))
    (hEv : a.toNat % 2 = 0) (h1024 : a.toNat / 4 < 1024)
    (hw0 : (bioImageTextWords img)[a.toNat / 4]? = some w0) :
    bioReadWord32 cid sh a = w0 := by
  obtain ⟨hwi0, hval0⟩ := List.getElem?_eq_some_iff.mp hw0
  by_cases h4 : a.toNat % 4 = 0
  · have haEq : a = BitVec.ofNat 32 (4 * (a.toNat / 4)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := a.isLt
      omega
    rw [haEq, bioReadWord32_of_imemLoaded hIm hwi0 h1024, hval0]
  · have hmod2 : a.toNat % 4 = 2 := by omega
    have haEq : a = BitVec.ofNat 32 (4 * (a.toNat / 4) + 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := a.isLt
      omega
    let k0 := a.toNat / 4
    have h1 : BitVec.ofNat 32 (4 * k0 + 2) = (BitVec.ofNat 10 k0).zeroExtend 32 <<< 2 + 2#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : k0 < 2 ^ 10), Nat.mod_eq_of_lt (by omega : k0 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : k0 * 2 ^ 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * k0 + 2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : k0 * 2 ^ 2 + 2 < 2 ^ 32)]; omega
    have h2 : BitVec.ofNat 32 (4 * k0) = (BitVec.ofNat 10 k0).zeroExtend 32 <<< 2 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : k0 < 2 ^ 10), Nat.mod_eq_of_lt (by omega : k0 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : k0 * 2 ^ 2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * k0 < 2 ^ 32)]; omega
    have hsame : BitVec.ofNat 32 (4 * k0 + 2) &&& ~~~3#32 =
        BitVec.ofNat 32 (4 * k0) &&& ~~~3#32 := by
      rw [h1, h2]
      generalize BitVec.ofNat 10 k0 = w
      wnf_omega
    have h0 := bioReadWord32_of_imemLoaded hIm hwi0 h1024
    rw [haEq]
    unfold bioReadWord32 routeAddr at h0 ⊢
    rw [hsame]
    exact h0.trans hval0

/-- Bridge `checkMlDsaNoQuantaAt` to `NoQuantaRdAt`. -/
theorem noQuantaRdAt_of_check {cid : CoreId} {img : BioCryptoImage}
    {sh : BioSharedState} {a : BitVec 32}
    (hIm : BioImemLoaded img (sh.imems.get cid))
    (hchk : checkMlDsaNoQuantaAt img a = true) :
    NoQuantaRdAt cid sh a := by
  unfold checkMlDsaNoQuantaAt at hchk
  obtain ⟨hBnd, hBody⟩ := (Bool.and_eq_true _ _).mp hchk
  obtain ⟨hEv, h1024⟩ := of_decide_eq_true hBnd
  cases hw0 : (bioImageTextWords img)[a.toNat / 4]? with
  | none =>
    rw [hw0] at hBody
    cases hBody
  | some w0 =>
    rw [hw0] at hBody
    have hF := fetch_of_imemLoaded_at_pc hIm hEv (by omega) hw0
    have haAl : a &&& ~~~1#32 = a := by
      have h0 : a.getLsbD 0 = false := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
        simp [hEv]
      wnf_omega
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    cases hb1 : a.getLsbD 1 with
    | false =>
      rw [hb1] at hBody
      have hfu : bioFetchWord32 cid sh a = w0 := by rw [← haAl]; exact hF.2.1 hb1
      simp only [hfu, picoDecodeAll_eq_direct]
      unfold checkMlDsaNoQuantaWord at hBody
      simpa [Bool.and_eq_true, bne_iff_ne] using hBody
    | true =>
      rw [hb1] at hBody
      cases hw1 : (bioImageTextWords img)[a.toNat / 4 + 1]? with
      | none =>
        rw [hw1] at hBody
        cases hBody
      | some w1 =>
        rw [hw1] at hBody
        have hlo : bioFetchHalf cid sh a = w0.extractLsb' 16 16 := by rw [← haAl, hF.1, hb1]; rfl
        have hfu : bioFetchWord32 cid sh a = w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16 := by
          rw [← haAl]
          exact hF.2.2 w1 hb1 h1024 hw1
        cases h32 : ((w0.extractLsb' 16 16).extractLsb' 0 2 == 3#2) with
        | true =>
          have hne : ((w0.extractLsb' 16 16).extractLsb' 0 2 != 3#2) = false := by
            simp [bne, h32]
          simp only [h32, ↓reduceIte] at hBody
          simp only [hlo, hne, hfu, picoDecodeAll_eq_direct]
          unfold checkMlDsaNoQuantaWord at hBody
          simpa [Bool.and_eq_true, bne_iff_ne] using hBody
        | false =>
          have hne : ((w0.extractLsb' 16 16).extractLsb' 0 2 != 3#2) = true := by
            simp [bne, h32]
          simp only [h32, Bool.false_eq_true, ↓reduceIte] at hBody
          simp only [hlo, hne, picoDecodeAll_eq_direct]
          unfold checkMlDsaNoQuantaWord at hBody
          simpa [Bool.and_eq_true, bne_iff_ne] using hBody

private theorem picoDecodeDirect_zero_noIo :
    let d := picoDecodeDirect (decodeStage1Eval 0#32) (picoExpandRvc 0#32)
    d.decoded_rs1 ≠ 20#5 ∧ d.decoded_rs2 ≠ 20#5 ∧
    d.decoded_rs1 ≠ 30#5 ∧ d.decoded_rs2 ≠ 30#5 ∧
    d.decoded_rs1 ≠ 16#5 ∧ d.decoded_rs1 ≠ 17#5 ∧
    d.decoded_rs1 ≠ 18#5 ∧ d.decoded_rs1 ≠ 19#5 ∧
    d.decoded_rs2 ≠ 16#5 ∧ d.decoded_rs2 ≠ 17#5 ∧
    d.decoded_rs2 ≠ 18#5 ∧ d.decoded_rs2 ≠ 19#5 := by
  decide

/-- Prove `StepPrecondStream` at a single state `(c, sh)` from `checkMlDsaPicoPc img minStack c.pc`.
The stack-range bound `hSp` is only required when the fetched instruction is actually a `SW`. -/
theorem stepPrecondStream_of_check {cid : CoreId} {img : BioCryptoImage} {minStack : Nat}
    {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hIm : BioImemLoaded img (sh.imems.get cid))
    (hChk : checkMlDsaPicoPc img minStack c.pc = true)
    (hSp : ∀ d rs2 dst,
      bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      d.instr.op = .SW rs2 dst →
      minStack ≤ (c.regs.get Reg.sp).toNat ∧ (c.regs.get Reg.sp).toNat + 256 ≤ 0x1000) :
    StepPrecondStream cid c sh env := by
  unfold checkMlDsaPicoPc at hChk
  obtain ⟨hBnd, hBody⟩ := (Bool.and_eq_true _ _).mp hChk
  obtain ⟨hEv, h1024⟩ := of_decide_eq_true hBnd
  have hpcAl : c.pc &&& ~~~1#32 = c.pc := by
    have h0 : c.pc.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      simp [hEv]
    wnf_omega
  cases hw0 : (bioImageTextWords img)[c.pc.toNat / 4]? with
  | none =>
    rw [hw0] at hBody
    cases hBody
  | some w0 =>
    rw [hw0] at hBody
    have hF := fetch_of_imemLoaded_at_pc hIm hEv (by omega) hw0
    have hFetch : ∃ lo16 full32,
        bioFetchHalf cid sh (c.pc &&& ~~~1#32) = lo16 ∧
        bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = full32 ∧
        checkMlDsaPicoBody img minStack c.pc lo16 full32 w0 = true := by
      cases hb1 : c.pc.getLsbD 1 with
      | false =>
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hBody
        exact ⟨w0.extractLsb' 0 16, w0, by rw [hF.1, hb1]; rfl, hF.2.1 hb1, hBody⟩
      | true =>
        simp only [hb1, ↓reduceIte] at hBody
        cases hw1 : (bioImageTextWords img)[c.pc.toNat / 4 + 1]? with
        | none =>
          rw [hw1] at hBody
          cases hBody
        | some w1 =>
          rw [hw1] at hBody
          exact ⟨w0.extractLsb' 16 16, w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16,
            by rw [hF.1, hb1]; rfl, hF.2.2 w1 hb1 h1024 hw1, hBody⟩
    obtain ⟨lo16, full32, hlo, hfu, hBody'⟩ := hFetch
    unfold checkMlDsaPicoBody at hBody'
    unfold StepPrecondStream StepPrecond
    simp only [hnt, hnp, hlo, hfu, Bool.false_eq_true, ↓reduceIte]
    cases hdec : bioDecode lo16 full32 with
    | none =>
      rw [hdec] at hBody'
      obtain ⟨hb1f, hw0z⟩ := (Bool.and_eq_true _ _).mp hBody'
      have hb1 : c.pc.getLsbD 1 = false := by simpa using hb1f
      have hz : w0 = 0#32 := beq_iff_eq.mp hw0z
      have hfu0 : bioFetchWord32 cid sh c.pc = 0#32 := by rw [← hpcAl, hF.2.1 hb1, hz]
      have hlat : picoLatchedWord cid sh (c.pc &&& ~~~1#32) = 0#32 := by
        unfold picoLatchedWord
        simp only [hpcAl, hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hfu0]
      refine ⟨?_, trivial⟩
      rw [hlat, picoDecodeAll_eq_direct]
      exact picoDecodeDirect_zero_noIo
    | some d =>
      rw [hdec] at hBody'
      have h1 := (Bool.and_eq_true _ _).mp hBody'
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      have h3 := (Bool.and_eq_true _ _).mp h2.1
      have href := h3.1
      have hnqr := h3.2
      have hstOk := h2.2
      have hbrOk := h1.2
      refine ⟨⟨href, by rw [hpcAl]; exact noQuantaRdAt_of_check hIm hnqr, ?_⟩, ?_⟩
      · intro k rs1 rs2 imm64 hop
        rw [hop] at hstOk
        cases k with
        | sb | sh => cases hstOk
        | sw =>
          dsimp only [PicoStoreKind.toOp] at hstOk
          obtain ⟨hrs1, hIm0, hIm256, hNextLt⟩ := of_decide_eq_true hstOk
          subst hrs1
          have hSp := hSp d rs2 ⟨Reg.sp, .int64 imm64⟩ (by rw [hlo, hfu]; exact hdec) hop
          have hEvalSp : (buildKrakenEvalRegs cid c sh env d).get Reg.sp = c.regs.get Reg.sp := by
            simp only [buildKrakenEvalRegs]
            have h16 : ¬ (Reg.sp).toNat ≥ 16 := by decide
            have hbase : c.regs.toRegFile.get Reg.sp = c.regs.get Reg.sp :=
              BioRegs.toRegFile_get_lt16 c.regs (by decide)
            have hneOf : ∀ r : Reg, r.toNat ≥ 16 → r ≠ Reg.sp := fun r hr he => by
              rw [he] at hr
              exact h16 hr
            by_cases h1 : d.raddr1.toNat ≥ 16 <;> by_cases h2 : d.raddr2.toNat ≥ 16 <;>
              simp only [h1, h2, ↓reduceIte]
            · rw [RegFile.get_set_of_ne _ (hneOf _ h2), RegFile.get_set_of_ne _ (hneOf _ h1), hbase]
            · rw [RegFile.get_set_of_ne _ (hneOf _ h1), hbase]
            · rw [RegFile.get_set_of_ne _ (hneOf _ h2), hbase]
            · exact hbase
          have hImmNat : (imm64.toBitVec.setWidth 32).toNat = imm64.toInt.toNat := by
            have h1 : imm64.toBitVec.toInt = imm64.toInt := rfl
            have h2 : imm64.toBitVec.toNat < 2 ^ 64 := imm64.toBitVec.isLt
            simp only [BitVec.toInt] at h1
            simp only [BitVec.toNat_setWidth]
            split at h1 <;> omega
          have hAddrGe : minStack ≤ (c.regs.get Reg.sp + imm64.toBitVec.setWidth 32).toNat ∧
              (c.regs.get Reg.sp + imm64.toBitVec.setWidth 32).toNat < 0x1000 := by
            rw [BitVec.toNat_add, hImmNat]
            have := (c.regs.get Reg.sp).isLt
            omega
          have hWrDiff : ∀ a : BitVec 32, a.toNat + 4 ≤ minStack →
              bioReadWord32 cid (bioWriteWord32 cid (popMaskedFifos sh (bioFifoRdMask d))
                ((buildKrakenEvalRegs cid c sh env d).get Reg.sp + imm64.toBitVec.setWidth 32)
                ((buildKrakenEvalRegs cid c sh env d).get rs2)) a =
              bioReadWord32 cid (popMaskedFifos sh (bioFifoRdMask d)) a := by
            intro a ha
            rw [hEvalSp]
            have hRtLoc : ∀ x : BitVec 32, x.toNat < 0x1000 →
                routeAddr (popMaskedFifos sh (bioFifoRdMask d)).filter x =
                  .localRam ((x &&& ~~~3#32).extractLsb' 2 10) := fun x hx => by
              unfold routeAddr
              have htop : (x &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
              simp only [htop, beq_self_eq_true, ↓reduceIte]
            have hIdxNe : ((a &&& ~~~3#32).extractLsb' 2 10) ≠
                (((c.regs.get Reg.sp + imm64.toBitVec.setWidth 32) &&& ~~~3#32).extractLsb' 2 10)
                  := by
              intro heq
              have htn := congrArg BitVec.toNat heq
              have h1 : ((a &&& ~~~3#32).extractLsb' 2 10).toNat = a.toNat / 4 := by
                have : a.toNat < 0x1000 := by omega
                wnf_omega
              have h2 : (((c.regs.get Reg.sp + imm64.toBitVec.setWidth 32) &&&
                ~~~3#32).extractLsb' 2 10).toNat =
                  (c.regs.get Reg.sp + imm64.toBitVec.setWidth 32).toNat / 4 := by
                have := hAddrGe.2
                wnf_omega
              rw [h1, h2] at htn
              omega
            unfold bioReadWord32 bioWriteWord32 bioWriteMasked
            rw [hRtLoc _ hAddrGe.2]
            dsimp only
            rw [hRtLoc _ (by omega)]
            simp only [Vec4.get_set_same, WordMem.writeMasked,
              show (15#4 == 0#4) = false by decide, Bool.false_eq_true, ↓reduceIte]
            exact WordMem.readWord_writeWord_ne _ hIdxNe.symm _
          rw [hpcAl]
          have hnpNat : (c.pc + BitVec.ofNat 32 d.size).toNat + 8 ≤ minStack := hNextLt
          refine ⟨hWrDiff _ (by omega), hWrDiff _ ?_, hWrDiff _ ?_⟩
          · rw [BitVec.toNat_add]
            simp only [BitVec.toNat_ofNat]
            omega
          · rw [BitVec.toNat_add]
            simp only [BitVec.toNat_ofNat]
            omega
      · intro k rs1 rs2 imm64 hop _
        rw [hop] at hbrOk
        rw [hpcAl]
        cases k <;> dsimp only [PicoBranchKind.toOp] at hbrOk <;> (
          obtain ⟨hTgt, hHi⟩ := (Bool.and_eq_true _ _).mp hbrOk
          refine ⟨noQuantaRdAt_of_check hIm hTgt, fun ht1 => ?_⟩
          simp only [ht1, ↓reduceIte] at hHi
          cases hwn : (bioImageTextWords img)[(c.pc + BitVec.ofNat 32 d.size).toNat / 4]? with
          | none =>
            rw [hwn] at hHi
            cases hHi
          | some wn =>
            rw [hwn] at hHi
            have hsz24 : d.size = 2 ∨ d.size = 4 := (bioDecode_spec hdec).2.2.1
            have hEvN : (c.pc + BitVec.ofNat 32 d.size).toNat % 2 = 0 := by
              rw [BitVec.toNat_add]
              simp only [BitVec.toNat_ofNat]
              rcases hsz24 with hs | hs <;> (rw [hs]; omega)
            have hNextLt : (c.pc + BitVec.ofNat 32 d.size).toNat / 4 < 1024 := by
              have := c.pc.isLt
              rw [BitVec.toNat_add]
              simp only [BitVec.toNat_ofNat]
              rcases hsz24 with hs | hs <;> (rw [hs]; omega)
            rw [bioReadWord32_imem_even hIm hEvN hNextLt hwn]
            unfold NoQuantaRdWord
            rw [picoDecodeAll_eq_direct]
            unfold checkMlDsaNoQuantaWord at hHi
            simpa [Bool.and_eq_true, bne_iff_ne] using hHi)

/-- **Generic `CoreIoExec` → Fabricated `1,202`-FF Quartz `qPicoRv32` Lifter (Stalled/Trapped
End):**
Lifts ANY clock-polymorphic `n`-step `CoreIoExec` family whose terminal state `(c₁, sh₁)` is
step-idempotent (trapped OR blocked waiting on an event) and satisfies `StepPrecondStream` onto
`runPicoCoreStream` + `CoreBoundaryRel` under arbitrary `BusLive readys` wait states. -/
theorem coreIoExec_to_qPicoRv32_of_stalled {cid : CoreId} {n : Nat}
    {Post : BioCoreState → BioSharedState → Prop}
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel cid q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c₁ sh₁ ops pcs,
        CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs ∧
        (∀ e, e.quantum = false →
          (stepCore cid c₁ sh₁ e).1 = c₁ ∧ (stepCore cid c₁ sh₁ e).2.1 = sh₁ ∧
          StepPrecondStream cid c₁ sh₁ e) ∧
        Post c₁ sh₁)
    (hPreAt : ∀ (clks : List (BitVec 30)) (k : Nat) (t : Nat),
      clks.length = n → k < n →
      let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
      StepPrecondStream cid ck shk (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps cid c₀ sh₀ stepEnvs
      runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧ Post c' sh' := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List (BitVec 30)),
      k ≤ n ∧ pre.length = k ∧ bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs pre) = (c, sh)
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreL, hrun⟩
    by_cases hlt : k < n
    · let full := pre ++ List.replicate (n - k) 0#30
      have htk : full.take k = pre := by simp [full, ← hpreL]
      have hsp := hPreAt full k t (by simp [full, hpreL]; omega) hlt
      rw [htk, hrun] at hsp
      exact hsp
    · have hkEq : pre.length = n := by omega
      obtain ⟨c', sh', _, _, hIo, hStall, _⟩ := hExec pre hkEq
      have hEq := hIo.run_eq
      rw [hrun] at hEq
      cases hEq
      exact (hStall (envs t) (hNoQEnv t)).2.2
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨k, pre, hkLe, hpreL, hrun⟩
    dsimp only
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : k < n
    · refine ⟨k + 1, pre ++ [e.clkCount], by omega, by simp [hpreL], ?_⟩
      have hEnv1 : nonQuantumEnvs (pre ++ [e.clkCount]) = nonQuantumEnvs pre ++ [e] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        congr 2
        dsimp only [e]
        rw [hNoQEnv tWb]
      rw [hEnv1, bioCoreSteps_append, hrun]
      rfl
    · have hkEq : pre.length = n := by omega
      obtain ⟨c', sh', _, _, hIo, hStall, _⟩ := hExec pre hkEq
      have hEq := hIo.run_eq
      rw [hrun] at hEq
      cases hEq
      have hs := hStall e (hNoQEnv tWb)
      rw [hs.1, hs.2.1]
      exact ⟨n, pre, Nat.le_refl _, hkEq, hrun⟩
  exact KrakenKit.coreIoExec_to_qPicoRv32 cid q₀ c₀ sh₀ envs readys t₀ n hLive hRel hNoQEnv
    Inv Post ⟨0, [], Nat.zero_le _, rfl, rfl⟩ hInvPre hInvNext
    (fun clks hcl =>
      let ⟨c₁, sh₁, ops, pcs, hIo, _, hP⟩ := hExec clks hcl
      ⟨c₁, sh₁, ops, pcs, hIo, hP⟩)

/-- **Generic `CoreIoExec` → Fabricated `1,202`-FF Quartz `qPicoRv32` Lifter (Trapped End):**
Lifts ANY clock-polymorphic `n`-step `CoreIoExec` family ending in `c₁.trapped = true` onto
`runPicoCoreStream` + `CoreBoundaryRel` under arbitrary `BusLive readys` wait states. -/
theorem coreIoExec_to_qPicoRv32_of_trapped {cid : CoreId} {n : Nat}
    {Post : BioCoreState → BioSharedState → Prop}
    (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel cid q₀ c₀ sh₀)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c₁ sh₁ ops pcs,
        CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs ∧ c₁.trapped = true ∧ Post c₁ sh₁)
    (hPreAt : ∀ (clks : List (BitVec 30)) (k : Nat) (t : Nat),
      clks.length = n → k < n →
      let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
      StepPrecondStream cid ck shk (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
      let (c', sh') := bioCoreSteps cid c₀ sh₀ stepEnvs
      runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧ c'.trapped = true ∧ Post c' sh' := by
  exact coreIoExec_to_qPicoRv32_of_stalled q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQEnv
    (Post := fun c sh => c.trapped = true ∧ Post c sh)
    (fun clks hcl =>
      let ⟨c₁, sh₁, ops, pcs, hIo, hTr, hP⟩ := hExec clks hcl
      ⟨c₁, sh₁, ops, pcs, hIo, fun e _ => by
        rw [stepCore_trapped_idempotent_obs cid c₁ sh₁ e hTr]
        exact ⟨rfl, rfl, by unfold StepPrecondStream StepPrecond; simp [hTr]⟩, hTr, hP⟩)
    hPreAt

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
