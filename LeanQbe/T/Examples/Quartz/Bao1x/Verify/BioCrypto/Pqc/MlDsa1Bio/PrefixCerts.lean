/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.PicoLift
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Compositional Prefix Invariants, 12-Binary `ObsCt` + `qPicoRv32` Certificates, 4-Core Batch-4 /
Mode B, and Zero-Kraken Subroutine Lifts

Provides:
1. `coreIoExec_obs_and_pico_of_cert`: unified prefix-invariant lifter deriving BOTH exact full
   `(pc, memAccess, status)` CT (`mldsaCoreObsTrace = expected`) AND `StepPrecondStream` at every
   prefix step directly from `CoreIoExec` + static kernel certificates.
2. Static kernel certificates (`decide +kernel`) for ALL **12** ML-DSA 1-BIO binaries (`w6_dz_1bio`,
   `resident_1bio_v6`, `w7_k0`, `w7_k1`, `w6_p0` Phase 1 & Phase 2, `w6_p1`).
3. 4-core parallel Batch-4 `BioSystemSteps` (`w6_dz_1bio_batch4_bioSystemSteps`,
   `resident_1bio_v6_batch4_bioSystemSteps`) and live 4-core Mode B `BioSystemSteps` with genuine
   2-core `w6_p0 ↔ w6_p1` `x18 + ev2 + ev28` handshake (`bio_only_modeB_4core_bioSystemSteps`).
4. Zero-Kraken-TCB `bioCoreSteps` lifts of the 4 landed ML-DSA arithmetic subroutines
   (`resident_1bio_v6_montRedOne_bioCoreSteps`, `resident_1bio_v6_r4_ct3_bioCoreSteps`,
   `resident_1bio_v6_r4_gs3_bioCoreSteps`, `w6_dz_1bio_batch6_check_bioCoreSteps`).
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

/-! ## 1. Unified Prefix-Invariant Lifter (`ObsCt` + `StepPrecondStream`) -/

/-- Static check that `pc` in `img` does not decode to a store (`SB`/`SH`/`SW`). -/
noncomputable def checkMlDsaNoStorePc (img : BioCryptoImage) (pc : BitVec 32) : Bool :=
  let ws := bioImageTextWords img
  let wIdx := pc.toNat / 4
  decide (pc.toNat % 2 = 0 ∧ wIdx + 1 < 1024) &&
  match ws[wIdx]? with
  | none => false
  | some w0 =>
    let lo16 := if pc.getLsbD 1 then w0.extractLsb' 16 16 else w0.extractLsb' 0 16
    let full32? :=
      if pc.getLsbD 1 then
        match ws[wIdx + 1]? with
        | some w1 => some (w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16)
        | none => none
      else some w0
    match full32? with
    | none => false
    | some full32 =>
      match bioDecode lo16 full32 with
      | none => true
      | some d =>
        match d.instr.op with
        | .SB _ _ | .SH _ _ | .SW _ _ => false
        | _ => true

private theorem applyDeviceWrite_pendingWb_obs (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) (v : BitVec 32) :
    (applyDeviceWrite c sh rd v).1.pendingWb = c.pendingWb := by
  unfold applyDeviceWrite
  cases rd <;> rfl

private theorem stepCore_pendingWb_none_of_pc_ne {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {e : BioCoreEnv}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hne : (stepCore cid c sh e).1.pc ≠ c.pc) :
    (stepCore cid c sh e).1.pendingWb = none := by
  unfold stepCore at hne ⊢
  simp only [hnt, hnp, Bool.false_eq_true, ↓reduceIte] at hne ⊢
  repeat (split at hne <;> try simp_all [applyDeviceWrite_pendingWb_obs])

private theorem applyDeviceWrite_imem_obs (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (rd : Reg) (v : BitVec 32) :
    (applyDeviceWrite c sh rd v).2.imems.get cid = sh.imems.get cid := by
  unfold applyDeviceWrite
  cases rd <;> rfl

private theorem evalSp_of_buildKraken (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (d : DecodedBioInstr) :
    (buildKrakenEvalRegs cid c sh e d).get Reg.sp = c.regs.get Reg.sp := by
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

private theorem noStore_of_checkMlDsaNoStorePc {cid : CoreId} {img : BioCryptoImage}
    {c : BioCoreState} {sh : BioSharedState}
    (hIm : BioImemLoaded img (sh.imems.get cid))
    (hns : checkMlDsaNoStorePc img c.pc = true) :
    ∀ d rs2 dst,
      bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      d.instr.op ≠ .SW rs2 dst := by
  unfold checkMlDsaNoStorePc at hns
  obtain ⟨hBnd, hBody⟩ := (Bool.and_eq_true _ _).mp hns
  obtain ⟨hEv, h1024⟩ := of_decide_eq_true hBnd
  cases hw0 : (bioImageTextWords img)[c.pc.toNat / 4]? with
  | none =>
    rw [hw0] at hBody
    cases hBody
  | some w0 =>
    simp only [hw0] at hBody
    have hF := fetch_of_imemLoaded_at_pc hIm hEv (by omega) hw0
    intro d rs2 dst hdec hop
    cases hb1 : c.pc.getLsbD 1 with
    | false =>
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hBody
      have hlo : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = w0.extractLsb' 0 16 := by
        rw [hF.1, hb1]
        rfl
      rw [hlo, hF.2.1 hb1] at hdec
      simp only [hdec, hop] at hBody
      cases hBody
    | true =>
      simp only [hb1, ↓reduceIte] at hBody
      cases hw1 : (bioImageTextWords img)[c.pc.toNat / 4 + 1]? with
      | none =>
        simp only [hw1] at hBody
        cases hBody
      | some w1 =>
        simp only [hw1] at hBody
        have hlo : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = w0.extractLsb' 16 16 := by
          rw [hF.1, hb1]
          rfl
        rw [hlo, hF.2.2 w1 hb1 h1024 hw1] at hdec
        simp only [hdec, hop] at hBody
        cases hBody

private theorem mem_loadInt_empty_obs (addr : BitVec 32) (mw : MemWidth) :
    _root_.Mem.loadInt (∅ : _root_.Mem 32) addr mw.bytes = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases mw <;> simp [List.range, List.range.loop]

private theorem evalBioEffects_require_access_obs {cid : CoreId} {shared : BioSharedState}
    {addr : BitVec 32} {mw : MemWidth} {k : Unit → Kraken.RISCV.Effects 32} :
    evalBioEffects cid shared (Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 mw.bytes) k) = evalBioEffects cid shared (k ()) ∧
    evalBioEffects cid shared (Kraken.require_access .require_write_access addr
        (BitVec.ofNat 32 mw.bytes) k) = evalBioEffects cid shared (k ()) := by
  unfold Kraken.require_access
  dsimp only
  by_cases hw : (addr.toFin.castSucc : Nat) + (BitVec.ofNat 32 mw.bytes).toNat ≤ 2 ^ 32
  · simp only [hw, ↓reduceDIte]
    exact ⟨rfl, rfl⟩
  · simp only [hw, ↓reduceDIte]
    exact ⟨rfl, rfl⟩

private theorem evalBioEffects_load_shared (cid : CoreId) (sh : BioSharedState)
    (s : MachineData 32) (addr : BitVec 32) (mw : MemWidth)
    (ret : mw.type → MachineData 32 → Kraken.RISCV.Effects 32)
    (hdmem : s.dmem = ∅)
    (hret : ∀ v st' sh', evalBioEffects cid sh (ret v { s with dmem := ∅ }) = some (st', sh') →
      sh' = sh)
    {st' sh'} (he : evalBioEffects cid sh (s.load addr mw ret) = some (st', sh')) :
    sh' = sh := by
  unfold MachineData.load at he
  cases h : Kraken.RISCV.isAligned mw addr with
  | false =>
    rw [h] at he
    cases he
  | true =>
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdmem] at he
    rw [evalBioEffects_require_access_obs.1, mem_loadInt_empty_obs] at he
    cases mw <;> exact hret _ _ _ he

private theorem execBioDatapath_nonStore_shared (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc : BitVec 32) (d : DecodedBioInstr)
    (hsup : isBioSupportedOp d.instr.op = true)
    (npc : BitVec 32) (val? : Option (BitVec 32)) (sh1 : BioSharedState)
    (hns : ∀ rs2 dst, d.instr.op ≠ .SB rs2 dst ∧ d.instr.op ≠ .SH rs2 dst ∧
      d.instr.op ≠ .SW rs2 dst)
    (hex : execBioDatapath cid sh rf pc d = some (npc, val?, sh1)) :
    sh1 = sh := by
  unfold execBioDatapath execBioDatapathOp at hex
  generalize hop : d.instr.op = op at hsup hex hns
  cases op with
  | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | FENCE _ _ =>
    dsimp only [Operation.interp, evalBioEffects] at hex
    cases hex
    rfl
  | BEQ rs1 rs2 _ =>
    dsimp only [Operation.interp] at hex
    by_cases hc : (rf.get rs1 == rf.get rs2) = true <;>
      (simp only [hc, Bool.false_eq_true, ↓reduceIte, evalBioEffects] at hex; cases hex; rfl)
  | BNE rs1 rs2 _ =>
    dsimp only [Operation.interp] at hex
    by_cases hc : (rf.get rs1 != rf.get rs2) = true <;>
      (simp only [hc, Bool.false_eq_true, ↓reduceIte, evalBioEffects] at hex; cases hex; rfl)
  | BLT rs1 rs2 _ | BGE rs1 rs2 _ =>
    dsimp only [Operation.interp] at hex
    by_cases hc : (rf.get rs1).slt (rf.get rs2) = true <;>
      (simp only [hc, Bool.false_eq_true, ↓reduceIte, evalBioEffects] at hex; cases hex; rfl)
  | BLTU rs1 rs2 _ | BGEU rs1 rs2 _ =>
    dsimp only [Operation.interp] at hex
    by_cases hc : (rf.get rs1).ult (rf.get rs2) = true <;>
      (simp only [hc, Bool.false_eq_true, ↓reduceIte, evalBioEffects] at hex; cases hex; rfl)
  | SLLI _ _ shamt | SRLI _ _ shamt | SRAI _ _ shamt =>
    dsimp only [Operation.interp, Config.bits, Xlen.bits] at hex
    by_cases hlt : shamt < 32
    · simp only [hlt] at hex
      cases hex
      rfl
    · simp only [hlt] at hex
      cases hex
  | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
    dsimp only [Operation.interp] at hex
    cases he : evalBioEffects cid sh _ with
    | some p =>
      rcases p with ⟨st', sh'⟩
      rw [he] at hex
      cases hex
      exact evalBioEffects_load_shared cid sh _ _ _ _ rfl (fun _ _ _ h => by
        dsimp only [MachineData.setReg, evalBioEffects] at h
        cases h
        rfl) he
    | none =>
      rw [he] at hex
      dsimp only [execMisalignedFallback] at hex
      cases hex
      try rfl
  | SB rs2 dst => exact absurd rfl (hns rs2 dst).1
  | SH rs2 dst => exact absurd rfl (hns rs2 dst).2.1
  | SW rs2 dst => exact absurd rfl (hns rs2 dst).2.2
  | _ => exact Bool.noConfusion hsup

private theorem execBioDatapath_sw_shared (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc : BitVec 32) (d : DecodedBioInstr)
    (rs2 : Reg) (imm : Int64)
    (hop : d.instr.op = .SW rs2 ⟨Reg.sp, .int64 imm⟩)
    {npc val? sh1} (hex : execBioDatapath cid sh rf pc d = some (npc, val?, sh1)) :
    sh1 = bioWriteWord32 cid sh (rf.get Reg.sp + imm.toBitVec.setWidth 32) (rf.get rs2) := by
  unfold execBioDatapath execBioDatapathOp at hex
  rw [hop] at hex
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, Config.bits, Xlen.bits,
    MachineData.store] at hex
  cases hal : Kraken.RISCV.isAligned .W32 (rf.get Reg.sp + BitVec.setWidth 32 imm.toBitVec) with
  | true =>
    simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
    rw [evalBioEffects_require_access_obs.2, mem_loadInt_empty_obs] at hex
    dsimp only [evalBioEffects] at hex
    cases hex
    rfl
  | false =>
    simp only [hal, Bool.not_false, ↓reduceIte, evalBioEffects, execMisalignedFallback,
      MemExpr.eval, ConstExpr.interp!] at hex
    cases hex
    rfl

private theorem stepCore_imemLoaded_of_check {cid : CoreId} {img : BioCryptoImage}
    {minStack : Nat} {c : BioCoreState} {sh : BioSharedState} {e : BioCoreEnv}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hIm : BioImemLoaded img (sh.imems.get cid))
    (hChk : checkMlDsaPicoPc img minStack c.pc = true)
    (hTxtLe : 4 * (bioImageTextWords img).length ≤ minStack)
    (hSp : ∀ d rs2 dst,
      bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      d.instr.op = .SW rs2 dst →
      minStack ≤ (c.regs.get Reg.sp).toNat ∧ (c.regs.get Reg.sp).toNat + 256 ≤ 0x1000) :
    BioImemLoaded img ((stepCore cid c sh e).2.1.imems.get cid) := by
  have hChk0 := hChk
  unfold checkMlDsaPicoPc at hChk0
  obtain ⟨hBnd, hBody⟩ := (Bool.and_eq_true _ _).mp hChk0
  obtain ⟨hEv, h1024⟩ := of_decide_eq_true hBnd
  cases hw0 : (bioImageTextWords img)[c.pc.toNat / 4]? with
  | none =>
    rw [hw0] at hBody
    cases hBody
  | some w0 =>
    simp only [hw0] at hBody
    have hF := fetch_of_imemLoaded_at_pc hIm hEv (by omega) hw0
    have hBodyFetch : checkMlDsaPicoBody img minStack c.pc
        (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) w0 = true := by
      cases hb1 : c.pc.getLsbD 1 with
      | false =>
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hBody
        have hlo : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = w0.extractLsb' 0 16 := by
          rw [hF.1, hb1]
          rfl
        rw [hlo, hF.2.1 hb1]
        exact hBody
      | true =>
        simp only [hb1, ↓reduceIte] at hBody
        cases hw1 : (bioImageTextWords img)[c.pc.toNat / 4 + 1]? with
        | none =>
          simp only [hw1] at hBody
          cases hBody
        | some w1 =>
          simp only [hw1] at hBody
          have hlo : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = w0.extractLsb' 16 16 := by
            rw [hF.1, hb1]
            rfl
          rw [hlo, hF.2.2 w1 hb1 h1024 hw1]
          exact hBody
    unfold stepCore
    simp only [hnt, hnp, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hIm
    · next d hdec =>
      have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := hdec
      split
      · exact hIm
      · unfold checkMlDsaPicoBody at hBodyFetch
        rw [hdec'] at hBodyFetch
        have h1 := (Bool.and_eq_true _ _).mp hBodyFetch
        have h2 := (Bool.and_eq_true _ _).mp h1.1
        have hstOk := h2.2
        have hImAfterMem : ∀ npc val? sh1,
            execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh e d) (c.pc &&& 0xFFFFFFFE#32) d =
              some (npc, val?, sh1) →
            BioImemLoaded img (sh1.imems.get cid) := by
          intro npc val? sh1 hex
          have hPopIm : (popMaskedFifos sh (bioFifoRdMask d)).imems.get cid = sh.imems.get cid :=
            rfl
          by_cases hst : (∃ rs2 dst, d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨
              d.instr.op = .SW rs2 dst)
          · rcases hst with ⟨rs2, dst, hop | hop | hop⟩
            · rw [hop] at hstOk
              cases hstOk
            · rw [hop] at hstOk
              cases hstOk
            · rw [hop] at hstOk
              cases dst with
              | mk base ofs =>
                cases ofs with
                | int64 imm =>
                  dsimp only at hstOk
                  obtain ⟨hbase, hIm0, hIm256, _⟩ := of_decide_eq_true hstOk
                  subst hbase
                  have hSh1 := execBioDatapath_sw_shared cid _ _ _ d rs2 imm hop hex
                  rw [hSh1]
                  have hSpB := hSp d rs2 ⟨Reg.sp, .int64 imm⟩ hdec' hop
                  have hImmNat : (imm.toBitVec.setWidth 32).toNat = imm.toInt.toNat := by
                    have h1 : imm.toBitVec.toInt = imm.toInt := rfl
                    have h2 : imm.toBitVec.toNat < 2 ^ 64 := imm.toBitVec.isLt
                    simp only [BitVec.toInt] at h1
                    simp only [BitVec.toNat_setWidth]
                    split at h1 <;> omega
                  have hAddr := evalSp_of_buildKraken cid c sh e d
                  have hAddrB : minStack ≤ (c.regs.get Reg.sp + imm.toBitVec.setWidth 32).toNat ∧
                      (c.regs.get Reg.sp + imm.toBitVec.setWidth 32).toNat < 0x1000 := by
                    rw [BitVec.toNat_add, hImmNat]
                    have := (c.regs.get Reg.sp).isLt
                    omega
                  intro i hi
                  unfold bioWriteWord32 bioWriteMasked
                  rw [hAddr]
                  cases hrt : routeAddr (popMaskedFifos sh (bioFifoRdMask d)).filter
                      (c.regs.get Reg.sp + imm.toBitVec.setWidth 32) with
                  | localRam widx =>
                    dsimp only
                    rw [Vec4.get_set_same, hPopIm]
                    have hwEq : widx = (((c.regs.get Reg.sp + imm.toBitVec.setWidth 32) &&&
                        ~~~3#32).extractLsb' 2 10) := by
                      unfold routeAddr at hrt
                      have htop : ((c.regs.get Reg.sp + imm.toBitVec.setWidth 32) &&&
                          ~~~3#32).extractLsb' 28 4 = 0#4 := by
                        have := hAddrB.2
                        wnf_omega
                      simp only [htop, beq_self_eq_true, ↓reduceIte] at hrt
                      cases hrt
                      rfl
                    have hne : widx ≠ BitVec.ofNat 10 i := by
                      rw [hwEq]
                      intro heq
                      have htn := congrArg BitVec.toNat heq
                      have h1 : (((c.regs.get Reg.sp + imm.toBitVec.setWidth 32) &&&
                          ~~~3#32).extractLsb' 2 10).toNat =
                          (c.regs.get Reg.sp + imm.toBitVec.setWidth 32).toNat / 4 := by
                        have := hAddrB.2
                        wnf_omega
                      rw [h1, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : i < 2 ^ 10)] at htn
                      omega
                    unfold WordMem.writeMasked
                    split
                    · exact hIm i hi
                    · rw [WordMem.readWord_writeWord_ne _ hne]
                      exact hIm i hi
                  | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped => exact hIm i hi
                | _ => cases hstOk
          · have hns : ∀ rs2 dst, d.instr.op ≠ .SB rs2 dst ∧ d.instr.op ≠ .SH rs2 dst ∧
                d.instr.op ≠ .SW rs2 dst := fun rs2 dst =>
              ⟨fun h => hst ⟨rs2, dst, .inl h⟩,
               fun h => hst ⟨rs2, dst, .inr (.inl h)⟩,
               fun h => hst ⟨rs2, dst, .inr (.inr h)⟩⟩
            rw [execBioDatapath_nonStore_shared _ _ _ _ _ (bioDecode_spec hdec').1 _ _ _ hns hex,
              hPopIm]
            exact hIm
        split
        · exact hIm
        · next npc val? sh1 hex =>
          have hIm1 := hImAfterMem npc val? sh1 hex
          split
          · split
            · intro i hi
              rw [applyDeviceWrite_imem_obs]
              exact hIm1 i hi
            · split
              · exact hIm1
              · exact hIm
          · exact hIm1

/-- **Unified `CoreIoExec` → Full `(pc, memAccess, status)` CT + `qPicoRv32` Prefix Lifter:**
From a single `CoreIoExec` plus static kernel certificates (`checkMlDsaObsTrace`,
`checkMlDsaPicoPc`, `checkMlDsaNoStorePc`), derives BOTH:
1. Exact constant-time observation trace `mldsaCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) =
   expected`, AND
2. `StepPrecondStream cid ck shk env` at EVERY prefix step `k < clks.length` and ANY `env`. -/
theorem coreIoExec_obs_and_pico_of_cert {cid : CoreId} {img : BioCryptoImage}
    {initSp : BitVec 32} {minStack spStartIdx : Nat} {endsTrapped : Bool}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {ops : List BioIoOp} {pcs : List (BitVec 32)}
    {expected : List MlDsaObsStep}
    (hExec : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs)
    (hIm₀ : BioImemLoaded img (sh₀.imems.get cid))
    (hNp₀ : c₀.pendingWb = none)
    (hCert : checkMlDsaObsTrace img initSp spStartIdx pcs endsTrapped = some expected)
    (hPicoAll : pcs.all (checkMlDsaPicoPc img minStack) = true)
    (hNoStPre : (pcs.take spStartIdx).all (checkMlDsaNoStorePc img) = true)
    (hTxtLe : 4 * (bioImageTextWords img).length ≤ minStack)
    (hSpBounds : minStack ≤ initSp.toNat ∧ initSp.toNat + 256 ≤ 0x1000)
    (hSpAt : spStartIdx < clks.length →
      (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take spStartIdx))).1.regs.get Reg.sp = initSp)
    (hEnd : if endsTrapped then c₁.trapped = true
            else ∀ hne : pcs ≠ [], c₁.pc ≠ pcs.getLast hne) :
    mldsaCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) = expected ∧
    (∀ k, k < clks.length → ∀ env : BioCoreEnv,
      let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
      StepPrecondStream cid ck shk env) := by
  have hPicoAt : ∀ k (hk : k < clks.length),
      checkMlDsaPicoPc img minStack (pcs[k]'(by rw [hExec.pcs_len]; exact hk)) = true := by
    intro k hk
    exact (List.all_eq_true.mp hPicoAll) _ (List.getElem_mem (by rw [hExec.pcs_len]; exact hk))
  have hNoStAt : ∀ k (hk : k < clks.length), k < spStartIdx →
      checkMlDsaNoStorePc img (pcs[k]'(by rw [hExec.pcs_len]; exact hk)) = true := by
    intro k hk hlt
    have hkT : k < (pcs.take spStartIdx).length := by
      simp [hExec.pcs_len]
      omega
    have hmem : (pcs.take spStartIdx)[k]'hkT ∈ pcs.take spStartIdx := List.getElem_mem hkT
    have hEq : (pcs.take spStartIdx)[k]'hkT = pcs[k]'(by rw [hExec.pcs_len]; exact hk) :=
      List.getElem_take
    rw [← hEq]
    exact (List.all_eq_true.mp hNoStPre) _ hmem
  have hObsPcNe : ∀ k (hk : k + 1 < clks.length),
      pcs[k]'(by rw [hExec.pcs_len]; omega) ≠ pcs[k + 1]'(by rw [hExec.pcs_len]; exact hk) := by
    have hGo : ∀ idx (ps : List (BitVec 32)) os,
        checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped idx ps = some os →
        ∀ j (hj : j + 1 < ps.length), ps[j]'(by omega) ≠ ps[j + 1]'hj := by
      intro idx ps
      induction ps generalizing idx with
      | nil =>
        intro _ _ _ hj
        simp at hj
      | cons p rest ih =>
        cases rest with
        | nil =>
          intro _ _ _ hj
          simp at hj
        | cons p' tl =>
          intro os h j hj
          unfold checkMlDsaObsTraceGo at h
          by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024 ∧ p ≠ p'
          · rw [decide_eq_true hok] at h
            cases hm : mldsaExpectedObsAt img initSp p (idx < spStartIdx) .stepped with
            | none =>
              rw [hm] at h
              cases h
            | some o =>
              rw [hm] at h
              cases hma : (decide (idx < spStartIdx) && o.memAccess.isSome) with
              | true => simp [hma] at h
              | false =>
                simp only [hma, Bool.false_eq_true, ↓reduceIte] at h
                cases hg : checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped (idx + 1)
                    (p' :: tl) with
                | none =>
                  rw [hg] at h
                  cases h
                | some otl =>
                  cases j with
                  | zero => exact hok.2.2
                  | succ j' => exact ih (idx + 1) otl hg j' (by simpa using hj)
          · rw [decide_eq_false hok] at h
            cases h
    intro k hk
    exact hGo 0 pcs expected hCert k (by rw [hExec.pcs_len]; exact hk)
  have hSpStepCert : ∀ k (hk : k < clks.length), spStartIdx ≤ k →
      ∀ (ck : BioCoreState) (shk : BioSharedState),
        ck.trapped = false → ck.pendingWb = none →
        ck.pc = pcs[k]'(by rw [hExec.pcs_len]; exact hk) →
        BioImemLoaded img (shk.imems.get cid) →
        ∀ e, (stepCore cid ck shk e).1.regs.get Reg.sp = ck.regs.get Reg.sp := by
    have hGoSp : ∀ idx (ps : List (BitVec 32)) os,
        checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped idx ps = some os →
        ∀ j (hj : j < ps.length), spStartIdx ≤ idx + j →
          ∃ st o, mldsaExpectedObsAt img initSp ps[j] false st = some o := by
      intro idx ps
      induction ps generalizing idx with
      | nil =>
        intro _ _ _ hj
        simp at hj
      | cons p rest ih =>
        cases rest with
        | nil =>
          intro os h j hj hge
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          unfold checkMlDsaObsTraceGo at h
          by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024
          · rw [decide_eq_true hok, decide_eq_false (by omega : ¬ (idx < spStartIdx))] at h
            dsimp only at h
            cases hm : mldsaExpectedObsAt img initSp p false
                (if endsTrapped then .trapped else .stepped) with
            | none =>
              rw [hm] at h
              cases h
            | some o => exact ⟨_, o, hm⟩
          · rw [decide_eq_false hok] at h
            cases h
        | cons p' tl =>
          intro os h j hj hge
          unfold checkMlDsaObsTraceGo at h
          by_cases hok : p.toNat % 2 = 0 ∧ p.toNat / 4 + 1 < 1024 ∧ p ≠ p'
          · rw [decide_eq_true hok] at h
            cases hm : mldsaExpectedObsAt img initSp p (idx < spStartIdx) .stepped with
            | none =>
              rw [hm] at h
              cases h
            | some o =>
              rw [hm] at h
              cases hma : (decide (idx < spStartIdx) && o.memAccess.isSome) with
              | true => simp [hma] at h
              | false =>
                simp only [hma, Bool.false_eq_true, ↓reduceIte] at h
                cases hg : checkMlDsaObsTraceGo img initSp spStartIdx endsTrapped (idx + 1)
                    (p' :: tl) with
                | none =>
                  rw [hg] at h
                  cases h
                | some otl =>
                  cases j with
                  | zero =>
                    rw [decide_eq_false (by omega : ¬ (idx < spStartIdx))] at hm
                    exact ⟨.stepped, o, hm⟩
                  | succ j' =>
                    exact ih (idx + 1) otl hg j' (by simpa using hj) (by omega)
          · rw [decide_eq_false hok] at h
            cases h
    intro k hk hge ck shk hnt hnp hpc hImK e
    obtain ⟨st, o, hm⟩ := hGoSp 0 pcs expected hCert k (by rw [hExec.pcs_len]; exact hk) (by omega)
    have hPico := hPicoAt k hk
    unfold checkMlDsaPicoPc at hPico
    obtain ⟨hBnd, _⟩ := (Bool.and_eq_true _ _).mp hPico
    obtain ⟨hEv, h1024⟩ := of_decide_eq_true hBnd
    simp only [mldsaExpectedObsAt] at hm
    cases hw0 : (bioImageTextWords img)[(pcs[k]'(by rw [hExec.pcs_len]; exact hk)).toNat / 4]? with
    | none =>
      simp only [hw0] at hm
      cases hm
    | some w0 =>
      simp only [hw0] at hm
      have hF := fetch_of_imemLoaded_at_pc hImK hEv (by omega) hw0
      have hDo : ∀ lo16 full32,
          bioFetchHalf cid shk (ck.pc &&& ~~~1#32) = lo16 →
          bioFetchWord32 cid shk (ck.pc &&& ~~~1#32) = full32 →
          (match bioDecode lo16 full32 with
            | none => true
            | some d => bioWellFormedInstr d && decide (opArchRd d.instr.op ≠ some Reg.sp)) =
              true →
          (stepCore cid ck shk e).1.regs.get Reg.sp = ck.regs.get Reg.sp := by
        intro lo16 full32 hlo hfu hok
        cases hdec : bioDecode lo16 full32 with
        | none =>
          unfold stepCore
          simp only [hnt, hnp, hlo, hfu, hdec, Bool.false_eq_true, ↓reduceIte]
        | some d =>
          rw [hdec] at hok
          obtain ⟨hwf, hne⟩ := (Bool.and_eq_true _ _).mp hok
          rw [stepCore_eq_clean_of_wellFormed cid ck shk e hnt hnp (by rw [hlo, hfu, hdec]) hwf]
          unfold stepCoreCleanOp
          cases checkArchReadBlock ck shk d.instr.op with
          | some _ => rfl
          | none =>
            cases hrd : opArchRd d.instr.op with
            | none =>
              dsimp only [Option.map]
              cases execBioDatapathOp cid _ _ _ _ _ none <;> rfl
            | some rd =>
              have hrdNe : rd ≠ Reg.sp := fun h =>
                of_decide_eq_true hne (hrd.trans (congrArg some h))
              dsimp only [Option.map]
              cases execBioDatapathOp cid _ _ _ _ _ (some rd) with
              | none => rfl
              | some res =>
                rcases res with ⟨_, val?, sh1⟩
                cases val? with
                | none => rfl
                | some v =>
                  dsimp only
                  cases checkWriteBlock sh1 e rd with
                  | some _ => cases archHasSideEffectOrVolatileRead d.instr.op <;> rfl
                  | none =>
                    dsimp only
                    cases rd with
                    | x2 => exact absurd rfl hrdNe
                    | x0 | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27
                    | x28 | x29 | x30 | x31 => rfl
                    | x1 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14
                    | x15 => exact BioRegs.get_set_of_ne (r₂ := Reg.sp) ck.regs (by decide) v
      have hSpOkOfIte : ∀ {b : Bool} {x : Option MlDsaObsStep},
          (if !b then none else x) = some o → b = true := by
        intro b x h
        cases b
        · simp at h
        · rfl
      cases hb1 : (pcs[k]'(by rw [hExec.pcs_len]; exact hk)).getLsbD 1 with
      | false =>
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm
        exact hDo _ _ (by rw [hpc, hF.1, hb1]; rfl) (by rw [hpc]; exact hF.2.1 hb1)
          (hSpOkOfIte hm)
      | true =>
        simp only [hb1, ↓reduceIte] at hm
        cases hw1 : (bioImageTextWords img)[(pcs[k]'(by rw [hExec.pcs_len]; exact hk)).toNat / 4 +
          1]? with
        | none =>
          simp only [hw1] at hm
          cases hm
        | some w1 =>
          simp only [hw1] at hm
          exact hDo _ _ (by rw [hpc, hF.1, hb1]; rfl)
            (by rw [hpc]; exact hF.2.2 w1 hb1 h1024 hw1) (hSpOkOfIte hm)
  have hInv : ∀ k (hk : k < clks.length),
      let p := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
      BioImemLoaded img (p.2.imems.get cid) ∧ p.1.pendingWb = none ∧
      (spStartIdx ≤ k → p.1.regs.get Reg.sp = initSp) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hIm₀, hNp₀, fun hle => ?_⟩
      have h0 : spStartIdx = 0 := by omega
      subst h0
      exact hSpAt hk
    | succ k' ih =>
      intro hk
      have hk' : k' < clks.length := by omega
      obtain ⟨hImK, hNpK, hSpK⟩ := ih hk'
      have hSafeK := hExec.prefix_safe k' hk'
      have hPcK := hExec.pcs_at k' hk'
      have hPcN := hExec.pcs_at (k' + 1) hk
      have hnq : nonQuantumEnvs (clks.take (k' + 1)) =
          nonQuantumEnvs (clks.take k') ++ [{ quantum := false, clkCount := clks[k'] }] := by
        simp only [nonQuantumEnvs, List.take_succ_eq_append_getElem hk', List.map_append,
          List.map_singleton]
      have hStepEq : bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (k' + 1))) =
          let p := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))
          let r := stepCore cid p.1 p.2 { quantum := false, clkCount := clks[k'] }
          (r.1, r.2.1) := by
        rw [hnq, bioCoreSteps_append]
        rfl
      rw [hStepEq]
      dsimp only
      have hSpCond : ∀ d rs2 dst,
          bioDecode
            (bioFetchHalf cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).2
              ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1.pc &&& ~~~1#32))
            (bioFetchWord32 cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).2
              ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1.pc &&& ~~~1#32)) =
            some d →
          d.instr.op = .SW rs2 dst →
          minStack ≤ ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1.regs.get
            Reg.sp).toNat ∧
          ((bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1.regs.get Reg.sp).toNat +
            256 ≤ 0x1000 := by
        intro d rs2 dst hdec hop
        by_cases hlt : k' < spStartIdx
        · have hns := hNoStAt k' hk' hlt
          rw [← hPcK] at hns
          exact absurd hop (noStore_of_checkMlDsaNoStorePc hImK hns d rs2 dst hdec)
        · rw [hSpK (by omega)]
          exact hSpBounds
      have hImN : BioImemLoaded img ((stepCore cid
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).2
          { quantum := false, clkCount := clks[k'] }).2.1.imems.get cid) :=
        stepCore_imemLoaded_of_check hSafeK.1 hNpK hImK (by rw [hPcK]; exact hPicoAt k' hk')
          hTxtLe hSpCond
      have hPcNe' : (stepCore cid
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).2
          { quantum := false, clkCount := clks[k'] }).1.pc ≠
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k'))).1.pc := by
        rw [hStepEq] at hPcN
        dsimp only at hPcN
        rw [hPcN, hPcK]
        exact (hObsPcNe k' hk).symm
      have hNpN := stepCore_pendingWb_none_of_pc_ne hSafeK.1 hNpK hPcNe'
      refine ⟨hImN, hNpN, fun hge => ?_⟩
      by_cases heq : k' + 1 = spStartIdx
      · have h1 := congrArg (fun p : BioCoreState × BioSharedState => p.1.regs.get Reg.sp) hStepEq
        dsimp only at h1
        rw [← h1, heq]
        exact hSpAt (by omega)
      · rw [hSpStepCert k' hk' (by omega) _ _ hSafeK.1 hNpK hPcK hImK]
        exact hSpK (by omega)
  refine ⟨coreIoExec_obsTrace_of_cert hExec hCert (fun k hk => (hInv k hk).1)
      (fun k hk => (hInv k hk).2.1) hSpAt hEnd, ?_⟩
  intro k hk env
  obtain ⟨hImK, hNpK, hSpK⟩ := hInv k hk
  have hSafeK := hExec.prefix_safe k hk
  have hPcK := hExec.pcs_at k hk
  refine stepPrecondStream_of_check hSafeK.1 hNpK hImK (by rw [hPcK]; exact hPicoAt k hk) ?_
  intro d rs2 dst hdec hop
  by_cases hlt : k < spStartIdx
  · have hns := hNoStAt k hk hlt
    rw [← hPcK] at hns
    exact absurd hop (noStore_of_checkMlDsaNoStorePc hImK hns d rs2 dst hdec)
  · rw [hSpK (by omega)]
    exact hSpBounds

/-- Shared 2-step boot prologue (`0x0000: lui sp, 0x1000`, `0x0004: addi sp, sp, imm12`) sets
`sp := initSp` directly from `CoreResetReady` and `BioImemLoaded`. -/
theorem stepCore_boot2_sets_sp {cid : CoreId} {img : BioCryptoImage}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {w1 initSp : BitVec 32}
    (hclks : 2 ≤ clks.length) (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded img (sh₀.imems.get cid))
    (hw0 : (bioImageTextWords img)[0]? = some 0x00001137#32)
    (hw1 : (bioImageTextWords img)[1]? = some w1)
    (hDec1 : ∃ (imm : Int64) (r2 : Reg),
      r2 ≠ .x20 ∧
      bioDecode (w1.extractLsb' 0 16) w1 = some {
        instr := { op := .ADDI .sp .sp (.int64 imm) }
        size := 4, raddr1 := .sp, raddr2 := r2, ren1 := true, ren2 := false, rd := some .sp } ∧
      0x1000#32 + imm.toBitVec.setWidth 32 = initSp) :
    (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take 2))).1.regs.get Reg.sp = initSp := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, rest⟩⟩
  · simp at hclks
  · simp at hclks
  · obtain ⟨hwi0, hval0⟩ := List.getElem?_eq_some_iff.mp hw0
    obtain ⟨hwi1, hval1⟩ := List.getElem?_eq_some_iff.mp hw1
    obtain ⟨imm, r2, hr2ne, hdec1, hSpEq⟩ := hDec1
    have hlo0 : bioFetchHalf cid sh₀ 0#32 = 0x1137#16 := by
      rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) by decide,
        bioFetchHalf_of_imemLoaded_0 hIm hwi0 (by decide), hval0]
      rfl
    have hfu0 : bioFetchWord32 cid sh₀ 0#32 = 0x00001137#32 := by
      rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) by decide,
        bioFetchWord32_of_imemLoaded_0 hIm hwi0 (by decide), hval0]
    have hPop0 : popMaskedFifos sh₀ 0#4 = sh₀ := by
      unfold popMaskedFifos
      simp
    have hdec0 : bioDecode 0x1137#16 0x00001137#32 = some {
        instr := { op := .LUI .sp (.int64 (Int64.ofInt 1)) }
        size := 4, raddr1 := .x0, raddr2 := .x0, ren1 := true, ren2 := false, rd := some .sp } :=
      rfl
    have hStep0 : stepCore cid c₀ sh₀ { quantum := false, clkCount := k0 } =
        ({ c₀ with pc := 0x0004#32, regs := c₀.regs.set .sp 0x1000#32 }, sh₀, .stepped) := by
      rcases c₀ with ⟨pc0, regs0, gm0, em0, tr0, pwb0⟩
      rcases hReady with ⟨hpc0, htr0, hpwb0, _⟩
      dsimp only at hpc0 htr0 hpwb0
      subst hpc0
      subst htr0
      subst hpwb0
      unfold stepCore
      simp only [show (0#32 &&& ~~~1#32) = 0#32 by decide, hlo0, hfu0, hdec0,
        Bool.false_eq_true, ↓reduceIte, checkReadBlock, bioFifoRdMask, hPop0,
        execBioDatapath, execBioDatapathOp, buildKrakenEvalRegs]
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, checkWriteBlock,
        applyDeviceWrite]
      have hnotx0 : ¬ (Reg.x0).toNat ≥ 16 := by decide
      simp only [hnotx0, ↓reduceIte]
      rfl
    let c1 : BioCoreState := { c₀ with pc := 0x0004#32, regs := c₀.regs.set .sp 0x1000#32 }
    have hlo1 : bioFetchHalf cid sh₀ 0x0004#32 = w1.extractLsb' 0 16 := by
      rw [show (0x0004#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) by decide,
        bioFetchHalf_of_imemLoaded_0 hIm hwi1 (by decide), hval1]
    have hfu1 : bioFetchWord32 cid sh₀ 0x0004#32 = w1 := by
      rw [show (0x0004#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) by decide,
        bioFetchWord32_of_imemLoaded_0 hIm hwi1 (by decide), hval1]
    have hStep1 : (stepCore cid c1 sh₀ { quantum := false, clkCount := k1 }).1.regs.get Reg.sp =
        initSp := by
      have hsp1 : (c₀.regs.set .sp 0x1000#32).toRegFile.get .sp = 0x1000#32 := by
        cases c₀.regs
        rfl
      have hnotsp : ¬ (Reg.sp).toNat ≥ 16 := by decide
      have hfr1 : bioFifoRdMask {
          instr := { op := .ADDI .sp .sp (.int64 imm) }
          size := 4, raddr1 := .sp, raddr2 := r2, ren1 := true, ren2 := false, rd := some .sp } =
          0#4 := by
        cases r2 <;> simp [bioFifoRdMask]
      have hfe0 : firstEmptyFifo sh₀ 0#4 = none := by
        unfold firstEmptyFifo
        simp
      have hq1 : (Reg.sp == Reg.x20 || r2 == Reg.x20) = false := by
        cases r2 with
        | x20 => exact absurd rfl hr2ne
        | _ => decide
      have he1 : (true && Reg.sp == Reg.x30 || false) = false := by decide
      have hr2Sp : ∀ v : BitVec 32, (if r2.toNat ≥ 16 then
          ((c₀.regs.set .sp 0x1000#32).toRegFile).set r2 v
        else (c₀.regs.set .sp 0x1000#32).toRegFile).get Reg.sp = 0x1000#32 := by
        intro v
        split
        · next hge =>
          have hne : r2 ≠ Reg.sp := fun he => by
            rw [he] at hge
            exact hnotsp hge
          rw [RegFile.get_set_of_ne _ hne, hsp1]
        · exact hsp1
      unfold stepCore
      simp only [c1, hReady.2.1, hReady.2.2.1,
        show (0x0004#32 &&& ~~~1#32) = 0x0004#32 by decide, hlo1, hfu1, hdec1, hfr1, hPop0,
        Bool.false_eq_true, ↓reduceIte, checkReadBlock, bioQuantaRd, bioEventRd, hfe0, hq1, he1,
        Bool.false_and, execBioDatapath, execBioDatapathOp, buildKrakenEvalRegs]
      dsimp only [Operation.interp, ConstExpr.interp!, Config.bits, Xlen.bits, MachineData.setReg,
        evalBioEffects, isFenceOp, Option.map, checkWriteBlock, applyDeviceWrite]
      simp only [hnotsp, Bool.false_eq_true, ↓reduceIte]
      rw [BioRegs.get_set_same _ (by decide) (by decide), RegFile.get_set_same _ (by decide),
        hr2Sp, hSpEq]
    simp only [List.take, nonQuantumEnvs, List.map, bioCoreSteps, hStep0]
    exact hStep1

/-! ## 2. Static Kernel Certificates for All 12 ML-DSA 1-BIO Binaries -/

/-- Certified exact constant-time observation trace for `w6_dz_1bio_c{0..3}` (9 steps). -/
def w6DzBootHaltObs : List MlDsaObsStep :=
  (checkMlDsaObsTrace w6_dz_1bio_c0 0x0360#32 9 w6DzBootHaltPcs true).getD []

/-- Certified exact constant-time observation trace for `resident_1bio_v6_c{0..3}` (14 steps). -/
def residentBootHaltObs : List MlDsaObsStep :=
  (checkMlDsaObsTrace resident_1bio_v6_c0 0x0bc8#32 2 residentBootHaltPcs true).getD []

/-- Certified exact constant-time observation trace for `w7_k0` (8 steps). -/
def w7K0BootHaltObs : List MlDsaObsStep :=
  (checkMlDsaObsTrace w7_k0 0x0b30#32 2 w7K0BootHaltPcs true).getD []

/-- Certified exact constant-time observation trace for `w7_k1` (8 steps). -/
def w7K1BootHaltObs : List MlDsaObsStep :=
  (checkMlDsaObsTrace w7_k1 0x0b30#32 2 w7K1BootHaltPcs true).getD []

/-- Certified exact constant-time observation trace for `w6_p0` Phase 1 (17 steps). -/
def w6P0Phase1Obs : List MlDsaObsStep :=
  (checkMlDsaObsTrace w6_p0 0x0bd0#32 2 w6P0Phase1Pcs false).getD []

/-- Certified exact constant-time observation trace for `w6_p0` Phase 2 (28 steps). -/
def w6P0Phase2Obs : List MlDsaObsStep :=
  (checkMlDsaObsTrace w6_p0 0x0bd0#32 0 w6P0Phase2Pcs true).getD []

/-- Certified exact constant-time observation trace for `w6_p1` (38 steps). -/
def w6P1BootHaltObs : List MlDsaObsStep :=
  (checkMlDsaObsTrace w6_p1 0x0bd0#32 2 w6P1BootHaltPcs true).getD []

theorem w6Dz_obs_pico_certs (c : Fin 4) :
    checkMlDsaObsTrace (w6Dz1BioImg c) 0x0360#32 9 w6DzBootHaltPcs true = some w6DzBootHaltObs ∧
    w6DzBootHaltPcs.all (checkMlDsaPicoPc (w6Dz1BioImg c) 0x0360) = true ∧
    (w6DzBootHaltPcs.take 9).all (checkMlDsaNoStorePc (w6Dz1BioImg c)) = true := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem resident_obs_pico_certs (c : Fin 4) :
    checkMlDsaObsTrace (resident1BioV6Img c) 0x0bc8#32 2 residentBootHaltPcs true =
      some residentBootHaltObs ∧
    residentBootHaltPcs.all (checkMlDsaPicoPc (resident1BioV6Img c) 0x0bc8) = true ∧
    (residentBootHaltPcs.take 2).all (checkMlDsaNoStorePc (resident1BioV6Img c)) = true := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem w7K0_obs_pico_certs :
    checkMlDsaObsTrace w7_k0 0x0b30#32 2 w7K0BootHaltPcs true = some w7K0BootHaltObs ∧
    w7K0BootHaltPcs.all (checkMlDsaPicoPc w7_k0 0x0b30) = true ∧
    (w7K0BootHaltPcs.take 2).all (checkMlDsaNoStorePc w7_k0) = true :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem w7K1_obs_pico_certs :
    checkMlDsaObsTrace w7_k1 0x0b30#32 2 w7K1BootHaltPcs true = some w7K1BootHaltObs ∧
    w7K1BootHaltPcs.all (checkMlDsaPicoPc w7_k1 0x0b30) = true ∧
    (w7K1BootHaltPcs.take 2).all (checkMlDsaNoStorePc w7_k1) = true :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem w6P0_phase1_obs_pico_certs :
    checkMlDsaObsTrace w6_p0 0x0bd0#32 2 w6P0Phase1Pcs false = some w6P0Phase1Obs ∧
    w6P0Phase1Pcs.all (checkMlDsaPicoPc w6_p0 0x0bd0) = true ∧
    (w6P0Phase1Pcs.take 2).all (checkMlDsaNoStorePc w6_p0) = true ∧
    checkMlDsaPicoPc w6_p0 0x0bd0 0x00aa#32 = true :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem w6P0_phase2_obs_pico_certs :
    checkMlDsaObsTrace w6_p0 0x0bd0#32 0 w6P0Phase2Pcs true = some w6P0Phase2Obs ∧
    w6P0Phase2Pcs.all (checkMlDsaPicoPc w6_p0 0x0bd0) = true :=
  ⟨rfl, by decide +kernel⟩

theorem w6P1_obs_pico_certs :
    checkMlDsaObsTrace w6_p1 0x0bd0#32 2 w6P1BootHaltPcs true = some w6P1BootHaltObs ∧
    w6P1BootHaltPcs.all (checkMlDsaPicoPc w6_p1 0x0bd0) = true ∧
    (w6P1BootHaltPcs.take 2).all (checkMlDsaNoStorePc w6_p1) = true :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
