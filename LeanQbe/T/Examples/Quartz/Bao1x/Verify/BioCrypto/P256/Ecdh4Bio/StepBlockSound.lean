/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StepBlock
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Soundness of Reflective Control-Flow & Special BIO Steppers (`Ecdh4Bio.StepBlockSound`)

Proves `CoreObsIoExec` soundness for control-flow and special BIO single-step rules
(`evWait`, `readClk`, `jal`/`j`, `ret`, `branch`, `halt`, `park`) and exports shared
Layer-B helper lemmas reused by `BlockExecSound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg fifoReg regToFifoId? bv32_even_and_not1)

@[expose] public section

/-- Branch condition kind: `0=BEQ`, `1=BNE`, `2=BLT`, `3+=BGE`. -/
def evalBrCond : Nat → BitVec 32 → BitVec 32 → Bool
  | 0, a, b => a == b
  | 1, a, b => a != b
  | 2, a, b => a.slt b
  | _ + 3, a, b => !a.slt b

/-- Branch `Operation` corresponding to `kind ∈ 0..3`. -/
def branchOpOfKind : Nat → Reg → Reg → Int64 → Operation
  | 0, rs1, rs2, ofs => .BEQ rs1 rs2 (.int64 ofs)
  | 1, rs1, rs2, ofs => .BNE rs1 rs2 (.int64 ofs)
  | 2, rs1, rs2, ofs => .BLT rs1 rs2 (.int64 ofs)
  | _ + 3, rs1, rs2, ofs => .BGE rs1 rs2 (.int64 ofs)

/-! ## 1. Shared Layer-B Arithmetic & Register Helpers -/

theorem vec4_set_get_self {α : Type _} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  cases v
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

theorem int64_setWidth32_zeroExtend (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Int64.toBitVec_ofBitVec, BitVec.zeroExtend, show i < 64 by omega]

theorem bv32_mask_not1_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

theorem isAligned_W32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned MemWidth.W32 a = true := by
  unfold isAligned
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.extractLsb'_toNat] using h

private def regOfIdx : Nat → Reg
  | 0 => .x0 | 1 => .x1 | 2 => .x2 | 3 => .x3 | 4 => .x4 | 5 => .x5 | 6 => .x6 | 7 => .x7
  | 8 => .x8 | 9 => .x9 | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13 | 14 => .x14
  | 15 => .x15 | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20 | 21 => .x21
  | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27 | 28 => .x28
  | 29 => .x29 | 30 => .x30 | _ => .x31

private theorem regOfIdx_ctorIdx (r : Reg) : regOfIdx r.ctorIdx = r := by
  cases r <;> rfl

theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  have hc : a.ctorIdx = b.ctorIdx := Nat.eq_of_beq_eq_true h
  rw [← regOfIdx_ctorIdx a, ← regOfIdx_ctorIdx b, hc]

theorem reg_bne_ne {a b : Reg} (h : (a != b) = true) : a ≠ b := fun heq => by
  subst heq
  have hr : (a == a) = true := Nat.beq_refl a.ctorIdx
  simp [bne, hr] at h

theorem int64_add_setWidth32 (a b : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64) + Int64.ofBitVec (b.zeroExtend 64)).toBitVec.setWidth 32 =
      a + b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  change ((a.zeroExtend 64 + b.zeroExtend 64).toNat) % 2 ^ 32 = (a.toNat + b.toNat) % 2 ^ 32
  simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64)]

theorem int64_add_ofs_setWidth32 (a : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  change ((a.zeroExtend 64 + ofs.toBitVec).toNat) % 2 ^ 32 =
    (a.toNat + ofs.toBitVec.toNat % 2 ^ 32) % 2 ^ 32
  simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
  have hdiv : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_eq_of_lt ha]

theorem int64_ofs_add_setWidth32 (ofs : Int64) (a : BitVec 32) :
    (ofs + Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  rw [Int64.add_comm]
  exact int64_add_ofs_setWidth32 a ofs

theorem evalBioEffects_require_r {cid : CoreId} {sh : BioSharedState} {addr : BitVec 32} {k} :
    evalBioEffects cid sh (Kraken.require_access require_read_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

theorem evalBioEffects_require_w {cid : CoreId} {sh : BioSharedState} {addr : BitVec 32} {k} :
    evalBioEffects cid sh (Kraken.require_access require_write_access addr 4#32 k) =
      evalBioEffects cid sh (k ()) := by
  unfold Kraken.require_access
  dsimp only
  split <;> rfl

theorem bioGprVal_eq_getSReg (c : BioCoreState) {r : Reg} (hr : isSReg r = true) :
    bioGprVal c r.toBitVec5 = getSReg c r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem wsreg_ne_x0 {r : Reg} (hr : isWritableSReg r = true) : r ≠ .x0 := by
  cases r <;> first | exact absurd hr (by decide) | decide

theorem wsreg_beq_x0_false {r : Reg} (hr : isWritableSReg r = true) :
    (r == .x0) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

theorem sreg_fifoMask_zero {r : Reg} (hr : isSReg r = true) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem sreg_ne_x20 {r : Reg} (hr : isSReg r = true) : (r == .x20) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem sreg_ne_x30 {r : Reg} (hr : isSReg r = true) : (r == .x30) = false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem wsreg_checkWriteBlock (sh : BioSharedState) (env : BioCoreEnv)
    {r : Reg} (hr : isWritableSReg r = true) :
    checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem wsreg_applyDeviceWrite (c : BioCoreState) (sh : BioSharedState)
    {r : Reg} (hr : isWritableSReg r = true) (v : BitVec 32) :
    applyDeviceWrite c sh r v = (setSReg c r v, sh) := by
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem set_sreg_get_same (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {r : Reg} (hr : isSReg r = true) :
    (if r.toNat ≥ 16 then c.regs.toRegFile.set r (readBioReg cid c sh env r)
      else c.regs.toRegFile).get r = getSReg c r := by
  cases r <;> first
    | exact absurd hr (by decide)
    | rfl
    | (dsimp only [Reg.toNat]
       rw [dite_eq_left (by decide), RegFile.get_set_same _ (by decide)]
       rfl)

theorem toRegFile_get_sreg_lt16 (c : BioCoreState) {r : Reg} (h : r.toNat < 16) :
    c.regs.toRegFile.get r = getSReg c r := by
  cases r <;> first | rfl | exact absurd h (by decide)

theorem archEvalRegs_get_sreg_1 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg}
    (hs : opSrcRegs op = (some r1, none)) (h1 : isSReg r1 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 := by
  unfold archEvalRegs
  rw [hs]
  exact set_sreg_get_same cid c sh env h1

theorem archEvalRegs_get_sreg_2 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 r2 : Reg}
    (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs cid c sh env op).get r2 = getSReg c r2 := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hge_ne0 : ∀ r : Reg, r.toNat ≥ 16 → r ≠ .x0 := fun r h h0 => by
    subst h0
    exact absurd h (by decide)
  have hge_read : ∀ r : Reg, isSReg r = true → r.toNat ≥ 16 →
      readBioReg cid c sh env r = getSReg c r := fun r hr hge => by
    cases r <;> first | rfl | exact absurd hr (by decide) | exact absurd hge (by decide)
  by_cases h2ge : r2.toNat ≥ 16 <;> simp only [h2ge, ↓reduceIte]
  · refine ⟨?_, by rw [RegFile.get_set_same _ (hge_ne0 r2 h2ge)]; exact hge_read r2 h2 h2ge⟩
    by_cases heq : r1 = r2
    · subst heq
      rw [RegFile.get_set_same _ (hge_ne0 r1 h2ge)]
      exact hge_read r1 h1 h2ge
    · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]
      exact set_sreg_get_same cid c sh env h1
  · refine ⟨set_sreg_get_same cid c sh env h1, ?_⟩
    have hr2_16 : r2.toNat < 16 := by omega
    by_cases h1ge : r1.toNat ≥ 16 <;> simp only [h1ge, ↓reduceIte]
    · rw [RegFile.get_set_of_ne _ (fun h => by subst h; omega), toRegFile_get_sreg_lt16 c hr2_16]
    · exact toRegFile_get_sreg_lt16 c hr2_16

theorem archEvalRegs_get_sreg_fifo (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) {op : Operation} {r1 : Reg} {fid : FifoId}
    (hs : opSrcRegs op = (some r1, some (fifoReg fid))) (h1 : isSReg r1 = true) :
    (archEvalRegs cid c sh env op).get r1 = getSReg c r1 ∧
    (archEvalRegs cid c sh env op).get (fifoReg fid) = (sh.fifos.get fid).peek := by
  unfold archEvalRegs
  rw [hs]
  dsimp only
  have hf_ge : (fifoReg fid).toNat ≥ 16 := by
    rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
  have hf_ne0 : fifoReg fid ≠ .x0 := by
    rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
  have hf_ne_r1 : r1 ≠ fifoReg fid := by
    rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
      cases r1 <;> first | decide | exact absurd h1 (by decide)
  have hf_rd : readBioReg cid c sh env (fifoReg fid) = (sh.fifos.get fid).peek := by
    rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> rfl
  simp only [hf_ge, ↓reduceIte]
  exact ⟨by
    rw [RegFile.get_set_of_ne _ (Ne.symm hf_ne_r1)]
    exact set_sreg_get_same cid c sh env h1,
    by rw [RegFile.get_set_same _ hf_ne0, hf_rd]⟩

private theorem noGpio_jal_of_check {op : Operation} {drd : Option Reg}
    (h : (match op with
      | .JAL rd (.int64 _) => decide (drd = if rd == .x0 then none else some rd)
      | _ => false) = true) :
    ∃ rd ofs, op = .JAL rd (.int64 ofs) ∧ drd = if rd == .x0 then none else some rd := by
  cases op with
  | JAL rd ce =>
    cases ce with
    | int64 ofs => exact ⟨rd, ofs, rfl, decide_eq_true_eq.mp h⟩
    | _ => cases h
  | _ => cases h

theorem noGpioAccess_of_decoded {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hbd : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : noGpioDecoded d = true) :
    NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  rw [hnt, hnp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (match bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with | none => True | some d => _)
  rw [hbd]
  unfold noGpioDecoded at hng
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hng
  refine ⟨?_, ?_⟩
  · rcases hng.1 with ⟨hr1, hr2⟩ | ⟨⟨hren1, hren2⟩, hjal⟩
    · exact .inl ⟨reg_bne_ne hr1, reg_bne_ne hr2⟩
    · exact .inr ⟨hren1, hren2, noGpio_jal_of_check hjal⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    rw [hrd] at hng
    have hnr := hng.2
    unfold noGpioReg at hnr
    simp only [Bool.and_eq_true] at hnr
    exact ⟨reg_bne_ne hnr.1.1.1.1, reg_bne_ne hnr.1.1.1.2, reg_bne_ne hnr.1.1.2,
      reg_bne_ne hnr.1.2, reg_bne_ne hnr.2⟩

theorem noQuantumAccess_of_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (h : (stepCore cid c sh { quantum := false }).2.2 ≠ .blocked .quantum ∧
      (stepCore cid c sh { quantum := false }).2.2 ≠ .blockedWriteback .quantum) :
    NoQuantumAccess cid c sh := by
  unfold NoQuantumAccess isWaitingQuantum
  cases hs : (stepCore cid c sh { quantum := false }).2.2 with
  | stepped | trapped => rfl
  | blocked r =>
    cases r with
    | quantum => exact absurd hs h.1
    | _ => rfl
  | blockedWriteback r =>
    cases r with
    | quantum => exact absurd hs h.2
    | _ => rfl

theorem noQuantumAccess_of_stepped {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState}
    (h : stepCore cid c sh { quantum := false } = (c', sh', .stepped)) :
    NoQuantumAccess cid c sh :=
  noQuantumAccess_of_step (by
    rw [h]
    exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)

theorem bioCoreMemAccess_none_of_spec {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState}
    (hnt : c.trapped = false)
    (hdec : decodeMemAccessSpec (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none) :
    bioCoreMemAccess cid c sh = none := by
  unfold bioCoreMemAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hdec]

theorem checkArchReadBlock_sreg2 (c : BioCoreState) (sh : BioSharedState)
    {op : Operation} {r1 r2 : Reg} (hs : opSrcRegs op = (some r1, some r2))
    (h1 : isSReg r1 = true) (h2 : isSReg r2 = true) :
    checkArchReadBlock c sh op = none ∧ popMaskedFifos sh (archFifoRdMask op) = sh := by
  have hf1 := sreg_fifoMask_zero h1
  have hf2 := sreg_fifoMask_zero h2
  have he1 := sreg_ne_x30 h1
  have he2 := sreg_ne_x30 h2
  exact ⟨by simp [checkArchReadBlock, archFifoRdMask, archEventRd, hs, hf1, hf2,
      he1, he2, firstEmptyFifo],
    by simp [popMaskedFifos, archFifoRdMask, hs, hf1, hf2]⟩

theorem checkArchReadBlock_sreg1 (c : BioCoreState) (sh : BioSharedState)
    {op : Operation} {r1 : Reg} (hs : opSrcRegs op = (some r1, none))
    (h1 : isSReg r1 = true) :
    checkArchReadBlock c sh op = none ∧ popMaskedFifos sh (archFifoRdMask op) = sh := by
  have hf1 := sreg_fifoMask_zero h1
  have he1 := sreg_ne_x30 h1
  exact ⟨by simp [checkArchReadBlock, archFifoRdMask, archEventRd, hs, hf1, he1,
      firstEmptyFifo],
    by simp [popMaskedFifos, archFifoRdMask, hs, hf1]⟩

theorem checkArchReadBlock_none (c : BioCoreState) (sh : BioSharedState)
    {op : Operation} (hs : opSrcRegs op = (none, none)) :
    checkArchReadBlock c sh op = none ∧ popMaskedFifos sh (archFifoRdMask op) = sh :=
  ⟨by simp [checkArchReadBlock, archFifoRdMask, archEventRd, hs, firstEmptyFifo],
   by simp [popMaskedFifos, archFifoRdMask, hs]⟩

/-! ## 2. Clean-Step Rules for Control-Flow & Special BIO Instructions -/

private theorem evalBioEffects_done {cid : CoreId} {sh : BioSharedState} (x : MachineState 32) :
    evalBioEffects cid sh (.done x) = some (x, sh) := rfl

theorem stepClean_jal {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd : Reg} {ofs : Int64} {sz : Nat}
    (hrd : rd = .x0 ∨ isWritableSReg rd = true) :
    stepCoreCleanOp cid c sh env (.JAL rd (.int64 ofs)) sz =
      (if rd = .x0 then
        { c with pc := ((c.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 }
       else
        { setSReg c rd (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32) with
          pc := ((c.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 },
       sh, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_none c sh (op := .JAL rd (.int64 ofs)) rfl
  have hfen : isFenceOp (.JAL rd (.int64 ofs)) = false := rfl
  rcases hrd with rfl | hwr
  · have hard : opArchRd (.JAL .x0 (.int64 ofs)) = none := rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    rw [hfen, hard]
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      MachineData.setReg, Config.bits, Xlen.bits]
    rw [evalBioEffects_done]
    simp only [↓reduceIte,
      int64_setWidth32_zeroExtend, int64_add_ofs_setWidth32, bv32_mask_not1_idem]
  · have hcw := wsreg_checkWriteBlock sh env hwr
    have hdw := wsreg_applyDeviceWrite c sh hwr
    have hrd0 := wsreg_ne_x0 hwr
    have hrdne := wsreg_beq_x0_false hwr
    have hard : opArchRd (.JAL rd (.int64 ofs)) = some rd := by
      change (if rd == .x0 then none else some rd) = some rd; rw [hrdne]; rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    unfold execBioDatapathOp
    rw [hfen, hard]
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      MachineData.setReg, Config.bits, Xlen.bits]
    rw [evalBioEffects_done]
    simp only [hrd0, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ hrd0 _, hcw, hdw,
      int64_setWidth32_zeroExtend, int64_add_ofs_setWidth32, bv32_mask_not1_idem]

theorem stepClean_ret {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {sz : Nat} :
    stepCoreCleanOp cid c sh env (.JALR .x0 .x1 (.int64 0)) sz =
      ({ c with pc := c.regs.X1 &&& ~~~1#32 }, sh, .stepped) := by
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg1 c sh (op := .JALR .x0 .x1 (.int64 0)) rfl rfl
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .JALR .x0 .x1 (.int64 0)) rfl rfl
  have hfen : isFenceOp (.JALR .x0 .x1 (.int64 0)) = false := rfl
  have hard : opArchRd (.JALR .x0 .x1 (.int64 0)) = none := rfl
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  rw [hfen, hard]
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, Config.bits, Xlen.bits]
  rw [evalBioEffects_done]
  simp only [hg1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]
  rfl

theorem stepClean_branch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {kind : Nat} {rs1 rs2 : Reg} {ofs : Int64} {sz : Nat}
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true) :
    stepCoreCleanOp cid c sh env (branchOpOfKind kind rs1 rs2 ofs) sz =
      (
        { c with
          pc :=
          if evalBrCond kind (getSReg c rs1) (getSReg c rs2) then
          ((c.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32
          else
          ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
       sh, .stepped) := by
  have hs : opSrcRegs (branchOpOfKind kind rs1 rs2 ofs) = (some rs1, some rs2) := by
    match kind with | 0 | 1 | 2 | _ + 3 => rfl
  have hfen : isFenceOp (branchOpOfKind kind rs1 rs2 ofs) = false := by
    match kind with | 0 | 1 | 2 | _ + 3 => rfl
  have hard : opArchRd (branchOpOfKind kind rs1 rs2 ofs) = none := by
    match kind with | 0 | 1 | 2 | _ + 3 => rfl
  have ⟨hrb, hpop⟩ := checkArchReadBlock_sreg2 c sh hs h1 h2
  have ⟨hg1, hg2⟩ := archEvalRegs_get_sreg_2 cid c sh env hs h1 h2
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  rw [hfen, hard]
  match kind with
  | 0 | 1 | 2 | _ + 3 =>
    dsimp only [branchOpOfKind, Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      Config.bits, Xlen.bits] at hg1 hg2 ⊢
    rw [hg1, hg2]
    cases hc : evalBrCond _ (getSReg c rs1) (getSReg c rs2) <;>
      simp only [evalBrCond] at hc <;>
      (simp only [hc, Bool.false_eq_true, ↓reduceIte]
       rw [evalBioEffects_done]
       simp only [int64_setWidth32_zeroExtend, int64_add_ofs_setWidth32,
         bv32_mask_not1_idem])

theorem stepClean_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd : Reg} {sz : Nat}
    (hne : c.eventMask ≠ 0#32)
    (hzero : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCoreCleanOp cid c sh env (.ADD rd .x0 .x30) sz = (c, sh, .blocked .event) := by
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = some .event := by
    have h1 : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := rfl
    have h2 : archEventRd (.ADD rd .x0 .x30) = true := rfl
    unfold checkArchReadBlock
    rw [h1, h2]
    simp [firstEmptyFifo, hne, hzero]
  unfold stepCoreCleanOp
  rw [hrb]

private theorem stepClean_add_x0_hi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd rs2 : Reg} {sz : Nat} {v : BitVec 32}
    (hwr : isWritableSReg rd = true)
    (hrb : checkArchReadBlock c sh (.ADD rd .x0 rs2) = none)
    (hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 rs2)) = sh)
    (hrs2_ge : rs2.toNat ≥ 16) (hrs2_ne0 : rs2 ≠ .x0)
    (hrd_val : readBioReg cid c sh env rs2 = v) :
    stepCoreCleanOp cid c sh env (.ADD rd .x0 rs2) sz =
      ({ setSReg c rd v with
          pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }, sh, .stepped) := by
  have hsrc : opSrcRegs (.ADD rd .x0 rs2) = (some .x0, some rs2) := rfl
  have hg0 : (archEvalRegs cid c sh env (.ADD rd .x0 rs2)).get .x0 = 0#32 := by
    unfold archEvalRegs
    rw [hsrc]
    dsimp only
    rw [ite_eq_right (by decide : ¬(Reg.x0.toNat ≥ 16)), ite_eq_left hrs2_ge,
      RegFile.get_set_of_ne _ hrs2_ne0]
    rfl
  have hg2 : (archEvalRegs cid c sh env (.ADD rd .x0 rs2)).get rs2 = v := by
    unfold archEvalRegs
    rw [hsrc]
    dsimp only
    rw [ite_eq_right (by decide : ¬(Reg.x0.toNat ≥ 16)), ite_eq_left hrs2_ge,
      RegFile.get_set_same _ hrs2_ne0, hrd_val]
  have hcw := wsreg_checkWriteBlock sh env hwr
  have hdw := wsreg_applyDeviceWrite c sh hwr
  have hrd0 := wsreg_ne_x0 hwr
  have hrdne := wsreg_beq_x0_false hwr
  have hfen : isFenceOp (.ADD rd .x0 rs2) = false := rfl
  have hard : opArchRd (.ADD rd .x0 rs2) = some rd := by
    change (if rd == .x0 then none else some rd) = some rd; rw [hrdne]; rfl
  unfold stepCoreCleanOp
  rw [hrb, hpop]
  unfold execBioDatapathOp
  rw [hfen, hard]
  dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits]
  rw [evalBioEffects_done]
  simp only [hg0, hg2, BitVec.zero_add, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, RegFile.get_set_same _ hrd0 _, hcw, hdw,
    int64_setWidth32_zeroExtend, bv32_mask_not1_idem]

theorem stepClean_evWait_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd : Reg} {sz : Nat}
    (hwr : isWritableSReg rd = true)
    (hnz : (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    stepCoreCleanOp cid c sh env (.ADD rd .x0 .x30) sz =
      ({ setSReg c rd sh.aggregatedEvents with
          pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }, sh, .stepped) := by
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
    have h1 : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := rfl
    have h2 : archEventRd (.ADD rd .x0 .x30) = true := rfl
    unfold checkArchReadBlock
    rw [h1, h2]
    simp [firstEmptyFifo, hnz]
  have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 .x30)) = sh := by
    change popMaskedFifos sh 0#4 = sh
    simp [popMaskedFifos]
  exact stepClean_add_x0_hi hwr hrb hpop (by decide) (by decide) rfl

theorem stepClean_readClk {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd : Reg} {sz : Nat}
    (hwr : isWritableSReg rd = true) :
    stepCoreCleanOp cid c sh env (.ADD rd .x0 .x31) sz =
      ({ setSReg c rd ((BitVec.ofNat 2 cid.val) ++ env.clkCount) with
          pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 }, sh, .stepped) := by
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
    have h1 : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := rfl
    have h2 : archEventRd (.ADD rd .x0 .x31) = false := rfl
    unfold checkArchReadBlock
    rw [h1, h2]
    rfl
  have hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 .x31)) = sh := by
    change popMaskedFifos sh 0#4 = sh
    simp [popMaskedFifos]
  exact stepClean_add_x0_hi hwr hrb hpop (by decide) (by decide) rfl

/-! ## 3. Reflective Checkers & `CoreObsIoExec` Rules for Control-Flow / BIO Ops -/

/-- Shared reflective instruction check: `pc` is even, in `.text`, decodes to `d` with
`bioWellFormedInstr d`, `noGpioDecoded d`, zero memory access, `d.size = sz`, and `pred d.instr.op`.
-/
noncomputable def checkCtrlAt (cid : CoreId) (pc sz : Nat) (pred : Operation → Bool) : Bool :=
  if pc % 2 == 0 && pc < coreTextBytes cid &&
      (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) then
    let lo := coreHwAt cid (pc / 2)
    let hi := coreHwAt cid (pc / 2 + 1)
    let w32 := if lo.extractLsb' 0 2 == 3#2 then hi ++ lo else 0#16 ++ lo
    match bioDecode lo w32 with
    | some d =>
      bioWellFormedInstr d && noGpioDecoded d &&
      (decodeMemAccessSpec lo w32 == none) && d.size == sz && pred d.instr.op
    | none => false
  else false

theorem ctrlDecoded_of_checkCtrlAt {cid : CoreId} {pc sz : Nat} {pred : Operation → Bool}
    (hchk : checkCtrlAt cid pc sz pred = true) :
    pc % 2 = 0 ∧ pc < coreTextBytes cid ∧
    ∃ d, bioWellFormedInstr d = true ∧ noGpioDecoded d = true ∧
      d.size = sz ∧ pred d.instr.op = true ∧
      ∀ {c : BioCoreState} {sh : BioSharedState},
        coreImemLoaded cid (sh.imems.get cid) → c.pc = BitVec.ofNat 32 pc →
        bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d ∧
        decodeMemAccessSpec (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
  unfold checkCtrlAt at hchk
  split at hchk
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    dsimp only at hchk
    cases hd : bioDecode (coreHwAt cid (pc / 2))
        (if (coreHwAt cid (pc / 2)).extractLsb' 0 2 == 3#2 then
          coreHwAt cid (pc / 2 + 1) ++ coreHwAt cid (pc / 2)
         else 0#16 ++ coreHwAt cid (pc / 2)) with
    | none =>
      rw [hd] at hchk
      cases hchk
    | some d =>
      rw [hd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hwf, hng⟩, hma⟩, hsz⟩, hpred⟩
      refine ⟨heven, hlt, d, hwf, hng, hsz, hpred, fun hload hpc => ⟨?_, ?_⟩⟩
      · rw [hpc, bioDecode_core cid hload heven hlt h16]
        exact hd
      · rw [hpc, bioFetchHalf_core cid hload heven hlt]
        rcases h16 with hlt2 | hcomp
        · rw [bioFetchWord32_core cid hload heven hlt2]
          generalize coreHwAt cid (pc / 2) = lo at hma ⊢
          generalize coreHwAt cid (pc / 2 + 1) = hi at hma ⊢
          by_cases h32 : lo.extractLsb' 0 2 = 3#2
          · simpa [h32] using hma
          · rw [decodeMemAccessSpec_of_lo16_non32 _ (0#16 ++ lo) (beq_false_of_ne h32)]
            simpa [h32] using hma
        · generalize coreHwAt cid (pc / 2) = lo at hma hcomp ⊢
          rw [decodeMemAccessSpec_of_lo16_non32 _ (0#16 ++ lo) (beq_false_of_ne hcomp)]
          simpa [hcomp] using hma
  · cases hchk

/-- Check that core `cid` decodes `mv rd, x30` (`evWait`) at `pc` with zero memAccess. -/
noncomputable def checkEvWaitAt (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  isWritableSReg rd &&
  checkCtrlAt cid pc sz (fun op => match op with | .ADD rd' .x0 .x30 => rd' == rd | _ => false)

/-- Check that core `cid` decodes `mv rd, x31` (`readClk`) at `pc` with zero memAccess. -/
noncomputable def checkReadClkAt (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  isWritableSReg rd &&
  checkCtrlAt cid pc sz (fun op => match op with | .ADD rd' .x0 .x31 => rd' == rd | _ => false)

/-- Check that core `cid` decodes `JAL rd ofs` at `pc` with zero memAccess. -/
noncomputable def checkJalAt (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  (rd == .x0 || isWritableSReg rd) &&
  checkCtrlAt cid pc sz (fun op =>
    match op with | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs | _ => false)

/-- Check that core `cid` decodes `ret` (`JALR x0 ra 0`) at `pc` with zero memAccess. -/
noncomputable def checkRetAt (cid : CoreId) (pc : Nat) (sz : Nat) : Bool :=
  checkCtrlAt cid pc sz (fun op =>
    match op with | .JALR r1 r2 (.int64 o) => r1 == .x0 && r2 == .x1 && o == 0 | _ => false)

/-- Check that core `cid` decodes a branch (`kind ∈ 0..3`) at `pc` with zero memAccess. -/
noncomputable def checkBranchAt (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg)
    (ofs : Int64) (sz : Nat) : Bool :=
  isSReg rs1 && isSReg rs2 &&
  checkCtrlAt cid pc sz (fun op =>
    match kind, op with
    | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
    | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
    | 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
    | _ + 3, .BGE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
    | _, _ => false)

/-- Park self-loop certificates for Cores 1–3 (`c.j .Lc*_done`). -/
theorem core1_park_check : checkJalAt 1 0x0176 .x0 0 2 = true := by decide +kernel
theorem core2_park_check : checkJalAt 2 0x0098 .x0 0 2 = true := by decide +kernel
theorem core3_park_check : checkJalAt 3 0x01c2 .x0 0 2 = true := by decide +kernel

/-- Core 0 halt trap certificate (`.hword 0x0000` at `pc = 0x0210`). -/
theorem core0_halt_hw : coreHwAt 0 (0x0210 / 2) = 0x0000#16 := by decide +kernel

private theorem op_eq_jal_of_pred {op : Operation} {rd : Reg} {ofs : Int64}
    (h : (match op with | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs | _ => false) = true) :
    op = .JAL rd (.int64 ofs) := by
  cases op with
  | JAL rd' ce =>
    cases ce with
    | int64 ofs' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [reg_beq_eq h.1, h.2]
    | _ => cases h
  | _ => cases h

private theorem op_eq_ret_of_pred {op : Operation}
    (h : (match op with
      | .JALR r1 r2 (.int64 o) => r1 == .x0 && r2 == .x1 && o == 0 | _ => false) = true) :
    op = .JALR .x0 .x1 (.int64 0) := by
  cases op with
  | JALR r1 r2 ce =>
    cases ce with
    | int64 o =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [reg_beq_eq h.1.1, reg_beq_eq h.1.2, h.2]
    | _ => cases h
  | _ => cases h

private theorem op_eq_branch_of_pred {kind : Nat} {op : Operation} {rs1 rs2 : Reg} {ofs : Int64}
    (h : (match kind, op with
      | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _ + 3, .BGE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _, _ => false) = true) :
    op = branchOpOfKind kind rs1 rs2 ofs := by
  rcases kind with _ | _ | _ | k
  · cases op with
    | BEQ r1 r2 ce =>
      cases ce with
      | int64 o =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [reg_beq_eq h.1.1, reg_beq_eq h.1.2, h.2]; rfl
      | _ => cases h
    | _ => cases h
  · cases op with
    | BNE r1 r2 ce =>
      cases ce with
      | int64 o =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [reg_beq_eq h.1.1, reg_beq_eq h.1.2, h.2]; rfl
      | _ => cases h
    | _ => cases h
  · cases op with
    | BLT r1 r2 ce =>
      cases ce with
      | int64 o =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [reg_beq_eq h.1.1, reg_beq_eq h.1.2, h.2]; rfl
      | _ => cases h
    | _ => cases h
  · cases op with
    | BGE r1 r2 ce =>
      cases ce with
      | int64 o =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [reg_beq_eq h.1.1, reg_beq_eq h.1.2, h.2]; rfl
      | _ => cases h
    | _ => cases h

private theorem op_eq_add_x0_x30_of_pred {op : Operation} {rd : Reg}
    (h : (match op with | .ADD rd' .x0 .x30 => rd' == rd | _ => false) = true) :
    op = .ADD rd .x0 .x30 := by
  cases op with
  | ADD r0 r1 r2 =>
    cases r1 <;> try cases h
    cases r2 <;> try cases h
    rw [reg_beq_eq h]
  | _ => cases h

private theorem op_eq_add_x0_x31_of_pred {op : Operation} {rd : Reg}
    (h : (match op with | .ADD rd' .x0 .x31 => rd' == rd | _ => false) = true) :
    op = .ADD rd .x0 .x31 := by
  cases op with
  | ADD r0 r1 r2 =>
    cases r1 <;> try cases h
    cases r2 <;> try cases h
    rw [reg_beq_eq h]
  | _ => cases h

/-- Constructive `CoreEndState` proof for parked Cores 1–3 (`c.j .Lc*_done`). -/
theorem coreEndState_of_park {cid : CoreId} (hne : cid ≠ 0) {c : BioCoreState} {im : Imem}
    (hload : coreImemLoaded cid im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = coreEndPc cid) :
    CoreEndState cid c im := by
  have hchk : checkJalAt cid (coreEndPc cid).toNat .x0 0 2 = true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact core1_park_check
    · exact core2_park_check
    · exact core3_park_check
  unfold checkJalAt at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases ctrlDecoded_of_checkCtrlAt hchk.2 with ⟨heven, hlt, d, hwf, hng, hsz, hop, hdec⟩
  have hopEq := op_eq_jal_of_pred hop
  refine ⟨hpc, ?_⟩
  simp only [hne, ↓reduceIte]
  refine ⟨hnt, fun sh him => ?_⟩
  have hpcNat : c.pc = BitVec.ofNat 32 (coreEndPc cid).toNat := by
    rw [hpc]
    simp
  have ⟨hbd, hma0⟩ := hdec (him ▸ hload) hpcNat
  have hstep : ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .stepped) := fun env => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbd hwf, hopEq, hsz,
      stepClean_jal (rd := .x0) (ofs := 0) (sz := 2) (.inl rfl)]
    simp only [↓reduceIte, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero, bv32_mask_not1_idem]
    have hpcMask : c.pc &&& ~~~1#32 = c.pc := by
      rw [hpcNat]
      exact bv32_even_and_not1 heven (by have := coreTextBytes_lt_0x1000 cid; omega)
    rw [hpcMask]
  exact ⟨bioCoreMemAccess_none_of_spec hnt hma0,
    noQuantumAccess_of_stepped (hstep { quantum := false }),
    noGpioAccess_of_decoded hnt hnp hbd hng,
    hstep⟩

/-- Constructive `CoreEndState` proof for trapped Core 0 at `0x0210#32`. -/
theorem coreEndState_of_halt {c : BioCoreState} {im : Imem}
    (htr : c.trapped = true) (hpc : c.pc = 0x0210#32) :
    CoreEndState 0 c im :=
  ⟨hpc, by simpa using htr⟩

/-- Single-step `CoreObsIoExec` for Core 0 halt trap (`.hword 0x0000` at `pc = 0x0210`). -/
theorem coreObsIoExec_halt {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded 0 im ∧ c.pc = 0x0210#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
      Q { c with trapped := true } im) :
    CoreObsIoExec 0 [(0x0210#32, none, .halt)] P Q := by
  refine .step (fun c im sh hp him => ?_) (.nil fun _ _ h => h)
  rcases hpre c im hp with ⟨hload, hpc, hnt, hnp, hq⟩
  have hlo : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = 0x0000#16 := by
    rw [hpc, bioFetchHalf_core 0 (him ▸ hload) (pc := 0x0210) (by decide) (by decide)]
    exact core0_halt_hw
  have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hlo]
    rfl
  have hma : decodeMemAccessSpec (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hlo, decodeMemAccessSpec_of_lo16_non32 (lo16 := 0x0000#16)
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) (0#16 ++ 0x0000#16) rfl]
    decide
  have hstep : ∀ env : BioCoreEnv,
      stepCore 0 c sh env = ({ c with trapped := true }, sh, .trapped) := fun env => by
    unfold stepCore
    rw [hnt, hnp]
    simp only [Bool.false_eq_true, ↓reduceIte, hbd]
  refine ⟨hpc, hnt, bioCoreMemAccess_none_of_spec hnt hma,
    noQuantumAccess_of_step (by
      rw [hstep]
      exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩),
    ?_, fun env => ⟨hstep env, him ▸ hq⟩⟩
  unfold NoGpioAccess
  rw [hnt, hnp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (match bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) with | none => True | some _ => _)
  rw [hbd]
  trivial

private theorem coreObsIoExec_pure_ctrl {cid : CoreId} {pc sz : Nat} {pred : Operation → Bool}
    {targetOp : Operation} {nextCore : BioCoreState → BioCoreState}
    (hctrl : checkCtrlAt cid pc sz pred = true)
    (hopOf : ∀ op, pred op = true → op = targetOp)
    (hclean : ∀ c sh env, c.pc = BitVec.ofNat 32 pc →
      (BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc) →
      stepCoreCleanOp cid c sh env targetOp sz = (nextCore c, sh, .stepped))
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧ Q (nextCore c) im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)] P Q := by
  rcases ctrlDecoded_of_checkCtrlAt hctrl with ⟨heven, hlt, d, hwf, hng, hsz, hop, hdec⟩
  have hopEq := hopOf d.instr.op hop
  have hpcMask : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
    bv32_even_and_not1 heven (by have := coreTextBytes_lt_0x1000 cid; omega)
  refine .step (fun c im sh hp him => ?_) (.nil fun _ _ h => h)
  rcases hpre c im hp with ⟨hload, hpc, hnt, hnp, hq⟩
  have ⟨hbd, hma0⟩ := hdec (him ▸ hload) hpc
  have hstep : ∀ env : BioCoreEnv, stepCore cid c sh env = (nextCore c, sh, .stepped) :=
    fun env => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbd hwf, hopEq, hsz]
      exact hclean c sh env hpc hpcMask
  refine ⟨hpc, hnt, bioCoreMemAccess_none_of_spec hnt hma0,
    noQuantumAccess_of_stepped (hstep { quantum := false }),
    noGpioAccess_of_decoded hnt hnp hbd hng,
    fun env => ⟨nextCore c, im, ?_, fun _ _ _ => by rw [him], hq⟩⟩
  have hsh : { sh with imems := sh.imems.set cid im } = sh := by
    rw [← him, vec4_set_get_self]
  rw [hstep env, hsh]

/-- Single-step `CoreObsIoExec` for `JAL rd ofs` (`j` / `jal`). -/
theorem coreObsIoExec_jal {cid : CoreId} {pc : Nat} {rd : Reg} {ofs : Int64} {sz : Nat}
    (hchk : checkJalAt cid pc rd ofs sz = true)
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      Q (if rd = .x0 then
          { c with pc := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 }
         else
          { setSReg c rd ((BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32) with
            pc := (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 }) im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)] P Q := by
  unfold checkJalAt at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  have hrd : rd = .x0 ∨ isWritableSReg rd = true := hchk.1.imp reg_beq_eq id
  exact coreObsIoExec_pure_ctrl hchk.2 (fun _ => op_eq_jal_of_pred)
    (fun c sh env hpc hmask => by rw [stepClean_jal hrd, hpc, hmask]) hpre

/-- Single-step `CoreObsIoExec` for `ret` (`JALR x0 ra 0`). -/
theorem coreObsIoExec_ret {cid : CoreId} {pc sz : Nat}
    (hchk : checkRetAt cid pc sz = true)
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      Q { c with pc := c.regs.X1 &&& ~~~1#32 } im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)] P Q :=
  coreObsIoExec_pure_ctrl hchk (fun _ => op_eq_ret_of_pred)
    (fun _ _ _ _ _ => stepClean_ret) hpre

/-- Single-step `CoreObsIoExec` for a conditional branch (`kind ∈ 0..3`). -/
theorem coreObsIoExec_branch {cid : CoreId} {pc kind : Nat} {rs1 rs2 : Reg}
    {ofs : Int64} {sz : Nat}
    (hchk : checkBranchAt cid pc kind rs1 rs2 ofs sz = true)
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      Q
        { c with
          pc :=
          if evalBrCond kind (getSReg c rs1) (getSReg c rs2) then
          (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
          else
          (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .pure)] P Q := by
  unfold checkBranchAt at hchk
  simp only [Bool.and_eq_true] at hchk
  exact coreObsIoExec_pure_ctrl hchk.2 (fun _ => op_eq_branch_of_pred)
    (fun c sh env hpc hmask => by rw [stepClean_branch hchk.1.1 hchk.1.2, hpc, hmask]) hpre

/-- Single-step `CoreObsIoExec` for `evWait` (`mv rd, x30`) with fixed nonzero `mask`. -/
theorem coreObsIoExec_evWait {cid : CoreId} {pc : Nat} {rd : Reg} {sz : Nat}
    {mask : BitVec 32} (hchk : checkEvWaitAt cid pc rd sz = true) (hmask : mask ≠ 0#32)
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧ c.eventMask = mask ∧
      ∀ v : BitVec 32,
        Q { setSReg c rd v with pc := (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .evWait mask)] P Q := by
  unfold checkEvWaitAt at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hwr, hctrl⟩
  rcases ctrlDecoded_of_checkCtrlAt hctrl with ⟨heven, hlt, d, hwf, hng, hsz, hop, hdec⟩
  have hopEq := op_eq_add_x0_x30_of_pred hop
  have hpcMask : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
    bv32_even_and_not1 heven (by have := coreTextBytes_lt_0x1000 cid; omega)
  refine .step (fun c im sh hp him => ?_) (.nil fun _ _ h => h)
  rcases hpre c im hp with ⟨hload, hpc, hnt, hnp, hem, hq⟩
  have ⟨hbd, hma0⟩ := hdec (him ▸ hload) hpc
  have hblk : (mask &&& sh.aggregatedEvents) = 0#32 →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked .event) := fun hz env => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbd hwf, hopEq, hsz]
    exact stepClean_evWait_blocked (hem.symm ▸ hmask) (hem.symm ▸ hz)
  have hok : (mask &&& sh.aggregatedEvents) ≠ 0#32 →
      ∀ env : BioCoreEnv,
        stepCore cid c sh env =
          ({ setSReg c rd sh.aggregatedEvents with
              pc := (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 }, sh, .stepped) :=
    fun hnz env => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbd hwf, hopEq, hsz,
        stepClean_evWait_step hwr (hem.symm ▸ hnz), hpc, hpcMask]
  have hnq : NoQuantumAccess cid c sh := by
    by_cases hz : (mask &&& sh.aggregatedEvents) = 0#32
    · exact noQuantumAccess_of_step (by
        rw [hblk hz]
        exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)
    · exact noQuantumAccess_of_stepped (hok hz { quantum := false })
  refine ⟨hpc, hnt, bioCoreMemAccess_none_of_spec hnt hma0, hnq,
    noGpioAccess_of_decoded hnt hnp hbd hng,
    hblk, fun hnz env => ⟨_, hok hnz env, him ▸ hq sh.aggregatedEvents⟩⟩

/-- Single-step `CoreObsIoExec` for `readClk` (`mv rd, x31`). -/
theorem coreObsIoExec_readClk {cid : CoreId} {pc : Nat} {rd : Reg} {sz : Nat}
    (hchk : checkReadClkAt cid pc rd sz = true)
    {P Q : BioCoreState → Imem → Prop}
    (hpre : ∀ c im, P c im →
      coreImemLoaded cid im ∧ c.pc = BitVec.ofNat 32 pc ∧
      c.trapped = false ∧ c.pendingWb = none ∧
      ∀ v : BitVec 32,
        Q { setSReg c rd v with pc := (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } im) :
    CoreObsIoExec cid [(BitVec.ofNat 32 pc, none, .readClk)] P Q := by
  unfold checkReadClkAt at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hwr, hctrl⟩
  rcases ctrlDecoded_of_checkCtrlAt hctrl with ⟨heven, hlt, d, hwf, hng, hsz, hop, hdec⟩
  have hopEq := op_eq_add_x0_x31_of_pred hop
  have hpcMask : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
    bv32_even_and_not1 heven (by have := coreTextBytes_lt_0x1000 cid; omega)
  refine .step (fun c im sh hp him => ?_) (.nil fun _ _ h => h)
  rcases hpre c im hp with ⟨hload, hpc, hnt, hnp, hq⟩
  have ⟨hbd, hma0⟩ := hdec (him ▸ hload) hpc
  have hstep : ∀ env : BioCoreEnv,
      stepCore cid c sh env =
        ({ setSReg c rd ((BitVec.ofNat 2 cid.val) ++ env.clkCount) with
            pc := (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 }, sh, .stepped) :=
    fun env => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hbd hwf, hopEq, hsz,
        stepClean_readClk hwr, hpc, hpcMask]
  refine ⟨hpc, hnt, bioCoreMemAccess_none_of_spec hnt hma0,
    noQuantumAccess_of_stepped (hstep { quantum := false }),
    noGpioAccess_of_decoded hnt hnp hbd hng,
    fun env => ⟨_, hstep env, him ▸ hq _⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
