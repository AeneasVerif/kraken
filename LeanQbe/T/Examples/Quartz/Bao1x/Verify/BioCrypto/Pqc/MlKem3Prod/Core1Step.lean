/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core1Dispatch
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# O(1) Pure RV32IMC + `{x26, x27}` + Local-SRAM `CoreIoExec` Stepper (`MlKem3Prod.Core1Step`)

Fast, zero-Kraken-TCB 1-step `CoreIoExec` engine over `BioIsa.Clean`
(`stepCore_eq_clean_of_wellFormed`)
covering every non-IO RV32IMC + Zmmul + `{x26, x27}` + local-SRAM instruction executed by
`k4_mlkem3_768_prod_c1` and `k4_mlkem3_768_prod_c2`:

1. Unified `{x0..x15, x26, x27}` register read/write (`bioGetReg`, `bioSetReg`).
2. `evalBioOp` + `coreIoExec_evalBioOp`: single 1-step `CoreIoExec` theorem for `LUI`, `ADDI`,
   `ANDI`, `XORI`, `SLLI`, `SRLI`, `SRAI`, `ADD`, `SUB`, `AND`, `OR`, `XOR`, `SLL`, `SRL`,
   `MUL`, `MULHU`, `JAL`, `JALR`, `BEQ`, `BNE`, `BLT`, `BGE`, `BGEU`, `LW`, `LHU`, `SW`, `SH`.
3. Exact local-SRAM `< 0x1000` read-after-write, `ImemMatchesImage`, and `readBioWords`
   frame/update lemmas for `SW` (`bioWriteWord32`) and `SH` (`bioWriteHalf`).
4. Clean `CoreIoExec` sequencing & bounded loop combinators (`coreIoExec_seq`, `coreIoExec_iter`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Unified `{x0..x15, x26, x27}` Register Accessors -/

/-- Read any RV32E + `{x26, x27}` scratch register from `BioCoreState`. -/
def bioGetReg (c : BioCoreState) (r : Reg) : BitVec 32 :=
  if r.toNat < 16 then c.regs.get r
  else if r = .x26 then c.gpioMask
  else if r = .x27 then c.eventMask
  else 0#32

/-- Write any RV32E + `{x26, x27}` scratch register in `BioCoreState` (`x0` is a no-op). -/
def bioSetReg (c : BioCoreState) (r : Reg) (v : BitVec 32) : BioCoreState :=
  if r = .x0 then c
  else if r.toNat < 16 then { c with regs := c.regs.set r v }
  else if r = .x26 then { c with gpioMask := v }
  else if r = .x27 then { c with eventMask := v }
  else c

theorem bioGetReg_x0 (c : BioCoreState) : bioGetReg c .x0 = 0#32 := rfl

theorem bioSetReg_x0 (c : BioCoreState) (v : BitVec 32) : bioSetReg c .x0 v = c := rfl

theorem bioSetReg_pc (c : BioCoreState) (r : Reg) (v : BitVec 32) :
    (bioSetReg c r v).pc = c.pc := by
  cases r <;> rfl

theorem bioSetReg_trapped (c : BioCoreState) (r : Reg) (v : BitVec 32) :
    (bioSetReg c r v).trapped = c.trapped := by
  cases r <;> rfl

theorem bioSetReg_pendingWb (c : BioCoreState) (r : Reg) (v : BitVec 32) :
    (bioSetReg c r v).pendingWb = c.pendingWb := by
  cases r <;> rfl

theorem bioGetReg_set_same (c : BioCoreState) (r : Reg) (v : BitVec 32)
    (hr0 : r ≠ .x0) (hsc : isRv32eScratchReg r = true) :
    bioGetReg (bioSetReg c r v) r = v := by
  cases r <;> first | exact absurd rfl hr0 | exact absurd hsc (by decide) | rfl

theorem bioGetReg_set_ne (c : BioCoreState) (r₁ r₂ : Reg) (v : BitVec 32)
    (hne : r₁ ≠ r₂) : bioGetReg (bioSetReg c r₁ v) r₂ = bioGetReg c r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl hne | rfl

theorem bioGetReg_with_pc (c : BioCoreState) (p : BitVec 32) (r : Reg) :
    bioGetReg { c with pc := p } r = bioGetReg c r := by
  cases r <;> rfl

theorem bioSetReg_with_pc (c : BioCoreState) (r : Reg) (v p : BitVec 32) :
    bioSetReg { c with pc := p } r v = { bioSetReg c r v with pc := p } := by
  cases r <;> rfl

/-! ## 2. Pure RV32IMC + `{x26, x27}` + Local-SRAM Evaluator & `CoreIoExec` Rule -/

/-- Exact 1-step evaluator for all pure RV32IMC + Zmmul + `{x26, x27}` + local-SRAM instructions
used in `k4_mlkem3_768_prod_c{1,2}`. -/
def evalBioOp (cid : CoreId) (op : Operation) (sz : Nat)
    (c : BioCoreState) (sh : BioSharedState) : Option (BioCoreState × BioSharedState) :=
  let nextPc := (c.pc + BitVec.ofNat 32 sz) &&& ~~~1#32
  match op with
  | .LUI rd (.int64 imm) =>
    some ({ bioSetReg c rd (imm.toBitVec.setWidth 32 <<< 12) with pc := nextPc }, sh)
  | .ADDI rd rs (.int64 imm) =>
    some ({ bioSetReg c rd (bioGetReg c rs + imm.toBitVec.setWidth 32) with pc := nextPc }, sh)
  | .ANDI rd rs (.int64 imm) =>
    some ({ bioSetReg c rd (bioGetReg c rs &&& imm.toBitVec.setWidth 32) with pc := nextPc }, sh)
  | .XORI rd rs (.int64 imm) =>
    some ({ bioSetReg c rd (bioGetReg c rs ^^^ imm.toBitVec.setWidth 32) with pc := nextPc }, sh)
  | .SLLI rd rs shamt =>
    if shamt < 32 then
      some ({ bioSetReg c rd (bioGetReg c rs <<< shamt) with pc := nextPc }, sh)
    else none
  | .SRLI rd rs shamt =>
    if shamt < 32 then
      some ({ bioSetReg c rd (bioGetReg c rs >>> shamt) with pc := nextPc }, sh)
    else none
  | .SRAI rd rs shamt =>
    if shamt < 32 then
      some ({ bioSetReg c rd (BitVec.sshiftRight (bioGetReg c rs) shamt) with pc := nextPc }, sh)
    else none
  | .ADD rd r1 r2 =>
    some ({ bioSetReg c rd (bioGetReg c r1 + bioGetReg c r2) with pc := nextPc }, sh)
  | .SUB rd r1 r2 =>
    some ({ bioSetReg c rd (bioGetReg c r1 - bioGetReg c r2) with pc := nextPc }, sh)
  | .AND rd r1 r2 =>
    some ({ bioSetReg c rd (bioGetReg c r1 &&& bioGetReg c r2) with pc := nextPc }, sh)
  | .OR rd r1 r2 =>
    some ({ bioSetReg c rd (bioGetReg c r1 ||| bioGetReg c r2) with pc := nextPc }, sh)
  | .XOR rd r1 r2 =>
    some ({ bioSetReg c rd (bioGetReg c r1 ^^^ bioGetReg c r2) with pc := nextPc }, sh)
  | .SLL rd r1 r2 =>
    let v := bioGetReg c r1 <<< ((bioGetReg c r2).toNat % 32)
    some ({ bioSetReg c rd v with pc := nextPc }, sh)
  | .SRL rd r1 r2 =>
    let v := bioGetReg c r1 >>> ((bioGetReg c r2).toNat % 32)
    some ({ bioSetReg c rd v with pc := nextPc }, sh)
  | .MUL rd r1 r2 =>
    some ({ bioSetReg c rd (bioGetReg c r1 * bioGetReg c r2) with pc := nextPc }, sh)
  | .MULHU rd r1 r2 =>
    let prod := (bioGetReg c r1).zeroExtend 64 * (bioGetReg c r2).zeroExtend 64
    some ({ bioSetReg c rd ((prod >>> 32).setWidth 32) with pc := nextPc }, sh)
  | .JAL rd (.int64 imm) =>
    some ({ bioSetReg c rd nextPc with pc := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 }, sh)
  | .JALR rd rs (.int64 imm) =>
    let tgt := (bioGetReg c rs + imm.toBitVec.setWidth 32) &&& ~~~1#32
    some ({ bioSetReg c rd nextPc with pc := tgt }, sh)
  | .BEQ r1 r2 (.int64 imm) =>
    let taken := bioGetReg c r1 == bioGetReg c r2
    let tgt := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    some ({ c with pc := if taken then tgt else nextPc }, sh)
  | .BNE r1 r2 (.int64 imm) =>
    let taken := bioGetReg c r1 != bioGetReg c r2
    let tgt := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    some ({ c with pc := if taken then tgt else nextPc }, sh)
  | .BLT r1 r2 (.int64 imm) =>
    let taken := (bioGetReg c r1).slt (bioGetReg c r2)
    let tgt := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    some ({ c with pc := if taken then tgt else nextPc }, sh)
  | .BGE r1 r2 (.int64 imm) =>
    let taken := !((bioGetReg c r1).slt (bioGetReg c r2))
    let tgt := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    some ({ c with pc := if taken then tgt else nextPc }, sh)
  | .BGEU r1 r2 (.int64 imm) =>
    let taken := !((bioGetReg c r1).ult (bioGetReg c r2))
    let tgt := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    some ({ c with pc := if taken then tgt else nextPc }, sh)
  | .LW rd ⟨base, .int64 off⟩ =>
    let addr := bioGetReg c base + off.toBitVec.setWidth 32
    some ({ bioSetReg c rd (bioReadWord32 cid sh addr) with pc := nextPc }, sh)
  | .LHU rd ⟨base, .int64 off⟩ =>
    let addr := bioGetReg c base + off.toBitVec.setWidth 32
    some ({ bioSetReg c rd ((bioReadHalf cid sh addr).zeroExtend 32) with pc := nextPc }, sh)
  | .SW rs ⟨base, .int64 off⟩ =>
    let addr := bioGetReg c base + off.toBitVec.setWidth 32
    if addr.toNat < 0x1000 then
      some ({ c with pc := nextPc }, bioWriteWord32 cid sh addr (bioGetReg c rs))
    else none
  | .SH rs ⟨base, .int64 off⟩ =>
    let addr := bioGetReg c base + off.toBitVec.setWidth 32
    if addr.toNat < 0x1000 then
      some ({ c with pc := nextPc }, bioWriteHalf cid sh addr ((bioGetReg c rs).setWidth 16))
    else none
  | _ => none

private theorem isScratch_noBlock (r : Reg) (hr : isRv32eScratchReg r = true) :
    fifoMaskOfReg r = 0#4 ∧ (r == .x30) = false ∧
    (∀ s e, checkWriteBlock s e r = none) ∧
    (∀ c s v, applyDeviceWrite c s r v = (bioSetReg c r v, s)) ∧
    (∀ cid c s e, readBioReg cid c s e r = bioGetReg c r) := by
  cases r <;>
    first
    | exact absurd hr (by decide)
    | exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem evalReg_scratch_get (cid : CoreId) (c : BioCoreState) (s : BioSharedState)
    (e : BioCoreEnv) (op : Operation) (r : Reg)
    (hop : opUsesOnlyRv32eScratchRegs op = true)
    (hmem : (opSrcRegs op).1 = some r ∨ (opSrcRegs op).2 = some r) :
    (archEvalRegs cid c s e op).get r = bioGetReg c r := by
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  unfold archEvalRegs
  rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
  rw [hsrc] at hop hmem
  dsimp only at hop hmem ⊢
  cases s1 with
  | none =>
    cases s2 with
    | none => rcases hmem with h | h <;> cases h
    | some r2 =>
      dsimp only
      have hEq : r2 = r := by rcases hmem with h | h; cases h; exact Option.some.inj h
      subst hEq
      have ⟨_, _, _, _, hrd⟩ := isScratch_noBlock r2 hop.2
      by_cases h16 : r2.toNat ≥ 16
      · have hne0 : r2 ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
        rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hrd]
      · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega)]
        simp [bioGetReg, show r2.toNat < 16 by omega]
  | some r1 =>
    cases s2 with
    | none =>
      dsimp only
      have hEq : r1 = r := by rcases hmem with h | h; exact Option.some.inj h; cases h
      subst hEq
      have ⟨_, _, _, _, hrd⟩ := isScratch_noBlock r1 hop.1.2
      by_cases h16 : r1.toNat ≥ 16
      · have hne0 : r1 ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
        rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hrd]
      · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega)]
        simp [bioGetReg, show r1.toNat < 16 by omega]
    | some r2 =>
      dsimp only
      have ⟨_, _, _, _, hrd1⟩ := isScratch_noBlock r1 hop.1.2
      have ⟨_, _, _, _, hrd2⟩ := isScratch_noBlock r2 hop.2
      have hmem' : r = r1 ∨ r = r2 := by
        rcases hmem with h | h
        · left; exact (Option.some.inj h).symm
        · right; exact (Option.some.inj h).symm
      by_cases hx2 : r = r2
      · subst hx2
        by_cases h16_2 : r.toNat ≥ 16
        · have hne0 : r ≠ .x0 := fun h => by rw [h] at h16_2; exact absurd h16_2 (by decide)
          rw [ite_eq_left h16_2, RegFile.get_set_same _ hne0, hrd2]
        · rw [ite_eq_right h16_2]
          by_cases h12 : r1 = r
          · subst h12
            rw [ite_eq_right h16_2, BioRegs.toRegFile_get_lt16 _ (by omega)]
            simp [bioGetReg, show r1.toNat < 16 by omega]
          · by_cases h16_1 : r1.toNat ≥ 16
            · rw [ite_eq_left h16_1, RegFile.get_set_of_ne _ h12,
                BioRegs.toRegFile_get_lt16 _ (by omega)]
              simp [bioGetReg, show r.toNat < 16 by omega]
            · rw [ite_eq_right h16_1, BioRegs.toRegFile_get_lt16 _ (by omega)]
              simp [bioGetReg, show r.toNat < 16 by omega]
      · have hx1 : r = r1 := by rcases hmem' with h | h; exact h; exact absurd h hx2
        subst hx1
        have hne : r2 ≠ r := fun h => hx2 h.symm
        by_cases h16_2 : r2.toNat ≥ 16
        · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ hne]
          by_cases h16_1 : r.toNat ≥ 16
          · have hne0 : r ≠ .x0 := fun h => by rw [h] at h16_1; exact absurd h16_1 (by decide)
            rw [ite_eq_left h16_1, RegFile.get_set_same _ hne0, hrd1]
          · rw [ite_eq_right h16_1, BioRegs.toRegFile_get_lt16 _ (by omega)]
            simp [bioGetReg, show r.toNat < 16 by omega]
        · rw [ite_eq_right h16_2]
          by_cases h16_1 : r.toNat ≥ 16
          · have hne0 : r ≠ .x0 := fun h => by rw [h] at h16_1; exact absurd h16_1 (by decide)
            rw [ite_eq_left h16_1, RegFile.get_set_same _ hne0, hrd1]
          · rw [ite_eq_right h16_1, BioRegs.toRegFile_get_lt16 _ (by omega)]
            simp [bioGetReg, show r.toNat < 16 by omega]

private theorem pure_readCheck_pop (c : BioCoreState) (s : BioSharedState) (op : Operation)
    (hop : opUsesOnlyRv32eScratchRegs op = true) :
    checkArchReadBlock c s op = none ∧ popMaskedFifos s (archFifoRdMask op) = s := by
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
  rw [hsrc] at hop
  dsimp only at hop
  have hmsk : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask; rw [hsrc]; dsimp only
    cases s1 with
    | none =>
      cases s2 with
      | none => rfl
      | some r2 => simp [(isScratch_noBlock r2 hop.2).1]
    | some r1 =>
      cases s2 with
      | none => simp [(isScratch_noBlock r1 hop.1.2).1]
      | some r2 => simp [(isScratch_noBlock r1 hop.1.2).1, (isScratch_noBlock r2 hop.2).1]
  have hev : archEventRd op = false := by
    unfold archEventRd; rw [hsrc]; dsimp only
    cases s1 with
    | none =>
      cases s2 with
      | none => rfl
      | some r2 => simp [(isScratch_noBlock r2 hop.2).2.1]
    | some r1 =>
      cases s2 with
      | none => simp [(isScratch_noBlock r1 hop.1.2).2.1]
      | some r2 => simp [(isScratch_noBlock r1 hop.1.2).2.1, (isScratch_noBlock r2 hop.2).2.1]
  refine ⟨by unfold checkArchReadBlock; rw [hmsk, hev]; rfl,
    by rw [hmsk]; unfold popMaskedFifos; rfl⟩

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem finish_regWrite (cid : CoreId) (c : BioCoreState) (s : BioSharedState)
    (e : BioCoreEnv) (op : Operation) (sz : Nat) (rd : Reg) (nextPc v : BitVec 32)
    (wbVal? : Option (BitVec 32))
    (hrd : isRv32eScratchReg rd = true) (harch : opArchRd op = if rd == .x0 then none else some rd)
    (hwb : rd ≠ .x0 → wbVal? = some v)
    (hdp : execBioDatapathOp cid s (archEvalRegs cid c s e op) (c.pc &&& ~~~1#32) op sz
      (opArchRd op) = some (nextPc, wbVal?, s))
    (hrb : checkArchReadBlock c s op = none) (hpop : popMaskedFifos s (archFifoRdMask op) = s) :
    stepCoreCleanOp cid c s e op sz = ({ bioSetReg c rd v with pc := nextPc }, s, .stepped) := by
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, hpop, hdp, harch]
  by_cases h0 : rd = .x0
  · subst h0; rfl
  · have hbf : (rd == .x0) = false := reg_beq_x0_false h0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hwb h0]
    have ⟨_, _, hcw, hdw, _⟩ := isScratch_noBlock rd hrd
    rw [hcw]; dsimp only; rw [hdw]

private theorem sw32_of_ze64_even (x : BitVec 32) :
    (Int64.ofBitVec ((x &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      x &&& ~~~1#32 := by
  wnf_omega

private theorem sw32_of_ze64 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  wnf_omega

private theorem pc_add_imm_eq (pc : BitVec 32) (imm : Int64) :
    ((Int64.ofBitVec (pc.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32 =
      (pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  change ((Int64.ofBitVec (pc.zeroExtend 64)).toBitVec + imm.toBitVec).setWidth 32 &&& ~~~1#32 = _
  rw [Int64.toBitVec_ofBitVec]
  generalize imm.toBitVec = y
  wnf_omega

private theorem mem_loadInt_empty_none (addr : BitVec 32) {n : Nat} (hn : 0 < n) :
    Mem.loadInt (∅ : Mem 32) addr n = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases n with
  | zero => omega
  | succ n' =>
    rw [List.range_succ_eq_map]
    simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem wordMem_readWord_writeMasked_same {n : Nat} (m : WordMem n) (idx : BitVec n)
    (wdata : BitVec 32) (wstrb : BitVec 4) :
    (m.writeMasked idx wdata wstrb).readWord idx =
      if wstrb == 0#4 then m.readWord idx else mergeWordMask (m.readWord idx) wdata wstrb := by
  unfold WordMem.writeMasked
  split
  · rfl
  · exact WordMem.readWord_writeWord_same m idx _

private theorem wordMem_readWord_writeMasked_ne {n : Nat} (m : WordMem n) {idx₁ idx₂ : BitVec n}
    (hne : idx₁ ≠ idx₂) (wdata : BitVec 32) (wstrb : BitVec 4) :
    (m.writeMasked idx₁ wdata wstrb).readWord idx₂ = m.readWord idx₂ := by
  unfold WordMem.writeMasked
  split
  · rfl
  · exact WordMem.readWord_writeWord_ne m hne _

private theorem evalBioEffects_require_read {cid s a n k} :
    evalBioEffects cid s (Kraken.require_access Kraken.Effects.require_read_access a n k) =
      evalBioEffects cid s (k ()) := by
  unfold Kraken.require_access; dsimp only; split <;> simp [evalBioEffects]

private theorem evalBioEffects_require_write {cid s a n k} :
    evalBioEffects cid s (Kraken.require_access Kraken.Effects.require_write_access a n k) =
      evalBioEffects cid s (k ()) := by
  unfold Kraken.require_access; dsimp only; split <;> simp [evalBioEffects]

private theorem bioWriteMasked_local_gpio (cid : CoreId) (sh : BioSharedState)
    (g : GpioState) (addr v : BitVec 32) (strb : BitVec 4) (hloc : addr.toNat < 0x1000) :
    bioWriteMasked cid { sh with gpio := g } addr v strb =
      { bioWriteMasked cid sh addr v strb with gpio := g } := by
  unfold bioWriteMasked routeAddr
  have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  simp only [htop, beq_self_eq_true, ↓reduceIte]

private theorem bioWriteMasked_local_comm (cid : CoreId) (sh : BioSharedState)
    (addr v : BitVec 32) (strb : BitVec 4) (hloc : addr.toNat < 0x1000) :
    SharedCommStateEq (bioWriteMasked cid sh addr v strb) sh ∧
    (bioWriteMasked cid sh addr v strb).gpio = sh.gpio ∧
    ∀ o : CoreId, o ≠ cid → (bioWriteMasked cid sh addr v strb).imems.get o = sh.imems.get o := by
  unfold bioWriteMasked routeAddr
  have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  simp only [htop, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial, fun o ho => ?_⟩
  rcases cid with ⟨a, ha⟩
  rcases o with ⟨b, hb⟩
  have hab : a ≠ b := fun h => ho (Fin.ext h.symm)
  cases sh.imems
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hab
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

private theorem vec4_get_set_eq {α : Type} (v : Vec4 α) (i : CoreId) (x : α) :
    (v.set i x).get i = x := by
  rcases i with ⟨n, hn⟩
  cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem evalBioOp_gpio (cid : CoreId) (op : Operation) (sz : Nat)
    (c c' : BioCoreState) (sh sh' : BioSharedState) (g : GpioState)
    (hev : evalBioOp cid op sz c sh = some (c', sh')) :
    evalBioOp cid op sz c { sh with gpio := g } = some (c', { sh' with gpio := g }) := by
  cases op with
  | LUI _ imm | ADDI _ _ imm | ANDI _ _ imm | XORI _ _ imm | JAL _ imm | JALR _ _ imm
  | BEQ _ _ imm | BNE _ _ imm | BLT _ _ imm | BGE _ _ imm | BGEU _ _ imm =>
    cases imm <;> simp_all [evalBioOp]
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
    simp only [evalBioOp] at hev ⊢
    split at hev
    · rename_i hs
      rw [ite_eq_left hs]
      simp only [Option.some.injEq, Prod.mk.injEq] at hev ⊢
      exact ⟨hev.1, congrArg (fun x => { x with gpio := g }) hev.2⟩
    · cases hev
  | ADD _ _ _ | SUB _ _ _ | AND _ _ _ | OR _ _ _
  | XOR _ _ _ | SLL _ _ _ | SRL _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    simp_all [evalBioOp]
  | LW _ src | LHU _ src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev ⊢
      exact ⟨hev.1, congrArg (fun x => { x with gpio := g }) hev.2⟩
    | _ => simp [evalBioOp] at hev
  | SW rs dst =>
    rcases dst with ⟨b, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp] at hev ⊢
      split at hev
      · rename_i hloc
        rw [ite_eq_left hloc]; simp only [Option.some.injEq, Prod.mk.injEq] at hev ⊢
        exact ⟨hev.1, by rw [← hev.2]; exact bioWriteMasked_local_gpio _ _ _ _ _ _ hloc⟩
      · cases hev
    | _ => simp [evalBioOp] at hev
  | SH rs dst =>
    rcases dst with ⟨b, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp] at hev ⊢
      split at hev
      · rename_i hloc
        rw [ite_eq_left hloc]; simp only [Option.some.injEq, Prod.mk.injEq] at hev ⊢
        exact ⟨hev.1, by rw [← hev.2]; exact bioWriteMasked_local_gpio _ _ _ _ _ _ hloc⟩
      · cases hev
    | _ => simp [evalBioOp] at hev
  | _ => simp [evalBioOp] at hev

private theorem evalBioOp_comm (cid : CoreId) (op : Operation) (sz : Nat)
    (c c' : BioCoreState) (sh sh' : BioSharedState)
    (hev : evalBioOp cid op sz c sh = some (c', sh')) :
    SharedCommStateEq sh' sh ∧ sh'.gpio = sh.gpio ∧
    ∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh.imems.get o := by
  cases op with
  | LUI _ imm | ADDI _ _ imm | ANDI _ _ imm | XORI _ _ imm | JAL _ imm | JALR _ _ imm
  | BEQ _ _ imm | BNE _ _ imm | BLT _ _ imm | BGE _ _ imm | BGEU _ _ imm =>
    cases imm with
    | int64 _ =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2 ▸ ⟨sharedCommStateEq_refl _, rfl, fun _ _ => rfl⟩
    | _ => simp [evalBioOp] at hev
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
    simp only [evalBioOp] at hev
    split at hev
    · simp only [Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2 ▸ ⟨sharedCommStateEq_refl _, rfl, fun _ _ => rfl⟩
    · cases hev
  | ADD _ _ _ | SUB _ _ _ | AND _ _ _ | OR _ _ _
  | XOR _ _ _ | SLL _ _ _ | SRL _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    exact hev.2 ▸ ⟨sharedCommStateEq_refl _, rfl, fun _ _ => rfl⟩
  | LW _ src | LHU _ src =>
    rcases src with ⟨b, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2 ▸ ⟨sharedCommStateEq_refl _, rfl, fun _ _ => rfl⟩
    | _ => simp [evalBioOp] at hev
  | SW rs dst | SH rs dst =>
    rcases dst with ⟨b, off⟩
    cases off with
    | int64 _ =>
      simp only [evalBioOp] at hev
      split at hev
      · rename_i hloc
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        exact hev.2 ▸ bioWriteMasked_local_comm cid sh _ _ _ hloc
      · cases hev
    | _ => simp [evalBioOp] at hev
  | _ => simp [evalBioOp] at hev

private theorem stepClean_evalBioOp_sw (cid : CoreId) (c c' : BioCoreState)
    (s sh' : BioSharedState) (e : BioCoreEnv) (rs base : Reg) (k : Int64) (sz : Nat)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hop : opUsesOnlyRv32eScratchRegs (.SW rs ⟨base, .int64 k⟩) = true)
    (hev : evalBioOp cid (.SW rs ⟨base, .int64 k⟩) sz c s = some (c', sh')) :
    stepCoreCleanOp cid c s e (.SW rs ⟨base, .int64 k⟩) sz = (c', sh', .stepped) := by
  have ⟨hrb, hpop⟩ := pure_readCheck_pop c s (.SW rs ⟨base, .int64 k⟩) hop
  simp only [evalBioOp] at hev
  split at hev
  · simp only [Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have hb := evalReg_scratch_get cid c s e (.SW rs ⟨base, .int64 k⟩) base hop (Or.inl rfl)
    have hrs := evalReg_scratch_get cid c s e (.SW rs ⟨base, .int64 k⟩) rs hop (Or.inr rfl)
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hpop, show opArchRd (.SW rs ⟨base, .int64 k⟩) = none from rfl]
    unfold execBioDatapathOp Operation.interp MachineData.store
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, MemExpr.eval, ConstExpr.interp!,
      MemWidth.bytes, MemWidth.bits, isFenceOp]
    simp only [heven, hb, hrs]
    cases hal : isAligned .W32 (bioGetReg c base + k.toBitVec.setWidth 32)
    · simp only [Bool.not_false, ↓reduceIte]
      dsimp only [evalBioEffects, execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      rw [hb, hrs]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_require_write, mem_loadInt_empty_none _ (by omega)]
      dsimp only [evalBioEffects, Option.map]
      simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
      rw [sw32_of_ze64_even]
  · cases hev

private theorem stepClean_evalBioOp_sh (cid : CoreId) (c c' : BioCoreState)
    (s sh' : BioSharedState) (e : BioCoreEnv) (rs base : Reg) (k : Int64) (sz : Nat)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hop : opUsesOnlyRv32eScratchRegs (.SH rs ⟨base, .int64 k⟩) = true)
    (hev : evalBioOp cid (.SH rs ⟨base, .int64 k⟩) sz c s = some (c', sh')) :
    stepCoreCleanOp cid c s e (.SH rs ⟨base, .int64 k⟩) sz = (c', sh', .stepped) := by
  have ⟨hrb, hpop⟩ := pure_readCheck_pop c s (.SH rs ⟨base, .int64 k⟩) hop
  simp only [evalBioOp] at hev
  split at hev
  · simp only [Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have hb := evalReg_scratch_get cid c s e (.SH rs ⟨base, .int64 k⟩) base hop (Or.inl rfl)
    have hrs := evalReg_scratch_get cid c s e (.SH rs ⟨base, .int64 k⟩) rs hop (Or.inr rfl)
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hpop, show opArchRd (.SH rs ⟨base, .int64 k⟩) = none from rfl]
    unfold execBioDatapathOp Operation.interp MachineData.store
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, MemExpr.eval, ConstExpr.interp!,
      MemWidth.bytes, MemWidth.bits, isFenceOp]
    simp only [heven, hb, hrs]
    cases hal : isAligned .W16 (bioGetReg c base + k.toBitVec.setWidth 32)
    · simp only [Bool.not_false, ↓reduceIte]
      dsimp only [evalBioEffects, execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
      rw [hb, hrs]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalBioEffects_require_write, mem_loadInt_empty_none _ (by omega)]
      dsimp only [evalBioEffects, Option.map]
      simp only [show (16 == 8) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
      rw [sw32_of_ze64_even]
  · cases hev

private theorem stepClean_evalBioOp (cid : CoreId) (c c' : BioCoreState) (s sh' : BioSharedState)
    (e : BioCoreEnv) (op : Operation) (sz : Nat)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hop : opUsesOnlyRv32eScratchRegs op = true)
    (hev : evalBioOp cid op sz c s = some (c', sh')) :
    stepCoreCleanOp cid c s e op sz = (c', sh', .stepped) := by
  have ⟨hrb, hpop⟩ := pure_readCheck_pop c s op hop
  have hrdSc : ∀ r, opArchRd op = some r → isRv32eScratchReg r = true := fun r hr => by
    unfold opUsesOnlyRv32eScratchRegs at hop
    simp only [Bool.and_eq_true, hr] at hop
    exact hop.1.1
  have hdest :
      ∀ r, (opArchRd op = if r == .x0 then none else some r) → isRv32eScratchReg r = true :=
    fun r h => by
      by_cases h0 : r = .x0
      · subst h0; rfl
      · rw [reg_beq_x0_false h0] at h; exact hrdSc r h
  have hdpReg : ∀ (rd : Reg) (v : BitVec 32),
      opArchRd op = (if rd == .x0 then none else some rd) →
      some ((c.pc + BitVec.ofNat 32 sz) &&& ~~~1#32,
        (opArchRd op).map (fun r => ((archEvalRegs cid c s e op).set rd v).get r), s) =
      some ((c.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, if rd == .x0 then none else some v, s) := by
    intro rd v harch
    rw [harch]
    by_cases h0 : rd = .x0
    · subst h0; rfl
    · simp [reg_beq_x0_false h0, RegFile.get_set_same _ h0]
  have hdpRegPC : ∀ (pc' : BitVec 32) (rd : Reg) (v : BitVec 32),
      opArchRd op = (if rd == .x0 then none else some rd) →
      some (pc',
        (opArchRd op).map (fun r => ((archEvalRegs cid c s e op).set rd v).get r), s) =
      some (pc', if rd == .x0 then none else some v, s) := by
    intro pc' rd v harch
    rw [harch]
    by_cases h0 : rd = .x0
    · subst h0; rfl
    · simp [reg_beq_x0_false h0, RegFile.get_set_same _ h0]
  have finishStd : ∀ (rd : Reg) (nextPc v : BitVec 32),
      opArchRd op = (if rd == .x0 then none else some rd) →
      execBioDatapathOp cid s (archEvalRegs cid c s e op) (c.pc &&& ~~~1#32) op sz
        (opArchRd op) = some (nextPc, if rd == .x0 then none else some v, s) →
      stepCoreCleanOp cid c s e op sz = ({ bioSetReg c rd v with pc := nextPc }, s, .stepped) :=
    fun rd nextPc v harch hdp =>
      finish_regWrite cid c s e op sz rd nextPc v _ (hdest rd harch) harch
        (fun h0 => by simp [reg_beq_x0_false h0]) hdp hrb hpop
  have hevIdem : ∀ x : BitVec 32, (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 :=
    fun x => by wnf_omega
  have hbrPC : ∀ (k : Int64),
      BitVec.setWidth 32 (Int64.ofBitVec (BitVec.zeroExtend 64 c.pc) + k).toBitVec &&& ~~~1#32 =
        c.pc + BitVec.setWidth 32 k.toBitVec &&& ~~~1#32 := pc_add_imm_eq c.pc
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
        isFenceOp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heven, sw32_of_ze64_even, BitVec.signExtend_eq]; exact hdpReg rd _ rfl
    | _ => simp [evalBioOp] at hev
  | ADDI rd rs imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.ADDI rd rs (.int64 k)) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
        isFenceOp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heven, sw32_of_ze64_even, hrs]; exact hdpReg rd _ rfl
    | _ => simp [evalBioOp] at hev
  | ANDI rd rs imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.ANDI rd rs (.int64 k)) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
        isFenceOp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heven, sw32_of_ze64_even, hrs]; exact hdpReg rd _ rfl
    | _ => simp [evalBioOp] at hev
  | XORI rd rs imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.XORI rd rs (.int64 k)) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
        isFenceOp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heven, sw32_of_ze64_even, hrs]; exact hdpReg rd _ rfl
    | _ => simp [evalBioOp] at hev
  | SLLI rd rs shamt =>
    simp only [evalBioOp] at hev
    split at hev
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.SLLI rd rs shamt) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, isFenceOp]
      rw [heven, decide_eq_true hs]
      dsimp only [evalBioEffects]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sw32_of_ze64_even, hrs]; exact hdpReg rd _ rfl
    · cases hev
  | SRLI rd rs shamt =>
    simp only [evalBioOp] at hev
    split at hev
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.SRLI rd rs shamt) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, isFenceOp]
      rw [heven, decide_eq_true hs]
      dsimp only [evalBioEffects]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sw32_of_ze64_even, hrs]; exact hdpReg rd _ rfl
    · cases hev
  | SRAI rd rs shamt =>
    simp only [evalBioOp] at hev
    split at hev
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.SRAI rd rs shamt) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, isFenceOp]
      rw [heven, decide_eq_true hs]
      dsimp only [evalBioEffects]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sw32_of_ze64_even, hrs]; exact hdpReg rd _ rfl
    · cases hev
  | ADD rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.ADD rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.ADD rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | SUB rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.SUB rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.SUB rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | AND rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.AND rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.AND rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | OR rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.OR rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.OR rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | XOR rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.XOR rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.XOR rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | SLL rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.SLL rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.SLL rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | SRL rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.SRL rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.SRL rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | MUL rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.MUL rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.MUL rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | MULHU rd r1 r2 =>
    simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    have h1 := evalReg_scratch_get cid c s e (.MULHU rd r1 r2) r1 hop (Or.inl rfl)
    have h2 := evalReg_scratch_get cid c s e (.MULHU rd r1 r2) r2 hop (Or.inr rfl)
    refine finishStd rd _ _ rfl ?_
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, evalBioEffects, isFenceOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heven, sw32_of_ze64_even, h1, h2]; exact hdpReg rd _ rfl
  | JAL rd imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, evalBioEffects, isFenceOp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heven, pc_add_imm_eq, sw32_of_ze64_even, sw32_of_ze64]
      exact hdpRegPC _ rd _ rfl
    | _ => simp [evalBioOp] at hev
  | JALR rd rs imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hrs := evalReg_scratch_get cid c s e (.JALR rd rs (.int64 k)) rs hop (Or.inl rfl)
      refine finishStd rd _ _ rfl ?_
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
        isFenceOp]
      simp only [Bool.false_eq_true, ↓reduceIte, heven, hrs, sw32_of_ze64, hevIdem]
      exact hdpRegPC _ rd _ rfl
    | _ => simp [evalBioOp] at hev
  | BEQ r1 r2 imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have h1 := evalReg_scratch_get cid c s e (.BEQ r1 r2 (.int64 k)) r1 hop (Or.inl rfl)
      have h2 := evalReg_scratch_get cid c s e (.BEQ r1 r2 (.int64 k)) r2 hop (Or.inr rfl)
      unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.BEQ r1 r2 (.int64 k)) = none from rfl]
      unfold execBioDatapathOp Operation.interp
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, isFenceOp]
      rw [heven, h1, h2]
      cases bioGetReg c r1 == bioGetReg c r2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [sw32_of_ze64_even]
      · simp only [↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [hbrPC, sw32_of_ze64_even]
    | _ => simp [evalBioOp] at hev
  | BNE r1 r2 imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have h1 := evalReg_scratch_get cid c s e (.BNE r1 r2 (.int64 k)) r1 hop (Or.inl rfl)
      have h2 := evalReg_scratch_get cid c s e (.BNE r1 r2 (.int64 k)) r2 hop (Or.inr rfl)
      unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.BNE r1 r2 (.int64 k)) = none from rfl]
      unfold execBioDatapathOp Operation.interp
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, isFenceOp]
      rw [heven, h1, h2]
      cases bioGetReg c r1 != bioGetReg c r2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [sw32_of_ze64_even]
      · simp only [↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [hbrPC, sw32_of_ze64_even]
    | _ => simp [evalBioOp] at hev
  | BLT r1 r2 imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have h1 := evalReg_scratch_get cid c s e (.BLT r1 r2 (.int64 k)) r1 hop (Or.inl rfl)
      have h2 := evalReg_scratch_get cid c s e (.BLT r1 r2 (.int64 k)) r2 hop (Or.inr rfl)
      unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.BLT r1 r2 (.int64 k)) = none from rfl]
      unfold execBioDatapathOp Operation.interp
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, isFenceOp]
      rw [heven, h1, h2]
      cases (bioGetReg c r1).slt (bioGetReg c r2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [sw32_of_ze64_even]
      · simp only [↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [hbrPC, sw32_of_ze64_even]
    | _ => simp [evalBioOp] at hev
  | BGE r1 r2 imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have h1 := evalReg_scratch_get cid c s e (.BGE r1 r2 (.int64 k)) r1 hop (Or.inl rfl)
      have h2 := evalReg_scratch_get cid c s e (.BGE r1 r2 (.int64 k)) r2 hop (Or.inr rfl)
      unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.BGE r1 r2 (.int64 k)) = none from rfl]
      unfold execBioDatapathOp Operation.interp
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, isFenceOp]
      rw [heven, h1, h2]
      cases (bioGetReg c r1).slt (bioGetReg c r2)
      · simp only [Bool.not_false, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [hbrPC, sw32_of_ze64_even]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [sw32_of_ze64_even]
    | _ => simp [evalBioOp] at hev
  | BGEU r1 r2 imm =>
    cases imm with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have h1 := evalReg_scratch_get cid c s e (.BGEU r1 r2 (.int64 k)) r1 hop (Or.inl rfl)
      have h2 := evalReg_scratch_get cid c s e (.BGEU r1 r2 (.int64 k)) r2 hop (Or.inr rfl)
      unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.BGEU r1 r2 (.int64 k)) = none from rfl]
      unfold execBioDatapathOp Operation.interp
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, isFenceOp]
      rw [heven, h1, h2]
      cases (bioGetReg c r1).ult (bioGetReg c r2)
      · simp only [Bool.not_false, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [hbrPC, sw32_of_ze64_even]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [evalBioEffects, Option.map]
        rw [sw32_of_ze64_even]
    | _ => simp [evalBioOp] at hev
  | LW rd src =>
    rcases src with ⟨base, off⟩
    cases off with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hb := evalReg_scratch_get cid c s e (.LW rd ⟨base, .int64 k⟩) base hop (Or.inl rfl)
      cases hal : isAligned .W32 (bioGetReg c base + k.toBitVec.setWidth 32)
      · refine finish_regWrite cid c s e _ sz rd _ _ (some _) (hdest rd rfl) rfl
          (fun _ => rfl) ?_ hrb hpop
        unfold execBioDatapathOp Operation.interp MachineData.load MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, Config.rv32imc, MemExpr.eval, ConstExpr.interp!,
          MemWidth.bytes, MemWidth.bits, isFenceOp]
        simp only [heven, hb, hal, Bool.not_false, ↓reduceIte]
        dsimp only [evalBioEffects, execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
        rw [hb]
      · refine finishStd rd _ _ rfl ?_
        unfold execBioDatapathOp Operation.interp MachineData.load MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, Config.rv32imc, MemExpr.eval, ConstExpr.interp!,
          MemWidth.bytes, MemWidth.bits, isFenceOp]
        simp only [heven, hb, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_require_read, mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects]
        simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, BitVec.signExtend_eq]
        rw [sw32_of_ze64_even]
        exact hdpReg rd _ rfl
    | _ => simp [evalBioOp] at hev
  | LHU rd src =>
    rcases src with ⟨base, off⟩
    cases off with
    | int64 k =>
      simp only [evalBioOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hb := evalReg_scratch_get cid c s e (.LHU rd ⟨base, .int64 k⟩) base hop (Or.inl rfl)
      cases hal : isAligned .W16 (bioGetReg c base + k.toBitVec.setWidth 32)
      · refine finish_regWrite cid c s e _ sz rd _ _ (some _) (hdest rd rfl) rfl
          (fun _ => rfl) ?_ hrb hpop
        unfold execBioDatapathOp Operation.interp MachineData.load MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, Config.rv32imc, MemExpr.eval, ConstExpr.interp!,
          MemWidth.bytes, MemWidth.bits, isFenceOp]
        simp only [heven, hb, hal, Bool.not_false, ↓reduceIte]
        dsimp only [evalBioEffects, execMisalignedFallback, MemExpr.eval, ConstExpr.interp!]
        rw [hb]
      · refine finishStd rd _ _ rfl ?_
        unfold execBioDatapathOp Operation.interp MachineData.load MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, Config.rv32imc, MemExpr.eval, ConstExpr.interp!,
          MemWidth.bytes, MemWidth.bits, isFenceOp]
        simp only [heven, hb, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalBioEffects_require_read, mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects]
        simp only [show (16 == 8) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        rw [sw32_of_ze64_even,
          show ∀ h : BitVec 16, ((h.zeroExtend 32).setWidth 16).zeroExtend 32 = h.zeroExtend 32 by
            intro h; wnf_omega]
        exact hdpReg rd _ rfl
    | _ => simp [evalBioOp] at hev
  | SW rs dst =>
    rcases dst with ⟨base, off⟩
    cases off with
    | int64 k => exact stepClean_evalBioOp_sw cid c c' s sh' e rs base k sz heven hop hev
    | _ => simp [evalBioOp] at hev
  | SH rs dst =>
    rcases dst with ⟨base, off⟩
    cases off with
    | int64 k => exact stepClean_evalBioOp_sh cid c c' s sh' e rs base k sz heven hop hev
    | _ => simp [evalBioOp] at hev
  | _ => simp [evalBioOp] at hev

/-- **Unified O(1) 1-Step `CoreIoExec` Rule for ALL Pure RV32IMC + `{x26, x27}` + Local-SRAM Ops:**
handles every non-IO instruction in `k4_mlkem3_768_prod_c{1,2}` in one theorem call! -/
theorem coreIoExec_evalBioOp {cid : CoreId} {c c' : BioCoreState} {sh sh' : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : opUsesOnlyRv32eScratchRegs d.instr.op = true)
    (hev : evalBioOp cid d.instr.op d.size c sh = some (c', sh')) :
    CoreIoExec cid c sh [clk] c' sh' [] [c.pc] := by
  have ⟨hcomm, hgp, hoth⟩ := evalBioOp_comm cid d.instr.op d.size c c' sh sh' hev
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e = (c', { sh' with gpio := g }, .stepped) :=
    fun g e => by
    rw [stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } e hnt hnp hdec hwf]
    exact stepClean_evalBioOp cid c c' { sh with gpio := g } { sh' with gpio := g } e
      d.instr.op d.size heven hop (evalBioOp_gpio cid d.instr.op d.size c c' sh sh' g hev)
  have h0 : ∀ e, stepCore cid c sh e = (c', sh', .stepped) := fun e => by
    have h := hstepG sh.gpio e
    have hs : { sh with gpio := sh.gpio } = sh := by cases sh; rfl
    have hs' : { sh' with gpio := sh.gpio } = sh' := by cases sh'; simp_all
    rwa [hs, hs'] at h
  exact CoreIoExec.single (by rw [h0]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [h0]; intro h; cases h) (by rw [h0]; intro h; cases h))
    (fun env g => by dsimp only; rw [h0 env, hstepG g env]) hcomm hgp hoth

/-! ## 3. Local-SRAM `< 0x1000` Memory Algebra (`SW` / `SH` Read-After-Write & Framing) -/

private theorem routeAddr_local_lt (f : FilterConfig) (a : BitVec 32) (ha : a.toNat < 0x1000) :
    routeAddr f a = .localRam (a.extractLsb' 2 10) := by
  unfold routeAddr
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have hidx : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by wnf_omega
  simp only [htop, hidx, beq_self_eq_true, ↓reduceIte]

theorem bioReadWord32_local_lt (cid : CoreId) (sh : BioSharedState) (a : BitVec 32)
    (ha : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32; rw [routeAddr_local_lt sh.filter a ha]

theorem bioWriteWord32_local_comm (cid : CoreId) (sh : BioSharedState) (a v : BitVec 32)
    (ha : a.toNat < 0x1000) :
    SharedCommStateEq (bioWriteWord32 cid sh a v) sh :=
  (bioWriteMasked_local_comm cid sh a v 0b1111#4 ha).1

theorem bioWriteHalf_local_comm (cid : CoreId) (sh : BioSharedState) (a : BitVec 32) (v : BitVec 16)
    (ha : a.toNat < 0x1000) :
    SharedCommStateEq (bioWriteHalf cid sh a v) sh :=
  (bioWriteMasked_local_comm cid sh a (v ++ v) (if a.getLsbD 1 then 0b1100#4 else 0b0011#4) ha).1

theorem imemMatchesImage_bioWriteMasked {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    {a w : BitVec 32} {strb : BitVec 4}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hlo : 4 * (imemWordsOfImage img).length ≤ a.toNat) (hhi : a.toNat < 0x1000) :
    ImemMatchesImage ((bioWriteMasked cid sh a w strb).imems.get cid) img := by
  intro i hi
  unfold bioWriteMasked
  rw [routeAddr_local_lt sh.filter a hhi, vec4_get_set_eq]
  have hne : a.extractLsb' 2 10 ≠ BitVec.ofNat 10 i := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    have hex : (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : a.toNat / 4 < 1024)]
    rw [hex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 1024)] at h1
    omega
  rw [wordMem_readWord_writeMasked_ne _ hne]
  exact him i hi

theorem bioReadWord32_bioWriteWord32_eq (cid : CoreId) (sh : BioSharedState) (a v : BitVec 32)
    (ha : a.toNat < 0x1000) :
    bioReadWord32 cid (bioWriteWord32 cid sh a v) a = v := by
  rw [bioReadWord32_local_lt cid _ a ha]
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_local_lt sh.filter a ha, vec4_get_set_eq, wordMem_readWord_writeMasked_same]
  simp only [show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  unfold mergeWordMask
  simp only [show (0b1111#4).getLsbD 0 = true from rfl, show (0b1111#4).getLsbD 1 = true from rfl,
    show (0b1111#4).getLsbD 2 = true from rfl,
    show (0b1111#4).getLsbD 3 = true from rfl, ↓reduceIte]
  wnf_omega

theorem bioReadWord32_bioWriteWord32_ne (cid : CoreId) (sh : BioSharedState)
    (a b v : BitVec 32) (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : a.toNat / 4 ≠ b.toNat / 4) :
    bioReadWord32 cid (bioWriteWord32 cid sh a v) b = bioReadWord32 cid sh b := by
  rw [bioReadWord32_local_lt cid _ b hb, bioReadWord32_local_lt cid sh b hb]
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_local_lt sh.filter a ha, vec4_get_set_eq]
  have hidx : a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 := by
    intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat / 4 < 1024),
      Nat.mod_eq_of_lt (by omega : b.toNat / 4 < 1024)] at h1
    exact hne h1
  rw [wordMem_readWord_writeMasked_ne _ hidx]

theorem bioReadWord32_bioWriteHalf_eq (cid : CoreId) (sh : BioSharedState)
    (a : BitVec 32) (v : BitVec 16) (ha : a.toNat < 0x1000) :
    let old := bioReadWord32 cid sh a
    bioReadWord32 cid (bioWriteHalf cid sh a v) a =
      if a.getLsbD 1 then v ++ old.extractLsb' 0 16
      else old.extractLsb' 16 16 ++ v := by
  dsimp only
  rw [bioReadWord32_local_lt cid _ a ha, bioReadWord32_local_lt cid sh a ha]
  unfold bioWriteHalf bioWriteMasked
  rw [routeAddr_local_lt sh.filter a ha, vec4_get_set_eq, wordMem_readWord_writeMasked_same]
  unfold mergeWordMask
  generalize (sh.imems.get cid).readWord (a.extractLsb' 2 10) = old
  cases a.getLsbD 1
  · simp only [Bool.false_eq_true, ↓reduceIte, show (3#4 == 0#4) = false from rfl,
      show (3#4).getLsbD 0 = true from rfl, show (3#4).getLsbD 1 = true from rfl,
      show (3#4).getLsbD 2 = false from rfl, show (3#4).getLsbD 3 = false from rfl]
    wnf_omega
  · simp only [Bool.false_eq_true, ↓reduceIte, show (12#4 == 0#4) = false from rfl,
      show (12#4).getLsbD 0 = false from rfl, show (12#4).getLsbD 1 = false from rfl,
      show (12#4).getLsbD 2 = true from rfl, show (12#4).getLsbD 3 = true from rfl]
    wnf_omega

theorem bioReadWord32_bioWriteHalf_ne (cid : CoreId) (sh : BioSharedState)
    (a b : BitVec 32) (v : BitVec 16) (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : a.toNat / 4 ≠ b.toNat / 4) :
    bioReadWord32 cid (bioWriteHalf cid sh a v) b = bioReadWord32 cid sh b := by
  rw [bioReadWord32_local_lt cid _ b hb, bioReadWord32_local_lt cid sh b hb]
  unfold bioWriteHalf bioWriteMasked
  rw [routeAddr_local_lt sh.filter a ha, vec4_get_set_eq]
  have hidx : a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 := by
    intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat / 4 < 1024),
      Nat.mod_eq_of_lt (by omega : b.toNat / 4 < 1024)] at h1
    exact hne h1
  rw [wordMem_readWord_writeMasked_ne _ hidx]

theorem readBioWords_bioWriteWord32_disjoint (cid : CoreId) (sh : BioSharedState)
    (a v base : BitVec 32) (n : Nat) (ha : a.toNat < 0x1000)
    (hhi : base.toNat + 4 * n ≤ 0x1000)
    (hdisj : a.toNat / 4 < base.toNat / 4 ∨ base.toNat / 4 + n ≤ a.toNat / 4) :
    readBioWords cid (bioWriteWord32 cid sh a v) base n = readBioWords cid sh base n := by
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid _ base hi, readBioWords_getElem cid sh base hi]
  have hbi : (base + BitVec.ofNat 32 (4 * i)).toNat = base.toNat + 4 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact bioReadWord32_bioWriteWord32_ne cid sh a _ v ha (by omega) (by omega)

theorem readBioWords_bioWriteHalf_disjoint (cid : CoreId) (sh : BioSharedState)
    (a : BitVec 32) (v : BitVec 16) (base : BitVec 32) (n : Nat) (ha : a.toNat < 0x1000)
    (hhi : base.toNat + 4 * n ≤ 0x1000)
    (hdisj : a.toNat / 4 < base.toNat / 4 ∨ base.toNat / 4 + n ≤ a.toNat / 4) :
    readBioWords cid (bioWriteHalf cid sh a v) base n = readBioWords cid sh base n := by
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid _ base hi, readBioWords_getElem cid sh base hi]
  have hbi : (base + BitVec.ofNat 32 (4 * i)).toNat = base.toNat + 4 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact bioReadWord32_bioWriteHalf_ne cid sh a _ v ha (by omega) (by omega)

theorem readBioWords_bioWriteWord32_set (cid : CoreId) (sh : BioSharedState)
    (base : BitVec 32) (n k : Nat) (v : BitVec 32)
    (hal : base.toNat % 4 = 0) (hhi : base.toNat + 4 * n ≤ 0x1000) (hk : k < n) :
    readBioWords cid (bioWriteWord32 cid sh (base + BitVec.ofNat 32 (4 * k)) v) base n =
      (readBioWords cid sh base n).set k v := by
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid _ base hi, List.getElem_set]
  have haNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbNat : (base + BitVec.ofNat 32 (4 * i)).toNat = base.toNat + 4 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases hik : k = i
  · subst hik
    rw [ite_eq_left rfl]
    exact bioReadWord32_bioWriteWord32_eq cid sh _ v (by omega)
  · rw [ite_eq_right hik, readBioWords_getElem cid sh base hi]
    exact bioReadWord32_bioWriteWord32_ne cid sh _ _ v (by omega) (by omega) (by omega)

theorem readBioWords_bioWriteHalf_set (cid : CoreId) (sh : BioSharedState)
    (base : BitVec 32) (n idx : Nat) (v : BitVec 16)
    (hal : base.toNat % 4 = 0) (hhi : base.toNat + 4 * n ≤ 0x1000) (hidx : idx < 2 * n) :
    let old := (readBioWords cid sh base n)[idx / 2]'(by rw [readBioWords_length]; omega)
    let w' := if idx % 2 = 0 then old.extractLsb' 16 16 ++ v else v ++ old.extractLsb' 0 16
    readBioWords cid (bioWriteHalf cid sh (base + BitVec.ofNat 32 (2 * idx)) v) base n =
      (readBioWords cid sh base n).set (idx / 2) w' := by
  dsimp only
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  rw [readBioWords_length] at hi
  rw [readBioWords_getElem cid _ base hi, List.getElem_set]
  have haNat : (base + BitVec.ofNat 32 (2 * idx)).toNat = base.toNat + 2 * idx := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbNat : (base + BitVec.ofNat 32 (4 * i)).toNat = base.toNat + 4 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases hik : idx / 2 = i
  · subst hik
    rw [ite_eq_left rfl]
    have hSameWord : ∀ s : BioSharedState,
        bioReadWord32 cid s (base + BitVec.ofNat 32 (4 * (idx / 2))) =
          bioReadWord32 cid s (base + BitVec.ofNat 32 (2 * idx)) := fun s => by
      rw [bioReadWord32_local_lt cid s _ (by omega), bioReadWord32_local_lt cid s _ (by omega)]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hbNat, haNat]
      omega
    rw [hSameWord, bioReadWord32_bioWriteHalf_eq cid sh _ v (by omega),
      ← hSameWord sh, readBioWords_getElem cid sh base (by omega)]
    have hbit1 : (base + BitVec.ofNat 32 (2 * idx)).getLsbD 1 = decide (idx % 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, haNat]
      have : (base.toNat + 2 * idx) / 2 % 2 = idx % 2 := by omega
      rw [this]
    rw [hbit1]
    rcases (by omega : idx % 2 = 0 ∨ idx % 2 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [ite_eq_right hik, readBioWords_getElem cid sh base hi]
    exact bioReadWord32_bioWriteHalf_ne cid sh _ _ v (by omega) (by omega) (by omega)

/-! ## 4. Clean `CoreIoExec` Composition Helpers -/

/-- Chain two `CoreIoExec` segments over any clock list of length `n₁ + n₂`. -/
theorem coreIoExec_seq {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    {n₁ n₂ : Nat}
    (h1 : ∀ clks : List (BitVec 30), clks.length = n₁ →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h2 : ∀ clks : List (BitVec 30), clks.length = n₂ →
      CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks : List (BitVec 30), clks.length = n₁ + n₂ →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := fun clks hcl => by
  have hsp : clks = clks.take n₁ ++ clks.drop n₁ := (List.take_append_drop n₁ clks).symm
  rw [hsp]
  exact (h1 (clks.take n₁) (by simp [hcl])).trans (h2 (clks.drop n₁) (by simp [hcl]))

/-- Single-step `CoreIoExec` lifted to `∀ clks, clks.length = 1 → ...`. -/
theorem coreIoExec_one {cid : CoreId} {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : ∀ clk : BitVec 30, CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops pcs) :
    ∀ clks : List (BitVec 30), clks.length = 1 → CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs :=
  fun clks hcl => by
    cases clks with
    | nil => cases hcl
    | cons clk rest =>
      cases rest with
      | nil => exact h clk
      | cons _ _ => cases hcl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
