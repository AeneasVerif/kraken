/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.BioStepper
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.RodataCert
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Assembly-Level Functional & CT Verification of `ed25519_4core_scalar_s` (`Ed25519_1Bio.ScalarS`)

Full zero-Kraken-TCB verification directly on the **exact linked bytes** of
`ImageDataEd25519.ed25519_4core_scalar_s`:
1. **`execOpsPure` / `execFastBlock_eq_execOpsPure`**: reusable straight-line pure-op execution
   bridge (shared with `Subroutines.lean` and `EndToEnd.lean`) decoupling symbolic arithmetic
   from PCs, instruction widths, and `WordTree` fetches.
2. **All 1,025 static instructions + `0xea0` halt trap** certified against `ed25519_4core_scalar_s`
   via `WordTree` (`checkFastBlockTree` + `checkTrapAt`).
3. **Exact Barrett-508 scalar finalization**: for ANY 8-word inputs `(r, h, a)` with
   `limbs32Val r + limbs32Val h * limbs32Val a < 2^508` (covering all Ed25519 signing inputs
   `r < 2^256, h < edL, a < 2^255`), running `ed25519_4core_scalar_s` on `BioIsa.stepCore`
   executes **1,518 exact steps** along the secret-independent fixed PC trace `scalarS_pcs`,
   pushes exact `(r + h * a) % edL` (`Ed25519.edScalarMulAddBytes`) to FIFO2, pushes the 30-bit
   cycle delta to FIFO3, traps at `0xea0`, and preserves `.text`/`.rodata` & shared frame.
4. **Direct lifts (ZERO Kraken types in any top-level theorem signature):**
   - `ed25519_4core_scalar_s_bioCoreExec` & `ed25519_4core_scalar_s_uniform_pc_ct`,
   - `ed25519_4core_scalar_s_bioSystemSteps` (4-core `BioSystemSteps`),
   - `ed25519_4core_scalar_s_qPicoRv32` (fabricated Quartz `qPicoRv32` `runPicoCoreStream`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes wordToBytesLE littleEndian_words32ToBytes)

@[expose] public section

/-! ## 1. Reusable Straight-Line Pure Op Executor (`execOpsPure`) -/

/-- True iff `fop` is straight-line (advances `pc` by `sz`) and clock-independent. -/
def FastOp.isStraightPure : FastOp → Bool
  | .jal _ _ | .jalr _ _ _ | .beq _ _ _ | .bne _ _ _ | .bge _ _ _ | .bltu _ _ _
  | .readClk _ | .pushClk _ => false
  | _ => true

/-- Execute one straight-line pure `FastOp` on `FastState` without modifying `pc`. -/
def execOpPure (op : FastOp) (fs : FastState) : FastState :=
  match op with
  | .add rd r1 r2 => fs.setR rd (fs.getR r1 + fs.getR r2)
  | .sub rd r1 r2 => fs.setR rd (fs.getR r1 - fs.getR r2)
  | .and_ rd r1 r2 => fs.setR rd (fs.getR r1 &&& fs.getR r2)
  | .or_ rd r1 r2 => fs.setR rd (fs.getR r1 ||| fs.getR r2)
  | .xor_ rd r1 r2 => fs.setR rd (fs.getR r1 ^^^ fs.getR r2)
  | .sltu rd r1 r2 => fs.setR rd (if fs.getR r1 < fs.getR r2 then 1#32 else 0#32)
  | .mul rd r1 r2 => fs.setR rd (fs.getR r1 * fs.getR r2)
  | .mulh rd r1 r2 => fs.setR rd (rvMulh (fs.getR r1) (fs.getR r2))
  | .mulhsu rd r1 r2 => fs.setR rd (rvMulhsu (fs.getR r1) (fs.getR r2))
  | .mulhu rd r1 r2 => fs.setR rd (rvMulhu (fs.getR r1) (fs.getR r2))
  | .addi rd r1 imm => fs.setR rd (fs.getR r1 + imm)
  | .andi rd r1 imm => fs.setR rd (fs.getR r1 &&& imm)
  | .xori rd r1 imm => fs.setR rd (fs.getR r1 ^^^ imm)
  | .sltiu rd r1 imm => fs.setR rd (if fs.getR r1 < imm then 1#32 else 0#32)
  | .slli rd r1 sh => fs.setR rd (fs.getR r1 <<< sh)
  | .srli rd r1 sh => fs.setR rd (fs.getR r1 >>> sh)
  | .srai rd r1 sh => fs.setR rd (BitVec.sshiftRight (fs.getR r1) sh)
  | .lui rd imm => fs.setR rd (imm <<< 12)
  | .lw rd r1 off => fs.setR rd (fs.mem ((fs.getR r1 + off).extractLsb' 2 10))
  | .sw r2 r1 off => fs.writeMem ((fs.getR r1 + off).extractLsb' 2 10) (fs.getR r2)
  | .fifoPop rd fid =>
      let (v, f') := (fs.getFifo fid).pop
      (fs.setFifo fid f').setR rd v
  | .fifoPush fid rs => fs.setFifo fid ((fs.getFifo fid).push (fs.getR rs))
  | _ => fs

/-- Execute a list of straight-line pure `FastOp`s left-to-right on `FastState`. -/
def execOpsPure : List FastOp → FastState → FastState
  | [], fs => fs
  | op :: rest, fs => execOpsPure rest (execOpPure op fs)

/-- Strip alignment `c.nop` (`addi x0 x0 0#32`) entries from an op list. -/
def stripNops (ops : List FastOp) : List FastOp :=
  ops.filter fun op => decide (op ≠ .addi .x0 .x0 0#32)

/-- Runtime readiness predicate for a pure op sequence (independent of `pc` and `envs`). -/
def opsReady (stackLo : Nat) : List FastOp → FastState → Prop
  | [], _ => True
  | op :: rest, fs => fastOpReady stackLo op fs ∧ opsReady stackLo rest (execOpPure op fs)

/-- Static check that `blk` is a contiguous straight-line pure block from `startOff` to `endOff`. -/
def checkStraightBlock : List FastEntry → Nat → Nat → Bool
  | [], cur, endOff => cur == endOff
  | (off, fop, sz) :: rest, cur, endOff =>
      (off == cur) && (off % 2 == 0) && (sz % 2 == 0) && (off + sz < 0x1000) &&
      fop.isStraightPure && checkStraightBlock rest (cur + sz) endOff

theorem execOpsPure_append (a b : List FastOp) (fs : FastState) :
    execOpsPure (a ++ b) fs = execOpsPure b (execOpsPure a fs) := by
  induction a generalizing fs with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem opsReady_append (stackLo : Nat) (a b : List FastOp) (fs : FastState) :
    opsReady stackLo (a ++ b) fs ↔
      opsReady stackLo a fs ∧ opsReady stackLo b (execOpsPure a fs) := by
  induction a generalizing fs with
  | nil => simp [opsReady, execOpsPure]
  | cons op rest ih =>
    simp only [List.cons_append, opsReady, execOpsPure, ih, and_assoc]

theorem execOpPure_pc_irrel (op : FastOp) (fs : FastState) (p : BitVec 32) :
    execOpPure op { fs with pc := p } = { execOpPure op fs with pc := p } := by
  cases op with
  | sw _ _ _ => rfl
  | fifoPop rd fid =>
    rcases fid with ⟨n, hn⟩
    cases rd <;> match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | fifoPush fid _ =>
    rcases fid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | add rd _ _ | sub rd _ _ | and_ rd _ _ | or_ rd _ _ | xor_ rd _ _ | sltu rd _ _
  | mul rd _ _ | mulh rd _ _ | mulhsu rd _ _ | mulhu rd _ _
  | addi rd _ _ | andi rd _ _ | xori rd _ _ | sltiu rd _ _
  | slli rd _ _ | srli rd _ _ | srai rd _ _ | lui rd _ | lw rd _ _ =>
    cases rd <;> rfl
  | jal _ _ | jalr _ _ _ | beq _ _ _ | bne _ _ _ | bge _ _ _ | bltu _ _ _
  | readClk _ | pushClk _ => rfl

theorem execOpsPure_pc_irrel (ops : List FastOp) (fs : FastState) (p : BitVec 32) :
    execOpsPure ops { fs with pc := p } = { execOpsPure ops fs with pc := p } := by
  induction ops generalizing fs with
  | nil => rfl
  | cons op rest ih =>
    dsimp only [execOpsPure]
    rw [execOpPure_pc_irrel, ih]

theorem fastOpReady_pc_irrel (stackLo : Nat) (op : FastOp) (fs : FastState) (p : BitVec 32) :
    fastOpReady stackLo op { fs with pc := p } ↔ fastOpReady stackLo op fs := by
  cases op <;> simp [fastOpReady, FastState.getR, FastState.getFifo]

theorem execOpsPure_stripNops (ops : List FastOp) (fs : FastState) :
    execOpsPure (stripNops ops) fs = execOpsPure ops fs := by
  induction ops generalizing fs with
  | nil => rfl
  | cons op rest ih =>
    unfold stripNops
    simp only [List.filter_cons]
    by_cases h : op = .addi .x0 .x0 0#32
    · subst h
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih fs
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]
      exact ih (execOpPure op fs)

theorem opsReady_stripNops (stackLo : Nat) (ops : List FastOp) (fs : FastState) :
    opsReady stackLo (stripNops ops) fs ↔ opsReady stackLo ops fs := by
  induction ops generalizing fs with
  | nil => simp [stripNops, opsReady]
  | cons op rest ih =>
    unfold stripNops
    simp only [List.filter_cons]
    by_cases h : op = .addi .x0 .x0 0#32
    · subst h
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        opsReady, fastOpReady, true_and]
      exact ih fs
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, opsReady]
      exact and_congr_right fun _ => ih (execOpPure op fs)

theorem execOpPure_mem_of_noMem (op : FastOp) (fs : FastState) (h : op.writesMem = false) :
    (execOpPure op fs).mem = fs.mem := by
  cases op <;> simp_all [FastOp.writesMem, execOpPure, mem_setR, mem_setFifo]

theorem execOpsPure_mem_of_noMem (ops : List FastOp) (fs : FastState)
    (h : ops.all (fun op => !op.writesMem) = true) :
    (execOpsPure ops fs).mem = fs.mem := by
  induction ops generalizing fs with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (ih _ h.2).trans (execOpPure_mem_of_noMem op fs h.1)

theorem execOpPure_fifos_of_noFifo (op : FastOp) (fs : FastState) (h : op.writesFifo = false) :
    FifosEq (execOpPure op fs) fs := by
  cases op <;>
    simp_all [FastOp.writesFifo, execOpPure, FifosEq, f0_setR, f1_setR, f2_setR, f3_setR,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem]

theorem execOpsPure_fifos_of_noFifo (ops : List FastOp) (fs : FastState)
    (h : ops.all (fun op => !op.writesFifo) = true) :
    FifosEq (execOpsPure ops fs) fs := by
  induction ops generalizing fs with
  | nil => exact FifosEq.refl fs
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (ih _ h.2).trans (execOpPure_fifos_of_noFifo op fs h.1)

theorem execOpPure_f013_of_noFifo013 (op : FastOp) (fs : FastState)
    (h : op.writesFifo013 = false) :
    F013Eq (execOpPure op fs) fs := by
  cases op with
  | fifoPop _ fid =>
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 2, _ => exact ⟨f0_setR _ _ _, f1_setR _ _ _, f3_setR _ _ _⟩
    | 0, _ | 1, _ | 3, _ => simp [FastOp.writesFifo013] at h
  | fifoPush fid _ =>
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 2, _ => exact ⟨rfl, rfl, rfl⟩
    | 0, _ | 1, _ | 3, _ => simp [FastOp.writesFifo013] at h
  | pushClk _ => exact F013Eq.refl fs
  | _ => exact (execOpPure_fifos_of_noFifo _ fs rfl).f013

theorem execOpsPure_f013_of_noFifo013 (ops : List FastOp) (fs : FastState)
    (h : ops.all (fun op => !op.writesFifo013) = true) :
    F013Eq (execOpsPure ops fs) fs := by
  induction ops generalizing fs with
  | nil => exact F013Eq.refl fs
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (ih _ h.2).trans (execOpPure_f013_of_noFifo013 op fs h.1)

theorem execOpPure_getR_of_ne (op : FastOp) (fs : FastState) (r : SReg)
    (h : (op.dstReg? != some r) = true) :
    (execOpPure op fs).getR r = fs.getR r := by
  cases op with
  | sw _ _ _ => exact getR_writeMem _ _ _ r
  | fifoPush _ _ => exact getR_setFifo _ _ _ r
  | fifoPop d _ =>
    have hne : d ≠ r := by simpa [FastOp.dstReg?] using h
    exact (getR_setR_ne _ _ _ _ hne).trans (getR_setFifo _ _ _ r)
  | jal _ _ | jalr _ _ _ | beq _ _ _ | bne _ _ _ | bge _ _ _ | bltu _ _ _
  | readClk _ | pushClk _ => rfl
  | add d _ _ | sub d _ _ | and_ d _ _ | or_ d _ _ | xor_ d _ _ | sltu d _ _
  | mul d _ _ | mulh d _ _ | mulhsu d _ _ | mulhu d _ _
  | addi d _ _ | andi d _ _ | xori d _ _ | sltiu d _ _
  | slli d _ _ | srli d _ _ | srai d _ _ | lui d _ | lw d _ _ =>
    have hne : d ≠ r := by simpa [FastOp.dstReg?] using h
    exact getR_setR_ne _ _ _ _ hne

theorem execOpsPure_getR_of_noWrite (ops : List FastOp) (fs : FastState) (r : SReg)
    (h : ops.all (fun op => op.dstReg? != some r) = true) :
    (execOpsPure ops fs).getR r = fs.getR r := by
  induction ops generalizing fs with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (ih _ h.2).trans (execOpPure_getR_of_ne op fs r h.1)

theorem execOpsPure_getR_frame (ops : List FastOp) (fs : FastState) (clob : List SReg)
    (h : ops.all (fun op => match op.dstReg? with | none => true | some d => d ∈ clob) = true) :
    RegsFrame clob (execOpsPure ops fs) fs := by
  intro r hr
  refine execOpsPure_getR_of_noWrite ops fs r ?_
  rw [List.all_eq_true] at h ⊢
  intro op hop
  have := h op hop
  cases hd : op.dstReg? with
  | none => rfl
  | some d =>
    rw [hd] at this
    have hne : d ≠ r := fun he => hr (he ▸ of_decide_eq_true this)
    simp [hne]

theorem opsReady_of_alu (img : Nat) (ops : List FastOp) (fs : FastState)
    (h : ops.all (fun op => match op with
      | .lw .. | .sw .. | .fifoPop .. | .fifoPush .. | .pushClk .. => false
      | _ => true) = true) :
    opsReady img ops fs := by
  induction ops generalizing fs with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, ih (execOpPure op fs) h.2⟩
    cases op <;> first | trivial | cases h.1

private theorem execFastOp_eq_pure (cid : CoreId) (env : BioCoreEnv) (op : FastOp)
    (sz : Nat) (fs : FastState) (hp : op.isStraightPure = true) :
    execFastOp cid env op sz fs =
      { execOpPure op fs with pc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } := by
  cases op with
  | sw _ _ _ => rfl
  | fifoPop rd fid =>
    rcases fid with ⟨n, hn⟩
    cases rd <;> match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | fifoPush fid _ =>
    rcases fid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | add rd _ _ | sub rd _ _ | and_ rd _ _ | or_ rd _ _ | xor_ rd _ _ | sltu rd _ _
  | mul rd _ _ | mulh rd _ _ | mulhsu rd _ _ | mulhu rd _ _
  | addi rd _ _ | andi rd _ _ | xori rd _ _ | sltiu rd _ _
  | slli rd _ _ | srli rd _ _ | srai rd _ _ | lui rd _ | lw rd _ _ =>
    cases rd <;> rfl
  | jal _ _ | jalr _ _ _ | beq _ _ _ | bne _ _ _ | bge _ _ _ | bltu _ _ _
  | readClk _ | pushClk _ => simp [FastOp.isStraightPure] at hp

/-- **Universal Straight-Line Bridge (`execFastBlock_eq_execOpsPure`):**
Decouples `execFastBlock` & `fastBlockReady` from `pc`, `sz`, `cid`, `envs` for ANY verified
contiguous straight-line block `blk`. -/
theorem execFastBlock_eq_execOpsPure (cid : CoreId) (stackLo : Nat)
    (blk : List FastEntry) (envs : List BioCoreEnv) (fs : FastState)
    (startOff endOff : Nat)
    (hstr : checkStraightBlock blk startOff endOff = true)
    (hlen : envs.length = blk.length)
    (hpc : fs.pc = BitVec.ofNat 32 startOff)
    (hready : opsReady stackLo (blk.map fun e => e.2.1) fs) :
    fastBlockReady cid stackLo blk envs fs ∧
    execFastBlock cid blk envs fs =
      { execOpsPure (blk.map fun e => e.2.1) fs with pc := BitVec.ofNat 32 endOff } := by
  induction blk generalizing envs fs startOff with
  | nil =>
    cases envs with
    | nil =>
      simp only [checkStraightBlock, beq_iff_eq] at hstr
      subst hstr
      refine ⟨trivial, ?_⟩
      cases fs
      dsimp only at hpc
      subst hpc
      rfl
    | cons _ _ => simp at hlen
  | cons entry rest ih =>
    rcases entry with ⟨off, fop, sz⟩
    cases envs with
    | nil => simp at hlen
    | cons env restE =>
      simp only [checkStraightBlock, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstr
      obtain ⟨⟨⟨⟨⟨rfl, heven⟩, hszeven⟩, hlt⟩, hpure⟩, hrest⟩ := hstr
      simp only [List.map_cons, opsReady] at hready
      have hstepEq := execFastOp_eq_pure cid env fop sz fs hpure
      have hpcNext : (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
          BitVec.ofNat 32 (off + sz) := by
        rw [hpc]
        have hsum : BitVec.ofNat 32 off + BitVec.ofNat 32 sz = BitVec.ofNat 32 (off + sz) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : off + sz < 2 ^ 32)]
        rw [hsum]
        have hlsb : (BitVec.ofNat 32 (off + sz)).getLsbD 0 = false := by
          rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero,
            Nat.mod_eq_of_lt (by omega : off + sz < 2 ^ 32)]
          simp only [show (off + sz) % 2 = 0 by omega]
          rfl
        wnf_omega
      rw [hpcNext] at hstepEq
      have hreadyNext : opsReady stackLo (rest.map fun e => e.2.1)
          (execFastOp cid env fop sz fs) := by
        rw [hstepEq]
        have haux : ∀ (ops : List FastOp) (s : FastState) (p : BitVec 32),
            opsReady stackLo ops { s with pc := p } ↔ opsReady stackLo ops s := by
          intro ops
          induction ops with
          | nil =>
            intros
            simp [opsReady]
          | cons o os iho =>
            intro s p
            simp only [opsReady, fastOpReady_pc_irrel, execOpPure_pc_irrel, iho]
        exact (haux _ _ _).mpr hready.2
      have ⟨hrRest, hexRest⟩ :=
        ih restE (execFastOp cid env fop sz fs) (off + sz) hrest
          (Nat.succ.inj hlen) (by rw [hstepEq]) hreadyNext
      refine ⟨⟨hpc, hready.1, hrRest⟩, ?_⟩
      dsimp only [execFastBlock, List.map_cons, execOpsPure]
      rw [hexRest, hstepEq, execOpsPure_pc_irrel]
      rfl

/-! ## 2. Exact Linked Image & Complete Block Certificate for `ed25519_4core_scalar_s` -/

/-- Depth-10 `WordTree` of `ed25519_4core_scalar_s` for O(10) kernel instruction checks. -/
def scalarSTree : WordTree :=
  WordTree.ofList 10 (bioImgWords ed25519_4core_scalar_s)

theorem scalarSTree_get (i : Nat) (hi : i < 1024) :
    scalarSTree.get 10 i = (bioImgWords ed25519_4core_scalar_s).getD i 0#32 :=
  WordTree.get_ofList 10 (bioImgWords ed25519_4core_scalar_s) i hi

/-- Exact static segments of `ed25519_4core_scalar_s` (total 1,025 instructions). -/
def scalarSEntryBlk   : List FastEntry := decodeRangeTree scalarSTree 0x000 2
def scalarSCsubBlk    : List FastEntry := decodeRangeTree scalarSTree 0x008 79
def scalarSInitBlk    : List FastEntry := decodeRangeTree scalarSTree 0x140 51
def scalarSP1aSetBlk  : List FastEntry := decodeRangeTree scalarSTree 0x1a8 11
def scalarSP1aLoopBlk : List FastEntry := decodeRangeTree scalarSTree 0x1c0 143
def scalarSP1bSetBlk  : List FastEntry := decodeRangeTree scalarSTree 0x3fc 15
def scalarSP1bLoopBlk : List FastEntry := decodeRangeTree scalarSTree 0x424 143
def scalarSP2Q1Blk    : List FastEntry := decodeRangeTree scalarSTree 0x660 38
def scalarSP3SetBlk   : List FastEntry := decodeRangeTree scalarSTree 0x6d4 15
def scalarSP3LoopBlk  : List FastEntry := decodeRangeTree scalarSTree 0x6fc 127
def scalarSP3StoreBlk : List FastEntry := decodeRangeTree scalarSTree 0x8f8 4
def scalarSQLoBlk     : List FastEntry := decodeRangeTree scalarSTree 0x908 34
def scalarSQHiBlk     : List FastEntry := decodeRangeTree scalarSTree 0x974 102
def scalarSP4QLBlk    : List FastEntry := decodeRangeTree scalarSTree 0xaac 195
def scalarSP5SubBlk   : List FastEntry := decodeRangeTree scalarSTree 0xdb4 50
def scalarSCall1Blk   : List FastEntry := decodeRangeTree scalarSTree 0xe78 1
def scalarSCall2Blk   : List FastEntry := decodeRangeTree scalarSTree 0xe7c 1
def scalarSEpiBlk     : List FastEntry := decodeRangeTree scalarSTree 0xe80 14

def allScalarSStatic : List FastEntry :=
  scalarSEntryBlk ++ scalarSCsubBlk ++ scalarSInitBlk ++ scalarSP1aSetBlk ++
  scalarSP1aLoopBlk ++ scalarSP1bSetBlk ++ scalarSP1bLoopBlk ++ scalarSP2Q1Blk ++
  scalarSP3SetBlk ++ scalarSP3LoopBlk ++ scalarSP3StoreBlk ++ scalarSQLoBlk ++
  scalarSQHiBlk ++ scalarSP4QLBlk ++ scalarSP5SubBlk ++ scalarSCall1Blk ++
  scalarSCall2Blk ++ scalarSEpiBlk

/-- Kernel-checked certificate covering ALL 1,025 executable instructions of
`ed25519_4core_scalar_s`. -/
theorem scalarS_all_instrs_ok :
    checkFastBlockTree scalarSTree ed25519_4core_scalar_s.imageBytes allScalarSStatic = true := by
  decide +kernel

/-- Kernel-checked certificate for the `0x0000` halt trap at `0xea0` of `ed25519_4core_scalar_s`. -/
theorem scalarS_trap_ok : checkTrapAt ed25519_4core_scalar_s 0xea0 = true := by
  decide +kernel

/-- Exact 1,517-instruction stepped execution trace of `ed25519_4core_scalar_s`
(independent of all secret inputs `(r, h, a)`!). -/
def scalarSDynBlk : List FastEntry :=
  scalarSEntryBlk ++
  scalarSInitBlk ++
  scalarSP1aSetBlk ++
  scalarSP1aLoopBlk ++ scalarSP1aLoopBlk ++
  scalarSP1bSetBlk ++
  scalarSP1bLoopBlk ++ scalarSP1bLoopBlk ++
  scalarSP2Q1Blk ++
  scalarSP3SetBlk ++
  scalarSP3LoopBlk ++ scalarSP3LoopBlk ++
  scalarSP3StoreBlk ++
  scalarSQLoBlk ++
  scalarSQHiBlk ++
  scalarSP4QLBlk ++
  scalarSP5SubBlk ++
  scalarSCall1Blk ++ scalarSCsubBlk ++
  scalarSCall2Blk ++ scalarSCsubBlk ++
  scalarSEpiBlk

/-- Exact fixed 1,518-step PC trace of `ed25519_4core_scalar_s` (uniform-PC CT witness). -/
def scalarS_pcs : List (BitVec 32) :=
  fastBlockPcs scalarSDynBlk ++ [0x00000ea0#32]

theorem scalarS_pcs_length : scalarS_pcs.length = 1518 := by decide +kernel

theorem scalarSDynBlk_check_ok :
    checkFastBlock ed25519_4core_scalar_s scalarSDynBlk = true := by
  have hall := checkFastBlockTree_sound ed25519_4core_scalar_s scalarSTree scalarSTree_get
    allScalarSStatic scalarS_all_instrs_ok
  simp only [checkFastBlock, allScalarSStatic, scalarSDynBlk, List.all_append,
    Bool.and_eq_true] at hall ⊢
  grind

/-! ## 3. Exact Arithmetic Helpers (Signed Carry, Shift-Combine, Conditional Subtract) -/

/-- Exact 8-word stack read starting at byte offset `off` from `sp = 0xef0` (`word 956`). -/
def stackWord (m : BitVec 10 → BitVec 32) (k : Nat) : BitVec 32 :=
  m (BitVec.ofNat 10 (956 + k))

def stackWords (m : BitVec 10 → BitVec 32) (base n : Nat) : List (BitVec 32) :=
  (List.range n).map fun i => stackWord m (base + i)

theorem limbs32Val_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    limbs32Val (w :: ws) = w.toNat + 2 ^ 32 * limbs32Val ws := rfl

theorem limbs32Val_append (a b : List (BitVec 32)) :
    limbs32Val (a ++ b) = limbs32Val a + 2 ^ (32 * a.length) * limbs32Val b := by
  induction a with
  | nil => simp [limbs32Val]
  | cons w ws ih =>
    simp only [List.cons_append, limbs32Val, List.length_cons, ih]
    rw [Nat.mul_add, show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega,
        Nat.pow_add, Nat.mul_assoc]
    omega

theorem limbs32Val_lt (ws : List (BitVec 32)) : limbs32Val ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [limbs32Val]
  | cons w ws ih =>
    simp only [limbs32Val, List.length_cons]
    have hw := w.isLt
    rw [show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Nat.pow_add]
    have : 2 ^ 32 * limbs32Val ws + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * ws.length) := by
      have h1 : limbs32Val ws + 1 ≤ 2 ^ (32 * ws.length) := ih
      have := Nat.mul_le_mul_left (2 ^ 32) h1
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    omega

private theorem nat_mul_pow2_or_eq_add (k a b : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · have hge : ¬(k ≤ i) := by omega
    simp [hi, hge]
  · have hge : k ≤ i := by omega
    have hbf : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, hbf]

private theorem bv32_shl_or_shr (k : Nat) (hk : k < 32) (lo hi : BitVec 32) :
    ((hi <<< k) ||| (lo >>> (32 - k))).toNat =
      lo.toNat / 2 ^ (32 - k) + (hi.toNat % 2 ^ (32 - k)) * 2 ^ k := by
  have hlo := lo.isLt
  have hhi := hi.isLt
  have hpow : 2 ^ (32 - k) * 2 ^ k = 2 ^ 32 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hpos : 0 < 2 ^ (32 - k) := Nat.pow_pos (by decide)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hmod : (hi.toNat * 2 ^ k) % 2 ^ 32 = (hi.toNat % 2 ^ (32 - k)) * 2 ^ k := by
    have hdiv := Nat.div_add_mod hi.toNat (2 ^ (32 - k))
    have hlt := Nat.mod_lt hi.toNat hpos
    have h1 : hi.toNat * 2 ^ k =
        (hi.toNat % 2 ^ (32 - k)) * 2 ^ k + (hi.toNat / 2 ^ (32 - k)) * 2 ^ 32 := by
      rw [← hpow]
      have : hi.toNat * 2 ^ k = (2 ^ (32 - k) * (hi.toNat / 2 ^ (32 - k)) +
          hi.toNat % 2 ^ (32 - k)) * 2 ^ k := by rw [hdiv]
      rw [this, Nat.add_mul, Nat.mul_comm (2 ^ (32 - k)), Nat.mul_assoc, Nat.add_comm]
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
  rw [hmod, nat_mul_pow2_or_eq_add k _ _ (Nat.div_lt_of_lt_mul (hpow.symm ▸ hlo)), Nat.add_comm]

/-- Exact 32-bit word shift-right-by-28 / shift-left-by-4 combination (`q1 = T >> 252`). -/
theorem bv32_shl4_or_shr28 (lo hi : BitVec 32) :
    ((hi <<< 4) ||| (lo >>> 28)).toNat =
      lo.toNat / 2 ^ 28 + (hi.toNat % 2 ^ 28) * 16 :=
  bv32_shl_or_shr 4 (by decide) lo hi

/-- Exact 32-bit word shift-left-by-1 / shift-right-by-31 combination (`q1 << 1`). -/
theorem bv32_shl1_or_shr31 (lo hi : BitVec 32) :
    ((hi <<< 1) ||| (lo >>> 31)).toNat =
      lo.toNat / 2 ^ 31 + (hi.toNat % 2 ^ 31) * 2 :=
  bv32_shl_or_shr 1 (by decide) lo hi

private theorem bv32_signed_carry_step_core (a b sub c sgn : BitVec 32)
    (hsgn : BitVec.sshiftRight c 31 = sgn)
    (hcRange : -2 ≤ c.toInt ∧ c.toInt ≤ 1)
    (hcases : ∀ b0 bp b2 : Bool,
      (((sgn + if b2 then 1#32 else 0#32) - if bp then 1#32 else 0#32) +
        if b0 then 1#32 else 0#32).toInt =
      (if b0 then (1 : Int) else 0) - (if bp then 1 else 0) +
        (if b2 then 1 else 0) + (if c.toInt < 0 then -1 else 0))
    (hcMod : c.toInt = (c.toNat : Int) + (if c.toInt < 0 then -(2 ^ 32 : Int) else 0)) :
    let sum1 := a + b
    let s0 := if sum1 < b then 1#32 else 0#32
    let tp := if sum1 < sub then 1#32 else 0#32
    let sum2 := sum1 - sub
    let res := sum2 + c
    let t2 := if res < c then 1#32 else 0#32
    let c' := ((BitVec.sshiftRight c 31 + t2) - tp) + s0
    (c' = 0#32 ∨ c' = 1#32 ∨ c' = BitVec.ofInt 32 (-1) ∨ c' = BitVec.ofInt 32 (-2)) ∧
    (res.toNat : Int) + 2 ^ 32 * c'.toInt =
      (a.toNat : Int) + (b.toNat : Int) - (sub.toNat : Int) + c.toInt := by
  dsimp only
  rw [hsgn]
  have h1 := bv32_add_carry a b
  have h2 := bv32_sub_borrow (a + b) sub
  have h3 := bv32_add_carry (a + b - sub) c
  have ha := a.isLt
  have hb := b.isLt
  have hs := sub.isLt
  have hres := (a + b - sub + c).isLt
  have hch := hcases (decide (a + b < b)) (decide (a + b < sub)) (decide (a + b - sub + c < c))
  have heq : ((a + b - sub + c).toNat : Int) +
      2 ^ 32 * (((sgn + if a + b - sub + c < c then 1#32 else 0#32) -
        if a + b < sub then 1#32 else 0#32) + if a + b < b then 1#32 else 0#32).toInt =
      (a.toNat : Int) + (b.toNat : Int) - (sub.toNat : Int) + c.toInt := by
    by_cases hb0 : a + b < b <;> by_cases hbp : a + b < sub <;> by_cases hb2 : a + b - sub + c < c
    all_goals
      simp only [hb0, hbp, hb2, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte] at h1 h2 h3 hch ⊢
      rw [hch, hcMod]
      split at * <;> omega
  refine ⟨?_, heq⟩
  generalize hc'def : (((sgn + if a + b - sub + c < c then 1#32 else 0#32) -
    if a + b < sub then 1#32 else 0#32) + if a + b < b then 1#32 else 0#32) = c' at heq ⊢
  have hc'Bound : c'.toInt = 0 ∨ c'.toInt = 1 ∨ c'.toInt = -1 ∨ c'.toInt = -2 := by omega
  rcases hc'Bound with h | h | h | h
  · left
    exact BitVec.eq_of_toInt_eq h
  · right
    left
    exact BitVec.eq_of_toInt_eq h
  · right
    right
    left
    exact BitVec.eq_of_toInt_eq h
  · right
    right
    right
    exact BitVec.eq_of_toInt_eq h

/-- Exact signed-carry step used in sparse Barrett quotient `q = ((q1<<256)+M-(q1<<129))>>256`. -/
theorem bv32_signed_carry_step (a b sub c : BitVec 32)
    (hc : c = 0#32 ∨ c = 1#32 ∨ c = BitVec.ofInt 32 (-1) ∨ c = BitVec.ofInt 32 (-2)) :
    let sum1 := a + b
    let s0 := if sum1 < b then 1#32 else 0#32
    let tp := if sum1 < sub then 1#32 else 0#32
    let sgn := BitVec.sshiftRight c 31
    let sum2 := sum1 - sub
    let res := sum2 + c
    let t2 := if res < c then 1#32 else 0#32
    let c' := ((sgn + t2) - tp) + s0
    (c' = 0#32 ∨ c' = 1#32 ∨ c' = BitVec.ofInt 32 (-1) ∨ c' = BitVec.ofInt 32 (-2)) ∧
    (res.toNat : Int) + 2 ^ 32 * c'.toInt =
      (a.toNat : Int) + (b.toNat : Int) - (sub.toNat : Int) + c.toInt := by
  rcases hc with rfl | rfl | rfl | rfl
  · exact bv32_signed_carry_step_core a b sub 0#32 0#32 rfl (by decide) (by decide) (by decide)
  · exact bv32_signed_carry_step_core a b sub 1#32 0#32 rfl (by decide) (by decide) (by decide)
  · exact bv32_signed_carry_step_core a b sub (BitVec.ofInt 32 (-1)) (BitVec.ofInt 32 (-1))
      rfl (by decide) (by decide) (by decide)
  · exact bv32_signed_carry_step_core a b sub (BitVec.ofInt 32 (-2)) (BitVec.ofInt 32 (-1))
      rfl (by decide) (by decide) (by decide)

/-- Constant-time XOR-AND-XOR masked select (`x ^ ((y ^ x) & mask)`). -/
theorem bv32_cmov_mask (x y : BitVec 32) (b : Bool) :
    let mask : BitVec 32 := (if b then 1#32 else 0#32) + BitVec.ofInt 32 (-1)
    x ^^^ ((y ^^^ x) &&& mask) = if b then x else y := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show (0#32 : BitVec 32) + BitVec.ofInt 32 (-1) = 0xffffffff#32 from rfl]
    wnf_bv
  · simp only [↓reduceIte, show (1#32 : BitVec 32) + BitVec.ofInt 32 (-1) = 0#32 from rfl]
    wnf_bv

theorem leBytesToNat_words32ToBytes (ws : List (BitVec 32)) :
    leBytesToNat (words32ToBytes ws) = limbs32Val ws := by
  have h4 : ∀ (w : BitVec 32) (bs : List UInt8),
      leBytesToNat (wordToBytesLE w ++ bs) = w.toNat + 2 ^ 32 * leBytesToNat bs := by
    intro w bs
    simp only [wordToBytesLE, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      leBytesToNat]
    have h0 : (w.extractLsb' 0 8).toNat = w.toNat % 256 := by simp [BitVec.extractLsb']
    have h1 : (w.extractLsb' 8 8).toNat = (w.toNat / 256) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have h2 : (w.extractLsb' 16 8).toNat = (w.toNat / 65536) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have h3 : (w.extractLsb' 24 8).toNat = w.toNat / 16777216 := by
      have hw := w.isLt
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [UInt8.toNat_ofBitVec, h0, h1, h2, h3]
    omega
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [words32ToBytes, limbs32Val, h4, ih]

/-- Exact relation between `edScalarMulAddBytes` and `(limbs32Val r + limbs32Val h * limbs32Val a) %
edL`. -/
theorem edScalarMulAddBytes_eq_words32ToBytes (r h a s : List (BitVec 32))
    (hsLen : s.length = 8)
    (hsVal : limbs32Val s = (limbs32Val r + limbs32Val h * limbs32Val a) % edL) :
    words32ToBytes s =
      edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r) := by
  unfold edScalarMulAddBytes
  rw [leBytesToNat_words32ToBytes, leBytesToNat_words32ToBytes, leBytesToNat_words32ToBytes]
  have hcomm : limbs32Val h * limbs32Val a + limbs32Val r =
      limbs32Val r + limbs32Val h * limbs32Val a := Nat.add_comm _ _
  rw [hcomm, ← hsVal]
  have hlen : (words32ToBytes s).length = 32 := by
    have aux : ∀ l : List (BitVec 32), (words32ToBytes l).length = 4 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons w ws ih =>
        simp [words32ToBytes, wordToBytesLE, ih]
        omega
    rw [aux s, hsLen]
  rw [← leBytesToNat_words32ToBytes s,
    show (32 : Nat) = (words32ToBytes s).length from hlen.symm]
  exact (natToLEBytes_leBytesToNat (words32ToBytes s)).symm

/-! ## 4. Exact Macro & Phase Lemmas on `execOpsPure` -/

/-- Exact `WMAC0_R` op sequence (5 ops). -/
def wmac0ROps (ai w_dst c_out : SReg) : List FastOp :=
  [.mul .x13 ai .x27, .mulhu .x14 ai .x27, .add w_dst w_dst .x13,
   .sltu .x15 w_dst .x13, .add c_out .x14 .x15]

/-- Exact `WMAC_R` op sequence (8 ops). -/
def wmacROps (ai w_dst c_in c_out : SReg) : List FastOp :=
  [.mul .x13 ai .x27, .mulhu .x14 ai .x27, .add w_dst w_dst .x13,
   .sltu .x15 w_dst .x13, .add w_dst w_dst c_in, .sltu .x13 w_dst c_in,
   .add c_out .x14 .x15, .add c_out c_out .x13]

/-- Exact `P1_STEP` op sequence (31 ops). -/
def p1StepOps (j : BitVec 32) (w0 w1 w2 w3 : SReg) : List FastOp :=
  [.lw .x27 .x12 j] ++ wmac0ROps .x8 w0 .x1 ++ [.sw w0 .x10 j] ++
  wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0

/-- Exact `P2_STEP` op sequence (35 ops). -/
def p2StepOps (j : BitVec 32) (w0 w1 w2 w3 : SReg) : List FastOp :=
  [.lw .x27 .x12 j, .lw .x1 .x10 j] ++ wmacROps .x8 w0 .x1 .x1 ++ [.sw w0 .x10 j] ++
  wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0

/-- Exact `QL_STEP` op sequence (31 ops). -/
def qlStepOps (j : Nat) (w0 w1 w2 w3 : SReg) : List FastOp :=
  [.lw .x27 .x2 (BitVec.ofNat 32 (192 + 4 * j))] ++ wmac0ROps .x8 w0 .x1 ++
  [.sw w0 .x2 (BitVec.ofNat 32 (64 + 4 * j))] ++
  wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0

/-- Exact `CSUB_STEP_L`, `CSUB_STEP_Z`, `CSEL_REG` op sequences. -/
def csubStepLOps (idx : Nat) (sreg : SReg) : List FastOp :=
  [.lw .x14 .x12 (BitVec.ofNat 32 (4 * idx)),
   .sltu .x13 sreg .x14, .sub .x15 sreg .x14,
   .sltu .x14 .x15 .x27, .sub .x15 .x15 .x27,
   .add .x27 .x13 .x14, .sw .x15 .x11 (BitVec.ofNat 32 (4 * idx))]

def csubStepZOps (idx : Nat) (sreg : SReg) : List FastOp :=
  [.sltu .x14 sreg .x27, .sub .x15 sreg .x27,
   .addi .x27 .x14 0#32, .sw .x15 .x11 (BitVec.ofNat 32 (4 * idx))]

def cselRegOps (idx : Nat) (sreg : SReg) : List FastOp :=
  [.lw .x14 .x11 (BitVec.ofNat 32 (4 * idx)),
   .xor_ .x14 .x14 sreg, .and_ .x14 .x14 .x27, .xor_ sreg sreg .x14]

/-- First half of `csub_L_regs`: subtract `const_L` into `tmp[0..7]` with final borrow in `x27`. -/
def csubLDiffOps : List FastOp :=
  [.lw .x14 .x12 0#32, .sltu .x27 .x5 .x14, .sub .x15 .x5 .x14, .sw .x15 .x11 0#32] ++
  csubStepLOps 1 .x6 ++ csubStepLOps 2 .x7 ++ csubStepLOps 3 .x8 ++
  csubStepZOps 4 .x9 ++ csubStepZOps 5 .x3 ++ csubStepZOps 6 .x4 ++ csubStepLOps 7 .x26

/-- Second half of `csub_L_regs`: build mask from borrow `x27` and conditionally select `tmp[0..7]`.
-/
def csubLSelOps : List FastOp :=
  [.addi .x27 .x27 (BitVec.ofInt 32 (-1))] ++
  cselRegOps 0 .x5 ++ cselRegOps 1 .x6 ++ cselRegOps 2 .x7 ++ cselRegOps 3 .x8 ++
  cselRegOps 4 .x9 ++ cselRegOps 5 .x3 ++ cselRegOps 6 .x4 ++ cselRegOps 7 .x26

/-- Exact stripped op sequence of `csub_L_regs` body (77 pure ops before `ret`). -/
def csubLBodyOps : List FastOp := csubLDiffOps ++ csubLSelOps

/-- Kernel-checked op match: `csub_L_regs` body matches `csubLBodyOps` bit-for-bit! -/
theorem scalarSCsub_ops_eq :
    stripNops ((scalarSCsubBlk.take 78).map fun e => e.2.1) = csubLBodyOps := by
  decide +kernel

/-- Exact `P2_STEP` × 4 loop body ops (140 pure ops before `addi a0,16; addi a2,16; bne`). -/
def p2Loop4Ops : List FastOp :=
  p2StepOps 0#32 .x5 .x6 .x7 .x26 ++ p2StepOps 4#32 .x6 .x7 .x26 .x5 ++
  p2StepOps 8#32 .x7 .x26 .x5 .x6 ++ p2StepOps 12#32 .x26 .x5 .x6 .x7

/-- Exact `P1_STEP` × 4 loop body ops (124 pure ops before `addi a0,16; addi a2,16; bne`). -/
def p1Loop4Ops : List FastOp :=
  p1StepOps 0#32 .x5 .x6 .x7 .x26 ++ p1StepOps 4#32 .x6 .x7 .x26 .x5 ++
  p1StepOps 8#32 .x7 .x26 .x5 .x6 ++ p1StepOps 12#32 .x26 .x5 .x6 .x7

theorem scalarSP1aLoop_ops_eq :
    stripNops ((scalarSP1aLoopBlk.take 140).map fun e => e.2.1) = p2Loop4Ops := by
  decide +kernel

theorem scalarSP1bLoop_ops_eq :
    stripNops ((scalarSP1bLoopBlk.take 140).map fun e => e.2.1) = p2Loop4Ops := by
  decide +kernel

theorem scalarSP3Loop_ops_eq :
    stripNops ((scalarSP3LoopBlk.take 124).map fun e => e.2.1) = p1Loop4Ops := by
  decide +kernel

/-! ### Abstract `FastState` Macro & Phase Lemmas -/

/-- Exact 5-op `WMAC0_R` macro lemma (abstract over registers, zero `BioRegs` unfolding). -/
theorem execOpsPure_wmac0R (stackLo : Nat) (ai w_dst c_out : SReg) (fs : FastState)
    (hw0 : w_dst ≠ .x0) (hc0 : c_out ≠ .x0) (hwc : w_dst ≠ c_out)
    (hw13 : w_dst ≠ .x13) (hw14 : w_dst ≠ .x14) (hw15 : w_dst ≠ .x15)
    (_hc13 : c_out ≠ .x13) (_hc14 : c_out ≠ .x14) (_hc15 : c_out ≠ .x15)
    (ha13 : ai ≠ .x13) (_ha14 : ai ≠ .x14) :
    let fs' := execOpsPure (wmac0ROps ai w_dst c_out) fs
    opsReady stackLo (wmac0ROps ai w_dst c_out) fs ∧
    (fs'.getR w_dst).toNat + 2 ^ 32 * (fs'.getR c_out).toNat =
      (fs.getR w_dst).toNat + (fs.getR ai).toNat * (fs.getR .x27).toNat ∧
    (∀ r : SReg, r ≠ w_dst → r ≠ c_out → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      fs'.getR r = fs.getR r) ∧
    fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  refine ⟨opsReady_of_alu stackLo _ fs rfl, ?_, fun r hrw hrc h13 h14 h15 =>
    execOpsPure_getR_of_noWrite _ fs r (by
      simp [wmac0ROps, FastOp.dstReg?, hrw.symm, hrc.symm, h13.symm, h14.symm, h15.symm]),
    execOpsPure_mem_of_noMem _ fs rfl, execOpsPure_fifos_of_noFifo _ fs rfl⟩
  dsimp only [wmac0ROps, execOpsPure, execOpPure]
  simp only [getR_setR_same _ _ _ hw0, getR_setR_same _ _ _ hc0,
    getR_setR_same _ .x13 _ (by decide), getR_setR_same _ .x14 _ (by decide),
    getR_setR_same _ .x15 _ (by decide),
    getR_setR_ne _ _ _ _ hwc.symm, getR_setR_ne _ _ _ _ hw13.symm,
    getR_setR_ne _ _ _ _ hw14.symm, getR_setR_ne _ _ _ _ hw15.symm,
    getR_setR_ne _ _ _ _ ha13.symm,
    getR_setR_ne _ .x14 .x13 _ (by decide), getR_setR_ne _ .x15 .x14 _ (by decide),
    getR_setR_ne _ .x13 .x27 _ (by decide),
    getR_setR_ne _ w_dst .x13 _ hw13, getR_setR_ne _ w_dst .x14 _ hw14]
  rw [Nat.mul_comm (2 ^ 32)]
  exact bv32_wmac0_exact (fs.getR w_dst) (fs.getR ai) (fs.getR .x27)

/-- Exact 8-op `WMAC_R` macro lemma (handles `c_in = c_out` as well as `c_in ≠ c_out`!). -/
theorem execOpsPure_wmacR (stackLo : Nat) (ai w_dst c_in c_out : SReg) (fs : FastState)
    (hw0 : w_dst ≠ .x0) (hc0 : c_out ≠ .x0) (hwc : w_dst ≠ c_out) (hwi : w_dst ≠ c_in)
    (hw13 : w_dst ≠ .x13) (hw14 : w_dst ≠ .x14) (hw15 : w_dst ≠ .x15)
    (hi13 : c_in ≠ .x13) (hi14 : c_in ≠ .x14) (hi15 : c_in ≠ .x15)
    (hc13 : c_out ≠ .x13) (_hc14 : c_out ≠ .x14) (_hc15 : c_out ≠ .x15)
    (ha13 : ai ≠ .x13) :
    let fs' := execOpsPure (wmacROps ai w_dst c_in c_out) fs
    opsReady stackLo (wmacROps ai w_dst c_in c_out) fs ∧
    (fs'.getR w_dst).toNat + 2 ^ 32 * (fs'.getR c_out).toNat =
      (fs.getR w_dst).toNat + (fs.getR ai).toNat * (fs.getR .x27).toNat + (fs.getR c_in).toNat ∧
    (∀ r : SReg, r ≠ w_dst → r ≠ c_out → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      fs'.getR r = fs.getR r) ∧
    fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  refine ⟨opsReady_of_alu stackLo _ fs rfl, ?_, fun r hrw hrc h13 h14 h15 =>
    execOpsPure_getR_of_noWrite _ fs r (by
      simp [wmacROps, FastOp.dstReg?, hrw.symm, hrc.symm, h13.symm, h14.symm, h15.symm]),
    execOpsPure_mem_of_noMem _ fs rfl, execOpsPure_fifos_of_noFifo _ fs rfl⟩
  dsimp only [wmacROps, execOpsPure, execOpPure]
  simp only [getR_setR_same _ _ _ hw0, getR_setR_same _ _ _ hc0,
    getR_setR_same _ .x13 _ (by decide), getR_setR_same _ .x14 _ (by decide),
    getR_setR_same _ .x15 _ (by decide),
    getR_setR_ne _ _ _ _ hwc.symm,
    getR_setR_ne _ _ _ _ hw13.symm, getR_setR_ne _ _ _ _ hw14.symm,
    getR_setR_ne _ _ _ _ hw15.symm,
    getR_setR_ne _ _ _ _ hi13.symm, getR_setR_ne _ _ _ _ hi14.symm,
    getR_setR_ne _ _ _ _ hi15.symm,
    getR_setR_ne _ _ _ _ ha13.symm,
    getR_setR_ne _ .x14 .x13 _ (by decide), getR_setR_ne _ .x15 .x14 _ (by decide),
    getR_setR_ne _ .x13 .x14 _ (by decide), getR_setR_ne _ .x13 .x15 _ (by decide),
    getR_setR_ne _ .x13 .x27 _ (by decide),
    getR_setR_ne _ w_dst .x13 _ hw13, getR_setR_ne _ w_dst .x14 _ hw14,
    getR_setR_ne _ w_dst .x15 _ hw15, getR_setR_ne _ w_dst c_in _ hwi,
    getR_setR_ne _ c_out .x13 _ hc13]
  rw [Nat.mul_comm (2 ^ 32)]
  exact bv32_wmac_exact (fs.getR w_dst) (fs.getR ai) (fs.getR .x27) (fs.getR c_in)

/-- Helper predicate for the 4 rotating window registers `{t0, t1, t2, x26}`. -/
def IsRot4 (w0 w1 w2 w3 : SReg) : Prop :=
  (w0, w1, w2, w3) = (.x5, .x6, .x7, .x26) ∨
  (w0, w1, w2, w3) = (.x6, .x7, .x26, .x5) ∨
  (w0, w1, w2, w3) = (.x7, .x26, .x5, .x6) ∨
  (w0, w1, w2, w3) = (.x26, .x5, .x6, .x7)

private theorem isRot4_disj {w0 w1 w2 w3 : SReg} (hw : IsRot4 w0 w1 w2 w3) :
    w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
    (∀ w ∈ [w0, w1, w2, w3], ∀ r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12,
      .x13, .x14, .x15, .x27], w ≠ r) := by
  rcases hw with h | h | h | h <;> cases h <;> decide

private theorem execOpsPure_rot3_tail (w0 w1 w2 w3 : SReg) (fs : FastState)
    (hw : IsRot4 w0 w1 w2 w3) :
    let ops := wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0
    let fs' := execOpsPure ops fs
    opsReady ed25519_4core_scalar_s.imageBytes ops fs ∧
    limbs32Val [fs'.getR w1, fs'.getR w2, fs'.getR w3, fs'.getR w0] =
      (fs.getR .x1).toNat + limbs32Val [fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x9, fs.getR .x3, fs.getR .x4] * (fs.getR .x27).toNat ∧
    (∀ r ∈ [SReg.x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12], fs'.getR r = fs.getR r) ∧
    fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  have ⟨d01, d02, d03, d12, d13, d23, hall⟩ := isRot4_disj hw
  have hd (w : SReg) (hwm : w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3) :
      ∀ r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x27],
        w ≠ r :=
    hall w (by rcases hwm with rfl | rfl | rfl | rfl <;> simp)
  dsimp only
  simp only [execOpsPure_append, opsReady_append]
  let fs3 := execOpsPure (wmacROps .x9 w1 .x1 .x1) fs
  let fs4 := execOpsPure (wmacROps .x3 w2 .x1 .x1) fs3
  let fs5 := execOpsPure (wmacROps .x4 w3 .x1 w0) fs4
  have h1 := hd w1 (.inr (.inl rfl))
  have h2 := hd w2 (.inr (.inr (.inl rfl)))
  have h3 := hd w3 (.inr (.inr (.inr rfl)))
  have h0 := hd w0 (.inl rfl)
  have ⟨hr3, heq3, hk3, hm3, hf3⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x9 w1 .x1 .x1 fs
    (h1 .x0 (by simp)) (by decide) (h1 .x1 (by simp)) (h1 .x1 (by simp)) (h1 .x13 (by simp))
    (h1 .x14 (by simp)) (h1 .x15 (by simp)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf4⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x3 w2 .x1 .x1 fs3
    (h2 .x0 (by simp)) (by decide) (h2 .x1 (by simp)) (h2 .x1 (by simp)) (h2 .x13 (by simp))
    (h2 .x14 (by simp)) (h2 .x15 (by simp)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ⟨hr5, heq5, hk5, hm5, hf5⟩ :=
    execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x4 w3 .x1 w0 fs4
    (h3 .x0 (by simp)) (h0 .x0 (by simp)) d03.symm (h3 .x1 (by simp)) (h3 .x13 (by simp))
    (h3 .x14 (by simp)) (h3 .x15 (by simp)) (by decide) (by decide) (by decide)
    (h0 .x13 (by simp)) (h0 .x14 (by simp)) (h0 .x15 (by simp)) (by decide)
  have hkeep (r : SReg) (hr : r ∈ [SReg.x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12, .x27]) :
      fs5.getR r = fs.getR r ∧ fs4.getR r = fs.getR r ∧ fs3.getR r = fs.getR r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact have k3 := hk3 _ (h1 _ (by simp)).symm (by decide) (by decide) (by decide) (by decide)
            have k4 :=
              (hk4 _ (h2 _ (by simp)).symm (by decide) (by decide) (by decide) (by decide)).trans k3
            ⟨(hk5 _ (h3 _ (by simp)).symm (h0 _ (by simp)).symm (by decide) (by decide)
              (by decide)).trans k4, k4, k3⟩
  refine ⟨⟨⟨hr3, hr4⟩, hr5⟩, ?_, fun r hr => (hkeep r (by
      simp [List.mem_cons] at hr ⊢
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).1,
    hm5.trans (hm4.trans hm3), hf5.trans (hf4.trans hf3)⟩
  have h5_w1 : fs5.getR w1 = fs3.getR w1 :=
    (hk5 w1 d13 d01.symm (h1 .x13 (by simp)) (h1 .x14 (by simp)) (h1 .x15 (by simp))).trans
    (hk4 w1 d12 (h1 .x1 (by simp)) (h1 .x13 (by simp)) (h1 .x14 (by simp)) (h1 .x15 (by simp)))
  have h5_w2 : fs5.getR w2 = fs4.getR w2 :=
    hk5 w2 d23 d02.symm (h2 .x13 (by simp)) (h2 .x14 (by simp)) (h2 .x15 (by simp))
  have h3_w2 : fs3.getR w2 = fs.getR w2 :=
    hk3 w2 d12.symm (h2 .x1 (by simp)) (h2 .x13 (by simp)) (h2 .x14 (by simp)) (h2 .x15 (by simp))
  have h4_w3 : fs4.getR w3 = fs.getR w3 :=
    (hk4 w3 d23.symm (h3 .x1 (by simp)) (h3 .x13 (by simp)) (h3 .x14 (by simp))
      (h3 .x15 (by simp))).trans
    (hk3 w3 d13.symm (h3 .x1 (by simp)) (h3 .x13 (by simp)) (h3 .x14 (by simp)) (h3 .x15 (by simp)))
  change (fs3.getR w1).toNat + 2 ^ 32 * (fs3.getR .x1).toNat = _ at heq3
  change (fs4.getR w2).toNat + 2 ^ 32 * (fs4.getR .x1).toNat = _ at heq4
  change (fs5.getR w3).toNat + 2 ^ 32 * (fs5.getR w0).toNat = _ at heq5
  rw [h3_w2, (hkeep .x3 (by simp)).2.2, (hkeep .x27 (by simp)).2.2] at heq4
  rw [h4_w3, (hkeep .x4 (by simp)).2.1, (hkeep .x27 (by simp)).2.1] at heq5
  change limbs32Val [fs5.getR w1, fs5.getR w2, fs5.getR w3, fs5.getR w0] = _
  rw [h5_w1, h5_w2]
  dsimp only [limbs32Val]
  grind

/-- Unified 4-limb rotating window step covering `P1_STEP`, `P2_STEP`, and `QL_STEP`. -/
private theorem execOpsPure_rot4_step (srcR dstR : SReg) (srcOff dstOff : BitVec 32)
    (addR : Bool) (w0 w1 w2 w3 : SReg) (fs : FastState) (hw : IsRot4 w0 w1 w2 w3)
    (hdstR : dstR ∈ [SReg.x2, .x10])
    (hlo : ed25519_4core_scalar_s.imageBytes ≤ (fs.getR dstR + dstOff).toNat)
    (hhi0 : (fs.getR dstR + dstOff).toNat < 0x1000)
    (hal0 : (fs.getR dstR + dstOff).extractLsb' 0 2 = 0#2)
    (hhi2 : (fs.getR srcR + srcOff).toNat < 0x1000)
    (hal2 : (fs.getR srcR + srcOff).extractLsb' 0 2 = 0#2) :
    let headOps :=
      if addR then [.lw .x27 srcR srcOff, .lw .x1 dstR dstOff] ++ wmacROps .x8 w0 .x1 .x1
      else [.lw .x27 srcR srcOff] ++ wmac0ROps .x8 w0 .x1
    let ops := headOps ++ [.sw w0 dstR dstOff] ++
      wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0
    let fs' := execOpsPure ops fs
    let y := fs.mem ((fs.getR srcR + srcOff).extractLsb' 2 10)
    let r := if addR then (fs.mem ((fs.getR dstR + dstOff).extractLsb' 2 10)).toNat else 0
    let outW := fs'.mem ((fs.getR dstR + dstOff).extractLsb' 2 10)
    opsReady ed25519_4core_scalar_s.imageBytes ops fs ∧
    outW.toNat + 2 ^ 32 * limbs32Val [fs'.getR w1, fs'.getR w2, fs'.getR w3, fs'.getR w0] =
      r + limbs32Val [fs.getR w0, fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * y.toNat ∧
    (∀ reg ∈ [SReg.x2, .x8, .x9, .x3, .x4, .x10, .x11, .x12], fs'.getR reg = fs.getR reg) ∧
    FifosEq fs' fs ∧
    (∀ a : BitVec 10, a ≠ (fs.getR dstR + dstOff).extractLsb' 2 10 → fs'.mem a = fs.mem a) := by
  have ⟨d01, d02, d03, _, _, _, hall⟩ := isRot4_disj hw
  have hd (w : SReg) (hwm : w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3) :=
    hall w (by rcases hwm with rfl | rfl | rfl | rfl <;> simp)
  have h0 := hd w0 (.inl rfl)
  have h1 := hd w1 (.inr (.inl rfl))
  have h2 := hd w2 (.inr (.inr (.inl rfl)))
  have h3 := hd w3 (.inr (.inr (.inr rfl)))
  have hdst_ne27 : dstR ≠ .x27 := by
    simp at hdstR
    rcases hdstR with rfl | rfl <;> decide
  dsimp only
  let headOps : List FastOp :=
    if addR then [.lw .x27 srcR srcOff, .lw .x1 dstR dstOff] ++ wmacROps .x8 w0 .x1 .x1
    else [.lw .x27 srcR srcOff] ++ wmac0ROps .x8 w0 .x1
  change opsReady ed25519_4core_scalar_s.imageBytes (headOps ++ [.sw w0 dstR dstOff] ++
      wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0) fs ∧ _
  rw [show (headOps ++ [.sw w0 dstR dstOff] ++ wmacROps .x9 w1 .x1 .x1 ++
    wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0) =
      (headOps ++ [.sw w0 dstR dstOff]) ++
        (wmacROps .x9 w1 .x1 .x1 ++ wmacROps .x3 w2 .x1 .x1 ++ wmacROps .x4 w3 .x1 w0) by
    simp only [List.append_assoc]]
  simp only [execOpsPure_append, opsReady_append]
  let fs1 := execOpsPure headOps fs
  let fs2 := execOpsPure [.sw w0 dstR dstOff] fs1
  have hHead : opsReady ed25519_4core_scalar_s.imageBytes headOps fs ∧
      (fs1.getR w0).toNat + 2 ^ 32 * (fs1.getR .x1).toNat =
        (fs.getR w0).toNat + (fs.getR .x8).toNat *
          (fs.mem ((fs.getR srcR + srcOff).extractLsb' 2 10)).toNat +
        (if addR then (fs.mem ((fs.getR dstR + dstOff).extractLsb' 2 10)).toNat else 0) ∧
      fs1.getR .x27 = fs.mem ((fs.getR srcR + srcOff).extractLsb' 2 10) ∧
      RegsFrame [w0, .x1, .x13, .x14, .x15, .x27] fs1 fs ∧ fs1.mem = fs.mem ∧ FifosEq fs1 fs := by
    cases addR
    · simp only [headOps, Bool.false_eq_true, ↓reduceIte, opsReady_append, Nat.add_zero]
      let fs0 := execOpsPure [.lw .x27 srcR srcOff] fs
      have ⟨hr1, heq1, hk1, hm1, hf1⟩ :=
        execOpsPure_wmac0R ed25519_4core_scalar_s.imageBytes .x8 w0 .x1 fs0
        (h0 .x0 (by simp)) (by decide) (h0 .x1 (by simp)) (h0 .x13 (by simp)) (h0 .x14 (by simp))
        (h0 .x15 (by simp)) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h0_27 : fs0.getR .x27 = fs.mem ((fs.getR srcR + srcOff).extractLsb' 2 10) :=
        getR_setR_same _ .x27 _ (by decide)
      have h0_k (r : SReg) (hr : r ≠ .x27) : fs0.getR r = fs.getR r :=
        getR_setR_ne _ .x27 r _ hr.symm
      refine ⟨⟨⟨⟨hhi2, hal2⟩, trivial⟩, hr1⟩, ?_,
        (hk1 .x27 (h0 .x27 (by simp)).symm (by decide) (by decide) (by decide) (by decide)).trans
          h0_27,
        fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                       exact (hk1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1).trans
                         (h0_k r hr.2.2.2.2.2),
        hm1.trans (mem_setR _ _ _), hf1.trans (FifosEq.of_setR _ _ _)⟩
      rwa [h0_k w0 (h0 .x27 (by simp)), h0_k .x8 (by decide), h0_27] at heq1
    · simp only [headOps, ↓reduceIte, opsReady_append]
      let fs0 := execOpsPure [.lw .x27 srcR srcOff, .lw .x1 dstR dstOff] fs
      have h0_27 : fs0.getR .x27 = fs.mem ((fs.getR srcR + srcOff).extractLsb' 2 10) := by
        simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x1 .x27 _ (by decide),
          getR_setR_same _ .x27 _ (by decide)]
      have h0_1 : fs0.getR .x1 = fs.mem ((fs.getR dstR + dstOff).extractLsb' 2 10) := by
        simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x27 dstR _ hdst_ne27.symm,
          getR_setR_same _ .x1 _ (by decide), mem_setR]
      have h0_k (r : SReg) (h27 : r ≠ .x27) (h1 : r ≠ .x1) : fs0.getR r = fs.getR r := by
        simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x1 r _ h1.symm,
          getR_setR_ne _ .x27 r _ h27.symm]
      have ⟨hr1, heq1, hk1, hm1, hf1⟩ :=
        execOpsPure_wmacR ed25519_4core_scalar_s.imageBytes .x8 w0 .x1 .x1 fs0
        (h0 .x0 (by simp)) (by decide) (h0 .x1 (by simp)) (h0 .x1 (by simp)) (h0 .x13 (by simp))
        (h0 .x14 (by simp)) (h0 .x15 (by simp)) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      refine ⟨⟨by simp only [opsReady, fastOpReady, execOpPure,
        getR_setR_ne _ .x27 dstR _ hdst_ne27.symm]
                  exact ⟨⟨hhi2, hal2⟩, ⟨hhi0, hal0⟩, trivial⟩, hr1⟩, ?_,
        (hk1 .x27 (h0 .x27 (by simp)).symm (by decide) (by decide) (by decide) (by decide)).trans
          h0_27,
        fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                       exact (hk1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1).trans
                         (h0_k r hr.2.2.2.2.2 hr.2.1),
        hm1.trans (execOpsPure_mem_of_noMem _ fs rfl),
          hf1.trans (execOpsPure_fifos_of_noFifo _ fs rfl)⟩
      rwa [h0_k w0 (h0 .x27 (by simp)) (h0 .x1 (by simp)), h0_k .x8 (by decide) (by decide), h0_27,
        h0_1] at heq1
  obtain ⟨hr1, heq1, h1_27, hk1, hm1, hf1⟩ := hHead
  have h1_dst : fs1.getR dstR = fs.getR dstR := hk1 dstR (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstR ⊢
    rcases hdstR with rfl | rfl
    · simp [(h0 .x2 (by simp)).symm]
    · simp [(h0 .x10 (by simp)).symm])
  have h2_mem_same : fs2.mem ((fs.getR dstR + dstOff).extractLsb' 2 10) = fs1.getR w0 := by
    change (fs1.writeMem _ _).mem _ = _
    rw [h1_dst, mem_writeMem_same]
  have h2_mem_ne (a : BitVec 10) (ha : a ≠ (fs.getR dstR + dstOff).extractLsb' 2 10) : fs2.mem a =
    fs.mem a := by
    change (fs1.writeMem _ _).mem a = _
    rw [h1_dst, mem_writeMem_ne _ _ _ _ ha, hm1]
  have h2_k : RegsFrame [w0, .x1, .x13, .x14, .x15, .x27] fs2 fs := fun r hr =>
    (getR_writeMem _ _ _ r).trans (hk1 r hr)
  have ⟨hrT, heqT, hkT, hmT, hfT⟩ := execOpsPure_rot3_tail w0 w1 w2 w3 fs2 hw
  simp only [execOpsPure_append, opsReady_append] at hrT heqT hkT hmT hfT
  have h2_r (r : SReg) (hr : r ∈ [SReg.x2, .x8, .x9, .x3, .x4, .x10, .x11, .x12]) : fs2.getR r =
    fs.getR r :=
    h2_k r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
               have hne : r ≠ w0 :=
                 (h0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).symm
               rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hne])
  have hswR : opsReady ed25519_4core_scalar_s.imageBytes [.sw w0 dstR dstOff] fs1 := by
    simp only [opsReady, fastOpReady, h1_dst]
    exact ⟨⟨hlo, hhi0, hal0⟩, trivial⟩
  refine ⟨⟨⟨hr1, hswR⟩, hrT⟩, ?_,
    fun reg hreg => (hkT reg (by
        simp at hreg ⊢
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans (h2_r reg hreg),
    hfT.trans ((FifosEq.of_writeMem _ _ _).trans hf1), fun a ha =>
      (congrFun hmT a).trans (h2_mem_ne a ha)⟩
  rw [hmT, h2_mem_same, heqT, show fs2.getR .x1 = fs1.getR .x1 from getR_writeMem _ _ _ .x1,
    show fs2.getR .x27 = fs1.getR .x27 from getR_writeMem _ _ _ .x27, h1_27,
    h2_k w1 (by simp [d01.symm, h1 .x1 (by simp), h1 .x13 (by simp), h1 .x14 (by simp),
      h1 .x15 (by simp), h1 .x27 (by simp)]),
    h2_k w2 (by simp [d02.symm, h2 .x1 (by simp), h2 .x13 (by simp), h2 .x14 (by simp),
      h2 .x15 (by simp), h2 .x27 (by simp)]),
    h2_k w3 (by simp [d03.symm, h3 .x1 (by simp), h3 .x13 (by simp), h3 .x14 (by simp),
      h3 .x15 (by simp), h3 .x27 (by simp)]),
    h2_r .x9 (by simp), h2_r .x3 (by simp), h2_r .x4 (by simp)]
  dsimp only [limbs32Val]
  grind

/-- Exact 4-limb rotating window invariant for `P2_STEP` (fast macro composition, 0 `BioRegs`
unfold). -/
theorem execOpsPure_p2Step (j : BitVec 32) (w0 w1 w2 w3 : SReg) (fs : FastState)
    (hw : IsRot4 w0 w1 w2 w3)
    (hlo : ed25519_4core_scalar_s.imageBytes ≤ (fs.getR .x10 + j).toNat)
    (hhi0 : (fs.getR .x10 + j).toNat < 0x1000)
    (hal0 : (fs.getR .x10 + j).extractLsb' 0 2 = 0#2)
    (hhi2 : (fs.getR .x12 + j).toNat < 0x1000)
    (hal2 : (fs.getR .x12 + j).extractLsb' 0 2 = 0#2) :
    let fs' := execOpsPure (p2StepOps j w0 w1 w2 w3) fs
    let y := fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)
    let r := fs.mem ((fs.getR .x10 + j).extractLsb' 2 10)
    let outW := fs'.mem ((fs.getR .x10 + j).extractLsb' 2 10)
    opsReady ed25519_4core_scalar_s.imageBytes (p2StepOps j w0 w1 w2 w3) fs ∧
    outW.toNat + 2 ^ 32 * limbs32Val [fs'.getR w1, fs'.getR w2, fs'.getR w3, fs'.getR w0] =
      r.toNat + limbs32Val [fs.getR w0, fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * y.toNat ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a ≠ (fs.getR .x10 + j).extractLsb' 2 10 → fs'.mem a = fs.mem a) := by
  have ⟨hr, heq, hk, hf, hm⟩ := execOpsPure_rot4_step .x12 .x10 j j true w0 w1 w2 w3 fs hw
    (by simp) hlo hhi0 hal0 hhi2 hal2
  simp only [↓reduceIte] at hr heq hk hf hm
  exact ⟨hr, heq, hk .x2 (by simp), hk .x8 (by simp), hk .x9 (by simp), hk .x3 (by simp),
    hk .x4 (by simp), hk .x10 (by simp), hk .x11 (by simp), hk .x12 (by simp),
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hm⟩

/-- Exact 4-limb rotating window invariant for `P1_STEP` (fast macro composition). -/
theorem execOpsPure_p1Step (j : BitVec 32) (w0 w1 w2 w3 : SReg) (fs : FastState)
    (hw : IsRot4 w0 w1 w2 w3)
    (hlo : ed25519_4core_scalar_s.imageBytes ≤ (fs.getR .x10 + j).toNat)
    (hhi0 : (fs.getR .x10 + j).toNat < 0x1000)
    (hal0 : (fs.getR .x10 + j).extractLsb' 0 2 = 0#2)
    (hhi2 : (fs.getR .x12 + j).toNat < 0x1000)
    (hal2 : (fs.getR .x12 + j).extractLsb' 0 2 = 0#2) :
    let fs' := execOpsPure (p1StepOps j w0 w1 w2 w3) fs
    let y := fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)
    let outW := fs'.mem ((fs.getR .x10 + j).extractLsb' 2 10)
    opsReady ed25519_4core_scalar_s.imageBytes (p1StepOps j w0 w1 w2 w3) fs ∧
    outW.toNat + 2 ^ 32 * limbs32Val [fs'.getR w1, fs'.getR w2, fs'.getR w3, fs'.getR w0] =
      limbs32Val [fs.getR w0, fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * y.toNat ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a ≠ (fs.getR .x10 + j).extractLsb' 2 10 → fs'.mem a = fs.mem a) := by
  have ⟨hr, heq, hk, hf, hm⟩ := execOpsPure_rot4_step .x12 .x10 j j false w0 w1 w2 w3 fs hw
    (by simp) hlo hhi0 hal0 hhi2 hal2
  simp only [Bool.false_eq_true, ↓reduceIte] at hr heq hk hf hm
  rw [Nat.zero_add] at heq
  exact ⟨hr, heq, hk .x2 (by simp), hk .x8 (by simp), hk .x9 (by simp), hk .x3 (by simp),
    hk .x4 (by simp), hk .x10 (by simp), hk .x11 (by simp), hk .x12 (by simp),
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hm⟩

private theorem bv32_sub2_borrow_aux (x y b : BitVec 32) (hb : b = 0#32 ∨ b = 1#32) :
    let b1 : BitVec 32 := if x < y then 1#32 else 0#32
    let b2 : BitVec 32 := if x - y < b then 1#32 else 0#32
    (b1 + b2 = 0#32 ∨ b1 + b2 = 1#32) ∧
    (x - y - b).toNat + y.toNat + b.toNat = x.toNat + (b1 + b2).toNat * 2 ^ 32 := by
  have h1 := bv32_sub_borrow x y
  have h2 := bv32_sub_borrow (x - y) b
  have := x.isLt
  have := y.isLt
  by_cases c1 : x < y <;> by_cases c2 : x - y < b <;> rcases hb with rfl | rfl <;>
    (simp only [c1, c2, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
     simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
     first | exact ⟨.inl rfl, by omega⟩ | exact ⟨.inr rfl, by omega⟩ | omega)

/-- Exact 7-op `CSUB_STEP_L` macro lemma (abstract over `FastState`, 0 `BioRegs` unfold!). -/
private theorem execOpsPure_csubStepL (idx : Nat) (sreg : SReg) (fs : FastState)
    (hidx : idx < 8) (hsr : sreg ≠ .x13 ∧ sreg ≠ .x14 ∧ sreg ≠ .x15 ∧ sreg ≠ .x27)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hb : fs.getR .x27 = 0#32 ∨ fs.getR .x27 = 1#32) :
    let fs' := execOpsPure (csubStepLOps idx sreg) fs
    let y := fs.mem (a10 (937 + idx))
    let d := fs'.mem (a10 (1012 + idx))
    opsReady ed25519_4core_scalar_s.imageBytes (csubStepLOps idx sreg) fs ∧
    (fs'.getR .x27 = 0#32 ∨ fs'.getR .x27 = 1#32) ∧
    d.toNat + y.toNat + (fs.getR .x27).toNat =
      (fs.getR sreg).toNat + (fs'.getR .x27).toNat * 2 ^ 32 ∧
    RegsFrame [.x13, .x14, .x15, .x27] fs' fs ∧
    (∀ a : BitVec 10, a ≠ a10 (1012 + idx) → fs'.mem a = fs.mem a) ∧
    FifosEq fs' fs := by
  have hi8 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
    omega
  have haddrL : (0x00000ea4#32 + w32 idx).extractLsb' 2 10 = a10 (937 + idx) := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have haddrT : (0x00000fd0#32 + w32 idx).extractLsb' 2 10 = a10 (1012 + idx) := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hokL : (0x00000ea4#32 + w32 idx).toNat < 0x1000 ∧
    (0x00000ea4#32 + w32 idx).extractLsb' 0 2 = 0#2 := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hokT : ed25519_4core_scalar_s.imageBytes ≤ (0x00000fd0#32 + w32 idx).toNat ∧
      (0x00000fd0#32 + w32 idx).toNat < 0x1000 ∧ (0x00000fd0#32 + w32 idx).extractLsb' 0 2 =
        0#2 := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsub := bv32_sub2_borrow_aux (fs.getR sreg) (fs.mem (a10 (937 + idx))) (fs.getR .x27) hb
  refine ⟨?_, ?_, ?_, execOpsPure_getR_frame _ fs _ rfl, ?_, execOpsPure_fifos_of_noFifo _ fs rfl⟩
  all_goals
    dsimp only [csubStepLOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, getR_setR_same _ .x13 _ (by decide),
      getR_setR_same _ .x14 _ (by decide),
      getR_setR_same _ .x15 _ (by decide), getR_setR_same _ .x27 _ (by decide),
      getR_setR_ne _ .x13 .x14 _ (by decide), getR_setR_ne _ .x13 .x27 _ (by decide),
      getR_setR_ne _ .x14 .x13 _ (by decide), getR_setR_ne _ .x14 .x15 _ (by decide),
      getR_setR_ne _ .x14 .x27 _ (by decide), getR_setR_ne _ .x15 .x13 _ (by decide),
      getR_setR_ne _ .x15 .x14 _ (by decide), getR_setR_ne _ .x15 .x27 _ (by decide),
      getR_setR_ne _ .x27 .x15 _ (by decide), getR_setR_ne _ .x14 .x11 _ (by decide),
      getR_setR_ne _ .x13 .x11 _ (by decide), getR_setR_ne _ .x15 .x11 _ (by decide),
      getR_setR_ne _ .x27 .x11 _ (by decide),
      getR_setR_ne _ .x14 sreg _ hsr.2.1.symm, getR_setR_ne _ .x13 sreg _ hsr.1.symm,
      ha1, ha2, haddrL, haddrT, mem_writeMem_same]
  · exact ⟨hokL, trivial, trivial, trivial, trivial, trivial, hokT, trivial⟩
  · exact hsub.1
  · exact hsub.2
  · intro a ha
    rw [mem_writeMem_ne _ _ _ _ ha]
    simp only [mem_setR]

/-- Exact 4-op `CSUB_STEP_Z` macro lemma (abstract over `FastState`). -/
private theorem execOpsPure_csubStepZ (idx : Nat) (sreg : SReg) (fs : FastState)
    (hidx : idx < 8) (hsr : sreg ≠ .x14 ∧ sreg ≠ .x15 ∧ sreg ≠ .x27)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) :
    let fs' := execOpsPure (csubStepZOps idx sreg) fs
    let d := fs'.mem (a10 (1012 + idx))
    opsReady ed25519_4core_scalar_s.imageBytes (csubStepZOps idx sreg) fs ∧
    (fs'.getR .x27 = 0#32 ∨ fs'.getR .x27 = 1#32) ∧
    d.toNat + (fs.getR .x27).toNat = (fs.getR sreg).toNat + (fs'.getR .x27).toNat * 2 ^ 32 ∧
    RegsFrame [.x13, .x14, .x15, .x27] fs' fs ∧
    (∀ a : BitVec 10, a ≠ a10 (1012 + idx) → fs'.mem a = fs.mem a) ∧
    FifosEq fs' fs := by
  have hi8 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
    omega
  have haddrT : (0x00000fd0#32 + w32 idx).extractLsb' 2 10 = a10 (1012 + idx) := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hokT : ed25519_4core_scalar_s.imageBytes ≤ (0x00000fd0#32 + w32 idx).toNat ∧
      (0x00000fd0#32 + w32 idx).toNat < 0x1000 ∧
      (0x00000fd0#32 + w32 idx).extractLsb' 0 2 = 0#2 := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, execOpsPure_getR_frame _ fs _ rfl, ?_, execOpsPure_fifos_of_noFifo _ fs rfl⟩
  all_goals
    dsimp only [csubStepZOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, getR_setR_same _ .x14 _ (by decide),
      getR_setR_same _ .x15 _ (by decide), getR_setR_same _ .x27 _ (by decide),
      getR_setR_ne _ .x14 .x27 _ (by decide), getR_setR_ne _ .x15 .x14 _ (by decide),
      getR_setR_ne _ .x27 .x15 _ (by decide), getR_setR_ne _ .x14 .x11 _ (by decide),
      getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
      getR_setR_ne _ .x14 sreg _ hsr.1.symm, ha1, haddrT, BitVec.add_zero, mem_writeMem_same]
  · exact ⟨trivial, trivial, trivial, hokT, trivial⟩
  · split <;> simp
  · have h := bv32_sub_borrow (fs.getR sreg) (fs.getR .x27)
    by_cases c : fs.getR sreg < fs.getR .x27 <;>
      simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢ <;> omega
  · intro a ha
    rw [mem_writeMem_ne _ _ _ _ ha]
    simp only [mem_setR]

/-- Exact 4-op `CSEL_REG` macro lemma (abstract over `FastState`). -/
private theorem execOpsPure_cselReg (idx : Nat) (sreg : SReg) (fs : FastState)
    (hidx : idx < 8) (hsr : sreg ≠ .x0 ∧ sreg ≠ .x14 ∧ sreg ≠ .x27)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) :
    let fs' := execOpsPure (cselRegOps idx sreg) fs
    opsReady ed25519_4core_scalar_s.imageBytes (cselRegOps idx sreg) fs ∧
    fs'.getR sreg =
      fs.getR sreg ^^^ ((fs.mem (a10 (1012 + idx)) ^^^ fs.getR sreg) &&& fs.getR .x27) ∧
    (∀ r : SReg, r ≠ sreg → r ≠ .x14 → fs'.getR r = fs.getR r) ∧
    fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  have hi8 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
    omega
  have haddrT : (0x00000fd0#32 + w32 idx).extractLsb' 2 10 = a10 (1012 + idx) := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hokT : (0x00000fd0#32 + w32 idx).toNat < 0x1000 ∧
      (0x00000fd0#32 + w32 idx).extractLsb' 0 2 = 0#2 := by
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, execOpsPure_mem_of_noMem _ fs rfl, execOpsPure_fifos_of_noFifo _ fs rfl⟩
  all_goals
    dsimp only [cselRegOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_same _ sreg _ hsr.1, getR_setR_same _ .x14 _ (by decide),
      getR_setR_ne _ .x14 sreg _ hsr.2.1.symm, getR_setR_ne _ .x14 .x27 _ (by decide),
      ha1, haddrT]
  · exact ⟨hokT, trivial, trivial, trivial, trivial⟩
  · intro r hrs h14
    simp only [getR_setR_ne _ sreg r _ hrs.symm, getR_setR_ne _ .x14 r _ h14.symm]

private theorem limbs_sub_cons {B k x y d bi bo sx sy sd bOut : Nat}
    (h1 : d + y + bi = x + bo * B) (h2 : sd + sy + bo = sx + bOut * B ^ k) :
    (d + B * sd) + (y + B * sy) + bi = (x + B * sx) + bOut * B ^ (k + 1) := by
  have h := congrArg (B * ·) h2
  simp only [Nat.mul_add, Nat.mul_comm B bo] at h
  have hp : B * (bOut * B ^ k) = bOut * B ^ (k + 1) := by
    rw [Nat.pow_succ]
    ac_rfl
  omega

private theorem limbs8_sub_chain {B : Nat}
    {x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
     d0 d1 d2 d3 d4 d5 d6 d7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : d0 + y0 = x0 + b0 * B) (h1 : d1 + y1 + b0 = x1 + b1 * B)
    (h2 : d2 + y2 + b1 = x2 + b2 * B) (h3 : d3 + y3 + b2 = x3 + b3 * B)
    (h4 : d4 + y4 + b3 = x4 + b4 * B) (h5 : d5 + y5 + b4 = x5 + b5 * B)
    (h6 : d6 + y6 + b5 = x6 + b6 * B) (h7 : d7 + y7 + b6 = x7 + b7 * B) :
    (d0 + B * (d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * (d7 + B * 0)))))))) +
    (y0 + B * (y1 + B * (y2 + B * (y3 + B * (y4 + B * (y5 + B * (y6 + B * (y7 + B * 0)))))))) =
    (x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * (x7 + B * 0)))))))) +
    b7 * B ^ 8 := by
  have h7' := limbs_sub_cons (k := 0) h7 (by simp : 0 + 0 + b7 = 0 + b7 * B ^ 0)
  have h0' : d0 + y0 + 0 = x0 + b0 * B := by simpa using h0
  simpa using limbs_sub_cons h0' (limbs_sub_cons h1 (limbs_sub_cons h2 (limbs_sub_cons h3
    (limbs_sub_cons h4 (limbs_sub_cons h5 (limbs_sub_cons h6 h7'))))))

/-- First half of `csub_L_regs`: computes `diff = sin - edL` into `tmp[0..7]` with final borrow in
`x27`. -/
private theorem execOpsPure_csubLDiff (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hL : ∀ i : Nat, i < 8 →
      fs.mem (a10 (937 + i)) = scalarSConstLWords.getD i 0#32) :
    let fs' := execOpsPure csubLDiffOps fs
    let sin := [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]
    let diff := (List.range 8).map fun i => fs'.mem (a10 (1012 + i))
    opsReady ed25519_4core_scalar_s.imageBytes csubLDiffOps fs ∧
    (fs'.getR .x27 = 0#32 ∨ fs'.getR .x27 = 1#32) ∧
    limbs32Val diff + edL = limbs32Val sin + (fs'.getR .x27).toNat * 2 ^ 256 ∧
    RegsFrame [.x13, .x14, .x15, .x27] fs' fs ∧
    FifosEq fs' fs ∧
    MemFrameRange 1012 1020 fs' fs := by
  have hLval : limbs32Val [scalarSConstLWords.getD 0 0#32, scalarSConstLWords.getD 1 0#32,
      scalarSConstLWords.getD 2 0#32, scalarSConstLWords.getD 3 0#32,
      0#32, 0#32, 0#32, scalarSConstLWords.getD 7 0#32] = edL := by decide +kernel
  have hrf_all : RegsFrame [.x13, .x14, .x15, .x27] (execOpsPure csubLDiffOps fs) fs :=
    execOpsPure_getR_frame csubLDiffOps fs _ rfl
  have hf_all : FifosEq (execOpsPure csubLDiffOps fs) fs :=
    execOpsPure_fifos_of_noFifo csubLDiffOps fs rfl
  dsimp only [csubLDiffOps]
  simp only [execOpsPure_append, opsReady_append]
  let s0 :=
    execOpsPure [.lw .x14 .x12 0#32, .sltu .x27 .x5 .x14, .sub .x15 .x5 .x14, .sw .x15 .x11 0#32] fs
  let s1 := execOpsPure (csubStepLOps 1 .x6) s0
  let s2 := execOpsPure (csubStepLOps 2 .x7) s1
  let s3 := execOpsPure (csubStepLOps 3 .x8) s2
  let s4 := execOpsPure (csubStepZOps 4 .x9) s3
  let s5 := execOpsPure (csubStepZOps 5 .x3) s4
  let s6 := execOpsPure (csubStepZOps 6 .x4) s5
  let s7 := execOpsPure (csubStepLOps 7 .x26) s6
  have h0R : opsReady ed25519_4core_scalar_s.imageBytes
      [.lw .x14 .x12 0#32, .sltu .x27 .x5 .x14, .sub .x15 .x5 .x14, .sw .x15 .x11 0#32] fs := by
    simp only [opsReady, fastOpReady, execOpPure, getR_setR_ne _ .x14 .x11 _ (by decide),
      getR_setR_ne _ .x27 .x11 _ (by decide), getR_setR_ne _ .x15 .x11 _ (by decide), ha1, ha2]
    decide
  have h0_keep : RegsFrame [.x13, .x14, .x15, .x27] s0 fs := execOpsPure_getR_frame _ fs _ rfl
  have h0_b : s0.getR .x27 = 0#32 ∨ s0.getR .x27 = 1#32 := by
    dsimp only [s0, execOpsPure, execOpPure]
    rw [getR_writeMem, getR_setR_ne _ .x15 .x27 _ (by decide), getR_setR_same _ .x27 _ (by decide)]
    split <;> simp
  have h0_mem_same : s0.mem (a10 (1012 + 0)) = fs.getR .x5 - fs.mem (a10 (937 + 0)) := by
    simp only [s0, execOpsPure, execOpPure,
      getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
      getR_setR_ne _ .x14 .x11 _ (by decide), getR_setR_same _ .x15 _ (by decide),
      getR_setR_ne _ .x27 .x5 _ (by decide), getR_setR_ne _ .x14 .x5 _ (by decide),
      getR_setR_ne _ .x27 .x14 _ (by decide), getR_setR_same _ .x14 _ (by decide),
      ha1, ha2, show (0x00000fd0#32 + 0#32).extractLsb' 2 10 = a10 (1012 + 0) from rfl,
      show (0x00000ea4#32 + 0#32).extractLsb' 2 10 = a10 (937 + 0) from rfl,
      mem_writeMem_same]
  have h0_mem_ne : ∀ a, a ≠ a10 (1012 + 0) → s0.mem a = fs.mem a := by
    intro a ha
    simp only [s0, execOpsPure, execOpPure,
      getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
      getR_setR_ne _ .x14 .x11 _ (by decide), ha1,
      show (0x00000fd0#32 + 0#32).extractLsb' 2 10 = a10 (1012 + 0) from rfl,
      mem_writeMem_ne _ _ _ _ ha, mem_setR]
  have h0_eq : (s0.mem (a10 (1012 + 0))).toNat + (fs.mem (a10 (937 + 0))).toNat =
      (fs.getR .x5).toNat + (s0.getR .x27).toNat * 2 ^ 32 := by
    rw [h0_mem_same]
    have hs0_27 : s0.getR .x27 = if fs.getR .x5 < fs.mem (a10 (937 + 0)) then 1#32 else 0#32 := by
      simp only [s0, execOpsPure, execOpPure, getR_writeMem,
        getR_setR_ne _ .x15 .x27 _ (by decide), getR_setR_same _ .x27 _ (by decide),
        getR_setR_ne _ .x14 .x5 _ (by decide), getR_setR_same _ .x14 _ (by decide), ha2,
        show (0x00000ea4#32 + 0#32).extractLsb' 2 10 = a10 (937 + 0) from rfl]
    rw [hs0_27]
    have h := bv32_sub_borrow (fs.getR .x5) (fs.mem (a10 (937 + 0)))
    by_cases c : fs.getR .x5 < fs.mem (a10 (937 + 0)) <;>
      simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢ <;> omega
  have ⟨hr1, hb1, heq1, hk1, hm1, _⟩ := execOpsPure_csubStepL 1 .x6 s0
    (by decide) (by decide) ((h0_keep .x11 (by decide)).trans ha1)
    ((h0_keep .x12 (by decide)).trans ha2) h0_b
  have h1_keep : RegsFrame [.x13, .x14, .x15, .x27] s1 fs := fun r hr =>
    (hk1 r hr).trans (h0_keep r hr)
  have ⟨hr2, hb2, heq2, hk2, hm2, _⟩ := execOpsPure_csubStepL 2 .x7 s1
    (by decide) (by decide) ((h1_keep .x11 (by decide)).trans ha1)
    ((h1_keep .x12 (by decide)).trans ha2) hb1
  have h2_keep : RegsFrame [.x13, .x14, .x15, .x27] s2 fs := fun r hr =>
    (hk2 r hr).trans (h1_keep r hr)
  have ⟨hr3, hb3, heq3, hk3, hm3, _⟩ := execOpsPure_csubStepL 3 .x8 s2
    (by decide) (by decide) ((h2_keep .x11 (by decide)).trans ha1)
    ((h2_keep .x12 (by decide)).trans ha2) hb2
  have h3_keep : RegsFrame [.x13, .x14, .x15, .x27] s3 fs := fun r hr =>
    (hk3 r hr).trans (h2_keep r hr)
  have ⟨hr4, hb4, heq4, hk4, hm4, _⟩ :=
    execOpsPure_csubStepZ 4 .x9 s3 (by decide) (by decide) ((h3_keep .x11 (by decide)).trans ha1)
  have h4_keep : RegsFrame [.x13, .x14, .x15, .x27] s4 fs := fun r hr =>
    (hk4 r hr).trans (h3_keep r hr)
  have ⟨hr5, hb5, heq5, hk5, hm5, _⟩ := execOpsPure_csubStepZ 5 .x3 s4
    (by decide) (by decide) ((h4_keep .x11 (by decide)).trans ha1)
  have h5_keep : RegsFrame [.x13, .x14, .x15, .x27] s5 fs := fun r hr =>
    (hk5 r hr).trans (h4_keep r hr)
  have ⟨hr6, hb6, heq6, hk6, hm6, _⟩ := execOpsPure_csubStepZ 6 .x4 s5
    (by decide) (by decide) ((h5_keep .x11 (by decide)).trans ha1)
  have h6_keep : RegsFrame [.x13, .x14, .x15, .x27] s6 fs := fun r hr =>
    (hk6 r hr).trans (h5_keep r hr)
  have ⟨hr7, hb7, heq7, _, hm7, _⟩ := execOpsPure_csubStepL 7 .x26 s6
    (by decide) (by decide) ((h6_keep .x11 (by decide)).trans ha1)
    ((h6_keep .x12 (by decide)).trans ha2) hb6
  change ((s1.mem (a10 (1012 + 1))).toNat + _) + _ = _ + (s1.getR .x27).toNat * 2 ^ 32 at heq1
  change ((s2.mem (a10 (1012 + 2))).toNat + _) + _ = _ + (s2.getR .x27).toNat * 2 ^ 32 at heq2
  change ((s3.mem (a10 (1012 + 3))).toNat + _) + _ = _ + (s3.getR .x27).toNat * 2 ^ 32 at heq3
  change (s4.mem (a10 (1012 + 4))).toNat + (s3.getR .x27).toNat =
    _ + (s4.getR .x27).toNat * 2 ^ 32 at heq4
  change (s5.mem (a10 (1012 + 5))).toNat + (s4.getR .x27).toNat =
    _ + (s5.getR .x27).toNat * 2 ^ 32 at heq5
  change (s6.mem (a10 (1012 + 6))).toNat + (s5.getR .x27).toNat =
    _ + (s6.getR .x27).toNat * 2 ^ 32 at heq6
  change ((s7.mem (a10 (1012 + 7))).toNat + _) + _ = _ + (s7.getR .x27).toNat * 2 ^ 32 at heq7
  have hfold : s7 = execOpsPure csubLDiffOps fs := by
    simp only [s7, s6, s5, s4, s3, s2, s1, s0, csubLDiffOps, execOpsPure_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h0R, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, hb7, ?_,
    hfold.symm ▸ hrf_all, hfold.symm ▸ hf_all, fun a ha => ?_⟩
  · have hdiffMem : ∀ k : Nat, k < 8 →
        s7.mem (a10 (1012 + k)) =
          match k with
          | 0 => s0.mem (a10 (1012 + 0))
          | 1 => s1.mem (a10 (1012 + 1))
          | 2 => s2.mem (a10 (1012 + 2))
          | 3 => s3.mem (a10 (1012 + 3))
          | 4 => s4.mem (a10 (1012 + 4))
          | 5 => s5.mem (a10 (1012 + 5))
          | 6 => s6.mem (a10 (1012 + 6))
          | _ => s7.mem (a10 (1012 + 7)) := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide),
          hm3 _ (by decide), hm2 _ (by decide), hm1 _ (by decide)]
        rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide),
          hm3 _ (by decide), hm2 _ (by decide)]
        rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide),
          hm3 _ (by decide)]
        rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide)]
        rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide)]
        rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide)]
        rfl
      · rw [hm7 _ (by decide)]
        rfl
      · rfl
    have hs0_L : ∀ i, i < 8 → s0.mem (a10 (937 + i)) = scalarSConstLWords.getD i 0#32 := by
      intro i hi
      rw [h0_mem_ne _ (bv10_ne (by omega) (by decide) (by omega))]
      exact hL i hi
    have h1_L : s1.mem (a10 (937 + 2)) = scalarSConstLWords.getD 2 0#32 := by
      rw [hm1 _ (by decide)]
      exact hs0_L 2 (by decide)
    have h2_L : s2.mem (a10 (937 + 3)) = scalarSConstLWords.getD 3 0#32 := by
      rw [hm2 _ (by decide), hm1 _ (by decide)]
      exact hs0_L 3 (by decide)
    have h6_L : s6.mem (a10 (937 + 7)) = scalarSConstLWords.getD 7 0#32 := by
      rw [hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide), hm3 _ (by decide),
        hm2 _ (by decide), hm1 _ (by decide)]
      exact hs0_L 7 (by decide)
    rw [hL 0 (by decide)] at h0_eq
    rw [hs0_L 1 (by decide), h0_keep .x6 (by decide)] at heq1
    rw [h1_L, h1_keep .x7 (by decide)] at heq2
    rw [h2_L, h2_keep .x8 (by decide)] at heq3
    rw [h3_keep .x9 (by decide)] at heq4
    rw [h4_keep .x3 (by decide)] at heq5
    rw [h5_keep .x4 (by decide)] at heq6
    rw [h6_L, h6_keep .x26 (by decide)] at heq7
    change limbs32Val [s7.mem (a10 (1012 + 0)), s7.mem (a10 (1012 + 1)),
      s7.mem (a10 (1012 + 2)), s7.mem (a10 (1012 + 3)),
      s7.mem (a10 (1012 + 4)), s7.mem (a10 (1012 + 5)),
      s7.mem (a10 (1012 + 6)), s7.mem (a10 (1012 + 7))] + edL =
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
        fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] + (s7.getR .x27).toNat * 2 ^ 256
    rw [hdiffMem 0 (by decide), hdiffMem 1 (by decide), hdiffMem 2 (by decide),
      hdiffMem 3 (by decide), hdiffMem 4 (by decide), hdiffMem 5 (by decide),
      hdiffMem 6 (by decide), hdiffMem 7 (by decide), ← hLval]
    dsimp only [limbs32Val]
    exact (limbs8_sub_chain h0_eq heq1 heq2 heq3
      (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] using heq4)
      (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] using heq5)
      (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] using heq6) heq7)
  · have hne : ∀ k : Nat, k < 8 → a ≠ a10 (1012 + k) := fun k hk he => by
      subst he
      simp only [a10, BitVec.toNat_ofNat] at ha
      omega
    rw [hm7 a (hne 7 (by decide)), hm6 a (hne 6 (by decide)), hm5 a (hne 5 (by decide)),
      hm4 a (hne 4 (by decide)), hm3 a (hne 3 (by decide)), hm2 a (hne 2 (by decide)),
      hm1 a (hne 1 (by decide)), h0_mem_ne a (hne 0 (by decide))]

private theorem execOpsPure_cselList (pairs : List (Nat × SReg)) (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (hvalid : ∀ p ∈ pairs, p.1 < 8 ∧ p.2 ≠ .x0 ∧ p.2 ≠ .x11 ∧ p.2 ≠ .x14 ∧ p.2 ≠ .x27)
    (hnodup : (pairs.map Prod.snd).Nodup) :
    let ops := pairs.flatMap fun p => cselRegOps p.1 p.2
    let fs' := execOpsPure ops fs
    opsReady ed25519_4core_scalar_s.imageBytes ops fs ∧
    (pairs.map fun p => fs'.getR p.2) =
      (pairs.map fun p =>
        fs.getR p.2 ^^^ ((fs.mem (a10 (1012 + p.1)) ^^^ fs.getR p.2) &&& fs.getR .x27)) ∧
    (∀ r, r ∉ pairs.map Prod.snd → r ≠ .x14 → fs'.getR r = fs.getR r) ∧
    fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  induction pairs generalizing fs with
  | nil => exact ⟨trivial, rfl, fun _ _ _ => rfl, rfl, FifosEq.refl fs⟩
  | cons p rest ih =>
    rcases p with ⟨idx, reg⟩
    simp only [List.flatMap_cons, execOpsPure_append, opsReady_append]
    have hp := hvalid (idx, reg) (by simp)
    have hrestV : ∀ q ∈ rest, q.1 < 8 ∧ q.2 ≠ .x0 ∧ q.2 ≠ .x11 ∧ q.2 ≠ .x14 ∧ q.2 ≠ .x27 :=
      fun q hq => hvalid q (by simp [hq])
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotMem, hnodupR⟩ := hnodup
    have ⟨hr1, hv1, hk1, hm1, hf1⟩ :=
      execOpsPure_cselReg idx reg fs hp.1 ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ ha1
    let fs1 := execOpsPure (cselRegOps idx reg) fs
    have ⟨hrR, hmapR, hkR, hmR, hfR⟩ :=
      ih fs1 ((hk1 .x11 hp.2.2.1.symm (by decide)).trans ha1) hrestV hnodupR
    refine ⟨⟨hr1, hrR⟩, ?_, fun r hr h14 => ?_, hmR.trans hm1, hfR.trans hf1⟩
    · simp only [List.map_cons, List.cons.injEq]
      refine ⟨(hkR reg hnotMem hp.2.2.2.1).trans hv1, ?_⟩
      rw [hmapR]
      refine List.map_congr_left fun q hq => ?_
      have hne : q.2 ≠ reg := fun he => hnotMem (he ▸ List.mem_map_of_mem hq)
      have hqV := hrestV q hq
      rw [hk1 q.2 hne hqV.2.2.2.1, hk1 .x27 hp.2.2.2.2.symm (by decide), hm1]
    · simp only [List.map_cons, List.mem_cons, not_or] at hr
      exact (hkR r hr.2 h14).trans (hk1 r hr.1 h14)

/-- Second half of `csub_L_regs`: mask + 8 constant-time `cselReg` steps. -/
private theorem execOpsPure_csubLSel (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (hb : fs.getR .x27 = 0#32 ∨ fs.getR .x27 = 1#32) :
    let fs' := execOpsPure csubLSelOps fs
    let sin := [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]
    let diff := (List.range 8).map fun i => fs.mem (a10 (1012 + i))
    let sout := [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x8,
                 fs'.getR .x9, fs'.getR .x3, fs'.getR .x4, fs'.getR .x26]
    opsReady ed25519_4core_scalar_s.imageBytes csubLSelOps fs ∧
    sout = (if fs.getR .x27 = 0#32 then diff else sin) ∧
    fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  let pairs : List (Nat × SReg) :=
    [(0, .x5), (1, .x6), (2, .x7), (3, .x8), (4, .x9), (5, .x3), (6, .x4), (7, .x26)]
  have hOpsEq : csubLSelOps =
      [.addi .x27 .x27 (BitVec.ofInt 32 (-1))] ++ pairs.flatMap fun p => cselRegOps p.1 p.2 := by
    simp only [csubLSelOps, pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  dsimp only
  rw [hOpsEq, execOpsPure_append, opsReady_append]
  let sm := execOpsPure [.addi .x27 .x27 (BitVec.ofInt 32 (-1))] fs
  have hsm_keep : ∀ r, r ≠ .x27 → sm.getR r = fs.getR r :=
    fun r hr => getR_setR_ne _ .x27 r _ hr.symm
  have hsm_mask : sm.getR .x27 = fs.getR .x27 + BitVec.ofInt 32 (-1) :=
    getR_setR_same _ .x27 _ (by decide)
  have ⟨hrL, hmapL, hkL, hmL, hfL⟩ :=
    execOpsPure_cselList pairs sm ((hsm_keep .x11 (by decide)).trans ha1) (by decide) (by decide)
  refine ⟨⟨⟨trivial, trivial⟩, hrL⟩, ?_,
    (hkL .x1 (by simp [pairs]) (by decide)).trans (hsm_keep .x1 (by decide)),
    (hkL .x2 (by simp [pairs]) (by decide)).trans (hsm_keep .x2 (by decide)),
    (hkL .x11 (by simp [pairs]) (by decide)).trans (hsm_keep .x11 (by decide)),
    (hkL .x12 (by simp [pairs]) (by decide)).trans (hsm_keep .x12 (by decide)),
    hmL.trans (mem_setR _ _ _), hfL.trans (FifosEq.of_setR _ _ _)⟩
  change (pairs.map fun p =>
      (execOpsPure (pairs.flatMap fun p => cselRegOps p.1 p.2) sm).getR p.2) = _
  rw [hmapL]
  have hsm_mem : sm.mem = fs.mem := mem_setR _ _ _
  simp only [pairs, List.map_cons, List.map_nil, hsm_mem, hsm_mask,
    hsm_keep .x5 (by decide), hsm_keep .x6 (by decide), hsm_keep .x7 (by decide),
    hsm_keep .x8 (by decide), hsm_keep .x9 (by decide), hsm_keep .x3 (by decide),
    hsm_keep .x4 (by decide), hsm_keep .x26 (by decide)]
  rcases hb with h0 | h1
  · have hc0 : ∀ x y : BitVec 32, x ^^^ ((y ^^^ x) &&& (0#32 + BitVec.ofInt 32 (-1))) = y :=
      fun x y => by simpa using bv32_cmov_mask x y false
    simp only [h0, ↓reduceIte, hc0]
    rfl
  · have hc1 : ∀ x y : BitVec 32, x ^^^ ((y ^^^ x) &&& (1#32 + BitVec.ofInt 32 (-1))) = x := by
      intro x y
      have h := bv32_cmov_mask x y true
      simp only [↓reduceIte] at h
      exact h
    simp only [h1, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte, hc1]

/-- Exact specification of `csub_L_regs`: transforms in-register 8-word `S = (t0..x26)` into
exact `csubL (limbs32Val S)` using `a1 = 0xfd0` (tmp) and `a2 = 0xea4` (`const_L`). -/
theorem execOpsPure_csubLBody (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hL : ∀ i : Nat, i < 8 →
      fs.mem (a10 (937 + i)) = scalarSConstLWords.getD i 0#32) :
    let fs' := execOpsPure csubLBodyOps fs
    let sin := [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]
    let sout := [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x8,
                 fs'.getR .x9, fs'.getR .x3, fs'.getR .x4, fs'.getR .x26]
    opsReady ed25519_4core_scalar_s.imageBytes csubLBodyOps fs ∧
    limbs32Val sout = csubL (limbs32Val sin) ∧
    fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    MemFrameRange 1012 1020 fs' fs := by
  dsimp only [csubLBodyOps]
  simp only [execOpsPure_append, opsReady_append]
  let sd := execOpsPure csubLDiffOps fs
  let sf := execOpsPure csubLSelOps sd
  have ⟨hrD, hbD, hdiffEq, hkD, hfD, hmD⟩ := execOpsPure_csubLDiff fs ha1 ha2 hL
  change sd.getR .x27 = 0#32 ∨ sd.getR .x27 = 1#32 at hbD
  change limbs32Val ((List.range 8).map fun i => sd.mem (a10 (1012 + i))) + edL =
    limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
      fs.getR .x9, fs.getR .x3, fs.getR .x4,
      fs.getR .x26] + (sd.getR .x27).toNat * 2 ^ 256 at hdiffEq
  change RegsFrame [.x13, .x14, .x15, .x27] sd fs at hkD
  have ⟨hrS, hsout, hkS1, hkS2, hkS11, hkS12, hmS, hfS⟩ :=
    execOpsPure_csubLSel sd ((hkD .x11 (by decide)).trans ha1) hbD
  change [sf.getR .x5, sf.getR .x6, sf.getR .x7, sf.getR .x8,
    sf.getR .x9, sf.getR .x3, sf.getR .x4, sf.getR .x26] = _ at hsout
  have hf := hfS.trans hfD
  refine ⟨⟨hrD, hrS⟩, ?_,
    hkS1.trans (hkD .x1 (by decide)), hkS2.trans (hkD .x2 (by decide)),
    hkS11.trans (hkD .x11 (by decide)), hkS12.trans (hkD .x12 (by decide)),
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, fun a ha => (congrFun hmS a).trans (hmD a ha)⟩
  change limbs32Val [sf.getR .x5, sf.getR .x6, sf.getR .x7, sf.getR .x8,
    sf.getR .x9, sf.getR .x3, sf.getR .x4, sf.getR .x26] = _
  rw [hsout]
  have hsin : [sd.getR .x5, sd.getR .x6, sd.getR .x7, sd.getR .x8,
      sd.getR .x9, sd.getR .x3, sd.getR .x4, sd.getR .x26] =
      [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
       fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] := by
    simp only [hkD .x5 (by decide), hkD .x6 (by decide), hkD .x7 (by decide),
      hkD .x8 (by decide), hkD .x9 (by decide), hkD .x3 (by decide),
      hkD .x4 (by decide), hkD .x26 (by decide)]
  rw [hsin]
  rcases hbD with h0 | h1
  · simp only [h0, ↓reduceIte, BitVec.toNat_ofNat] at hdiffEq ⊢
    unfold csubL
    have hge : edL ≤ limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
        fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] := by omega
    simp only [hge, ↓reduceIte]
    omega
  · simp only [h1, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte,
      BitVec.toNat_ofNat] at hdiffEq ⊢
    have hdiffB := limbs32Val_lt ((List.range 8).map fun i => sd.mem (a10 (1012 + i)))
    simp only [List.length_map, List.length_range] at hdiffB
    unfold csubL
    simp only [show ¬(edL ≤ limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
        fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]) by omega, ↓reduceIte]

/-! ## 5. Complete Phase Op Lists, `QL_STEP`, and Single-Pass Static Certificate -/

/-- Exact 4-limb rotating window invariant for `QL_STEP` (`execOpsPure (qlStepOps j ...)`). -/
theorem execOpsPure_qlStep (j : Nat) (w0 w1 w2 w3 : SReg) (fs : FastState)
    (hj : j < 4) (hw : IsRot4 w0 w1 w2 w3) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure (qlStepOps j w0 w1 w2 w3) fs
    let y := fs.mem (a10 (1004 + j))
    let outW := fs'.mem (a10 (972 + j))
    opsReady ed25519_4core_scalar_s.imageBytes (qlStepOps j w0 w1 w2 w3) fs ∧
    outW.toNat + 2 ^ 32 * limbs32Val [fs'.getR w1, fs'.getR w2, fs'.getR w3, fs'.getR w0] =
      limbs32Val [fs.getR w0, fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * y.toNat ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a ≠ a10 (972 + j) → fs'.mem a = fs.mem a) := by
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have haddrQ : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * j)).extractLsb' 2 10 =
      a10 (1004 + j) := by rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
  have haddrP : (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).extractLsb' 2 10 =
      a10 (972 + j) := by rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
  have hokQ : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * j)).toNat < 0x1000 ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * j)).extractLsb' 0 2 = 0#2 := by
    rcases hj4 with rfl | rfl | rfl | rfl <;> decide
  have hokP : ed25519_4core_scalar_s.imageBytes ≤
        (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).toNat ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).toNat < 0x1000 ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).extractLsb' 0 2 = 0#2 := by
    rcases hj4 with rfl | rfl | rfl | rfl <;> decide
  have ⟨hr, heq, hk, hf, hm⟩ := execOpsPure_rot4_step .x2 .x2 (BitVec.ofNat 32 (192 + 4 * j))
    (BitVec.ofNat 32 (64 + 4 * j)) false w0 w1 w2 w3 fs hw (by simp)
    (hsp ▸ hokP.1) (hsp ▸ hokP.2.1) (hsp ▸ hokP.2.2) (hsp ▸ hokQ.1) (hsp ▸ hokQ.2)
  simp only [Bool.false_eq_true, ↓reduceIte] at hr heq hk hf hm
  rw [hsp, haddrQ, haddrP, Nat.zero_add] at heq
  rw [hsp, haddrP] at hm
  exact ⟨hr, heq, hk .x2 (by simp), hk .x8 (by simp), hk .x9 (by simp), hk .x3 (by simp),
    hk .x4 (by simp), hk .x12 (by simp), hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hm⟩

def initTripleOps (idx : Nat) : List FastOp :=
  [.fifoPop .x14 0, .sw .x14 .x2 (BitVec.ofNat 32 (4 * idx)),
   .fifoPop .x14 1, .sw .x14 .x2 (BitVec.ofNat 32 (160 + 4 * idx)),
   .fifoPop .x14 2, .sw .x14 .x2 (BitVec.ofNat 32 (192 + 4 * idx))]

def initPureOps : List FastOp :=
  [.addi .x2 .x2 0xfffffef0#32] ++
  initTripleOps 0 ++ initTripleOps 1 ++ initTripleOps 2 ++ initTripleOps 3 ++
  initTripleOps 4 ++ initTripleOps 5 ++ initTripleOps 6 ++ initTripleOps 7

def p1aSetOps : List FastOp :=
  [.lw .x8 .x2 160#32, .lw .x9 .x2 164#32, .lw .x3 .x2 168#32, .lw .x4 .x2 172#32,
   .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
   .add .x10 .x0 .x2, .addi .x12 .x2 192#32, .addi .x11 .x12 32#32]

def p1bSetOps : List FastOp :=
  [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32,
   .lw .x8 .x2 176#32, .lw .x9 .x2 180#32, .lw .x3 .x2 184#32, .lw .x4 .x2 188#32,
   .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
   .addi .x10 .x2 16#32, .addi .x12 .x2 192#32, .addi .x11 .x12 32#32]

def q1MemStepOps (idx : Nat) : List FastOp :=
  [.lw .x13 .x2 (BitVec.ofNat 32 (32 + 4 * idx)),
   .slli .x14 .x13 4, .or_ .x14 .x14 .x8,
   .sw .x14 .x2 (BitVec.ofNat 32 (160 + 4 * idx)), .srli .x8 .x13 28]

def q1RegStepOps (off : Nat) (reg : SReg) : List FastOp :=
  [.slli .x14 reg 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 (BitVec.ofNat 32 off), .srli .x8 reg 28]

def p2Q1Ops : List FastOp :=
  [.lw .x15 .x2 28#32, .srli .x8 .x15 28] ++
  q1MemStepOps 0 ++ q1MemStepOps 1 ++ q1MemStepOps 2 ++ q1MemStepOps 3 ++
  q1RegStepOps 176 .x5 ++ q1RegStepOps 180 .x6 ++ q1RegStepOps 184 .x7 ++
  [.slli .x14 .x26 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 188#32]

def p3SetOps : List FastOp :=
  [.addi .x10 .x2 64#32, .lui .x11 1#32, .addi .x11 .x11 0xfffffec4#32,
   .lw .x8 .x11 0#32, .lw .x9 .x11 4#32, .lw .x3 .x11 8#32, .lw .x4 .x11 12#32,
   .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
   .addi .x12 .x2 160#32, .addi .x11 .x12 32#32]

def p3StoreOps : List FastOp :=
  [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32]

def qLoStepOps (idx : Nat) : List FastOp :=
  [.lw .x13 .x2 (BitVec.ofNat 32 (80 + 4 * idx)),
   .lw .x3 .x2 (BitVec.ofNat 32 (160 + 4 * idx)),
   .slli .x15 .x3 1, .srli .x14 .x14 31, .or_ .x15 .x15 .x14,
   .sltu .x9 .x13 .x15, .sub .x13 .x13 .x15, .sltu .x13 .x13 .x5,
   .add .x5 .x9 .x13, .addi .x14 .x3 0#32]

def qLoOps : List FastOp :=
  [.lw .x13 .x2 80#32, .lw .x14 .x2 160#32, .slli .x15 .x14 1, .sltu .x5 .x13 .x15] ++
  qLoStepOps 1 ++ qLoStepOps 2 ++ qLoStepOps 3

def qHiStepOps (idx : Nat) : List FastOp :=
  [.lw .x13 .x2 (BitVec.ofNat 32 (160 + 4 * idx)),
   .lw .x3 .x2 (BitVec.ofNat 32 (96 + 4 * idx)),
   .lw .x4 .x2 (BitVec.ofNat 32 (176 + 4 * idx)),
   .srli .x14 .x14 31, .slli .x15 .x4 1, .or_ .x15 .x15 .x14,
   .add .x14 .x0 .x4, .add .x9 .x13 .x3, .sltu .x8 .x9 .x3,
   .sltu .x4 .x9 .x15, .srai .x13 .x5 31, .sub .x9 .x9 .x15,
   .add .x9 .x9 .x5, .sltu .x7 .x9 .x5, .add .x5 .x13 .x7,
   .sub .x5 .x5 .x4, .add .x5 .x5 .x8,
   .sw .x9 .x2 (BitVec.ofNat 32 (192 + 4 * idx))]

def qHi4Ops : List FastOp :=
  [.lw .x13 .x2 176#32, .srli .x15 .x14 31, .sltu .x4 .x13 .x15, .sub .x9 .x13 .x15,
   .srai .x14 .x5 31, .add .x9 .x9 .x5, .sltu .x7 .x9 .x5, .add .x5 .x14 .x7,
   .sub .x5 .x5 .x4, .sw .x9 .x2 208#32]

def qHiTailOps (idx : Nat) : List FastOp :=
  [.lw .x13 .x2 (BitVec.ofNat 32 (160 + 4 * idx)), .srai .x14 .x5 31,
   .add .x9 .x13 .x5, .sltu .x7 .x9 .x5, .add .x5 .x14 .x7,
   .sw .x9 .x2 (BitVec.ofNat 32 (192 + 4 * idx))]

def qHiOps : List FastOp :=
  [.sub .x5 .x0 .x5] ++
  qHiStepOps 0 ++ qHiStepOps 1 ++ qHiStepOps 2 ++ qHiStepOps 3 ++
  qHi4Ops ++ qHiTailOps 5 ++ qHiTailOps 6 ++ qHiTailOps 7

def p4QLSetOps : List FastOp :=
  [.lui .x12 1#32, .addi .x12 .x12 0xfffffea4#32,
   .lw .x8 .x12 0#32, .lw .x9 .x12 4#32, .lw .x3 .x12 8#32, .lw .x4 .x12 12#32,
   .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32]

def p4QLTailOps : List FastOp :=
  [.lw .x27 .x2 208#32] ++ wmac0ROps .x8 .x5 .x1 ++ [.sw .x5 .x2 80#32] ++
  wmacROps .x9 .x6 .x1 .x1 ++ wmacROps .x3 .x7 .x1 .x1 ++
  [.mul .x13 .x4 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1,
   .lw .x27 .x2 212#32] ++ wmac0ROps .x8 .x6 .x1 ++ [.sw .x6 .x2 84#32] ++
  wmacROps .x9 .x7 .x1 .x1 ++
  [.mul .x13 .x3 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1,
   .lw .x27 .x2 216#32] ++ wmac0ROps .x8 .x7 .x1 ++ [.sw .x7 .x2 88#32] ++
  [.mul .x13 .x9 .x27, .add .x26 .x26 .x13, .add .x26 .x26 .x1,
   .lw .x27 .x2 220#32, .mul .x13 .x8 .x27, .add .x26 .x26 .x13,
   .lw .x14 .x2 192#32, .slli .x14 .x14 28, .add .x26 .x26 .x14]

def p4QLOps : List FastOp :=
  p4QLSetOps ++
  qlStepOps 0 .x5 .x6 .x7 .x26 ++ qlStepOps 1 .x6 .x7 .x26 .x5 ++
  qlStepOps 2 .x7 .x26 .x5 .x6 ++ qlStepOps 3 .x26 .x5 .x6 .x7 ++
  p4QLTailOps

def subTpOps (dst : SReg) (off : Nat) : List FastOp :=
  [.lw .x13 .x2 (BitVec.ofNat 32 off), .lw .x14 .x2 (BitVec.ofNat 32 (64 + off)),
   .sltu .x15 .x13 .x14, .sub .x13 .x13 .x14, .sltu .x14 .x13 .x27,
   .sub dst .x13 .x27, .add .x27 .x15 .x14]

def p5SubOps : List FastOp :=
  [.lw .x13 .x2 0#32, .lw .x14 .x2 64#32, .sltu .x27 .x13 .x14, .sub .x5 .x13 .x14] ++
  subTpOps .x6 4 ++ subTpOps .x7 8 ++ subTpOps .x8 12 ++
  subTpOps .x9 16 ++ subTpOps .x3 20 ++ subTpOps .x4 24 ++
  [.lw .x13 .x2 28#32, .sub .x13 .x13 .x26, .sub .x26 .x13 .x27, .addi .x11 .x2 224#32]

def epiPureOps : List FastOp :=
  [.lw .x14 .x2 256#32, .sub .x13 .x13 .x14, .slli .x13 .x13 2, .srli .x13 .x13 2,
   .fifoPush 2 .x5, .fifoPush 2 .x6, .fifoPush 2 .x7, .fifoPush 2 .x8,
   .fifoPush 2 .x9, .fifoPush 2 .x3, .fifoPush 2 .x4, .fifoPush 2 .x26,
   .fifoPush 3 .x13]

/-- Kernel certificate for ALL straight-line block ranges in `ed25519_4core_scalar_s`. -/
theorem scalarS_straight_cert :
    checkStraightBlock (scalarSInitBlk.take 49) 0x140 0x1a2 = true ∧
    checkStraightBlock scalarSP1aSetBlk 0x1a8 0x1c0 = true ∧
    checkStraightBlock (scalarSP1aLoopBlk.take 140) 0x1c0 0x3f0 = true ∧
    checkStraightBlock scalarSP1bSetBlk 0x3fc 0x424 = true ∧
    checkStraightBlock (scalarSP1bLoopBlk.take 140) 0x424 0x654 = true ∧
    checkStraightBlock scalarSP2Q1Blk 0x660 0x6d4 = true ∧
    checkStraightBlock scalarSP3SetBlk 0x6d4 0x6fc = true ∧
    checkStraightBlock (scalarSP3LoopBlk.take 124) 0x6fc 0x8ec = true ∧
    checkStraightBlock scalarSP3StoreBlk 0x8f8 0x908 = true ∧
    checkStraightBlock scalarSQLoBlk 0x908 0x974 = true ∧
    checkStraightBlock scalarSQHiBlk 0x974 0xaac = true ∧
    checkStraightBlock scalarSP4QLBlk 0xaac 0xdb4 = true ∧
    checkStraightBlock scalarSP5SubBlk 0xdb4 0xe78 = true ∧
    checkStraightBlock (scalarSCsubBlk.take 78) 0x008 0x13c = true ∧
    checkStraightBlock (scalarSEpiBlk.drop 1) 0xe84 0xea0 = true := by
  decide +kernel

/-- Kernel certificate matching ALL straight-line phase op lists bit-for-bit. -/
theorem scalarS_ops_match_cert :
    stripNops ((scalarSInitBlk.take 49).map fun e => e.2.1) = initPureOps ∧
    stripNops (scalarSP1aSetBlk.map fun e => e.2.1) = p1aSetOps ∧
    stripNops (scalarSP1bSetBlk.map fun e => e.2.1) = p1bSetOps ∧
    stripNops (scalarSP2Q1Blk.map fun e => e.2.1) = p2Q1Ops ∧
    stripNops (scalarSP3SetBlk.map fun e => e.2.1) = p3SetOps ∧
    stripNops (scalarSP3StoreBlk.map fun e => e.2.1) = p3StoreOps ∧
    stripNops (scalarSQLoBlk.map fun e => e.2.1) = qLoOps ∧
    stripNops (scalarSQHiBlk.map fun e => e.2.1) = qHiOps ∧
    stripNops (scalarSP4QLBlk.map fun e => e.2.1) = p4QLOps ∧
    stripNops (scalarSP5SubBlk.map fun e => e.2.1) = p5SubOps ∧
    stripNops ((scalarSEpiBlk.drop 1).map fun e => e.2.1) = epiPureOps := by
  decide +kernel

/-- Kernel certificate for ALL control-flow & clock entries in `ed25519_4core_scalar_s`. -/
theorem scalarS_ctrl_cert :
    scalarSEntryBlk = [(0, .lui .x2 1#32, 4), (4, .jal .x0 0x13c#32, 2)] ∧
    scalarSInitBlk.drop 49 = [(418, .readClk .x10, 2), (420, .sw .x10 .x2 256#32, 4)] ∧
    scalarSP1aLoopBlk.drop 140 =
      [(1008, .addi .x10 .x10 16#32, 4), (1012, .addi .x12 .x12 16#32, 4),
       (1016, .bne .x12 .x11 0xfffffdc8#32, 4)] ∧
    scalarSP1bLoopBlk.drop 140 =
      [(1620, .addi .x10 .x10 16#32, 4), (1624, .addi .x12 .x12 16#32, 4),
       (1628, .bne .x12 .x11 0xfffffdc8#32, 4)] ∧
    scalarSP3LoopBlk.drop 124 =
      [(2284, .addi .x10 .x10 16#32, 4), (2288, .addi .x12 .x12 16#32, 4),
       (2292, .bne .x12 .x11 0xfffffe08#32, 4)] ∧
    scalarSCall1Blk = [(3704, .jal .x1 0xfffff190#32, 4)] ∧
    scalarSCall2Blk = [(3708, .jal .x1 0xfffff18c#32, 4)] ∧
    scalarSCsubBlk.drop 78 = [(316, .jalr .x0 .x1 0#32, 4)] ∧
    scalarSEpiBlk.take 1 = [(3712, .readClk .x13, 4)] := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
