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
    cases rd <;> (rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
  | fifoPush fid _ =>
    rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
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

private theorem execFastOp_eq_pure (cid : CoreId) (env : BioCoreEnv) (op : FastOp)
    (sz : Nat) (fs : FastState) (hp : op.isStraightPure = true) :
    execFastOp cid env op sz fs =
      { execOpPure op fs with pc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } := by
  cases op with
  | sw _ _ _ => rfl
  | fifoPop rd fid =>
    cases rd <;> (rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
  | fifoPush fid _ =>
    rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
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
      cases fs; dsimp only at hpc; subst hpc; rfl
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
        have hmask : ∀ x : BitVec 32, x.toNat % 2 = 0 → x &&& ~~~1#32 = x := by
          intro x hx
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases i with
          | zero =>
            have h0 : x.getLsbD 0 = false := by
              rw [BitVec.getLsbD, Nat.testBit_zero, hx]; rfl
            rw [h0]; rfl
          | succ k =>
            have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
              have hlt1 : 1 < 2 ^ (k + 1) := by
                have := Nat.one_le_two_pow (n := k)
                rw [Nat.pow_succ]; omega
              simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
              exact Nat.testBit_lt_two_pow hlt1
            simp [h1]
        exact hmask (BitVec.ofNat 32 (off + sz)) (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + sz < 2 ^ 32)]; omega)
      rw [hpcNext] at hstepEq
      have hreadyNext : opsReady stackLo (rest.map fun e => e.2.1)
          (execFastOp cid env fop sz fs) := by
        rw [hstepEq]
        have haux : ∀ (ops : List FastOp) (s : FastState) (p : BitVec 32),
            opsReady stackLo ops { s with pc := p } ↔ opsReady stackLo ops s := by
          intro ops; induction ops with
          | nil => intros; simp [opsReady]
          | cons o os iho =>
            intro s p
            simp only [opsReady, fastOpReady_pc_irrel, execOpPure_pc_irrel, iho]
        exact (haux _ _ _).mpr hready.2
      have ⟨hrRest, hexRest⟩ :=
        ih restE (execFastOp cid env fop sz fs) (off + sz) hrest
          (by simp at hlen; exact hlen) (by rw [hstepEq]) hreadyNext
      refine ⟨⟨hpc, hready.1, hrRest⟩, ?_⟩
      dsimp only [execFastBlock, List.map_cons, execOpsPure]
      rw [hexRest, hstepEq, execOpsPure_pc_irrel]; rfl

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

private theorem checkFastBlock_append_l {img : BioCryptoImage} {a b : List FastEntry}
    (h : checkFastBlock img (a ++ b) = true) :
    checkFastBlock img a = true ∧ checkFastBlock img b = true := by
  simpa [checkFastBlock, List.all_append, Bool.and_eq_true] using h

private theorem checkFastBlock_append {img : BioCryptoImage} {a b : List FastEntry}
    (ha : checkFastBlock img a = true) (hb : checkFastBlock img b = true) :
    checkFastBlock img (a ++ b) = true := by
  simpa [checkFastBlock, List.all_append, Bool.and_eq_true] using And.intro ha hb

theorem scalarSDynBlk_check_ok :
    checkFastBlock ed25519_4core_scalar_s scalarSDynBlk = true := by
  have hall := checkFastBlockTree_sound ed25519_4core_scalar_s scalarSTree scalarSTree_get
    allScalarSStatic scalarS_all_instrs_ok
  unfold allScalarSStatic at hall
  have ⟨hall, h18⟩ := checkFastBlock_append_l hall
  have ⟨hall, h17⟩ := checkFastBlock_append_l hall
  have ⟨hall, h16⟩ := checkFastBlock_append_l hall
  have ⟨hall, h15⟩ := checkFastBlock_append_l hall
  have ⟨hall, h14⟩ := checkFastBlock_append_l hall
  have ⟨hall, h13⟩ := checkFastBlock_append_l hall
  have ⟨hall, h12⟩ := checkFastBlock_append_l hall
  have ⟨hall, h11⟩ := checkFastBlock_append_l hall
  have ⟨hall, h10⟩ := checkFastBlock_append_l hall
  have ⟨hall, h9⟩ := checkFastBlock_append_l hall
  have ⟨hall, h8⟩ := checkFastBlock_append_l hall
  have ⟨hall, h7⟩ := checkFastBlock_append_l hall
  have ⟨hall, h6⟩ := checkFastBlock_append_l hall
  have ⟨hall, h5⟩ := checkFastBlock_append_l hall
  have ⟨hall, h4⟩ := checkFastBlock_append_l hall
  have ⟨hall, h3⟩ := checkFastBlock_append_l hall
  have ⟨h1, h2⟩ := checkFastBlock_append_l hall
  unfold scalarSDynBlk
  exact checkFastBlock_append (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append
    (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append
    (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append
    (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append
    (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append (checkFastBlock_append
    (checkFastBlock_append h1 h3) h4) h5) h5) h6) h7) h7) h8) h9) h10) h10) h11) h12) h13) h14)
    h15) h16) h2) h17) h2) h18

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
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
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

/-- Exact 32-bit word shift-right-by-28 / shift-left-by-4 combination (`q1 = T >> 252`). -/
theorem bv32_shl4_or_shr28 (lo hi : BitVec 32) :
    ((hi <<< 4) ||| (lo >>> 28)).toNat =
      lo.toNat / 2 ^ 28 + (hi.toNat % 2 ^ 28) * 16 := by
  have hlo := lo.isLt; have hhi := hi.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hmod : (hi.toNat * 2 ^ 4) % 2 ^ 32 = (hi.toNat % 2 ^ 28) * 2 ^ 4 := by
    have hdiv := Nat.div_add_mod hi.toNat (2 ^ 28)
    have hlt := Nat.mod_lt hi.toNat (by decide : 0 < 2 ^ 28)
    have : hi.toNat * 2 ^ 4 = (hi.toNat % 2 ^ 28) * 2 ^ 4 + (hi.toNat / 2 ^ 28) * 2 ^ 32 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, nat_mul_pow2_or_eq_add 4 (hi.toNat % 2 ^ 28) (lo.toNat / 2 ^ 28) (by omega)]
  omega

/-- Exact 32-bit word shift-left-by-1 / shift-right-by-31 combination (`q1 << 1`). -/
theorem bv32_shl1_or_shr31 (lo hi : BitVec 32) :
    ((hi <<< 1) ||| (lo >>> 31)).toNat =
      lo.toNat / 2 ^ 31 + (hi.toNat % 2 ^ 31) * 2 := by
  have hlo := lo.isLt; have hhi := hi.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hmod : (hi.toNat * 2 ^ 1) % 2 ^ 32 = (hi.toNat % 2 ^ 31) * 2 ^ 1 := by
    have hdiv := Nat.div_add_mod hi.toNat (2 ^ 31)
    have hlt := Nat.mod_lt hi.toNat (by decide : 0 < 2 ^ 31)
    have : hi.toNat * 2 ^ 1 = (hi.toNat % 2 ^ 31) * 2 ^ 1 + (hi.toNat / 2 ^ 31) * 2 ^ 32 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, nat_mul_pow2_or_eq_add 1 (hi.toNat % 2 ^ 31) (lo.toNat / 2 ^ 31) (by omega)]
  omega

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
  have ha := a.isLt; have hb := b.isLt; have hs := sub.isLt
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
  · left; exact BitVec.eq_of_toInt_eq h
  · right; left; exact BitVec.eq_of_toInt_eq h
  · right; right; left; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)
  · right; right; right; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)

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
      intro l; induction l with
      | nil => rfl
      | cons w ws ih => simp [words32ToBytes, wordToBytesLE, ih]; omega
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

/-! ### Abstract `FastState` Rewrite Toolkit (Zero `BioRegs` Unfolding!) -/

theorem getR_setR_same (fs : FastState) (r : SReg) (v : BitVec 32) (hr : r ≠ .x0) :
    (fs.setR r v).getR r = v := by
  cases r <;> first | exact absurd rfl hr | rfl

theorem getR_setR_ne (fs : FastState) (r1 r2 : SReg) (v : BitVec 32) (hne : r1 ≠ r2) :
    (fs.setR r1 v).getR r2 = fs.getR r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem mem_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).mem = fs.mem := by cases r <;> rfl

theorem f0_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f0 = fs.f0 := by cases r <;> rfl

theorem f1_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f1 = fs.f1 := by cases r <;> rfl

theorem f2_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f2 = fs.f2 := by cases r <;> rfl

theorem f3_setR (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).f3 = fs.f3 := by cases r <;> rfl

theorem getR_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) (r : SReg) :
    (fs.writeMem a v).getR r = fs.getR r := by cases r <;> rfl

theorem mem_writeMem_same (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).mem a = v := by
  simp [FastState.writeMem]

theorem mem_writeMem_ne (fs : FastState) (a a' : BitVec 10) (v : BitVec 32) (h : a' ≠ a) :
    (fs.writeMem a v).mem a' = fs.mem a' := by
  simp [FastState.writeMem, h]

theorem f0_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f0 = fs.f0 := rfl
theorem f1_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f1 = fs.f1 := rfl
theorem f2_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f2 = fs.f2 := rfl
theorem f3_writeMem (fs : FastState) (a : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).f3 = fs.f3 := rfl

theorem getR_setFifo (fs : FastState) (fid : Fin 4) (f : BioFifo) (r : SReg) :
    (fs.setFifo fid f).getR r = fs.getR r := by
  cases r <;> (rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)

theorem mem_setFifo (fs : FastState) (fid : Fin 4) (f : BioFifo) :
    (fs.setFifo fid f).mem = fs.mem := by
  rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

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
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [wmac0ROps, execOpsPure, execOpPure, opsReady, fastOpReady]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [getR_setR_same _ _ _ hw0, getR_setR_same _ _ _ hc0,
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
  · intro r hrw hrc hr13 hr14 hr15
    simp only [getR_setR_ne _ _ _ _ hrc.symm, getR_setR_ne _ _ _ _ hr15.symm,
      getR_setR_ne _ _ _ _ hrw.symm, getR_setR_ne _ _ _ _ hr14.symm,
      getR_setR_ne _ _ _ _ hr13.symm]
  all_goals simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]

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
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [wmacROps, execOpsPure, execOpPure, opsReady, fastOpReady]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [getR_setR_same _ _ _ hw0, getR_setR_same _ _ _ hc0,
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
  · intro r hrw hrc hr13 hr14 hr15
    simp only [getR_setR_ne _ _ _ _ hrc.symm, getR_setR_ne _ _ _ _ hr15.symm,
      getR_setR_ne _ _ _ _ hrw.symm, getR_setR_ne _ _ _ _ hr14.symm,
      getR_setR_ne _ _ _ _ hr13.symm]
  all_goals simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]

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

private theorem limbs4_mul_expand (a0 a1 a2 a3 y : Nat) :
    (a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * 0)))) * y =
      a0 * y + 2 ^ 32 * (a1 * y + 2 ^ 32 * (a2 * y + 2 ^ 32 * (a3 * y))) := by
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]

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
  have ⟨d01, d02, d03, d12, d13, d23, hall⟩ := isRot4_disj hw
  have hd : ∀ w, (w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3) →
      ∀ r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x27],
      w ≠ r := fun w hwm r hr => hall w (by rcases hwm with rfl | rfl | rfl | rfl <;> simp) r hr
  dsimp only [p2StepOps]
  simp only [execOpsPure_append, opsReady_append]
  let fs0 := execOpsPure [.lw .x27 .x12 j, .lw .x1 .x10 j] fs
  let fs1 := execOpsPure (wmacROps .x8 w0 .x1 .x1) fs0
  let fs2 := execOpsPure [.sw w0 .x10 j] fs1
  let fs3 := execOpsPure (wmacROps .x9 w1 .x1 .x1) fs2
  let fs4 := execOpsPure (wmacROps .x3 w2 .x1 .x1) fs3
  let fs5 := execOpsPure (wmacROps .x4 w3 .x1 w0) fs4
  have hfs0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x27 .x12 j, .lw .x1 .x10 j] fs := by
    simp only [opsReady, fastOpReady, execOpPure, getR_setR_ne _ .x27 .x10 _ (by decide)]
    exact ⟨⟨hhi2, hal2⟩, ⟨hhi0, hal0⟩, trivial⟩
  have h0_mem : fs0.mem = fs.mem := by simp [fs0, execOpsPure, execOpPure, mem_setR]
  have h0_27 : fs0.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) := by
    simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x1 .x27 _ (by decide),
      getR_setR_same _ .x27 _ (by decide)]
  have h0_1 : fs0.getR .x1 = fs.mem ((fs.getR .x10 + j).extractLsb' 2 10) := by
    simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x27 .x10 _ (by decide),
      getR_setR_same _ .x1 _ (by decide), mem_setR]
  have h0_keep : ∀ r : SReg, r ≠ .x27 → r ≠ .x1 → fs0.getR r = fs.getR r := by
    intro r h27 h1
    simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x1 r _ h1.symm,
      getR_setR_ne _ .x27 r _ h27.symm]
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x8 w0 .x1 .x1 fs0
    (hd w0 (.inl rfl) .x0 (by simp)) (by decide) (hd w0 (.inl rfl) .x1 (by simp))
    (hd w0 (.inl rfl) .x1 (by simp)) (hd w0 (.inl rfl) .x13 (by simp))
    (hd w0 (.inl rfl) .x14 (by simp)) (hd w0 (.inl rfl) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_x10 : fs1.getR .x10 = fs.getR .x10 :=
    (hk1 .x10 (hd w0 (.inl rfl) .x10 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans
      (h0_keep .x10 (by decide) (by decide))
  have hfs2R : opsReady ed25519_4core_scalar_s.imageBytes [.sw w0 .x10 j] fs1 := by
    simp only [opsReady, fastOpReady, h1_x10]
    exact ⟨⟨hlo, hhi0, hal0⟩, trivial⟩
  have h2_getR : ∀ r, fs2.getR r = fs1.getR r := fun r => getR_writeMem _ _ _ r
  have h2_mem_same : fs2.mem ((fs.getR .x10 + j).extractLsb' 2 10) = fs1.getR w0 := by
    change (fs1.writeMem ((fs1.getR .x10 + j).extractLsb' 2 10) (fs1.getR w0)).mem _ = _
    rw [h1_x10, mem_writeMem_same]
  have h2_mem_ne : ∀ a, a ≠ (fs.getR .x10 + j).extractLsb' 2 10 → fs2.mem a = fs.mem a := by
    intro a ha
    change (fs1.writeMem ((fs1.getR .x10 + j).extractLsb' 2 10) (fs1.getR w0)).mem a = _
    rw [h1_x10, mem_writeMem_ne _ _ _ _ ha, hm1, h0_mem]
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x9 w1 .x1 .x1 fs2
    (hd w1 (.inr (.inl rfl)) .x0 (by simp)) (by decide) (hd w1 (.inr (.inl rfl)) .x1 (by simp))
    (hd w1 (.inr (.inl rfl)) .x1 (by simp)) (hd w1 (.inr (.inl rfl)) .x13 (by simp))
    (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x3 w2 .x1 .x1 fs3
    (hd w2 (.inr (.inr (.inl rfl))) .x0 (by simp)) (by decide)
    (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp)) (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
    (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp)) (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
    (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr5, heq5, hk5, hm5, hf50, hf51, hf52, hf53⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x4 w3 .x1 w0 fs4
    (hd w3 (.inr (.inr (.inr rfl))) .x0 (by simp)) (hd w0 (.inl rfl) .x0 (by simp))
    d03.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
    (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp)) (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
    (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))
    (by decide) (by decide) (by decide)
    (hd w0 (.inl rfl) .x13 (by simp)) (hd w0 (.inl rfl) .x14 (by simp))
    (hd w0 (.inl rfl) .x15 (by simp)) (by decide)
  have hkeepAll : ∀ r ∈ [SReg.x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12],
      fs5.getR r = fs.getR r := by
    intro r hr
    have hrIn : r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12,
        .x13, .x14, .x15, .x27] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hr0 : r ≠ w0 := (hd w0 (.inl rfl) r hrIn).symm
    have hr1' : r ≠ w1 := (hd w1 (.inr (.inl rfl)) r hrIn).symm
    have hr2' : r ≠ w2 := (hd w2 (.inr (.inr (.inl rfl))) r hrIn).symm
    have hr3' : r ≠ w3 := (hd w3 (.inr (.inr (.inr rfl))) r hrIn).symm
    have hro : r ≠ .x1 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x27 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    calc fs5.getR r = fs4.getR r := hk5 r hr3' hr0 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs3.getR r := hk4 r hr2' hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs2.getR r := hk3 r hr1' hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs1.getR r := h2_getR r
      _ = fs0.getR r := hk1 r hr0 hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs.getR r := h0_keep r hro.2.2.2.2 hro.1
  have h0_f0 : fs0.f0 = fs.f0 := by dsimp only [fs0, execOpsPure, execOpPure]; rw [f0_setR, f0_setR]
  have h0_f1 : fs0.f1 = fs.f1 := by dsimp only [fs0, execOpsPure, execOpPure]; rw [f1_setR, f1_setR]
  have h0_f2 : fs0.f2 = fs.f2 := by dsimp only [fs0, execOpsPure, execOpPure]; rw [f2_setR, f2_setR]
  have h0_f3 : fs0.f3 = fs.f3 := by dsimp only [fs0, execOpsPure, execOpPure]; rw [f3_setR, f3_setR]
  have h2_f0 : fs2.f0 = fs1.f0 := f0_writeMem _ _ _
  have h2_f1 : fs2.f1 = fs1.f1 := f1_writeMem _ _ _
  have h2_f2 : fs2.f2 = fs1.f2 := f2_writeMem _ _ _
  have h2_f3 : fs2.f3 = fs1.f3 := f3_writeMem _ _ _
  have hf5_eq : fs5.f0 = fs.f0 ∧ fs5.f1 = fs.f1 ∧ fs5.f2 = fs.f2 ∧ fs5.f3 = fs.f3 :=
    ⟨hf50.trans (hf40.trans (hf30.trans (h2_f0.trans (hf10.trans h0_f0)))),
     hf51.trans (hf41.trans (hf31.trans (h2_f1.trans (hf11.trans h0_f1)))),
     hf52.trans (hf42.trans (hf32.trans (h2_f2.trans (hf12.trans h0_f2)))),
     hf53.trans (hf43.trans (hf33.trans (h2_f3.trans (hf13.trans h0_f3))))⟩
  refine ⟨⟨⟨⟨⟨⟨hfs0R, hr1⟩, hfs2R⟩, hr3⟩, hr4⟩, hr5⟩, ?_,
    hkeepAll .x2 (by simp), hkeepAll .x8 (by simp), hkeepAll .x9 (by simp),
    hkeepAll .x3 (by simp), hkeepAll .x4 (by simp), hkeepAll .x10 (by simp),
    hkeepAll .x11 (by simp), hkeepAll .x12 (by simp),
    hf5_eq.1, hf5_eq.2.1, hf5_eq.2.2.1, hf5_eq.2.2.2,
    fun a ha => by rw [hm5, hm4, hm3]; exact h2_mem_ne a ha⟩
  -- Assemble the 4-limb MAC equation
  have hmemOut : fs5.mem ((fs.getR .x10 + j).extractLsb' 2 10) = fs1.getR w0 := by
    rw [hm5, hm4, hm3, h2_mem_same]
  have h5_w1 : fs5.getR w1 = fs3.getR w1 :=
    (hk5 w1 d13 d01.symm (hd w1 (.inr (.inl rfl)) .x13 (by simp))
      (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp))).trans
    (hk4 w1 d12 (hd w1 (.inr (.inl rfl)) .x1 (by simp)) (hd w1 (.inr (.inl rfl)) .x13 (by simp))
      (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp)))
  have h5_w2 : fs5.getR w2 = fs4.getR w2 :=
    hk5 w2 d23 d02.symm (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))
  have h0_w0 : fs0.getR w0 = fs.getR w0 :=
    h0_keep w0 (hd w0 (.inl rfl) .x27 (by simp)) (hd w0 (.inl rfl) .x1 (by simp))
  have h0_x8 : fs0.getR .x8 = fs.getR .x8 := h0_keep .x8 (by decide) (by decide)
  have h2_w1 : fs2.getR w1 = fs.getR w1 :=
    (h2_getR w1).trans ((hk1 w1 d01.symm (hd w1 (.inr (.inl rfl)) .x1 (by simp))
      (hd w1 (.inr (.inl rfl)) .x13 (by simp)) (hd w1 (.inr (.inl rfl)) .x14 (by simp))
      (hd w1 (.inr (.inl rfl)) .x15 (by simp))).trans
      (h0_keep w1 (hd w1 (.inr (.inl rfl)) .x27 (by simp)) (hd w1 (.inr (.inl rfl)) .x1 (by simp))))
  have h2_x9 : fs2.getR .x9 = fs.getR .x9 :=
    (h2_getR .x9).trans ((hk1 .x9 (hd w0 (.inl rfl) .x9 (by simp)).symm (by decide)
      (by decide) (by decide) (by decide)).trans (h0_keep .x9 (by decide) (by decide)))
  have h2_27 : fs2.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) :=
    (h2_getR .x27).trans ((hk1 .x27 (hd w0 (.inl rfl) .x27 (by simp)).symm (by decide)
      (by decide) (by decide) (by decide)).trans h0_27)
  have h2_1 : fs2.getR .x1 = fs1.getR .x1 := h2_getR .x1
  have h3_w2 : fs3.getR w2 = fs.getR w2 :=
    (hk3 w2 d12.symm (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))).trans
    ((h2_getR w2).trans ((hk1 w2 d02.symm (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))).trans
      (h0_keep w2 (hd w2 (.inr (.inr (.inl rfl))) .x27 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp)))))
  have h3_x3 : fs3.getR .x3 = fs.getR .x3 :=
    (hk3 .x3 (hd w1 (.inr (.inl rfl)) .x3 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans ((h2_getR .x3).trans ((hk1 .x3 (hd w0 (.inl rfl) .x3 (by simp)).symm
      (by decide) (by decide) (by decide) (by decide)).trans (h0_keep .x3 (by decide) (by decide))))
  have h3_27 : fs3.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) :=
    (hk3 .x27 (hd w1 (.inr (.inl rfl)) .x27 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans h2_27
  have h4_w3 : fs4.getR w3 = fs.getR w3 :=
    (hk4 w3 d23.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
    ((hk3 w3 d13.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
    ((h2_getR w3).trans ((hk1 w3 d03.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
      (h0_keep w3 (hd w3 (.inr (.inr (.inr rfl))) .x27 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))))))
  have h4_x4 : fs4.getR .x4 = fs.getR .x4 :=
    (hk4 .x4 (hd w2 (.inr (.inr (.inl rfl))) .x4 (by simp)).symm (by decide) (by decide)
      (by decide) (by decide)).trans ((hk3 .x4 (hd w1 (.inr (.inl rfl)) .x4 (by simp)).symm
      (by decide) (by decide) (by decide) (by decide)).trans ((h2_getR .x4).trans
      ((hk1 .x4 (hd w0 (.inl rfl) .x4 (by simp)).symm (by decide) (by decide) (by decide)
        (by decide)).trans (h0_keep .x4 (by decide) (by decide)))))
  have h4_27 : fs4.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) :=
    (hk4 .x27 (hd w2 (.inr (.inr (.inl rfl))) .x27 (by simp)).symm (by decide) (by decide)
      (by decide) (by decide)).trans h3_27
  change (fs1.getR w0).toNat + 2 ^ 32 * (fs1.getR .x1).toNat = _ at heq1
  change (fs3.getR w1).toNat + 2 ^ 32 * (fs3.getR .x1).toNat = _ at heq3
  change (fs4.getR w2).toNat + 2 ^ 32 * (fs4.getR .x1).toNat = _ at heq4
  change (fs5.getR w3).toNat + 2 ^ 32 * (fs5.getR w0).toNat = _ at heq5
  rw [h0_w0, h0_x8, h0_27, h0_1] at heq1
  rw [h2_w1, h2_x9, h2_27, h2_1] at heq3
  rw [h3_w2, h3_x3, h3_27] at heq4
  rw [h4_w3, h4_x4, h4_27] at heq5
  change (fs5.mem ((fs.getR .x10 + j).extractLsb' 2 10)).toNat +
    2 ^ 32 * limbs32Val [fs5.getR w1, fs5.getR w2, fs5.getR w3, fs5.getR w0] = _
  rw [hmemOut, h5_w1, h5_w2]
  dsimp only [limbs32Val]
  rw [limbs4_mul_expand]
  generalize (fs.getR .x8).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p0 at heq1 ⊢
  generalize (fs.getR .x9).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p1 at heq3 ⊢
  generalize (fs.getR .x3).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p2 at heq4 ⊢
  generalize (fs.getR .x4).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p3 at heq5 ⊢
  omega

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
  have ⟨d01, d02, d03, d12, d13, d23, hall⟩ := isRot4_disj hw
  have hd : ∀ w, (w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3) →
      ∀ r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x27],
      w ≠ r := fun w hwm r hr => hall w (by rcases hwm with rfl | rfl | rfl | rfl <;> simp) r hr
  dsimp only [p1StepOps]
  simp only [execOpsPure_append, opsReady_append]
  let fs0 := execOpsPure [.lw .x27 .x12 j] fs
  let fs1 := execOpsPure (wmac0ROps .x8 w0 .x1) fs0
  let fs2 := execOpsPure [.sw w0 .x10 j] fs1
  let fs3 := execOpsPure (wmacROps .x9 w1 .x1 .x1) fs2
  let fs4 := execOpsPure (wmacROps .x3 w2 .x1 .x1) fs3
  let fs5 := execOpsPure (wmacROps .x4 w3 .x1 w0) fs4
  have hfs0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x27 .x12 j] fs :=
    ⟨⟨hhi2, hal2⟩, trivial⟩
  have h0_mem : fs0.mem = fs.mem := by simp [fs0, execOpsPure, execOpPure, mem_setR]
  have h0_27 : fs0.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) := by
    simp [fs0, execOpsPure, execOpPure, getR_setR_same _ .x27 _ (by decide)]
  have h0_keep : ∀ r : SReg, r ≠ .x27 → fs0.getR r = fs.getR r := by
    intro r h27; simp [fs0, execOpsPure, execOpPure, getR_setR_ne _ .x27 r _ h27.symm]
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ := execOpsPure_wmac0R
    ed25519_4core_scalar_s.imageBytes .x8 w0 .x1 fs0
    (hd w0 (.inl rfl) .x0 (by simp)) (by decide) (hd w0 (.inl rfl) .x1 (by simp))
    (hd w0 (.inl rfl) .x13 (by simp)) (hd w0 (.inl rfl) .x14 (by simp))
    (hd w0 (.inl rfl) .x15 (by simp)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_x10 : fs1.getR .x10 = fs.getR .x10 :=
    (hk1 .x10 (hd w0 (.inl rfl) .x10 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans
      (h0_keep .x10 (by decide))
  have hfs2R : opsReady ed25519_4core_scalar_s.imageBytes [.sw w0 .x10 j] fs1 := by
    simp only [opsReady, fastOpReady, h1_x10]; exact ⟨⟨hlo, hhi0, hal0⟩, trivial⟩
  have h2_getR : ∀ r, fs2.getR r = fs1.getR r := fun r => getR_writeMem _ _ _ r
  have h2_mem_same : fs2.mem ((fs.getR .x10 + j).extractLsb' 2 10) = fs1.getR w0 := by
    change (fs1.writeMem ((fs1.getR .x10 + j).extractLsb' 2 10) (fs1.getR w0)).mem _ = _
    rw [h1_x10, mem_writeMem_same]
  have h2_mem_ne : ∀ a, a ≠ (fs.getR .x10 + j).extractLsb' 2 10 → fs2.mem a = fs.mem a := by
    intro a ha
    change (fs1.writeMem ((fs1.getR .x10 + j).extractLsb' 2 10) (fs1.getR w0)).mem a = _
    rw [h1_x10, mem_writeMem_ne _ _ _ _ ha, hm1, h0_mem]
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x9 w1 .x1 .x1 fs2
    (hd w1 (.inr (.inl rfl)) .x0 (by simp)) (by decide) (hd w1 (.inr (.inl rfl)) .x1 (by simp))
    (hd w1 (.inr (.inl rfl)) .x1 (by simp)) (hd w1 (.inr (.inl rfl)) .x13 (by simp))
    (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x3 w2 .x1 .x1 fs3
    (hd w2 (.inr (.inr (.inl rfl))) .x0 (by simp)) (by decide)
    (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp)) (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
    (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp)) (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
    (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr5, heq5, hk5, hm5, hf50, hf51, hf52, hf53⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x4 w3 .x1 w0 fs4
    (hd w3 (.inr (.inr (.inr rfl))) .x0 (by simp)) (hd w0 (.inl rfl) .x0 (by simp))
    d03.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
    (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp)) (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
    (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))
    (by decide) (by decide) (by decide)
    (hd w0 (.inl rfl) .x13 (by simp)) (hd w0 (.inl rfl) .x14 (by simp))
    (hd w0 (.inl rfl) .x15 (by simp)) (by decide)
  have hkeepAll : ∀ r ∈ [SReg.x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12],
      fs5.getR r = fs.getR r := by
    intro r hr
    have hrIn : r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12,
        .x13, .x14, .x15, .x27] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hr0 : r ≠ w0 := (hd w0 (.inl rfl) r hrIn).symm
    have hr1' : r ≠ w1 := (hd w1 (.inr (.inl rfl)) r hrIn).symm
    have hr2' : r ≠ w2 := (hd w2 (.inr (.inr (.inl rfl))) r hrIn).symm
    have hr3' : r ≠ w3 := (hd w3 (.inr (.inr (.inr rfl))) r hrIn).symm
    have hro : r ≠ .x1 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x27 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    calc fs5.getR r = fs4.getR r := hk5 r hr3' hr0 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs3.getR r := hk4 r hr2' hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs2.getR r := hk3 r hr1' hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs1.getR r := h2_getR r
      _ = fs0.getR r := hk1 r hr0 hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs.getR r := h0_keep r hro.2.2.2.2
  have h0_f0 : fs0.f0 = fs.f0 := f0_setR _ _ _
  have h0_f1 : fs0.f1 = fs.f1 := f1_setR _ _ _
  have h0_f2 : fs0.f2 = fs.f2 := f2_setR _ _ _
  have h0_f3 : fs0.f3 = fs.f3 := f3_setR _ _ _
  have h2_f0 : fs2.f0 = fs1.f0 := f0_writeMem _ _ _
  have h2_f1 : fs2.f1 = fs1.f1 := f1_writeMem _ _ _
  have h2_f2 : fs2.f2 = fs1.f2 := f2_writeMem _ _ _
  have h2_f3 : fs2.f3 = fs1.f3 := f3_writeMem _ _ _
  have hf5_eq : fs5.f0 = fs.f0 ∧ fs5.f1 = fs.f1 ∧ fs5.f2 = fs.f2 ∧ fs5.f3 = fs.f3 :=
    ⟨hf50.trans (hf40.trans (hf30.trans (h2_f0.trans (hf10.trans h0_f0)))),
     hf51.trans (hf41.trans (hf31.trans (h2_f1.trans (hf11.trans h0_f1)))),
     hf52.trans (hf42.trans (hf32.trans (h2_f2.trans (hf12.trans h0_f2)))),
     hf53.trans (hf43.trans (hf33.trans (h2_f3.trans (hf13.trans h0_f3))))⟩
  refine ⟨⟨⟨⟨⟨⟨hfs0R, hr1⟩, hfs2R⟩, hr3⟩, hr4⟩, hr5⟩, ?_,
    hkeepAll .x2 (by simp), hkeepAll .x8 (by simp), hkeepAll .x9 (by simp),
    hkeepAll .x3 (by simp), hkeepAll .x4 (by simp), hkeepAll .x10 (by simp),
    hkeepAll .x11 (by simp), hkeepAll .x12 (by simp),
    hf5_eq.1, hf5_eq.2.1, hf5_eq.2.2.1, hf5_eq.2.2.2,
    fun a ha => by rw [hm5, hm4, hm3]; exact h2_mem_ne a ha⟩
  have hmemOut : fs5.mem ((fs.getR .x10 + j).extractLsb' 2 10) = fs1.getR w0 := by
    rw [hm5, hm4, hm3, h2_mem_same]
  have h5_w1 : fs5.getR w1 = fs3.getR w1 :=
    (hk5 w1 d13 d01.symm (hd w1 (.inr (.inl rfl)) .x13 (by simp))
      (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp))).trans
    (hk4 w1 d12 (hd w1 (.inr (.inl rfl)) .x1 (by simp)) (hd w1 (.inr (.inl rfl)) .x13 (by simp))
      (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp)))
  have h5_w2 : fs5.getR w2 = fs4.getR w2 :=
    hk5 w2 d23 d02.symm (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))
  have h0_w0 : fs0.getR w0 = fs.getR w0 := h0_keep w0 (hd w0 (.inl rfl) .x27 (by simp))
  have h0_x8 : fs0.getR .x8 = fs.getR .x8 := h0_keep .x8 (by decide)
  have h2_w1 : fs2.getR w1 = fs.getR w1 :=
    (h2_getR w1).trans ((hk1 w1 d01.symm (hd w1 (.inr (.inl rfl)) .x1 (by simp))
      (hd w1 (.inr (.inl rfl)) .x13 (by simp)) (hd w1 (.inr (.inl rfl)) .x14 (by simp))
      (hd w1 (.inr (.inl rfl)) .x15 (by simp))).trans
      (h0_keep w1 (hd w1 (.inr (.inl rfl)) .x27 (by simp))))
  have h2_x9 : fs2.getR .x9 = fs.getR .x9 :=
    (h2_getR .x9).trans ((hk1 .x9 (hd w0 (.inl rfl) .x9 (by simp)).symm (by decide)
      (by decide) (by decide) (by decide)).trans (h0_keep .x9 (by decide)))
  have h2_27 : fs2.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) :=
    (h2_getR .x27).trans ((hk1 .x27 (hd w0 (.inl rfl) .x27 (by simp)).symm (by decide)
      (by decide) (by decide) (by decide)).trans h0_27)
  have h2_1 : fs2.getR .x1 = fs1.getR .x1 := h2_getR .x1
  have h3_w2 : fs3.getR w2 = fs.getR w2 :=
    (hk3 w2 d12.symm (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))).trans
    ((h2_getR w2).trans ((hk1 w2 d02.symm (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))).trans
      (h0_keep w2 (hd w2 (.inr (.inr (.inl rfl))) .x27 (by simp)))))
  have h3_x3 : fs3.getR .x3 = fs.getR .x3 :=
    (hk3 .x3 (hd w1 (.inr (.inl rfl)) .x3 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans ((h2_getR .x3).trans ((hk1 .x3 (hd w0 (.inl rfl) .x3 (by simp)).symm
      (by decide) (by decide) (by decide) (by decide)).trans (h0_keep .x3 (by decide))))
  have h3_27 : fs3.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) :=
    (hk3 .x27 (hd w1 (.inr (.inl rfl)) .x27 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans h2_27
  have h4_w3 : fs4.getR w3 = fs.getR w3 :=
    (hk4 w3 d23.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
    ((hk3 w3 d13.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
    ((h2_getR w3).trans ((hk1 w3 d03.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
      (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
      (h0_keep w3 (hd w3 (.inr (.inr (.inr rfl))) .x27 (by simp))))))
  have h4_x4 : fs4.getR .x4 = fs.getR .x4 :=
    (hk4 .x4 (hd w2 (.inr (.inr (.inl rfl))) .x4 (by simp)).symm (by decide) (by decide)
      (by decide) (by decide)).trans ((hk3 .x4 (hd w1 (.inr (.inl rfl)) .x4 (by simp)).symm
      (by decide) (by decide) (by decide) (by decide)).trans ((h2_getR .x4).trans
      ((hk1 .x4 (hd w0 (.inl rfl) .x4 (by simp)).symm (by decide) (by decide) (by decide)
        (by decide)).trans (h0_keep .x4 (by decide)))))
  have h4_27 : fs4.getR .x27 = fs.mem ((fs.getR .x12 + j).extractLsb' 2 10) :=
    (hk4 .x27 (hd w2 (.inr (.inr (.inl rfl))) .x27 (by simp)).symm (by decide) (by decide)
      (by decide) (by decide)).trans h3_27
  change (fs1.getR w0).toNat + 2 ^ 32 * (fs1.getR .x1).toNat = _ at heq1
  change (fs3.getR w1).toNat + 2 ^ 32 * (fs3.getR .x1).toNat = _ at heq3
  change (fs4.getR w2).toNat + 2 ^ 32 * (fs4.getR .x1).toNat = _ at heq4
  change (fs5.getR w3).toNat + 2 ^ 32 * (fs5.getR w0).toNat = _ at heq5
  rw [h0_w0, h0_x8, h0_27] at heq1
  rw [h2_w1, h2_x9, h2_27, h2_1] at heq3
  rw [h3_w2, h3_x3, h3_27] at heq4
  rw [h4_w3, h4_x4, h4_27] at heq5
  change (fs5.mem ((fs.getR .x10 + j).extractLsb' 2 10)).toNat +
    2 ^ 32 * limbs32Val [fs5.getR w1, fs5.getR w2, fs5.getR w3, fs5.getR w0] = _
  rw [hmemOut, h5_w1, h5_w2]
  dsimp only [limbs32Val]
  rw [limbs4_mul_expand]
  generalize (fs.getR .x8).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p0 at heq1 ⊢
  generalize (fs.getR .x9).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p1 at heq3 ⊢
  generalize (fs.getR .x3).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p2 at heq4 ⊢
  generalize (fs.getR .x4).toNat * (fs.mem ((fs.getR .x12 + j).extractLsb' 2 10)).toNat =
    p3 at heq5 ⊢
  omega

/-- Exact 7-op `CSUB_STEP_L` macro lemma (abstract over `FastState`, 0 `BioRegs` unfold!). -/
private theorem execOpsPure_csubStepL (idx : Nat) (sreg : SReg) (fs : FastState)
    (hidx : idx < 8) (hsr : sreg ≠ .x13 ∧ sreg ≠ .x14 ∧ sreg ≠ .x15 ∧ sreg ≠ .x27)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hb : fs.getR .x27 = 0#32 ∨ fs.getR .x27 = 1#32) :
    let fs' := execOpsPure (csubStepLOps idx sreg) fs
    let y := fs.mem (BitVec.ofNat 10 (937 + idx))
    let d := fs'.mem (BitVec.ofNat 10 (1012 + idx))
    opsReady ed25519_4core_scalar_s.imageBytes (csubStepLOps idx sreg) fs ∧
    (fs'.getR .x27 = 0#32 ∨ fs'.getR .x27 = 1#32) ∧
    d.toNat + y.toNat + (fs.getR .x27).toNat =
      (fs.getR sreg).toNat + (fs'.getR .x27).toNat * 2 ^ 32 ∧
    (∀ r : SReg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → fs'.getR r = fs.getR r) ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (1012 + idx) → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have haddrL : (0x00000ea4#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 =
      BitVec.ofNat 10 (937 + idx) := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have haddrT : (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 =
      BitVec.ofNat 10 (1012 + idx) := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hokL : (0x00000ea4#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 ∧
      (0x00000ea4#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 0 2 = 0#2 := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hokT : ed25519_4core_scalar_s.imageBytes ≤
        (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).toNat ∧
      (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 ∧
      (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 0 2 = 0#2 := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  dsimp only [csubStepLOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_writeMem, getR_setR_same _ .x13 _ (by decide),
    getR_setR_same _ .x14 _ (by decide), getR_setR_same _ .x15 _ (by decide),
    getR_setR_same _ .x27 _ (by decide),
    getR_setR_ne _ .x13 .x14 _ (by decide),
    getR_setR_ne _ .x13 .x27 _ (by decide), getR_setR_ne _ .x14 .x13 _ (by decide),
    getR_setR_ne _ .x14 .x15 _ (by decide), getR_setR_ne _ .x14 .x27 _ (by decide),
    getR_setR_ne _ .x15 .x13 _ (by decide), getR_setR_ne _ .x15 .x14 _ (by decide),
    getR_setR_ne _ .x15 .x27 _ (by decide),
    getR_setR_ne _ .x27 .x15 _ (by decide),
    getR_setR_ne _ .x14 .x11 _ (by decide), getR_setR_ne _ .x13 .x11 _ (by decide),
    getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
    getR_setR_ne _ .x14 sreg _ hsr.2.1.symm, getR_setR_ne _ .x13 sreg _ hsr.1.symm,
    ha1, ha2, haddrL, haddrT, mem_writeMem_same,
    f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨⟨hokL, trivial, trivial, trivial, trivial, trivial, hokT, trivial⟩, ?_, ?_, ?_, ?_,
    trivial, trivial, trivial, trivial⟩
  · have h1 := bv32_sub_borrow (fs.getR sreg) (fs.mem (BitVec.ofNat 10 (937 + idx)))
    have h2 := bv32_sub_borrow (fs.getR sreg - fs.mem (BitVec.ofNat 10 (937 + idx))) (fs.getR .x27)
    have hx := (fs.getR sreg).isLt
    have hy := (fs.mem (BitVec.ofNat 10 (937 + idx))).isLt
    rcases hb with hb0 | hb1
    · rw [hb0] at h2 ⊢
      by_cases c1 : fs.getR sreg < fs.mem (BitVec.ofNat 10 (937 + idx)) <;>
        by_cases c2 : fs.getR sreg - fs.mem (BitVec.ofNat 10 (937 + idx)) < 0#32
      all_goals
        simp only [c1, c2, ↓reduceIte] at h1 h2 ⊢
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
        first | left; rfl | right; rfl | omega
    · rw [hb1] at h2 ⊢
      by_cases c1 : fs.getR sreg < fs.mem (BitVec.ofNat 10 (937 + idx)) <;>
        by_cases c2 : fs.getR sreg - fs.mem (BitVec.ofNat 10 (937 + idx)) < 1#32
      all_goals
        simp only [c1, c2, ↓reduceIte] at h1 h2 ⊢
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
        first | left; rfl | right; rfl | omega
  · have h1 := bv32_sub_borrow (fs.getR sreg) (fs.mem (BitVec.ofNat 10 (937 + idx)))
    have h2 := bv32_sub_borrow (fs.getR sreg - fs.mem (BitVec.ofNat 10 (937 + idx))) (fs.getR .x27)
    have hx := (fs.getR sreg).isLt
    have hy := (fs.mem (BitVec.ofNat 10 (937 + idx))).isLt
    rcases hb with hb0 | hb1
    · rw [hb0] at h2 ⊢
      by_cases c1 : fs.getR sreg < fs.mem (BitVec.ofNat 10 (937 + idx)) <;>
        by_cases c2 : fs.getR sreg - fs.mem (BitVec.ofNat 10 (937 + idx)) < 0#32
      all_goals
        simp only [c1, c2, ↓reduceIte, BitVec.toNat_ofNat,
          show (0#32 + 0#32 : BitVec 32).toNat = 0 from rfl,
          show (0#32 + 1#32 : BitVec 32).toNat = 1 from rfl,
          show (1#32 + 0#32 : BitVec 32).toNat = 1 from rfl,
          show (1#32 + 1#32 : BitVec 32).toNat = 2 from rfl] at h1 h2 ⊢
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
        omega
    · rw [hb1] at h2 ⊢
      by_cases c1 : fs.getR sreg < fs.mem (BitVec.ofNat 10 (937 + idx)) <;>
        by_cases c2 : fs.getR sreg - fs.mem (BitVec.ofNat 10 (937 + idx)) < 1#32
      all_goals
        simp only [c1, c2, ↓reduceIte, BitVec.toNat_ofNat,
          show (0#32 + 0#32 : BitVec 32).toNat = 0 from rfl,
          show (0#32 + 1#32 : BitVec 32).toNat = 1 from rfl,
          show (1#32 + 0#32 : BitVec 32).toNat = 1 from rfl,
          show (1#32 + 1#32 : BitVec 32).toNat = 2 from rfl] at h1 h2 ⊢
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
        omega
  · intro r h13 h14 h15 h27
    simp only [getR_setR_ne _ .x27 r _ h27.symm, getR_setR_ne _ .x15 r _ h15.symm,
      getR_setR_ne _ .x14 r _ h14.symm, getR_setR_ne _ .x13 r _ h13.symm]
  · intro a ha
    rw [mem_writeMem_ne _ _ _ _ ha]; simp only [mem_setR]

/-- Exact 4-op `CSUB_STEP_Z` macro lemma (abstract over `FastState`). -/
private theorem execOpsPure_csubStepZ (idx : Nat) (sreg : SReg) (fs : FastState)
    (hidx : idx < 8) (hsr : sreg ≠ .x14 ∧ sreg ≠ .x15 ∧ sreg ≠ .x27)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) :
    let fs' := execOpsPure (csubStepZOps idx sreg) fs
    let d := fs'.mem (BitVec.ofNat 10 (1012 + idx))
    opsReady ed25519_4core_scalar_s.imageBytes (csubStepZOps idx sreg) fs ∧
    (fs'.getR .x27 = 0#32 ∨ fs'.getR .x27 = 1#32) ∧
    d.toNat + (fs.getR .x27).toNat = (fs.getR sreg).toNat + (fs'.getR .x27).toNat * 2 ^ 32 ∧
    (∀ r : SReg, r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → fs'.getR r = fs.getR r) ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (1012 + idx) → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have haddrT : (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 =
      BitVec.ofNat 10 (1012 + idx) := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hokT : ed25519_4core_scalar_s.imageBytes ≤
        (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).toNat ∧
      (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 ∧
      (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 0 2 = 0#2 := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  dsimp only [csubStepZOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_writeMem, getR_setR_same _ .x14 _ (by decide),
    getR_setR_same _ .x15 _ (by decide), getR_setR_same _ .x27 _ (by decide),
    getR_setR_ne _ .x14 .x27 _ (by decide), getR_setR_ne _ .x15 .x14 _ (by decide),
    getR_setR_ne _ .x27 .x15 _ (by decide), getR_setR_ne _ .x14 .x11 _ (by decide),
    getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
    getR_setR_ne _ .x14 sreg _ hsr.1.symm, ha1, haddrT, BitVec.add_zero,
    mem_writeMem_same,
    f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem, f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨⟨trivial, trivial, trivial, hokT, trivial⟩, ?_, ?_, ?_, ?_,
    trivial, trivial, trivial, trivial⟩
  · split <;> simp
  · have h := bv32_sub_borrow (fs.getR sreg) (fs.getR .x27)
    by_cases c : fs.getR sreg < fs.getR .x27
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
  · intro r h14 h15 h27
    simp only [getR_setR_ne _ .x27 r _ h27.symm, getR_setR_ne _ .x15 r _ h15.symm,
      getR_setR_ne _ .x14 r _ h14.symm]
  · intro a ha
    rw [mem_writeMem_ne _ _ _ _ ha]; simp only [mem_setR]

/-- Exact 4-op `CSEL_REG` macro lemma (abstract over `FastState`). -/
private theorem execOpsPure_cselReg (idx : Nat) (sreg : SReg) (fs : FastState)
    (hidx : idx < 8) (hsr : sreg ≠ .x0 ∧ sreg ≠ .x14 ∧ sreg ≠ .x27)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) :
    let fs' := execOpsPure (cselRegOps idx sreg) fs
    opsReady ed25519_4core_scalar_s.imageBytes (cselRegOps idx sreg) fs ∧
    fs'.getR sreg =
      fs.getR sreg ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + idx)) ^^^ fs.getR sreg) &&& fs.getR .x27) ∧
    (∀ r : SReg, r ≠ sreg → r ≠ .x14 → fs'.getR r = fs.getR r) ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have haddrT : (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 =
      BitVec.ofNat 10 (1012 + idx) := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hokT : (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 ∧
      (0x00000fd0#32 + BitVec.ofNat 32 (4 * idx)).extractLsb' 0 2 = 0#2 := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  dsimp only [cselRegOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_same _ sreg _ hsr.1, getR_setR_same _ .x14 _ (by decide),
    getR_setR_ne _ .x14 sreg _ hsr.2.1.symm, getR_setR_ne _ .x14 .x27 _ (by decide),
    ha1, haddrT, mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨⟨hokT, trivial, trivial, trivial, trivial⟩, trivial, ?_,
    trivial, trivial, trivial, trivial, trivial⟩
  intro r hrs h14
  simp only [getR_setR_ne _ sreg r _ hrs.symm, getR_setR_ne _ .x14 r _ h14.symm]

private theorem limbs_sub_step {B d y x bi bo dr yr xr br : Nat}
    (h : d + y + bi = x + bo * B) (hr : dr + yr + bo = xr + br) :
    (d + B * dr) + (y + B * yr) + bi = (x + B * xr) + B * br := by
  have h1 := congrArg (B * ·) hr
  simp only [Nat.mul_add] at h1
  rw [Nat.mul_comm bo B] at h
  omega

private theorem limbs8_sub_chain {B : Nat}
    {x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 d0 d1 d2 d3 d4 d5 d6 d7 b0 b1 b2 b3 b4 b5 b6 b7
      : Nat}
    (h0 : d0 + y0 = x0 + b0 * B)
    (h1 : d1 + y1 + b0 = x1 + b1 * B)
    (h2 : d2 + y2 + b1 = x2 + b2 * B)
    (h3 : d3 + y3 + b2 = x3 + b3 * B)
    (h4 : d4 + y4 + b3 = x4 + b4 * B)
    (h5 : d5 + y5 + b4 = x5 + b5 * B)
    (h6 : d6 + y6 + b5 = x6 + b6 * B)
    (h7 : d7 + y7 + b6 = x7 + b7 * B) :
    (d0 + B * (d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * (d7 + B * 0)))))))) +
    (y0 + B * (y1 + B * (y2 + B * (y3 + B * (y4 + B * (y5 + B * (y6 + B * (y7 + B * 0)))))))) =
    (x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * (x7 + B * 0)))))))) +
    b7 * B ^ 8 := by
  have s7 : (d7 + B * 0) + (y7 + B * 0) + b6 = (x7 + B * 0) + B * b7 := by
    simp only [Nat.mul_zero, Nat.add_zero]; rw [Nat.mul_comm B b7]; exact h7
  have s6 := limbs_sub_step h6 s7
  have s5 := limbs_sub_step h5 s6
  have s4 := limbs_sub_step h4 s5
  have s3 := limbs_sub_step h3 s4
  have s2 := limbs_sub_step h2 s3
  have s1 := limbs_sub_step h1 s2
  have h0' : d0 + y0 + 0 = x0 + b0 * B := by rw [Nat.add_zero]; exact h0
  have s0 := limbs_sub_step h0' s1
  simp only [Nat.add_zero] at s0
  rw [s0]
  have hp : B * (B * (B * (B * (B * (B * (B * (B * b7))))))) = b7 * B ^ 8 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  rw [hp]

/-- First half of `csub_L_regs`: computes `diff = sin - edL` into `tmp[0..7]` with final borrow in
`x27`. -/
private theorem execOpsPure_csubLDiff (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hL : ∀ i : Nat, i < 8 →
      fs.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32) :
    let fs' := execOpsPure csubLDiffOps fs
    let sin := [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]
    let diff := (List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (1012 + i))
    opsReady ed25519_4core_scalar_s.imageBytes csubLDiffOps fs ∧
    (fs'.getR .x27 = 0#32 ∨ fs'.getR .x27 = 1#32) ∧
    limbs32Val diff + edL = limbs32Val sin + (fs'.getR .x27).toNat * 2 ^ 256 ∧
    (∀ r : SReg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → fs'.getR r = fs.getR r) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < 1012 ∨ 1020 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hLval : limbs32Val [scalarSConstLWords.getD 0 0#32, scalarSConstLWords.getD 1 0#32,
      scalarSConstLWords.getD 2 0#32, scalarSConstLWords.getD 3 0#32,
      0#32, 0#32, 0#32, scalarSConstLWords.getD 7 0#32] = edL := by decide +kernel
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
  have h0_keep : ∀ r, r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → s0.getR r = fs.getR r := by
    intro r h14 h15 h27
    dsimp only [s0, execOpsPure, execOpPure]
    rw [getR_writeMem, getR_setR_ne _ .x15 r _ h15.symm, getR_setR_ne _ .x27 r _ h27.symm,
      getR_setR_ne _ .x14 r _ h14.symm]
  have h0_b : s0.getR .x27 = 0#32 ∨ s0.getR .x27 = 1#32 := by
    dsimp only [s0, execOpsPure, execOpPure]
    rw [getR_writeMem, getR_setR_ne _ .x15 .x27 _ (by decide), getR_setR_same _ .x27 _ (by decide)]
    split <;> simp
  have h0_mem_same : s0.mem (BitVec.ofNat 10 (1012 + 0)) =
      fs.getR .x5 - fs.mem (BitVec.ofNat 10 (937 + 0)) := by
    simp only [s0, execOpsPure, execOpPure,
      getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
      getR_setR_ne _ .x14 .x11 _ (by decide), getR_setR_same _ .x15 _ (by decide),
      getR_setR_ne _ .x27 .x5 _ (by decide), getR_setR_ne _ .x14 .x5 _ (by decide),
      getR_setR_ne _ .x27 .x14 _ (by decide), getR_setR_same _ .x14 _ (by decide),
      ha1, ha2, show (0x00000fd0#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (1012 + 0) from rfl,
      show (0x00000ea4#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (937 + 0) from rfl,
      mem_writeMem_same]
  have h0_mem_ne : ∀ a, a ≠ BitVec.ofNat 10 (1012 + 0) → s0.mem a = fs.mem a := by
    intro a ha
    simp only [s0, execOpsPure, execOpPure,
      getR_setR_ne _ .x15 .x11 _ (by decide), getR_setR_ne _ .x27 .x11 _ (by decide),
      getR_setR_ne _ .x14 .x11 _ (by decide), ha1,
      show (0x00000fd0#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (1012 + 0) from rfl,
      mem_writeMem_ne _ _ _ _ ha, mem_setR]
  have h0_eq : (s0.mem (BitVec.ofNat 10 (1012 + 0))).toNat +
      (fs.mem (BitVec.ofNat 10 (937 + 0))).toNat =
      (fs.getR .x5).toNat + (s0.getR .x27).toNat * 2 ^ 32 := by
    rw [h0_mem_same]
    have hs0_27 : s0.getR .x27 =
        if fs.getR .x5 < fs.mem (BitVec.ofNat 10 (937 + 0)) then 1#32 else 0#32 := by
      simp only [s0, execOpsPure, execOpPure, getR_writeMem,
        getR_setR_ne _ .x15 .x27 _ (by decide), getR_setR_same _ .x27 _ (by decide),
        getR_setR_ne _ .x14 .x5 _ (by decide), getR_setR_same _ .x14 _ (by decide), ha2,
        show (0x00000ea4#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (937 + 0) from rfl]
    rw [hs0_27]
    have h := bv32_sub_borrow (fs.getR .x5) (fs.mem (BitVec.ofNat 10 (937 + 0)))
    by_cases c : fs.getR .x5 < fs.mem (BitVec.ofNat 10 (937 + 0))
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
  have h0_f : s0.f0 = fs.f0 ∧ s0.f1 = fs.f1 ∧ s0.f2 = fs.f2 ∧ s0.f3 = fs.f3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [s0, execOpsPure, execOpPure]; rw [f0_writeMem, f0_setR, f0_setR, f0_setR]
    · dsimp only [s0, execOpsPure, execOpPure]; rw [f1_writeMem, f1_setR, f1_setR, f1_setR]
    · dsimp only [s0, execOpsPure, execOpPure]; rw [f2_writeMem, f2_setR, f2_setR, f2_setR]
    · dsimp only [s0, execOpsPure, execOpPure]; rw [f3_writeMem, f3_setR, f3_setR, f3_setR]
  have ⟨hr1, hb1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ := execOpsPure_csubStepL 1 .x6 s0
    (by decide) (by decide) ((h0_keep .x11 (by decide) (by decide) (by decide)).trans ha1)
    ((h0_keep .x12 (by decide) (by decide) (by decide)).trans ha2) h0_b
  have ⟨hr2, hb2, heq2, hk2, hm2, hf20, hf21, hf22, hf23⟩ := execOpsPure_csubStepL 2 .x7 s1
    (by decide) (by decide)
    ((hk1 .x11 (by decide) (by decide) (by decide)
      (by decide)).trans ((h0_keep .x11 (by decide) (by decide) (by decide)).trans ha1))
    ((hk1 .x12 (by decide) (by decide) (by decide)
      (by decide)).trans ((h0_keep .x12 (by decide) (by decide) (by decide)).trans ha2))
    hb1
  have ⟨hr3, hb3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ := execOpsPure_csubStepL 3 .x8 s2
    (by decide) (by decide)
    ((hk2 .x11 (by decide) (by decide) (by decide)
      (by decide)).trans ((hk1 .x11 (by decide) (by decide) (by decide)
      (by decide)).trans ((h0_keep .x11 (by decide) (by decide) (by decide)).trans ha1)))
    ((hk2 .x12 (by decide) (by decide) (by decide)
      (by decide)).trans ((hk1 .x12 (by decide) (by decide) (by decide)
      (by decide)).trans ((h0_keep .x12 (by decide) (by decide) (by decide)).trans ha2)))
    hb2
  have h3_a1 : s3.getR .x11 = 0x00000fd0#32 :=
    (hk3 .x11 (by decide) (by decide) (by decide) (by decide)).trans
    ((hk2 .x11 (by decide) (by decide) (by decide) (by decide)).trans
    ((hk1 .x11 (by decide) (by decide) (by decide) (by decide)).trans
    ((h0_keep .x11 (by decide) (by decide) (by decide)).trans ha1)))
  have h3_a2 : s3.getR .x12 = 0x00000ea4#32 :=
    (hk3 .x12 (by decide) (by decide) (by decide) (by decide)).trans
    ((hk2 .x12 (by decide) (by decide) (by decide) (by decide)).trans
    ((hk1 .x12 (by decide) (by decide) (by decide) (by decide)).trans
    ((h0_keep .x12 (by decide) (by decide) (by decide)).trans ha2)))
  have ⟨hr4, hb4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ :=
    execOpsPure_csubStepZ 4 .x9 s3 (by decide) (by decide) h3_a1
  have ⟨hr5, hb5, heq5, hk5, hm5, hf50, hf51, hf52, hf53⟩ := execOpsPure_csubStepZ 5 .x3 s4
    (by decide) (by decide) ((hk4 .x11 (by decide) (by decide) (by decide)).trans h3_a1)
  have ⟨hr6, hb6, heq6, hk6, hm6, hf60, hf61, hf62, hf63⟩ := execOpsPure_csubStepZ 6 .x4 s5
    (by decide) (by decide)
    ((hk5 .x11 (by decide) (by decide)
      (by decide)).trans ((hk4 .x11 (by decide) (by decide) (by decide)).trans h3_a1))
  have h6_a1 : s6.getR .x11 = 0x00000fd0#32 :=
    (hk6 .x11 (by decide) (by decide) (by decide)).trans
    ((hk5 .x11 (by decide) (by decide) (by decide)).trans
    ((hk4 .x11 (by decide) (by decide) (by decide)).trans h3_a1))
  have h6_a2 : s6.getR .x12 = 0x00000ea4#32 :=
    (hk6 .x12 (by decide) (by decide) (by decide)).trans
    ((hk5 .x12 (by decide) (by decide) (by decide)).trans
    ((hk4 .x12 (by decide) (by decide) (by decide)).trans h3_a2))
  have ⟨hr7, hb7, heq7, hk7, hm7, hf70, hf71, hf72, hf73⟩ :=
    execOpsPure_csubStepL 7 .x26 s6 (by decide) (by decide) h6_a1 h6_a2 hb6
  change ((s1.mem (BitVec.ofNat 10 (1012 + 1))).toNat + _) + _ =
    _ + (s1.getR .x27).toNat * 2 ^ 32 at heq1
  change ((s2.mem (BitVec.ofNat 10 (1012 + 2))).toNat + _) + _ =
    _ + (s2.getR .x27).toNat * 2 ^ 32 at heq2
  change ((s3.mem (BitVec.ofNat 10 (1012 + 3))).toNat + _) + _ =
    _ + (s3.getR .x27).toNat * 2 ^ 32 at heq3
  change (s4.mem (BitVec.ofNat 10 (1012 + 4))).toNat + (s3.getR .x27).toNat =
    _ + (s4.getR .x27).toNat * 2 ^ 32 at heq4
  change (s5.mem (BitVec.ofNat 10 (1012 + 5))).toNat + (s4.getR .x27).toNat =
    _ + (s5.getR .x27).toNat * 2 ^ 32 at heq5
  change (s6.mem (BitVec.ofNat 10 (1012 + 6))).toNat + (s5.getR .x27).toNat =
    _ + (s6.getR .x27).toNat * 2 ^ 32 at heq6
  change ((s7.mem (BitVec.ofNat 10 (1012 + 7))).toNat + _) + _ =
    _ + (s7.getR .x27).toNat * 2 ^ 32 at heq7
  have hs7_keep : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → s7.getR r = fs.getR r := by
    intro r h13 h14 h15 h27
    calc s7.getR r = s6.getR r := hk7 r h13 h14 h15 h27
      _ = s5.getR r := hk6 r h14 h15 h27
      _ = s4.getR r := hk5 r h14 h15 h27
      _ = s3.getR r := hk4 r h14 h15 h27
      _ = s2.getR r := hk3 r h13 h14 h15 h27
      _ = s1.getR r := hk2 r h13 h14 h15 h27
      _ = s0.getR r := hk1 r h13 h14 h15 h27
      _ = fs.getR r := h0_keep r h14 h15 h27
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h0R, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, hb7, ?_, hs7_keep,
    hf70.trans (hf60.trans (hf50.trans (hf40.trans (hf30.trans (hf20.trans (hf10.trans h0_f.1)))))),
    hf71.trans
      (hf61.trans (hf51.trans (hf41.trans (hf31.trans (hf21.trans (hf11.trans h0_f.2.1)))))),
    hf72.trans
      (hf62.trans (hf52.trans (hf42.trans (hf32.trans (hf22.trans (hf12.trans h0_f.2.2.1)))))),
    hf73.trans
      (hf63.trans (hf53.trans (hf43.trans (hf33.trans (hf23.trans (hf13.trans h0_f.2.2.2)))))),
    fun a ha => ?_⟩
  · have hdiffMem : ∀ k : Nat, k < 8 →
        s7.mem (BitVec.ofNat 10 (1012 + k)) =
          match k with
          | 0 => s0.mem (BitVec.ofNat 10 (1012 + 0))
          | 1 => s1.mem (BitVec.ofNat 10 (1012 + 1))
          | 2 => s2.mem (BitVec.ofNat 10 (1012 + 2))
          | 3 => s3.mem (BitVec.ofNat 10 (1012 + 3))
          | 4 => s4.mem (BitVec.ofNat 10 (1012 + 4))
          | 5 => s5.mem (BitVec.ofNat 10 (1012 + 5))
          | 6 => s6.mem (BitVec.ofNat 10 (1012 + 6))
          | _ => s7.mem (BitVec.ofNat 10 (1012 + 7)) := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide),
          hm3 _ (by decide), hm2 _ (by decide), hm1 _ (by decide)]; rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide),
          hm3 _ (by decide), hm2 _ (by decide)]; rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide),
          hm3 _ (by decide)]; rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide)]; rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide), hm5 _ (by decide)]; rfl
      · rw [hm7 _ (by decide), hm6 _ (by decide)]; rfl
      · rw [hm7 _ (by decide)]; rfl
      · rfl
    have hs0_L : ∀ i, i < 8 → s0.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32 :=
      by
      intro i hi; rw [h0_mem_ne _ (by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hL i hi
    have h1_L : s1.mem (BitVec.ofNat 10 (937 + 2)) = scalarSConstLWords.getD 2 0#32 := by
      rw [hm1 _ (by decide)]; exact hs0_L 2 (by decide)
    have h2_L : s2.mem (BitVec.ofNat 10 (937 + 3)) = scalarSConstLWords.getD 3 0#32 := by
      rw [hm2 _ (by decide), hm1 _ (by decide)]; exact hs0_L 3 (by decide)
    have h6_L : s6.mem (BitVec.ofNat 10 (937 + 7)) = scalarSConstLWords.getD 7 0#32 := by
      rw [hm6 _ (by decide), hm5 _ (by decide), hm4 _ (by decide), hm3 _ (by decide),
        hm2 _ (by decide), hm1 _ (by decide)]; exact hs0_L 7 (by decide)
    rw [hL 0 (by decide)] at h0_eq
    rw [hs0_L 1 (by decide), h0_keep .x6 (by decide) (by decide) (by decide)] at heq1
    rw [h1_L, hk1 .x7 (by decide) (by decide) (by decide) (by decide),
      h0_keep .x7 (by decide) (by decide) (by decide)] at heq2
    rw [h2_L, hk2 .x8 (by decide) (by decide) (by decide) (by decide),
      hk1 .x8 (by decide) (by decide) (by decide) (by decide),
      h0_keep .x8 (by decide) (by decide) (by decide)] at heq3
    rw [hk3 .x9 (by decide) (by decide) (by decide) (by decide),
      hk2 .x9 (by decide) (by decide) (by decide) (by decide),
      hk1 .x9 (by decide) (by decide) (by decide) (by decide),
      h0_keep .x9 (by decide) (by decide) (by decide)] at heq4
    rw [hk4 .x3 (by decide) (by decide) (by decide),
      hk3 .x3 (by decide) (by decide) (by decide) (by decide),
      hk2 .x3 (by decide) (by decide) (by decide) (by decide),
      hk1 .x3 (by decide) (by decide) (by decide) (by decide),
      h0_keep .x3 (by decide) (by decide) (by decide)] at heq5
    rw [hk5 .x4 (by decide) (by decide) (by decide),
      hk4 .x4 (by decide) (by decide) (by decide),
      hk3 .x4 (by decide) (by decide) (by decide) (by decide),
      hk2 .x4 (by decide) (by decide) (by decide) (by decide),
      hk1 .x4 (by decide) (by decide) (by decide) (by decide),
      h0_keep .x4 (by decide) (by decide) (by decide)] at heq6
    rw [h6_L, hk6 .x26 (by decide) (by decide) (by decide),
      hk5 .x26 (by decide) (by decide) (by decide),
      hk4 .x26 (by decide) (by decide) (by decide),
      hk3 .x26 (by decide) (by decide) (by decide) (by decide),
      hk2 .x26 (by decide) (by decide) (by decide) (by decide),
      hk1 .x26 (by decide) (by decide) (by decide) (by decide),
      h0_keep .x26 (by decide) (by decide) (by decide)] at heq7
    change limbs32Val [s7.mem (BitVec.ofNat 10 (1012 + 0)), s7.mem (BitVec.ofNat 10 (1012 + 1)),
      s7.mem (BitVec.ofNat 10 (1012 + 2)), s7.mem (BitVec.ofNat 10 (1012 + 3)),
      s7.mem (BitVec.ofNat 10 (1012 + 4)), s7.mem (BitVec.ofNat 10 (1012 + 5)),
      s7.mem (BitVec.ofNat 10 (1012 + 6)), s7.mem (BitVec.ofNat 10 (1012 + 7))] + edL =
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
        fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] + (s7.getR .x27).toNat * 2 ^ 256
    rw [hdiffMem 0 (by decide), hdiffMem 1 (by decide), hdiffMem 2 (by decide),
      hdiffMem 3 (by decide), hdiffMem 4 (by decide), hdiffMem 5 (by decide),
      hdiffMem 6 (by decide), hdiffMem 7 (by decide), ← hLval]
    dsimp only [limbs32Val]
    exact (limbs8_sub_chain (B := 2 ^ 32) h0_eq heq1 heq2 heq3
      (by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]; exact heq4)
      (by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]; exact heq5)
      (by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]; exact heq6) heq7)
  · have hne : ∀ k : Nat, k < 8 → a ≠ BitVec.ofNat 10 (1012 + k) := fun k hk he => by
      subst he; simp only [BitVec.toNat_ofNat] at ha; omega
    rw [hm7 a (hne 7 (by decide)), hm6 a (hne 6 (by decide)), hm5 a (hne 5 (by decide)),
      hm4 a (hne 4 (by decide)), hm3 a (hne 3 (by decide)), hm2 a (hne 2 (by decide)),
      hm1 a (hne 1 (by decide)), h0_mem_ne a (hne 0 (by decide))]

/-- Second half of `csub_L_regs`: mask + 8 constant-time `cselReg` steps. -/
private theorem execOpsPure_csubLSel (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (hb : fs.getR .x27 = 0#32 ∨ fs.getR .x27 = 1#32) :
    let fs' := execOpsPure csubLSelOps fs
    let sin := [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]
    let diff := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (1012 + i))
    let sout := [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x8,
                 fs'.getR .x9, fs'.getR .x3, fs'.getR .x4, fs'.getR .x26]
    opsReady ed25519_4core_scalar_s.imageBytes csubLSelOps fs ∧
    sout = (if fs.getR .x27 = 0#32 then diff else sin) ∧
    fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [csubLSelOps]
  simp only [execOpsPure_append, opsReady_append]
  let sm := execOpsPure [.addi .x27 .x27 (BitVec.ofInt 32 (-1))] fs
  let c0 := execOpsPure (cselRegOps 0 .x5) sm
  let c1 := execOpsPure (cselRegOps 1 .x6) c0
  let c2 := execOpsPure (cselRegOps 2 .x7) c1
  let c3 := execOpsPure (cselRegOps 3 .x8) c2
  let c4 := execOpsPure (cselRegOps 4 .x9) c3
  let c5 := execOpsPure (cselRegOps 5 .x3) c4
  let c6 := execOpsPure (cselRegOps 6 .x4) c5
  let c7 := execOpsPure (cselRegOps 7 .x26) c6
  have hsmR : opsReady ed25519_4core_scalar_s.imageBytes
    [.addi .x27 .x27 (BitVec.ofInt 32 (-1))] fs :=
    ⟨trivial, trivial⟩
  have hsm_mem : sm.mem = fs.mem := mem_setR _ _ _
  have hsm_f0 : sm.f0 = fs.f0 := f0_setR _ _ _
  have hsm_f1 : sm.f1 = fs.f1 := f1_setR _ _ _
  have hsm_f2 : sm.f2 = fs.f2 := f2_setR _ _ _
  have hsm_f3 : sm.f3 = fs.f3 := f3_setR _ _ _
  have hsm_mask : sm.getR .x27 = fs.getR .x27 + BitVec.ofInt 32 (-1) :=
    getR_setR_same _ .x27 _ (by decide)
  have hsm_keep : ∀ r, r ≠ .x27 → sm.getR r = fs.getR r :=
    fun r hr => getR_setR_ne _ .x27 r _ hr.symm
  have hsm_a1 : sm.getR .x11 = 0x00000fd0#32 := (hsm_keep .x11 (by decide)).trans ha1
  have ⟨hcr0, hcv0, hck0, hcm0, hcf00, hcf01, hcf02, hcf03⟩ :=
    execOpsPure_cselReg 0 .x5 sm (by decide) (by decide) hsm_a1
  have ⟨hcr1, hcv1, hck1, hcm1, hcf10, hcf11, hcf12, hcf13⟩ :=
    execOpsPure_cselReg 1 .x6 c0 (by decide) (by decide)
    ((hck0 .x11 (by decide) (by decide)).trans hsm_a1)
  have ⟨hcr2, hcv2, hck2, hcm2, hcf20, hcf21, hcf22, hcf23⟩ :=
    execOpsPure_cselReg 2 .x7 c1 (by decide) (by decide)
    ((hck1 .x11 (by decide) (by decide)).trans ((hck0 .x11 (by decide) (by decide)).trans hsm_a1))
  have ⟨hcr3, hcv3, hck3, hcm3, hcf30, hcf31, hcf32, hcf33⟩ :=
    execOpsPure_cselReg 3 .x8 c2 (by decide) (by decide)
    ((hck2 .x11 (by decide)
    (by decide)).trans ((hck1 .x11 (by decide)
    (by decide)).trans ((hck0 .x11 (by decide) (by decide)).trans hsm_a1)))
  have hc3_a1 : c3.getR .x11 = 0x00000fd0#32 :=
    (hck3 .x11 (by decide)
      (by decide)).trans ((hck2 .x11 (by decide)
      (by decide)).trans ((hck1 .x11 (by decide)
      (by decide)).trans ((hck0 .x11 (by decide) (by decide)).trans hsm_a1)))
  have ⟨hcr4, hcv4, hck4, hcm4, hcf40, hcf41, hcf42, hcf43⟩ :=
    execOpsPure_cselReg 4 .x9 c3 (by decide) (by decide) hc3_a1
  have ⟨hcr5, hcv5, hck5, hcm5, hcf50, hcf51, hcf52, hcf53⟩ :=
    execOpsPure_cselReg 5 .x3 c4 (by decide) (by decide)
    ((hck4 .x11 (by decide) (by decide)).trans hc3_a1)
  have ⟨hcr6, hcv6, hck6, hcm6, hcf60, hcf61, hcf62, hcf63⟩ :=
    execOpsPure_cselReg 6 .x4 c5 (by decide) (by decide)
    ((hck5 .x11 (by decide) (by decide)).trans ((hck4 .x11 (by decide) (by decide)).trans hc3_a1))
  have ⟨hcr7, hcv7, hck7, hcm7, hcf70, hcf71, hcf72, hcf73⟩ :=
    execOpsPure_cselReg 7 .x26 c6 (by decide) (by decide)
    ((hck6 .x11 (by decide)
    (by decide)).trans ((hck5 .x11 (by decide)
    (by decide)).trans ((hck4 .x11 (by decide) (by decide)).trans hc3_a1)))
  have hc7_keep : ∀ r ∈ [SReg.x1, .x2, .x11, .x12], c7.getR r = fs.getR r := by
    intro r hr
    have hd' : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x3 ∧ r ≠ .x4 ∧ r ≠ .x26 ∧
        r ≠ .x14 ∧ r ≠ .x27 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    calc c7.getR r = c6.getR r := hck7 r hd'.2.2.2.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = c5.getR r := hck6 r hd'.2.2.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = c4.getR r := hck5 r hd'.2.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = c3.getR r := hck4 r hd'.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = c2.getR r := hck3 r hd'.2.2.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = c1.getR r := hck2 r hd'.2.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = c0.getR r := hck1 r hd'.2.1 hd'.2.2.2.2.2.2.2.2.1
      _ = sm.getR r := hck0 r hd'.1 hd'.2.2.2.2.2.2.2.2.1
      _ = fs.getR r := hsm_keep r hd'.2.2.2.2.2.2.2.2.2
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsmR, hcr0⟩, hcr1⟩, hcr2⟩, hcr3⟩, hcr4⟩, hcr5⟩, hcr6⟩, hcr7⟩, ?_,
    hc7_keep .x1 (by simp), hc7_keep .x2 (by simp), hc7_keep .x11 (by simp),
      hc7_keep .x12 (by simp),
    hcm7.trans
      (hcm6.trans
      (hcm5.trans (hcm4.trans (hcm3.trans (hcm2.trans (hcm1.trans (hcm0.trans hsm_mem))))))),
    hcf70.trans
      (hcf60.trans
      (hcf50.trans (hcf40.trans (hcf30.trans (hcf20.trans (hcf10.trans (hcf00.trans hsm_f0))))))),
    hcf71.trans
      (hcf61.trans
      (hcf51.trans (hcf41.trans (hcf31.trans (hcf21.trans (hcf11.trans (hcf01.trans hsm_f1))))))),
    hcf72.trans
      (hcf62.trans
      (hcf52.trans (hcf42.trans (hcf32.trans (hcf22.trans (hcf12.trans (hcf02.trans hsm_f2))))))),
    hcf73.trans
      (hcf63.trans
      (hcf53.trans (hcf43.trans (hcf33.trans (hcf23.trans (hcf13.trans (hcf03.trans hsm_f3)))))))⟩
  have hr0 : c7.getR .x5 =
    fs.getR .x5 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 0)) ^^^ fs.getR .x5) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hck6 _ (by decide) (by decide),
      hck5 _ (by decide) (by decide),
      hck4 _ (by decide) (by decide), hck3 _ (by decide) (by decide),
        hck2 _ (by decide) (by decide),
      hck1 _ (by decide) (by decide), hcv0, hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr1 : c7.getR .x6 =
    fs.getR .x6 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 1)) ^^^ fs.getR .x6) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hck6 _ (by decide) (by decide),
      hck5 _ (by decide) (by decide),
      hck4 _ (by decide) (by decide), hck3 _ (by decide) (by decide),
        hck2 _ (by decide) (by decide),
      hcv1, hck0 _ (by decide) (by decide), hck0 .x27 (by decide) (by decide), hcm0,
      hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr2 : c7.getR .x7 =
    fs.getR .x7 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 2)) ^^^ fs.getR .x7) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hck6 _ (by decide) (by decide),
      hck5 _ (by decide) (by decide),
      hck4 _ (by decide) (by decide), hck3 _ (by decide) (by decide), hcv2,
      hck1 _ (by decide) (by decide), hck0 _ (by decide) (by decide),
      hck1 .x27 (by decide) (by decide), hck0 .x27 (by decide) (by decide), hcm1, hcm0,
      hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr3 : c7.getR .x8 =
    fs.getR .x8 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 3)) ^^^ fs.getR .x8) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hck6 _ (by decide) (by decide),
      hck5 _ (by decide) (by decide),
      hck4 _ (by decide) (by decide), hcv3, hck2 _ (by decide) (by decide),
      hck1 _ (by decide) (by decide), hck0 _ (by decide) (by decide),
      hck2 .x27 (by decide) (by decide), hck1 .x27 (by decide) (by decide),
        hck0 .x27 (by decide) (by decide),
      hcm2, hcm1, hcm0, hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr4 : c7.getR .x9 =
    fs.getR .x9 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 4)) ^^^ fs.getR .x9) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hck6 _ (by decide) (by decide),
      hck5 _ (by decide) (by decide),
      hcv4, hck3 _ (by decide) (by decide), hck2 _ (by decide) (by decide),
      hck1 _ (by decide) (by decide), hck0 _ (by decide) (by decide),
      hck3 .x27 (by decide) (by decide), hck2 .x27 (by decide) (by decide),
      hck1 .x27 (by decide) (by decide), hck0 .x27 (by decide) (by decide),
      hcm3, hcm2, hcm1, hcm0, hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr5 : c7.getR .x3 =
    fs.getR .x3 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 5)) ^^^ fs.getR .x3) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hck6 _ (by decide) (by decide), hcv5,
      hck4 _ (by decide) (by decide), hck3 _ (by decide) (by decide),
        hck2 _ (by decide) (by decide),
      hck1 _ (by decide) (by decide), hck0 _ (by decide) (by decide),
      hck4 .x27 (by decide) (by decide), hck3 .x27 (by decide) (by decide),
      hck2 .x27 (by decide) (by decide), hck1 .x27 (by decide) (by decide),
      hck0 .x27 (by decide) (by decide), hcm4, hcm3, hcm2, hcm1, hcm0,
      hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr6 : c7.getR .x4 =
    fs.getR .x4 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 6)) ^^^ fs.getR .x4) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hck7 _ (by decide) (by decide), hcv6, hck5 _ (by decide) (by decide),
      hck4 _ (by decide) (by decide), hck3 _ (by decide) (by decide),
        hck2 _ (by decide) (by decide),
      hck1 _ (by decide) (by decide), hck0 _ (by decide) (by decide),
      hck5 .x27 (by decide) (by decide), hck4 .x27 (by decide) (by decide),
      hck3 .x27 (by decide) (by decide), hck2 .x27 (by decide) (by decide),
      hck1 .x27 (by decide) (by decide), hck0 .x27 (by decide) (by decide),
      hcm5, hcm4, hcm3, hcm2, hcm1, hcm0, hsm_keep _ (by decide), hsm_mem, hsm_mask]
  have hr7 : c7.getR .x26 =
    fs.getR .x26 ^^^ ((fs.mem (BitVec.ofNat 10 (1012 + 7)) ^^^ fs.getR .x26) &&& (fs.getR .x27 +
    BitVec.ofInt 32 (-1))) := by
    rw [hcv7, hck6 _ (by decide) (by decide), hck5 _ (by decide) (by decide),
      hck4 _ (by decide) (by decide), hck3 _ (by decide) (by decide),
        hck2 _ (by decide) (by decide),
      hck1 _ (by decide) (by decide), hck0 _ (by decide) (by decide),
      hck6 .x27 (by decide) (by decide), hck5 .x27 (by decide) (by decide),
      hck4 .x27 (by decide) (by decide), hck3 .x27 (by decide) (by decide),
      hck2 .x27 (by decide) (by decide), hck1 .x27 (by decide) (by decide),
      hck0 .x27 (by decide) (by decide), hcm6, hcm5, hcm4, hcm3, hcm2, hcm1, hcm0,
      hsm_keep _ (by decide), hsm_mem, hsm_mask]
  change [c7.getR .x5, c7.getR .x6, c7.getR .x7, c7.getR .x8,
    c7.getR .x9, c7.getR .x3, c7.getR .x4, c7.getR .x26] = _
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  rcases hb with h0 | h1
  · have hc0 : ∀ x y : BitVec 32, x ^^^ ((y ^^^ x) &&& (0#32 + BitVec.ofInt 32 (-1))) = y :=
      fun x y => by simpa using bv32_cmov_mask x y false
    simp only [h0, ↓reduceIte, hc0]; rfl
  · have hc1 : ∀ x y : BitVec 32, x ^^^ ((y ^^^ x) &&& (1#32 + BitVec.ofInt 32 (-1))) = x :=
      fun x y => by have h := bv32_cmov_mask x y true; simp only [↓reduceIte] at h; exact h
    simp only [h1, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte, hc1]

/-- Exact specification of `csub_L_regs`: transforms in-register 8-word `S = (t0..x26)` into
exact `csubL (limbs32Val S)` using `a1 = 0xfd0` (tmp) and `a2 = 0xea4` (`const_L`). -/
theorem execOpsPure_csubLBody (fs : FastState)
    (ha1 : fs.getR .x11 = 0x00000fd0#32)
    (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hL : ∀ i : Nat, i < 8 →
      fs.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32) :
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
    (∀ a : BitVec 10, a.toNat < 1012 ∨ 1020 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  dsimp only [csubLBodyOps]
  simp only [execOpsPure_append, opsReady_append]
  let sd := execOpsPure csubLDiffOps fs
  let sf := execOpsPure csubLSelOps sd
  have ⟨hrD, hbD, hdiffEq, hkD, hfD0, hfD1, hfD2, hfD3, hmD⟩ := execOpsPure_csubLDiff fs ha1 ha2 hL
  change sd.getR .x27 = 0#32 ∨ sd.getR .x27 = 1#32 at hbD
  change limbs32Val ((List.range 8).map fun i => sd.mem (BitVec.ofNat 10 (1012 + i))) + edL =
    limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
      fs.getR .x9, fs.getR .x3, fs.getR .x4,
        fs.getR .x26] + (sd.getR .x27).toNat * 2 ^ 256 at hdiffEq
  change ∀ r : SReg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → sd.getR r = fs.getR r at hkD
  have hsd_a1 : sd.getR .x11 = 0x00000fd0#32 :=
    (hkD .x11 (by decide) (by decide) (by decide) (by decide)).trans ha1
  have ⟨hrS, hsout, hkS1, hkS2, hkS11, hkS12, hmS, hfS0, hfS1, hfS2, hfS3⟩ :=
    execOpsPure_csubLSel sd hsd_a1 hbD
  change [sf.getR .x5, sf.getR .x6, sf.getR .x7, sf.getR .x8,
    sf.getR .x9, sf.getR .x3, sf.getR .x4, sf.getR .x26] = _ at hsout
  refine ⟨⟨hrD, hrS⟩, ?_,
    hkS1.trans (hkD .x1 (by decide) (by decide) (by decide) (by decide)),
    hkS2.trans (hkD .x2 (by decide) (by decide) (by decide) (by decide)),
    hkS11.trans (hkD .x11 (by decide) (by decide) (by decide) (by decide)),
    hkS12.trans (hkD .x12 (by decide) (by decide) (by decide) (by decide)),
    hfS0.trans hfD0, hfS1.trans hfD1, hfS2.trans hfD2, hfS3.trans hfD3,
    fun a ha => (congrFun hmS a).trans (hmD a ha)⟩
  change limbs32Val [sf.getR .x5, sf.getR .x6, sf.getR .x7, sf.getR .x8,
    sf.getR .x9, sf.getR .x3, sf.getR .x4, sf.getR .x26] = _
  rw [hsout]
  have hsin : [sd.getR .x5, sd.getR .x6, sd.getR .x7, sd.getR .x8,
      sd.getR .x9, sd.getR .x3, sd.getR .x4, sd.getR .x26] =
      [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
       fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] := by
    simp only [hkD .x5 (by decide) (by decide) (by decide) (by decide),
      hkD .x6 (by decide) (by decide) (by decide) (by decide),
      hkD .x7 (by decide) (by decide) (by decide) (by decide),
      hkD .x8 (by decide) (by decide) (by decide) (by decide),
      hkD .x9 (by decide) (by decide) (by decide) (by decide),
      hkD .x3 (by decide) (by decide) (by decide) (by decide),
      hkD .x4 (by decide) (by decide) (by decide) (by decide),
      hkD .x26 (by decide) (by decide) (by decide) (by decide)]
  rw [hsin]
  rcases hbD with h0 | h1
  · simp only [h0, ↓reduceIte, BitVec.toNat_ofNat] at hdiffEq ⊢
    unfold csubL
    have hge : edL ≤ limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
        fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26] := by omega
    simp only [hge, ↓reduceIte]; omega
  · simp only [h1, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte,
      BitVec.toNat_ofNat] at hdiffEq ⊢
    have hdiffB := limbs32Val_lt ((List.range 8).map fun i => sd.mem (BitVec.ofNat 10 (1012 + i)))
    simp only [List.length_map, List.length_range] at hdiffB
    unfold csubL
    simp only [show ¬(edL ≤ limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
        fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]) by omega, ↓reduceIte]

/-! ## 5. Complete Phase Op Lists, `QL_STEP`, and Single-Pass Static Certificate -/

/-- Exact 4-limb rotating window invariant for `QL_STEP` (`execOpsPure (qlStepOps j ...)`). -/
theorem execOpsPure_qlStep (j : Nat) (w0 w1 w2 w3 : SReg) (fs : FastState)
    (hj : j < 4) (hw : IsRot4 w0 w1 w2 w3) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure (qlStepOps j w0 w1 w2 w3) fs
    let y := fs.mem (BitVec.ofNat 10 (1004 + j))
    let outW := fs'.mem (BitVec.ofNat 10 (972 + j))
    opsReady ed25519_4core_scalar_s.imageBytes (qlStepOps j w0 w1 w2 w3) fs ∧
    outW.toNat + 2 ^ 32 * limbs32Val [fs'.getR w1, fs'.getR w2, fs'.getR w3, fs'.getR w0] =
      limbs32Val [fs.getR w0, fs.getR w1, fs.getR w2, fs.getR w3] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * y.toNat ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (972 + j) → fs'.mem a = fs.mem a) := by
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have haddrQ : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * j)).extractLsb' 2 10 =
      BitVec.ofNat 10 (1004 + j) := by rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
  have haddrP : (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).extractLsb' 2 10 =
      BitVec.ofNat 10 (972 + j) := by rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
  have hokQ : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * j)).toNat < 0x1000 ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * j)).extractLsb' 0 2 = 0#2 := by
    rcases hj4 with rfl | rfl | rfl | rfl <;> decide
  have hokP : ed25519_4core_scalar_s.imageBytes ≤
        (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).toNat ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).toNat < 0x1000 ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (64 + 4 * j)).extractLsb' 0 2 = 0#2 := by
    rcases hj4 with rfl | rfl | rfl | rfl <;> decide
  have ⟨d01, d02, d03, d12, d13, d23, hall⟩ := isRot4_disj hw
  have hd : ∀ w, (w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3) →
      ∀ r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x27],
      w ≠ r := fun w hwm r hr => hall w (by rcases hwm with rfl | rfl | rfl | rfl <;> simp) r hr
  dsimp only [qlStepOps]
  simp only [execOpsPure_append, opsReady_append]
  let fs0 := execOpsPure [.lw .x27 .x2 (BitVec.ofNat 32 (192 + 4 * j))] fs
  let fs1 := execOpsPure (wmac0ROps .x8 w0 .x1) fs0
  let fs2 := execOpsPure [.sw w0 .x2 (BitVec.ofNat 32 (64 + 4 * j))] fs1
  let fs3 := execOpsPure (wmacROps .x9 w1 .x1 .x1) fs2
  let fs4 := execOpsPure (wmacROps .x3 w2 .x1 .x1) fs3
  let fs5 := execOpsPure (wmacROps .x4 w3 .x1 w0) fs4
  have hfs0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x27 .x2 (BitVec.ofNat 32 (192 +
    4 * j))] fs := by
    simp only [opsReady, fastOpReady, hsp]; exact ⟨hokQ, trivial⟩
  have h0_mem : fs0.mem = fs.mem := mem_setR _ _ _
  have h0_27 : fs0.getR .x27 = fs.mem (BitVec.ofNat 10 (1004 + j)) := by
    change (fs.setR .x27 (fs.mem ((fs.getR .x2 +
      BitVec.ofNat 32 (192 + 4 * j)).extractLsb' 2 10))).getR .x27 = _
    rw [getR_setR_same _ .x27 _ (by decide), hsp, haddrQ]
  have h0_keep : ∀ r : SReg, r ≠ .x27 → fs0.getR r = fs.getR r :=
    fun r h27 => getR_setR_ne _ .x27 r _ h27.symm
  have ⟨hr1, heq1, hk1, hm1, hf10, hf11, hf12, hf13⟩ := execOpsPure_wmac0R
    ed25519_4core_scalar_s.imageBytes .x8 w0 .x1 fs0
    (hd w0 (.inl rfl) .x0 (by simp)) (by decide) (hd w0 (.inl rfl) .x1 (by simp))
    (hd w0 (.inl rfl) .x13 (by simp)) (hd w0 (.inl rfl) .x14 (by simp))
    (hd w0 (.inl rfl) .x15 (by simp)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_x2 : fs1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (hd w0 (.inl rfl) .x2 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans
      ((h0_keep .x2 (by decide)).trans hsp)
  have hfs2R : opsReady ed25519_4core_scalar_s.imageBytes [.sw w0 .x2 (BitVec.ofNat 32 (64 +
    4 * j))] fs1 := by
    simp only [opsReady, fastOpReady, h1_x2]; exact ⟨hokP, trivial⟩
  have h2_getR : ∀ r, fs2.getR r = fs1.getR r := fun r => getR_writeMem _ _ _ r
  have h2_mem_same : fs2.mem (BitVec.ofNat 10 (972 + j)) = fs1.getR w0 := by
    change (fs1.writeMem ((fs1.getR .x2 +
      BitVec.ofNat 32 (64 + 4 * j)).extractLsb' 2 10) (fs1.getR w0)).mem _ = _
    rw [h1_x2, haddrP, mem_writeMem_same]
  have h2_mem_ne : ∀ a, a ≠ BitVec.ofNat 10 (972 + j) → fs2.mem a = fs.mem a := by
    intro a ha
    change (fs1.writeMem ((fs1.getR .x2 +
      BitVec.ofNat 32 (64 + 4 * j)).extractLsb' 2 10) (fs1.getR w0)).mem a = _
    rw [h1_x2, haddrP, mem_writeMem_ne _ _ _ _ ha, hm1, h0_mem]
  have ⟨hr3, heq3, hk3, hm3, hf30, hf31, hf32, hf33⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x9 w1 .x1 .x1 fs2
    (hd w1 (.inr (.inl rfl)) .x0 (by simp)) (by decide) (hd w1 (.inr (.inl rfl)) .x1 (by simp))
    (hd w1 (.inr (.inl rfl)) .x1 (by simp)) (hd w1 (.inr (.inl rfl)) .x13 (by simp))
    (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr4, heq4, hk4, hm4, hf40, hf41, hf42, hf43⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x3 w2 .x1 .x1 fs3
    (hd w2 (.inr (.inr (.inl rfl))) .x0 (by simp)) (by decide)
    (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp)) (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
    (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp)) (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
    (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hr5, heq5, hk5, hm5, hf50, hf51, hf52, hf53⟩ := execOpsPure_wmacR
    ed25519_4core_scalar_s.imageBytes .x4 w3 .x1 w0 fs4
    (hd w3 (.inr (.inr (.inr rfl))) .x0 (by simp)) (hd w0 (.inl rfl) .x0 (by simp))
    d03.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
    (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp)) (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
    (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))
    (by decide) (by decide) (by decide)
    (hd w0 (.inl rfl) .x13 (by simp)) (hd w0 (.inl rfl) .x14 (by simp))
    (hd w0 (.inl rfl) .x15 (by simp)) (by decide)
  have hkeepAll : ∀ r ∈ [SReg.x2, .x3, .x4, .x8, .x9, .x12], fs5.getR r = fs.getR r := by
    intro r hr
    have hrIn : r ∈ [SReg.x0, .x1, .x2, .x3, .x4, .x8, .x9, .x10, .x11, .x12,
        .x13, .x14, .x15, .x27] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hro : r ≠ .x1 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x27 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    calc fs5.getR r = fs4.getR r := hk5 r (hd w3 (.inr (.inr (.inr rfl))) r hrIn).symm
          (hd w0 (.inl rfl) r hrIn).symm hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs3.getR r :=
        hk4 r (hd w2 (.inr (.inr (.inl rfl))) r hrIn).symm hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs2.getR r :=
        hk3 r (hd w1 (.inr (.inl rfl)) r hrIn).symm hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs1.getR r := h2_getR r
      _ = fs0.getR r := hk1 r (hd w0 (.inl rfl) r hrIn).symm hro.1 hro.2.1 hro.2.2.1 hro.2.2.2.1
      _ = fs.getR r := h0_keep r hro.2.2.2.2
  have hf5_eq : fs5.f0 = fs.f0 ∧ fs5.f1 = fs.f1 ∧ fs5.f2 = fs.f2 ∧ fs5.f3 = fs.f3 :=
    ⟨hf50.trans (hf40.trans (hf30.trans ((f0_writeMem _ _ _).trans (hf10.trans (f0_setR _ _ _))))),
     hf51.trans (hf41.trans (hf31.trans ((f1_writeMem _ _ _).trans (hf11.trans (f1_setR _ _ _))))),
     hf52.trans (hf42.trans (hf32.trans ((f2_writeMem _ _ _).trans (hf12.trans (f2_setR _ _ _))))),
     hf53.trans (hf43.trans (hf33.trans ((f3_writeMem _ _ _).trans (hf13.trans (f3_setR _ _ _)))))⟩
  refine ⟨⟨⟨⟨⟨⟨hfs0R, hr1⟩, hfs2R⟩, hr3⟩, hr4⟩, hr5⟩, ?_,
    hkeepAll .x2 (by simp), hkeepAll .x8 (by simp), hkeepAll .x9 (by simp),
    hkeepAll .x3 (by simp), hkeepAll .x4 (by simp), hkeepAll .x12 (by simp),
    hf5_eq.1, hf5_eq.2.1, hf5_eq.2.2.1, hf5_eq.2.2.2,
    fun a ha => by rw [hm5, hm4, hm3]; exact h2_mem_ne a ha⟩
  have hmemOut : fs5.mem (BitVec.ofNat 10 (972 + j)) = fs1.getR w0 := by
    rw [hm5, hm4, hm3, h2_mem_same]
  have h5_w1 : fs5.getR w1 = fs3.getR w1 :=
    (hk5 w1 d13 d01.symm (hd w1 (.inr (.inl rfl)) .x13 (by simp))
      (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp))).trans
    (hk4 w1 d12 (hd w1 (.inr (.inl rfl)) .x1 (by simp)) (hd w1 (.inr (.inl rfl)) .x13 (by simp))
      (hd w1 (.inr (.inl rfl)) .x14 (by simp)) (hd w1 (.inr (.inl rfl)) .x15 (by simp)))
  have h5_w2 : fs5.getR w2 = fs4.getR w2 :=
    hk5 w2 d23 d02.symm (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
      (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))
  have h2_27 : fs2.getR .x27 = fs.mem (BitVec.ofNat 10 (1004 + j)) :=
    (h2_getR .x27).trans ((hk1 .x27 (hd w0 (.inl rfl) .x27 (by simp)).symm (by decide)
      (by decide) (by decide) (by decide)).trans h0_27)
  have h3_27 : fs3.getR .x27 = fs.mem (BitVec.ofNat 10 (1004 + j)) :=
    (hk3 .x27 (hd w1 (.inr (.inl rfl)) .x27 (by simp)).symm (by decide) (by decide) (by decide)
      (by decide)).trans h2_27
  have h4_27 : fs4.getR .x27 = fs.mem (BitVec.ofNat 10 (1004 + j)) :=
    (hk4 .x27 (hd w2 (.inr (.inr (.inl rfl))) .x27 (by simp)).symm (by decide) (by decide)
      (by decide) (by decide)).trans h3_27
  change (fs1.getR w0).toNat + 2 ^ 32 * (fs1.getR .x1).toNat = _ at heq1
  change (fs3.getR w1).toNat + 2 ^ 32 * (fs3.getR .x1).toNat = _ at heq3
  change (fs4.getR w2).toNat + 2 ^ 32 * (fs4.getR .x1).toNat = _ at heq4
  change (fs5.getR w3).toNat + 2 ^ 32 * (fs5.getR w0).toNat = _ at heq5
  rw [h0_keep w0 (hd w0 (.inl rfl) .x27 (by simp)), h0_keep .x8 (by decide), h0_27] at heq1
  rw [(h2_getR w1).trans ((hk1 w1 d01.symm (hd w1 (.inr (.inl rfl)) .x1 (by simp))
        (hd w1 (.inr (.inl rfl)) .x13 (by simp)) (hd w1 (.inr (.inl rfl)) .x14 (by simp))
        (hd w1 (.inr (.inl rfl)) .x15 (by simp))).trans
          (h0_keep w1 (hd w1 (.inr (.inl rfl)) .x27 (by simp)))),
      (h2_getR .x9).trans ((hk1 .x9 (hd w0 (.inl rfl) .x9 (by simp)).symm (by decide) (by decide)
        (by decide) (by decide)).trans (h0_keep .x9 (by decide))), h2_27, h2_getR .x1] at heq3
  rw [(hk3 w2 d12.symm (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
          (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))).trans
      ((h2_getR w2).trans ((hk1 w2 d02.symm (hd w2 (.inr (.inr (.inl rfl))) .x1 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x13 (by simp))
          (hd w2 (.inr (.inr (.inl rfl))) .x14 (by simp))
        (hd w2 (.inr (.inr (.inl rfl))) .x15 (by simp))).trans
        (h0_keep w2 (hd w2 (.inr (.inr (.inl rfl))) .x27 (by simp))))),
      (hk3 .x3 (hd w1 (.inr (.inl rfl)) .x3 (by simp)).symm (by decide) (by decide) (by decide)
        (by decide)).trans ((h2_getR .x3).trans ((hk1 .x3 (hd w0 (.inl rfl) .x3 (by simp)).symm
        (by decide) (by decide) (by decide) (by decide)).trans (h0_keep .x3 (by decide)))),
      h3_27] at heq4
  rw [(hk4 w3 d23.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
          (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
      ((hk3 w3 d13.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
          (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
      ((h2_getR w3).trans ((hk1 w3 d03.symm (hd w3 (.inr (.inr (.inr rfl))) .x1 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x13 (by simp))
          (hd w3 (.inr (.inr (.inr rfl))) .x14 (by simp))
        (hd w3 (.inr (.inr (.inr rfl))) .x15 (by simp))).trans
        (h0_keep w3 (hd w3 (.inr (.inr (.inr rfl))) .x27 (by simp)))))),
      (hk4 .x4 (hd w2 (.inr (.inr (.inl rfl))) .x4 (by simp)).symm (by decide) (by decide)
        (by decide) (by decide)).trans ((hk3 .x4 (hd w1 (.inr (.inl rfl)) .x4 (by simp)).symm
        (by decide) (by decide) (by decide) (by decide)).trans ((h2_getR .x4).trans
        ((hk1 .x4 (hd w0 (.inl rfl) .x4 (by simp)).symm (by decide) (by decide) (by decide)
          (by decide)).trans (h0_keep .x4 (by decide))))),
      h4_27] at heq5
  change (fs5.mem (BitVec.ofNat 10 (972 + j))).toNat +
    2 ^ 32 * limbs32Val [fs5.getR w1, fs5.getR w2, fs5.getR w3, fs5.getR w0] = _
  rw [hmemOut, h5_w1, h5_w2]
  dsimp only [limbs32Val]
  rw [limbs4_mul_expand]
  generalize (fs.getR .x8).toNat * (fs.mem (BitVec.ofNat 10 (1004 + j))).toNat = p0 at heq1 ⊢
  generalize (fs.getR .x9).toNat * (fs.mem (BitVec.ofNat 10 (1004 + j))).toNat = p1 at heq3 ⊢
  generalize (fs.getR .x3).toNat * (fs.mem (BitVec.ofNat 10 (1004 + j))).toNat = p2 at heq4 ⊢
  generalize (fs.getR .x4).toNat * (fs.mem (BitVec.ofNat 10 (1004 + j))).toNat = p3 at heq5 ⊢
  omega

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
