/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.BranchJumpRefines
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Static `qPicoRv32` `StepPrecondStream` & `0x0F0E` `ret` Refinement (`X25519_1Bio.PicoPrecond`)

Private/internal helper (imported ONLY privately by `X25519_1Bio.EndToEnd`, ZERO Kraken types
exported to `EndToEnd`):
1. Certifies by `decide +kernel` in a single O(N) structural pass over all 1,928 halfwords of
   `x25519_tput_1core_sg` that every instruction boundary satisfies `NoQuantaRdAt`,
   `bioRefinableInstr`, store non-overlap, branch-target bounds + unaligned-prefetch safety, and
   halt-trap phantom-field safety at `0x089C`.
2. Discharges `StepPrecondStream` for every valid instruction PC `≠ 0x0F0E` purely from
   `x25519Loaded sh` and `x25519Loaded (stepCore 0 c sh env).2.1`.
3. Proves direct 1-step `qPicoRv32` stream refinement at the final instruction `0x0F0E: ret`
   (`JALR .x0 .x1 0`), where real PicoRV32 hardware sets `mem_do_prefetch = 0#1` and never
   prefetches the stack word at `0x0F10`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Alu
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Fsm
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

noncomputable def checkNoQuantaWordX (m : BitVec 32) : Bool :=
  let dec := decodeStage1Eval m
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

def isStoreOp : Operation → Bool
  | .SB _ _ | .SH _ _ | .SW _ _ => true
  | _ => false

/-- O(N) bit-vector marking valid instruction-boundary halfword indices (`pc / 2`) in
`x25519Halfwords` (skips the 8-word `.inlinePool` at `0x07E4..0x0803` and upper halfwords of
32-bit instructions). -/
def mkValidPcBits : Nat → Bool → List (BitVec 16) → List Bool
  | _, _, [] => []
  | pc, true, _ :: rest => false :: mkValidPcBits (pc + 2) false rest
  | pc, false, h0 :: rest =>
    if 0x07E4 ≤ pc && pc < 0x0804 then
      false :: mkValidPcBits (pc + 2) false rest
    else if pc == 0x089C then
      true :: mkValidPcBits (pc + 2) false rest
    else
      true :: mkValidPcBits (pc + 2) (h0.extractLsb' 0 2 == 3#2) rest

def x25519ValidPcBits : List Bool :=
  mkValidPcBits 0 false x25519Halfwords

/-- Valid instruction-boundary PC predicate for `x25519_tput_1core_sg`. -/
def isX25519ValidPc (pc : BitVec 32) : Bool :=
  pc.toNat % 2 == 0 && x25519ValidPcBits.getD (pc.toNat / 2) false

/-- Collect all branch target byte PCs in `x25519Halfwords` in a single O(N) pass. -/
def collectBranchTargets : Nat → Bool → List (BitVec 16) → List Nat
  | _, _, [] => []
  | pc, true, _ :: rest => collectBranchTargets (pc + 2) false rest
  | pc, false, h0 :: rest =>
    if 0x07E4 ≤ pc && pc < 0x0804 then
      collectBranchTargets (pc + 2) false rest
    else if pc == 0x089C then
      collectBranchTargets (pc + 2) false rest
    else
      let h1 := rest.headD 0#16
      let is32 := h0.extractLsb' 0 2 == 3#2
      let restTargets := collectBranchTargets (pc + 2) is32 rest
      match bioDecode h0 (h1 ++ h0) with
      | some d =>
        match d.instr.op with
        | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
        | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
          ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat :: restTargets
        | _ => restTargets
      | none => restTargets

/-- Structural O(N) single-pass check over `x25519Halfwords` verifying EVERY real instruction
boundary (`skip = false`) satisfies `NoQuantaRdAt`, `bioRefinableInstr`, store non-overlap,
branch-target bounds, unaligned-branch prefetch safety, and halt-trap phantom-field safety at
`0x089C`. -/
noncomputable def checkStreamInstrs : Nat → Bool → List (BitVec 16) → Bool
  | _, _, [] => true
  | pc, true, _ :: rest => checkStreamInstrs (pc + 2) false rest
  | pc, false, h0 :: rest =>
    if 0x07E4 ≤ pc && pc < 0x0804 then
      (if pc == 0x07E4 then checkNoQuantaWordX (rest.headD 0#16 ++ h0) else true) &&
        checkStreamInstrs (pc + 2) false rest
    else
      let h1 := rest.headD 0#16
      let is32 := h0.extractLsb' 0 2 == 3#2
      let latched := if pc % 4 == 2 && !is32 then 0#16 ++ h0 else h1 ++ h0
      let nq := checkNoQuantaWordX latched
      if pc == 0x089C then
        let dec := decodeStage1Eval latched
        let r1 := dec.decoded_rs1
        let r2 := dec.decoded_rs2
        nq && h0 == 0#16 && (bioDecode h0 (h1 ++ h0)).isNone &&
        r1 != 20#5 && r2 != 20#5 && r1 != 30#5 && r2 != 30#5 &&
        r1 != 16#5 && r1 != 17#5 && r1 != 18#5 && r1 != 19#5 &&
        r2 != 16#5 && r2 != 17#5 && r2 != 18#5 && r2 != 19#5 &&
        checkStreamInstrs (pc + 2) false rest
      else
        match bioDecode h0 (h1 ++ h0) with
        | none => false
        | some d =>
          let nextPc := pc + d.size
          let szOk := d.size == (if is32 then 4 else 2)
          let nextOk :=
            if pc == 0x0F0E then
              d.size == 2 && decide (d.instr.op = .JALR .x0 .x1 (.int64 0))
            else if pc == 0x07E0 then
              d.size == 4
            else
              nextPc < 3856 && !(0x07E4 ≤ nextPc && nextPc < 0x0804)
          let storeOk :=
            if isStoreOp d.instr.op then
              nextPc + 4 < 3856 && bioFifoRdMask d == 0#4 && d.rd.isNone
            else true
          let brOk :=
            match d.instr.op with
            | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
            | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
              let tgt := ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat
              tgt < 3856 && !(0x07E4 ≤ tgt && tgt < 0x0804) &&
              (if tgt % 4 == 2 then
                let nh := if nextPc % 4 == 0 then
                  (if is32 then (rest.drop 2).headD 0#16 else (rest.drop 1).headD 0#16)
                else
                  (if is32 then (rest.drop 1).headD 0#16 else rest.headD 0#16)
                checkNoQuantaWordX (0#16 ++ nh)
              else true)
            | _ => true
          nq && bioRefinableInstr d && szOk && nextOk && storeOk && brOk &&
            checkStreamInstrs (pc + 2) is32 rest

theorem x25519_streamInstrs_ok :
    checkStreamInstrs 0 false x25519Halfwords = true := by
  decide +kernel

theorem x25519_branch_targets_valid :
    let bits := x25519ValidPcBits
    (collectBranchTargets 0 false x25519Halfwords).all
      (fun t => t % 2 == 0 && bits.getD (t / 2) false) = true := by
  decide +kernel

theorem x25519_07e4_noQuanta :
    checkNoQuantaWordX (x25519HwAt 1011 ++ x25519HwAt 1010) = true := by
  decide +kernel

theorem x25519_0000_noQuanta :
    checkNoQuantaWordX (x25519HwAt 1 ++ x25519HwAt 0) = true := by
  decide +kernel

private theorem mkValidPcBits_length (pc : Nat) (skip : Bool) (hws : List (BitVec 16)) :
    (mkValidPcBits pc skip hws).length = hws.length := by
  induction hws generalizing pc skip with
  | nil => rfl
  | cons h rest ih =>
    cases skip
    · simp only [mkValidPcBits]
      split
      · simp [ih]
      · split <;> simp [ih]
    · simp [mkValidPcBits, ih]

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) (i : Nat)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem headD_eq_getD0 {α : Type} (xs : List α) (d : α) :
    xs.headD d = xs.getD 0 d := by
  cases xs <;> rfl

private theorem headD_drop_eq_getD {α : Type} (xs : List α) (k : Nat) (d : α) :
    (xs.drop k).headD d = xs.getD k d := by
  induction xs generalizing k with
  | nil => simp [List.getD]
  | cons x rest ih =>
    cases k with
    | zero => rfl
    | succ m => exact ih m

/-- Local properties extracted from `checkStreamInstrs` at any valid halfword index `j`. -/
private def StreamCellProp (pc0 : Nat) (skip0 : Bool) (hws : List (BitVec 16)) (j : Nat) : Prop :=
  let pc := pc0 + 2 * j
  let h0 := hws.getD j 0#16
  let h1 := hws.getD (j + 1) 0#16
  let is32 := h0.extractLsb' 0 2 == 3#2
  let latched := if pc % 4 == 2 && !is32 then 0#16 ++ h0 else h1 ++ h0
  j < hws.length ∧
  ¬(0x07E4 ≤ pc ∧ pc < 0x0804) ∧
  checkNoQuantaWordX latched = true ∧
  (pc = 0x089C →
    h0 = 0#16 ∧ bioDecode h0 (h1 ++ h0) = none ∧
    let dec := decodeStage1Eval latched
    let r1 := dec.decoded_rs1
    let r2 := dec.decoded_rs2
    r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
    r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
    r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5) ∧
  (pc ≠ 0x089C →
    ∃ d, bioDecode h0 (h1 ++ h0) = some d ∧
      bioRefinableInstr d = true ∧
      d.size = (if is32 then 4 else 2) ∧
      (pc = 0x0F0E → d.size = 2 ∧ d.instr.op = .JALR .x0 .x1 (.int64 0)) ∧
      (pc = 0x07E0 → d.size = 4) ∧
      (pc ≠ 0x0F0E → pc ≠ 0x07E0 →
        pc + d.size < 3856 ∧
        (mkValidPcBits pc0 skip0 hws).getD (j + d.size / 2) false = true) ∧
      (isStoreOp d.instr.op = true →
        pc + d.size + 4 < 3856 ∧ bioFifoRdMask d = 0#4 ∧ d.rd = none) ∧
      (∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
        d.instr.op = k.toOp rs1 rs2 imm64 →
        let tgt := ((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat
        tgt ∈ collectBranchTargets pc0 skip0 hws ∧
        (tgt % 4 = 2 →
          let nh := if (pc + d.size) % 4 = 0 then
            hws.getD (j + d.size / 2 + 1) 0#16
          else
            hws.getD (j + d.size / 2) 0#16
          checkNoQuantaWordX (0#16 ++ nh) = true)))

private theorem streamCellProp_shift {pc0 : Nat} {skip0 skip1 : Bool}
    {h0 : BitVec 16} {rest : List (BitVec 16)} {m : Nat}
    (hbitNext : ∀ k, (mkValidPcBits pc0 skip0 (h0 :: rest)).getD (k + 1) false =
      (mkValidPcBits (pc0 + 2) skip1 rest).getD k false)
    (hbrSub : ∀ t, t ∈ collectBranchTargets (pc0 + 2) skip1 rest →
      t ∈ collectBranchTargets pc0 skip0 (h0 :: rest))
    (ih : StreamCellProp (pc0 + 2) skip1 rest m) :
    StreamCellProp pc0 skip0 (h0 :: rest) (m + 1) := by
  unfold StreamCellProp at ih ⊢
  have hpcEq : pc0 + 2 * (m + 1) = pc0 + 2 + 2 * m := by omega
  have hget : ∀ k, (h0 :: rest).getD (k + 1) 0#16 = rest.getD k 0#16 := fun _ => rfl
  refine ⟨by simp; exact ih.1, hpcEq ▸ ih.2.1, by simpa [hpcEq, hget] using ih.2.2.1,
    by simpa [hpcEq, hget] using ih.2.2.2.1, fun hne => ?_⟩
  obtain ⟨d, hdec, href, hsz, h0f, h07, hnx, hst, hbr⟩ := ih.2.2.2.2 (hpcEq ▸ hne)
  refine ⟨d, by simpa [hget] using hdec, href, by simpa [hget] using hsz,
    by simpa [hpcEq] using h0f, by simpa [hpcEq] using h07,
    fun h1 h2 => ?_, by simpa [hpcEq] using hst, fun k rs1 rs2 imm hop => ?_⟩
  · obtain ⟨hb, hbm⟩ := hnx (hpcEq ▸ h1) (hpcEq ▸ h2)
    refine ⟨by omega, ?_⟩
    rw [show m + 1 + d.size / 2 = (m + d.size / 2) + 1 by omega, hbitNext]
    exact hbm
  · obtain ⟨hm, hun⟩ := hbr k rs1 rs2 imm hop
    refine ⟨hbrSub _ (hpcEq ▸ hm), fun ht => ?_⟩
    have ha1 : m + 1 + d.size / 2 + 1 = (m + d.size / 2 + 1) + 1 := by omega
    have ha2 : m + 1 + d.size / 2 = (m + d.size / 2) + 1 := by omega
    simpa [hpcEq, ha1, ha2, hget] using hun (by simpa [hpcEq] using ht)

private theorem checkStreamInstrs_extract :
    ∀ (hws : List (BitVec 16)) (pc0 : Nat) (skip0 : Bool) (j : Nat),
      pc0 + 2 * hws.length = 3856 →
      checkStreamInstrs pc0 skip0 hws = true →
      (mkValidPcBits pc0 skip0 hws).getD j false = true →
      StreamCellProp pc0 skip0 hws j
  | [], _, _, _, _, _, hbit => by simp [mkValidPcBits, List.getD] at hbit
  | h0 :: rest, pc0, true, 0, _, _, hbit => by simp [mkValidPcBits, List.getD] at hbit
  | h0 :: rest, pc0, true, m + 1, hlen, hchk, hbit =>
    streamCellProp_shift (fun _ => rfl) (fun _ h => h)
      (checkStreamInstrs_extract rest (pc0 + 2) false m (by simp at hlen; omega) hchk
        (by simpa [mkValidPcBits, List.getD] using hbit))
  | h0 :: rest, pc0, false, j, hlen, hchk, hbit => by
    by_cases hpool : (0x07E4 ≤ pc0 && pc0 < 0x0804) = true
    · cases j with
      | zero => simp [mkValidPcBits, hpool, List.getD] at hbit
      | succ m =>
        simp only [checkStreamInstrs, hpool, ↓reduceIte, Bool.and_eq_true] at hchk
        exact streamCellProp_shift (fun _ => by simp [mkValidPcBits, hpool])
          (fun _ h => by simpa [collectBranchTargets, hpool] using h)
          (checkStreamInstrs_extract rest (pc0 + 2) false m (by simp at hlen; omega) hchk.2
            (by simpa [mkValidPcBits, hpool, List.getD] using hbit))
    · have hpoolF : (0x07E4 ≤ pc0 && pc0 < 0x0804) = false := Bool.eq_false_iff.mpr hpool
      have hnpool : ¬(0x07E4 ≤ pc0 ∧ pc0 < 0x0804) := fun ⟨h1, h2⟩ => hpool (by simp [h1, h2])
      by_cases h89c : pc0 = 0x089C
      · have h89cB : (pc0 == 0x089C) = true := beq_iff_eq.mpr h89c
        cases j with
        | zero =>
          simp only [checkStreamInstrs, hpoolF, Bool.false_eq_true, ↓reduceIte, h89cB,
            headD_eq_getD0, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
            Option.isNone_iff_eq_none, and_assoc] at hchk
          rcases hchk with ⟨hnq, hh0, hdecN, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
          unfold StreamCellProp
          simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
          refine ⟨Nat.zero_lt_succ _, hnpool, ?_, fun _ => ?_, fun hne => absurd h89c hne⟩
          · simpa only [Bool.and_eq_true, beq_iff_eq] using hnq
          · simpa only [Bool.and_eq_true, beq_iff_eq] using
              (⟨hh0, hdecN, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ : h0 = 0#16 ∧ _ ∧ _)
        | succ m =>
          simp only [checkStreamInstrs, hpoolF, Bool.false_eq_true, ↓reduceIte, h89cB,
            Bool.and_eq_true] at hchk
          exact streamCellProp_shift (fun _ => by simp [mkValidPcBits, hpoolF, h89cB])
            (fun _ h => by simpa [collectBranchTargets, hpoolF, h89cB] using h)
            (checkStreamInstrs_extract rest (pc0 + 2) false m (by simp at hlen; omega) hchk.2
              (by simpa [mkValidPcBits, hpoolF, h89cB, List.getD] using hbit))
      · have h89cF : (pc0 == 0x089C) = false := beq_false_of_ne h89c
        simp only [checkStreamInstrs, hpoolF, h89cF, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hdec : bioDecode h0 (rest.headD 0#16 ++ h0) with
        | none =>
          rw [hdec] at hchk
          cases hchk
        | some d =>
          rw [hdec] at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨hnq, href⟩, hszB⟩, hnxB⟩, hstB⟩, hbrB⟩, hrestChk⟩
          have hsz : d.size = if (h0.extractLsb' 0 2 == 3#2) then 4 else 2 := beq_iff_eq.mp hszB
          cases j with
          | zero =>
            unfold StreamCellProp
            simp only [headD_eq_getD0] at hdec hnq hsz
            simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
            refine ⟨Nat.zero_lt_succ _, hnpool,
              by simpa only [Bool.and_eq_true, beq_iff_eq] using hnq,
              fun h => absurd h h89c, fun _ => ?_⟩
            refine ⟨d, hdec, href, hsz, ?_, ?_, ?_, ?_, ?_⟩
            · intro h0f
              have h0fB : (pc0 == 0x0F0E) = true := beq_iff_eq.mpr h0f
              simp only [h0fB, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnxB
              exact hnxB
            · intro h07
              have h0fF : (pc0 == 0x0F0E) = false := beq_false_of_ne (by omega)
              have h07B : (pc0 == 0x07E0) = true := beq_iff_eq.mpr h07
              simp only [h0fF, h07B, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hnxB
              exact hnxB
            · intro h1 h2
              have h1F : (pc0 == 0x0F0E) = false := beq_false_of_ne h1
              have h2F : (pc0 == 0x07E0) = false := beq_false_of_ne h2
              simp only [h1F, h2F, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq, Bool.not_eq_true'] at hnxB
              refine ⟨hnxB.1, ?_⟩
              have hnotPoolN := hnxB.2
              cases his32 : (h0.extractLsb' 0 2 == 3#2)
              · rw [his32] at hsz
                simp only [Bool.false_eq_true, ↓reduceIte] at hsz
                rw [hsz] at hnotPoolN ⊢
                cases rest with
                | nil =>
                  simp at hlen
                  omega
                | cons _ _ =>
                  simp only [mkValidPcBits, hpoolF, h89cF, his32, Bool.false_eq_true, ↓reduceIte,
                    Nat.zero_add, List.getD_cons_succ]
                  rw [hnotPoolN]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  split <;> rfl
              · rw [his32] at hsz
                simp only [↓reduceIte] at hsz
                rw [hsz] at hnotPoolN ⊢
                rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩
                · simp at hlen
                  omega
                · simp at hlen
                  omega
                · simp only [mkValidPcBits, hpoolF, h89cF, his32, Bool.false_eq_true, ↓reduceIte,
                    Nat.zero_add, Nat.reduceDiv, List.getD_cons_succ]
                  rw [show pc0 + 2 + 2 = pc0 + 4 by omega, hnotPoolN]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  split <;> rfl
            · intro hst
              simp only [hst, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                Option.isNone_iff_eq_none] at hstB
              exact ⟨hstB.1.1, hstB.1.2, hstB.2⟩
            · intro k rs1 rs2 imm hop
              have hBrMem :
                  ((BitVec.ofNat 32 pc0 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat ∈
                    collectBranchTargets pc0 false (h0 :: rest) := by
                unfold collectBranchTargets
                simp only [hpoolF, h89cF, Bool.false_eq_true, ↓reduceIte, headD_eq_getD0, hdec]
                cases k <;> rw [hop] <;> simp [PicoBranchKind.toOp]
              refine ⟨hBrMem, fun ht => ?_⟩
              have htB :
                  (((BitVec.ofNat 32 pc0 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 4 == 2) =
                    true := beq_iff_eq.mpr ht
              cases k <;> (
                rw [hop] at hbrB
                simp only [PicoBranchKind.toOp, Bool.and_eq_true, htB, ↓reduceIte] at hbrB
                have hq := hbrB.2
                cases his32 : (h0.extractLsb' 0 2 == 3#2) <;> (
                  rw [his32] at hsz hq
                  simp only [Bool.false_eq_true, ↓reduceIte] at hsz hq
                  by_cases hmod : (pc0 + d.size) % 4 = 0
                  · rw [hsz] at hmod hq ⊢
                    simp only [hmod, ↓reduceIte, Nat.zero_add, Nat.reduceDiv]
                    simp only [beq_iff_eq.mpr hmod, ↓reduceIte, headD_drop_eq_getD] at hq
                    simpa [List.getD_cons_succ] using hq
                  · rw [hsz] at hmod hq ⊢
                    simp only [hmod, ↓reduceIte, Nat.zero_add, Nat.reduceDiv]
                    simp only [beq_false_of_ne hmod, Bool.false_eq_true, ↓reduceIte] at hq
                    try rw [headD_drop_eq_getD] at hq
                    try rw [headD_eq_getD0] at hq
                    simpa [List.getD_cons_succ] using hq))
          | succ m =>
            refine streamCellProp_shift (fun _ => by simp [mkValidPcBits, hpoolF, h89cF])
              (fun t hm => ?_)
              (checkStreamInstrs_extract rest (pc0 + 2) (h0.extractLsb' 0 2 == 3#2) m
                (by simp at hlen; omega) hrestChk
                (by simpa [mkValidPcBits, hpoolF, h89cF, List.getD] using hbit))
            unfold collectBranchTargets
            simp only [hpoolF, h89cF, Bool.false_eq_true, ↓reduceIte, hdec]
            cases d.instr.op <;> try exact hm
            all_goals
              rename_i ce
              cases ce <;> try exact hm
              exact List.mem_cons_of_mem _ hm

private theorem x25519Halfwords_getD_eq {j : Nat} (hj : j < 1928) :
    x25519Halfwords.getD j 0#16 = x25519HwAt j := by
  rw [list_getD_eq_getElem _ _ _ (by rw [x25519Halfwords_length]; exact hj), x25519HwAt_eq j hj]

private theorem picoLatchedWord_x25519 {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < 3856)
    (h16 : pc + 2 < 3856 ∨ (pc % 4 = 2 ∧ (x25519HwAt (pc / 2)).extractLsb' 0 2 ≠ 3#2)) :
    picoLatchedWord 0 sh (BitVec.ofNat 32 pc) =
      let h0 := x25519HwAt (pc / 2)
      let h1 := x25519HwAt (pc / 2 + 1)
      if pc % 4 == 2 && !(h0.extractLsb' 0 2 == 3#2) then 0#16 ++ h0 else h1 ++ h0 := by
  have hb1 : (BitVec.ofNat 32 pc).getLsbD 1 = (pc % 4 == 2) := by
    have h32 : pc < 2 ^ 32 := by omega
    have hiff : (pc / 2) % 2 = 1 ↔ pc % 4 = 2 := by omega
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32,
      Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    by_cases h : pc % 4 = 2 <;> simp [h, hiff]
  have hfh := bioFetchHalf_x25519 hload heven hlt
  rw [bv32_even_and_not1 heven (by omega)] at hfh
  unfold picoLatchedWord
  dsimp only
  rw [hb1, hfh]
  by_cases hcond : ((pc % 4 == 2) && !((x25519HwAt (pc / 2)).extractLsb' 0 2 == 3#2)) = true
  · have hcond' : ((pc % 4 == 2) && ((x25519HwAt (pc / 2)).extractLsb' 0 2 != 3#2)) = true := by
      simpa [bne] using hcond
    simp [hcond, hcond']
  · have hcondF : ((pc % 4 == 2) && !((x25519HwAt (pc / 2)).extractLsb' 0 2 == 3#2)) = false :=
      Bool.eq_false_iff.mpr hcond
    have hcondF' : ((pc % 4 == 2) && ((x25519HwAt (pc / 2)).extractLsb' 0 2 != 3#2)) = false := by
      simpa [bne] using hcondF
    simp only [hcondF, hcondF', Bool.false_eq_true, ↓reduceIte]
    have hlt2 : pc + 2 < 3856 := by
      rcases h16 with h | ⟨hm, hne⟩
      · exact h
      · exfalso; apply hcond
        simp [hm, beq_false_of_ne hne]
    have hfw := bioFetchWord32_x25519 hload heven hlt2
    rwa [bv32_even_and_not1 heven (by omega)] at hfw

theorem noQuantaRdAt_of_validPc {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : BitVec 32} (hv : isX25519ValidPc pc = true) :
    NoQuantaRdAt 0 sh pc := by
  unfold isX25519ValidPc at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨heven, hbit⟩
  have hcell := checkStreamInstrs_extract x25519Halfwords 0 false (pc.toNat / 2)
    (by rw [x25519Halfwords_length]) x25519_streamInstrs_ok hbit
  unfold StreamCellProp at hcell
  rw [x25519Halfwords_length] at hcell
  have hpcLt : pc.toNat < 3856 := by omega
  have hpcEq : pc = BitVec.ofNat 32 pc.toNat := BitVec.eq_of_toNat_eq (by simp)
  have h16 : pc.toNat + 2 < 3856 ∨
      (pc.toNat % 4 = 2 ∧ (x25519HwAt (pc.toNat / 2)).extractLsb' 0 2 ≠ 3#2) := by
    by_cases hlt2 : pc.toNat + 2 < 3856
    · exact Or.inl hlt2
    · have h0f : pc.toNat = 0x0F0E := by omega
      have hne : pc.toNat ≠ 0x089C := by omega
      obtain ⟨d, _, _, hsz, h0fD, _, _, _, _⟩ := hcell.2.2.2.2 (by omega)
      have hd2 := (h0fD (by omega)).1
      rw [x25519Halfwords_getD_eq hcell.1] at hsz
      refine Or.inr ⟨by omega, fun heq => ?_⟩
      simp [heq, hd2] at hsz
  have hlat := picoLatchedWord_x25519 hload heven hpcLt h16
  rw [← hpcEq] at hlat
  unfold NoQuantaRdAt
  rw [hlat, picoDecodeAll_eq_direct]
  dsimp only [picoDecodeDirect]
  have hnq := hcell.2.2.1
  rw [Nat.zero_add, show 2 * (pc.toNat / 2) = pc.toNat by omega,
    x25519Halfwords_getD_eq hcell.1] at hnq
  by_cases hlt2 : pc.toNat + 2 < 3856
  · rw [x25519Halfwords_getD_eq (by omega : pc.toNat / 2 + 1 < 1928)] at hnq
    unfold checkNoQuantaWordX at hnq
    simpa [Bool.and_eq_true, bne_iff_ne] using hnq
  · rcases h16 with h | ⟨hm, hne⟩
    · exact absurd h hlt2
    · have hcond : ((pc.toNat % 4 == 2) &&
          !((x25519HwAt (pc.toNat / 2)).extractLsb' 0 2 == 3#2)) = true := by
        simp [hm, beq_false_of_ne hne]
      simp only [hcond, ↓reduceIte] at hnq ⊢
      unfold checkNoQuantaWordX at hnq
      simpa [Bool.and_eq_true, bne_iff_ne] using hnq

private theorem noQuantaRdAt_aligned4 {sh : BioSharedState} (hload : x25519Loaded sh)
    (pc : Nat) (hmod : pc % 4 = 0) (hlt : pc + 2 < 3856)
    (hnq : checkNoQuantaWordX (x25519HwAt (pc / 2 + 1) ++ x25519HwAt (pc / 2)) = true) :
    NoQuantaRdAt 0 sh (BitVec.ofNat 32 pc) := by
  have hlat := picoLatchedWord_x25519 hload (pc := pc) (by omega) (by omega) (Or.inl hlt)
  unfold NoQuantaRdAt
  rw [hlat]
  simp only [show (pc % 4 == 2) = false by rw [beq_eq_false_iff_ne]; omega,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, picoDecodeAll_eq_direct, picoDecodeDirect]
  unfold checkNoQuantaWordX at hnq
  simpa [Bool.and_eq_true, bne_iff_ne] using hnq

theorem noQuantaRdAt_07e4 {sh : BioSharedState} (hload : x25519Loaded sh) :
    NoQuantaRdAt 0 sh 0x07E4#32 :=
  noQuantaRdAt_aligned4 hload 0x07E4 rfl (by decide) x25519_07e4_noQuanta

theorem noQuantaRdAt_0000 {sh : BioSharedState} (hload : x25519Loaded sh) :
    NoQuantaRdAt 0 sh 0#32 :=
  noQuantaRdAt_aligned4 hload 0 rfl (by decide) x25519_0000_noQuanta

/-- Discharge `StepPrecondStream` at ANY valid instruction PC `≠ 0x0F0E` (including halt `0x089C`)
purely from `x25519Loaded sh`, `x25519Loaded (stepCore 0 c sh env).2.1`, and non-blocking execution
(for non-halt PCs). -/
theorem stepPrecondStream_of_x25519ValidPc {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv}
    (hload : x25519Loaded sh)
    (hloadNext : x25519Loaded (stepCore 0 c sh env).2.1)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hv : isX25519ValidPc c.pc = true)
    (hne0f : c.pc ≠ 0x0F0E#32)
    (hstepped : c.pc ≠ 0x089C#32 → (stepCore 0 c sh env).2.2 = .stepped) :
    StepPrecondStream 0 c sh env := by
  have hv0 := hv
  unfold isX25519ValidPc at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨heven, hbit⟩
  have hcell := checkStreamInstrs_extract x25519Halfwords 0 false (c.pc.toNat / 2)
    (by rw [x25519Halfwords_length]) x25519_streamInstrs_ok hbit
  unfold StreamCellProp at hcell
  rw [x25519Halfwords_length] at hcell
  have hpcLt : c.pc.toNat < 3856 := by omega
  have hpcEq : c.pc = BitVec.ofNat 32 c.pc.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hpcNe0f : c.pc.toNat ≠ 0x0F0E := fun h =>
    hne0f (BitVec.eq_of_toNat_eq (by simpa using h))
  have hlt2 : c.pc.toNat + 2 < 3856 := by omega
  have hpcAl : c.pc &&& ~~~1#32 = c.pc := by
    rw [hpcEq]; exact bv32_even_and_not1 heven (by omega)
  have hdecEq : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) =
      bioDecode (x25519HwAt (c.pc.toNat / 2))
        (x25519HwAt (c.pc.toNat / 2 + 1) ++ x25519HwAt (c.pc.toNat / 2)) := by
    have h := bioDecode_x25519 hload heven hpcLt (Or.inl hlt2)
    rw [← hpcEq] at h
    exact h
  have hget0 : x25519Halfwords.getD (c.pc.toNat / 2) 0#16 = x25519HwAt (c.pc.toNat / 2) :=
    x25519Halfwords_getD_eq hcell.1
  have hget1 : x25519Halfwords.getD (c.pc.toNat / 2 + 1) 0#16 = x25519HwAt (c.pc.toNat / 2 + 1) :=
    x25519Halfwords_getD_eq (by omega)
  by_cases h89c : c.pc.toNat = 0x089C
  · have hhalt := hcell.2.2.2.1 (by omega)
    rw [Nat.zero_add, show 2 * (c.pc.toNat / 2) = c.pc.toNat by omega, hget0, hget1] at hhalt
    rcases hhalt with ⟨_, hdecN, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    have hlat := picoLatchedWord_x25519 hload heven hpcLt (Or.inl hlt2)
    rw [← hpcEq] at hlat
    unfold StepPrecondStream StepPrecond
    dsimp only
    rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte, hnp]
    rw [hdecEq, hdecN, hpcAl, hlat, picoDecodeAll_eq_direct]
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, trivial⟩
  · have hpcNe89c : c.pc ≠ 0x089C#32 := fun h => h89c (by rw [h]; rfl)
    obtain ⟨d, hdec, href, hsz, _, h07, hnx, hst, hbr⟩ := hcell.2.2.2.2 (by omega)
    rw [hget0, hget1] at hdec
    have hdec' : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by rw [hdecEq, hdec]
    have hsz24 : d.size = 2 ∨ d.size = 4 := by
      cases h : (x25519Halfwords.getD (c.pc.toNat / 2) 0#16).extractLsb' 0 2 == 3#2
      · rw [h] at hsz; exact Or.inl hsz
      · rw [h] at hsz; exact Or.inr hsz
    have hnextEq : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (c.pc.toNat + d.size) :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
    have hNqrNext : NoQuantaRdAt 0 sh (c.pc + BitVec.ofNat 32 d.size) := by
      by_cases h07e : c.pc.toNat = 0x07E0
      · have hd4 := h07 (by omega)
        have hEq7e4 : c.pc + BitVec.ofNat 32 d.size = 0x07E4#32 := by
          rw [hnextEq, h07e, hd4]
        rw [hEq7e4]; exact noQuantaRdAt_07e4 hload
      · obtain ⟨hbnd, hbitN⟩ := hnx (by omega) (by omega)
        have hvN : isX25519ValidPc (c.pc + BitVec.ofNat 32 d.size) = true := by
          unfold isX25519ValidPc
          rw [hnextEq]
          have htn : (BitVec.ofNat 32 (c.pc.toNat + d.size)).toNat = c.pc.toNat + d.size := by
            simp; omega
          rw [htn, show (c.pc.toNat + d.size) % 2 = 0 by rcases hsz24 with h | h <;> omega,
            show (c.pc.toNat + d.size) / 2 = c.pc.toNat / 2 + d.size / 2 by
              rcases hsz24 with h | h <;> omega]
          simpa [x25519ValidPcBits] using hbitN
        exact noQuantaRdAt_of_validPc hload hvN
    unfold StepPrecondStream StepPrecond
    dsimp only
    rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte, hnp]
    rw [hdec', hpcAl]
    refine ⟨⟨href, hNqrNext, ?_⟩, ?_⟩
    · intro k rs1 rs2 imm64 hop
      have hist : isStoreOp d.instr.op = true := by
        cases k <;> simp [hop, PicoStoreKind.toOp, isStoreOp]
      obtain ⟨hbnd4, hfmask, hrdN⟩ := hst hist
      have hsh1Eq : popMaskedFifos sh (bioFifoRdMask d) = sh := by
        rw [hfmask]; exact popMaskedFifos_zero sh
      have hstStep := hstepped hpcNe89c
      unfold stepCore at hstStep hloadNext
      dsimp only at hstStep hloadNext
      rw [hnt] at hstStep hloadNext
      simp only [Bool.false_eq_true, ↓reduceIte, hnp] at hstStep hloadNext
      rw [hdec'] at hstStep hloadNext
      dsimp only at hstStep hloadNext
      cases hcrb : checkReadBlock c sh env d with
      | some _ => rw [hcrb] at hstStep; cases hstStep
      | none =>
        rw [hcrb] at hstStep hloadNext
        dsimp only at hstStep hloadNext
        rw [hsh1Eq, hpcAl] at hloadNext
        let evalRegs := buildKrakenEvalRegs 0 c sh env d
        let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
        let inpM : MemCombIn :=
          { resetn := 1#1, mem := { witnessQ0.core.mem with mem_wordsize := storeWordsize k }
          , next_pc_hi := 0#31, reg_op1 := addr, reg_op2 := evalRegs.get rs2
          , latched_branch := 0#1, mem_ready := 1#1, mem_rdata := 0#32 }
        have hdp := datapath_store 0 sh evalRegs c.pc d.size inpM hop rfl rfl rfl
        have hmc := memComb_store_eq 0 sh inpM k rfl
        dsimp only [inpM] at hdp hmc
        rw [hmc] at hdp
        have hdp' : execBioDatapath 0 sh evalRegs c.pc d =
            some ((c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32, none,
              match k with
              | .sb => bioWriteByte 0 sh addr ((evalRegs.get rs2).setWidth 8)
              | .sh => bioWriteHalf 0 sh addr ((evalRegs.get rs2).setWidth 16)
              | .sw => bioWriteWord32 0 sh addr (evalRegs.get rs2)) := by
          unfold execBioDatapath; rw [hrdN]; cases k <;> exact hdp
        rw [hdp', hrdN] at hloadNext
        dsimp only at hloadNext
        have hRdEq : ∀ a : BitVec 32, a.toNat < 3856 →
            bioReadWord32 0
              (match k with
               | .sb => bioWriteByte 0 sh addr ((evalRegs.get rs2).setWidth 8)
               | .sh => bioWriteHalf 0 sh addr ((evalRegs.get rs2).setWidth 16)
               | .sw => bioWriteWord32 0 sh addr (evalRegs.get rs2)) a =
              bioReadWord32 0 sh a := fun a ha => by
          rw [bioReadWord32_of_local (by omega), bioReadWord32_of_local (by omega)]
          have hwi : (a.extractLsb' 2 10).toNat = a.toNat / 4 := addr_wordIdx_toNat (by omega)
          have hidx : a.extractLsb' 2 10 = BitVec.ofNat 10 (a.toNat / 4) :=
            BitVec.eq_of_toNat_eq (by simp [hwi]; omega)
          rw [hidx, hloadNext (a.toNat / 4) (by omega), hload (a.toNat / 4) (by omega)]
        rw [hsh1Eq]
        have hn0 : (c.pc + BitVec.ofNat 32 d.size).toNat < 3856 := by
          rw [hnextEq]; simp; omega
        have hn2 : (c.pc + BitVec.ofNat 32 d.size + 2#32).toNat < 3856 := by
          rw [hnextEq]; simp [BitVec.toNat_add]; omega
        have hn4 : (c.pc + BitVec.ofNat 32 d.size + 4#32).toNat < 3856 := by
          rw [hnextEq]; simp [BitVec.toNat_add]; omega
        exact ⟨hRdEq _ hn0, hRdEq _ hn2, hRdEq _ hn4⟩
    · intro k rs1 rs2 imm64 hop _
      obtain ⟨hTgtMem, hUnal⟩ := hbr k rs1 rs2 imm64 hop
      have hpcNatEq : BitVec.ofNat 32 (0 + 2 * (c.pc.toNat / 2)) = c.pc := by
        rw [Nat.zero_add, show 2 * (c.pc.toNat / 2) = c.pc.toNat by omega, ← hpcEq]
      rw [hpcNatEq] at hTgtMem
      have hTgtV : isX25519ValidPc ((c.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32) = true := by
        have hall := List.all_eq_true.mp x25519_branch_targets_valid _ hTgtMem
        exact hall
      refine ⟨noQuantaRdAt_of_validPc hload hTgtV, fun hodd => ?_⟩
      have htMod : (((c.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 4) = 2 := by
        have hte : (((c.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2) = 0 := by
          unfold isX25519ValidPc at hTgtV
          simp only [Bool.and_eq_true, beq_iff_eq] at hTgtV; exact hTgtV.1
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hodd
        omega
      have hq := hUnal (by rw [hpcNatEq]; exact htMod)
      have h07ne : c.pc.toNat ≠ 0x07E0 := fun h => by
        have hdec7e0 : x25519DecodeAt 0x07E0 =
            some { instr := ⟨.JAL .x10 (.int64 36)⟩, size := 4, raddr1 := .x0, raddr2 := .x4,
                   ren1 := false, ren2 := false, rd := some .x10 } := rfl
        unfold x25519DecodeAt at hdec7e0
        dsimp only at hdec7e0
        rw [h] at hdec; rw [hdec7e0] at hdec; cases hdec
        cases k <;> cases hop
      obtain ⟨hbndN, _⟩ := hnx (by omega) (by omega)
      have hNtoNat : (c.pc + BitVec.ofNat 32 d.size).toNat = c.pc.toNat + d.size := by
        rw [hnextEq]; simp; omega
      have hNextWord : (bioReadWord32 0 sh (c.pc + BitVec.ofNat 32 d.size)).extractLsb' 16 16 =
          x25519HwAt (2 * ((c.pc.toNat + d.size) / 4) + 1) := by
        rw [bioReadWord32_of_local (by omega)]
        have hwi : ((c.pc + BitVec.ofNat 32 d.size).extractLsb' 2 10) =
            BitVec.ofNat 10 ((c.pc.toNat + d.size) / 4) :=
          BitVec.eq_of_toNat_eq (by
            rw [addr_wordIdx_toNat (by omega), hNtoNat]; simp; omega)
        rw [hwi, x25519Loaded_readWord hload (by omega)]
        grind
      rw [hNextWord]
      have hIdxEq : 2 * ((c.pc.toNat + d.size) / 4) + 1 =
          if (0 + 2 * (c.pc.toNat / 2) + d.size) % 4 = 0 then
            c.pc.toNat / 2 + d.size / 2 + 1
          else
            c.pc.toNat / 2 + d.size / 2 := by
        rcases hsz24 with h | h <;> split <;> omega
      rw [hIdxEq, ← x25519Halfwords_getD_eq (by omega)]
      unfold NoQuantaRdWord
      rw [picoDecodeAll_eq_direct]
      dsimp only [picoDecodeDirect]
      unfold checkNoQuantaWordX at hq
      have hIfPush :
          (if (0 + 2 * (c.pc.toNat / 2) + d.size) % 4 = 0 then
            x25519Halfwords.getD (c.pc.toNat / 2 + d.size / 2 + 1) 0#16
          else x25519Halfwords.getD (c.pc.toNat / 2 + d.size / 2) 0#16) =
          x25519Halfwords.getD
            (if (0 + 2 * (c.pc.toNat / 2) + d.size) % 4 = 0 then
              c.pc.toNat / 2 + d.size / 2 + 1
            else c.pc.toNat / 2 + d.size / 2) 0#16 := by split <;> rfl
      rw [← hIfPush]
      simpa [Bool.and_eq_true, bne_iff_ne] using hq

/-! ## 2. Direct 1-Step `qPicoRv32` Refinement at `0x0F0E: ret` (`JALR .x0 .x1 0`) -/

private theorem x25519_0f0e_props {sh : BioSharedState} (hload : x25519Loaded sh) :
    let w := picoLatchedWord 0 sh 0x0F0E#32
    w = 0x0000_8082#32 ∧
    bioDecode (bioFetchHalf 0 sh (0x0F0E#32 &&& ~~~1#32))
      (bioFetchWord32 0 sh (0x0F0E#32 &&& ~~~1#32)) =
      some { instr := ⟨.JALR .x0 .x1 (.int64 0)⟩, size := 2, raddr1 := .x1, raddr2 := .x0,
             ren1 := true, ren2 := false, rd := none } ∧
    NoQuantaRdAt 0 sh 0x0F0E#32 := by
  have hhw : x25519HwAt (0x0F0E / 2) = 0x8082#16 := by decide
  have hlat := picoLatchedWord_x25519 hload (pc := 0x0F0E) (by decide) (by decide)
    (Or.inr ⟨by decide, by rw [hhw]; decide⟩)
  have hlatEq : picoLatchedWord 0 sh 0x0F0E#32 = 0x0000_8082#32 := by
    change picoLatchedWord 0 sh (BitVec.ofNat 32 0x0F0E) = _
    rw [hlat, hhw]; decide
  refine ⟨hlatEq, ?_, ?_⟩
  · rw [show (0x0F0E#32 : BitVec 32) = BitVec.ofNat 32 0x0F0E from rfl,
      bioDecode_x25519 hload (by decide) (by decide) (Or.inr (by rw [hhw]; decide))]
    unfold x25519DecodeAt
    dsimp only
    rw [hhw]
    unfold bioDecode
    simp only [show ((0x8082#16 : BitVec 16).extractLsb' 0 2 == 3#2) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold NoQuantaRdAt; rw [hlatEq, picoDecodeAll_eq_direct]
    exact ⟨by decide, by decide⟩

private def MemIdle (m : PicoMemState) : Prop :=
  m.mem_state = 0#2 ∧ m.mem_valid = 0#1 ∧ m.mem_do_prefetch = 0#1 ∧ m.mem_do_rinst = 0#1 ∧
  m.mem_do_rdata = 0#1 ∧ m.mem_do_wdata = 0#1 ∧ m.mem_la_secondword = 0#1 ∧
  m.last_mem_valid = 0#1 ∧ PhwClean m

private theorem mem_idle_noop_x {m : PicoMemState} (hid : MemIdle m)
    (nextPcHi : BitVec 31) (op1 op2 rdata : BitVec 32) (nws : BitVec 2) :
    let mc := memCombEval
      { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
      , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
      , mem_ready := 1#1, mem_rdata := rdata }
    let m' := stepMemIfEval
      { resetn := 1#1, trap := 0#1, mem_ready := 1#1, mem_rdata := rdata
      , mem := m, mc := mc, next_mem_wordsize := nws
      , next_mem_do_prefetch := 0#1, next_mem_do_rinst := 0#1
      , next_mem_do_rdata := 0#1, next_mem_do_wdata := 0#1 }
    mc.mem_done = 0#1 ∧ mc.mem_xfer = 0#1 ∧ MemIdle m' := by
  rcases hid with ⟨hst, hval, hpr, hri, hrd, hwr, hsec, hlmv, hcl⟩
  dsimp only
  generalize hmc_def : memCombEval
    { resetn := 1#1, mem := m, next_pc_hi := nextPcHi
    , reg_op1 := op1, reg_op2 := op2, latched_branch := 0#1
    , mem_ready := 1#1, mem_rdata := rdata } = mc
  have hmc : mc.clear_prefetched_high_word = 0#1 ∧ mc.mem_la_firstword = 0#1 ∧
      mc.mem_la_use_prefetched_high_word = 0#1 ∧ mc.mem_xfer = 0#1 ∧ mc.mem_done = 0#1 ∧
      mc.mem_la_read = 0#1 ∧ mc.mem_la_write = 0#1 := by
    rw [← hmc_def]
    dsimp only [memCombEval]
    rcases hcl with h0 | h0 <;> simp [h0, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv]
  rcases hmc with ⟨hc0, hc1, _, hc3, hc4, hc5, hc6⟩
  refine ⟨hc4, hc3, ?_⟩
  dsimp only [MemIdle, stepMemIfEval]
  simp only [hc0, hc1, hc3, hc5, hc6, hst, hval, hpr, hri, hrd, hwr, hsec, hlmv,
    bv1_ofBool_f, bv2_eq_00, bv2_eq_01, QuartzSimp.bv1_one_ne_zero, QuartzSimp.bv1_zero_ne_zero,
    Bool.and_false, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  exact Or.inr rfl

private theorem readyLdRs1_0f0e_refines_stepCore_stream (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hload : x25519Loaded shared)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none) (hpc0 : core.pc = 0x0F0E#32)
    (hrm : RegsAndMulInv q core)
    (hcs : q.core.exec.cpu_state = cpuStateLdRs1)
    (_hst : q.core.exec.latched_store = 0#1) (hbr : q.core.exec.latched_branch = 0#1)
    (hpc : q.core.exec.reg_pc_hi = (core.pc &&& ~~~1#32).extractLsb' 1 31)
    (hrd : q.core.exec.latched_rd = q.core.dec.decoded_rd)
    (hcm : q.core.exec.latched_compr = q.core.dec.compressed_instr)
    (hnoj : q.core.dec.flow.instr_jal = 0#1)
    (hs2 : DecStage2Agrees q.core.dec (picoLatchedWord 0 shared (core.pc &&& ~~~1#32)))
    (hmst : q.core.mem.mem_state = 0#2) (hmval : q.core.mem.mem_valid = 0#1)
    (hpr : q.core.mem.mem_do_prefetch = BitVec.ofBool (!(q.core.dec.flow.instr_jalr != 0#1)))
    (hri : q.core.mem.mem_do_rinst = 0#1)
    (hmrd : q.core.mem.mem_do_rdata = 0#1) (hmwr : q.core.mem.mem_do_wdata = 0#1)
    (hsec : q.core.mem.mem_la_secondword = 0#1) (hlmv : q.core.mem.last_mem_valid = 0#1)
    (hdt : q.core.dec.decoder_trigger = 0#1)
    (hphw : PhwInvNext 0 shared (core.pc &&& ~~~1#32) q.core.mem) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore 0 core shared stepEnv
      runPicoCoreStream 0 q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel 0 q' core' shared' := by
  let d : DecodedBioInstr :=
    { instr := ⟨.JALR .x0 .x1 (.int64 0)⟩, size := 2, raddr1 := .x1, raddr2 := .x0,
      ren1 := true, ren2 := false, rd := none }
  obtain ⟨hlatEq, hdec0, _⟩ := x25519_0f0e_props hload
  have hpcAl : core.pc &&& ~~~1#32 = 0x0F0E#32 := by rw [hpc0]; decide
  have hdec : bioDecode (bioFetchHalf 0 shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 0 shared (core.pc &&& ~~~1#32)) = some d := by
    rw [hpcAl]; exact hdec0
  have href : bioRefinableInstr d = true := by decide
  have hcrb : ∀ e : BioCoreEnv, checkReadBlock core shared e d = none := fun e => by
    unfold checkReadBlock
    rw [show bioFifoRdMask d = 0#4 by decide]
    simp [d, firstEmptyFifo, bioQuantaRd, bioEventRd,
      show (Reg.x1 == Reg.x20) = false by decide,
      show (Reg.x0 == Reg.x20) = false by decide,
      show (Reg.x1 == Reg.x30) = false by decide]
  let env := envs t0
  let pc32 := core.pc &&& ~~~1#32
  let w := picoLatchedWord 0 shared pc32
  have hwEq : w = 0x0000_8082#32 := by dsimp only [w, pc32]; rw [hpcAl]; exact hlatEq
  have heven0 : pc32.getLsbD 0 = false := by dsimp only [pc32]; rw [hpcAl]; decide
  have hDecFacts :
      (picoDecodeAll w).decoded_rd = Reg.x0.toBitVec5 ∧
      (picoDecodeAll w).decoded_rs1 = Reg.x1.toBitVec5 ∧
      (picoDecodeAll w).decoded_imm = (0 : Int64).toBitVec.setWidth 32 ∧
      instrTrapEval (picoDecodeAll w) = 0#1 ∧
      (picoDecodeAll w).flow.instr_jalr = 1#1 ∧
      (picoDecodeAll w).cls.is_lui_auipc_jal = 0#1 ∧
      (picoDecodeAll w).cls.is_lb_lh_lw_lbu_lhu = 0#1 ∧
      (picoDecodeAll w).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 ∧
      (picoDecodeAll w).cls.is_slli_srli_srai = 0#1 ∧
      (picoDecodeAll w).cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      (picoDecodeAll w).cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1 ∧
      (picoDecodeAll w).aluReg.instr_sub = 0#1 := by
    rw [hwEq, picoDecodeAll_eq_direct]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨hrdDec, hrs1, himm, htrap0, hjalr1, hlui0, hld0, himmC, hsh0, hbr0, hadd, hsub⟩ :=
    hDecFacts
  have ⟨hd_rd, _, _, hd_imm, hd_fl, hd_lui, hd_ld, _, hd_immC, hd_shC, _, hd_trap⟩ :=
    decStage2_eq_all_fields hs2
  have htrap0q : instrTrapEval q.core.dec = 0#1 := hd_trap.trans htrap0
  have hjalr1q : q.core.dec.flow.instr_jalr = 1#1 := by rw [hd_fl]; exact hjalr1
  have hlui0q : q.core.dec.cls.is_lui_auipc_jal = 0#1 := hd_lui.trans hlui0
  have hld0q : q.core.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 := hd_ld.trans hld0
  have himmCq : q.core.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 := hd_immC.trans himmC
  have hsh0q : q.core.dec.cls.is_slli_srli_srai = 0#1 := hd_shC.trans hsh0
  have hpr0 : q.core.mem.mem_do_prefetch = 0#1 := by rw [hpr, hjalr1q]; rfl
  -- Cycle 1: `ld_rs1` → `exec` with memory interface completely idle
  have ⟨hstep1, hregs1⟩ := ldRs1_step_unblocked 0 q core shared env hrm hcs hmval hs2 hnoj hdec
    href (hcrb env)
  have hsh1Eq : popMaskedFifos shared (bioFifoRdMask d) = shared := by
    rw [show bioFifoRdMask d = 0#4 by decide]; exact popMaskedFifos_zero shared
  rw [hsh1Eq] at hstep1
  have ⟨_, _, _, _, _, hr1Val, _, _⟩ :=
    ldRs1_regs_and_stall 0 q core shared env true hrm hcs hs2 hnoj hdec href
  have hp1 := picoRv32EvalStep_ldRs1_proj 0 q shared env true hcs
    hrm.2.2.2.2.2.1 hrm.2.2.2.2.2.2.1 hrm.2.2.2.1
  rcases hp1 with ⟨hpm1, htr1, hpv1, htc1, hto1, hcs1, hpc1, _, hop1_1, hop2_1,
    _, hlb1, hrd1, hcm1, _, _, _, _, hdec1, _, hmem1⟩
  have hid0 : MemIdle q.core.mem :=
    ⟨hmst, hmval, hpr0, hri, hmrd, hmwr, hsec, hlmv, hphw.1.1⟩
  have ⟨hmc1Done, _, hid1'⟩ := mem_idle_noop_x hid0
    (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
    q.core.exec.reg_op1 q.core.exec.reg_op2 (mkPicoCoreIn 0 q shared env true).mem_rdata
    q.core.mem.mem_wordsize
  have hmc1Done' : (memCombEval
      { resetn := 1#1, mem := q.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q.core.exec, dec := q.core.dec }).next_pc_hi
      , reg_op1 := q.core.exec.reg_op1, reg_op2 := q.core.exec.reg_op2
      , latched_branch := q.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn 0 q shared env true).mem_rdata }).mem_done = 0#1 := by
    rw [hbr, bv1_ofBool_t]
    exact hmc1Done
  let q1 := (picoRv32EvalStep q (mkPicoCoreIn 0 q shared env true)).1
  have hrm1 : RegsAndMulInv q1 core := by
    refine ⟨by rw [hregs1]; exact hrm.1, by rw [hregs1]; exact hrm.2.1,
      by rw [hregs1]; exact hrm.2.2.1, hpm1, htr1, ?_, htc1, hto1⟩
    rw [hpv1]
    dsimp only [fsmLdRs1Eval]
    rw [htrap0q]
    exact hrm.2.2.2.2.2.1
  have hcs1Eq : q1.core.exec.cpu_state = cpuStateExec := by
    rw [hcs1]
    dsimp only [fsmLdRs1Eval]
    rw [htrap0q, hlui0q, hld0q, himmCq]
    rfl
  let evalRegs := buildKrakenEvalRegs 0 core shared env d
  have hop1Eq : q1.core.exec.reg_op1 = evalRegs.get .x1 := by
    rw [hop1_1]
    dsimp only [fsmLdRs1Eval]
    rw [htrap0q, hlui0q, hr1Val]
    rfl
  have hop2Eq : q1.core.exec.reg_op2 = (picoDecodeAll w).decoded_imm := by
    rw [hop2_1]
    dsimp only [fsmLdRs1Eval]
    rw [htrap0q, hlui0q, hld0q, himmCq, hsh0q, hd_imm]
    rfl
  have hdec1All : DecAllAgrees q1.core.dec w := by
    dsimp only [q1]
    rw [hdec1]
    exact (stepDecodeEval_derived_agrees _ w rfl (by simp [hri]) (Or.inl hdt) hs2).1
  have hnqr1 : FetchNoQuantaRd q1.core.dec :=
    fetchNoQuantaRd_of_stage2 hdec1All.toStage2 hdec href
  have hid1 : MemIdle q1.core.mem := by
    have hdoR : ∀ inp : StepFsmIn, inp.instr_trap = 0#1 →
        inp.dec.cls.is_lui_auipc_jal = 0#1 → inp.dec.cls.is_lb_lh_lw_lbu_lhu = 0#1 →
        inp.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 → inp.mem.mem_do_prefetch = 0#1 →
        (fsmLdRs1Eval inp).do_rinst = 0#1 := fun inp ht hlui hld himm hprI => by
      dsimp only [fsmLdRs1Eval]
      rw [ht, hlui, hld, himm, hprI]
      rfl
    dsimp only [q1]
    rw [hmem1, hmc1Done', hdoR _ htrap0q hlui0q hld0q himmCq hpr0, hbr, hrm.2.2.2.2.1,
      bv1_ofBool_t, hpr0, hmrd, hmwr]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact hid1'
  -- Cycle 2: `exec` → `fetch` (`FetchWbState.jalr`, `latched_branch = 1#1`)
  have ⟨_, _, _, hfrd2, _, _, _, hst2, hregs2, hshWr2⟩ :=
    nonFetchLdRs1_no_stall 0 q1 shared env true (by rw [hcs1Eq]; decide) (by rw [hcs1Eq]; decide)
      hnqr1
  have hnowr2 : ((picoRv32EvalStep q1 (mkPicoCoreIn 0 q1 shared env true)).2.mem_valid != 0#1 &&
      !(picoRv32EvalStep q1 (mkPicoCoreIn 0 q1 shared env true)).2.mem_instr != 0#1 &&
      (picoRv32EvalStep q1 (mkPicoCoreIn 0 q1 shared env true)).2.mem_wstrb != 0#4 && true) =
      false := by
    dsimp only [picoRv32EvalStep]
    simp [hid1.2.1]
  have hstep2 : stepPicoCore 0 q1 shared env true =
      ((picoRv32EvalStep q1 (mkPicoCoreIn 0 q1 shared env true)).1, shared) := by
    rw [stepPicoCore_eq_eval]
    dsimp only
    rw [hst2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyHwOutToShared_no_bus_write 0 shared _ true hnowr2, hfrd2, popMaskedFifos_zero, hshWr2]
  have hp2 := picoRv32EvalStep_exec_proj 0 q1 shared env true hcs1Eq
    hrm1.2.2.2.2.2.1 hrm1.2.2.2.2.2.2.1 hrm1.2.2.2.1
  rcases hp2 with ⟨hpm2, htr2, hpv2, htc2, hto2, hcs2, hpc2, _, _, _, _, halu2,
    hls2, hsa2, hlb2, hrd2, hcm2, hdec2, _, hmem2⟩
  have hbr0_1 : q1.core.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 := by
    rw [hdec1All.2.2.2.2.2.2.2.2.2.2]
    exact hbr0
  have hjalr1_1 : q1.core.dec.flow.instr_jalr = 1#1 := by
    rw [hdec1All.2.2.2.2.2.2.1]
    exact hjalr1
  have ⟨hmc2Done, _, hid2'⟩ := mem_idle_noop_x hid1
    (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
    q1.core.exec.reg_op1 q1.core.exec.reg_op2 (mkPicoCoreIn 0 q1 shared env true).mem_rdata
    q1.core.mem.mem_wordsize
  have hlb1Eq : q1.core.exec.latched_branch = 0#1 := hlb1.trans hbr
  have hmc2Done' : (memCombEval
      { resetn := 1#1, mem := q1.core.mem
      , next_pc_hi :=
        (wbCombEval { resetn := 1#1, exec := q1.core.exec, dec := q1.core.dec }).next_pc_hi
      , reg_op1 := q1.core.exec.reg_op1, reg_op2 := q1.core.exec.reg_op2
      , latched_branch := q1.core.exec.latched_branch, mem_ready := BitVec.ofBool true
      , mem_rdata := (mkPicoCoreIn 0 q1 shared env true).mem_rdata }).mem_done = 0#1 := by
    rw [hlb1Eq, bv1_ofBool_t]
    exact hmc2Done
  let q2 := (picoRv32EvalStep q1 (mkPicoCoreIn 0 q1 shared env true)).1
  have hrm2 : RegsAndMulInv q2 core :=
    ⟨by rw [hregs2]; exact hrm1.1, by rw [hregs2]; exact hrm1.2.1,
      by rw [hregs2]; exact hrm1.2.2.1, hpm2, htr2, hpv2, htc2, hto2⟩
  have hcs2Eq : q2.core.exec.cpu_state = cpuStateFetch := by
    rw [hcs2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1]
    rfl
  have hls2Eq : q2.core.exec.latched_store = 1#1 := by
    rw [hls2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1]
    rfl
  have hlb2Eq : q2.core.exec.latched_branch = 1#1 := by
    rw [hlb2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1, hjalr1_1]
    rfl
  have hsa2Eq : q2.core.exec.latched_stalu = 1#1 := by
    rw [hsa2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1]
    rfl
  have hrd2Eq : q2.core.exec.latched_rd = Reg.x0.toBitVec5 := by
    rw [hrd2]
    dsimp only [fsmExecMemEval]
    rw [hbr0_1, hrd1, hrd, hd_rd, hrdDec]
    rfl
  have hid2 : MemIdle q2.core.mem := by
    have hser : ∀ inp : StepFsmIn, inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 →
        (fsmExecMemEval inp).e_set_rinst = 0#1 := fun inp h => by
      dsimp only [fsmExecMemEval]
      rw [h]
      rfl
    dsimp only [q2]
    rw [hmem2, hmc2Done', hser _ hbr0_1, hlb1Eq, hrm1.2.2.2.2.1, bv1_ofBool_t,
      hid1.2.2.1, hid1.2.2.2.1, hid1.2.2.2.2.1, hid1.2.2.2.2.2.1]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact hid2'
  have hdt2 : q2.core.dec.decoder_trigger = 0#1 := by
    dsimp only [q2]
    rw [hdec2]
    dsimp only [stepDecodeEval, fsmExecMemEval]
    simp [hbr0_1, hid1.2.2.2.1]
  have hnqr2 : FetchNoQuantaRd q2.core.dec := by
    dsimp only [q2, FetchNoQuantaRd]
    rw [hdec2]
    dsimp only [stepDecodeEval]
    simp [hid1.2.2.2.1, hnqr1.1, hnqr1.2]
  let linkPc := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
  let tgtPc :=
    (picoAluEval (picoDecodeAll w) (evalRegs.get .x1) (picoDecodeAll w).decoded_imm).alu_out
    &&& ~~~1#32
  have hlink : (((q2.core.exec.reg_pc_hi ++ 0#1).cast (by decide) : BitVec 32) +
      (if q2.core.exec.latched_compr != 0#1 then 2#32 else 4#32)) = linkPc := by
    rw [hpc2, hpc1, hpc, bv32_even_hi_lo heven0, hcm2, hcm1, hcm, nextPc_of_decStage2 hs2 hdec]
    dsimp only [linkPc, pc32, d]
    rw [hpcAl]
    decide
  have htgt : q2.core.exec.alu_out_q &&& ~~~1#32 = tgtPc := by
    rw [halu2, picoAluEval_of_decAll hdec1All, hop1Eq, hop2Eq]
  have hwb2 : FetchWbState 0 shared q2 .x0 linkPc tgtPc :=
    .jalr hls2Eq hlb2Eq hsa2Eq hrd2Eq hlink htgt hid2.1 hid2.2.1 hid2.2.2.2.1 hid2.2.2.1
      hid2.2.2.2.2.1 hid2.2.2.2.2.2.1 hid2.2.2.2.2.2.2.1 hid2.2.2.2.2.2.2.2.1 hdt2
  -- Cycle 3: commit `rd = x0` with ZERO prefetch (`latched_branch = 1#1`!)
  let tWb := t0 + 2
  let stepEnv : BioCoreEnv := { clkCount := (envs t0).clkCount, quantum := (envs tWb).quantum }
  obtain ⟨q3, hstep3, hcb3⟩ :=
    fetchWb_commit_any_mr 0 q2 core shared (envs tWb) (readys tWb) .x0 linkPc tgtPc
      hrm2 hcs2Eq hnqr2 hwb2 (fun h0 => absurd (hlb2Eq.symm.trans h0) (by decide)) rfl
  have hstep1S : stepPicoCore 0 q shared (envs t0) (readys t0) = (q1, shared) := by
    rw [stepPicoCore_memReady_irrel 0 q shared (envs t0) (readys t0) hmval]
    exact hstep1
  have hstep2S : stepPicoCore 0 q1 shared (envs (t0 + 1)) (readys (t0 + 1)) = (q2, shared) := by
    rw [stepPicoCore_memReady_irrel 0 q1 shared (envs (t0 + 1)) (readys (t0 + 1)) hid1.2.1,
      stepPicoCore_env_irrel 0 q1 shared (envs (t0 + 1)) env true
        (by rw [hcs1Eq]; decide) (Or.inl (by rw [hcs1Eq]; decide)) hnqr1]
    exact hstep2
  have hrun3 : runPicoCoreStream 0 q shared envs readys t0 3 = (q3, shared) := by
    change runPicoCoreStream 0 q shared envs readys t0 (1 + (1 + 1)) = (q3, shared)
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep1S]
    dsimp only
    rw [runPicoCoreStream_add, runPicoCoreStream_one, hstep2S]
    dsimp only
    rw [runPicoCoreStream_one]
    exact hstep3
  have hdpStep : execBioDatapath 0 shared (buildKrakenEvalRegs 0 core shared stepEnv d) pc32 d =
      some (tgtPc, none, shared) := by
    rw [buildKrakenEvalRegs_quantum_irrel 0 core shared stepEnv env d rfl]
    dsimp only [execBioDatapath, d]
    exact datapath_jalr 0 shared evalRegs pc32 2 rfl himm hadd hsub
  have hstepCoreEq : stepCore 0 core shared stepEnv =
      ({ core with pc := tgtPc }, shared, .stepped) := by
    unfold stepCore
    rw [htrap, hpwb]
    simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    rw [hcrb stepEnv, hsh1Eq, hdpStep]
  refine ⟨3, t0, tWb, q3, by omega, Nat.le_refl _, by omega, by omega, ?_⟩
  change match stepCore 0 core shared stepEnv with
    | (core', shared', _) =>
      runPicoCoreStream 0 q shared envs readys t0 3 = (q3, shared') ∧
      CoreBoundaryRel 0 q3 core' shared'
  rw [hstepCoreEq]
  refine ⟨hrun3, .clean htrap hpwb ?_⟩
  have hcoreEq : ({ core with pc := tgtPc } : BioCoreState) =
      { (applyDeviceWrite core shared .x0 linkPc).1 with pc := tgtPc, pendingWb := none } := by
    cases core; dsimp only [applyDeviceWrite]; simp at hpwb ⊢; exact hpwb
  rwa [hcoreEq]

/-- Direct 1-step `qPicoRv32` stream refinement at `pc = 0x0F0E` (`ret` = `JALR .x0 .x1 0`),
requiring ZERO `NoQuantaRdAt` on the stack word `0x0F10`. -/
theorem jalr_0f0e_refines_stepCore_stream (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hload : x25519Loaded shared)
    (htrap : core.trapped = false) (hpwb : core.pendingWb = none) (hpc0 : core.pc = 0x0F0E#32)
    (hrel : CoreBoundaryRel 0 q core shared) :
    ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
      k ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k ∧
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (core', shared', _) := stepCore 0 core shared stepEnv
      runPicoCoreStream 0 q shared envs readys t0 k = (q', shared') ∧
      CoreBoundaryRel 0 q' core' shared' := by
  obtain ⟨_, hdec0, hnqr0f⟩ := x25519_0f0e_props hload
  have hpcAl : core.pc &&& ~~~1#32 = 0x0F0E#32 := by rw [hpc0]; decide
  have hdec : bioDecode (bioFetchHalf 0 shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 0 shared (core.pc &&& ~~~1#32)) =
      some { instr := ⟨.JALR .x0 .x1 (.int64 0)⟩, size := 2, raddr1 := .x1, raddr2 := .x0,
             ren1 := true, ren2 := false, rd := none } := by rw [hpcAl]; exact hdec0
  have hdispatch : ∀ (q1 : PicoRv32State) (t1 : Nat),
      CleanBoundary 0 q1 core shared →
      (q1.core.exec.cpu_state = cpuStateLdRs1 ∨
        (q1.core.exec.cpu_state = cpuStateFetch ∧
          (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1))) →
      ∃ (k tRd tWb : Nat) (q' : PicoRv32State),
        k ≥ 1 ∧ t1 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t1 + k ∧
        let stepEnv : BioCoreEnv :=
          { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
        let (core', shared', _) := stepCore 0 core shared stepEnv
        runPicoCoreStream 0 q1 shared envs readys t1 k = (q', shared') ∧
        CoreBoundaryRel 0 q' core' shared' := by
    intro q1 t1 hcb1 hnw
    cases hcb1 with
    | fetchWait _ hcs hst hbr _ _ _ =>
      exfalso
      rcases hnw with h1 | ⟨_, h2 | h2⟩
      · rw [hcs] at h1; exact absurd h1 (by decide)
      · rw [hst] at h2; exact absurd h2 (by decide)
      · rw [hbr] at h2; exact absurd h2 (by decide)
    | readyLdRs1 hrm hcs hst _ hbr hpc _ hrd hcm hnoj hs2 _ hmst hmval hpr hri hmrd hmwr
        hsec hlmv hdt hphw =>
      exact readyLdRs1_0f0e_refines_stepCore_stream q1 core shared envs readys t1 hload htrap hpwb
        hpc0 hrm hcs hst hbr hpc hrd hcm hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw
    | readyJal _ _ _ _ hdecJ hopJ _ =>
      rw [hdec] at hdecJ; cases hdecJ; cases hopJ
    | stalledPureWb _ _ _ hdecS _ _ hrdEq _ _ _ =>
      rw [hdec] at hdecS; cases hdecS; cases hrdEq
  cases hrel with
  | trapped ht => rw [htrap] at ht; cases ht
  | pendingWb _ hp => rw [hpwb] at hp; cases hp
  | clean _ _ hcb =>
    cases hcb with
    | fetchWait hrm hcs hst hbr hnpc hfmi hnqr =>
      obtain ⟨k1, q1, hk1, hrun1, hcb1, hst1⟩ :=
        fetchWait_to_ready_stream 0 q core shared envs readys t0 hlive hrm hcs hst hbr hnpc
          hfmi hnqr (by rw [hpcAl]; exact hnqr0f)
      have hnw : q1.core.exec.cpu_state = cpuStateLdRs1 ∨
          (q1.core.exec.cpu_state = cpuStateFetch ∧
            (q1.core.exec.latched_store = 1#1 ∨ q1.core.exec.latched_branch = 1#1)) := by
        rcases hst1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inr h2⟩
      obtain ⟨k2, tRd, tWb, q2, hk2, hlo, hmid, hhi, hrun2, hrel2⟩ :=
        hdispatch q1 (t0 + k1) hcb1 hnw
      refine ⟨k1 + k2, tRd, tWb, q2, by omega, by omega, hmid, by omega, ?_, hrel2⟩
      dsimp only at hrun2 ⊢
      rw [runPicoCoreStream_add, hrun1]; exact hrun2
    | readyLdRs1 hrm hcs hst hsa hbr hpc hnpc hrd hcm hnoj hs2 hpcpi hmst hmval hpr hri hmrd hmwr
        hsec hlmv hdt hphw =>
      exact readyLdRs1_0f0e_refines_stepCore_stream q core shared envs readys t0 hload htrap hpwb
        hpc0 hrm hcs hst hbr hpc hrd hcm hnoj hs2 hmst hmval hpr hri hmrd hmwr hsec hlmv hdt hphw
    | readyJal _ _ _ _ hdecJ hopJ _ =>
      rw [hdec] at hdecJ; cases hdecJ; cases hopJ
    | stalledPureWb _ _ _ hdecS _ _ hrdEq _ _ _ =>
      rw [hdec] at hdecS; cases hdecS; cases hrdEq

/-! ## 3. Multi-Step `qPicoRv32` Stream Refinement Loop for `x25519_tput_1core_sg` -/

/-- Multi-step streaming `qPicoRv32` refinement dispatching `0x0F0E: ret` to
`jalr_0f0e_refines_stepCore_stream` and every other state to
`qPicoRv32_refines_stepCore_stream_explicit`. -/
theorem qPicoRv32_refines_x25519_stream (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 0 q core shared)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv core shared)
    (hInvOk : ∀ c sh, Inv c sh →
      c.trapped = true ∨
      (c.trapped = false ∧ c.pendingWb = none ∧ x25519Loaded sh ∧
        isX25519ValidPc c.pc = true ∧
        (∀ e : BioCoreEnv, x25519Loaded (stepCore 0 c sh e).2.1 ∧
          (c.pc ≠ 0x089C#32 → (stepCore 0 c sh e).2.2 = .stepped))))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 0 c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps 0 core shared stepEnvs
      runPicoCoreStream 0 q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel 0 q' core' shared' := by
  induction n generalizing q core shared t0 with
  | zero => exact ⟨0, [], q, Nat.le_refl 0, rfl, rfl, rfl, hrel⟩
  | succ m ih =>
    have hStep1 : ∃ (k1 tRd tWb : Nat) (q1 : PicoRv32State),
        k1 ≥ 1 ∧ t0 ≤ tRd ∧ tRd ≤ tWb ∧ tWb < t0 + k1 ∧
        let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
        let (c1, sh1, _) := stepCore 0 core shared e1
        runPicoCoreStream 0 q shared envs readys t0 k1 = (q1, sh1) ∧
        CoreBoundaryRel 0 q1 c1 sh1 := by
      rcases hInvOk core shared hInv0 with htr | ⟨hnt, hnp, hld, hv, hnx⟩
      · have hpre : ∀ t, StepPrecondStream 0 core shared (envs t) := fun _ => by
          unfold StepPrecondStream StepPrecond; simp [htr]
        obtain ⟨k1, tRd, tWb, q1, ⟨hk1, hlo, hmid, hhi, _⟩, hrun1, hrel1⟩ :=
          qPicoRv32_refines_stepCore_stream_explicit 0 q core shared envs readys t0
            (fun _ => hlive) hrel hpre
        exact ⟨k1, tRd, tWb, q1, hk1, hlo, hmid, hhi, hrun1, hrel1⟩
      · by_cases h0f : core.pc = 0x0F0E#32
        · exact jalr_0f0e_refines_stepCore_stream q core shared envs readys t0 hlive hld hnt hnp
            h0f hrel
        · have hpre : ∀ t, StepPrecondStream 0 core shared (envs t) := fun t =>
            stepPrecondStream_of_x25519ValidPc hld (hnx (envs t)).1 hnt hnp hv h0f
              (hnx (envs t)).2
          obtain ⟨k1, tRd, tWb, q1, ⟨hk1, hlo, hmid, hhi, _⟩, hrun1, hrel1⟩ :=
            qPicoRv32_refines_stepCore_stream_explicit 0 q core shared envs readys t0
              (fun _ => hlive) hrel hpre
          exact ⟨k1, tRd, tWb, q1, hk1, hlo, hmid, hhi, hrun1, hrel1⟩
    obtain ⟨k1, tRd, tWb, q1, hk1, hlo1, hmid1, hhi1, hrun1, hrel1⟩ := hStep1
    let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    let core1 := (stepCore 0 core shared e1).1
    let sh1 := (stepCore 0 core shared e1).2.1
    have hInv1 : Inv core1 sh1 := hInvNext core shared tRd tWb hInv0
    obtain ⟨K2, restEnvs, q2, hK2, hlen2, halign2, hrun2, hrel2⟩ :=
      ih q1 core1 sh1 (t0 + k1) hrel1 hInv1
    refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hlen2], ?_, ?_, hrel2⟩
    · refine ⟨k1, tRd, tWb, hk1, by omega, hlo1, hmid1, hhi1, rfl, ?_⟩
      rw [Nat.add_sub_cancel_left]; exact halign2
    · dsimp only [bioCoreSteps]
      rw [runPicoCoreStream_add, hrun1]; exact hrun2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
