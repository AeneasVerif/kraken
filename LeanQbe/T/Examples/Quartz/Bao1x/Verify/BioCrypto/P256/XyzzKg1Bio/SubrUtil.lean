/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrXyzzMadd
import Kraken.RISCV.Regs

/-!
# Stack Copy & FIFO2 Push Subroutines (`copy_w8`, `copy_w`, `push8_x18`, `0x15c..0x17a`)

Exact constant-time `XyzzExec` specifications for:
1. `copy_w` (`0x15e..0x16c`, `6 * n + 1` steps, 0 FIFO I/O) and `copy_w8` (`0x15c..0x16c`,
  50 steps):
   copies `n` consecutive stack words from `src` to disjoint `dst`.
2. `push8_x18` (`0x16c..0x17a`, 42 steps): pushes 8 consecutive stack words starting at `src`
   into empty `FIFO2` (`x18`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Instruction Specs, Static Checks & PC Traces -/

noncomputable def copyWLoopSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 (-1))⟩) ]

noncomputable def push8PostSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x9 .x9 (.int64 (-1))⟩) ]

private theorem util_checks :
    checkHalfSpecs 0x15c [(2, ⟨.ADDI .x12 .x0 (.int64 8)⟩)] = true ∧
    checkHalfSpecs 0x15e copyWLoopSpecs = true ∧
    checkHalfSpecs 0x168 [(2, ⟨.BNE .x12 .x0 (.int64 (-10))⟩)] = true ∧
    checkHalfSpecs 0x16a [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true ∧
    checkHalfSpecs 0x16c [(2, ⟨.ADDI .x9 .x0 (.int64 8)⟩)] = true ∧
    checkHalfSpecs 0x16e [(2, ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩)] = true ∧
    checkBioIoOp 0x170 2 (.ADD .x18 .x0 .x14) = true ∧
    checkHalfSpecs 0x172 push8PostSpecs = true ∧
    checkHalfSpecs 0x176 [(2, ⟨.BNE .x9 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfSpecs 0x178 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem util_pcs_pure :
    checkPcsValidPureFast [0x15c] = true ∧
    checkPcsValidPureFast (blockPcs 0x15e copyWLoopSpecs) = true ∧
    checkPcsValidPureFast [0x168] = true ∧
    checkPcsValidPureFast [0x16a] = true ∧
    checkPcsValidPureFast [0x16c] = true ∧
    checkPcsValidPureFast [0x16e] = true ∧
    checkPcsValidPureFast (blockPcs 0x172 push8PostSpecs) = true ∧
    checkPcsValidPureFast [0x176] = true ∧
    checkPcsValidPureFast [0x178] = true := by decide +kernel

/-- Repeat a PC list `n` times. -/
noncomputable def repeatPcs : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, _ => []
  | n + 1, ps => ps ++ repeatPcs n ps

theorem repeatPcs_length (n : Nat) (ps : List (BitVec 32)) :
    (repeatPcs n ps).length = n * ps.length := by
  induction n with
  | zero => simp [repeatPcs]
  | succ k ih => simp [repeatPcs, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

noncomputable def copyWIterPcs : List (BitVec 32) :=
  (blockPcs 0x15e copyWLoopSpecs).map (BitVec.ofNat 32) ++ [0x168#32]

noncomputable def copyWPcs (n : Nat) : List (BitVec 32) :=
  repeatPcs n copyWIterPcs ++ [0x16a#32]

noncomputable def copyW8Pcs : List (BitVec 32) :=
  [0x15c#32] ++ copyWPcs 8

noncomputable def push8IterPcs : List (BitVec 32) :=
  [0x16e#32, 0x170#32] ++ (blockPcs 0x172 push8PostSpecs).map (BitVec.ofNat 32) ++ [0x176#32]

noncomputable def push8X18Pcs : List (BitVec 32) :=
  [0x16c#32] ++ repeatPcs 8 push8IterPcs ++ [0x178#32]

theorem copyWPcs_length (n : Nat) : (copyWPcs n).length = 6 * n + 1 := by
  simp only [copyWPcs, List.length_append, repeatPcs_length, List.length_cons, List.length_nil]
  have h1 : copyWIterPcs.length = 6 := by decide
  rw [h1]; omega

theorem copyW8Pcs_length : copyW8Pcs.length = 50 := by
  simp only [copyW8Pcs, List.length_append, List.length_cons, List.length_nil, copyWPcs_length]

theorem push8X18Pcs_length : push8X18Pcs.length = 42 := by
  simp only [push8X18Pcs, List.length_append, repeatPcs_length, List.length_cons, List.length_nil]
  have h1 : push8IterPcs.length = 5 := by decide
  rw [h1]

/-! ## 2. `copy_w` (`0x15e..0x16c`) & `copy_w8` (`0x15c..0x16c`) -/

theorem bv32_add4_slot (k : Nat) :
    0x0efc#32 + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
      0x0efc#32 + BitVec.ofNat 32 (4 * (k + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 := by decide
  rw [h4, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem bv32_sub1_nat (n : Nat) :
    BitVec.ofNat 32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
  have h0 : BitVec.ofNat 32 1 + (-1#32) = 0#32 := by decide
  rw [hm1, BitVec.ofNat_add, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem util_copyW_loop_ct : ∀ (n : Nat) {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst src : Nat},
    1 ≤ n → (hdst : dst + n ≤ 65) → (hsrc : src + n ≤ 65) → (dst + n ≤ src ∨ src + n ≤ dst) →
    regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) →
    regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src) →
    regs.get .x12 = BitVec.ofNat 32 n →
    ∃ regs₁ L,
      (∀ r : Reg, r = .x2 ∨ r = .x1 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs n copyWIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x15e⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst (stackSlice st src n hsrc)), {}⟩,
          Int64.ofNat 0x16a⟩ L
  | 0, _, _, _, _, h1, _, _, _, _, _, _ => by omega
  | k + 1, regs, st, dst, src, _, hdst, hsrc, hdisj, h10, h11, h12 => by
    have hc := util_checks
    have hp := util_pcs_pure
    have hbdS := stackAddr_bounds src 0 0 rfl (by omega)
    have hidxS := stackAddr_idx src 0 0 rfl (by omega)
    have hbdD := stackAddr_bounds dst 0 0 rfl (by omega)
    have hidxD := stackAddr_idx dst 0 0 rfl (by omega)
    have hdstAdd := bv32_add4_slot dst
    have hsrcAdd := bv32_add4_slot src
    have hsub1 := bv32_sub1_nat k
    obtain ⟨w, hw⟩ : ∃ v, st ⟨src + 0, by omega⟩ = v := ⟨_, rfl⟩
    let st1 := stackSet st ⟨dst + 0, by omega⟩ w
    have hrun1 : ∃ r1 L1,
        execPureBlock regs st 0x15e copyWLoopSpecs = some (r1, st1, L1) ∧
        r1.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (dst + 1)) ∧
        r1.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + 1)) ∧
        r1.get .x12 = BitVec.ofNat 32 k ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 → r1.get r = regs.get r) := by
      simp only [copyWLoopSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
        RegFile.get_set_of_ne, h10, h11, h12, hbdS, hidxS, hbdD, hidxD, hw, hdstAdd, hsrcAdd,
        hsub1, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceDIte]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r hr => ?_⟩
      rcases hr with rfl | rfl <;> simp [RegFile.get_set_of_ne]
    obtain ⟨r1, L1, hex1, h1_10, h1_11, h1_12, hp1⟩ := hrun1
    have hbytes : instrsBytes copyWLoopSpecs = 10 := by decide
    have hleak1 := execPureBlock_leak_spec (by rw [hbytes]; decide) hp.2.1 hex1
    have hct1 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hbytes]; decide) hc.2.1 hex1)
      rfl (by rw [show 0x15e + instrsBytes copyWLoopSpecs = 0x168 by rw [hbytes]]) rfl
    have hfd168 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.1).1
    have hne : decide (r1.get .x12 ≠ r1.get .x0) = decide (k ≠ 0) := by
      rw [h1_12, RegFile.get_x0]
      by_cases hk : k = 0
      · subst hk; decide
      · simp only [hk, ne_eq, not_false_eq_true, decide_true]
        have hlt : k < 2 ^ 32 := by omega
        exact decide_eq_true (fun h => hk (by
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
          exact this))
    have hbr := ct_step_branch (d := ⟨r1, mkXyzzKgMem st1, {}⟩) (tgt := 0x15e)
      (taken := decide (k ≠ 0)) (by decide) (by decide) (by decide) hfd168
      (Or.inr (Or.inl ⟨.x12, .x0, -10, rfl, hne, by decide⟩))
    have hbrP : checkLeakValidPure [.fetch 0x168#32 2, .branch (decide (k ≠ 0))] = true :=
      checkLeakValidPure_of_fetch_mem hp.2.2.1 (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    cases k with
    | zero =>
      have hbr' : CtReach ⟨⟨r1, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x168⟩
          ⟨⟨r1, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x16a⟩
          [.fetch 0x168#32 2, .branch (decide ((0 : Nat) ≠ 0))] :=
        ctReach_cast hbr rfl rfl rfl
      have hstEq : st1 = stackWriteSlice st dst (stackSlice st src 1 hsrc) := by
        funext i
        unfold st1 stackSet stackWriteSlice
        have hlen : (stackSlice st src 1 hsrc).length = 1 := stackSlice_length ..
        by_cases hi : i.val = dst
        · have hfin : i = ⟨dst + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hcond : dst ≤ i.val ∧ i.val < dst + (stackSlice st src 1 hsrc).length := by omega
          rw [dite_eq_left hcond]
          simp only [hfin, ↓reduceIte]
          rw [show (stackSlice st src 1 hsrc)[(⟨dst + 0, by omega⟩ : Fin 65).val - dst]'(by omega) =
            (stackSlice st src 1 hsrc)[0]'(by omega) by simp]
          rw [stackSlice_getElem _ _ _ _ (by omega), ← hw]
        · have hfin : i ≠ ⟨dst + 0, by omega⟩ := fun h => hi (by
            have := congrArg Fin.val h; dsimp only at this; omega)
          have hcond : ¬ (dst ≤ i.val ∧ i.val < dst + (stackSlice st src 1 hsrc).length) := by omega
          rw [dite_eq_right hcond]
          simp only [hfin, ↓reduceIte]
      refine ⟨r1, L1 ++ [.fetch 0x168#32 2, .branch (decide ((0 : Nat) ≠ 0))], hp1, ?_, ?_,
        ctReach_cast (hct1.trans hbr') rfl (by rw [hstEq]) rfl⟩
      · rw [checkLeakValidPure_append, hleak1.1, hbrP]; rfl
      · rw [fetchPcsOfLeak_append, hleak1.2.1]
        simp only [repeatPcs, copyWIterPcs, fetchPcsOfLeak, List.append_nil]
    | succ m =>
      have hbr' : CtReach ⟨⟨r1, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x168⟩
          ⟨⟨r1, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x15e⟩
          [.fetch 0x168#32 2, .branch (decide (m + 1 ≠ 0))] :=
        ctReach_cast hbr rfl (by simp) rfl
      obtain ⟨r2, L2, hp2, hL2p, hL2pcs, hct2⟩ :=
        util_copyW_loop_ct (m + 1) (regs := r1) (st := st1) (dst := dst + 1) (src := src + 1)
          (by omega) (by omega) (by omega) (by omega) h1_10 h1_11 h1_12
      have hstEq : stackWriteSlice st1 (dst + 1) (stackSlice st1 (src + 1) (m + 1) (by omega)) =
          stackWriteSlice st dst (stackSlice st src (m + 2) hsrc) := by
        have hlen1 : (stackSlice st1 (src + 1) (m + 1) (by omega)).length = m + 1 :=
          stackSlice_length ..
        have hlen2 : (stackSlice st src (m + 2) hsrc).length = m + 2 := stackSlice_length ..
        funext i
        unfold stackWriteSlice
        by_cases hi0 : i.val = dst
        · have hno : ¬ (dst + 1 ≤ i.val ∧
              i.val < dst + 1 + (stackSlice st1 (src + 1) (m + 1) (by omega)).length) := by omega
          have hyes : dst ≤ i.val ∧
              i.val < dst + (stackSlice st src (m + 2) hsrc).length := by omega
          rw [dite_eq_right hno, dite_eq_left hyes]
          have hfin : i = ⟨dst + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [st1, stackSet, hfin, ↓reduceIte]
          rw [stackSlice_getElem _ _ _ _ (by omega)]
          exact hw.symm.trans (congrArg st (Fin.ext (by dsimp only; omega)))
        · by_cases hiR : dst + 1 ≤ i.val ∧ i.val < dst + (m + 2)
          · have h1 : dst + 1 ≤ i.val ∧
                i.val < dst + 1 + (stackSlice st1 (src + 1) (m + 1) (by omega)).length := by omega
            have h2 : dst ≤ i.val ∧
                i.val < dst + (stackSlice st src (m + 2) hsrc).length := by omega
            rw [dite_eq_left h1, dite_eq_left h2]
            rw [stackSlice_getElem _ _ _ _ (by omega), stackSlice_getElem _ _ _ _ (by omega)]
            have hneD : (⟨src + 1 + (i.val - (dst + 1)), by omega⟩ : Fin 65) ≠
                ⟨dst + 0, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp only [st1, stackSet, hneD, ↓reduceIte]
            exact congrArg st (Fin.ext (by dsimp only; omega))
          · have h1 : ¬ (dst + 1 ≤ i.val ∧
                i.val < dst + 1 + (stackSlice st1 (src + 1) (m + 1) (by omega)).length) := by omega
            have h2 : ¬ (dst ≤ i.val ∧
                i.val < dst + (stackSlice st src (m + 2) hsrc).length) := by omega
            rw [dite_eq_right h1, dite_eq_right h2]
            have hneD : i ≠ ⟨dst + 0, by omega⟩ := fun h => hi0 (by
              have := congrArg Fin.val h; dsimp only at this; omega)
            simp only [st1, stackSet, hneD, ↓reduceIte]
      refine ⟨r2, (L1 ++ [.fetch 0x168#32 2, .branch (decide (m + 1 ≠ 0))]) ++ L2,
        fun r hr => (hp2 r hr).trans (hp1 r hr), ?_, ?_,
        ctReach_cast ((hct1.trans hbr').trans hct2) rfl (by rw [hstEq]) rfl⟩
      · rw [checkLeakValidPure_append, checkLeakValidPure_append, hleak1.1, hbrP, hL2p]; rfl
      · rw [fetchPcsOfLeak_append, fetchPcsOfLeak_append, hleak1.2.1, hL2pcs]
        simp only [repeatPcs, copyWIterPcs, fetchPcsOfLeak, List.append_assoc]

/-- Full `XyzzExec` spec for `copy_w(a0=dst, a1=src, a2=n)` (`0x15e..0x16c`, `6*n + 1` steps,
0 FIFO I/O, 100% CT). -/
theorem copyW_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {dst src n raPc : Nat}
    (hn : 1 ≤ n) (hdst : dst + n ≤ 65) (hsrc : src + n ≤ 65)
    (hdisj : dst + n ≤ src ∨ src + n ≤ dst)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x15e)
    (h10 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (h11 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (h12 : regs.get .x12 = BitVec.ofNat 32 n)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ c₁ sh₁ regs₁,
      (∀ clks : List (BitVec 30), clks.length = 6 * n + 1 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] (copyWPcs n)) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst (stackSlice st src n hsrc)) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  have hc := util_checks
  have hp := util_pcs_pure
  obtain ⟨r1, L1, hp1, hL1p, hL1pcs, hct1⟩ := util_copyW_loop_ct n hn hdst hsrc hdisj h10 h11 h12
  have hfd16a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.1).1
  have hra1 : r1.get .x1 = BitVec.ofNat 32 raPc := by rw [hp1 .x1 (Or.inr rfl), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r1, mkXyzzKgMem (stackWriteSlice st dst (stackSlice st src n hsrc)), {}⟩)
      (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      hfd16a hra1)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP : checkLeakValidPure [.fetch 0x16a#32 2, .jalr (BitVec.ofNat 32 raPc)] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hLp : checkLeakValidPure (L1 ++ [.fetch 0x16a#32 2, .jalr (BitVec.ofNat 32 raPc)]) = true :=
    by
    rw [checkLeakValidPure_append, hL1p, hRetP]; rfl
  have hPcs : fetchPcsOfLeak (L1 ++ [.fetch 0x16a#32 2, .jalr (BitVec.ofNat 32 raPc)]) =
      copyWPcs n := by
    rw [fetchPcsOfLeak_append, hL1pcs]; rfl
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ :=
    xyzzExec_of_ctReach hrel₀ (hct1.trans hctRet) hLp hraLt hraEv
  refine ⟨c₁, sh₁, r1, fun clks hcl => ?_, hrel₁, hp1, hfif₁⟩
  rw [← hPcs]
  exact hEx clks (by rw [hPcs, copyWPcs_length]; exact hcl)

/-- Full `XyzzExec` spec for `copy_w8(a0=dst, a1=src)` (`0x15c..0x16c`, 50 steps, 0 FIFO I/O). -/
theorem copyW8_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {dst src raPc : Nat}
    (hdst : dst + 8 ≤ 65) (hsrc : src + 8 ≤ 65) (hdisj : dst + 8 ≤ src ∨ src + 8 ≤ dst)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x15c)
    (h10 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (h11 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ c₁ sh₁ regs₁,
      (∀ clks : List (BitVec 30), clks.length = 50 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] copyW8Pcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst (stackSlice st src 8 hsrc)) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  have hc := util_checks
  have hp := util_pcs_pure
  have hx15c : execPureBlock regs st 0x15c [(2, ⟨.ADDI .x12 .x0 (.int64 8)⟩)] =
      some (regs.set .x12 8#32, st, [.fetch 0x15c#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, List.append_nil]; rfl
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x15e) hrel₀
    (by decide) (by decide) (by decide) (by decide) hc.1 hp.1 hx15c
  obtain ⟨c₁, sh₁, r₁, eB, rel₁, pr₁, fif₁⟩ := copyW_exec (n := 8) (by decide) hdst hsrc hdisj
    hraLt hraEv relA (by simp [RegFile.get_set_of_ne, h10])
    (by simp [RegFile.get_set_of_ne, h11]) (by simp [RegFile.get_set_same])
    (by simp [RegFile.get_set_of_ne, hra])
  exact ⟨c₁, sh₁, r₁,
    fun clks hcl => by
      simpa only [copyW8Pcs, blockPcs, List.map,
        List.nil_append] using xyzz_seq_exec eA eB clks hcl,
    rel₁, fun r hr => by rw [pr₁ r hr]; rcases hr with rfl | rfl <;> simp [RegFile.get_set_of_ne],
    by rw [fif₁, fifA]⟩

/-! ## 3. `push8_x18` (`0x16c..0x17a`, 42 steps) -/

private theorem push8_loop_exec : ∀ (n : Nat) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {src : Nat} {preF2 : List (BitVec 32)},
    1 ≤ n → (hsrc : src + n ≤ 65) → preF2.length + n ≤ 8 →
    XyzzRel c₀ sh₀ regs st 0x16e →
    regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * src) →
    regs.get .x9 = BitVec.ofNat 32 n →
    (sh₀.fifos.get 2).entries = preF2 →
    ∃ c₁ sh₁ regs₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 5 * n →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops (repeatPcs n push8IterPcs)) ∧
      XyzzRel c₁ sh₁ regs₁ st 0x178 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x13 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 2).entries = preF2 ++ stackSlice st src n hsrc ∧
      (∀ fid : FifoId, fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid)
  | 0, _, _, _, _, _, _, h1, _, _, _, _, _, _ => by omega
  | k + 1, c₀, sh₀, regs, st, src, preF2, _, hsrc, hcap, hrel₀, h10, h9, hf2 => by
    have hc := util_checks
    have hp := util_pcs_pure
    have hbd := stackAddr_bounds src 0 0 rfl (by omega)
    have hidx := stackAddr_idx src 0 0 rfl (by omega)
    obtain ⟨w, hw⟩ : ∃ v, st ⟨src + 0, by omega⟩ = v := ⟨_, rfl⟩
    -- `0x16e`: `lw a4, 0(a0)`
    have hx16e : execPureBlock regs st 0x16e
        [(2, ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩)] =
        some (regs.set .x14 w, st, [.fetch 0x16e#32 2,
          .load (0x0efc#32 + BitVec.ofNat 32 (4 * src) +
          (0 : Int64).toBitVec.setWidth 32) .W32]) := by
      simp only [execPureBlock, execPureOp, h10, hbd, hidx, hw, and_self, ↓reduceDIte,
        List.append_nil, List.cons_append, List.nil_append]
    obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x170) hrel₀
      (by decide) (by decide) (by decide) (by decide) hc.2.2.2.2.2.1 hp.2.2.2.2.2.1 hx16e
    -- `0x170`: `mv x18, a4`
    have hf2A : (shA.fifos.get 2).entries = preF2 := by rw [fifA, hf2]
    obtain ⟨cB, shB, eB, relB, hf2B, hoB⟩ := xyzz_fifoPush_ex (fid := 2) hc.2.2.2.2.2.2.1
      (by decide) (by decide) relA (by simp only [hf2A, bioFifoDepth]; omega)
    have hf2B' : (shB.fifos.get 2).entries = preF2 ++ [w] := by
      rw [hf2B, hf2A, RegFile.get_set_same _ (by decide)]
    -- `0x172..0x178`: `addi a0, a0, 4`; `addi s1, s1, -1`; `bnez s1, 0x16e`
    have h10A : (regs.set .x14 w).get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * src) := by
      simp [RegFile.get_set_of_ne, h10]
    have h9A : (regs.set .x14 w).get .x9 = BitVec.ofNat 32 (k + 1) := by
      simp [RegFile.get_set_of_ne, h9]
    have hadd4 := bv32_add4_slot src
    have hsub1 := bv32_sub1_nat k
    have hrunPost : ∃ rC LC,
        execPureBlock (regs.set .x14 w) st 0x172 push8PostSpecs = some (rC, st, LC) ∧
        rC.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + 1)) ∧
        rC.get .x9 = BitVec.ofNat 32 k ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x13 → rC.get r = regs.get r) := by
      simp only [push8PostSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne,
        h10A, h9A, hadd4, hsub1, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r hr => ?_⟩
      rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
    obtain ⟨rC, LC, hexC, hC10, hC9, hpC⟩ := hrunPost
    have hpostBytes : instrsBytes push8PostSpecs = 4 := by decide
    have hleakC := execPureBlock_leak_spec (by rw [hpostBytes]; decide) hp.2.2.2.2.2.2.1 hexC
    have hctC := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hpostBytes]; decide)
        hc.2.2.2.2.2.2.2.1 hexC)
      rfl (by rw [show 0x172 + instrsBytes push8PostSpecs = 0x176 by rw [hpostBytes]]) rfl
    have hfd176 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.2.2.2.2.1).1
    have hne : decide (rC.get .x9 ≠ rC.get .x0) = decide (k ≠ 0) := by
      rw [hC9, RegFile.get_x0]
      by_cases hk : k = 0
      · subst hk; decide
      · simp only [hk, ne_eq, not_false_eq_true, decide_true]
        have hlt : k < 2 ^ 32 := by omega
        exact decide_eq_true (fun h => hk (by
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
          exact this))
    have hbr := ct_step_branch (d := ⟨rC, mkXyzzKgMem st, {}⟩) (tgt := 0x16e)
      (taken := decide (k ≠ 0)) (by decide) (by decide) (by decide) hfd176
      (Or.inr (Or.inl ⟨.x9, .x0, -8, rfl, hne, by decide⟩))
    have hbrP : checkLeakValidPure [.fetch 0x176#32 2, .branch (decide (k ≠ 0))] = true :=
      checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2.2.2.1 (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    have hLpC : checkLeakValidPure (LC ++ [.fetch 0x176#32 2, .branch (decide (k ≠ 0))]) = true :=
      by
      rw [checkLeakValidPure_append, hleakC.1, hbrP]; rfl
    have hPcsC : fetchPcsOfLeak (LC ++ [.fetch 0x176#32 2, .branch (decide (k ≠ 0))]) =
        (blockPcs 0x172 push8PostSpecs).map (BitVec.ofNat 32) ++ [0x176#32] := by
      rw [fetchPcsOfLeak_append, hleakC.2.1]; rfl
    cases k with
    | zero =>
      have hbr' : CtReach ⟨⟨rC, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x176⟩
          ⟨⟨rC, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x178⟩
          [.fetch 0x176#32 2, .branch (decide ((0 : Nat) ≠ 0))] :=
        ctReach_cast hbr rfl rfl rfl
      obtain ⟨cD, shD, eD, relD, fifD⟩ := xyzzExec_of_ctReach relB (hctC.trans hbr') hLpC
        (by decide) (by decide)
      have eD' : ∀ clks : List (BitVec 30), clks.length = 3 →
          XyzzExec cB shB clks cD shD []
            ((blockPcs 0x172 push8PostSpecs).map (BitVec.ofNat 32) ++ [0x176#32]) :=
              fun clks hcl => by
        rw [← hPcsC]; exact eD clks (by rw [hPcsC]; exact hcl)
      have hEx1 := xyzz_seq_exec (xyzz_seq_exec eA (xyzz_one_exec eB)) eD'
      have hSl1 : stackSlice st src 1 hsrc = [w] := by
        apply List.ext_getElem (by rw [stackSlice_length]; rfl)
        intro i hi _
        rw [stackSlice_length] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [stackSlice_getElem _ _ _ _ (by omega), ← hw]
        rfl
      exact ⟨cD, shD, rC, _,
        fun clks hcl => by
          simpa only [repeatPcs, push8IterPcs, blockPcs, List.map, List.nil_append,
            List.append_nil, List.append_assoc, List.cons_append] using hEx1 clks hcl,
        relD, hpC, by rw [fifD, hf2B', hSl1],
        fun fid h2 => by rw [fifD, hoB fid h2, fifA]⟩
    | succ m =>
      have hbr' : CtReach ⟨⟨rC, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x176⟩
          ⟨⟨rC, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x16e⟩
          [.fetch 0x176#32 2, .branch (decide (m + 1 ≠ 0))] :=
        ctReach_cast hbr rfl (by simp) rfl
      obtain ⟨cD, shD, eD, relD, fifD⟩ := xyzzExec_of_ctReach relB (hctC.trans hbr') hLpC
        (by decide) (by decide)
      have eD' : ∀ clks : List (BitVec 30), clks.length = 3 →
          XyzzExec cB shB clks cD shD []
            ((blockPcs 0x172 push8PostSpecs).map (BitVec.ofNat 32) ++ [0x176#32]) :=
              fun clks hcl => by
        rw [← hPcsC]; exact eD clks (by rw [hPcsC]; exact hcl)
      have hf2D : (shD.fifos.get 2).entries = preF2 ++ [w] := by rw [fifD, hf2B']
      obtain ⟨cE, shE, rE, _, eE, relE, hpE, hf2E, hoE⟩ :=
        push8_loop_exec (m + 1) (src := src + 1) (preF2 := preF2 ++ [w])
          (by omega) (by omega) (by simp; omega) relD hC10 hC9 hf2D
      have hSlCons : w :: stackSlice st (src + 1) (m + 1) (by omega) =
          stackSlice st src (m + 2) hsrc := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro i hi _
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [stackSlice_getElem _ _ _ _ (by omega), ← hw]
        | succ t =>
          simp only [List.getElem_cons_succ]
          rw [stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega),
            stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega)]
          exact congrArg st (Fin.ext (by dsimp only; omega))
      have hExAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec eA (xyzz_one_exec eB)) eD') eE
      have hPcsEq : (((blockPcs 0x16e [(2, ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩)]).map
          (BitVec.ofNat 32) ++ [0x170#32]) ++
          ((blockPcs 0x172 push8PostSpecs).map (BitVec.ofNat 32) ++ [0x176#32])) ++
          repeatPcs (m + 1) push8IterPcs =
          repeatPcs (m + 2) push8IterPcs := by
        rw [show repeatPcs (m + 2) push8IterPcs = push8IterPcs ++ repeatPcs (m +
          1) push8IterPcs from
          rfl]
        simp only [push8IterPcs, blockPcs, List.map, push8PostSpecs, List.cons_append,
          List.nil_append]
      exact ⟨cE, shE, rE, _,
        fun clks hcl => by
          have hcl' : clks.length = 1 + 1 + 3 + 5 * (m + 1) := by omega
          rw [← hPcsEq]
          exact hExAll clks hcl',
        relE, fun r hr => (hpE r hr).trans (hpC r hr),
        by rw [hf2E, List.append_assoc, ← hSlCons]; rfl,
        fun fid h2 => by rw [hoE fid h2, fifD, hoB fid h2, fifA]⟩

/-- Full `XyzzExec` spec for `push8_x18(a0 = src)` (`0x16c..0x17a`, 42 steps): pushes 8 stack words
starting at `src` into empty `FIFO2` (`x18`), preserving `st`, `sp`, `ra`, `a3`, and `FIFO0/1/3`. -/
theorem push8X18_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {src raPc : Nat}
    (hsrc : src + 8 ≤ 65) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x16c)
    (h10 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 42 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops push8X18Pcs) ∧
      XyzzRel c₁ sh₁ regs₁ st raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x13 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 2).entries = stackSlice st src 8 hsrc ∧
      (∀ fid : FifoId, fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hc := util_checks
  have hp := util_pcs_pure
  have hx16c : execPureBlock regs st 0x16c [(2, ⟨.ADDI .x9 .x0 (.int64 8)⟩)] =
      some (regs.set .x9 8#32, st, [.fetch 0x16c#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, List.append_nil]; rfl
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x16e) hrel₀
    (by decide) (by decide) (by decide) (by decide) hc.2.2.2.2.1 hp.2.2.2.2.1 hx16c
  obtain ⟨cB, shB, rB, _, eB, relB, hpB, hf2B, hoB⟩ :=
    push8_loop_exec 8 (src := src) (preF2 := []) (by decide) hsrc (by decide) relA
      (by simp [RegFile.get_set_of_ne, h10]) (by simp [RegFile.get_set_same]) (by rw [fifA, hf2])
  obtain ⟨cC, shC, eC, relC, fifC⟩ := xyzz_exec_ret (pc := 0x178) (by decide) (by decide)
    hraLt hraEv hc.2.2.2.2.2.2.2.2.2 hp.2.2.2.2.2.2.2.2 relB
    (by rw [hpB .x1 (by simp), RegFile.get_set_of_ne _ (by decide), hra])
  have hExAll := xyzz_seq_exec (xyzz_seq_exec eA eB) eC
  exact ⟨cC, shC, rB, _,
    fun clks hcl => by
      simpa only [push8X18Pcs, blockPcs, List.map, List.nil_append, List.append_nil,
        List.append_assoc] using hExAll clks hcl,
    relC,
    fun r hr => by
      rw [hpB r hr]; rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne],
    by rw [fifC, hf2B, List.nil_append],
    fun fid h2 => by rw [fifC, hoB fid h2, fifA]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
