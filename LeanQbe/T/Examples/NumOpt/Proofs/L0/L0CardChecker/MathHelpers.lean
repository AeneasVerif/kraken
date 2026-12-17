/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.MathHelpers`: Pure `L0C1` Duality, SOS1, Pool & Sizing Lemmas

Pure (`<= std3`, zero C0 stepping, zero `maxHeartbeats` overrides) mathematical & wire-layout
lemmas shared across all `Proofs/L0/L0CardChecker/*` leaves and `Proc/L0CardChecker.lean`:
1. `l0c1ProbBytesSize` / `l0c1WorkBytes` sizing bounds and bidirectional `BWN1` buffer split.
2. Exact `decodeProbWords` equality with `ValidatedL0C1Prob`.
3. Unified `L0C1Node` weak duality (`l0c1_node_weak_duality`) covering `FIXED0`, `FIXED1`,
   `UNDEC`, `COMP_DISTINCT` cluster-max, and SOS1 `MUST_PICK` group bonus/excess, plus
   `l0c1_screen_fix0_sound`.
4. `L0C1PoolInv` preservation transitions (init, tile flush, branch, SOS1, infeasibility,
   collapse, buffer, screen, pool insert/update) and end-of-replay Rashomon / Global-Opt /
   Min-Effect bridges directly citing `Spec/L0/L0TopMPool.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

public section

/-! ## 1. Sizing, List-Slice & Wire-Split Helpers -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by rw [r_two_eq, Rat.add_mul, Rat.one_mul]
private theorem r_sq_sub (a b : Rat) : (a - b) * (a - b) = a * a + ((-2) * (a * b) + b * b) := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_mul, r_two_mul]
  ac_rfl
private theorem r_half_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]
private theorem r_max_sub_max (x μ : Rat) :
    max (0 : Rat) (x - μ) - max (0 : Rat) (μ - x) = x - μ := by
  change (if (0 : Rat) ≤ x - μ then x - μ else 0) -
         (if (0 : Rat) ≤ μ - x then μ - x else 0) = x - μ
  by_cases h1 : (0 : Rat) ≤ x - μ
  · have hle : μ ≤ x := r_le_of_sub_nn h1
    by_cases h2 : (0 : Rat) ≤ μ - x
    · have heq : x = μ := Rat.le_antisymm (r_le_of_sub_nn h2) hle
      rw [ite_eq_left h1, ite_eq_left h2, heq, Rat.sub_self, Rat.sub_self]
    · rw [ite_eq_left h1, ite_eq_right h2, r_sub_zero]
  · have h2 : (0 : Rat) ≤ μ - x :=
      r_sub_nn (Rat.le_of_lt (Rat.not_le.mp fun hx => h1 (r_sub_nn hx)))
    rw [ite_eq_right h1, ite_eq_left h2, Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_max0_eq_of_le {a : Rat} (h : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; rw [ite_eq_left h]
private theorem r_max0_eq_zero {a : Rat} (h : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0
  by_cases h0 : (0 : Rat) ≤ a
  · rw [ite_eq_left h0, Rat.le_antisymm h h0]
  · rw [ite_eq_right h0]
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_wd_combine
    {res fit pen lam1 c1 muK muA dotB fitErr f1Err fSum ubSum mpPen : Rat}
    (hsq : res - fit = fitErr - dotB)
    (hsplit : pen - lam1 + c1 + muA - dotB = f1Err - fSum)
    (hfit : 0 ≤ fitErr) (hmu : 0 ≤ muK - muA) (hf1 : 0 ≤ f1Err)
    (hfLe : fSum ≤ ubSum - mpPen) :
    fit - muK + lam1 + mpPen - (c1 + ubSum) ≤ res + pen := by
  apply r_le_of_sub_nn
  have hdiff : (res + pen) - (fit - muK + lam1 + mpPen - (c1 + ubSum)) =
      fitErr + (muK - muA) + f1Err + ((ubSum - mpPen) - fSum) := by
    have h1 : (res + pen) - (fit - muK + lam1 + mpPen - (c1 + ubSum)) =
        (res - fit) + (pen - lam1 + c1 + muA - dotB) + dotB + (muK - muA) +
          (ubSum - mpPen) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show res + -fit + (pen + -lam1 + c1 + muA + -dotB) + dotB + (muK + -muA) +
            (ubSum + -mpPen) =
          (res + pen + (-fit + muK + -lam1 + -mpPen + (c1 + ubSum))) +
            (dotB + -dotB) + (muA + -muA) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
    rw [h1, hsq, hsplit]
    simp only [Rat.sub_eq_add_neg]
    rw [show fitErr + -dotB + (f1Err + -fSum) + dotB + (muK + -muA) + (ubSum + -mpPen) =
        fitErr + (muK + -muA) + f1Err + (ubSum + -mpPen + -fSum) + (dotB + -dotB) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [hdiff]
  have hA := r_add_le hfit hmu; rw [Rat.add_zero] at hA
  have hB := r_add_le hA hf1; rw [Rat.add_zero] at hB
  have hC := r_add_le hB (r_sub_nn hfLe); rwa [Rat.add_zero] at hC

theorem list_getD_take_lt {α : Type} (xs : List α) (k i : Nat) (d : α) (hi : i < k) :
    (xs.take k).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem list_getD_drop_eq {α : Type} (xs : List α) (k i : Nat) (d : α) :
    (xs.drop k).getD i d = xs.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem l0c1ProbBytesSize_eq_of_valid {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0c1MaxP) :
    l0c1ProbBytesSize n p 0 = bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40 := by
  unfold l0c1ProbBytesSize bwenMaxDim l0c1MaxP at *
  have hf : (n == 0 || p == 0 || n > 1048576 || p > 16384 || (0 : Nat) != 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.not_lt_of_le hnM⟩, Nat.not_lt_of_le hpM⟩,
      by decide⟩
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem l0c1ProbBytesSize_lt_2_60 (n p ng : Nat) :
    l0c1ProbBytesSize n p ng < 2 ^ 60 := by
  unfold l0c1ProbBytesSize bwenMaxDim l0c1MaxP bwenWireHdrBytes
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or] at h
    have hn : n ≤ 1048576 := Nat.not_lt.mp h.1.1.2
    have hp : p ≤ 16384 := Nat.not_lt.mp h.1.2
    have hnp : n * p ≤ 1048576 * 16384 := Nat.mul_le_mul hn hp
    have hle : 64 + n * p * 8 + n * 8 + p * 40 ≤
        64 + 1048576 * 16384 * 8 + 1048576 * 8 + 16384 * 40 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hnp) 64)
        (Nat.mul_le_mul_right 8 hn)) (Nat.mul_le_mul_right 40 hp)
    exact Nat.lt_of_le_of_lt hle (by decide)

theorem l0c1WorkBytes_eq_of_valid {n p M maxD : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0c1MaxP)
    (hM1 : 1 ≤ M) (hMM : M ≤ l0c1MaxM) (hd1 : 1 ≤ maxD) (hdM : maxD ≤ p + 2) :
    l0c1WorkBytes n p M maxD =
      let stride := bwenAlign8 p
      bwenOutHdrBytes + M * 8 + M * p * 8 + bwenAlign8 80 + bwenAlign8 312 +
      2 * n * 8 + p * 8 + stride + maxD * stride + maxD * 8 +
      l0c1TileB * stride + l0c1TileB * n * 8 + 128 * 8 + 32 * 8 +
      l0c1TileB * p * 8 + l0c1TileB * 64 * 16 + p * 8 + p * 8 := by
  unfold l0c1WorkBytes bwenMaxDim l0c1MaxP l0c1MaxM at *
  have hf : (n == 0 || p == 0 || M == 0 || maxD == 0 ||
      n > 1048576 || p > 16384 || M > 64 || maxD > p + 2) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.ne_of_gt hM1⟩, Nat.ne_of_gt hd1⟩,
      Nat.not_lt_of_le hnM⟩, Nat.not_lt_of_le hpM⟩, Nat.not_lt_of_le hMM⟩, Nat.not_lt_of_le hdM⟩
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem l0c1WorkBytes_lt_2_50 (n p M maxD : Nat) :
    l0c1WorkBytes n p M maxD < 2 ^ 50 := by
  unfold l0c1WorkBytes bwenMaxDim l0c1MaxP l0c1MaxM bwenOutHdrBytes bwenAlign8
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have hn : n ≤ 1048576 := Nat.not_lt.mp h.1.1.1.2
    have hp : p ≤ 16384 := Nat.not_lt.mp h.1.1.2
    have hM : M ≤ 64 := Nat.not_lt.mp h.1.2
    have hd : maxD ≤ p + 2 := Nat.not_lt.mp h.2
    have hdB : maxD ≤ 16386 := Nat.le_trans hd (Nat.add_le_add_right hp 2)
    have hMp : M * p ≤ 64 * 16384 := Nat.mul_le_mul hM hp
    have hst : (p + 7) / 8 * 8 ≤ 16392 :=
      Nat.le_trans (Nat.div_mul_le_self (p + 7) 8)
        (Nat.le_trans (Nat.add_le_add_right hp 7) (by decide))
    have hds : maxD * ((p + 7) / 8 * 8) ≤ 16386 * 16392 := Nat.mul_le_mul hdB hst
    dsimp only
    have hle :
        64 + M * 8 + M * p * 8 + (80 + 7) / 8 * 8 + (312 + 7) / 8 * 8 + 2 * n * 8 + p * 8 +
          (p + 7) / 8 * 8 + maxD * ((p + 7) / 8 * 8) + maxD * 8 + l0c1TileB * ((p + 7) / 8 * 8) +
          l0c1TileB * n * 8 + 128 * 8 + 32 * 8 + l0c1TileB * p * 8 + l0c1TileB * 64 * 16 +
          p * 8 + p * 8 ≤
        64 + 64 * 8 + 64 * 16384 * 8 + (80 + 7) / 8 * 8 + (312 + 7) / 8 * 8 + 2 * 1048576 * 8 +
          16384 * 8 + 16392 + 16386 * 16392 + 16386 * 8 + l0c1TileB * 16392 +
          l0c1TileB * 1048576 * 8 + 128 * 8 + 32 * 8 + l0c1TileB * 16384 * 8 +
          l0c1TileB * 64 * 16 + 16384 * 8 + 16384 * 8 := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 8 hM))
        (Nat.mul_le_mul_right 8 hMp)) (Nat.le_refl _)) (Nat.le_refl _))
        (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn))) (Nat.mul_le_mul_right 8 hp))
        hst) hds) (Nat.mul_le_mul_right 8 hdB)) (Nat.mul_le_mul_left l0c1TileB hst))
        (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left l0c1TileB hn))) (Nat.le_refl _))
        (Nat.le_refl _)) (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left l0c1TileB hp)))
        (Nat.le_refl _)) (Nat.mul_le_mul_right 8 hp)) (Nat.mul_le_mul_right 8 hp)
    exact Nat.lt_of_le_of_lt hle (by unfold l0c1TileB; decide)

theorem l0c1_bytes_bytes64_eq_array64 (a : BitVec 64) (ws : List (BitVec 64))
    (hfit : 8 * ws.length ≤ 2 ^ 64) :
    bytes a (bytes64 ws) = array64 a ws :=
  (array64_eq_bytes a ws hfit).symm

theorem l0c1_probBuf_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {R : Mem 64 → Prop}
    (hlay : ParsedL0C1ProbLayout bufPtr pws ps pb) :
    ∃ Rtail : Mem 64 → Prop,
      (∀ m0, (bytes bufPtr (bytes64 pws) ⋆ BwenL0C1ProbMem probOutPtr ps ⋆ R) m0 →
        (L0C1ProbMem probOutPtr ps pb ⋆ Rtail) m0) ∧
      (∀ m0, (L0C1ProbMem probOutPtr ps pb ⋆ Rtail) m0 →
        (bytes bufPtr (bytes64 pws) ⋆ BwenL0C1ProbMem probOutPtr ps ⋆ R) m0) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hsz, _,
    hpX, hpY, hpLp, hpLn, hpRho, hpLo, hpHi, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  let n := ps.n.toNat; let p := ps.p.toNat
  have hlenEq : pws.length = 8 + n * p + n + 5 * p := by
    have hsz' := hsz
    rw [l0c1ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM] at hsz'
    dsimp only [bwenWireHdrBytes] at hsz'
    have hmul : pws.length * 8 = (8 + n * p + n + 5 * p) * 8 := by
      have h64 : ∀ a b c : Nat, 64 + a * 8 + b * 8 + c * 40 = (8 + a + b + 5 * c) * 8 :=
        fun a b c => by
          rw [show c * 40 = 5 * c * 8 by ac_rfl, show (64 : Nat) = 8 * 8 by decide,
            ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      dsimp only [n, p]
      rw [Nat.mul_comm pws.length 8, hsz', h64]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hmul
  have hlenLt : 8 * pws.length < 2 ^ 64 := by
    have h1 := l0c1ProbBytesSize_lt_2_60 n p 0
    dsimp only [n, p] at h1 ⊢
    rw [hsz]; exact Nat.lt_trans h1 (by decide)
  have hBytesEq : bytes bufPtr (bytes64 pws) = array64 bufPtr pws :=
    l0c1_bytes_bytes64_eq_array64 bufPtr pws (Nat.le_of_lt hlenLt)
  have h5p : ∀ a : Nat, a + 5 * p = a + p + p + p + p + p := fun a => by
    rw [show 5 * p = p + p + p + p + p by
      rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 by decide, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.add_mul, Nat.one_mul]]
    ac_rfl
  have h2p : ∀ a : Nat, a + p + p = a + 2 * p := fun a => by
    rw [Nat.add_assoc, ← Nat.two_mul]
  have h3p : ∀ a : Nat, a + 2 * p + p = a + 3 * p := fun a => by
    rw [Nat.add_assoc, (Nat.succ_mul 2 p).symm]
  have h4p : ∀ a : Nat, a + 3 * p + p = a + 4 * p := fun a => by
    rw [Nat.add_assoc, (Nat.succ_mul 3 p).symm]
  have h5p' : 8 + n * p + n + 5 * p = 8 + n * p + n + 4 * p + p := by
    rw [Nat.add_assoc (8 + n * p + n), (Nat.succ_mul 4 p).symm]
  have hsp : array64 bufPtr pws =
      (array64 bufPtr (pws.take 8) ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) := by
    have h0 := array64_split_at bufPtr pws 8 (by
      rw [hlenEq]
      exact Nat.le_trans (Nat.le_add_right 8 (n * p))
        (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ _)))
    have h1 := array64_split_at ps.pX (pws.drop 8) (n * p) (by
      rw [List.length_drop, hlenEq, Nat.add_assoc 8, Nat.add_assoc 8, Nat.add_sub_cancel_left]
      exact Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ _))
    have h2 := array64_split_at ps.pY (pws.drop (8 + n * p)) n (by
      rw [List.length_drop, hlenEq, Nat.add_assoc (8 + n * p), Nat.add_sub_cancel_left]
      exact Nat.le_add_right _ _)
    have h3 := array64_split_at ps.pLamPos (pws.drop (8 + n * p + n)) p (by
      rw [List.length_drop, hlenEq, Nat.add_sub_cancel_left]
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul p).symm) (Nat.mul_le_mul_right p (by decide)))
    have h4 := array64_split_at ps.pLamNeg (pws.drop (8 + n * p + n + p)) p (by
      rw [List.length_drop, hlenEq, h5p, Nat.add_assoc (8 + n * p + n + p),
        Nat.add_assoc (8 + n * p + n + p), Nat.add_assoc (8 + n * p + n + p),
        Nat.add_sub_cancel_left]
      exact Nat.le_trans (Nat.le_add_right p p) (Nat.le_trans (Nat.le_add_right _ p)
        (Nat.le_add_right _ p)))
    have h5 := array64_split_at ps.pRho (pws.drop (8 + n * p + n + 2 * p)) p (by
      rw [List.length_drop, hlenEq, h5p, h2p (8 + n * p + n), Nat.add_assoc (8 + n * p + n + 2 * p),
        Nat.add_assoc (8 + n * p + n + 2 * p), Nat.add_sub_cancel_left]
      exact Nat.le_trans (Nat.le_add_right p p) (Nat.le_add_right _ p))
    have h6 := array64_split_at ps.pLo (pws.drop (8 + n * p + n + 3 * p)) p (by
      rw [List.length_drop, hlenEq, h5p, h2p (8 + n * p + n), h3p (8 + n * p + n),
        Nat.add_assoc (8 + n * p + n + 3 * p), Nat.add_sub_cancel_left]
      exact Nat.le_add_right p p)
    have h7 : (pws.drop (8 + n * p + n + 4 * p)).take p = pws.drop (8 + n * p + n + 4 * p) :=
      List.take_of_length_le (by
        rw [List.length_drop, hlenEq, h5p', Nat.add_sub_cancel_left]; exact Nat.le_refl p)
    have h8_64 : BitVec.ofNat 64 (8 * 8) = 64#64 := rfl
    rw [h0, h8_64, ← hpX, h1, List.drop_drop, ← hpY, h2, List.drop_drop, ← hpLp,
      h3, List.drop_drop, ← hpLn, h4, List.drop_drop, ← hpRho, h2p,
      h5, List.drop_drop, ← hpLo, h3p,
      h6, List.drop_drop, ← hpHi, h4p,
      ← h7, ← hxW, ← hyW, ← hlpW, ← hlnW, ← hrhoW, ← hloW, ← hhiW]
    ac_rfl
  refine ⟨array64 bufPtr (pws.take 8) ⋆ R, ?_, ?_⟩
  · intro m0 hm0
    rw [hBytesEq, hsp] at hm0
    unfold L0C1ProbMem
    have hre : ((array64 bufPtr (pws.take 8) ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        BwenL0C1ProbMem probOutPtr ps ⋆ R) =
      ((BwenL0C1ProbMem probOutPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        (array64 bufPtr (pws.take 8) ⋆ R)) := by ac_rfl
    rwa [← hre]
  · intro m0 hm0
    rw [hBytesEq, hsp]
    unfold L0C1ProbMem at hm0
    have hre : ((array64 bufPtr (pws.take 8) ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        BwenL0C1ProbMem probOutPtr ps ⋆ R) =
      ((BwenL0C1ProbMem probOutPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
        (array64 bufPtr (pws.take 8) ⋆ R)) := by ac_rfl
    rwa [hre]

private theorem unifiedProb_ext (P₁ P₂ : UnifiedProb)
    (hn : P₁.n = P₂.n) (hp : P₁.p = P₂.p) (hng : P₁.ng = P₂.ng)
    (hX : ∀ (i : Fin P₁.n) (j : Fin P₁.p) (hi : i.val < P₂.n) (hj : j.val < P₂.p),
      P₁.X i j = P₂.X ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (hy : ∀ (i : Fin P₁.n) (hi : i.val < P₂.n), P₁.y i = P₂.y ⟨i.val, hi⟩)
    (hlp : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.lamPos j = P₂.lamPos ⟨j.val, hj⟩)
    (hln : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.lamNeg j = P₂.lamNeg ⟨j.val, hj⟩)
    (hrho : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.rho j = P₂.rho ⟨j.val, hj⟩)
    (hlo : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.lo j = P₂.lo ⟨j.val, hj⟩)
    (hhi : ∀ (j : Fin P₁.p) (hj : j.val < P₂.p), P₁.hi j = P₂.hi ⟨j.val, hj⟩)
    (hgp : ∀ (k : Fin (P₁.effNg + 1)) (hk : k.val < P₂.effNg + 1),
      P₁.gPtr k = P₂.gPtr ⟨k.val, hk⟩)
    (hgk : ∀ (g : Fin P₁.effNg) (hg : g.val < P₂.effNg),
      P₁.gKind g = P₂.gKind ⟨g.val, hg⟩)
    (hgw : ∀ (g : Fin P₁.effNg) (hg : g.val < P₂.effNg),
      P₁.gWeight g = P₂.gWeight ⟨g.val, hg⟩) : P₁ = P₂ := by
  cases P₁; cases P₂
  dsimp only at hn hp hng; subst hn; subst hp; subst hng
  congr 1
  · exact funext fun i => funext fun j => hX i j i.isLt j.isLt
  · exact funext fun i => hy i i.isLt
  · exact funext fun j => hlp j j.isLt
  · exact funext fun j => hln j j.isLt
  · exact funext fun j => hrho j j.isLt
  · exact funext fun j => hlo j j.isLt
  · exact funext fun j => hhi j j.isLt
  · exact funext fun k => hgp k k.isLt
  · exact funext fun g => hgk g g.isLt
  · exact funext fun g => hgw g g.isLt

/-- Exact equality between a `ValidatedL0C1Prob` `P₁` and `decodeProbWords pws = some P₂`. -/
theorem validatedL0C1Prob_eq_decodeProbWords {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P₁ P₂ : UnifiedProb}
    (hlay : ParsedL0C1ProbLayout bufPtr pws ps pb)
    (hval : ValidatedL0C1Prob ps pb P₁)
    (hdec : decodeProbWords pws = some P₂) :
    P₁ = P₂ := by
  rcases hlay with ⟨_, hmag, hver, hnW, hpW, hngW, _, _, hng0, hn1, hnM, hp1, hpM, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  have hdec' := hdec
  unfold decodeProbWords at hdec'
  simp only [hngW, hmag, hver] at hdec'
  have hngNat : (0#64 : BitVec 64).toNat = 0 := rfl
  split at hdec'
  · cases hdec'
  · split at hdec'
    · unfold buildUnifiedProbFromValidated at hdec'
      dsimp only at hdec'
      split at hdec'
      · rename_i hok
        injection hdec' with hP2
        subst hP2
        have hnpEq : (pws.getD 2 0#64).toNat = ps.n.toNat := by rw [hnW]
        have hppEq : (pws.getD 3 0#64).toNat = ps.p.toNat := by rw [hpW]
        have hnEq : P₁.n = (pws.getD 2 0#64).toNat := hval.hn.symm.trans hnpEq.symm
        have hpEq : P₁.p = (pws.getD 3 0#64).toNat := hval.hp.symm.trans hppEq.symm
        have hngEq : P₁.ng = (0#64 : BitVec 64).toNat := hval.hPng
        refine unifiedProb_ext P₁ _ hnEq hpEq hngEq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro i j hi hj
          have hfin : f64IsFinite (pws.getD (8 + j.val * (pws.getD 2 0#64).toNat + i.val) 0#64) =
            true := by
            have h1 := checkAllFin_sound _ hok.1 ⟨i.val, hi⟩
            exact checkAllFin_sound _ h1 ⟨j.val, hj⟩
          have hidxLt : j.val * P₁.n + i.val < ps.n.toNat * ps.p.toNat := by
            have h1 : (j.val + 1) * P₁.n ≤ P₁.p * P₁.n := Nat.mul_le_mul_right P₁.n j.isLt
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P₁.p P₁.n] at h1
            have h2 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (j.val * P₁.n)) h1
            exact Nat.lt_of_lt_of_eq h2 (by rw [hval.hn, hval.hp])
          have hget : pb.xWs.getD (j.val * P₁.n + i.val) 0#64 =
              pws.getD (8 + j.val * (pws.getD 2 0#64).toNat + i.val) 0#64 := by
            rw [hxW, list_getD_take_lt _ _ _ _ hidxLt, list_getD_drop_eq,
              show 8 + (j.val * P₁.n + i.val) = 8 + j.val * (pws.getD 2 0#64).toNat + i.val by
                rw [← Nat.add_assoc, congrArg (j.val * ·) hnEq]]
          rw [← hget] at hfin
          exact (hval.hxVal i j hfin).symm.trans (by rw [hget])
        · intro i _
          have hnp : ps.n.toNat * ps.p.toNat = (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat :=
            by rw [hnpEq, hppEq]
          have hiLt : i.val < ps.n.toNat := by rw [hval.hn]; exact i.isLt
          have hget : pb.yWs.getD i.val 0#64 =
              pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat + i.val) 0#64 := by
            rw [hyW, list_getD_take_lt _ _ _ _ hiLt, list_getD_drop_eq, hnp]
          exact (hval.hyFin i).2.symm.trans (by rw [hget])
        · intro j _
          have hnp : ps.n.toNat * ps.p.toNat = (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat :=
            by rw [hnpEq, hppEq]
          have hjLt : j.val < ps.p.toNat := by rw [hval.hp]; exact j.isLt
          have hget : pb.lpWs.getD j.val 0#64 =
              pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + j.val) 0#64 := by
            rw [hlpW, list_getD_take_lt _ _ _ _ hjLt, list_getD_drop_eq, hnp, hnpEq]
          exact (hval.hlpFin j).2.1.symm.trans (by rw [hget])
        · intro j _
          have hnp : ps.n.toNat * ps.p.toNat = (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat :=
            by rw [hnpEq, hppEq]
          have hjLt : j.val < ps.p.toNat := by rw [hval.hp]; exact j.isLt
          have hget : pb.lnWs.getD j.val 0#64 =
              pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val) 0#64 := by
            rw [hlnW, list_getD_take_lt _ _ _ _ hjLt, list_getD_drop_eq, hnp, hnpEq, hppEq]
          exact (hval.hlnFin j).2.1.symm.trans (by rw [hget])
        · intro j _
          have hnp : ps.n.toNat * ps.p.toNat = (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat :=
            by rw [hnpEq, hppEq]
          have hjLt : j.val < ps.p.toNat := by rw [hval.hp]; exact j.isLt
          have hget : pb.rhoWs.getD j.val 0#64 =
              pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + j.val) 0#64 := by
            rw [hrhoW, list_getD_take_lt _ _ _ _ hjLt, list_getD_drop_eq, hnp,
              hnpEq, hppEq, Nat.two_mul]
            congr 1; ac_rfl
          exact (hval.hrhoFin j).2.1.symm.trans (by rw [hget])
        · intro j _
          have hnp : ps.n.toNat * ps.p.toNat = (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat :=
            by rw [hnpEq, hppEq]
          have hjLt : j.val < ps.p.toNat := by rw [hval.hp]; exact j.isLt
          have h3p : 3 * ps.p.toNat = ps.p.toNat + ps.p.toNat + ps.p.toNat := by
            rw [Nat.succ_mul 2, Nat.two_mul]
          have hget : pb.loWs.getD j.val 0#64 =
              pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val) 0#64 := by
            rw [hloW, list_getD_take_lt _ _ _ _ hjLt, list_getD_drop_eq, hnp, hnpEq, hppEq, h3p]
            congr 1; ac_rfl
          dsimp only; rw [← hget, hval.hloDec j]; rfl
        · intro j _
          have hnp : ps.n.toNat * ps.p.toNat = (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat :=
            by rw [hnpEq, hppEq]
          have hjLt : j.val < ps.p.toNat := by rw [hval.hp]; exact j.isLt
          have h4p : 4 * ps.p.toNat =
              ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat := by
            rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.two_mul]
          have hget : pb.hiWs.getD j.val 0#64 =
              pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
                (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
                (pws.getD 3 0#64).toNat + j.val) 0#64 := by
            rw [hhiW, list_getD_take_lt _ _ _ _ hjLt, list_getD_drop_eq, hnp, hnpEq, hppEq, h4p]
            congr 1; ac_rfl
          dsimp only; rw [← hget, hval.hhiDec j]; rfl
        · intro k _
          dsimp only [probGPtrFn]
          have hneff : P₁.effNg = 1 := by unfold UnifiedProb.effNg; simp [hval.hPng]
          have hk2 : k.val < 2 := Nat.lt_of_lt_of_eq k.isLt (by rw [hneff])
          have hcases : k.val = 0 ∨ k.val = 1 := by
            cases hk : k.val with
            | zero => exact Or.inl rfl
            | succ m =>
              cases hm : m with
              | zero => exact Or.inr rfl
              | succ m' =>
                rw [hk, hm] at hk2
                exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk2))
                  (Nat.not_lt_zero _)
          rcases hcases with h0 | h1
          · calc P₁.gPtr k = P₁.gPtr ⟨0, Nat.zero_lt_succ _⟩ := congrArg P₁.gPtr (Fin.ext h0)
              _ = 0 := P₁.hgPtr0
              _ = _ := by simp [hngNat, h0]
          · calc P₁.gPtr k = P₁.gPtr ⟨P₁.effNg, Nat.lt_succ_self _⟩ :=
                congrArg P₁.gPtr (Fin.ext (h1.trans hneff.symm))
              _ = P₁.p := P₁.hgPtrLast
              _ = (pws.getD 3 0#64).toNat := hpEq
              _ = _ := by simp [hngNat, h1]
        · intro g hg
          dsimp only [probGKindOpt]
          rw [hval.hPkind g]; simp [hngNat]
        · intro g hg
          dsimp only [probGWFn]
          rw [hval.hPgWeight g]; simp [hngNat]
      · cases hdec'
    · cases hdec'

/-! ## 2. Unified `L0C1Node` Weak Duality & Bulk `FIXED0` Screening -/

def bit64Test (mm : BitVec 64) (g : Nat) : Bool :=
  ((mm >>> g) &&& 1#64) == 1#64

theorem bit64Test_eq_true (mm : BitVec 64) (g : Nat) :
    bit64Test mm g = true ↔ ((mm >>> g) &&& 1#64) = 1#64 := by
  unfold bit64Test; simp

theorem bv8_3_add_ne (g : Fin 64) :
    BitVec.ofNat 8 (3 + g.val) ≠ 0#8 ∧
    BitVec.ofNat 8 (3 + g.val) ≠ 1#8 ∧
    BitVec.ofNat 8 (3 + g.val) ≠ 2#8 := by
  have hlt : 3 + g.val < 2 ^ 8 := Nat.lt_trans (Nat.add_lt_add_left g.isLt 3) (by decide)
  have hge3 : 3 ≤ 3 + g.val := Nat.le_add_right 3 g.val
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    rw [ht] at hge3; exact absurd hge3 (by decide)
  · have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    rw [ht] at hge3; exact absurd hge3 (by decide)
  · have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    rw [ht] at hge3; exact absurd hge3 (by decide)

theorem bv8_3_add_inj {g₁ g₂ : Fin 64}
    (h : BitVec.ofNat 8 (3 + g₁.val) = BitVec.ofNat 8 (3 + g₂.val)) : g₁ = g₂ := by
  have ht := congrArg BitVec.toNat h
  have h1 : 3 + g₁.val < 2 ^ 8 := Nat.lt_trans (Nat.add_lt_add_left g₁.isLt 3) (by decide)
  have h2 : 3 + g₂.val < 2 ^ 8 := Nat.lt_trans (Nat.add_lt_add_left g₂.isLt 3) (by decide)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
  exact Fin.ext (Nat.add_left_cancel ht)

/-- Partition any `Fin p → Rat` vanishing on `FIXED0`/`FIXED1` into `UNDEC` + active `MUST_PICK`
groups (reused in both `COMP_DISTINCT` and general-mode weak duality!). -/
private theorem l0c1_finSum_partition {p : Nat} {flags : BitVec 64} {compId : Fin p → Nat}
    {nd : L0C1Node p} (hwf : L0C1NodeWf flags compId nd) (h : Fin p → Rat)
    (h1z : ∀ j, nd.raw j = 1#8 → h j = 0) (h2z : ∀ j, nd.raw j = 2#8 → h j = 0) :
    finSum h =
      finSum (fun j : Fin p => if nd.raw j = 0#8 then h j else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)
        else 0) := by
  have hsw : finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val then
        finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)
      else 0) =
    finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
      if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)) :=
        by
    rw [finSum_swap]
    refine finSum_congr fun g => ?_
    by_cases hg : bit64Test nd.mm g.val = true
    · simp [hg]
    · simp [hg, finSum_zero]
  rw [hsw, ← finSum_add]
  refine finSum_congr fun j => ?_
  rcases hwf.1 j with h0 | h1 | h2 | ⟨g0, hraw0, hbit0⟩
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (bv8_3_add_ne g).1 (heq.symm.trans h0)
    have hz : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0) =
          0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    rw [hz, ite_eq_left h0, Rat.add_zero]
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (bv8_3_add_ne g).2.1 (heq.symm.trans h1)
    have hz : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0) =
          0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    have hne0 : ¬(nd.raw j = 0#8) := by rw [h1]; decide
    rw [hz, ite_eq_right hne0, h1z j h1, Rat.add_zero]
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (bv8_3_add_ne g).2.2 (heq.symm.trans h2)
    have hz : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0) =
          0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    have hne0 : ¬(nd.raw j = 0#8) := by rw [h2]; decide
    rw [hz, ite_eq_right hne0, h2z j h2, Rat.add_zero]
  · have hne0 : ¬(nd.raw j = 0#8) := by rw [hraw0]; exact (bv8_3_add_ne g0).1
    have hg0t : bit64Test nd.mm g0.val = true := (bit64Test_eq_true _ _).mpr hbit0
    have huniq : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0) =
        finSum (fun g : Fin 64 => if g = g0 then h j else 0) := by
      refine finSum_congr fun g => ?_
      by_cases hgg : g = g0
      · subst hgg; simp [hg0t, hraw0]
      · have hneq : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
          fun heq => hgg (bv8_3_add_inj (heq.symm.trans hraw0))
        simp [hgg, hneq]
    rw [huniq, finSum_ite_eq, ite_eq_right hne0, Rat.zero_add]

theorem l0c1_nonFixed1_active_le {p K : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) (hcard : supportCount β ≤ K) :
    finCount (fun j : Fin p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) ≤
      K - finCount (fun j : Fin p => nd.raw j == 2#8) := by
  have hdisj : ∀ j : Fin p,
      (nd.raw j == 2#8) = true → (!(nd.raw j == 2#8) && decide (β j ≠ 0)) = false := by
    intro j h1; simp [h1]
  have hsum := finCount_add_disjoint (fun j : Fin p => nd.raw j == 2#8)
    (fun j : Fin p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) hdisj
  have hle : finCount (fun j : Fin p => (nd.raw j == 2#8) || (!(nd.raw j == 2#8) && decide (β j ≠
    0))) ≤
      supportCount β := by
    refine finCount_le fun j hj => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq] at hj
    rcases hj with hf1 | ⟨_, hnz⟩
    · simp [hcons.2.1 j hf1]
    · simp [hnz]
  rw [hsum] at hle
  exact Nat.le_sub_of_add_le' (Nat.le_trans hle hcard)

theorem l0c1_fixed1_add_mp_le_support {p : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) :
    finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) ≤ supportCount β := by
  have hmp : finCount (fun g : Fin 64 => bit64Test nd.mm g.val) ≤
      finCount (fun j : Fin p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) := by
    have hex : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
        ∃ j : Fin p, nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 := by
      intro g hg; exact hcons.2.2 g ((bit64Test_eq_true _ _).mp hg)
    have hnat : ∀ (n : Nat) (f : Fin n → Bool),
        (finCount f : Rat) = finSum (fun i : Fin n => if f i then (1 : Rat) else 0) :=
      fun _ f => by rw [← finCount_cast_rat f]
    suffices hrat : ((finCount (fun g : Fin 64 => bit64Test nd.mm g.val) : Nat) : Rat) ≤
        ((finCount (fun j : Fin p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) : Nat) : Rat) by
      exact Rat.natCast_le_natCast.mp hrat
    rw [hnat, hnat]
    have h1 : finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then (1 : Rat) else 0) ≤
        finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
          if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0
          then (1 : Rat) else 0)) := by
      refine finSum_le fun g => ?_
      by_cases hg : bit64Test nd.mm g.val = true
      · simp only [hg, ↓reduceIte]
        obtain ⟨j0, hj0, hnz0⟩ := hex g hg
        have hnn : ∀ j : Fin p, (0 : Rat) ≤
            if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0
            then 1 else 0 := fun j => by split <;> decide
        have hle := finSum_le_of_nonneg_single hnn j0
        have hcond0 : (bit64Test nd.mm g.val = true ∧ nd.raw j0 = BitVec.ofNat 8 (3 + g.val) ∧
          β j0 ≠ 0) :=
          ⟨hg, hj0, hnz0⟩
        rw [ite_eq_left hcond0] at hle
        simpa only [hg] using hle
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact finSum_nonneg fun j => by split <;> decide
    have h2 : finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
          if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0
          then (1 : Rat) else 0)) ≤
        finSum (fun j : Fin p => if !(nd.raw j == 2#8) && decide (β j ≠ 0) then (1 : Rat) else 0) :=
          by
      rw [finSum_swap]
      refine finSum_le fun j => ?_
      by_cases hact : ∃ g0 : Fin 64,
          bit64Test nd.mm g0.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g0.val) ∧ β j ≠ 0
      · rcases hact with ⟨g0, hg0, hraw0, hnz0⟩
        have hne2 : (nd.raw j == 2#8) = false := by
          rw [hraw0]; simp only [beq_eq_false_iff_ne]; exact (bv8_3_add_ne g0).2.2
        have hcond : (!(nd.raw j == 2#8) && decide (β j ≠ 0)) = true := by simp [hne2, hnz0]
        simp only [hcond, ↓reduceIte]
        have huniq : finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0
            then (1 : Rat) else 0) =
            finSum (fun g : Fin 64 => if g = g0 then (1 : Rat) else 0) := by
          refine finSum_congr fun g => ?_
          by_cases hgg : g = g0
          · subst hgg; simp [hg0, hraw0, hnz0]
          · simp only [hgg, ↓reduceIte]
            have hneq : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
              fun heq => hgg (bv8_3_add_inj (heq.symm.trans hraw0))
            simp [hneq]
        rw [huniq, finSum_ite_eq]; exact Rat.le_refl
      · have hzero : finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0
            then (1 : Rat) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by
            have hno : ¬(bit64Test nd.mm g.val = true ∧
                nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0) :=
              fun h => hact ⟨g, h⟩
            simp [hno]), finSum_zero]
        rw [hzero]; split <;> decide
    exact Rat.le_trans h1 h2
  have hdisj : ∀ j : Fin p,
      (nd.raw j == 2#8) = true → (!(nd.raw j == 2#8) && decide (β j ≠ 0)) = false := by
    intro j h1; simp [h1]
  have hsum := finCount_add_disjoint (fun j : Fin p => nd.raw j == 2#8)
    (fun j : Fin p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) hdisj
  have hle : finCount (fun j : Fin p => (nd.raw j == 2#8) || (!(nd.raw j == 2#8) && decide (β j ≠
    0))) ≤
      supportCount β := by
    refine finCount_le fun j hj => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq] at hj
    rcases hj with hf1 | ⟨_, hnz⟩
    · simp [hcons.2.1 j hf1]
    · simp [hnz]
  rw [hsum] at hle
  exact Nat.le_trans (Nat.add_le_add_left hmp _) hle

/-- **Master Unified `L0C1` Weak Duality Theorem (`<= std3`):**
Covers standard mode, `COMP_DISTINCT` cluster-max dual, AND SOS1 `MUST_PICK` bonus/excess! -/
theorem l0c1_node_weak_duality {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {θ : RVec P.n} {C : Fin P.p → Rat} {clG : Nat → Rat}
    {mpMax : Fin 64 → Rat} {μ D_lo : Rat} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hC : ∀ j : Fin P.p, nd.raw j ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j)
    (hμ : 0 ≤ μ)
    (_hk1 : finCount (fun j : Fin P.p => nd.raw j == 2#8) ≤ K)
    (hmp : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g)
    (hcl : l0c1HasCompDist flags = true →
      ∀ c : Nat, c < nComps → 0 ≤ clG c ∧
        ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → C j - lam0 j - μ ≤ clG c)
    (hD : D_lo ≤ dot P.y θ - (1 / 2) * normSq θ -
      ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) +
        finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)
      else
        finSum (fun j : Fin P.p =>
          if nd.raw j = 1#8 then 0
          else if nd.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - μ)))) :
    D_lo ≤ unifiedL0Obj P lam0 β := by
  let f : Fin P.p → Rat := fun j =>
    if nd.raw j = 1#8 ∨ nd.raw j = 2#8 then 0
    else β j * P.xtVec θ j - ((if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) -
      (if β j ≠ 0 then μ else 0)
  have hf_zero : ∀ j : Fin P.p, β j = 0 → f j = 0 := by
    intro j hz; dsimp only [f]; split
    · rfl
    · rw [hz, unifiedL0_penCoord_zero P j]; simp [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
  have hf_le_g : ∀ j : Fin P.p, nd.raw j ≠ 1#8 → nd.raw j ≠ 2#8 → β j ≠ 0 →
      f j ≤ C j - lam0 j - μ := by
    intro j h1 h2 hnz
    dsimp only [f]
    have hnot : ¬(nd.raw j = 1#8 ∨ nd.raw j = 2#8) := fun h => h.elim h1 h2
    simp only [hnot, ↓reduceIte, hnz, ne_eq, not_false_eq_true]
    have hcj := hC j h1 (β j) (hfeas.1 j).1 (hfeas.1 j).2
    rw [Rat.mul_comm] at hcj
    have h1' := r_ar (c := -P.penCoord j (β j)) hcj
    rw [Rat.add_comm (P.penCoord j (β j)), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h1'
    have h2' := r_sub_le (r_sub_le h1' (Rat.le_refl (a := lam0 j))) (Rat.le_refl (a := μ))
    have heq : β j * P.xtVec θ j - P.penCoord j (β j) - lam0 j - μ =
        β j * P.xtVec θ j - (lam0 j + P.penCoord j (β j)) - μ := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rwa [heq] at h2'
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot UnifiedProb.res vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => r_sq_sub _ _
      rw [h1, finSum_add, finSum_add, finSum_mul_left]
      simp only [Rat.sub_eq_add_neg, Rat.neg_mul]; ac_rfl
    rw [hns, hdot, Rat.mul_add, r_mul_sub, ← Rat.mul_assoc, r_half_two, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + (-(dot P.y θ) + dot (P.matVec β) θ) +
          (1 / 2) * normSq θ + -(dot (P.matVec β) θ) =
        (1 / 2) * normSq (P.res β) + (-(dot P.y θ) + (1 / 2) * normSq θ) +
          (dot (P.matVec β) θ + -(dot (P.matVec β) θ)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [unifiedL0_dot_matVec P β θ] at hsq
  have hfit_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hmu_sum : finSum (fun j : Fin P.p =>
      if ¬(nd.raw j = 1#8 ∨ nd.raw j = 2#8) ∧ β j ≠ 0 then μ else 0) =
      ((finCount (fun j : Fin P.p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) : Nat) : Rat) * μ := by
    rw [← finSum_ite_bool_const _ μ]
    refine finSum_congr fun j => ?_
    by_cases h1 : nd.raw j = 1#8
    · have hz := hcons.1 j h1; simp [h1, hz]
    · by_cases h2 : nd.raw j = 2#8
      · simp [h2]
      · by_cases hz : β j = 0 <;> simp [h1, h2, hz]
  have hcap : (l0c1CardMode flags K).cap = K := by unfold l0c1CardMode; split <;> rfl
  have hact_le : finCount (fun j : Fin P.p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) ≤
      K - finCount (fun j : Fin P.p => nd.raw j == 2#8) := by
    have h := l0c1_nonFixed1_active_le hcons (cardFeas_le_cap hfeas.2.1); rwa [hcap] at h
  have hmu_nn : 0 ≤ (((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) -
      ((finCount (fun j : Fin P.p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) : Nat) : Rat)) * μ :=
    Rat.mul_nonneg (r_sub_nn (Rat.natCast_le_natCast.mpr hact_le)) hμ
  have hf1_nn : 0 ≤ finSum (fun j : Fin P.p =>
      if nd.raw j = 2#8 then
        ((if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) - lam0 j + C j -
          β j * P.xtVec θ j
      else 0) := by
    refine finSum_nonneg fun j => ?_
    by_cases h2 : nd.raw j = 2#8
    · simp only [h2, ↓reduceIte]
      have hnz := hcons.2.1 j h2
      have hcj := hC j (by rw [h2]; decide) (β j) (hfeas.1 j).1 (hfeas.1 j).2
      rw [Rat.mul_comm] at hcj
      simp only [hnz, ↓reduceIte]
      have heq : lam0 j + P.penCoord j (β j) - lam0 j + C j - β j * P.xtVec θ j =
          (P.penCoord j (β j) + C j) - β j * P.xtVec θ j := by
        simp only [Rat.sub_eq_add_neg]
        rw [show lam0 j + P.penCoord j (β j) + -lam0 j + C j + -(β j * P.xtVec θ j) =
            (lam0 j + -lam0 j) + (P.penCoord j (β j) + C j) + -(β j * P.xtVec θ j) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rw [heq]; exact r_sub_nn hcj
    · simp [h2]
  have hsplit : finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) -
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) +
      ((finCount (fun j : Fin P.p => !(nd.raw j == 2#8) && decide (β j ≠ 0)) : Nat) : Rat) * μ -
      finSum (fun j : Fin P.p => β j * P.xtVec θ j) =
      finSum (fun j : Fin P.p =>
        if nd.raw j = 2#8 then
          ((if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) - lam0 j + C j -
            β j * P.xtVec θ j
        else 0) - finSum f := by
    rw [← hmu_sum, ← finSum_sub, ← finSum_add, ← finSum_add, ← finSum_sub, ← finSum_sub]
    refine finSum_congr fun j => ?_
    dsimp only [f]
    by_cases h1 : nd.raw j = 1#8
    · have hz := hcons.1 j h1; rw [hz, unifiedL0_penCoord_zero P j]
      simp [h1, Rat.zero_mul, Rat.add_zero, Rat.sub_self]
    · by_cases h2 : nd.raw j = 2#8
      · simp [h2, Rat.add_zero, r_sub_zero]
      · by_cases hz : β j = 0
        · simp only [h1, h2, hz, or_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
            Rat.zero_mul, Rat.zero_add, r_sub_zero, Rat.add_zero]
          simp only [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]
        · simp only [h1, h2, hz, or_self, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
            r_sub_zero, Rat.add_zero]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.zero_add]; ac_rfl
  have hf_part := l0c1_finSum_partition hwf f
    (fun j h1 => by dsimp only [f]; simp [h1]) (fun j h2 => by dsimp only [f]; simp [h2])
  by_cases hcd : l0c1HasCompDist flags = true
  · simp only [hcd, ↓reduceIte] at hD
    have hcomp := hfeas.2.2.2 hcd
    have hnc : 1 ≤ nComps ∧ nComps ≤ P.p ∧ ∀ j : Fin P.p, compId j < nComps := by
      have := hval.2.2.2.2; simp only [hcd, ↓reduceIte] at this; exact this
    have hund_le : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) ≤
        finSum (fun c : Fin nComps => clG c.val) := by
      have hpartC : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) =
          finSum (fun c : Fin nComps => finSum (fun j : Fin P.p =>
            if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0)) := by
        rw [finSum_swap]
        refine finSum_congr fun j => ?_
        let c0 : Fin nComps := ⟨compId j, hnc.2.2 j⟩
        have h1 : finSum (fun c : Fin nComps =>
            if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0) =
            finSum (fun c : Fin nComps =>
              if c = c0 then (if nd.raw j = 0#8 then f j else 0) else 0) :=
          finSum_congr fun c => by
            by_cases hc : c = c0
            · subst hc; simp [c0]
            · have hne : compId j ≠ c.val := fun h => hc (Fin.ext h.symm)
              simp [hc, hne]
        rw [h1, finSum_ite_eq]
      rw [hpartC]
      refine finSum_le fun c => ?_
      by_cases hex : ∃ j0 : Fin P.p, compId j0 = c.val ∧ nd.raw j0 = 0#8 ∧ β j0 ≠ 0
      · rcases hex with ⟨j0, hc0, hu0, hnz0⟩
        have hsing : finSum (fun j : Fin P.p =>
            if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0) = f j0 := by
          have h1 : finSum (fun j : Fin P.p =>
              if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0) =
              finSum (fun j : Fin P.p => if j = j0 then f j0 else 0) := by
            refine finSum_congr fun j => ?_
            by_cases hj : j = j0
            · subst hj; simp [hc0, hu0]
            · simp only [hj, ↓reduceIte]
              by_cases hcj : compId j = c.val
              · simp only [hcj, ↓reduceIte]
                by_cases huj : nd.raw j = 0#8
                · rcases hcomp j j0 hj (hcj.trans hc0.symm) with hzj | hz0
                  · simp [huj, hf_zero j hzj]
                  · exact absurd hz0 hnz0
                · simp [huj]
              · simp [hcj]
          rw [h1, finSum_ite_eq]
        rw [hsing]
        have hfg := hf_le_g j0 (by rw [hu0]; decide) (by rw [hu0]; decide) hnz0
        have hcl0 := (hcl hcd c.val c.isLt).2 j0 hc0 hu0
        exact r_tr hfg hcl0
      · have hz : finSum (fun j : Fin P.p =>
            if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
            by_cases hcj : compId j = c.val
            · by_cases huj : nd.raw j = 0#8
              · by_cases hzj : β j = 0
                · simp [hcj, huj, hf_zero j hzj]
                · exact False.elim (hex ⟨j, hcj, huj, hzj⟩)
              · simp [hcj, huj]
            · simp [hcj]), finSum_zero]
        rw [hz]; exact (hcl hcd c.val c.isLt).1
    have hmp_le : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
        else 0) ≤
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0) -
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [← finSum_sub]
      refine finSum_le fun g => ?_
      by_cases hg : bit64Test nd.mm g.val = true
      · simp only [hg, ↓reduceIte]
        obtain ⟨j0, hraw0, hnz0⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hg)
        have hsing : finSum (fun j : Fin P.p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) = f j0 := by
          have h1 : finSum (fun j : Fin P.p =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) =
              finSum (fun j : Fin P.p => if j = j0 then f j0 else 0) := by
            refine finSum_congr fun j => ?_
            by_cases hj : j = j0
            · subst hj; simp [hraw0]
            · simp only [hj, ↓reduceIte]
              by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
              · have hsame := hwf.2 hcd g j j0 hrj hraw0
                rcases hcomp j j0 hj hsame with hzj | hz0
                · simp [hrj, hf_zero j hzj]
                · exact absurd hz0 hnz0
              · simp [hrj]
          rw [h1, finSum_ite_eq]
        rw [hsing]
        have hne1 : nd.raw j0 ≠ 1#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.1
        have hne2 : nd.raw j0 ≠ 2#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.2
        have hfg := hf_le_g j0 hne1 hne2 hnz0
        have hmg := hmp g hg j0 hraw0
        rw [r_max_sub_max]; exact r_tr hfg (r_sub_le hmg Rat.le_refl)
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Rat.sub_self]; exact Rat.le_refl
    unfold unifiedL0Obj
    have hf_le : finSum f ≤
        (finSum (fun c : Fin nComps => clG c.val) +
         finSum (fun g : Fin 64 =>
           if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)) -
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [hf_part]
      have h := r_add_le hund_le hmp_le
      rwa [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h
    rw [r_sub_mul] at hmu_nn
    have hwd := r_wd_combine hsq hsplit hfit_nn hmu_nn hf1_nn hf_le
    rw [Rat.add_assoc (finSum (fun j => if nd.raw j = 2#8 then C j else 0))] at hD
    exact r_tr hD hwd
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hD
    let hM : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0 else max 0 (C j - lam0 j - μ)
    have hpart2 : finSum hM =
        finSum (fun j : Fin P.p => if nd.raw j = 0#8 then max 0 (C j - lam0 j - μ) else 0) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then
            finSum (fun j : Fin P.p =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
          else 0) := by
      have hp := l0c1_finSum_partition hwf hM
        (fun j h1 => by dsimp only [hM]; simp [h1])
        (fun j h2 => by dsimp only [hM]; simp [h2])
      rw [hp]
      have hA : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then hM j else 0) =
          finSum (fun j : Fin P.p => if nd.raw j = 0#8 then max 0 (C j - lam0 j - μ) else 0) := by
        refine finSum_congr fun j => ?_
        by_cases h0 : nd.raw j = 0#8
        · have h01 : (0#8 : BitVec 8) ≠ 1#8 := by decide
          have h02 : (0#8 : BitVec 8) ≠ 2#8 := by decide
          dsimp only [hM]; simp only [h0, h01, h02, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
      have hB : finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val then
              finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then hM j else 0)
            else 0) =
          finSum (fun g : Fin 64 =>
            if bit64Test nd.mm g.val then
              finSum (fun j : Fin P.p =>
                if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
            else 0) := by
        refine finSum_congr fun g => ?_
        by_cases hg : bit64Test nd.mm g.val = true
        · simp only [hg, ↓reduceIte]
          refine finSum_congr fun j => ?_
          by_cases hr : nd.raw j = BitVec.ofNat 8 (3 + g.val)
          · have hne1 := (bv8_3_add_ne g).2.1
            have hne2 := (bv8_3_add_ne g).2.2
            dsimp only [hM]; simp only [hr, hne1, hne2, ↓reduceIte]
          · simp only [hr, ↓reduceIte]
        · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      rw [hA, hB]
    have hund_le : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) ≤
        finSum (fun j : Fin P.p => if nd.raw j = 0#8 then max 0 (C j - lam0 j - μ) else 0) := by
      refine finSum_le fun j => ?_
      by_cases h0 : nd.raw j = 0#8
      · simp only [h0, ↓reduceIte]
        by_cases hz : β j = 0
        · rw [hf_zero j hz]; exact L0BwenProb.rat_max_ge_left _ _
        · exact Rat.le_trans (hf_le_g j (by rw [h0]; decide) (by rw [h0]; decide) hz)
            (L0BwenProb.rat_max_ge_right _ _)
      · simp [h0]
    have hmp_le : finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
        else 0) ≤
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then
          finSum (fun j : Fin P.p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
        else 0) -
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [← finSum_sub]
      refine finSum_le fun g => ?_
      by_cases hg : bit64Test nd.mm g.val = true
      · simp only [hg, ↓reduceIte]
        by_cases hlt : mpMax g < μ
        · obtain ⟨j0, hraw0, hnz0⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hg)
          have hle_j : ∀ j : Fin P.p,
              (if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) ≤
              (if j = j0 then mpMax g - μ else 0) := by
            intro j
            by_cases hj : j = j0
            · subst hj; simp only [hraw0, ↓reduceIte]
              have hne1 : nd.raw j ≠ 1#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.1
              have hne2 : nd.raw j ≠ 2#8 := by rw [hraw0]; exact (bv8_3_add_ne g).2.2
              have hfg := hf_le_g j hne1 hne2 hnz0
              have hmg := hmp g hg j hraw0; exact r_tr hfg (r_sub_le hmg Rat.le_refl)
            · simp only [hj, ↓reduceIte]
              by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
              · simp only [hrj, ↓reduceIte]
                by_cases hz : β j = 0
                · rw [hf_zero j hz]; exact Rat.le_refl
                · have hne1 : nd.raw j ≠ 1#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.1
                  have hne2 : nd.raw j ≠ 2#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.2
                  have hfg := hf_le_g j hne1 hne2 hz
                  have hmg := hmp g hg j hrj
                  exact r_tr hfg (r_tr (r_sub_le hmg Rat.le_refl)
                    (Rat.le_of_lt (by
                      have h := r_sub_le (Rat.le_of_lt hlt) (Rat.le_refl (a := μ))
                      have hne : mpMax g - μ ≠ 0 := fun heq => by
                        have h1 := congrArg (· + μ) heq
                        rw [Rat.sub_add_cancel, Rat.zero_add] at h1
                        exact Rat.not_le.mpr hlt (h1 ▸ Rat.le_refl)
                      rw [Rat.sub_self] at h
                      exact Rat.not_le.mp fun h0 => hne (Rat.le_antisymm h h0))))
              · simp [hrj]
          have hsum_le := Rat.le_trans (finSum_le hle_j) (by rw [finSum_ite_eq]; exact Rat.le_refl)
          have hnn_max : 0 ≤ finSum (fun j : Fin P.p =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0) :=
            finSum_nonneg fun j => by
              split
              · exact L0BwenProb.rat_max_ge_left _ _
              · exact Rat.le_refl
          rw [r_max0_eq_of_le (r_sub_nn (Rat.le_of_lt hlt))]
          have h1 := r_sub_le hnn_max (Rat.le_refl (a := μ - mpMax g))
          have h0 : (0 : Rat) - (μ - mpMax g) = mpMax g - μ := by
            rw [Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
              Rat.add_comm, ← Rat.sub_eq_add_neg]
          rw [h0] at h1
          exact r_tr hsum_le h1
        · rw [r_max0_eq_zero (by
            have hle := Rat.not_lt.mp hlt
            have h := r_sub_le hle (Rat.le_refl (a := mpMax g))
            rwa [Rat.sub_self] at h), r_sub_zero]
          refine finSum_le fun j => ?_
          by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
          · simp only [hrj, ↓reduceIte]
            by_cases hz : β j = 0
            · rw [hf_zero j hz]; exact L0BwenProb.rat_max_ge_left _ _
            · have hne1 : nd.raw j ≠ 1#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.1
              have hne2 : nd.raw j ≠ 2#8 := by rw [hrj]; exact (bv8_3_add_ne g).2.2
              exact Rat.le_trans (hf_le_g j hne1 hne2 hz) (L0BwenProb.rat_max_ge_right _ _)
          · simp [hrj]
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Rat.sub_self]; exact Rat.le_refl
    have hsplit_c : finSum (fun j : Fin P.p =>
        if nd.raw j = 1#8 then 0
        else if nd.raw j = 2#8 then C j
        else max 0 (C j - lam0 j - μ)) =
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) + finSum hM := by
      rw [← finSum_add]
      refine finSum_congr fun j => ?_
      dsimp only [hM]
      by_cases h1 : nd.raw j = 1#8
      · simp [h1, Rat.add_zero]
      · by_cases h2 : nd.raw j = 2#8
        · simp [h2, Rat.add_zero]
        · simp [h1, h2, Rat.zero_add]
    rw [hsplit_c, hpart2] at hD
    unfold unifiedL0Obj
    have hf_le : finSum f ≤
        (finSum (fun j : Fin P.p => if nd.raw j = 0#8 then max 0 (C j - lam0 j - μ) else 0) +
         finSum (fun g : Fin 64 =>
           if bit64Test nd.mm g.val then
             finSum (fun j : Fin P.p =>
               if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
           else 0)) -
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) := by
      rw [hf_part]
      have h := r_add_le hund_le hmp_le
      rwa [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h
    rw [r_sub_mul] at hmu_nn
    exact r_tr hD (r_wd_combine hsq hsplit hfit_nn hmu_nn hf1_nn hf_le)

/-- **Bulk `FIXED0` Screening Soundness (`<= std3`).** -/
theorem l0c1_screen_fix0_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : L0C1Node P.p} {θ : RVec P.n} {C : Fin P.p → Rat} {clG : Nat → Rat}
    {mpMax : Fin 64 → Rat} {μ D_lo G U_M : Rat} {β : RVec P.p}
    (hval : L0C1ValidProb P lam0 flags nComps compId)
    (hwf : L0C1NodeWf flags compId nd)
    (hfeas : L0C1Feas P flags K dmin compId β)
    (hcons : L0C1NodeConsistent nd β)
    (hC : ∀ j : Fin P.p, nd.raw j ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + C j)
    (hμ : 0 ≤ μ)
    (_hk1 : finCount (fun j : Fin P.p => nd.raw j == 2#8) ≤ K)
    (hmp : ∀ g : Fin 64, bit64Test nd.mm g.val = true →
      ∀ j : Fin P.p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g)
    (hcl : l0c1HasCompDist flags = true →
      ∀ c : Nat, c < nComps → 0 ≤ clG c ∧
        ∀ j : Fin P.p, compId j = c → nd.raw j = 0#8 → C j - lam0 j - μ ≤ clG c)
    (hD : D_lo ≤ dot P.y θ - (1 / 2) * normSq θ -
      ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 =>
        if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) +
        finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 =>
          if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)
      else
        finSum (fun j : Fin P.p =>
          if nd.raw j = 1#8 then 0
          else if nd.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - μ))))
    (hG : U_M - D_lo ≤ G) (hU : unifiedL0Obj P lam0 β ≤ U_M)
    (j₀ : Fin P.p) (hu : nd.raw j₀ = 0#8) (hscr : C j₀ + G < lam0 j₀ + μ) :
    β j₀ = 0 := Classical.byContradiction fun hnz0 => by
  let nd' : L0C1Node P.p := ⟨fun j => if j = j₀ then 2#8 else nd.raw j, nd.mm⟩
  have hcons' : L0C1NodeConsistent nd' β := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g hg => ?_⟩
    · dsimp only [nd'] at h1; by_cases hj : j = j₀
      · subst hj; simp at h1
      · simp only [hj, ↓reduceIte] at h1; exact hcons.1 j h1
    · dsimp only [nd'] at h2; by_cases hj : j = j₀
      · subst hj; exact hnz0
      · simp only [hj, ↓reduceIte] at h2; exact hcons.2.1 j h2
    · obtain ⟨j, hj, hnz⟩ := hcons.2.2 g hg
      have hne : j ≠ j₀ := fun heq => (bv8_3_add_ne g).1 (hj.symm.trans (heq ▸ hu))
      exact ⟨j, by dsimp only [nd']; simp [hne, hj], hnz⟩
  have hwf' : L0C1NodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · dsimp only [nd']; by_cases hj : j = j₀
      · simp [hj]
      · simp only [hj, ↓reduceIte]; exact hwf.1 j
    · dsimp only [nd'] at h1 h2
      have hne1 : j₁ ≠ j₀ := fun h => by
        subst h; simp only [↓reduceIte] at h1; exact (bv8_3_add_ne g).2.2 h1.symm
      have hne2 : j₂ ≠ j₀ := fun h => by
        subst h; simp only [↓reduceIte] at h2; exact (bv8_3_add_ne g).2.2 h2.symm
      simp only [hne1, hne2, ↓reduceIte] at h1 h2
      exact hwf.2 hcd g j₁ j₂ h1 h2
  have hk1' : finCount (fun j : Fin P.p => nd'.raw j == 2#8) =
      finCount (fun j : Fin P.p => nd.raw j == 2#8) + 1 := by
    have hupd := finCount_update (fun j : Fin P.p => nd.raw j == 2#8) j₀ true
    have hEq : (fun j : Fin P.p => nd'.raw j == 2#8) =
        (fun j => if j = j₀ then true else (nd.raw j == 2#8)) := by
      funext j; dsimp only [nd']; by_cases hj : j = j₀ <;> simp [hj]
    simp only [hu, beq_iff_eq, show ¬(0#8 = 2#8) from by decide, ↓reduceIte, Nat.add_zero] at hupd
    rw [hEq]; exact hupd
  have hk1Le' : finCount (fun j : Fin P.p => nd'.raw j == 2#8) ≤ K := by
    have hle := l0c1_fixed1_add_mp_le_support hcons'
    have hc := cardFeas_le_cap hfeas.2.1
    have hcap : (l0c1CardMode flags K).cap = K := by unfold l0c1CardMode; split <;> rfl
    rw [hcap] at hc
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hle hc)
  have hD' : D_lo + (lam0 j₀ + μ - C j₀) ≤
      dot P.y θ - (1 / 2) * normSq θ -
      ((K - finCount (fun j : Fin P.p => nd'.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j : Fin P.p => if nd'.raw j = 2#8 then lam0 j else 0) +
      finSum (fun g : Fin 64 => if bit64Test nd'.mm g.val then max 0 (μ - mpMax g) else 0) -
      (if l0c1HasCompDist flags then
        finSum (fun j : Fin P.p => if nd'.raw j = 2#8 then C j else 0) +
        finSum (fun c : Fin nComps => clG c.val) +
        finSum (fun g : Fin 64 => if bit64Test nd'.mm g.val then max 0 (mpMax g - μ) else 0)
      else
        finSum (fun j : Fin P.p =>
          if nd'.raw j = 1#8 then 0
          else if nd'.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - μ))) := by
    have hsubK : ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) =
        ((K - finCount (fun j : Fin P.p => nd'.raw j == 2#8) : Nat) : Rat) + 1 := by
      have h1 : K - finCount (fun j : Fin P.p => nd.raw j == 2#8) =
          (K - finCount (fun j : Fin P.p => nd'.raw j == 2#8)) + 1 := by
        rw [hk1']
        have hlt : finCount (fun j : Fin P.p => nd.raw j == 2#8) < K := by
          rw [hk1'] at hk1Le'; exact Nat.lt_of_succ_le hk1Le'
        rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
      rw [h1, Rat.natCast_add]; rfl
    have hlam' : finSum (fun j : Fin P.p => if nd'.raw j = 2#8 then lam0 j else 0) =
        finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀ := by
      rw [← finSum_ite_eq j₀ (lam0 j₀), ← finSum_add]
      refine finSum_congr fun j => ?_
      dsimp only [nd']; by_cases hj : j = j₀
      · subst hj; simp [hu, Rat.zero_add]
      · simp [hj, Rat.add_zero]
    have hC' : finSum (fun j : Fin P.p => if nd'.raw j = 2#8 then C j else 0) =
        finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) + C j₀ := by
      rw [← finSum_ite_eq j₀ (C j₀), ← finSum_add]
      refine finSum_congr fun j => ?_
      dsimp only [nd']; by_cases hj : j = j₀
      · subst hj; simp [hu, Rat.zero_add]
      · simp [hj, Rat.add_zero]
    have hmuE : ((K - finCount (fun j : Fin P.p => nd'.raw j == 2#8) : Nat) : Rat) * μ =
        ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ - μ := by
      rw [hsubK, Rat.add_mul, Rat.one_mul, Rat.add_sub_cancel]
    by_cases hcd : l0c1HasCompDist flags = true
    · simp only [hcd, ↓reduceIte] at hD ⊢
      rw [hlam', hC', hmuE]
      have h1 := r_ar (c := lam0 j₀ + μ - C j₀) hD
      have heq :
          dot P.y θ - (1 / 2) * normSq θ -
            ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ +
            finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
            finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
            (finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) +
              finSum (fun c : Fin nComps => clG c.val) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd.mm g.val then max 0 (mpMax g - μ) else 0)) +
            (lam0 j₀ + μ - C j₀) =
          dot P.y θ - (1 / 2) * normSq θ -
            (((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ - μ) +
            (finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
            finSum (fun g : Fin 64 => if bit64Test nd'.mm g.val then max 0 (μ - mpMax g) else 0) -
            (finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) + C j₀ +
              finSum (fun c : Fin nComps => clG c.val) +
              finSum (fun g : Fin 64 =>
                if bit64Test nd'.mm g.val then max 0 (mpMax g - μ) else 0)) := by
        dsimp only [nd']; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rwa [heq] at h1
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hD ⊢
      have hdiffC : finSum (fun j : Fin P.p =>
          if nd'.raw j = 1#8 then 0 else if nd'.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - μ)) ≤
        finSum (fun j : Fin P.p =>
          if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then C j
          else max 0 (C j - lam0 j - μ)) + C j₀ := by
        rw [← finSum_ite_eq j₀ (C j₀), ← finSum_add]
        refine finSum_le fun j => ?_
        dsimp only [nd']; by_cases hj : j = j₀
        · subst hj
          have hne1 : (0#8 : BitVec 8) ≠ 1#8 := by decide
          have hne2 : (0#8 : BitVec 8) ≠ 2#8 := by decide
          have hm0 := L0BwenProb.rat_max_ge_left (0 : Rat) (C j - lam0 j - μ)
          simp only [hu, hne1, hne2, ↓reduceIte]
          have h := r_ar (c := C j) hm0; rwa [Rat.zero_add] at h
        · simp only [hj, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
      rw [hlam', hmuE]
      have h1 := r_ar (c := lam0 j₀ + μ - C j₀) hD
      have h2 := r_sub_le (Rat.le_refl (a := dot P.y θ - (1 / 2) * normSq θ -
          (((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ - μ) +
          (finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
          finSum (fun g : Fin 64 => if bit64Test nd'.mm g.val then max 0 (μ - mpMax g) else 0)))
        hdiffC
      have heq :
          dot P.y θ - (1 / 2) * normSq θ -
            ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ +
            finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
            finSum (fun g : Fin 64 => if bit64Test nd.mm g.val then max 0 (μ - mpMax g) else 0) -
            finSum (fun j : Fin P.p =>
              if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then C j
              else max 0 (C j - lam0 j - μ)) +
            (lam0 j₀ + μ - C j₀) =
          dot P.y θ - (1 / 2) * normSq θ -
            (((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ - μ) +
            (finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) + lam0 j₀) +
            finSum (fun g : Fin 64 => if bit64Test nd'.mm g.val then max 0 (μ - mpMax g) else 0) -
            (finSum (fun j : Fin P.p =>
              if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then C j
              else max 0 (C j - lam0 j - μ)) + C j₀) := by
        dsimp only [nd']; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rw [heq] at h1
      exact r_tr h1 h2
  have hwd := l0c1_node_weak_duality hval hwf' hfeas hcons'
    (fun j hj => hC j (by
      dsimp only [nd'] at hj; by_cases h : j = j₀
      · subst h; rw [hu]; decide
      · simp only [h, ↓reduceIte] at hj; exact hj))
    hμ hk1Le'
    (fun g hg j hj => by
      dsimp only [nd'] at hj
      have hne : j ≠ j₀ := fun h => by
        subst h; simp only [↓reduceIte] at hj; exact (bv8_3_add_ne g).2.2 hj.symm
      simp only [hne, ↓reduceIte] at hj
      exact hmp g hg j hj)
    (fun hcd c hc => ⟨(hcl hcd c hc).1, fun j hcj huj => by
      dsimp only [nd'] at huj
      by_cases h : j = j₀
      · subst h; simp at huj
      · simp only [h, ↓reduceIte] at huj; exact (hcl hcd c hc).2 j hcj huj⟩)
    hD'
  have h1 : U_M - D_lo + C j₀ < lam0 j₀ + μ := r_le_lt (r_ar (c := C j₀) hG) (by
    rwa [Rat.add_comm] at hscr)
  have h2 : U_M < D_lo + (lam0 j₀ + μ - C j₀) := by
    have h := Rat.add_lt_add_right (c := D_lo - C j₀).mpr h1
    have hL : U_M - D_lo + C j₀ + (D_lo - C j₀) = U_M := by
      simp only [Rat.sub_eq_add_neg]
      rw [show U_M + -D_lo + C j₀ + (D_lo + -C j₀) =
          U_M + (-D_lo + D_lo) + (C j₀ + -C j₀) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
    have hR : lam0 j₀ + μ + (D_lo - C j₀) = D_lo + (lam0 j₀ + μ - C j₀) := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rwa [hL, hR] at h
  exact Rat.not_le.mpr (r_lt_le h2 hwd) hU

/-! ## 3. `L0C1PoolInv` Transitions & End-of-Replay Rashomon / Min-Effect Theorems -/

theorem l0c1_poolInv_init_node {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {initNd : L0C1Node P.p}
    {extra : RVec P.p → Prop}
    (hwf : L0C1NodeWf flags compId initNd)
    (hcov : ∀ β : RVec P.p, L0C1NodeConsistent initNd β ∨ extra β) :
    L0C1PoolInv P lam0 flags K dmin compId M TopMPool.empty tol [initNd] [] extra := by
  refine ⟨⟨Nat.zero_le _, (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h)⟩,
    (fun nd hnd => by simp only [List.mem_singleton] at hnd; subst hnd; exact hwf),
    (fun _ h => by cases h), (fun β _ => ?_)⟩
  rcases hcov β with hcons | hex
  · exact Or.inr (Or.inl ⟨initNd, List.mem_singleton.mpr rfl, hcons⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

theorem l0c1_poolInv_init (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (tol : Rat) :
    L0C1PoolInv P lam0 flags K dmin compId M TopMPool.empty tol [l0c1RootNode P.p] [] := by
  refine l0c1_poolInv_init_node ?_ fun β => Or.inl ?_
  · exact ⟨fun _ => Or.inl rfl, fun _ g _ _ h1 _ => False.elim ((bv8_3_add_ne g).1 h1.symm)⟩
  · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun g h => ?_⟩
    have hz : (((0#64 : BitVec 64) >>> g.val) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    dsimp only [l0c1RootNode] at h; rw [hz] at h; cases h

theorem l0c1_poolInv_defer {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) [] extra)
    (hdef : ∀ β : RVec P.p, L0C1NodeConsistent nd β → extra β) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol rest [] extra := by
  refine ⟨hinv.1, fun x hx => hinv.2.1 x (List.mem_cons_of_mem _ hx),
    (fun _ h => by cases h), fun β hβ => ?_⟩
  rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | ⟨_, hm, _⟩ | h4 | hex
  · exact Or.inl h1
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hdef β hcons))))
    · exact Or.inr (Or.inl ⟨x, hr, hcons⟩)
  · cases hm
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

theorem l0c1_poolInv_unsharded {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {cws : List (BitVec 64)}
    (hflags : cws.getD 3 0#64 = flags)
    (hno : l0c1IsSharded flags = false)
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol [] []
      (l0c1FrontierExtra P.n P.p cws)) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol [] [] := by
  have ⟨hnoD, hnoI⟩ : l0c1HasShardDefer flags = false ∧ l0c1HasShardInit flags = false := by
    unfold l0c1IsSharded at hno
    cases hd : l0c1HasShardDefer flags <;> cases hi : l0c1HasShardInit flags <;>
      simp [hd, hi] at hno ⊢
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2.2 β hβ with h1 | h2 | h3 | h4 | hex
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exfalso
    unfold l0c1FrontierExtra at hex
    rw [hflags, hnoI, hnoD] at hex
    rcases hex with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

theorem l0c1_poolInv_flush_tile {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {stack : List (L0C1Node P.p)} {tile : List (L0C1TileLeaf P.p)}
    {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol stack tile extra)
    (hchk : ∀ lf ∈ tile, ∀ β : RVec P.p,
      L0C1Feas P flags K dmin compId β → L0C1NodeConsistent lf.nd β →
      lf.cut - unifiedL0Obj P lam0 β ≤ tol) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol stack [] extra := by
  refine ⟨hinv.1, hinv.2.1, (fun _ h => by cases h), fun β hβ => ?_⟩
  rcases hinv.2.2.2 β hβ with hp | hs | ⟨lf, hlf, hcons⟩ | hcut | hex
  · exact Or.inl hp
  · exact Or.inr (Or.inl hs)
  · have hgap := hchk lf hlf β hβ hcons
    have hlv := (hinv.2.2.1 lf hlf).2
    cases hk : lf.kind with
    | dualPrune =>
      have hlv' := hlv.2.2.2; rw [hk] at hlv'
      rcases hlv' with ⟨hfull, hMpos, hcutEq⟩
      rw [hcutEq] at hgap
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfull, hMpos, hgap⟩)))
    | closeLeaf a =>
      have hlv' := hlv.2.2.2; rw [hk] at hlv'
      rcases hlv' with ⟨ha, _, hcutEq, hleaf, hconsA⟩
      have hsupp : suppEq β (pool.beta a) := fun j => by
        rcases hleaf j with hf0 | hf1
        · exact ⟨fun _ => hconsA.1 j hf0, fun _ => hcons.1 j hf0⟩
        · exact ⟨fun h => absurd h (hcons.2.1 j hf1), fun h => absurd h (hconsA.2.1 j hf1)⟩
      rw [hcutEq] at hgap
      exact Or.inl ⟨a, ha, hsupp, hgap⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcut)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

private theorem l0c1_fin_pigeonhole_lt : ∀ {M k : Nat}, k < M → ∀ g : Fin M → Fin k,
    ∃ i j : Fin M, i ≠ j ∧ g i = g j
  | 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | M + 1, 0, _, g => Fin.elim0 (g ⟨0, Nat.zero_lt_succ M⟩)
  | M + 1, k + 1, hlt, g => by
    let last : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
    by_cases hhit : ∃ i : Fin M, g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g last
    · rcases hhit with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, fun heq =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val heq), hi⟩
    · let dropVal (x : Fin (k + 1)) (hne : x ≠ g last) : Fin k :=
        if h : x.val < (g last).val then
          ⟨x.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (g last).isLt)⟩
        else ⟨x.val - 1, by
          have hneV : x.val ≠ (g last).val := fun hv => hne (Fin.ext hv)
          have hgt : (g last).val < x.val :=
            Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (Ne.symm hneV)
          exact Nat.sub_lt_left_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
            (Nat.add_comm k 1 ▸ x.isLt)⟩
      let g' : Fin M → Fin k := fun i =>
        dropVal (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun heq => hhit ⟨i, heq⟩)
      obtain ⟨i, j, hij, hgeq⟩ := l0c1_fin_pigeonhole_lt (Nat.lt_of_succ_lt_succ hlt) g'
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
        fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq)), ?_⟩
      have hveq : (dropVal (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun heq => hhit ⟨i, heq⟩)).val =
          (dropVal (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun heq => hhit ⟨j, heq⟩)).val :=
        congrArg Fin.val hgeq
      have hni : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (g last).val :=
        fun hv => hhit ⟨i, Fin.ext hv⟩
      have hnj : (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (g last).val :=
        fun hv => hhit ⟨j, Fin.ext hv⟩
      have hval_drop : ∀ (x : Fin (k + 1)) (hne : x ≠ g last),
          (dropVal x hne).val = if x.val < (g last).val then x.val else x.val - 1 := by
        intro x hne; dsimp only [dropVal]; split <;> rfl
      rw [hval_drop _ (fun heq => hhit ⟨i, heq⟩), hval_drop _ (fun heq => hhit ⟨j, heq⟩)] at hveq
      split at hveq
      · split at hveq
        · exact Fin.ext hveq
        · rename_i hlti hnj_lt
          have hgtj : (g last).val < (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
            Nat.lt_of_le_of_ne (Nat.not_lt.mp hnj_lt) (Ne.symm hnj)
          have hgej : (g last).val ≤ (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 :=
            Nat.le_sub_one_of_lt hgtj
          rw [← hveq] at hgej
          exact absurd hlti (Nat.not_lt_of_ge hgej)
      · split at hveq
        · rename_i hni_lt hltj
          have hgti : (g last).val < (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val :=
            Nat.lt_of_le_of_ne (Nat.not_lt.mp hni_lt) (Ne.symm hni)
          have hgei : (g last).val ≤ (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 :=
            Nat.le_sub_one_of_lt hgti
          rw [hveq] at hgei
          exact absurd hltj (Nat.not_lt_of_ge hgei)
        · rename_i hni_lt hnj_lt
          have hgti : 1 ≤ (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val :=
            Nat.lt_of_le_of_lt (Nat.zero_le _)
              (Nat.lt_of_le_of_ne (Nat.not_lt.mp hni_lt) (Ne.symm hni))
          have hgtj : 1 ≤ (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
            Nat.lt_of_le_of_lt (Nat.zero_le _)
              (Nat.lt_of_le_of_ne (Nat.not_lt.mp hnj_lt) (Ne.symm hnj))
          have h := congrArg (· + 1) hveq
          rw [Nat.sub_add_cancel hgti, Nat.sub_add_cancel hgtj] at h
          exact Fin.ext h

theorem l0c1_empty_to_rashomon_opt {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol [] []) :
    L0C1PoolValid P lam0 flags K dmin compId M pool ∧
    (∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta (M - 1)) - unifiedL0Obj P lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      suppEq β (pool.beta a) →
      pool.pHi a - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, L0C1Feas P flags K dmin compId (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = M) := by
  refine ⟨hinv.1, ?_, ?_, ?_⟩
  · intro β hβ hnot
    rcases hinv.2.2.2 β hβ with ⟨a, ha, hs, _⟩ | ⟨_, hm, _⟩ | ⟨_, hm, _⟩ | ⟨hfull, hMpos, hcut⟩ | hf
    · exact False.elim (hnot a ha hs)
    · cases hm
    · cases hm
    · have hobj := (hinv.1.2.1 (M - 1) (by rw [hfull]; exact Nat.sub_lt hMpos (by decide))).2
      exact ⟨hfull, hMpos, hcut, r_tr (r_sub_le hobj Rat.le_refl) hcut⟩
    · exact False.elim hf
  · intro a ha β hβ hsupp
    have hobj := (hinv.1.2.1 a ha).2
    rcases hinv.2.2.2 β hβ with
      ⟨b, hb, hsb, hgap⟩ | ⟨_, hm, _⟩ | ⟨_, hm, _⟩ | ⟨hfull, hMpos, hcut⟩ | hf
    · have hab : a = b := by
        by_cases h : a = b
        · exact h
        · exact False.elim (hinv.1.2.2.1 a b ha hb h (suppEq_trans (suppEq_symm hsupp) hsb))
      subst hab; exact ⟨hgap, r_tr (r_sub_le hobj Rat.le_refl) hgap⟩
    · cases hm
    · cases hm
    · have haM : a ≤ M - 1 := Nat.le_sub_one_of_lt (hfull ▸ ha)
      have hMlt : M - 1 < pool.len := by rw [hfull]; exact Nat.sub_lt hMpos (by decide)
      have hsort := hinv.1.2.2.2 a (M - 1) haM hMlt
      have h1 := r_tr (r_sub_le hsort Rat.le_refl) hcut
      exact ⟨h1, r_tr (r_sub_le hobj Rat.le_refl) h1⟩
    · exact False.elim hf
  · intro f hf hdist
    have hle := hinv.1.1
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := Nat.lt_of_le_of_ne hle heq
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := by
        intro i
        rcases hinv.2.2.2 (f i) (hf i) with
          ⟨a, ha, hs, _⟩ | ⟨_, hm, _⟩ | ⟨_, hm, _⟩ | ⟨hfull, _, _⟩ | hfx
        · exact ⟨⟨a, ha⟩, hs⟩
        · cases hm
        · cases hm
        · exact absurd hfull heq
        · exact False.elim hfx
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases l0c1_fin_pigeonhole_lt hlt g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i; have hfj := hg j; rw [hgeq] at hfi
      exact hdist i j hij (suppEq_trans hfi (suppEq_symm hfj))

theorem l0c1_empty_to_global_opt {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hpos : 1 ≤ pool.len)
    (hinv : L0C1PoolInv P lam0 flags K dmin compId 1 pool tol [] []) :
    pool.len = 1 ∧ L0C1Feas P flags K dmin compId (pool.beta 0) ∧
    unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
    ∀ γ : RVec P.p, L0C1Feas P flags K dmin compId γ →
      pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ tol ∧
      unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ tol := by
  have hr := l0c1_empty_to_rashomon_opt hinv
  have h1 : pool.len = 1 := Nat.le_antisymm hr.1.1 hpos
  have h0lt : 0 < pool.len := h1 ▸ Nat.zero_lt_one
  have h0 := hr.1.2.1 0 h0lt
  refine ⟨h1, h0.1, h0.2, fun γ hγ => ?_⟩
  by_cases hs : suppEq γ (pool.beta 0)
  · exact hr.2.2.1 0 h0lt γ hγ hs
  · have hnot : ∀ a < pool.len, ¬ suppEq γ (pool.beta a) := fun a ha => by
      have : a = 0 := Nat.lt_one_iff.mp (h1 ▸ ha)
      subst this; exact hs
    have h2 := hr.2.1 γ hγ hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

theorem l0c1_empty_to_min_effect_rashomon_opt {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p}
    (hmf : l0c1HasMinEff flags = true) (hδ : 0 < dmin)
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol [] []) :
    L0C1PoolValid P lam0 flags K dmin compId M pool ∧
    (∀ a : Nat, a < pool.len → MinEffectFeas dmin (pool.beta a)) ∧
    (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
      ∃ j : Fin P.p, dmin ≤ (pool.beta a j - pool.beta b j).abs) ∧
    (∀ a : Nat, a < pool.len →
      (supportCount (pool.beta a) : Rat) * dmin ≤ l1Norm (pool.beta a) ∧
      (supportCount (pool.beta a) : Rat) * ratSq dmin ≤ normSq (pool.beta a)) ∧
    (∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta (M - 1)) - unifiedL0Obj P lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      suppEq β (pool.beta a) →
      pool.pHi a - unifiedL0Obj P lam0 β ≤ tol ∧
        unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, L0C1Feas P flags K dmin compId (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = M) := by
  have hr := l0c1_empty_to_rashomon_opt hinv
  have hnd := l0_topm_nondeg_min_effect (p := P.p) hδ
  have hme : ∀ a : Nat, a < pool.len → MinEffectFeas dmin (pool.beta a) :=
    fun a ha => (hr.1.2.1 a ha).1.2.2.1 hmf
  refine ⟨hr.1, hme, fun a b ha hb hne => hnd.1 _ _ (hme a ha) (hme b hb)
      (hr.1.2.2.1 a b ha hb hne),
    fun a ha => hnd.2 _ (hme a ha), hr.2.1, hr.2.2.1, hr.2.2.2⟩

end

#assert_std3 l0c1ProbBytesSize_eq_of_valid
#assert_std3 l0c1WorkBytes_eq_of_valid
#assert_std3 l0c1_probBuf_split
#assert_std3 validatedL0C1Prob_eq_decodeProbWords
#assert_std3 l0c1_node_weak_duality
#assert_std3 l0c1_screen_fix0_sound
#assert_std3 l0c1_poolInv_init_node
#assert_std3 l0c1_poolInv_init
#assert_std3 l0c1_poolInv_defer
#assert_std3 l0c1_poolInv_unsharded
#assert_std3 l0c1_poolInv_flush_tile
#assert_std3 l0c1_empty_to_rashomon_opt
#assert_std3 l0c1_empty_to_global_opt
#assert_std3 l0c1_empty_to_min_effect_rashomon_opt

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
