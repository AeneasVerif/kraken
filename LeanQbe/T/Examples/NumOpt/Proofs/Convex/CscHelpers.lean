/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `NumOpt.Proofs.CscHelpers`: Shared Pure & Framing Lemmas for `BWN2` Sparse CSC Proofs

Zero-duplication shared library imported by all parallel `Proofs/Csc/*` leaf modules:
1. `BWN2` sizing bounds (`bwen2ProbBytesSize_eq_of_valid`, `bwen2ProbBytesSize_lt_2_60`).
2. Bidirectional `BWN2` wire-buffer split (`bwn2_probBuf_split`) and `work_csc_check_split`.
3. Exact `decodeBwn2ProbWords` reconstruction (`decodeBwn2ProbWords_of_parsed_validated`).
4. Monotonicity of `PrimalResRowState` in update count (`primalResRowState_mono`) for sparse
   scatter updates.
5. Sparse column Rump dot-product invariant (`CscDotAccState`, `cscDotAccState_init`,
   `cscDotAccState_step`, `cscDotAccState_enclosure`) bridged via `WireCsc.finSum_eq_csc_sum_slice`.
6. Group-accessor and `CscProbMem` framing helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 0. Pure-Kernel `Nat` / `Rat` / `BWN2` Micro-Kit -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem n_le_add_r (a b : Nat) : a ≤ a + b := Nat.le_add_right a b
private theorem n_le_add_l (a b : Nat) : b ≤ a + b := Nat.le_add_left b a
private theorem n_le_add2 (a b c : Nat) : a ≤ a + b + c :=
  Nat.le_trans (n_le_add_r a b) (n_le_add_r _ c)
private theorem n_le_add3 (a b c d : Nat) : a ≤ a + b + c + d :=
  Nat.le_trans (n_le_add2 a b c) (n_le_add_r _ d)
private theorem n_le_of_mul8_eq {a b : Nat} (h : a * 8 = b * 8) : a = b :=
  Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) h
private theorem n_eq_zero_of_lt_one {a : Nat} (h : a < 1) : a = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

private theorem bwenAlign8_le_add7 (x : Nat) : bwenAlign8 x ≤ x + 7 :=
  Nat.div_mul_le_self (x + 7) 8

private theorem bwenAlign8_ge (x : Nat) : x ≤ bwenAlign8 x := by
  unfold bwenAlign8
  have h := Nat.lt_div_mul_add (a := x + 7) (b := 8) (by decide)
  exact Nat.le_of_add_le_add_right (b := 8) (Nat.succ_le_of_lt h)

private theorem bwenAlign8_half_ge (k : Nat) : k ≤ 2 * (bwenAlign8 (k * 4) / 8) := by
  have h1 : k * 4 ≤ bwenAlign8 (k * 4) := bwenAlign8_ge (k * 4)
  have h2 : bwenAlign8 (k * 4) = 2 * (bwenAlign8 (k * 4) / 8) * 4 := by
    calc bwenAlign8 (k * 4) = bwenAlign8 (k * 4) / 8 * 8 := (bwenAlign8_div8_mul8 (k * 4)).symm
      _ = bwenAlign8 (k * 4) / 8 * (2 * 4) := rfl
      _ = 2 * (bwenAlign8 (k * 4) / 8) * 4 := by ac_rfl
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 4)

private theorem bwn2_getSlice (pws : List (BitVec 64)) (off len k : Nat)
    (hk : k < len) (hfit : off + len ≤ pws.length) :
    ((pws.drop off).take len).getD k 0#64 = pws.getD (off + k) 0#64 := by
  have hlen : k < ((pws.drop off).take len).length := by
    rw [List.length_take, List.length_drop]
    exact Nat.lt_min.mpr ⟨hk, Nat.lt_of_lt_of_le hk (Nat.le_sub_of_add_le' hfit)⟩
  rw [getD_eq_getElem _ _ _ hlen, List.getElem_take, List.getElem_drop,
    getElem_eq_getD pws 0#64 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hfit) rfl]

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.zero_add] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_ar (c := -b) h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a := (Rat.lt_iff_sub_pos a b).mp h
private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b :=
  (Rat.lt_iff_sub_pos a b).mpr h
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_half_lt_one : (1 / 2 : Rat) < 1 := by
  have hpos : (0 : Rat) < 1 / 2 := rat_div_pos (by decide) (by decide)
  have hsum : (1 / 2 : Rat) + 1 / 2 = 1 := by
    rw [← r_add_div]
    have h2 : (1 : Rat) + 1 = 2 := by
      change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
    rw [h2, Rat.div_def, Rat.mul_inv_cancel 2 (by decide)]
  have hdiff : (1 : Rat) - 1 / 2 = 1 / 2 := by
    calc (1 : Rat) - 1 / 2 = (1 / 2 + 1 / 2) - 1 / 2 := by rw [hsum]
      _ = 1 / 2 + (1 / 2 + -(1 / 2)) := by rw [Rat.sub_eq_add_neg, Rat.add_assoc]
      _ = 1 / 2 := by rw [Rat.add_neg_cancel, Rat.add_zero]
  exact r_lt_of_sub_pos (hdiff.symm ▸ hpos)
private theorem r_quarter_eq_half_sq : (1 / 2 : Rat) * (1 / 2) = 1 / 4 := by
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h4ne : (4 : Rat) ≠ 0 := by decide
  have h22 : (2 : Rat) * 2 = 4 := by
    change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
  have h1 : (1 / 2 : Rat) * (1 / 2) * 4 = 1 := by
    rw [← h22, show (1 / 2 : Rat) * (1 / 2) * (2 * 2) = ((1 / 2 : Rat) * 2) * ((1 / 2 : Rat) * 2)
      by ac_rfl, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 h2ne, Rat.one_mul]
  have h2 := congrArg (· * (4 : Rat)⁻¹) h1
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel 4 h4ne, Rat.mul_one, ← Rat.div_def] at h2
private theorem r_two_mul_quarter : (2 : Rat) * (1 / 4) = 1 / 2 := by
  rw [← r_quarter_eq_half_sq, ← Rat.mul_assoc, Rat.div_def 1 2, Rat.one_mul,
    Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
private theorem r_u64_lt_one : u64 < 1 := by
  have h1 : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  exact r_le_lt h1 r_half_lt_one

public section

/-! ## 1. `BWN2` Sizing Bounds -/

theorem bwen2ProbBytesSize_eq_of_valid {n p ng nnz : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hng : ng ≤ p) (hnnz : nnz ≤ n * p) :
    bwen2ProbBytesSize n p ng nnz =
      let base := bwen2WireHdrBytes + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 +
        n * 8 + p * 40
      if ng > 0 then base + bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8
      else base := by
  unfold bwenMaxDim at hnM hpM
  unfold bwen2ProbBytesSize bwenMaxDim
  have hfalse : (n == 0 || p == 0 || n > 1048576 || p > 1048576 ||
      ng > p || nnz > n * p) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.not_lt.mpr hnM⟩,
      Nat.not_lt.mpr hpM⟩, Nat.not_lt.mpr hng⟩, Nat.not_lt.mpr hnnz⟩
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwen2ProbBytesSize_lt_2_60 (n p ng nnz : Nat) :
    bwen2ProbBytesSize n p ng nnz < 2 ^ 60 := by
  unfold bwen2ProbBytesSize bwenMaxDim bwen2WireHdrBytes
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    dsimp only
    have hn : n ≤ 1048576 := Nat.not_lt.mp h.1.1.1.2
    have hp : p ≤ 1048576 := Nat.not_lt.mp h.1.1.2
    have hng : ng ≤ p := Nat.not_lt.mp h.1.2
    have hnp : n * p ≤ 1048576 * 1048576 := Nat.mul_le_mul hn hp
    have hnnz : nnz ≤ 1048576 * 1048576 := Nat.le_trans (Nat.not_lt.mp h.2) hnp
    have hbase : 64 + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 + n * 8 + p * 40 ≤
        64 + (1048576 + 1) * 8 + (1048576 * 1048576 * 4 + 7) +
          1048576 * 1048576 * 8 + 1048576 * 8 + 1048576 * 40 := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.le_refl _) (Nat.mul_le_mul_right 8 (Nat.add_le_add_right hp 1)))
        (Nat.le_trans (bwenAlign8_le_add7 _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hnnz) 7)))
        (Nat.mul_le_mul_right 8 hnnz)) (Nat.mul_le_mul_right 8 hn)) (Nat.mul_le_mul_right 40 hp)
    split
    · have hngM : ng ≤ 1048576 := Nat.le_trans hng hp
      have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbase
        (Nat.le_trans (bwenAlign8_le_add7 _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7)))
        (Nat.le_trans (bwenAlign8_le_add7 _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7)))
        (Nat.mul_le_mul_right 8 hngM)
      exact Nat.lt_of_le_of_lt htot (by decide)
    · exact Nat.lt_of_le_of_lt hbase (by decide)

end

private theorem bwn2_pws_length_eq {n p ng nnz len : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hng : ng ≤ p) (hnnz : nnz ≤ n * p)
    (hsz : bwen2ProbBytesSize n p ng nnz = len * 8) :
    let offCore := 8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p
    len = if ng = 0 then offCore
      else offCore + bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + ng := by
  dsimp only
  rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng hnnz] at hsz
  dsimp only [bwen2WireHdrBytes] at hsz
  have hrowA := bwenAlign8_div8_mul8 (nnz * 4)
  have hbaseMul : (8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p) * 8 =
      64 + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 + n * 8 + p * 40 := by
    have hp5 : (p + (p + (p + (p + p)))) * 8 = p * 40 := by
      have h1 : p + (p + (p + (p + p))) = p * 5 := by
        have h : p * 5 = p * (1 + (1 + (1 + (1 + 1)))) := rfl
        rw [h, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [h1, Nat.mul_assoc]
    have hre : 8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p =
        (8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n) + (p + (p + (p + (p + p)))) := by
      ac_rfl
    rw [hre, Nat.add_mul, hp5, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, hrowA]
  by_cases h0 : ng = 0
  · simp only [h0, ↓reduceIte] at hsz ⊢
    exact (n_le_of_mul8_eq (hbaseMul.trans hsz)).symm
  · have hgt : ng > 0 := Nat.pos_of_ne_zero h0
    simp only [hgt, h0, ↓reduceIte] at hsz ⊢
    have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
    have h2 := bwenAlign8_div8_mul8 (ng * 4)
    have htotMul :
        (8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p +
          bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + ng) * 8 =
        64 + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 + n * 8 + p * 40 +
          bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, hbaseMul, h1, h2]
    exact (n_le_of_mul8_eq (htotMul.trans hsz)).symm

private theorem bwn2_len_ge_core {n p ng nnz len : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hng : ng ≤ p) (hnnz : nnz ≤ n * p)
    (hsz : bwen2ProbBytesSize n p ng nnz = len * 8) :
    8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p ≤ len := by
  have h := bwn2_pws_length_eq hn1 hnM hp1 hpM hng hnnz hsz
  dsimp only at h
  by_cases h0 : ng = 0
  · rw [ite_eq_left h0] at h; exact Nat.le_of_eq h.symm
  · rw [ite_eq_right h0] at h; rw [h]; exact n_le_add3 _ _ _ _

private theorem bwn2_step_split (bufPtr : BitVec 64) (pws : List (BitVec 64))
    (k len : Nat) (hkl : k + len ≤ pws.length) :
    array64 (bufPtr + BitVec.ofNat 64 (8 * k)) (pws.drop k) =
      (array64 (bufPtr + BitVec.ofNat 64 (8 * k)) ((pws.drop k).take len) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * (k + len))) (pws.drop (k + len))) := by
  have hle : len ≤ (pws.drop k).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hkl
  rw [array64_split_at _ (pws.drop k) len hle, List.drop_drop,
    BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

public section

/-! ## 2. Bidirectional `BWN2` Wire-Buffer & Work-Buffer Splits -/

theorem bwn2_probBuf_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {R : Mem 64 → Prop}
    (hlay : ParsedCscProbLayout bufPtr pws ps pb) :
    ∃ Rtail : Mem 64 → Prop,
      (∀ m0, (bytes bufPtr (bytes64 pws) ⋆ BwenCscProbMem probOutPtr ps ⋆ R) m0 →
        (CscProbMem probOutPtr ps pb ⋆ Rtail) m0) ∧
      (∀ m0, (CscProbMem probOutPtr ps pb ⋆ Rtail) m0 →
        (bytes bufPtr (bytes64 pws) ⋆ BwenCscProbMem probOutPtr ps ⋆ R) m0) := by
  rcases hlay with ⟨h8, _, _, _, hnE, hpE, hngE, hnnzE, hn1, hnM, hp1, hpM, hngP, hnnzLe,
    hsz, _, hpCol, hpRow, hpVal, hpY, hpLp, hpLn, hpRho, hpLo, hpHi,
    hcolW, hrowW, hvalW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat
  let ng := ps.nGroups.toNat; let nnz := ps.nnz.toNat
  let offCol := 8
  let offRow := offCol + (p + 1)
  let wRow := bwenAlign8 (nnz * 4) / 8
  let offVal := offRow + wRow
  let offY := offVal + nnz
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let wGPtr := bwenAlign8 ((ng + 1) * 4) / 8
  let offGKind := offGPtr + wGPtr
  let wGKind := bwenAlign8 (ng * 4) / 8
  let offGW := offGKind + wGKind
  have hlenLt : 8 * pws.length < 2 ^ 64 := by
    have hlt := bwen2ProbBytesSize_lt_2_60 n p ng nnz
    rw [hsz, Nat.mul_comm] at hlt
    exact Nat.lt_trans hlt (by decide)
  have hrowLen : nnz ≤ 2 * wRow := bwenAlign8_half_ge nnz
  have hlenEq : pws.length = if ng = 0 then offGPtr else offGW + ng :=
    bwn2_pws_length_eq hn1 hnM hp1 hpM hngP hnnzLe hsz
  have hgeCore : offGPtr ≤ pws.length := bwn2_len_ge_core hn1 hnM hp1 hpM hngP hnnzLe hsz
  have hbytesEq : bytes bufPtr (bytes64 pws) = array64 bufPtr pws :=
    (array64_eq_bytes bufPtr pws (Nat.le_of_lt hlenLt)).symm
  have hle_hi : offHi ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hgeCore
  have hle_lo : offLo ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_hi
  have hle_rho : offRho ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_lo
  have hle_ln : offLn ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_rho
  have hle_lp : offLp ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_ln
  have hle_y : offY ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_lp
  have hle_val : offVal ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_y
  have hle_row : offRow ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_val
  have hle_col : offCol ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_row
  have hSplitCore : array64 bufPtr pws =
      (array64 bufPtr (pws.take offCol) ⋆
        array64 ps.pColPtr pb.colPtrWs ⋆
        array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * nnz))
          ((unpackU64ToU32 ((pws.drop offRow).take wRow)).drop nnz) ⋆
        array64 ps.pVals pb.valsWs ⋆
        array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr)) := by
    rw [array64_split_at bufPtr pws offCol hle_col]
    rw [bwn2_step_split bufPtr pws offCol (p + 1) hle_row]
    rw [show offCol + (p + 1) = offRow from rfl, bwn2_step_split bufPtr pws offRow wRow hle_val]
    rw [show offRow + wRow = offVal from rfl, bwn2_step_split bufPtr pws offVal nnz hle_y]
    rw [show offVal + nnz = offY from rfl, bwn2_step_split bufPtr pws offY n hle_lp]
    rw [show offY + n = offLp from rfl, bwn2_step_split bufPtr pws offLp p hle_ln]
    rw [show offLp + p = offLn from rfl, bwn2_step_split bufPtr pws offLn p hle_rho]
    rw [show offLn + p = offRho from rfl, bwn2_step_split bufPtr pws offRho p hle_lo]
    rw [show offRho + p = offLo from rfl, bwn2_step_split bufPtr pws offLo p hle_hi]
    rw [show offLo + p = offHi from rfl, bwn2_step_split bufPtr pws offHi p hgeCore]
    rw [show offHi + p = offGPtr from rfl]
    rw [← hpCol, ← hpRow, ← hpVal, ← hpY, ← hpLp, ← hpLn, ← hpRho, ← hpLo, ← hpHi,
      ← hcolW, ← hvalW, ← hyW, ← hlpW, ← hlnW, ← hrhoW, ← hloW, ← hhiW]
    have hrowUnp : nnz ≤ (unpackU64ToU32 ((pws.drop offRow).take wRow)).length := by
      rw [unpackU64ToU32_length, List.length_take, List.length_drop,
        Nat.min_eq_left (Nat.le_sub_of_add_le' hle_val)]
      exact hrowLen
    rw [array64_eq_array_i32_unpack ps.pRowIdx ((pws.drop offRow).take wRow),
      array_i32_split_at ps.pRowIdx _ nnz hrowUnp, ← hrowW]
    ac_rfl
  by_cases hng0 : ng = 0
  · have hps0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq hng0
    refine ⟨array64 bufPtr (pws.take offCol) ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * nnz))
          ((unpackU64ToU32 ((pws.drop offRow).take wRow)).drop nnz) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr) ⋆ R, ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore] at hm0
      unfold CscProbMem; simp only [hps0, ↓reduceIte, sep_emp]
      exact sep_cast hm0 (by ac_rfl)
    · intro m0 hm0
      unfold CscProbMem at hm0; simp only [hps0, ↓reduceIte, sep_emp] at hm0
      rw [hbytesEq, hSplitCore]
      exact sep_cast hm0 (by ac_rfl)
  · have hngPos' : ng > 0 := Nat.pos_of_ne_zero hng0
    have hpsNe : ps.nGroups ≠ 0#64 := fun h => hng0 (congrArg BitVec.toNat h)
    obtain ⟨hpGp, hpGk, hpGw, hgpW, hgkW, hgwW⟩ := hgPos hngPos'
    simp only [hng0, ↓reduceIte] at hlenEq
    have hGpLen : ng + 1 ≤ 2 * wGPtr := bwenAlign8_half_ge (ng + 1)
    have hGkLen : ng ≤ 2 * wGKind := bwenAlign8_half_ge ng
    have hle_end : offGW + ng ≤ pws.length := Nat.le_of_eq hlenEq.symm
    have hle_gw : offGW ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_end
    have hle_gk : offGKind ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_gw
    have hSplitTail :
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr) =
        (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) (ps.pGroupPtr + BitVec.ofNat 64 (4 * (ng + 1)))
            ((unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).drop (ng + 1)) ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array (t := i32) (ps.pGroupKind + BitVec.ofNat 64 (4 * ng))
            ((unpackU64ToU32 ((pws.drop offGKind).take wGKind)).drop ng) ⋆
          array64 ps.pGroupW pb.gWws ⋆
          array64 (bufPtr + BitVec.ofNat 64 (8 * (offGW + ng))) (pws.drop (offGW + ng))) := by
      rw [bwn2_step_split bufPtr pws offGPtr wGPtr hle_gk]
      rw [show offGPtr + wGPtr = offGKind from rfl,
        bwn2_step_split bufPtr pws offGKind wGKind hle_gw]
      rw [show offGKind + wGKind = offGW from rfl,
        bwn2_step_split bufPtr pws offGW ng hle_end]
      rw [← hpGp, ← hpGk, ← hpGw, ← hgwW]
      have hgpUnp : ng + 1 ≤ (unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).length := by
        rw [unpackU64ToU32_length, List.length_take, List.length_drop,
          Nat.min_eq_left (Nat.le_sub_of_add_le' hle_gk)]
        exact hGpLen
      have hgkUnp : ng ≤ (unpackU64ToU32 ((pws.drop offGKind).take wGKind)).length := by
        rw [unpackU64ToU32_length, List.length_take, List.length_drop,
          Nat.min_eq_left (Nat.le_sub_of_add_le' hle_gw)]
        exact hGkLen
      rw [array64_eq_array_i32_unpack ps.pGroupPtr ((pws.drop offGPtr).take wGPtr),
        array_i32_split_at ps.pGroupPtr _ (ng + 1) hgpUnp, ← hgpW]
      rw [array64_eq_array_i32_unpack ps.pGroupKind ((pws.drop offGKind).take wGKind),
        array_i32_split_at ps.pGroupKind _ ng hgkUnp, ← hgkW]
      ac_rfl
    refine ⟨array64 bufPtr (pws.take offCol) ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * nnz))
          ((unpackU64ToU32 ((pws.drop offRow).take wRow)).drop nnz) ⋆
        array (t := i32) (ps.pGroupPtr + BitVec.ofNat 64 (4 * (ng + 1)))
          ((unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).drop (ng + 1)) ⋆
        array (t := i32) (ps.pGroupKind + BitVec.ofNat 64 (4 * ng))
          ((unpackU64ToU32 ((pws.drop offGKind).take wGKind)).drop ng) ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * (offGW + ng))) (pws.drop (offGW + ng)) ⋆ R,
      ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore, hSplitTail] at hm0
      unfold CscProbMem; simp only [hpsNe, ↓reduceIte]
      exact sep_cast hm0 (by ac_rfl)
    · intro m0 hm0
      unfold CscProbMem at hm0; simp only [hpsNe, ↓reduceIte] at hm0
      rw [hbytesEq, hSplitCore, hSplitTail]
      exact sep_cast hm0 (by ac_rfl)

/-- Split `work` for `bwen_csc_check_bytes`: `64` hdr + `128` `BwenCscProb` + `72` `BwenCertOut` +
`2*n*8` `work_2n` + `n*8` `theta_tmp` + tail. -/
theorem work_csc_check_split (workPtr : BitVec 64) (ws : List (BitVec 64)) (n : Nat)
    (hfit : 33 + 3 * n ≤ ws.length) (hlim : 8 * ws.length < 2 ^ 64) :
    let wHdr := ws.take 8
    let wProb := (ws.drop 8).take 16
    let wOut := (ws.drop 24).take 9
    let w2n := (ws.drop 33).take (2 * n)
    let wTh := (ws.drop (33 + 2 * n)).take n
    let wRest := ws.drop (33 + 3 * n)
    bytes workPtr (bytes64 ws) =
      (array64 workPtr wHdr ⋆
       array64 (workPtr + 64#64) wProb ⋆
       array64 (workPtr + 192#64) wOut ⋆
       array64 (workPtr + 264#64) w2n ⋆
       array64 (workPtr + 264#64 + BitVec.ofNat 64 (16 * n)) wTh ⋆
       array64 (workPtr + 264#64 + BitVec.ofNat 64 (24 * n)) wRest) := by
  dsimp only
  have h33_le : 33 ≤ ws.length := Nat.le_trans (n_le_add_r 33 (3 * n)) hfit
  have h33_2n_n : 33 + 2 * n + n = 33 + 3 * n := by
    rw [Nat.add_assoc, show 2 * n + n = (2 + 1) * n by rw [Nat.add_mul, Nat.one_mul]]
  have h33_2n : 33 + 2 * n ≤ ws.length :=
    Nat.le_trans (Nat.le_trans (n_le_add_r _ n) (Nat.le_of_eq h33_2n_n)) hfit
  have h1 : bytes workPtr (bytes64 ws) = array64 workPtr ws :=
    (array64_eq_bytes workPtr ws (Nat.le_of_lt hlim)).symm
  rw [h1]
  rw [array64_split_at workPtr ws 8 (Nat.le_trans (by decide : 8 ≤ 33) h33_le)]
  rw [show workPtr + BitVec.ofNat 64 (8 * 8) = workPtr + 64#64 from rfl]
  rw [array64_split_at (workPtr + 64#64) (ws.drop 8) 16 (by
      rw [List.length_drop]
      exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide : 8 + 16 ≤ 33) h33_le)),
    List.drop_drop, show 8 + 16 = 24 from rfl,
    show (workPtr + 64#64) + BitVec.ofNat 64 (8 * 16) = workPtr + 192#64 by
      rw [BitVec.add_assoc]; rfl]
  rw [array64_split_at (workPtr + 192#64) (ws.drop 24) 9 (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' h33_le),
    List.drop_drop, show 24 + 9 = 33 from rfl,
    show (workPtr + 192#64) + BitVec.ofNat 64 (8 * 9) = workPtr + 264#64 by
      rw [BitVec.add_assoc]; rfl]
  rw [array64_split_at (workPtr + 264#64) (ws.drop 33) (2 * n) (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' h33_2n),
    List.drop_drop, show 8 * (2 * n) = 16 * n by rw [← Nat.mul_assoc]]
  rw [array64_split_at (workPtr + 264#64 + BitVec.ofNat 64 (16 * n))
      (ws.drop (33 + 2 * n)) n (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' (h33_2n_n ▸ hfit)),
    List.drop_drop,
    show (workPtr + 264#64 + BitVec.ofNat 64 (16 * n)) + BitVec.ofNat 64 (8 * n) =
      workPtr + 264#64 + BitVec.ofNat 64 (24 * n) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * n + 8 * n = 24 * n by
        rw [← Nat.add_mul]]]
  rw [h33_2n_n]
  ac_rfl

end

/-! ## 3. Exact `decodeBwn2ProbWords` Reconstruction -/

private theorem exists_of_dite_some {c : Prop} [Decidable c] {α : Type} {f : c → α}
    {Q : α → Prop} (hc : c) (hQ : Q (f hc)) :
    ∃ a, (if h : c then some (f h) else none) = some a ∧ Q a :=
  ⟨f hc, by simp [hc], hQ⟩

private theorem finAll_true {m : Nat} (f : Fin m → Bool) (hf : ∀ i, f i = true) :
    (List.finRange m).all f = true :=
  List.all_eq_true.mpr (fun i _ => hf i)

private theorem extractCscMat_eq_of_parsed_validated {bufPtr : BitVec 64}
    {pws : List (BitVec 64)} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb}
    (hpars : ParsedCscProbLayout bufPtr pws ps pb) (hval : ValidatedCscProb ps pb M P) :
    let M' := extractCscMat pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 5 0#64).toNat
    M' = M ∧ checkCscMatValid M' = true := by
  rcases hpars with ⟨_, _, _, _, hnE, hpE, _, hnnzE, hn1, hnM, hp1, hpM, hngP,
    hnnzLe, hsz, _, _, _, _, _, _, _, _, _, _, hcolW, hrowW, hvalW, _, _, _, _, _, _, _, _⟩
  have hnW : (pws.getD 2 0#64).toNat = ps.n.toNat := congrArg BitVec.toNat hnE.symm
  have hpW : (pws.getD 3 0#64).toNat = ps.p.toNat := congrArg BitVec.toNat hpE.symm
  have hnnzW : (pws.getD 5 0#64).toNat = ps.nnz.toNat := congrArg BitVec.toNat hnnzE.symm
  have hMnnz := hval.hnnz; have hMn := hval.hMn; have hMp := hval.hMp
  have hMval := hval.hMval; have hColEq := hval.hColEq; have hRowValEq := hval.hRowValEq
  have hcore := bwn2_len_ge_core hn1 hnM hp1 hpM hngP hnnzLe hsz
  have hlenGe : 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + ps.nnz.toNat ≤
      pws.length :=
    Nat.le_trans (n_le_add3 _ _ _ _) (Nat.le_trans (n_le_add3 _ _ _ _) hcore)
  have hlenRow : 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 ≤ pws.length :=
    Nat.le_trans (n_le_add_r _ _) hlenGe
  have hlenCol : 8 + (ps.p.toNat + 1) ≤ pws.length :=
    Nat.le_trans (n_le_add_r _ _) hlenRow
  let M' := extractCscMat pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
    (pws.getD 5 0#64).toNat
  have hM'Eq : M' = M := by
    have hMn' : M'.n = M.n := hnW.trans (hval.hn.trans hMn.symm)
    have hMp' : M'.p = M.p := hpW.trans (hval.hp.trans hMp.symm)
    have hMnnz' : M'.nnz = M.nnz := hnnzW.trans hMnnz
    have hColM : ∀ j : Fin (M'.p + 1),
        M'.colPtr j = M.colPtr ⟨j.val, congrArg (· + 1) hMp' ▸ j.isLt⟩ := by
      intro j; dsimp only [M', extractCscMat]
      have hjLt : j.val < ps.p.toNat + 1 := congrArg (· + 1) hpW ▸ j.isLt
      have hjM : j.val < M.p + 1 := congrArg (· + 1) hMp' ▸ j.isLt
      rw [← hColEq ⟨j.val, hjM⟩, hcolW, bwn2_getSlice pws 8 (ps.p.toNat + 1) j.val hjLt hlenCol]
    have hRowM : ∀ k : Fin M'.nnz, M'.rowIdx k = M.rowIdx ⟨k.val, hMnnz' ▸ k.isLt⟩ := by
      intro k
      have hkLt : k.val < ps.nnz.toNat := hnnzW ▸ k.isLt
      have hkM : k.val < M.nnz := hMnnz' ▸ k.isLt
      have hoffR : 8 + ((pws.getD 3 0#64).toNat + 1) = 8 + (ps.p.toNat + 1) :=
        congrArg (fun x => 8 + (x + 1)) hpW
      change getU32Word pws (8 + ((pws.getD 3 0#64).toNat + 1)) k.val = M.rowIdx ⟨k.val, hkM⟩
      refine (congrArg (fun off => getU32Word pws off k.val) hoffR).trans ?_
      rw [← (hRowValEq ⟨k.val, hkM⟩).1, hrowW, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hkLt, ← List.getD_eq_getElem?_getD]
      exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ k.val
        (Nat.lt_of_lt_of_le hkLt (bwenAlign8_half_ge ps.nnz.toNat)) hlenRow).symm
    have hValM : ∀ k : Fin M'.nnz, M'.valsBits k = M.valsBits ⟨k.val, hMnnz' ▸ k.isLt⟩ := by
      intro k; dsimp only [M', extractCscMat]
      have hkLt : k.val < ps.nnz.toNat := hnnzW ▸ k.isLt
      have hkM : k.val < M.nnz := hMnnz' ▸ k.isLt
      have hoffV : 8 + ((pws.getD 3 0#64).toNat + 1) +
          bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + k.val =
          8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + k.val := by
        rw [hpW, hnnzW]
      rw [hoffV, ← (hRowValEq ⟨k.val, hkM⟩).2, hvalW,
        bwn2_getSlice pws _ ps.nnz.toNat k.val hkLt hlenGe]
    cases M with
    | mk nM pM nnzM cpM riM vbM =>
      dsimp only [M', extractCscMat] at hMn' hMp' hMnnz' hColM hRowM hValM ⊢
      have h1 : (pws.getD 2 0#64).toNat = nM := hMn'
      have h2 : (pws.getD 3 0#64).toNat = pM := hMp'
      have h3 : (pws.getD 5 0#64).toNat = nnzM := hMnnz'
      subst h1; subst h2; subst h3
      congr 1
      · funext j; exact hColM j
      · funext k; exact hRowM k
      · funext k; exact hValM k
  refine ⟨hM'Eq, ?_⟩
  change checkCscMatValid M' = true
  rw [hM'Eq]; unfold checkCscMatValid
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hMval.ptr0, decide_eq_true hMval.ptrLast⟩,
     finAll_true _ fun j => decide_eq_true (hMval.ptrMono j)⟩,
     finAll_true _ fun k => Bool.and_eq_true_iff.mpr
       ⟨decide_eq_true (hMval.rowLt k), hMval.valsFinite k⟩⟩,
     finAll_true _ fun j => finAll_true _ fun k => ?_⟩
  split
  · rename_i hc
    exact decide_eq_true
      (hMval.rowStrict j k ⟨k.val + 1, hc.2.2⟩ hc.1 (Nat.lt_succ_self _) hc.2.1)
  · rfl

private theorem bwn2_decode_grp_ok {pws : List (BitVec 64)} {ps : BwenCscProbStruct}
    {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hp1 : 1 ≤ ps.p.toNat)
    (hnW : (pws.getD 2 0#64).toNat = ps.n.toNat)
    (hpW : (pws.getD 3 0#64).toNat = ps.p.toNat)
    (hngW : (pws.getD 4 0#64).toNat = ps.nGroups.toNat)
    (hnnzW : (pws.getD 5 0#64).toNat = ps.nnz.toNat)
    (hval : ValidatedCscProb ps pb M P)
    (offY0 : Nat)
    (hoffY : offY0 = 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + ps.nnz.toNat)
    (hGPtrEq : ∀ (hpos : ps.nGroups.toNat > 0) (k : Fin (ps.nGroups.toNat + 1)),
      getU32Word pws (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat) k.val =
      P.gPtr ⟨k.val, by
        have hPpos : P.ng > 0 := hval.hng ▸ hpos
        have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
        simp only [hPne, Bool.false_eq_true, ↓reduceIte]
        exact hval.hng ▸ k.isLt⟩)
    (hGKindEq : ∀ (_hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      getU32Word pws (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) g.val =
      (pb.gKindWs.getD g.val 0#32).toNat)
    (hGWEq : ∀ (_hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val) 0#64 = pb.gWws.getD g.val 0#64) :
    let offGp := 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
      (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat
    let offGk := offGp + bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8
    probGrpOk pws (pws.getD 3 0#64).toNat (pws.getD 4 0#64).toNat offGp offGk offGw = true := by
  dsimp only; unfold probGrpOk probGPtrFn probGKindOpt
  by_cases hng0 : ps.nGroups.toNat = 0
  · have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
    simp only [h0b, ↓reduceIte]
    have h1 : decide ((if (0 == 0) = true then 0 else (pws.getD 3 0#64).toNat) = 0) = true := rfl
    have h2 : decide ((if (1 == 0) = true then 0 else (pws.getD 3 0#64).toNat) =
        (pws.getD 3 0#64).toNat) = true := decide_eq_true rfl
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, h2⟩, finAll_true _ fun g => ?_⟩
    have hg0 : g.val = 0 := by
      have hg := g.isLt; simp only [h0b, ↓reduceIte] at hg; exact n_eq_zero_of_lt_one hg
    simp only [Fin.val_castSucc, Fin.val_succ, hg0, beq_self_eq_true, ↓reduceIte,
      show (0 + 1 == 0) = false from rfl, Bool.false_eq_true, Option.isSome_some,
      Bool.and_true, decide_eq_true_eq]
    rw [hpW]; exact hp1
  · have hngPos : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero hng0
    have hPpos : P.ng > 0 := hval.hng ▸ hngPos
    have hng0b : ((pws.getD 4 0#64).toNat == 0) = false :=
      beq_false_of_ne (fun h => hng0 (hngW.symm.trans h))
    have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
    have hGOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
        bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
        (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
        (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
        offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat := by rw [hoffY, hpW, hnnzW, hnW]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, finAll_true _ fun g => ?_⟩
    · rw [decide_eq_true_eq, hGOff, hGPtrEq hngPos ⟨0, Nat.zero_lt_succ _⟩]; exact P.hgPtr0
    · rw [decide_eq_true_eq, hGOff, hngW, hGPtrEq hngPos ⟨ps.nGroups.toNat, Nat.lt_succ_self _⟩]
      have hlast := P.hgPtrLast
      have hEqFin : (⟨ps.nGroups.toNat, by
          unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]
          exact hval.hng ▸ Nat.lt_succ_self ps.nGroups.toNat⟩ : Fin (P.effNg + 1)) =
          ⟨P.effNg, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; unfold UnifiedProb.effNg
        simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hval.hng
      rw [hEqFin, hlast, ← hval.hp, hpW]
    · have hglt : g.val < ps.nGroups.toNat := by
        have hg := g.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hg
        exact hngW ▸ hg
      have hgEff : g.val < P.effNg := by
        unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]
        exact hval.hng ▸ hglt
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [decide_eq_true_eq]
        have h1 := hGPtrEq hngPos ⟨g.val, Nat.lt_succ_of_lt hglt⟩
        have h2 := hGPtrEq hngPos ⟨g.val + 1, Nat.add_lt_add_right hglt 1⟩
        change getU32Word pws _ g.val < getU32Word pws _ (g.val + 1)
        rw [hGOff, h1, h2]
        exact P.hgPtrMono ⟨g.val, hgEff⟩
      · have hKOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by
          rw [hoffY, hpW, hnnzW, hnW, hngW]
        rw [hKOff, hGKindEq hngPos ⟨g.val, hglt⟩]
        rw [((hval.hGpos hPpos).2 ⟨g.val, hgEff⟩).1]; rfl
      · have hWOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 +
            bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
            bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val :=
          congrArg (· + g.val) (by rw [hoffY, hpW, hnnzW, hnW, hngW])
        rw [hWOff, hGWEq hngPos ⟨g.val, hglt⟩]
        have hgk := (hval.hGpos hPpos).2 ⟨g.val, hgEff⟩
        exact Bool.and_eq_true_iff.mpr
          ⟨hgk.2.1, decide_eq_true (hgk.2.2 ▸ P.hgWeight ⟨g.val, hgEff⟩)⟩

public section

theorem decodeBwn2ProbWords_of_parsed_validated {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hpars : ParsedCscProbLayout bufPtr pws ps pb) (hval : ValidatedCscProb ps pb M P) :
    ∃ (P' : UnifiedProb) (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng),
      decodeBwn2ProbWords pws = some P' ∧
      (∀ i j, P'.X i j = P.X ⟨i.val, hn ▸ i.isLt⟩ ⟨j.val, hp ▸ j.isLt⟩) ∧
      (∀ i, P'.y i = P.y ⟨i.val, hn ▸ i.isLt⟩) ∧
      (∀ j, P'.lamPos j = P.lamPos ⟨j.val, hp ▸ j.isLt⟩ ∧
            P'.lamNeg j = P.lamNeg ⟨j.val, hp ▸ j.isLt⟩ ∧
            P'.rho j = P.rho ⟨j.val, hp ▸ j.isLt⟩ ∧
            P'.lo j = P.lo ⟨j.val, hp ▸ j.isLt⟩ ∧
            P'.hi j = P.hi ⟨j.val, hp ▸ j.isLt⟩) ∧
      (∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩) ∧
      (∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
            P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) := by
  suffices h : ∃ P' : UnifiedProb, decodeBwn2ProbWords pws = some P' ∧
      ∃ (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng),
        (∀ i j, P'.X i j = P.X ⟨i.val, hn ▸ i.isLt⟩ ⟨j.val, hp ▸ j.isLt⟩) ∧
        (∀ i, P'.y i = P.y ⟨i.val, hn ▸ i.isLt⟩) ∧
        (∀ j, P'.lamPos j = P.lamPos ⟨j.val, hp ▸ j.isLt⟩ ∧
              P'.lamNeg j = P.lamNeg ⟨j.val, hp ▸ j.isLt⟩ ∧
              P'.rho j = P.rho ⟨j.val, hp ▸ j.isLt⟩ ∧
              P'.lo j = P.lo ⟨j.val, hp ▸ j.isLt⟩ ∧
              P'.hi j = P.hi ⟨j.val, hp ▸ j.isLt⟩) ∧
        (∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩) ∧
        (∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
              P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) by
    obtain ⟨P', hdec, hn, hp, hng, rest⟩ := h
    exact ⟨P', hn, hp, hng, hdec, rest⟩
  have ⟨hM'Eq, hCscOk⟩ := extractCscMat_eq_of_parsed_validated hpars hval
  rcases hpars with ⟨h8, hmag, hver, hfl, hnE, hpE, hngE, hnnzE, hn1, hnM, hp1, hpM, hngP,
    hnnzLe, hsz, htot, _, _, _, _, _, _, _, _, _,
    _, _, _, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  have hlen8 : ¬(pws.length < 8) := Nat.not_lt.mpr h8
  have hszPos : bwen2ProbBytesSize ps.n.toNat ps.p.toNat ps.nGroups.toNat ps.nnz.toNat ≠ 0 := by
    rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe]
    dsimp only [bwen2WireHdrBytes]
    have h64 : 0 < 64 + (ps.p.toNat + 1) * 8 + bwenAlign8 (ps.nnz.toNat * 4) +
        ps.nnz.toNat * 8 + ps.n.toNat * 8 + ps.p.toNat * 40 :=
      Nat.lt_of_lt_of_le (by decide : 0 < 64)
        (Nat.le_trans (n_le_add3 64 _ _ _) (n_le_add2 _ _ _))
    split
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h64 (n_le_add3 _ _ _ _))
    · exact Nat.ne_of_gt h64
  have hnW : (pws.getD 2 0#64).toNat = ps.n.toNat := congrArg BitVec.toNat hnE.symm
  have hpW : (pws.getD 3 0#64).toNat = ps.p.toNat := congrArg BitVec.toNat hpE.symm
  have hngW : (pws.getD 4 0#64).toNat = ps.nGroups.toNat := congrArg BitVec.toNat hngE.symm
  have hnnzW : (pws.getD 5 0#64).toNat = ps.nnz.toNat := congrArg BitVec.toNat hnnzE.symm
  have hhdr : pws.getD 0 0#64 = bwen2WireMagic ∧ pws.getD 1 0#64 = bwen2WireVersion ∧
      pws.getD 6 0#64 = 0#64 ∧
      1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
      1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
      (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
      (pws.getD 5 0#64).toNat ≤ (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat ∧
      bwen2ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat (pws.getD 5 0#64).toNat ≠ 0 ∧
      (pws.getD 7 0#64).toNat =
        bwen2ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat (pws.getD 5 0#64).toNat ∧
      pws.length * 8 =
        bwen2ProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat (pws.getD 5 0#64).toNat := by
    rw [hnW, hpW, hngW, hnnzW]
    exact ⟨hmag, hver, hfl, hn1, hnM, hp1, hpM, hngP, hnnzLe, hszPos, htot.trans hsz.symm, hsz.symm⟩
  unfold decodeBwn2ProbWords buildUnifiedProbFromValidated probYOk probNonnegVecOk probBoxOk
  simp only [eq_false hlen8, ↓reduceIte]
  simp only [eq_true hhdr, ↓reduceDIte]
  have hPn := hval.hn; have hPp := hval.hp; have hPng := hval.hng
  have hMn := hval.hMn; have hMp := hval.hMp
  have hPXeq := hval.hX; have hY := hval.hY; have hC := hval.hC
  have hGpos := hval.hGpos; have hGzero := hval.hGzero
  let offY0 := 8 + (ps.p.toNat + 1) + bwenAlign8 (ps.nnz.toNat * 4) / 8 + ps.nnz.toNat
  have hcore : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
      ps.p.toNat + ps.p.toNat ≤ pws.length :=
    bwn2_len_ge_core hn1 hnM hp1 hpM hngP hnnzLe hsz
  have hlenEq := bwn2_pws_length_eq hn1 hnM hp1 hpM hngP hnnzLe hsz
  have hle_lo : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat ≤
      pws.length := Nat.le_trans (n_le_add_r _ _) hcore
  have hle_rho : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat ≤ pws.length :=
    Nat.le_trans (n_le_add_r _ _) hle_lo
  have hle_ln : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat ≤ pws.length :=
    Nat.le_trans (n_le_add_r _ _) hle_rho
  have hle_lp : offY0 + ps.n.toNat + ps.p.toNat ≤ pws.length :=
    Nat.le_trans (n_le_add_r _ _) hle_ln
  have hle_y : offY0 + ps.n.toNat ≤ pws.length := Nat.le_trans (n_le_add_r _ _) hle_lp
  have hoffYEq : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat = offY0 := by
    dsimp only [offY0]; rw [hpW, hnnzW]
  have hYeq : ∀ i : Fin ps.n.toNat, pws.getD (offY0 + i.val) 0#64 = pb.yWs.getD i.val 0#64 :=
    fun i => by rw [hyW, bwn2_getSlice pws _ ps.n.toNat i.val i.isLt hle_y]
  have hLpEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + j.val) 0#64 = pb.lpWs.getD j.val 0#64 :=
    fun j => by rw [hlpW, bwn2_getSlice pws _ ps.p.toNat j.val j.isLt hle_lp]
  have hLnEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + j.val) 0#64 = pb.lnWs.getD j.val 0#64 :=
    fun j => by rw [hlnW, bwn2_getSlice pws _ ps.p.toNat j.val j.isLt hle_ln]
  have hRhoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val) 0#64 =
        pb.rhoWs.getD j.val 0#64 :=
    fun j => by rw [hrhoW, bwn2_getSlice pws _ ps.p.toNat j.val j.isLt hle_rho]
  have hLoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + j.val) 0#64 =
        pb.loWs.getD j.val 0#64 :=
    fun j => by rw [hloW, bwn2_getSlice pws _ ps.p.toNat j.val j.isLt hle_lo]
  have hHiEq : ∀ j : Fin ps.p.toNat,
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + j.val) 0#64 = pb.hiWs.getD j.val 0#64 :=
    fun j => by rw [hhiW, bwn2_getSlice pws _ ps.p.toNat j.val j.isLt hcore]
  have hGPtrEq : ∀ (hpos : ps.nGroups.toNat > 0) (k : Fin (ps.nGroups.toNat + 1)),
      getU32Word pws (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat) k.val =
      P.gPtr ⟨k.val, by
        have hPpos : P.ng > 0 := hPng ▸ hpos
        have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
        simp only [hPne, Bool.false_eq_true, ↓reduceIte]
        exact hPng ▸ k.isLt⟩ := by
    intro hpos k
    have hPpos : P.ng > 0 := hPng ▸ hpos
    have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hne0 : ps.nGroups.toNat ≠ 0 := Nat.ne_of_gt hpos
    have hleAll : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + ps.nGroups.toNat = pws.length := by
      have h := hlenEq; simp only [hne0, ↓reduceIte] at h; exact h.symm
    have hleGp : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 ≤ pws.length := by
      rw [← hleAll]; exact n_le_add2 _ _ _
    rw [← (hGpos hPpos).1 ⟨k.val, by
        unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]
        exact hPng ▸ k.isLt⟩,
      (hgPos hpos).2.2.2.1, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt k.isLt, ← List.getD_eq_getElem?_getD]
    exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ k.val
      (Nat.lt_of_lt_of_le k.isLt (bwenAlign8_half_ge (ps.nGroups.toNat + 1))) hleGp).symm
  have hGKindEq : ∀ (hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      getU32Word pws (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) g.val =
      (pb.gKindWs.getD g.val 0#32).toNat := by
    intro hpos g
    have hne0 : ps.nGroups.toNat ≠ 0 := Nat.ne_of_gt hpos
    have hleAll : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + ps.nGroups.toNat = pws.length := by
      have h := hlenEq; simp only [hne0, ↓reduceIte] at h; exact h.symm
    have hleGk : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 ≤ pws.length := by
      rw [← hleAll]; exact n_le_add_r _ _
    rw [(hgPos hpos).2.2.2.2.1, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt g.isLt, ← List.getD_eq_getElem?_getD]
    exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ g.val
      (Nat.lt_of_lt_of_le g.isLt (bwenAlign8_half_ge ps.nGroups.toNat)) hleGk).symm
  have hGWEq : ∀ (hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      pws.getD (offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val) 0#64 = pb.gWws.getD g.val 0#64 := by
    intro hpos g
    have hne0 : ps.nGroups.toNat ≠ 0 := Nat.ne_of_gt hpos
    have hleAll : offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + ps.nGroups.toNat ≤ pws.length := by
      have h := hlenEq; simp only [hne0, ↓reduceIte] at h; exact Nat.le_of_eq h.symm
    rw [(hgPos hpos).2.2.2.2.2, bwn2_getSlice pws _ ps.nGroups.toNat g.val g.isLt hleAll]
  have hOff1 : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat = offY0 + ps.n.toNat := by rw [hoffYEq, hnW]
  have hOff2 : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat = offY0 + ps.n.toNat + ps.p.toNat := by
    rw [hOff1, hpW]
  have hOff3 : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
      offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat := by rw [hOff2, hpW]
  have hOff4 : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
      (pws.getD 3 0#64).toNat =
      offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat := by rw [hOff3, hpW]
  have hOff5 : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
      (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
      offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat := by rw [hOff4, hpW]
  have hOff6 : 8 + ((pws.getD 3 0#64).toNat + 1) +
      bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
      (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
      (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat =
      offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat := by
    rw [hOff5, hpW]
  refine exists_of_dite_some ?_ ?_
  · refine ⟨hCscOk, finAll_true _ fun i => ?_, finAll_true _ fun j => ?_,
      finAll_true _ fun j => ?_, finAll_true _ fun j => ?_, finAll_true _ fun j => ?_,
      bwn2_decode_grp_ok hp1 hnW hpW hngW hnnzW hval offY0 rfl hGPtrEq hGKindEq hGWEq⟩
    · have hi : i.val < ps.n.toNat := hnW ▸ i.isLt
      rw [hoffYEq, hYeq ⟨i.val, hi⟩]; exact (hY ⟨i.val, hPn ▸ hi⟩).1
    · have hj : j.val < ps.p.toNat := hpW ▸ j.isLt
      have hjP : j.val < P.p := hPp ▸ hj
      rw [hOff1, hLpEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, hjP⟩
      exact Bool.and_eq_true_iff.mpr ⟨hCj.1, decide_eq_true (hCj.2.1 ▸ P.hlamPos ⟨j.val, hjP⟩)⟩
    · have hj : j.val < ps.p.toNat := hpW ▸ j.isLt
      have hjP : j.val < P.p := hPp ▸ hj
      rw [hOff2, hLnEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, hjP⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.1, decide_eq_true (hCj.2.2.2.1 ▸ P.hlamNeg ⟨j.val, hjP⟩)⟩
    · have hj : j.val < ps.p.toNat := hpW ▸ j.isLt
      have hjP : j.val < P.p := hPp ▸ hj
      rw [hOff3, hRhoEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, hjP⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.2.2.1, decide_eq_true (hCj.2.2.2.2.2.1 ▸ P.hrho ⟨j.val, hjP⟩)⟩
    · have hj : j.val < ps.p.toNat := hpW ▸ j.isLt
      have hjP : j.val < P.p := hPp ▸ hj
      rw [hOff5, hOff4, hLoEq ⟨j.val, hj⟩, hHiEq ⟨j.val, hj⟩]
      have hCj := hC ⟨j.val, hjP⟩
      rw [hCj.2.2.2.2.2.2.1, hCj.2.2.2.2.2.2.2]; exact P.hbox ⟨j.val, hjP⟩
  · dsimp only
    refine ⟨hnW.trans hPn, hpW.trans hPp, hngW.trans hPng, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hiP : i.val < P.n := (hnW.trans hPn) ▸ i.isLt
      have hjP : j.val < P.p := (hpW.trans hPp) ▸ j.isLt
      have hiM : i.val < M.n := hMn.symm ▸ hiP
      have hjM : j.val < M.p := hMp.symm ▸ hjP
      rw [hPXeq ⟨i.val, hiP⟩ ⟨j.val, hjP⟩ hiM hjM]
      let M' := extractCscMat pws (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 5 0#64).toNat
      change cscEntry M' i j = cscEntry M ⟨i.val, hiM⟩ ⟨j.val, hjM⟩
      have hcast : ∀ (A B : CscMat) (h : A = B) (iA : Fin A.n) (jA : Fin A.p),
          cscEntry A iA jA = cscEntry B ⟨iA.val, h ▸ iA.isLt⟩ ⟨jA.val, h ▸ jA.isLt⟩ := by
        intro A B h; subst h; intro _ _; rfl
      exact hcast M' M hM'Eq i j
    · intro i
      have hi : i.val < ps.n.toNat := hnW ▸ i.isLt
      exact (congrArg (fun idx => f64ValRat (pws.getD idx 0#64))
        (congrArg (· + i.val) hoffYEq)).trans
        (by rw [hYeq ⟨i.val, hi⟩]; exact (hY ⟨i.val, hPn ▸ hi⟩).2)
    · intro j
      have hj : j.val < ps.p.toNat := hpW ▸ j.isLt
      have hjP : j.val < P.p := hPp ▸ hj
      have hCj := hC ⟨j.val, hjP⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [congrArg (· + j.val) hOff1, hLpEq ⟨j.val, hj⟩]; exact hCj.2.1
      · rw [congrArg (· + j.val) hOff2, hLnEq ⟨j.val, hj⟩]; exact hCj.2.2.2.1
      · rw [congrArg (· + j.val) hOff3, hRhoEq ⟨j.val, hj⟩]; exact hCj.2.2.2.2.2.1
      · rw [congrArg (· + j.val) hOff4, hLoEq ⟨j.val, hj⟩, hCj.2.2.2.2.2.2.1]; rfl
      · rw [congrArg (· + j.val) hOff5, hHiEq ⟨j.val, hj⟩, hCj.2.2.2.2.2.2.2]; rfl
    · have heff1 : (if (pws.getD 4 0#64).toNat == 0 then 1 else (pws.getD 4 0#64).toNat) + 1 =
          P.effNg + 1 := by unfold UnifiedProb.effNg; rw [hngW, hPng]
      intro k
      unfold probGPtrFn
      by_cases hng0 : ps.nGroups.toNat = 0
      · have hP0 : P.ng = 0 := hPng.symm.trans hng0
        have hgz := hGzero hP0
        have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
        simp only [h0b, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp only [hk0, beq_self_eq_true, ↓reduceIte]; exact hgz.1.symm
        · have hk0b : (k.val == 0) = false := beq_false_of_ne hk0
          simp only [hk0b, Bool.false_eq_true, ↓reduceIte, hpW]
          have hke : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt heff1⟩ : Fin (P.effNg + 1)) =
              ⟨P.effNg, Nat.lt_succ_self _⟩ := by
            apply Fin.ext
            have hklt := k.isLt; simp only [h0b, ↓reduceIte] at hklt
            unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]
            exact Nat.le_antisymm (Nat.le_of_lt_succ hklt) (Nat.pos_of_ne_zero hk0)
          rw [hke, hgz.2.1, hPp]
      · have hngPos : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero hng0
        have hng0b : ((pws.getD 4 0#64).toNat == 0) = false :=
          beq_false_of_ne (fun h => hng0 (hngW.symm.trans h))
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hklt : k.val < ps.nGroups.toNat + 1 := by
          have hk' := k.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hk'
          exact congrArg (· + 1) hngW ▸ hk'
        exact (congrArg (fun off => getU32Word pws off k.val) hOff6).trans
          ((hGPtrEq hngPos ⟨k.val, hklt⟩).trans (congrArg P.gPtr (Fin.ext rfl)))
    · have heff : (if (pws.getD 4 0#64).toNat == 0 then 1 else (pws.getD 4 0#64).toNat) =
          P.effNg := by unfold UnifiedProb.effNg; rw [hngW, hPng]
      intro g
      unfold probGKindOpt probGWFn
      by_cases hng0 : ps.nGroups.toNat = 0
      · have hP0 : P.ng = 0 := hPng.symm.trans hng0
        have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr (hngW.trans hng0)
        have hgz := (hGzero hP0).2.2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt heff⟩
        simp only [h0b, ↓reduceIte, Option.getD_some]
        exact ⟨hgz.1.symm, hgz.2.symm⟩
      · have hngPos : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero hng0
        have hPpos : P.ng > 0 := hPng ▸ hngPos
        have hng0b : ((pws.getD 4 0#64).toNat == 0) = false :=
          beq_false_of_ne (fun h => hng0 (hngW.symm.trans h))
        simp only [hng0b, Bool.false_eq_true, ↓reduceIte]
        have hglt : g.val < ps.nGroups.toNat := by
          have hg' := g.isLt; simp only [hng0b, Bool.false_eq_true, ↓reduceIte] at hg'
          exact hngW ▸ hg'
        have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
        have hgEff : g.val < P.effNg := by
          unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]
          exact hPng ▸ hglt
        have hgk := (hGpos hPpos).2 ⟨g.val, hgEff⟩
        have hKOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by
          rw [hOff6, hngW]
        have hWOff : 8 + ((pws.getD 3 0#64).toNat + 1) +
            bwenAlign8 ((pws.getD 5 0#64).toNat * 4) / 8 + (pws.getD 5 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8 +
            bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val =
            offY0 + ps.n.toNat + ps.p.toNat + ps.p.toNat + ps.p.toNat +
            ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
            bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val :=
          congrArg (· + g.val) (by rw [hOff6, hngW])
        refine ⟨?_, ?_⟩
        · have hkEq := (congrArg (fun off => getU32Word pws off g.val) hKOff).trans
            (hGKindEq hngPos ⟨g.val, hglt⟩)
          have hk1 := hgk.1
          dsimp only at hkEq hk1
          exact (congrArg (fun x => (decodeBlockKind x).getD .bwen) hkEq).trans
            (by rw [hk1, Option.getD_some])
        · have hwEq := (congrArg (fun idx => pws.getD idx 0#64) hWOff).trans
            (hGWEq hngPos ⟨g.val, hglt⟩)
          exact (congrArg f64ValRat hwEq).trans
            (hgk.2.2.trans (congrArg P.gWeight (Fin.ext rfl)))

/-! ## 4. Monotonicity of `PrimalResRowState` & Sparse Dot Rump Lemmas -/

private theorem ratPow_antitone_unit {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ {a b : Nat}, a ≤ b → ratPow (1 - u) b ≤ ratPow (1 - u) a
  | _, _, h => by
    induction h with
    | refl => exact Rat.le_refl
    | @step m _ ih =>
      rw [ratPow_succ]
      have hnn : 0 ≤ ratPow (1 - u) m := ratPow_nonneg (r_sub_nn hu1) m
      have h1mu : 1 - u ≤ 1 := by
        have h := r_sub_le (Rat.le_refl (a := (1 : Rat))) hu0
        rwa [Rat.sub_eq_add_neg 1 0, Rat.neg_zero, Rat.add_zero] at h
      have h1 := Rat.mul_le_mul_of_nonneg_right h1mu hnn
      rw [Rat.one_mul] at h1
      exact r_tr h1 ih

/-- `PrimalResRowState` is monotone in update count `nnz` (`d ≤ d'`), allowing sparse CSC column
scatter to leave untouched rows at `d` and advance the whole vector's outer bound to `d'`. -/
theorem primalResRowState_mono {rBit aBit : BitVec 64} {d d' : Nat} {exactR : Rat}
    (hle : d ≤ d') (h : PrimalResRowState rBit aBit d exactR) :
    PrimalResRowState rBit aBit d' exactR := by
  rcases h with ⟨Sp, Pabs, hPnn, hSpAbs, h0, hfin⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := Rat.le_of_lt r_u64_lt_one
  refine ⟨Sp, Pabs, hPnn, hSpAbs, fun hd' => h0 (Nat.eq_zero_of_le_zero (hd' ▸ hle)), fun hf => ?_⟩
  obtain ⟨haNN, hsum, habs, hprod⟩ := hfin hf
  have h1u : (1 : Rat) ≤ 1 + u64 := by
    have h := r_al (c := (1 : Rat)) hu0; rwa [Rat.add_zero] at h
  have hp1 := ratPow_mono_of_ge_one h1u hle
  have hp2 := ratPow_antitone_unit hu0 hu1 hle
  have h1 := Rat.mul_le_mul_of_nonneg_right (r_sub_le hp1 (Rat.le_refl (a := (1 : Rat)))) hPnn
  have h2 := Rat.mul_le_mul_of_nonneg_right hp2 hPnn
  have h3 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle)
      (rat_div_nonneg (a := (1 : Rat)) (by decide) (r_sub_pos r_u64_lt_one)))
    (Rat.le_of_lt eta64_pos)
  rw [r_mul_one_div, r_mul_one_div] at h3
  exact ⟨haNN, r_tr hsum h1, r_tr h2 habs, r_tr hprod (r_al h3)⟩

/-- Per-column Rump dot-product accumulator state after `k` sparse terms (`bwen_csc_dot_col`). -/
@[expose] def CscDotAccState (sBit aBit : BitVec 64) (k : Nat) (exactS : Rat) : Prop :=
  ∃ Sp Pabs : Rat,
    0 ≤ Pabs ∧
    Sp.abs ≤ Pabs ∧
    (k = 0 → Sp = 0 ∧ Pabs = 0 ∧ exactS = 0) ∧
    (f64IsFinite sBit = true ∧ f64IsFinite aBit = true →
      0 ≤ f64ValRat aBit ∧
      (f64ValRat sBit - Sp).abs ≤ (ratPow (1 + u64) k - 1) * Pabs ∧
      ratPow (1 - u64) k * Pabs ≤ f64ValRat aBit ∧
      (Sp - exactS).abs ≤ (u64 / (1 - u64)) * Pabs + ((k : Rat) / (1 - u64)) * eta64)

theorem cscDotAccState_init : CscDotAccState 0#64 0#64 0 0 := by
  refine ⟨0, 0, Rat.le_refl, by rw [rat_abs_eq]; simp, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ?_⟩
  rw [f64ValRat_zero, ratPow_zero, ratPow_zero, Rat.sub_self, Rat.mul_zero, Rat.mul_zero,
    show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def 0, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
  refine ⟨Rat.le_refl, ?_, Rat.le_refl, ?_⟩
  · rw [rat_abs_eq]; simp
  · rw [rat_abs_eq]; simp

theorem cscDotAccState_step {sOld aOld xBit vBit pNew sNew aNew : BitVec 64}
    {k : Nat} {exactOld : Rat}
    (hOld : CscDotAccState sOld aOld k exactOld)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d vBit)) pNew)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sOld) (unpackFloat .d pNew)) sNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    CscDotAccState sNew aNew (k + 1) (exactOld + f64ValRat xBit * f64ValRat vBit) := by
  rcases hOld with ⟨SpOld, PabsOld, hPnn, hSpAbs, _, hOldFin⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := Rat.le_of_lt r_u64_lt_one
  let prodR : Rat := f64ValRat (f64Mul xBit vBit)
  refine ⟨SpOld + prodR, PabsOld + prodR.abs, r_add_nn hPnn (rat_abs_nonneg prodR),
    r_tr (rat_abs_add_le SpOld prodR) (r_ar hSpAbs),
    fun h => absurd h (Nat.succ_ne_zero k), fun ⟨hsNewF, haNewF⟩ => ?_⟩
  have hsEq : sNew = f64Add sOld pNew := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
    (floatResultRel_eq_pack_of_finite haRel haNewF).2
  obtain ⟨hsOldF, hpF⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsNewF)
  obtain ⟨haOldF, hpAbsF⟩ := f64IsFinite_operands_of_fadd (haEq ▸ haNewF)
  have hpEq : pNew = f64Mul xBit vBit := (floatResultRel_eq_pack_of_finite hpRel hpF).2
  obtain ⟨hxF, hvF⟩ := f64IsFinite_operands_of_fmul (hpEq ▸ hpF)
  obtain ⟨haOldNN, hsumOld, habsOld, hprodOld⟩ := hOldFin ⟨hsOldF, haOldF⟩
  have haNewNN : 0 ≤ f64ValRat aNew := by
    rw [haEq]
    exact fadd_nonneg_of_nonneg haOldF hpAbsF (haEq ▸ haNewF) haOldNN
      (f64ValRat_nonneg_of_fabs pNew)
  have haddErr := fadd_exact_subnormal_relErr hsOldF hpF (hsEq ▸ hsNewF)
  rw [← hsEq, hpEq] at haddErr
  have habsErr := fadd_exact_subnormal_relErr haOldF hpAbsF (haEq ▸ haNewF)
  rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at habsErr
  have hsumNew : (f64ValRat sNew - (SpOld + prodR)).abs ≤
      (ratPow (1 + u64) (k + 1) - 1) * (PabsOld + prodR.abs) := by
    have hc := pureRelAdd_combine (dL := k) (dR := 0) (sL := f64ValRat sOld)
      (sR := prodR) (E_L := SpOld) (E_R := prodR) (A_L := PabsOld) (A_R := prodR.abs)
      (s := f64ValRat sNew) hu0 hPnn (rat_abs_nonneg prodR) hSpAbs Rat.le_refl hsumOld
      (by rw [ratPow_zero, Rat.sub_self, Rat.sub_self, Rat.zero_mul, rat_abs_eq]; simp)
      haddErr
    rw [Nat.max_eq_left (Nat.zero_le _)] at hc; exact hc
  have habsNew : ratPow (1 - u64) (k + 1) * (PabsOld + prodR.abs) ≤ f64ValRat aNew := by
    have hc := pureRelAbsAdd_combine (dL := k) (dR := 0) (aL := f64ValRat aOld)
      (aR := prodR.abs) (A_L := PabsOld) (A_R := prodR.abs) (a := f64ValRat aNew)
      hu0 hu1 hPnn (rat_abs_nonneg prodR) habsOld
      (by rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl) habsErr
    rw [Nat.max_eq_left (Nat.zero_le _)] at hc; exact hc
  have hprodNew : ((SpOld + prodR) - (exactOld + f64ValRat xBit * f64ValRat vBit)).abs ≤
      (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
      (((k + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
    have hmix := fmul_mixedRnErr hxF hvF (hpEq ▸ hpF)
    have hinv := mixedRnErr_inv_bound hu0 r_u64_lt_one hmix
    have htri := rat_abs_add_le (SpOld - exactOld) (prodR - f64ValRat xBit * f64ValRat vBit)
    have hsubEq : SpOld - exactOld + (prodR - f64ValRat xBit * f64ValRat vBit) =
        (SpOld + prodR) - (exactOld + f64ValRat xBit * f64ValRat vBit) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rw [hsubEq] at htri
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, r_add_div, Rat.mul_add, Rat.add_mul]
    have hcomb := r_add_le hprodOld hinv
    have hre : (u64 / (1 - u64)) * PabsOld + (k : Rat) / (1 - u64) * eta64 +
        (u64 / (1 - u64) * prodR.abs + 1 / (1 - u64) * eta64) =
        (u64 / (1 - u64)) * PabsOld + (u64 / (1 - u64)) * prodR.abs +
        ((k : Rat) / (1 - u64) * eta64 + 1 / (1 - u64) * eta64) := by ac_rfl
    rw [hre] at hcomb
    exact r_tr htri hcomb
  exact ⟨haNewNN, hsumNew, habsNew, hprodNew⟩

/-- Final Rump enclosure for `bwen_csc_dot_col`: given `1 ≤ m ≤ n < 2^50` and
`CscDotDenomCtx n uOverDenHi`, concludes `f64ValRat lo ≤ exactS ∧ exactS ≤ f64ValRat hi`. -/
theorem cscDotAccState_enclosure {n m : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnMax : n + 1 < 2 ^ 51)
    {sBit aBit uOverDenHi coeffHi mEtaHi ca errHi lo hi : BitVec 64} {exactS : Rat}
    (hAcc : CscDotAccState sBit aBit m exactS)
    (hCtx : CscDotDenomCtx n uOverDenHi)
    (hsF : f64IsFinite sBit = true) (haF : f64IsFinite aBit = true)
    (hloF : f64IsFinite lo = true) (hhiF : f64IsFinite hi = true)
    (hcoeff : f64IsFinite coeffHi = true →
      ((m + 1 : Nat) : Rat) * f64ValRat uOverDenHi ≤ f64ValRat coeffHi)
    (hmeta : f64IsFinite mEtaHi = true → (m : Rat) * (2 * eta64) ≤ f64ValRat mEtaHi)
    (hca : f64IsFinite ca = true → f64IsFinite coeffHi = true ∧ f64IsFinite aBit = true ∧
      f64ValRat coeffHi * f64ValRat aBit ≤ f64ValRat ca)
    (herr : f64IsFinite errHi = true → f64IsFinite ca = true ∧ f64IsFinite mEtaHi = true ∧
      f64ValRat ca + f64ValRat mEtaHi ≤ f64ValRat errHi)
    (hlo : f64IsFinite lo = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat lo ≤ f64ValRat sBit - f64ValRat errHi)
    (hhi : f64IsFinite hi = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat sBit + f64ValRat errHi ≤ f64ValRat hi) :
    f64ValRat lo ≤ exactS ∧ exactS ≤ f64ValRat hi := by
  obtain ⟨kuHi, twoKuHi, denomLo, hdenPos, hku, h2ku, hden, _, huOverDen⟩ := hCtx
  obtain ⟨_, herrF, hloLe⟩ := hlo hloF
  obtain ⟨_, _, hhiLe⟩ := hhi hhiF
  obtain ⟨hcaF, hmetaF, herrLe⟩ := herr herrF
  obtain ⟨hcoeffF, _, hcaLe⟩ := hca hcaF
  have hcoeffLe := hcoeff hcoeffF
  have hmetaLe := hmeta hmetaF
  rcases hAcc with ⟨Sp, Pabs, hPnn, _, _, hfin⟩
  obtain ⟨haNN, hsum, habsPow, hprod⟩ := hfin ⟨hsF, haF⟩
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : u64 ≤ 1 := Rat.le_of_lt r_u64_lt_one
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  have hBern := one_sub_mul_le_pow hu0 hu1 m
  have habsLin : (1 - (m : Rat) * u64) * Pabs ≤ f64ValRat aBit :=
    r_tr (Rat.mul_le_mul_of_nonneg_right hBern hPnn) habsPow
  have h2mu_lt1 : 2 * (((m + 1 : Nat) : Rat) * u64) < 1 := by
    have hlt51 : ((m + 1 : Nat) : Rat) < ((2 ^ 51 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmn 1) hnMax)
    have hmul : 0 < (((2 ^ 51 : Nat) : Rat) - ((m + 1 : Nat) : Rat)) * u64 :=
      rat_mul_pos (r_sub_pos hlt51) u64_pos
    have hpow : ((2 ^ 51 : Nat) : Rat) * u64 = pow2Z (-2) := by
      unfold u64; rw [← pow2Z_ofNat_eq 51, ← pow2Z_add]; rfl
    have hp2 : pow2Z (-2) = (1 : Rat) / 4 := by
      rw [show (-2 : Int) = -1 + -1 from rfl, pow2Z_add, pow2Z_neg_one, r_quarter_eq_half_sq]
    have hlt14 : ((m + 1 : Nat) : Rat) * u64 < 1 / 4 := by
      rw [r_sub_mul, hpow, hp2] at hmul; exact r_lt_of_sub_pos hmul
    have h2pos : 0 < 2 * ((1 / 4 : Rat) - ((m + 1 : Nat) : Rat) * u64) :=
      rat_mul_pos (by decide) (r_sub_pos hlt14)
    have h2lt : 2 * (((m + 1 : Nat) : Rat) * u64) < 1 / 2 := by
      rw [Rat.mul_comm 2, r_sub_mul, Rat.mul_comm _ 2, Rat.mul_comm _ 2, r_two_mul_quarter] at h2pos
      exact r_lt_of_sub_pos h2pos
    exact r_lt_le h2lt (Rat.le_of_lt r_half_lt_one)
  have hden_le : f64ValRat denomLo ≤ 1 - 2 * (((m + 1 : Nat) : Rat) * u64) := by
    have hmnR : ((m + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.add_le_add_right hmn 1)
    have hmul := Rat.mul_le_mul_of_nonneg_right hmnR hu0
    have h2m : 2 * (((m + 1 : Nat) : Rat) * u64) ≤ f64ValRat twoKuHi :=
      r_tr (Rat.mul_le_mul_of_nonneg_left (r_tr hmul hku) (by decide)) h2ku
    exact r_tr hden (r_sub_le Rat.le_refl h2m)
  have hcf : (((m + 1 : Nat) : Rat) * u64) / (1 - 2 * (((m + 1 : Nat) : Rat) * u64)) ≤
      f64ValRat coeffHi := by
    have hmu_nn : 0 ≤ ((m + 1 : Nat) : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg hu0
    have h1 := rat_one_div_le_one_div hdenPos hden_le
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hmu_nn
    have h3 := Rat.mul_le_mul_of_nonneg_left huOverDen (Rat.natCast_nonneg (a := m + 1))
    rw [r_mul_one_div] at h2
    have he2 : (((m + 1 : Nat) : Rat) * u64) * (1 / f64ValRat denomLo) =
        ((m + 1 : Nat) : Rat) * (u64 / f64ValRat denomLo) := by
      rw [Rat.mul_assoc, r_mul_one_div]
    rw [he2] at h2
    exact r_tr h2 (r_tr h3 hcoeffLe)
  have hrump := rump_enclosure (k := m + 1) (m_prod := m)
    hu0 huHalf (Rat.le_of_lt eta64_pos) (Nat.le_trans hm1 (Nat.le_succ m)) h2mu_lt1 hPnn haNN
    (by simpa using hsum) (by simpa using habsLin) hprod
  have hcfMul := Rat.mul_le_mul_of_nonneg_right hcf haNN
  have herrBd : (f64ValRat sBit - exactS).abs ≤ f64ValRat errHi := by
    have h1 : (((m + 1 : Nat) : Rat) * u64) / (1 - 2 * (((m + 1 : Nat) : Rat) * u64)) *
        f64ValRat aBit + (m : Rat) * (2 * eta64) ≤ f64ValRat errHi :=
      r_tr (r_add_le (r_tr hcfMul hcaLe) hmetaLe) herrLe
    exact r_tr hrump h1
  rw [rat_abs_le_iff] at herrBd
  constructor
  · have h1 := r_ar (c := exactS) herrBd.2
    rw [Rat.sub_add_cancel] at h1
    have h2 := r_ar (c := -f64ValRat errHi) h1
    rw [Rat.add_comm (f64ValRat errHi) exactS, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h2
    exact r_tr hloLe h2
  · have h1 := r_ar (c := exactS) herrBd.1
    rw [Rat.sub_add_cancel] at h1
    have h2 := r_ar (c := f64ValRat errHi) h1
    rw [Rat.add_comm (-f64ValRat errHi) exactS, Rat.add_assoc, Rat.neg_add_cancel,
      Rat.add_zero] at h2
    exact r_tr h2 hhiLe

/-- Exact bridge from `P.xtVec v j` to `cscColDotSlice M hV j' v` via
`WireCsc.finSum_eq_csc_sum_slice`. -/
theorem xtVec_eq_cscColDotSlice {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb} (hVal : ValidatedCscProb ps pb M P)
    (j : Fin P.p) (v : RVec P.n) :
    P.xtVec v j =
      cscColDotSlice M hVal.hMval ⟨j.val, hVal.hMp.symm ▸ j.isLt⟩
        (fun i => v ⟨i.val, hVal.hMn ▸ i.isLt⟩) := by
  have hMn := hVal.hMn
  have hMp := hVal.hMp
  have hMv := hVal.hMval
  rw [← finSum_eq_csc_sum_slice hMv ⟨j.val, hMp.symm ▸ j.isLt⟩ (fun i => v ⟨i.val, hMn ▸ i.isLt⟩)]
  unfold UnifiedProb.xtVec UnifiedProb.col dot
  have hcast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (f1 : Fin n1 → Rat) (f2 : Fin n2 → Rat),
      (∀ i : Fin n1, f1 i = f2 ⟨i.val, hn ▸ i.isLt⟩) → finSum f1 = finSum f2 := by
    intro n1 n2 hn; subst hn; intro f1 f2 hf; exact finSum_congr hf
  exact hcast P.n M.n hMn.symm _ _ fun i => by
    dsimp only
    rw [hVal.hX i j (hMn.symm ▸ i.isLt) (hMp.symm ▸ j.isLt)]

/-! ## 5. Group-Accessor & `CscProbMem` Framing Helpers -/

theorem cscValid_ng_pos {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hVal : ValidatedCscProb ps pb M P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng := hVal.hng
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

theorem cscValid_effNg {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    (hVal : ValidatedCscProb ps pb M P) :
    (ps.nGroups = 0#64 → (1#64 : BitVec 64).toNat = P.effNg) ∧
    (ps.nGroups ≠ 0#64 → ps.nGroups.toNat = P.effNg) := by
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    unfold UnifiedProb.effNg; simp [hP0]
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    unfold UnifiedProb.effNg; simp [hneB, hPng]

theorem cscValid_grp_g0 {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedCscProb ps pb M P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → (0#64 : BitVec 64).toNat = P.g0 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg
      exact n_eq_zero_of_lt_one hg
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by simp [hg0])
    rw [hfin, P.hgPtr0]; rfl
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hlen := (hVal.hgL hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg
      exact hg
    exact ⟨hlen.symm ▸ Nat.lt_succ_of_lt hglt,
      (hVal.hGpos hPpos).1 (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

theorem cscValid_grp_g1 {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedCscProb ps pb M P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → ps.p.toNat = P.g1 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp := hVal.hp
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg
      exact n_eq_zero_of_lt_one hg
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hlen := (hVal.hgL hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg
      exact hg
    exact ⟨hlen.symm ▸ Nat.add_lt_add_right hglt 1,
      (hVal.hGpos hPpos).1 (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

theorem cscValid_grp_kind_w {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat}
    {P : UnifiedProb} {g : BitVec 64} (hVal : ValidatedCscProb ps pb M P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 →
      P.gKind ⟨g.toNat, hg⟩ = .bwen ∧ P.gWeight ⟨g.toNat, hg⟩ = 0) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
      decodeBlockKind (pb.gKindWs.getD g.toNat 0#32).toNat = some (P.gKind ⟨g.toNat, hg⟩) ∧
      f64IsFinite (pb.gWws.getD g.toNat 0#64) = true ∧
      f64ValRat (pb.gWws.getD g.toNat 0#64) = P.gWeight ⟨g.toNat, hg⟩) := by
  have hPng := hVal.hng
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    exact (hVal.hGzero hP0).2.2 ⟨g.toNat, hg⟩
  · intro hne
    have hPpos := cscValid_ng_pos hVal hne
    have hlens := hVal.hgL hPpos
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg
      exact hg
    have hgk := (hVal.hGpos hPpos).2 ⟨g.toNat, hg⟩
    exact ⟨hlens.2.1.symm ▸ hglt, hlens.2.2.symm ▸ hglt, hgk.1, hgk.2.1, hgk.2.2⟩

end

end LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
