/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafDualMathComp`: Pure Helpers & Outward-Rounding Math (`<= std3`)

Shared pure separation-logic, decoding, counting, and outward-rounding arithmetic bounds for
`LeafPoolComp.lean` and `LeafDualComp.lean` (`<= std3`, zero `sorry`, pure kernel proofs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open scoped LeanQbe.T.FC

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_u : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_e : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_4u_nn : (0 : Rat) ≤ 4 * u64 :=
  r_mn (Rat.natCast_le_natCast.mpr (Nat.zero_le 4)) r_u
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3 {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add (r_add h1 h2) h3
private theorem r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_le1_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_1le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_qadd_q (a b d c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat) = (c : Rat) / (d : Rat)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_band {x e M d : Rat} (he : e.abs ≤ M) (hlo : e - d ≤ x) (hhi : x ≤ e + d) :
    x.abs ≤ M + d := by
  have ⟨h1, h2⟩ := rat_abs_le_iff.mp he; refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar h2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub h1 Rat.le_refl) hlo
private theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  rw [Rat.sub_eq_add_neg, ← rat_abs_neg b]; exact rat_abs_add_le a (-b)
private theorem r_p2_nat_le (c k : Nat) (h : Nat.ble c (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) c ≤ pow2Z (k : Int) := by
  change (c : Rat) ≤ pow2Z (k : Int); rw [pow2Z_ofNat_eq k]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_p2_scale {x : Rat} (c k : Nat) (e r : Int) (hx : x ≤ pow2Z e)
    (h1 : Nat.ble c (2 ^ k) = true) (h2 : decide ((k : Int) + e ≤ r) = true) :
    OfNat.ofNat c * x ≤ pow2Z r := by
  have h1' : OfNat.ofNat c * x ≤ pow2Z (k : Int) * pow2Z e :=
    r_tr (r_ml hx (r_nle 0 c rfl)) (r_mr (r_p2_nat_le c k h1) (Rat.le_of_lt (pow2Z_pos e)))
  rw [← pow2Z_add] at h1'; exact r_tr h1' (pow2Z_le_of_le (of_decide_eq_true h2))
private theorem r_p2_one_le {k : Int} (hk : decide (0 ≤ k) = true) : (1 : Rat) ≤ pow2Z k := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
private theorem r_p2_le1 {k : Int} (hk : decide (k ≤ 0) = true) : pow2Z k ≤ 1 := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
private theorem r_p2_sum3 {x y z : Rat} {k c : Int} (hx : x ≤ pow2Z k) (hy : y ≤ pow2Z k)
    (hz : z ≤ pow2Z k) (hkc : decide (2 + k ≤ c) = true) : x + y + z ≤ pow2Z c := by
  have h3 : x + y + z ≤ 3 * pow2Z k := by
    rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    exact r_add3 hx hy hz
  exact r_tr h3 (r_p2_scale 3 2 k c Rat.le_refl rfl hkc)
private theorem r_hu4 : 4 * u64 ≤ 1 / 8 := by
  have h := r_ml u64_mul_32_le_quarter (r_qnn 1 8 rfl)
  rw [← Rat.mul_assoc, r_qmul_n 1 8 32 4 rfl] at h
  refine r_tr h ?_; rw [Rat.mul_comm]; exact r_le1_mul (r_qle_n 1 4 1 rfl) (r_qnn 1 8 rfl)
private theorem r_4u_le1 : 4 * u64 ≤ 1 := r_tr r_hu4 (r_qle_n 1 8 1 rfl)
private theorem r_nat_s1 (c : Nat) (x : Rat) : ((c + 1 : Nat) : Rat) * x = (c : Rat) * x + x := by
  rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
private theorem r_mul_lcomm (a b c : Rat) : a * (b * c) = b * (a * c) := by ac_rfl
private theorem r_mul_a3 (a b c d : Rat) : a * (b * c * d) = b * a * c * d := by ac_rfl

public section

/-! ## 1. BitVec, List, Decoding, & Memory-Splitting Helpers -/

private theorem arr64_app (a : BitVec 64) (xs ys : List (BitVec 64)) :
    array64 a (xs ++ ys) = (array64 a xs ⋆ array64 (a + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing a with
  | nil => simp [array64, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, array64, List.length_cons]
    rw [show a + 8 = a + 8#64 from rfl, ih (a + 8#64), ← sep_assoc]
    have haddr : a + 8#64 + BitVec.ofNat 64 (8 * xs.length) =
        a + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
      rw [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (8 * xs.length) =
        BitVec.ofNat 64 (8 * (xs.length + 1)) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mul_add, Nat.add_comm (8 * xs.length)]
        simp [Nat.add_mod]]
    rw [haddr]

theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt hk32] at ht
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact ht)
  · intro h; rw [h]
    exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk32])

theorem rangeSum_zero_eq {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]

theorem rangeSum_full_eq {k : Nat} (f : Fin k → Rat) : rangeSum 0 k f = finSum f := by
  unfold rangeSum; exact finSum_congr fun q => by simp [q.isLt]

theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) : ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (h1.symm ▸ h2))

theorem val_zero_of_not_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = false) : f64ValRat w = 0 := by
  have h1 := fcmpLeaf_eq_rat_ne hf f64IsFinite_zero; rw [f64ValRat_zero] at h1
  exact Classical.byContradiction fun h0 => Bool.noConfusion ((h1.mpr h0).symm.trans hne)

theorem fcmpLe_zero_of_loSat {loBit : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hsat : loSat loOpt 0) :
    fcmpLeaf .le .d loBit 0#64 = true := by
  unfold decodeLoBound at hdec; by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec; rw [← hdec] at hsat
    exact (fcmpLeaf_eq_rat_le hf f64IsFinite_zero).mpr (by rw [f64ValRat_zero]; exact hsat)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hni : (loBit == 0xFFF0000000000000#64) = true
    · rw [beq_iff_eq.mp hni]; decide
    · simp [hni] at hdec

theorem fcmpLe_zero_of_hiSat {hiBit : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hsat : hiSat hiOpt 0) :
    fcmpLeaf .le .d 0#64 hiBit = true := by
  unfold decodeHiBound at hdec; by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec; rw [← hdec] at hsat
    exact (fcmpLeaf_eq_rat_le f64IsFinite_zero hf).mpr (by rw [f64ValRat_zero]; exact hsat)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hpi : (hiBit == 0x7FF0000000000000#64) = true
    · rw [beq_iff_eq.mp hpi]; decide
    · simp [hpi] at hdec

theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  have h1 := arr64_app p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi]
    ([s.tmp_lo, s.tmp_hi] ++ [s.certified, s.screenedCount, s.errCode])
  have h2 := arr64_app (p + 32#64) [s.tmp_lo, s.tmp_hi]
    [s.certified, s.screenedCount, s.errCode]
  change array64 p ([s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ++
    ([s.tmp_lo, s.tmp_hi] ++ [s.certified, s.screenedCount, s.errCode])) = _
  rw [h1, show BitVec.ofNat 64 (8 * [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi].length) = 32#64 from rfl,
    h2, show p + 32#64 + BitVec.ofNat 64 (8 * [s.tmp_lo, s.tmp_hi].length) = p + 48#64 by
      rw [BitVec.add_assoc]; rfl]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl, sep_emp]
  rw [sep_comm (array64 p _), sep_assoc, sep_comm (array64 (p + 48#64) _), ← sep_assoc]

theorem cardStateMem_split_cert (stPtr : BitVec 64) (st : BwenL0CardStateStruct) :
    BwenL0CardStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
           st.poolLen, st.minDLo, st.nodesExplored]) := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutMem
  rw [arr64_app]; rfl

theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i) {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

theorem dot_col_eq_xtVec {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq; unfold dot UnifiedProb.xtVec UnifiedProb.col
  refine finSum_congr fun i => ?_; dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, i.isLt, ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, hx i]

theorem finCount_range_step {p : Nat} (f : Fin p → Bool) {j : Nat} (hj : j < p) :
    finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => (decide (k.val < j)) && f k) + (if f ⟨j, hj⟩ then 1 else 0) := by
  have hdisj : ∀ k : Fin p, ((decide (k.val < j)) && f k) = true →
      ((decide (k.val = j)) && f k) = false := fun k hk => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp [Nat.ne_of_lt hk.1]
  have hOr : finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => ((decide (k.val < j)) && f k) || ((decide (k.val = j)) && f k)) :=
    finCount_congr fun k => by
      by_cases h1 : k.val < j
      · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_lt h1]
      · by_cases h2 : k.val = j
        · simp [h2]
        · have h3 : ¬(k.val < j + 1) :=
            Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2)))
          simp only [h1, h2, h3, decide_false, Bool.false_and, Bool.false_or]
  have hSingle : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
      if f ⟨j, hj⟩ then 1 else 0 := by
    have hc : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
        finCount (fun k : Fin p => if k = ⟨j, hj⟩ then f ⟨j, hj⟩ else false) :=
      finCount_congr fun k => by
        by_cases hkj : k = ⟨j, hj⟩
        · subst hkj; simp
        · simp [hkj, show k.val ≠ j from fun h => hkj (Fin.ext h)]
    rw [hc]; have hu := finCount_update (fun (_ : Fin p) => false) ⟨j, hj⟩ (f ⟨j, hj⟩)
    rw [finCount_false] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu
    cases hfj : f ⟨j, hj⟩ <;> simp only [hfj, Bool.false_eq_true, ↓reduceIte] at hu ⊢
    · exact hu
    · exact hu
  rw [hOr, finCount_add_disjoint _ _ hdisj, hSingle]

theorem finCount_range_zero {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < 0)) && f k) = 0 := by
  rw [finCount_congr (g := fun _ => false) (fun _ => by simp)]; exact finCount_false

theorem finCount_range_full {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < p)) && f k) = finCount f :=
  finCount_congr fun k => by simp [k.isLt]

/-! ## 2. Pure Outward-Rounding Arithmetic Bounds -/

theorem regime_δ_conj_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ R.δ_conj := by
  have hdvNN : 0 ≤ R.δ_dual_v := by
    unfold BwenBoxRegime.δ_dual_v
    exact r_an (r_an
      (r_mn (r_mn (r_mn (r_mn (r_mn (r_nle 0 64 rfl) r_nn) r_nn) r_u) R.hMX) R.M_rHat_nonneg)
      (r_mn (r_mn (r_mn (r_mn (r_mn (r_nle 0 128 rfl) r_nn) r_nn) r_u)
        (r_an (r_an R.hMX R.M_rHat_nonneg) (r_nle 0 1 rfl))) (Rat.le_of_lt (pow2Z_pos (-537)))))
      (r_mn (r_mn (r_nle 0 64 rfl) r_nn) r_e)
  unfold BwenBoxRegime.δ_conj
  exact r_an (r_an (r_an
    (r_mn (r_mn (r_nle 0 4 rfl) R.hMβ) hdvNN)
    (r_mn (r_mn (r_nle 0 128 rfl) r_u)
      (r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg R.M_β)))))
    (r_mn (r_mn (r_nle 0 128 rfl) (r_an (r_an R.hMβ R.hMρ) (r_nle 0 1 rfl))) r_e))
    (r_mn (r_nle 0 128 rfl) (Rat.le_of_lt (pow2Z_pos (-870))))

theorem bwen_obj_le_Mfit_Mreg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) : 0 ≤ B.obj β ∧ B.obj β ≤ R.M_fit + R.M_reg := by
  have hHalfNN : (0 : Rat) ≤ 1 / 2 := r_qnn 1 2 rfl
  have hfitNN : 0 ≤ (1 / 2 : Rat) * normSq (B.res β) := r_mn hHalfNN (normSq_nonneg _)
  have hfitUb : normSq (B.res β) ≤ R.M_fit := by
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_nn R.M_r_nonneg]; exact (regime_res_abs_le_Mr R hβ i).2
  have hregNN : 0 ≤ finSum (fun j => B.penCoord j (β j)) :=
    finSum_nonneg fun j => by
      unfold BwenProblem.penCoord ratPosPart ratNegPart
      have hp : 0 ≤ B.lamPos j * (if 0 ≤ β j then β j else 0) :=
        r_mn (R.hlamNN j).1 (by split; assumption; exact Rat.le_refl)
      have hn : 0 ≤ B.lamNeg j * (if β j ≤ 0 then -β j else 0) :=
        r_mn (R.hlamNN j).2 (by
          split
          · rename_i h; have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
          · exact Rat.le_refl)
      have hrho0 : 0 ≤ B.rho j := r_tr R.hρMinNN (R.hrhoLo j)
      have h2 := r_mn (rat_div_nonneg hrho0 (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β j))
      exact r_an (r_an hp hn) h2
  have hregUb : finSum (fun j => B.penCoord j (β j)) ≤ R.M_reg := by
    unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    have hβj : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβ j
    have h1 : B.lamPos j * (if 0 ≤ β j then β j else 0) +
        B.lamNeg j * (if β j ≤ 0 then -β j else 0) ≤ R.M_lam * R.M_β := by
      by_cases hpos : 0 ≤ β j
      · have hle : β j ≤ R.M_β := by rw [r_abs_nn hpos] at hβj; exact hβj
        have ha := rat_mul_le_mul (R.hlamNN j).1 hpos (R.hlam j).1 hle
        by_cases hle0 : β j ≤ 0
        · have hz : β j = 0 := Rat.le_antisymm hle0 hpos
          rw [hz, Rat.neg_zero]; simp only [Rat.le_refl, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
          exact r_mn R.hMlam R.hMβ
        · simp only [hpos, hle0, ↓reduceIte, Rat.mul_zero, Rat.add_zero]; exact ha
      · have hle0 : β j ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hpos)
        have hnegNN : 0 ≤ -β j := by have h := Rat.neg_le_neg hle0; rwa [Rat.neg_zero] at h
        have hle : -β j ≤ R.M_β := by rw [rat_abs_eq (β j), ite_eq_right hpos] at hβj; exact hβj
        have hb := rat_mul_le_mul (R.hlamNN j).2 hnegNN (R.hlam j).2 hle
        simp only [hpos, hle0, ↓reduceIte, Rat.mul_zero, Rat.zero_add]; exact hb
    have h2 : (B.rho j / 2) * ratSq (β j) ≤ R.M_ρ * ratSq R.M_β := by
      have hrho0 : 0 ≤ B.rho j := r_tr R.hρMinNN (R.hrhoLo j)
      have hsq : ratSq (β j) ≤ ratSq R.M_β :=
        rat_sq_le_sq_of_abs_le (by rw [r_abs_nn R.hMβ]; exact hβj)
      have hr := rat_mul_le_mul hrho0 (ratSq_nonneg _) (R.hrhoHi j) hsq
      have hhalf : B.rho j / 2 * ratSq (β j) = (1 / 2) * (B.rho j * ratSq (β j)) := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl
      rw [hhalf]; exact r_tr (r_le1_mul (r_qle_n 1 2 1 rfl) (r_mn hrho0 (ratSq_nonneg _))) hr
    exact r_add h1 h2
  unfold BwenProblem.obj
  exact ⟨r_an hfitNN hregNN,
    r_add (r_tr (r_le1_mul (r_qle_n 1 2 1 rfl) (normSq_nonneg _)) hfitUb) hregUb⟩

theorem regime_primal_pow2 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200) :
    let M_l0 := (p : Rat) * M_lam0
    let lam0Err := (p : Rat) * (8 * u64 * M_l0 + 8 * eta64)
    8 * (p : Rat) * u64 ≤ 1 / 4 ∧ M_l0 ≤ pow2Z 220 ∧ lam0Err ≤ pow2Z 220 ∧
    R.M_fit ≤ pow2Z 862 ∧ R.M_reg ≤ pow2Z 622 ∧ R.E_primal_hi ≤ pow2Z 864 := by
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp20 : (p : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.2.2
  have h8p23 : 8 * (p : Rat) ≤ pow2Z 23 := r_p2_scale 8 3 20 23 hp20 rfl rfl
  have h8pu : 8 * (p : Rat) * u64 ≤ 1 / 4 :=
    r_tr (pow2Z_mul_le (r_mn (r_nle 0 8 rfl) r_nn) r_u h8p23 u64_le_pow2Z (c := -30) (by decide))
      (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by decide))
  have hMl0 : (p : Rat) * M_lam0 ≤ pow2Z 220 :=
    pow2Z_mul_le r_nn hMl0NN hp20 hMl0200 (c := 220) (by decide)
  have hlamE : (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ pow2Z 220 := by
    have h1 : (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0)) ≤ pow2Z 219 := by
      rw [r_mul_a3 (p : Rat) 8 u64 ((p : Rat) * M_lam0)]
      have h1a : 8 * (p : Rat) * u64 * ((p : Rat) * M_lam0) ≤ (1 / 4) * ((p : Rat) * M_lam0) :=
        r_mr h8pu (r_mn r_nn hMl0NN)
      have h1b := r_tr h1a (r_ml hMl0 (r_qnn 1 4 rfl))
      have h1c : (1 / 4 : Rat) * pow2Z 220 ≤ (1 / 2) * pow2Z 220 :=
        r_mr (r_qle 1 4 1 2 rfl) (Rat.le_of_lt (pow2Z_pos 220))
      have hhalf : (1 / 2 : Rat) * pow2Z 220 = pow2Z 219 := by
        rw [show (220 : Int) = 219 + 1 by decide, pow2Z_add_one, ← Rat.mul_assoc,
          r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
      rw [← hhalf]; exact r_tr h1b h1c
    have h2 : (p : Rat) * (8 * eta64) ≤ pow2Z 219 := by
      rw [r_mul_lcomm (p : Rat) 8 eta64, ← Rat.mul_assoc]
      exact r_tr (pow2Z_mul_le (r_mn (r_nle 0 8 rfl) r_nn) r_e h8p23 eta64_le_pow2Z
        (c := -1052) (by decide)) (pow2Z_le_of_le (by decide))
    rw [Rat.mul_add]
    exact pow2Z_sum_le h1 h2 (k := 219) (c := 220) (by decide) (by decide) (by decide)
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 :=
      pow2Z_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 (c := 400) (by decide)
    have hpXB : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 420 := by
      rw [Rat.mul_assoc (p : Rat)]
      exact pow2Z_mul_le r_nn (r_mn R.hMX R.hMβ) hp20 hXB (c := 420) (by decide)
    unfold BwenBoxRegime.M_r
    exact pow2Z_sum_le R.hNoOverflow.2.1 hpXB (k := 420) (c := 421)
      (by decide) (by decide) (by decide)
  have hMfit : R.M_fit ≤ pow2Z 862 := by
    have hsq : ratSq R.M_r ≤ pow2Z 842 :=
      pow2Z_mul_le R.M_r_nonneg R.M_r_nonneg hMr421 hMr421 (c := 842) (by decide)
    exact pow2Z_mul_le r_nn (ratSq_nonneg R.M_r) hn20 hsq (c := 862) (by decide)
  have hMreg : R.M_reg ≤ pow2Z 622 := by
    have h1 : R.M_lam * R.M_β ≤ pow2Z 400 :=
      pow2Z_mul_le R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1 (c := 400) (by decide)
    have hsq : ratSq R.M_β ≤ pow2Z 400 :=
      pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 (c := 400) (by decide)
    have h2 : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 :=
      pow2Z_mul_le R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hsq (c := 600) (by decide)
    have hsum := pow2Z_sum_le h1 h2 (k := 600) (c := 601) (by decide) (by decide) (by decide)
    exact pow2Z_mul_le r_nn (r_an (r_mn R.hMlam R.hMβ) (r_mn R.hMρ (ratSq_nonneg R.M_β)))
      hp20 hsum (c := 622) (by decide)
  have hEp : R.E_primal_hi ≤ pow2Z 864 := by
    have hnp22 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 22 := r_p2_sum3 hn20 hp20 (r_p2_one_le rfl) rfl
    have hnpNN : (0 : Rat) ≤ (n : Rat) + (p : Rat) + 1 := r_an (r_an r_nn r_nn) (r_nle 0 1 rfl)
    have hnp : 512 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
      have h1 : 512 * ((n : Rat) + (p : Rat) + 1) ≤ pow2Z 31 := r_p2_scale 512 9 22 31 hnp22 rfl rfl
      exact r_tr (pow2Z_mul_le (r_mn (r_nle 0 512 rfl) hnpNN) r_u h1 u64_le_pow2Z
        (c := -22) (by decide)) (r_p2_le1 rfl)
    have hterm1 : 512 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) ≤ pow2Z 863 :=
      r_tr (r_le1_mul hnp (r_an R.M_fit_nonneg R.M_reg_nonneg))
        (pow2Z_sum_le hMfit hMreg (k := 862) (c := 863) (by decide) (by decide) (by decide))
    have hterm2 : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64 ≤ pow2Z 863 := by
      have hnp40 : (n : Rat) * (p : Rat) ≤ pow2Z 40 :=
        pow2Z_mul_le r_nn r_nn hn20 hp20 (c := 40) (by decide)
      have hnp2 : (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 ≤ pow2Z 42 := by
        rw [Rat.add_assoc ((n : Rat) * (p : Rat)), Rat.add_assoc ((n : Rat) * (p : Rat))]
        have h3 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 40 := r_tr hnp22 (pow2Z_le_of_le (by decide))
        exact pow2Z_sum_le hnp40 h3 (k := 40) (c := 42) (by decide) (by decide) (by decide)
      have hrr : R.M_r + R.M_ρ + 1 ≤ pow2Z 423 :=
        r_p2_sum3 hMr421 (r_tr R.hNoOverflow.2.2.2.2.1 (pow2Z_le_of_le (by decide)))
          (r_p2_one_le rfl) rfl
      have hnp2NN : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 :=
        r_an (r_an (r_an (r_mn r_nn r_nn) r_nn) r_nn) (r_nle 0 1 rfl)
      have hrrNN : 0 ≤ R.M_r + R.M_ρ + 1 := r_an (r_an R.M_r_nonneg R.hMρ) (r_nle 0 1 rfl)
      have h512np : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) ≤ pow2Z 51 :=
        r_p2_scale 512 9 42 51 hnp2 rfl rfl
      have hpr := pow2Z_mul_le (r_mn (r_nle 0 512 rfl) hnp2NN) hrrNN h512np hrr (c := 474)
        (by decide)
      exact r_tr (pow2Z_mul_le (r_mn (r_mn (r_nle 0 512 rfl) hnp2NN) hrrNN) r_e hpr eta64_le_pow2Z
        (c := -601) (by decide)) (pow2Z_le_of_le (by decide))
    unfold BwenBoxRegime.E_primal_hi
    exact pow2Z_sum_le hterm1 hterm2 (k := 863) (c := 864) (by decide) (by decide) (by decide)
  exact ⟨h8pu, hMl0, hlamE, hMfit, hMreg, hEp⟩

theorem lam0_sum_hi_step {p j : Nat} {M_lam0 : Rat} {f : Fin p → Rat}
    {acc lW : BitVec 64} (hj : j < p) (h8pu : 8 * (p : Rat) * u64 ≤ 1 / 4)
    (hMl0NN : 0 ≤ M_lam0) (hMl0220 : (p : Rat) * M_lam0 ≤ pow2Z 220)
    (hfNN : ∀ k : Fin p, 0 ≤ f k ∧ f k ≤ M_lam0) (hlV : f64ValRat lW = f ⟨j, hj⟩)
    (hLo : rangeSum 0 j f ≤ f64ValRat acc)
    (hHi : f64ValRat acc ≤ rangeSum 0 j f +
      (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) :
    (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 ∧
    ∀ acc' : BitVec 64,
      f64ValRat acc + f64ValRat lW ≤ f64ValRat acc' →
      f64ValRat acc' ≤ f64ValRat acc + f64ValRat lW +
        4 * u64 * (f64ValRat acc + f64ValRat lW).abs + 4 * eta64 →
      rangeSum 0 (j + 1) f ≤ f64ValRat acc' ∧
      f64ValRat acc' ≤ rangeSum 0 (j + 1) f +
        ((j + 1 : Nat) : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
  have hStep := rangeSum_step (p := p) (f := f) (Nat.zero_le j) hj
  have hSnn : 0 ≤ rangeSum 0 j f := by
    unfold rangeSum; exact finSum_nonneg fun k => by split; exact (hfNN k).1; exact Rat.le_refl
  have hS1Le : rangeSum 0 (j + 1) f ≤ (p : Rat) * M_lam0 := by
    rw [← finSum_const (n := p)]; unfold rangeSum
    exact finSum_le fun k => by split; exact (hfNN k).2; exact hMl0NN
  have hMl0pNN : 0 ≤ (p : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hjLeP : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hj)
  have hErrLe : (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤
      (p : Rat) * M_lam0 + 8 * (p : Rat) * eta64 := by
    have h1 := r_mr hjLeP
      (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMl0pNN) (r_mn (r_nle 0 8 rfl) r_e))
    refine r_tr h1 ?_
    rw [Rat.mul_add, show (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0)) =
        (8 * (p : Rat) * u64) * ((p : Rat) * M_lam0) by
          rw [r_mul_a3 (p : Rat) 8 u64 ((p : Rat) * M_lam0)],
      r_mul_lcomm (p : Rat) 8 eta64, ← Rat.mul_assoc 8 (p : Rat) eta64]
    exact r_ar (r_le1_mul (r_tr h8pu (r_qle_n 1 4 1 rfl)) hMl0pNN)
  have hsumNN : 0 ≤ f64ValRat acc + f64ValRat lW := by
    rw [hlV]; exact r_an (r_tr hSnn hLo) (hfNN ⟨j, hj⟩).1
  have hsumUb : f64ValRat acc + f64ValRat lW ≤
      2 * ((p : Rat) * M_lam0) + 8 * (p : Rat) * eta64 := by
    rw [hlV]
    have h1 := r_tr (r_ar hHi) (by
      rw [Rat.add_comm (rangeSum 0 j f), Rat.add_assoc, ← hStep, Rat.add_comm]
      exact r_add hS1Le hErrLe)
    rwa [← Rat.add_assoc, show (p : Rat) * M_lam0 + (p : Rat) * M_lam0 = 2 * ((p : Rat) * M_lam0) by
      rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]] at h1
  have h8pe : 8 * (p : Rat) * eta64 ≤ 1 := by
    have heu : eta64 ≤ u64 := pow2Z_le_of_le (by decide)
    exact r_tr (r_ml heu (r_mn (r_nle 0 8 rfl) r_nn)) (r_tr h8pu (r_qle_n 1 4 1 rfl))
  have h950 : (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 := by
    rw [r_abs_nn hsumNN]
    have h2m := r_p2_scale 2 1 220 948 hMl0220 rfl rfl
    exact r_tr hsumUb (pow2Z_sum_le h2m (r_tr h8pe (r_p2_one_le (k := 948) rfl))
      (k := 948) (c := 950) (by decide) (by decide) (by decide))
  refine ⟨h950, fun acc' hGe hLe => ?_⟩
  rw [r_abs_nn hsumNN] at hLe
  have h4u := r_ml hsumUb r_4u_nn
  have h4u8 : 4 * u64 * (8 * (p : Rat) * eta64) ≤ 4 * eta64 := by
    rw [show 4 * u64 * (8 * (p : Rat) * eta64) = (8 * (p : Rat) * u64) * (4 * eta64) by
      have hre : ∀ u e p' : Rat, 4 * u * (8 * p' * e) = 8 * p' * u * (4 * e) :=
        fun _ _ _ => by ac_rfl
      exact hre u64 eta64 (p : Rat)]
    exact r_le1_mul (r_tr h8pu (r_qle_n 1 4 1 rfl)) (r_mn (r_nle 0 4 rfl) r_e)
  have h4uTot : 4 * u64 * (f64ValRat acc + f64ValRat lW) + 4 * eta64 ≤
      8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64 := by
    refine r_tr (r_ar h4u) ?_
    rw [Rat.mul_add, Rat.add_assoc, show 4 * u64 * (2 * ((p : Rat) * M_lam0)) =
      8 * u64 * ((p : Rat) * M_lam0) by
      rw [r_mul_lcomm (4 * u64) 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2, r_nmul 2 4 8 rfl]]
    refine r_al (r_tr (r_ar h4u8) ?_)
    rw [← Rat.add_mul, r_nadd 4 4 8 rfl]; exact Rat.le_refl
  refine ⟨by rw [hStep, ← hlV]; exact r_tr (r_ar hLo) hGe, ?_⟩
  rw [hStep, r_nat_s1]
  have hle' : f64ValRat acc' ≤ (f64ValRat acc + f64ValRat lW) +
      (4 * u64 * (f64ValRat acc + f64ValRat lW) + 4 * eta64) := by rwa [← Rat.add_assoc]
  refine r_tr hle' (r_tr (r_add (by rw [hlV]; exact r_ar hHi) h4uTot) ?_)
  rw [show rangeSum 0 j f + (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) +
        f ⟨j, hj⟩ + (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) =
      rangeSum 0 j f + f ⟨j, hj⟩ +
        ((j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) +
          (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) by ac_rfl]
  exact Rat.le_refl

theorem lam0_sum_lo_step {p j : Nat} {M_lam0 : Rat} {f : Fin p → Rat}
    {acc lW : BitVec 64} (hj : j < p) (h8pu : 8 * (p : Rat) * u64 ≤ 1 / 4)
    (hMl0NN : 0 ≤ M_lam0) (hMl0220 : (p : Rat) * M_lam0 ≤ pow2Z 220)
    (hfNN : ∀ k : Fin p, 0 ≤ f k ∧ f k ≤ M_lam0) (hlV : f64ValRat lW = f ⟨j, hj⟩)
    (hHi : f64ValRat acc ≤ rangeSum 0 j f)
    (hLo : rangeSum 0 j f - (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤
      f64ValRat acc) :
    (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 ∧
    ∀ acc' : BitVec 64,
      f64ValRat acc + f64ValRat lW - 4 * u64 * (f64ValRat acc + f64ValRat lW).abs - 4 * eta64 ≤
        f64ValRat acc' →
      f64ValRat acc' ≤ f64ValRat acc + f64ValRat lW →
      f64ValRat acc' ≤ rangeSum 0 (j + 1) f ∧
      rangeSum 0 (j + 1) f -
        ((j + 1 : Nat) : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat acc' := by
  have hStep := rangeSum_step (p := p) (f := f) (Nat.zero_le j) hj
  have hS1NN : 0 ≤ rangeSum 0 (j + 1) f := by
    unfold rangeSum; exact finSum_nonneg fun k => by split; exact (hfNN k).1; exact Rat.le_refl
  have hS1Le : rangeSum 0 (j + 1) f ≤ (p : Rat) * M_lam0 := by
    rw [← finSum_const (n := p)]; unfold rangeSum
    exact finSum_le fun k => by split; exact (hfNN k).2; exact hMl0NN
  have hMl0pNN : 0 ≤ (p : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hjLeP : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hj)
  have hErrLe : (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤
      (p : Rat) * M_lam0 + 8 * (p : Rat) * eta64 := by
    have h1 := r_mr hjLeP
      (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMl0pNN) (r_mn (r_nle 0 8 rfl) r_e))
    refine r_tr h1 ?_
    rw [Rat.mul_add, show (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0)) =
        (8 * (p : Rat) * u64) * ((p : Rat) * M_lam0) by
          rw [r_mul_a3 (p : Rat) 8 u64 ((p : Rat) * M_lam0)],
      r_mul_lcomm (p : Rat) 8 eta64, ← Rat.mul_assoc 8 (p : Rat) eta64]
    exact r_ar (r_le1_mul (r_tr h8pu (r_qle_n 1 4 1 rfl)) hMl0pNN)
  have hAbsUb : (f64ValRat acc + f64ValRat lW).abs ≤
      2 * ((p : Rat) * M_lam0) + 8 * (p : Rat) * eta64 := by
    rw [hlV]
    have hlo' : rangeSum 0 (j + 1) f - ((p : Rat) * M_lam0 + 8 * (p : Rat) * eta64) ≤
        f64ValRat acc + f ⟨j, hj⟩ := by
      rw [hStep, show rangeSum 0 j f + f ⟨j, hj⟩ - ((p : Rat) * M_lam0 + 8 * (p : Rat) * eta64) =
        (rangeSum 0 j f - ((p : Rat) * M_lam0 + 8 * (p : Rat) * eta64)) + f ⟨j, hj⟩ by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
      exact r_ar (r_tr (r_sub Rat.le_refl hErrLe) hLo)
    have hhi' : f64ValRat acc + f ⟨j, hj⟩ ≤
        rangeSum 0 (j + 1) f + ((p : Rat) * M_lam0 + 8 * (p : Rat) * eta64) :=
      r_tr (by rw [hStep]; exact r_ar hHi)
        (r_le_add_r (r_an hMl0pNN (r_mn (r_mn (r_nle 0 8 rfl) r_nn) r_e)))
    have hb := r_abs_band (by rw [r_abs_nn hS1NN]; exact hS1Le) hlo' hhi'
    rwa [← Rat.add_assoc, show (p : Rat) * M_lam0 + (p : Rat) * M_lam0 = 2 * ((p : Rat) * M_lam0) by
      rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]] at hb
  have h8pe : 8 * (p : Rat) * eta64 ≤ 1 := by
    have heu : eta64 ≤ u64 := pow2Z_le_of_le (by decide)
    exact r_tr (r_ml heu (r_mn (r_nle 0 8 rfl) r_nn)) (r_tr h8pu (r_qle_n 1 4 1 rfl))
  have h950 : (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 :=
    r_tr hAbsUb (pow2Z_sum_le (r_p2_scale 2 1 220 948 hMl0220 rfl rfl)
      (r_tr h8pe (r_p2_one_le (k := 948) rfl)) (k := 948) (c := 950)
      (by decide) (by decide) (by decide))
  refine ⟨h950, fun acc' hGe hLe => ⟨by rw [hStep, ← hlV]; exact r_tr hLe (r_ar hHi), ?_⟩⟩
  have h4u := r_ml hAbsUb r_4u_nn
  have h4u8 : 4 * u64 * (8 * (p : Rat) * eta64) ≤ 4 * eta64 := by
    rw [show 4 * u64 * (8 * (p : Rat) * eta64) = (8 * (p : Rat) * u64) * (4 * eta64) by
      have hre : ∀ u e p' : Rat, 4 * u * (8 * p' * e) = 8 * p' * u * (4 * e) :=
        fun _ _ _ => by ac_rfl
      exact hre u64 eta64 (p : Rat)]
    exact r_le1_mul (r_tr h8pu (r_qle_n 1 4 1 rfl)) (r_mn (r_nle 0 4 rfl) r_e)
  have h4uTot : 4 * u64 * (f64ValRat acc + f64ValRat lW).abs + 4 * eta64 ≤
      8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64 := by
    refine r_tr (r_ar h4u) ?_
    rw [Rat.mul_add, Rat.add_assoc, show 4 * u64 * (2 * ((p : Rat) * M_lam0)) =
      8 * u64 * ((p : Rat) * M_lam0) by
      rw [r_mul_lcomm (4 * u64) 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2, r_nmul 2 4 8 rfl]]
    refine r_al (r_tr (r_ar h4u8) ?_)
    rw [← Rat.add_mul, r_nadd 4 4 8 rfl]; exact Rat.le_refl
  rw [hStep, r_nat_s1]; rw [hlV] at hGe h4uTot
  refine r_tr ?_ hGe
  rw [r_sub_sub, ← r_sub_sub]
  have hstep1 : rangeSum 0 j f + f ⟨j, hj⟩ -
      (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat acc + f ⟨j, hj⟩ := by
    rw [show rangeSum 0 j f + f ⟨j, hj⟩ - (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) =
      (rangeSum 0 j f - (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) + f ⟨j, hj⟩ by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
    exact r_ar hLo
  exact r_sub hstep1 h4uTot

theorem leaf_conjCoord_eq {n p : Nat} (Pl0 : L0BwenProb n p) (a : Fin p → NodeState)
    (j : Fin p) (v : Rat) :
    (leafBwenProb Pl0 a).conjCoord j v =
      if a j = .fixed0 then 0 else Pl0.conjCoord j v := by
  by_cases hf0 : a j = .fixed0
  · simp only [hf0, ↓reduceIte]
    have hp0 : (leafBwenProb Pl0 a).penCoord j 0 = 0 := by
      unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; dsimp only [leafBwenProb]
      simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
    have hcl : ∀ x : Rat, ratClamp 0 0 x = 0 := fun x => by
      unfold ratClamp; by_cases h1 : x < 0
      · simp [h1]
      · by_cases h2 : 0 < x
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte]
          exact Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)
    unfold BwenProblem.conjCoord
    have hlo0 : (leafBwenProb Pl0 a).lo j = 0 := by dsimp only [leafBwenProb]; simp [hf0]
    have hhi0 : (leafBwenProb Pl0 a).hi j = 0 := by dsimp only [leafBwenProb]; simp [hf0]
    rw [hlo0, hhi0]; split
    · rw [hcl]; dsimp only; rw [hp0, Rat.mul_zero, Rat.sub_self]
    · rw [hp0, Rat.mul_zero, Rat.sub_self]; dsimp only
      simp only [Rat.le_refl, and_self, ↓reduceIte]
  · simp only [hf0, ↓reduceIte]; unfold BwenProblem.conjCoord BwenProblem.penCoord
    dsimp only [leafBwenProb]; simp only [hf0, ↓reduceIte]

private theorem l0LeafHalfConjErr_nonneg' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0LeafHalfConjErr R := by
  unfold l0LeafHalfConjErr; dsimp only
  have hMv : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R :=
    r_mn (r_mn r_nn R.hMX) (l0LeafMrHat_nonneg R)
  have hδv : 0 ≤ l0LeafDualDotErr R := by
    unfold l0LeafDualDotErr
    exact r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u) hMv) (r_mn (r_nle 0 20 rfl) r_e))
  have hδbar : 0 ≤ l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
      l0LeafDualDotErr R + R.M_lam) + 4 * eta64 :=
    r_an (r_an hδv (r_mn r_4u_nn (r_an (r_an hMv hδv) R.hMlam))) (r_mn (r_nle 0 4 rfl) r_e)
  have hMbar : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R + l0LeafDualDotErr R + R.M_lam +
      (l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam) + 4 * eta64) :=
    r_an (r_an (r_an hMv hδv) R.hMlam) hδbar
  have hbdy : 0 ≤ ratSq (4 * u64 * (R.M_ρ * R.M_β) + 4 * eta64) / (2 * R.ρMin) :=
    rat_div_nonneg (ratSq_nonneg _) (rat_mul_pos (by decide) hρPos)
  have hMlin : 0 ≤ ((n : Rat) * R.M_X * l0LeafMrHat R + l0LeafDualDotErr R + R.M_lam +
      (l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam) + 4 * eta64)) * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β :=
    r_an (r_mn hMbar R.hMβ) (r_mn (r_mn (r_qnn 1 2 rfl) R.hMρ) (ratSq_nonneg R.M_β))
  have hend : 0 ≤ 32 * u64 * (((n : Rat) * R.M_X * l0LeafMrHat R + l0LeafDualDotErr R + R.M_lam +
      (l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam) + 4 * eta64)) * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β) +
      (32 + 4 * R.M_ρ) * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 32 rfl) r_u) hMlin)
      (r_mn (r_an (r_nle 0 32 rfl) (r_mn (r_nle 0 4 rfl) R.hMρ)) r_e)
  have hMint : 0 ≤ ratSq (R.M_ρ * R.M_β + 4 * u64 * (R.M_ρ * R.M_β) + 4 * eta64) / R.ρMin :=
    rat_div_nonneg (ratSq_nonneg _) hρPos
  have hint : 0 ≤ 32 * u64 * (ratSq (R.M_ρ * R.M_β + 4 * u64 * (R.M_ρ * R.M_β) + 4 * eta64) /
      R.ρMin) + (32 + 4 / R.ρMin) * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 32 rfl) r_u) hMint)
      (r_mn (r_an (r_nle 0 32 rfl) (rat_div_nonneg (r_nle 0 4 rfl) hρPos)) r_e)
  exact r_an (r_an (r_an (r_mn R.hMβ hδbar) hbdy) hend) hint

private theorem leaf_dual_fp_err_lam0_lb {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) :
    let M_l0 := (p : Rat) * M_lam0
    let lam0Err := (p : Rat) * (8 * u64 * M_l0 + 8 * eta64)
    lam0Err + 4 * u64 * (M_l0 + lam0Err) ≤ l0LeafDualFpErr R M_lam0 := by
  unfold l0LeafDualFpErr; dsimp only
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (n : Rat) * ratSq M_rh
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_l0s := (p : Rat) * M_lam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  let M_v := (n : Rat) * R.M_X * M_rh
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin + l0LeafHalfConjErr R
  let conjErr := (p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((p : Rat) * M_cj1) + 8 * eta64)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  change lam0Err + 4 * u64 * (M_l0s + lam0Err) ≤
    baseErr + conjErr + 4 * u64 * (M_base + baseErr + (p : Rat) * M_cj1 + conjErr) + 4 * eta64
  have hMrh : 0 ≤ M_rh := l0LeafMrHat_nonneg R
  have hMyt : 0 ≤ M_yt := r_mn (r_mn r_nn R.hMy) hMrh
  have hMtt : 0 ≤ M_tt := r_mn r_nn (ratSq_nonneg _)
  have hytE : 0 ≤ ytErr :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u) hMyt) (r_mn (r_nle 0 20 rfl) r_e))
  have httE : 0 ≤ ttErr :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u) hMtt) (r_mn (r_nle 0 20 rfl) r_e))
  have hhtE : 0 ≤ halfTtErr :=
    r_an (r_an (r_mn (r_qnn 1 2 rfl) httE) (r_mn r_4u_nn (r_mn (r_qnn 1 2 rfl) (r_an hMtt httE))))
      (r_mn (r_nle 0 4 rfl) r_e)
  have hMdf : 0 ≤ M_df := r_an (r_an (r_an hMyt hytE) (r_mn (r_qnn 1 2 rfl) (r_an hMtt httE))) hhtE
  have hdfE : 0 ≤ dualFitErr :=
    r_an (r_an (r_an hytE hhtE) (r_mn r_4u_nn hMdf)) (r_mn (r_nle 0 4 rfl) r_e)
  have hhc : 0 ≤ l0LeafHalfConjErr R := l0LeafHalfConjErr_nonneg' R hρPos
  have hMv : 0 ≤ M_v := r_mn (r_mn r_nn R.hMX) hMrh
  have hdotE : 0 ≤ l0LeafDualDotErr R := by
    unfold l0LeafDualDotErr
    exact r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u) hMv) (r_mn (r_nle 0 20 rfl) r_e))
  have hMcj1 : 0 ≤ M_cj1 :=
    r_an (r_an (r_mn (r_an (r_an hMv hdotE) R.hMlam) R.hMβ)
      (rat_div_nonneg (ratSq_nonneg _) hρPos)) hhc
  have hconjE : 0 ≤ conjErr :=
    r_mn r_nn (r_an (r_an hhc (r_mn (r_mn (r_nle 0 8 rfl) r_u) (r_mn r_nn hMcj1)))
      (r_mn (r_nle 0 8 rfl) r_e))
  have hMl0s : 0 ≤ M_l0s := r_mn r_nn hMl0NN
  have hlamE0 : 0 ≤ lam0Err :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMl0s) (r_mn (r_nle 0 8 rfl) r_e))
  have hbaseGe : M_l0s + lam0Err ≤ M_base := by
    dsimp only [M_base]; rw [Rat.add_assoc (M_df + dualFitErr)]; exact r_le_add_l (r_an hMdf hdfE)
  have h4m := r_ml hbaseGe r_4u_nn
  have hbaseNN : 0 ≤ M_base := r_an (r_an (r_an hMdf hdfE) hMl0s) hlamE0
  have hbaseENN : 0 ≤ baseErr :=
    r_an (r_an (r_an hdfE hlamE0) (r_mn r_4u_nn hbaseNN)) (r_mn (r_nle 0 4 rfl) r_e)
  have hfin : 0 ≤ 4 * u64 * (M_base + baseErr + (p : Rat) * M_cj1 + conjErr) :=
    r_mn r_4u_nn (r_an (r_an (r_an hbaseNN hbaseENN) (r_mn r_nn hMcj1)) hconjE)
  have hleBase : lam0Err + 4 * u64 * (M_l0s + lam0Err) ≤ baseErr :=
    r_tr (r_add (r_le_add_l hdfE) h4m) (r_le_add_r (r_mn (r_nle 0 4 rfl) r_e))
  exact r_tr hleBase (r_tr (r_le_add_r hconjE) (r_tr (r_le_add_r hfin)
    (r_le_add_r (r_mn (r_nle 0 4 rfl) r_e))))

private theorem leaf_dual_exit_regime_bounds {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) :
    (n : Rat) ≤ pow2Z ((20 : Nat) : Int) ∧ (p : Rat) ≤ pow2Z ((20 : Nat) : Int) ∧
    (1 : Rat) ≤ (p : Rat) ∧ R.M_rHat ≤ pow2Z 422 ∧
    R.M_dfit ≤ pow2Z 866 ∧ R.M_conj ≤ pow2Z 868 := by
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := maxDim_le_pow2Z20 R.hDims.2.1
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := maxDim_le_pow2Z20 R.hDims.2.2.2
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
  have hMrH := regime_M_rHat_le_422 R
  have hMdfit866 : R.M_dfit ≤ pow2Z 866 := by
    have h1 := pow2Z_mul_le R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMrH (c := 622) (by decide)
    have h2 : ratSq R.M_rHat ≤ pow2Z 844 :=
      pow2Z_mul_le R.M_rHat_nonneg R.M_rHat_nonneg hMrH hMrH (c := 844) (by decide)
    have hsum := pow2Z_sum_le h1 h2 (k := 844) (c := 845) (by decide) (by decide) (by decide)
    exact pow2Z_mul_le r_nn (r_an (r_mn R.hMy R.M_rHat_nonneg) (ratSq_nonneg R.M_rHat))
      hn20 hsum (c := 866) (by decide)
  have hMconj868 : R.M_conj ≤ pow2Z 868 := by
    have hMdv : R.M_dual_v ≤ pow2Z 642 := by
      have h1 := pow2Z_mul_le r_nn R.hMX hn20 R.hNoOverflow.1 (c := 220) (by decide)
      exact pow2Z_mul_le (r_mn r_nn R.hMX) R.M_rHat_nonneg h1 hMrH (c := 642) (by decide)
    have h1 := pow2Z_mul_le R.hMβ (r_an R.M_dual_v_nonneg R.hMlam) R.hNoOverflow.2.2.1
      (pow2Z_sum_le hMdv R.hNoOverflow.2.2.2.1 (k := 642) (c := 643)
        (by decide) (by decide) (by decide))
      (c := 843) (by decide)
    have hB2 : ratSq R.M_β ≤ pow2Z 400 :=
      pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 (c := 400) (by decide)
    have h2 := pow2Z_mul_le R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2 (c := 600)
      (by decide)
    have hsum := pow2Z_sum_le h1 h2 (k := 843) (c := 844) (by decide) (by decide) (by decide)
    exact pow2Z_mul_le r_nn
      (r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg R.M_β)))
      hp20 hsum (c := 868) (by decide)
  exact ⟨hn20, hp20, hp1R, hMrH, hMdfit866, hMconj868⟩

private theorem leaf_dual_exit_δ_conj_868 {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B)
    (hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int)) (hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int))
    (hp1R : (1 : Rat) ≤ (p : Rat)) (hMrH : R.M_rHat ≤ pow2Z 422)
    (hMconj868 : R.M_conj ≤ pow2Z 868) :
    (p : Rat) * R.δ_conj ≤ pow2Z 868 := by
  have hδcNN : 0 ≤ R.δ_conj := regime_δ_conj_nonneg R
  have hdvNN : 0 ≤ R.δ_dual_v := by
    unfold BwenBoxRegime.δ_dual_v
    exact r_an (r_an
      (r_mn (r_mn (r_mn (r_mn (r_mn (r_nle 0 64 rfl) r_nn) r_nn) r_u) R.hMX) R.M_rHat_nonneg)
      (r_mn (r_mn (r_mn (r_mn (r_mn (r_nle 0 128 rfl) r_nn) r_nn) r_u)
        (r_an (r_an R.hMX R.M_rHat_nonneg) (r_nle 0 1 rfl))) (Rat.le_of_lt (pow2Z_pos (-537)))))
      (r_mn (r_mn (r_nle 0 64 rfl) r_nn) r_e)
  have hdv620 : R.δ_dual_v ≤ pow2Z 620 := by
    have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
      pow2Z_mul_le r_nn r_nn hn20 hn20 (c := 40) (by decide)
    have hn2u : (n : Rat) * (n : Rat) * u64 ≤ pow2Z (-13) :=
      pow2Z_mul_le (r_mn r_nn r_nn) r_u hn2 u64_le_pow2Z (c := -13) (by decide)
    have h1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 618 := by
      have hu : 64 * (n : Rat) * (n : Rat) * u64 ≤ pow2Z (-7) := by
        rw [Rat.mul_assoc 64, Rat.mul_assoc 64]
        exact r_p2_scale 64 6 (-13) (-7) hn2u rfl rfl
      have hxr : R.M_X * R.M_rHat ≤ pow2Z 622 :=
        pow2Z_mul_le R.hMX R.M_rHat_nonneg R.hNoOverflow.1 hMrH (c := 622) (by decide)
      rw [Rat.mul_assoc (64 * (n : Rat) * (n : Rat) * u64)]
      exact pow2Z_mul_le (r_mn (r_mn (r_mn (r_nle 0 64 rfl) r_nn) r_nn) r_u)
        (r_mn R.hMX R.M_rHat_nonneg) hu hxr (c := 618) (by decide)
    have h2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤
        pow2Z 618 := by
      have hsum : R.M_X + R.M_rHat + 1 ≤ pow2Z 424 :=
        r_p2_sum3 (r_tr R.hNoOverflow.1 (pow2Z_le_of_le (by decide))) hMrH (r_p2_one_le rfl) rfl
      have hu : 128 * (n : Rat) * (n : Rat) * u64 ≤ pow2Z (-6) := by
        rw [Rat.mul_assoc 128, Rat.mul_assoc 128]
        exact r_p2_scale 128 7 (-13) (-6) hn2u rfl rfl
      have hm1 := pow2Z_mul_le (r_mn (r_mn (r_mn (r_nle 0 128 rfl) r_nn) r_nn) r_u)
        (r_an (r_an R.hMX R.M_rHat_nonneg) (r_nle 0 1 rfl)) hu hsum (c := 418) (by decide)
      exact pow2Z_mul_le
        (r_mn (r_mn (r_mn (r_mn (r_nle 0 128 rfl) r_nn) r_nn) r_u)
          (r_an (r_an R.hMX R.M_rHat_nonneg) (r_nle 0 1 rfl)))
        (Rat.le_of_lt (pow2Z_pos (-537))) hm1 Rat.le_refl (c := 618) (by decide)
    have h3 : 64 * (n : Rat) * eta64 ≤ pow2Z 618 := by
      have hne : (n : Rat) * eta64 ≤ pow2Z (-1055) :=
        pow2Z_mul_le r_nn r_e hn20 eta64_le_pow2Z (c := -1055) (by decide)
      rw [Rat.mul_assoc 64]
      exact r_p2_scale 64 6 (-1055) 618 hne rfl rfl
    unfold BwenBoxRegime.δ_dual_v
    exact r_p2_sum3 h1 h2 h3 rfl
  have hδ846 : R.δ_conj ≤ pow2Z 846 := by
    have h1 : 4 * R.M_β * R.δ_dual_v ≤ pow2Z 822 := by
      have h4b : 4 * R.M_β ≤ pow2Z 202 := r_p2_scale 4 2 200 202 R.hNoOverflow.2.2.1 rfl rfl
      exact pow2Z_mul_le (r_mn (r_nle 0 4 rfl) R.hMβ) hdvNN h4b hdv620 (c := 822) (by decide)
    have h2 : 128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) ≤
        pow2Z 844 := by
      have hM1 : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ R.M_conj := by
        unfold BwenBoxRegime.M_conj
        exact r_1le_mul hp1R
          (r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg R.M_β)))
      have h128 : 128 * u64 ≤ pow2Z (-46) := r_p2_scale 128 7 (-53) (-46) u64_le_pow2Z rfl rfl
      have h24 : 128 * u64 * R.M_conj ≤ pow2Z 822 :=
        pow2Z_mul_le (r_mn (r_nle 0 128 rfl) r_u) R.M_conj_nonneg h128 hMconj868 (c := 822)
          (by decide)
      exact r_tr (r_ml hM1 (r_mn (r_nle 0 128 rfl) r_u)) (r_tr h24 (pow2Z_le_of_le (by decide)))
    have h3 : 128 * (R.M_β + R.M_ρ + 1) * eta64 + 128 * pow2Z (-870) ≤ pow2Z 844 := by
      have hbr : R.M_β + R.M_ρ + 1 ≤ pow2Z 202 :=
        r_p2_sum3 R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.2.2.1 (r_p2_one_le rfl) rfl
      have hbe : (R.M_β + R.M_ρ + 1) * eta64 ≤ pow2Z (-873) :=
        pow2Z_mul_le (r_an (r_an R.hMβ R.hMρ) (r_nle 0 1 rfl)) r_e hbr eta64_le_pow2Z
          (c := -873) (by decide)
      have ha : 128 * (R.M_β + R.M_ρ + 1) * eta64 ≤ pow2Z 843 := by
        rw [Rat.mul_assoc 128]; exact r_p2_scale 128 7 (-873) 843 hbe rfl rfl
      have hb : 128 * pow2Z (-870) ≤ pow2Z 843 :=
        r_p2_scale 128 7 (-870) 843 Rat.le_refl rfl rfl
      exact pow2Z_sum_le ha hb (k := 843) (c := 844) (by decide) (by decide) (by decide)
    unfold BwenBoxRegime.δ_conj
    rw [Rat.add_assoc (4 * R.M_β * R.δ_dual_v + _)]
    exact r_p2_sum3 (r_tr h1 (pow2Z_le_of_le (by decide))) h2 h3 rfl
  exact pow2Z_mul_le r_nn hδcNN hp20 hδ846 (c := 868) (by decide)

private theorem exit_final_sub_alg {df fl cj edf1 el01 u4Mb1 e4 esub u4diff : Rat} :
    df - edf1 + (fl - el01) - (u4Mb1 + e4) - (cj + esub) - (u4diff + e4) =
      (df + fl - cj) - (edf1 + el01 + u4Mb1 + e4 + esub + u4diff + e4) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add,
    Rat.neg_add, Rat.neg_add, Rat.neg_add]; ac_rfl

private theorem leaf_dual_exit_dlo_lb {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hρPos : 0 < R.ρMin) (hMl0NN : 0 ≤ M_lam0) (hp1R : (1 : Rat) ≤ (p : Rat))
    {θ : RVec n} {dualFitLo flLo subHi baseLo dLo : BitVec 64} {flSum cjSum : Rat}
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hflLo : flSum - (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hbaseGe : f64ValRat dualFitLo + f64ValRat flLo -
      4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo)
    (hdGe : f64ValRat baseLo - f64ValRat subHi -
      4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs - 4 * eta64 ≤ f64ValRat dLo)
    (hsubUb : f64ValRat subHi ≤ cjSum + (14 / 8) * ((p : Rat) * R.δ_conj) +
      24 * ((p : Rat) + 1) * u64 * R.M_conj + 32 * ((p : Rat) + 1) * eta64)
    (hm4b : 4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      4 * u64 * (4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)))
    (h4ueb : 4 * u64 * (80 * ((n : Rat) + 1) * eta64) ≤ 10 * ((n : Rat) + 1) * eta64)
    (hDiffAbs : (f64ValRat baseLo - f64ValRat subHi).abs ≤
      5 * R.M_dfit + 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
      2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
      126 * ((n : Rat) + (p : Rat) + 1) * eta64) :
    (dot B.y θ - (1 / 2) * normSq θ + flSum - cjSum) - l0CardDualFpErr R M_lam0 ≤
      f64ValRat dLo := by
  have hδcNN : 0 ≤ R.δ_conj := regime_δ_conj_nonneg R
  have hpδNN : 0 ≤ (p : Rat) * R.δ_conj := r_mn r_nn hδcNN
  have hpeNN : 0 ≤ (p : Rat) * eta64 := r_mn r_nn r_e
  have hn1NN : (0 : Rat) ≤ (n : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have hp1NN : (0 : Rat) ≤ (p : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have hnp1NN : (0 : Rat) ≤ (n : Rat) + (p : Rat) + 1 := r_an (r_an r_nn r_nn) (r_nle 0 1 rfl)
  have hMl0pNN : 0 ≤ (p : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hlamNN : 0 ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMl0pNN) (r_mn (r_nle 0 8 rfl) r_e))
  have hm4d := r_ml hDiffAbs r_4u_nn
  have h4uδ2 : 4 * u64 * (2 * ((p : Rat) * R.δ_conj)) ≤ (2 / 8) * ((p : Rat) * R.δ_conj) := by
    refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 2 rfl) hpδNN)) ?_
    rw [← Rat.mul_assoc, Rat.div_def 1 8, Rat.one_mul, Rat.mul_comm (8⁻¹), ← Rat.div_def]
    exact Rat.le_refl
  have h4eDiff : 4 * u64 * (126 * ((n : Rat) + (p : Rat) + 1) * eta64) ≤
      16 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    rw [Rat.mul_assoc 126]
    refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 126 rfl) (r_mn hnp1NN r_e))) ?_
    rw [← Rat.mul_assoc, show (1 / 8 : Rat) * 126 = 126 / 8 by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
    exact r_tr (r_mr (r_qle_n 126 8 16 rfl) (r_mn hnp1NN r_e))
      (by rw [← Rat.mul_assoc]; exact Rat.le_refl)
  have hLdfGe := leaf_dual_fp_err_lam0_lb R hρPos hMl0NN
  have h4uBaseSplit : 4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      16 * u64 * R.M_dfit + 10 * ((n : Rat) + 1) * eta64 +
        4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
    refine r_tr hm4b ?_
    rw [Rat.add_assoc (4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64), Rat.mul_add, Rat.mul_add,
      show 4 * u64 * (4 * R.M_dfit) = 16 * u64 * R.M_dfit by
        rw [r_mul_lcomm (4 * u64) 4, ← Rat.mul_assoc 4, ← Rat.mul_assoc 4, r_nmul 4 4 16 rfl]]
    exact r_ar (r_al h4ueb)
  have h4uDiffSplit : 4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs ≤
      20 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (2 / 8) * ((p : Rat) * R.δ_conj) +
        (4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
         4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) +
        16 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    refine r_tr hm4d ?_
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add,
      show 4 * u64 * (5 * R.M_dfit) = 20 * u64 * R.M_dfit by
        rw [r_mul_lcomm (4 * u64) 5, ← Rat.mul_assoc 5, ← Rat.mul_assoc 5, r_nmul 5 4 20 rfl],
      show 4 * u64 * (3 * R.M_conj) = 12 * u64 * R.M_conj by
        rw [r_mul_lcomm (4 * u64) 3, ← Rat.mul_assoc 3, ← Rat.mul_assoc 3, r_nmul 3 4 12 rfl],
      show 4 * u64 * (2 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) =
        4 * u64 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
        4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) by
        rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul, Rat.mul_add]]
    exact r_add (r_ar (r_al h4uδ2)) h4eDiff
  have hLamBound : 4 * u64 * ((p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) ≤
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have hp1Ml : 4 * u64 * ((p : Rat) * M_lam0) ≤ 4 * (p : Rat) * u64 * ((p : Rat) * M_lam0) := by
      have h := r_mr hp1R (r_mn r_4u_nn hMl0pNN)
      rwa [Rat.one_mul, r_mul_a3 (p : Rat) 4 u64 ((p : Rat) * M_lam0)] at h
    have h4uLam := r_mr r_hu4 hlamNN
    rw [Rat.mul_add]
    have h1 := r_add hp1Ml h4uLam
    refine r_tr h1 ?_
    rw [Rat.mul_add (p : Rat), r_mul_a3 (p : Rat) 8 u64 ((p : Rat) * M_lam0),
      r_mul_lcomm (p : Rat) 8 eta64, ← Rat.mul_assoc 8 (p : Rat) eta64, Rat.mul_add (1 / 8),
      show (1 / 8 : Rat) * (8 * (p : Rat) * u64 * ((p : Rat) * M_lam0)) =
        (p : Rat) * u64 * ((p : Rat) * M_lam0) by
        rw [← Rat.mul_assoc (1 / 8), ← Rat.mul_assoc (1 / 8), ← Rat.mul_assoc (1 / 8),
          r_qmul_n 1 8 8 1 rfl, Rat.one_mul],
      show (1 / 8 : Rat) * (8 * (p : Rat) * eta64) = (p : Rat) * eta64 by
        rw [← Rat.mul_assoc (1 / 8), ← Rat.mul_assoc (1 / 8), r_qmul_n 1 8 8 1 rfl, Rat.one_mul]]
    rw [show 4 * (p : Rat) * u64 * ((p : Rat) * M_lam0) +
          ((p : Rat) * u64 * ((p : Rat) * M_lam0) + (p : Rat) * eta64) =
        (4 + 1) * (p : Rat) * u64 * ((p : Rat) * M_lam0) + (p : Rat) * eta64 by
          rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl,
      r_nadd 4 1 5 rfl, Rat.mul_assoc 8 (p : Rat) eta64]
    exact r_add (r_mr (r_mr (r_mr (r_nle 5 8 rfl) r_nn) r_u) hMl0pNN)
      (r_1le_mul (r_nle 1 8 rfl) hpeNN)
  have hMbaseGe : 4 * u64 * ((p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) ≤
      4 * u64 * (R.M_dfit + R.E_dual_lo + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
    refine r_ml ?_ r_4u_nn
    rw [Rat.add_assoc (R.M_dfit + R.E_dual_lo)]
    exact r_le_add_l (r_an R.M_dfit_nonneg R.E_dual_lo_nonneg)
  have hMdBound : 80 * ((n : Rat) + 1) * u64 * R.M_dfit +
      (16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit) ≤
      128 * ((n : Rat) + 1) * u64 * R.M_dfit := by
    have h1 := r_mr (r_le_add_l (a := (n : Rat)) (b := 1) r_nn) (r_mn r_u R.M_dfit_nonneg)
    rw [Rat.one_mul] at h1
    have h36 : 16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit ≤
        36 * ((n : Rat) + 1) * u64 * R.M_dfit := by
      rw [show 16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit = 36 * (u64 * R.M_dfit) by
        rw [← r_nadd 16 20 36 rfl, Rat.add_mul, ← Rat.mul_assoc 16, ← Rat.mul_assoc 20]]
      have h := r_ml h1 (r_nle 0 36 rfl)
      rwa [← Rat.mul_assoc (36 : Rat) ((n : Rat) + 1), ← Rat.mul_assoc (36 * ((n : Rat) + 1))] at h
    refine r_tr (r_al h36) ?_
    rw [show 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 36 * ((n : Rat) + 1) * u64 * R.M_dfit =
      (80 + 36) * ((n : Rat) + 1) * u64 * R.M_dfit by
      rw [Rat.add_mul, Rat.add_mul, Rat.add_mul], r_nadd 80 36 116 rfl]
    exact r_mr (r_mr (r_mr (r_nle 116 128 rfl) hn1NN) r_u) R.M_dfit_nonneg
  have hMcBound : 24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj ≤
      64 * ((p : Rat) + 1) * u64 * R.M_conj := by
    have h1 := r_mr (r_le_add_l (a := (p : Rat)) (b := 1) r_nn) (r_mn r_u R.M_conj_nonneg)
    rw [Rat.one_mul] at h1
    have h12 : 12 * u64 * R.M_conj ≤ 12 * ((p : Rat) + 1) * u64 * R.M_conj := by
      have h := r_ml h1 (r_nle 0 12 rfl)
      rwa [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc] at h
    refine r_tr (r_al h12) ?_
    rw [show 24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * ((p : Rat) + 1) * u64 * R.M_conj =
      (24 + 12) * ((p : Rat) + 1) * u64 * R.M_conj by
      rw [Rat.add_mul, Rat.add_mul, Rat.add_mul], r_nadd 24 12 36 rfl]
    exact r_mr (r_mr (r_mr (r_nle 36 64 rfl) hp1NN) r_u) R.M_conj_nonneg
  have hδBound : (14 / 8) * ((p : Rat) * R.δ_conj) + (2 / 8) * ((p : Rat) * R.δ_conj) ≤
      2 * ((p : Rat) * R.δ_conj) := by
    rw [← Rat.add_mul, r_qadd_q 14 2 8 16 rfl, r_qeq_n 16 8 2 rfl]; exact Rat.le_refl
  have hEtaBound : 80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + 1) * eta64 + 4 * eta64 +
      32 * ((p : Rat) + 1) * eta64 + 16 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤
      128 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    have hn1 : 1 ≤ (n : Rat) := Rat.natCast_le_natCast.mpr R.hDims.1
    have h80_10 : 80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + 1) * eta64 =
        90 * ((n : Rat) + 1) * eta64 := by
      rw [← Rat.add_mul, ← Rat.add_mul, r_nadd 80 10 90 rfl]
    rw [h80_10]
    have he1 : 90 * ((n : Rat) + 1) * eta64 + 4 * eta64 + 32 * ((p : Rat) + 1) * eta64 +
        16 * ((n : Rat) + (p : Rat) + 1) * eta64 =
        106 * (n : Rat) * eta64 + 48 * (p : Rat) * eta64 + 142 * eta64 := by
      rw [Rat.mul_add 90, Rat.mul_one, Rat.add_mul, Rat.mul_add 32, Rat.mul_one, Rat.add_mul,
        Rat.mul_add 16, Rat.mul_add 16, Rat.mul_one, Rat.add_mul, Rat.add_mul]
      have h106 : (106 : Rat) = 90 + 16 := (r_nadd 90 16 106 rfl).symm
      have h48 : (48 : Rat) = 32 + 16 := (r_nadd 32 16 48 rfl).symm
      have h142 : (142 : Rat) = 90 + 4 + 32 + 16 := by
        rw [r_nadd 90 4 94 rfl, r_nadd 94 32 126 rfl, r_nadd 126 16 142 rfl]
      rw [h106, h48, h142, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul,
        Rat.add_mul, Rat.add_mul]; ac_rfl
    have h14 : 14 * eta64 ≤ 14 * (n : Rat) * eta64 := by
      have h := r_mr hn1 (r_mn (r_nle 0 14 rfl) r_e)
      rwa [Rat.one_mul, r_mul_lcomm (n : Rat) 14 eta64, ← Rat.mul_assoc 14] at h
    rw [he1, ← r_nadd 128 14 142 rfl, Rat.add_mul,
      Rat.mul_add 128, Rat.mul_add 128, Rat.mul_one, Rat.add_mul, Rat.add_mul]
    have hcomb := r_add3 (Rat.le_refl (a := 106 * (n : Rat) * eta64))
      (r_mr (r_mr (r_nle 48 128 rfl) (@r_nn p)) r_e) (r_al (c := 128 * eta64) h14)
    refine r_tr hcomb ?_
    rw [show 106 * (n : Rat) * eta64 + 128 * (p : Rat) * eta64 +
          (128 * eta64 + 14 * (n : Rat) * eta64) =
        (106 + 14) * (n : Rat) * eta64 + 128 * (p : Rat) * eta64 + 128 * eta64 by
          rw [Rat.add_mul, Rat.add_mul]; ac_rfl, r_nadd 106 14 120 rfl]
    exact r_ar (r_ar (r_mr (r_mr (r_nle 120 128 rfl) r_nn) r_e))
  rw [r_sub_sub] at hdfLo hbaseGe hdGe
  have hbaseLo' : dot B.y θ - (1 / 2) * normSq θ -
      (80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64) +
      (flSum - (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) -
      ((16 * u64 * R.M_dfit + 10 * ((n : Rat) + 1) * eta64 +
        4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) + 4 * eta64) ≤
      f64ValRat baseLo :=
    r_tr (r_sub (r_add hdfLo hflLo) (r_ar h4uBaseSplit)) hbaseGe
  have hsubUb' : f64ValRat subHi ≤ cjSum +
      ((14 / 8) * ((p : Rat) * R.δ_conj) + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
        32 * ((p : Rat) + 1) * eta64) := by
    rwa [Rat.add_assoc cjSum, Rat.add_assoc cjSum] at hsubUb
  have hcomb := r_tr (r_sub (r_sub hbaseLo' hsubUb') (r_ar h4uDiffSplit)) hdGe
  rw [exit_final_sub_alg] at hcomb
  refine r_tr ?_ hcomb
  refine r_sub Rat.le_refl ?_
  unfold l0CardDualFpErr; dsimp only
  have hE1 : (80 * ((n : Rat) + 1) * u64 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64) +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) +
      (16 * u64 * R.M_dfit + 10 * ((n : Rat) + 1) * eta64 +
        4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) +
      4 * eta64 +
      ((14 / 8) * ((p : Rat) * R.δ_conj) + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
        32 * ((p : Rat) + 1) * eta64) +
      (20 * u64 * R.M_dfit + 12 * u64 * R.M_conj + (2 / 8) * ((p : Rat) * R.δ_conj) +
        (4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
         4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) +
        16 * ((n : Rat) + (p : Rat) + 1) * eta64) +
      4 * eta64 =
      ((80 * ((n : Rat) + 1) * u64 * R.M_dfit + (16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit)) +
       ((14 / 8) * ((p : Rat) * R.δ_conj) + (2 / 8) * ((p : Rat) * R.δ_conj)) +
       (24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj) +
       (80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + 1) * eta64 + 4 * eta64 +
         32 * ((p : Rat) + 1) * eta64 + 16 * ((n : Rat) + (p : Rat) + 1) * eta64)) +
      ((p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) +
       4 * u64 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) +
      4 * u64 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
      4 * u64 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
      4 * eta64 := by
    have hre : ∀ a1 a2 a2' a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Rat,
        (a1 + a2) + a3 + (a4 + a5 + a6) + a7 + (a8 + a9 + a10) +
          (a11 + a12 + a13 + (a6 + a6) + a2') + a7 =
        ((a1 + (a4 + a11)) + (a8 + a13) + (a9 + a12) + (a2 + a5 + a7 + a10 + a2')) +
          (a3 + a6) + a6 + a6 + a7 := by
      intro a1 a2 a2' a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13; ac_rfl
    exact hre _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hE1]
  have hED : (80 * ((n : Rat) + 1) * u64 * R.M_dfit +
        (16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit)) +
      ((14 / 8) * ((p : Rat) * R.δ_conj) + (2 / 8) * ((p : Rat) * R.δ_conj)) +
      (24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj) +
      (80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + 1) * eta64 + 4 * eta64 +
        32 * ((p : Rat) + 1) * eta64 + 16 * ((n : Rat) + (p : Rat) + 1) * eta64) ≤
      R.E_dual_lo := by
    unfold BwenBoxRegime.E_dual_lo
    rw [Rat.mul_assoc 2 (p : Rat) R.δ_conj]
    exact r_add (r_add3 hMdBound hδBound hMcBound) hEtaBound
  exact r_add (r_add (r_add (r_add hED hLdfGe) hLamBound) hMbaseGe)
    (Rat.le_refl (a := 4 * eta64))

theorem leaf_dual_exit_bound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hρPos : 0 < R.ρMin) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {θ : RVec n} {dualFitLo flLo cjHi rMuHi : BitVec 64} {flSum cjSum : Rat}
    (_hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64)
    (hflNN : 0 ≤ flSum) (hflLeM : flSum ≤ (p : Rat) * M_lam0)
    (hflHi : f64ValRat flLo ≤ flSum)
    (hflLo : flSum - (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hcjAbs : cjSum.abs ≤ R.M_conj) (hcjLo : cjSum ≤ f64ValRat cjHi)
    (hcjUb : f64ValRat cjHi ≤ cjSum +
      (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64))
    (hrmuLo : 0 ≤ f64ValRat rMuHi) (hrmuHi : f64ValRat rMuHi ≤ 4 * eta64) :
    (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 ∧
    (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 ∧
    ∀ subHi baseLo : BitVec 64,
      f64ValRat cjHi + f64ValRat rMuHi ≤ f64ValRat subHi →
      f64ValRat subHi ≤ f64ValRat cjHi + f64ValRat rMuHi +
        4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs + 4 * eta64 →
      f64ValRat dualFitLo + f64ValRat flLo -
        4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo →
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo →
      (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat baseLo - f64ValRat subHi -
          4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat baseLo - f64ValRat subHi →
        (f64ValRat dLo).abs ≤ pow2Z 900 ∧
        (dot B.y θ - (1 / 2) * normSq θ + flSum - cjSum) - l0CardDualFpErr R M_lam0 ≤
          f64ValRat dLo := by
  obtain ⟨hn20, hp20, hp1R, hMrH, hMdfit866, hMconj868⟩ := leaf_dual_exit_regime_bounds R
  have hδcNN : 0 ≤ R.δ_conj := regime_δ_conj_nonneg R
  have hpδc868 : (p : Rat) * R.δ_conj ≤ pow2Z 868 :=
    leaf_dual_exit_δ_conj_868 R hn20 hp20 hp1R hMrH hMconj868
  have ⟨h8pu, hMl0220, hlamE220, _, _, _⟩ := regime_primal_pow2 R hMl0NN hMl0200
  have h16pu : 16 * (p : Rat) * u64 ≤ 1 / 2 := by
    have h := r_ml h8pu (r_nle 0 2 rfl)
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 8 16 rfl,
      show (2 : Rat) * (1 / 4) = 1 / 2 by
        rw [Rat.div_def, Rat.mul_comm 2, Rat.one_mul, Rat.mul_comm (4⁻¹), ← Rat.div_def]
        exact Rat.le_antisymm (r_qle 2 4 1 2 rfl) (r_qle 1 2 2 4 rfl)] at h
    exact h
  have hnp22 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 22 := r_p2_sum3 hn20 hp20 (r_p2_one_le rfl) rfl
  have hnp1NN : (0 : Rat) ≤ (n : Rat) + (p : Rat) + 1 := r_an (r_an r_nn r_nn) (r_nle 0 1 rfl)
  have h80e : 80 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z 866 := by
    have h1 : ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z (-1053) :=
      pow2Z_mul_le hnp1NN r_e hnp22 eta64_le_pow2Z (c := -1053) (by decide)
    rw [Rat.mul_assoc 80]; exact r_p2_scale 80 7 (-1053) 866 h1 rfl rfl
  have hpδNN : 0 ≤ (p : Rat) * R.δ_conj := r_mn r_nn hδcNN
  have hpeNN : 0 ≤ (p : Rat) * eta64 := r_mn r_nn r_e
  have hneNN : 0 ≤ (n : Rat) * eta64 := r_mn r_nn r_e
  have hn1NN : (0 : Rat) ≤ (n : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have hp1NN : (0 : Rat) ≤ (p : Rat) + 1 := r_an r_nn (r_nle 0 1 rfl)
  have hcjDist : (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) =
      (3 / 2) * ((p : Rat) * R.δ_conj) + 16 * (p : Rat) * u64 * R.M_conj +
        16 * (p : Rat) * eta64 := by
    rw [Rat.mul_add, Rat.mul_add, r_mul_lcomm (p : Rat) (3 / 2) R.δ_conj,
      r_mul_a3 (p : Rat) 16 u64 R.M_conj, r_mul_lcomm (p : Rat) 16 eta64, ← Rat.mul_assoc 16]
  have hcjInNN : 0 ≤ (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) +
      4 * eta64 :=
    r_an (r_mn r_nn (r_an (r_an (r_mn (r_qnn 3 2 rfl) hδcNN)
      (r_mn (r_mn (r_nle 0 16 rfl) r_u) R.M_conj_nonneg)) (r_mn (r_nle 0 16 rfl) r_e)))
      (r_mn (r_nle 0 4 rfl) r_e)
  have hcjAbsUb : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤
      2 * R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64 := by
    have hm := r_tr (r_mr h16pu R.M_conj_nonneg) (r_le1_mul (r_qle_n 1 2 1 rfl) R.M_conj_nonneg)
    have h4e : 4 * eta64 ≤ 4 * (p : Rat) * eta64 := by
      have h := r_mr hp1R (r_mn (r_nle 0 4 rfl) r_e)
      rwa [Rat.one_mul, r_mul_lcomm (p : Rat) 4 eta64, ← Rat.mul_assoc 4] at h
    have hbd : (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) + 4 * eta64 ≤
        R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64 := by
      rw [hcjDist]
      have h1 := r_add (r_add (r_al (c := (3 / 2) * ((p : Rat) * R.δ_conj)) hm)
        (Rat.le_refl (a := 16 * (p : Rat) * eta64))) h4e
      refine r_tr h1 ?_
      rw [show (3 / 2) * ((p : Rat) * R.δ_conj) + R.M_conj + 16 * (p : Rat) * eta64 +
            4 * (p : Rat) * eta64 =
          R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + (16 + 4) * (p : Rat) * eta64 by
            rw [Rat.add_mul, Rat.add_mul]; ac_rfl, r_nadd 16 4 20 rfl]
      exact Rat.le_refl
    have hlo' : cjSum - (R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64) ≤
        f64ValRat cjHi + f64ValRat rMuHi :=
      r_tr (r_sub_le_self (r_tr hcjInNN hbd))
        (by rw [← Rat.add_zero cjSum]; exact r_add hcjLo hrmuLo)
    have hhi' : f64ValRat cjHi + f64ValRat rMuHi ≤
        cjSum + (R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64) :=
      r_tr (by rw [← Rat.add_assoc]; exact r_add hcjUb hrmuHi) (r_al hbd)
    have hb := r_abs_band hcjAbs hlo' hhi'
    rwa [show R.M_conj + (R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64) =
      2 * R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64 by
        rw [← Rat.add_assoc, ← Rat.add_assoc, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]] at hb
  have hMl0pNN : 0 ≤ (p : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hlamNN : 0 ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMl0pNN) (r_mn (r_nle 0 8 rfl) r_e))
  have hflAbsUb : (f64ValRat flLo).abs ≤ (p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
    r_abs_band (by rw [r_abs_nn hflNN]; exact hflLeM) hflLo (r_tr hflHi (r_le_add_r hlamNN))
  have hbaseInAbs : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have h := r_tr (rat_abs_add_le _ _) (r_add hdfAbs hflAbsUb)
    rwa [← Rat.add_assoc] at h
  have h80nLe : 80 * ((n : Rat) + 1) * eta64 ≤ pow2Z 866 := by
    have h1 : (n : Rat) + 1 ≤ (n : Rat) + (p : Rat) + 1 := by
      rw [Rat.add_comm (n : Rat) (p : Rat), Rat.add_assoc]; exact r_le_add_l r_nn
    exact r_tr (r_mr (r_ml h1 (r_nle 0 80 rfl)) r_e) h80e
  have hcj950 : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 := by
    have h20 : 20 * (p : Rat) * eta64 ≤ pow2Z 868 := by
      have h1 : 20 * (p : Rat) ≤ 80 * ((n : Rat) + (p : Rat) + 1) :=
        r_tr (r_mr (r_nle 20 80 rfl) r_nn)
          (r_ml (r_tr (r_le_add_l r_nn) (r_le_add_r (r_nle 0 1 rfl))) (r_nle 0 80 rfl))
      exact r_tr (r_tr (r_mr h1 r_e) h80e) (pow2Z_le_of_le (by decide))
    have h32 : (3 / 2) * ((p : Rat) * R.δ_conj) ≤ 2 * pow2Z 868 :=
      r_tr (r_mr (r_qle_n 3 2 2 rfl) hpδNN) (r_ml hpδc868 (r_nle 0 2 rfl))
    refine r_tr hcjAbsUb (r_tr (r_add3 (r_ml hMconj868 (r_nle 0 2 rfl)) h32 h20) ?_)
    rw [show 2 * pow2Z 868 + 2 * pow2Z 868 + pow2Z 868 = 5 * pow2Z 868 by
      rw [← r_nadd 4 1 5 rfl, ← r_nadd 2 2 4 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
    exact r_p2_scale 5 3 868 950 Rat.le_refl rfl rfl
  have hbase950 : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 := by
    have h1 := r_ml hMdfit866 (r_nle 0 4 rfl)
    have h3 := r_tr hMl0220 (pow2Z_le_of_le (b := 866) (by decide))
    have h4 := r_tr hlamE220 (pow2Z_le_of_le (b := 866) (by decide))
    refine r_tr hbaseInAbs (r_tr (r_add (r_add3 h1 h80nLe h3) h4) ?_)
    rw [show 4 * pow2Z 866 + pow2Z 866 + pow2Z 866 + pow2Z 866 = 7 * pow2Z 866 by
      rw [← r_nadd 6 1 7 rfl, ← r_nadd 5 1 6 rfl, ← r_nadd 4 1 5 rfl, Rat.add_mul, Rat.add_mul,
        Rat.add_mul, Rat.one_mul]]
    exact r_p2_scale 7 3 866 950 Rat.le_refl rfl rfl
  refine ⟨hcj950, hbase950, fun subHi baseLo hsubGe hsubLe hbaseGe hbaseLe => ?_⟩
  have hm4cj := r_ml hcjAbsUb r_4u_nn
  have h4uδ := r_mr r_hu4 (r_mn (r_qnn 3 2 rfl) hpδNN)
  have h4ue := r_mr r_hu4 (r_mn (r_nle 0 20 rfl) hpeNN)
  have hsubUb : f64ValRat subHi ≤ cjSum + (14 / 8) * ((p : Rat) * R.δ_conj) +
      24 * ((p : Rat) + 1) * u64 * R.M_conj + 32 * ((p : Rat) + 1) * eta64 := by
    have hle' : f64ValRat subHi ≤ (f64ValRat cjHi + f64ValRat rMuHi) +
        4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs + 4 * eta64 := hsubLe
    have hm4' : 4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs ≤
        4 * (u64 * (2 * R.M_conj)) + 1 / 8 * ((3 / 2) * ((p : Rat) * R.δ_conj)) +
          1 / 8 * (20 * ((p : Rat) * eta64)) := by
      refine r_tr hm4cj ?_
      rw [Rat.mul_add, Rat.mul_add, Rat.mul_assoc 4 u64 (2 * R.M_conj), Rat.mul_assoc 20 (p : Rat)]
      exact r_add3 Rat.le_refl h4uδ h4ue
    have h1 := r_tr hle' (r_ar (r_add (r_add hcjUb hrmuHi) hm4'))
    rw [hcjDist, Rat.mul_assoc 16 (p : Rat) eta64, Rat.mul_assoc 16 (p : Rat) u64] at h1
    have hcomb := r_tr h1 (by
      rw [show cjSum + (3 / 2 * ((p : Rat) * R.δ_conj) + 16 * ((p : Rat) * u64) * R.M_conj +
            16 * ((p : Rat) * eta64)) + 4 * eta64 +
          (4 * (u64 * (2 * R.M_conj)) + 1 / 8 * (3 / 2 * ((p : Rat) * R.δ_conj)) +
            1 / 8 * (20 * ((p : Rat) * eta64))) + 4 * eta64 =
          cjSum + (27 / 16) * ((p : Rat) * R.δ_conj) +
            (16 * ((p : Rat) * u64) * R.M_conj + 8 * u64 * R.M_conj) +
            (16 * ((p : Rat) * eta64) + 1 / 8 * (20 * ((p : Rat) * eta64)) + 8 * eta64) by
            have h1' : 3 / 2 * ((p : Rat) * R.δ_conj) + 1 / 8 * (3 / 2 * ((p : Rat) * R.δ_conj)) =
                (27 / 16) * ((p : Rat) * R.δ_conj) := by
              have hb : (3 / 2 : Rat) + 1 / 8 * (3 / 2) = 27 / 16 := by
                have h316 : (1 / 8 : Rat) * (3 / 2) = 3 / 16 := by
                  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul,
                    show (8 : Rat)⁻¹ * (3 * 2⁻¹) = 3 * (8⁻¹ * 2⁻¹) by ac_rfl]
                  have hinv : (8 : Rat)⁻¹ * (2 : Rat)⁻¹ = (16 : Rat)⁻¹ := by
                    have hm : (16 : Rat) * ((8 : Rat)⁻¹ * (2 : Rat)⁻¹) = 1 := by
                      rw [← r_nmul 8 2 16 rfl,
                        show (8 : Rat) * 2 * (8⁻¹ * 2⁻¹) = (8 * 8⁻¹) * (2 * 2⁻¹) by ac_rfl,
                        Rat.mul_inv_cancel _ (by decide), Rat.mul_inv_cancel _ (by decide),
                        Rat.mul_one]
                    have h := congrArg ((16 : Rat)⁻¹ * ·) hm
                    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.one_mul,
                      Rat.mul_one] at h
                  rw [hinv]
                have h24 : (3 / 2 : Rat) = 24 / 16 :=
                  Rat.le_antisymm (r_qle 3 2 24 16 rfl) (r_qle 24 16 3 2 rfl)
                rw [h316, h24, r_qadd_q 24 3 16 27 rfl]
              rw [← Rat.mul_assoc (1 / 8), ← Rat.add_mul, hb]
            have h2' : 4 * (u64 * (2 * R.M_conj)) = 8 * u64 * R.M_conj := by
              rw [r_mul_lcomm u64 2 R.M_conj, ← Rat.mul_assoc 4, r_nmul 4 2 8 rfl,
                ← Rat.mul_assoc 8]
            have h3' : 4 * eta64 + 4 * eta64 = 8 * eta64 := by
              rw [← Rat.add_mul, r_nadd 4 4 8 rfl]
            rw [← h1', h2', ← h3']; ac_rfl]
      exact Rat.le_refl)
    refine r_tr hcomb ?_
    have hA : (27 / 16) * ((p : Rat) * R.δ_conj) ≤ (14 / 8) * ((p : Rat) * R.δ_conj) :=
      r_mr (r_qle 27 16 14 8 rfl) hpδNN
    have hB : 16 * ((p : Rat) * u64) * R.M_conj + 8 * u64 * R.M_conj ≤
        24 * ((p : Rat) + 1) * u64 * R.M_conj := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul, ← Rat.mul_assoc 16 (p : Rat) u64]
      exact r_add (r_mr (r_mr (r_mr (r_nle 16 24 rfl) r_nn) r_u) R.M_conj_nonneg)
        (r_mr (r_mr (r_nle 8 24 rfl) r_u) R.M_conj_nonneg)
    have hC : 16 * ((p : Rat) * eta64) + 1 / 8 * (20 * ((p : Rat) * eta64)) + 8 * eta64 ≤
        32 * ((p : Rat) + 1) * eta64 := by
      have h208 : 1 / 8 * (20 * ((p : Rat) * eta64)) ≤ 3 * ((p : Rat) * eta64) := by
        rw [← Rat.mul_assoc, show (1 / 8 : Rat) * 20 = 20 / 8 by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
        exact r_mr (r_qle_n 20 8 3 rfl) hpeNN
      refine r_tr (r_ar (r_al h208)) ?_
      rw [← Rat.add_mul, r_nadd 16 3 19 rfl, Rat.mul_add, Rat.mul_one, Rat.add_mul,
        Rat.mul_assoc 32 (p : Rat) eta64]
      exact r_add (r_mr (r_nle 19 32 rfl) hpeNN) (r_mr (r_nle 8 32 rfl) r_e)
    exact r_add (r_add (r_al hA) hB) hC
  have hsubAbs : (f64ValRat subHi).abs ≤ 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
      32 * ((p : Rat) + 1) * eta64 := by
    have h24pu : 24 * ((p : Rat) + 1) * u64 ≤ 1 := by
      have hp1_21 : (p : Rat) + 1 ≤ pow2Z 21 := by
        rw [show (21 : Int) = 20 + 1 by decide, pow2Z_add_one 20, ← r_nadd 1 1 2 rfl,
          Rat.add_mul, Rat.one_mul]
        exact r_add hp20 (r_p2_one_le rfl)
      have h1 : 24 * ((p : Rat) + 1) ≤ pow2Z 26 := r_p2_scale 24 5 21 26 hp1_21 rfl rfl
      exact r_tr (pow2Z_mul_le (r_mn (r_nle 0 24 rfl) hp1NN) r_u h1 u64_le_pow2Z
        (c := -27) (by decide)) (r_p2_le1 rfl)
    have hbd : (14 / 8) * ((p : Rat) * R.δ_conj) + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
        32 * ((p : Rat) + 1) * eta64 ≤
        2 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) + 32 * ((p : Rat) + 1) * eta64 := by
      have h1 := r_mr (r_qle_n 14 8 2 rfl) hpδNN
      have h2 := r_tr (r_le1_mul h24pu R.M_conj_nonneg) (r_1le_mul (r_nle 1 2 rfl) R.M_conj_nonneg)
      rw [Rat.add_comm (2 * R.M_conj)]; exact r_add3 h1 h2 Rat.le_refl
    have hlo' : cjSum - (2 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) + 32 * ((p : Rat) + 1) * eta64) ≤
        f64ValRat subHi :=
      r_tr (r_sub_le_self (r_an (r_an (r_mn (r_nle 0 2 rfl) R.M_conj_nonneg)
        (r_mn (r_nle 0 2 rfl) hpδNN)) (r_mn (r_mn (r_nle 0 32 rfl) hp1NN) r_e)))
        (r_tr (by rw [← Rat.add_zero cjSum]; exact r_add hcjLo hrmuLo) hsubGe)
    have hhi' : f64ValRat subHi ≤
        cjSum + (2 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) + 32 * ((p : Rat) + 1) * eta64) := by
      refine r_tr hsubUb ?_
      rw [Rat.add_assoc cjSum, Rat.add_assoc cjSum]; exact r_al hbd
    have hb := r_abs_band hcjAbs hlo' hhi'
    rwa [show R.M_conj + (2 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
          32 * ((p : Rat) + 1) * eta64) =
      3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) + 32 * ((p : Rat) + 1) * eta64 by
        rw [← Rat.add_assoc, ← Rat.add_assoc, ← r_nadd 1 2 3 rfl, Rat.add_mul, Rat.one_mul]] at hb
  have hm4b := r_ml hbaseInAbs r_4u_nn
  have h4ueb : 4 * u64 * (80 * ((n : Rat) + 1) * eta64) ≤ 10 * ((n : Rat) + 1) * eta64 := by
    rw [Rat.mul_assoc 80]
    refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 80 rfl) (r_mn hn1NN r_e))) ?_
    rw [← Rat.mul_assoc, r_qmul_n 1 8 80 10 rfl, ← Rat.mul_assoc]; exact Rat.le_refl
  have hmlNN : 0 ≤ (p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
    r_an hMl0pNN hlamNN
  have hbaseAbs : (f64ValRat baseLo).abs ≤ 5 * R.M_dfit + 94 * ((n : Rat) + 1) * eta64 +
      2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
    have h4uMdf : 4 * u64 * (4 * R.M_dfit) ≤ R.M_dfit := by
      refine r_tr (r_mr r_hu4 (r_mn (r_nle 0 4 rfl) R.M_dfit_nonneg)) ?_
      rw [← Rat.mul_assoc]
      have h48 : (1 / 8 : Rat) * 4 ≤ 1 := by
        rw [Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def]; exact r_qle_n 4 8 1 rfl
      exact r_le1_mul h48 R.M_dfit_nonneg
    have h4uMl : 4 * u64 * ((p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) ≤
        (p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
      r_le1_mul r_4u_le1 hmlNN
    have h4e : 4 * eta64 ≤ 4 * ((n : Rat) + 1) * eta64 := by
      have h := r_mr (r_le_add_l (a := (n : Rat)) (b := 1) r_nn) (r_mn (r_nle 0 4 rfl) r_e)
      rw [Rat.one_mul, r_mul_lcomm ((n : Rat) + 1) 4 eta64, ← Rat.mul_assoc 4] at h; exact h
    have h4uTot : 4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs + 4 * eta64 ≤
        R.M_dfit + 14 * ((n : Rat) + 1) * eta64 +
          ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
      refine r_tr (r_ar hm4b) ?_
      rw [Rat.add_assoc (4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64), Rat.mul_add, Rat.mul_add]
      refine r_tr (r_add (r_add3 h4uMdf h4ueb h4uMl) h4e) ?_
      rw [show R.M_dfit + 10 * ((n : Rat) + 1) * eta64 +
            ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
            4 * ((n : Rat) + 1) * eta64 =
          R.M_dfit + (10 + 4) * ((n : Rat) + 1) * eta64 +
            ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) by
            rw [Rat.add_mul, Rat.add_mul]; ac_rfl, r_nadd 10 4 14 rfl]
      exact Rat.le_refl
    have hlo' : f64ValRat dualFitLo + f64ValRat flLo -
        (R.M_dfit + 14 * ((n : Rat) + 1) * eta64 +
          ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) ≤
        f64ValRat baseLo := by
      rw [r_sub_sub] at hbaseGe; exact r_tr (r_sub Rat.le_refl h4uTot) hbaseGe
    have hhi' : f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo +
        (R.M_dfit + 14 * ((n : Rat) + 1) * eta64 +
          ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) :=
      r_tr hbaseLe (r_le_add_r (r_an (r_an R.M_dfit_nonneg
        (r_mn (r_mn (r_nle 0 14 rfl) hn1NN) r_e)) hmlNN))
    have hb := r_abs_band hbaseInAbs hlo' hhi'
    rwa [show 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) +
        (R.M_dfit + 14 * ((n : Rat) + 1) * eta64 +
          ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) =
        5 * R.M_dfit + 94 * ((n : Rat) + 1) * eta64 +
          2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) by
        rw [← r_nadd 4 1 5 rfl, ← r_nadd 80 14 94 rfl, ← r_nadd 1 1 2 rfl,
          Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]
        ac_rfl] at hb
  have hDiffAbs : (f64ValRat baseLo - f64ValRat subHi).abs ≤
      5 * R.M_dfit + 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
      2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
      126 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    refine r_tr (r_abs_sub_le _ _) (r_tr (r_add hbaseAbs hsubAbs) ?_)
    have hre : 5 * R.M_dfit + 94 * ((n : Rat) + 1) * eta64 +
          2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
        (3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) + 32 * ((p : Rat) + 1) * eta64) =
        5 * R.M_dfit + 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
          2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
          (94 * ((n : Rat) + 1) * eta64 + 32 * ((p : Rat) + 1) * eta64) := by
      have ha : ∀ a b c d e f : Rat, (a + b + c) + (d + e + f) = a + d + e + c + (b + f) :=
        fun _ _ _ _ _ _ => by ac_rfl
      exact ha _ _ _ _ _ _
    rw [hre]
    refine r_al ?_
    have h1 : (n : Rat) + 1 ≤ (n : Rat) + (p : Rat) + 1 := by
      rw [Rat.add_comm (n : Rat) (p : Rat), Rat.add_assoc]; exact r_le_add_l r_nn
    have h2 : (p : Rat) + 1 ≤ (n : Rat) + (p : Rat) + 1 := by
      rw [Rat.add_assoc]; exact r_le_add_l r_nn
    refine r_tr (r_add (r_mr (r_ml h1 (r_nle 0 94 rfl)) r_e)
      (r_mr (r_ml h2 (r_nle 0 32 rfl)) r_e)) ?_
    rw [← Rat.add_mul, ← Rat.add_mul, r_nadd 94 32 126 rfl]; exact Rat.le_refl
  have hDiff875 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 875 := by
    have h1 : 5 * R.M_dfit ≤ 5 * pow2Z 868 :=
      r_ml (r_tr hMdfit866 (pow2Z_le_of_le (by decide))) (r_nle 0 5 rfl)
    have h2 : 3 * R.M_conj ≤ 3 * pow2Z 868 := r_ml hMconj868 (r_nle 0 3 rfl)
    have h3 : 2 * ((p : Rat) * R.δ_conj) ≤ 2 * pow2Z 868 := r_ml hpδc868 (r_nle 0 2 rfl)
    have h4 : 2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) ≤
        4 * pow2Z 868 := by
      have ha := r_add (r_tr hMl0220 (pow2Z_le_of_le (b := 868) (by decide)))
        (r_tr hlamE220 (pow2Z_le_of_le (b := 868) (by decide)))
      refine r_tr (r_ml ha (r_nle 0 2 rfl)) ?_
      rw [Rat.mul_add, ← r_nadd 2 2 4 rfl, Rat.add_mul]; exact Rat.le_refl
    have h5 : 126 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ 2 * pow2Z 868 := by
      have ha : 126 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤
          2 * (80 * ((n : Rat) + (p : Rat) + 1) * eta64) := by
        rw [← Rat.mul_assoc 2, ← Rat.mul_assoc 2, r_nmul 2 80 160 rfl]
        exact r_mr (r_mr (r_nle 126 160 rfl) hnp1NN) r_e
      exact r_tr ha (r_ml (r_tr h80e (pow2Z_le_of_le (by decide))) (r_nle 0 2 rfl))
    refine r_tr hDiffAbs (r_tr (r_add (r_add (r_add3 h1 h2 h3) h4) h5) ?_)
    rw [show 5 * pow2Z 868 + 3 * pow2Z 868 + 2 * pow2Z 868 + 4 * pow2Z 868 + 2 * pow2Z 868 =
      16 * pow2Z 868 by
      rw [← r_nadd 14 2 16 rfl, ← r_nadd 10 4 14 rfl, ← r_nadd 8 2 10 rfl, ← r_nadd 5 3 8 rfl,
        Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]]
    exact r_p2_scale 16 4 868 875 Rat.le_refl rfl rfl
  have hDiff950 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 :=
    r_tr hDiff875 (pow2Z_le_of_le (by decide))
  refine ⟨hDiff950, fun dLo hdGe hdLe => ?_⟩
  have hd900 : (f64ValRat dLo).abs ≤ pow2Z 900 := by
    have h4uD := r_tr (r_le1_mul r_4u_le1 (rat_abs_nonneg _)) hDiff875
    have h4e : 4 * eta64 ≤ pow2Z 875 := r_p2_scale 4 2 (-1075) 875 eta64_le_pow2Z rfl rfl
    have hb := r_abs_band hDiff875 (by rw [r_sub_sub] at hdGe; exact hdGe)
      (r_tr hdLe (r_le_add_r (r_an (r_mn r_4u_nn (rat_abs_nonneg _)) (r_mn (r_nle 0 4 rfl) r_e))))
    refine r_tr hb (r_tr (r_al (r_add h4uD h4e)) ?_)
    rw [← Rat.add_assoc]
    exact r_p2_sum3 Rat.le_refl Rat.le_refl Rat.le_refl (k := 875) (c := 900) rfl
  exact ⟨hd900, leaf_dual_exit_dlo_lb R hρPos hMl0NN hp1R hdfLo hflLo hbaseGe hdGe
    hsubUb hm4b h4ueb hDiffAbs⟩

#assert_std3 bwen_obj_le_Mfit_Mreg
#assert_std3 regime_primal_pow2
#assert_std3 lam0_sum_hi_step
#assert_std3 lam0_sum_lo_step
#assert_std3 leaf_dual_exit_bound

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
