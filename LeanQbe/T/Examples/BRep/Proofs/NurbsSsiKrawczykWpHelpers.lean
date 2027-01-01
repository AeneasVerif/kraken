/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Pure BitVec, Interval & Bound Helpers for `NurbsSsiKrawczykWp`
  (`BRep/Proofs/NurbsSsiKrawczykWpHelpers.lean`)

Pure arithmetic, BitVec64 packing/addressing, interval-multiplication, and range-bound lemmas
supporting the 7 FrameCalc V2.10 Krawczyk ray-patch WP proofs in `NurbsSsiKrawczykWp.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. BitVec 64 Comparison, Arithmetic, Packing & Addressing Helpers -/

public theorem nk_sle0_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.sle (0 : BitVec 64) (BitVec.ofInt 64 v) = decide (0 ≤ v) := by
  change BitVec.sle (BitVec.ofInt 64 0) (BitVec.ofInt 64 v) = decide (0 ≤ v)
  exact ns_bv64_sle_iff (by unfold NurbsSsiInI64; omega) hv

public theorem nk_sle0_r_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.sle (BitVec.ofInt 64 v) (0 : BitVec 64) = decide (v ≤ 0) := by
  change BitVec.sle (BitVec.ofInt 64 v) (BitVec.ofInt 64 0) = decide (v ≤ 0)
  exact ns_bv64_sle_iff hv (by unfold NurbsSsiInI64; omega)

public theorem nk_slt0_l_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.slt (0 : BitVec 64) (BitVec.ofInt 64 v) = decide (0 < v) := by
  change BitVec.slt (BitVec.ofInt 64 0) (BitVec.ofInt 64 v) = decide (0 < v)
  exact ns_bv64_slt_iff (by unfold NurbsSsiInI64; omega) hv

public theorem nk_slt0_r_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.slt (BitVec.ofInt 64 v) (0 : BitVec 64) = decide (v < 0) := by
  change BitVec.slt (BitVec.ofInt 64 v) (BitVec.ofInt 64 0) = decide (v < 0)
  exact ns_bv64_slt_iff hv (by unfold NurbsSsiInI64; omega)

public theorem nk_lt0_t {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.slt (BitVec.ofInt 64 v) 0 = true) : v < 0 :=
  of_decide_eq_true (nk_slt0_r_iff hv ▸ h)

public theorem nk_lt0_f {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.slt (BitVec.ofInt 64 v) 0 = false) : ¬(v < 0) :=
  of_decide_eq_false (nk_slt0_r_iff hv ▸ h)

public theorem nk_gt0_t {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.slt 0 (BitVec.ofInt 64 v) = true) : 0 < v :=
  of_decide_eq_true (nk_slt0_l_iff hv ▸ h)

public theorem nk_gt0_f {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.slt 0 (BitVec.ofInt 64 v) = false) : ¬(0 < v) :=
  of_decide_eq_false (nk_slt0_l_iff hv ▸ h)

public theorem nk_le0_t {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.sle (BitVec.ofInt 64 v) 0 = true) : v ≤ 0 :=
  of_decide_eq_true (nk_sle0_r_iff hv ▸ h)

public theorem nk_le0_f {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.sle (BitVec.ofInt 64 v) 0 = false) : ¬(v ≤ 0) :=
  of_decide_eq_false (nk_sle0_r_iff hv ▸ h)

public theorem nk_slt_t {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true) : a < b :=
  of_decide_eq_true (ns_bv64_slt_iff ha hb ▸ h)

public theorem nk_slt_f {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : ¬(a < b) :=
  of_decide_eq_false (ns_bv64_slt_iff ha hb ▸ h)

public theorem nk_sle_t {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true) : a ≤ b :=
  of_decide_eq_true (ns_bv64_sle_iff ha hb ▸ h)

public theorem nk_sle_f {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : ¬(a ≤ b) :=
  of_decide_eq_false (ns_bv64_sle_iff ha hb ▸ h)

public theorem nk_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ns_bv64_ofInt_sub, Int.zero_sub]

public theorem nk_ofInt_toNat {v : Int} (hv : 0 ≤ v) :
    BitVec.ofInt 64 v = BitVec.ofNat 64 v.toNat := by
  rw [← ns_bv64_ofInt_ofNat, Int.toNat_of_nonneg hv]

public theorem nk_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

public theorem nk_mul_ofNat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

public theorem nk_sub_ofNat {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [ns_bv64_ofNat_toNat ha, ns_bv64_ofNat_toNat (by omega)]; exact hab)),
      ns_bv64_ofNat_toNat ha, ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega)]

public theorem nk_shr_ofNat {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  rw [bv_shr_ofNat ha hk, Nat.shiftRight_eq_div_pow]

public theorem nk_shl_ofNat {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  rw [bv_shl_ofNat ha hk, Nat.shiftLeft_eq]

public theorem nk_ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [ns_bv64_ofNat_toNat x.isLt]

public theorem nk_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem nk_pack16 {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    (BitVec.ofNat 64 a <<< (16 : Nat)) ||| BitVec.ofNat 64 b =
      BitVec.ofNat 64 (a * 65536 + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ns_bv64_ofNat_toNat (by omega),
      ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
  have hp16 : (2 ^ 16 : Nat) = 65536 := rfl; rw [← hp16]
  by_cases hk : k < 16
  · have hp : 2 ^ 16 = 2 ^ k * (2 * 2 ^ (15 - k)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have hmul : a * 2 ^ 16 = 2 ^ k * (2 * (a * 2 ^ (15 - k))) := by
      rw [hp, Nat.mul_left_comm a (2 ^ k), Nat.mul_left_comm a 2]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hmul,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.mul_add_div (Nat.two_pow_pos k),
      Nat.mul_mod_right, Nat.mul_add_mod]; simp
  · have hblt16 : b < 2 ^ 16 := by omega
    have hblt : b < 2 ^ k :=
      Nat.lt_of_lt_of_le hblt16 (Nat.pow_le_pow_right (by decide) (by omega))
    have hkp : 2 ^ k = 2 ^ 16 * 2 ^ (k - 16) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hb0 : b.testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hblt]; rfl
    rw [hb0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        hkp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ 16),
        Nat.mul_div_cancel_left a (by decide : 0 < 2 ^ 16),
        Nat.mul_add_div (by decide : 0 < 2 ^ 16), Nat.div_eq_of_lt hblt16, Nat.add_zero]

public theorem nk_unpack16_hi {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    BitVec.ofNat 64 (a * 65536 + b) >>> (16 : Nat) = BitVec.ofNat 64 a := by
  rw [nk_shr_ofNat (by omega) (by decide)]; congr 1; omega

public theorem nk_unpack16_lo {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    BitVec.ofNat 64 (a * 65536 + b) &&& (65535 : BitVec 64) = BitVec.ofNat 64 b := by
  change BitVec.ofNat 64 (a * 65536 + b) &&& BitVec.ofNat 64 (2 ^ 16 - 1) = BitVec.ofNat 64 b
  rw [bv_and_pow2_sub_one (by omega)]; congr 1; omega

public theorem nk_unpack2_hi {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 4) :
    BitVec.ofNat 64 (a * 4 + b) >>> (2 : Nat) = BitVec.ofNat 64 a := by
  rw [nk_shr_ofNat (by omega) (by decide)]; congr 1; omega

public theorem nk_unpack2_lo {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 4) :
    BitVec.ofNat 64 (a * 4 + b) &&& (3 : BitVec 64) = BitVec.ofNat 64 b := by
  change BitVec.ofNat 64 (a * 4 + b) &&& BitVec.ofNat 64 (2 ^ 2 - 1) = BitVec.ofNat 64 b
  rw [bv_and_pow2_sub_one (by omega)]; congr 1; omega

public theorem nk_patch_ctrl_addr (pPtr : BitVec 64) {idx : Nat} (hidx : idx < 16) :
    pPtr + (16 : BitVec 64) + BitVec.ofNat 64 idx * (32 : BitVec 64) =
      pPtr + BitVec.ofNat 64 (16 + 32 * idx) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
      show (32 : BitVec 64).toNat = 32 from rfl, ns_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ns_bv64_ofNat_toNat (by omega)]
  omega

public theorem nk_hint_addr (hPtr : BitVec 64) {k : Nat} (hk : k < 9) :
    hPtr + BitVec.ofNat 64 k * (8 : BitVec 64) = hPtr + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
      ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega),
      ns_bv64_ofNat_toNat (by omega)]; omega

public theorem nk_hint_row_addr (hPtr : BitVec 64) {row : Nat} {kBv : BitVec 64}
    (hrow : row < 3) (hk : kBv.toNat < 3) :
    hPtr + (BitVec.ofNat 64 row * (3 : BitVec 64) + kBv) * (8 : BitVec 64) =
      hPtr + BitVec.ofNat 64 (8 * (row * 3 + kBv.toNat)) := by
  rw [show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, nk_mul_ofNat,
      ← nk_ofNat_toNat_eq kBv, nk_add_ofNat, ns_bv64_ofNat_toNat (by omega)]
  exact nk_hint_addr hPtr (k := row * 3 + kBv.toNat) (by omega)

/-! ## 2. Fold, Symmetry, Interval & Spec-Builder Helpers -/

public theorem nk_foldl_flatMap_range {α β : Type} (g : Nat → List α) (f : β → α → β) : ∀ n z,
    ((List.range n).flatMap g).foldl f z = (List.range n).foldl (fun a i => (g i).foldl f a) z
  | 0, _ => rfl
  | n + 1, z => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
        List.foldl_append, List.foldl_cons, List.foldl_nil, nk_foldl_flatMap_range g f n z]

public theorem nk_foldl_range_step {β : Type} (f : β → Nat → β) (n : Nat) (z : β) :
    (List.range (n + 1)).foldl f z = f ((List.range n).foldl f z) n := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem nk_foldl_range3 (f : Nat → Int) :
    (List.range 3).foldl (fun a k => a + f k) 0 = f 0 + f 1 + f 2 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Int.zero_add]

public theorem nk_sym_mono {x A B : Int} (h : nurbsSsiInSym x A) (hAB : A ≤ B) :
    nurbsSsiInSym x B := by
  unfold nurbsSsiInSym at h ⊢; omega

public theorem nk_sym_mul {a b A B : Int} (hB : 0 ≤ B)
    (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B) :
    nurbsSsiInSym (a * b) (A * B) := by
  unfold nurbsSsiInSym at *
  by_cases h0 : 0 ≤ a
  · have := Int.mul_le_mul_of_nonneg_left hb.2 h0; have := Int.mul_le_mul_of_nonneg_right ha.2 hB
    have := Int.mul_le_mul_of_nonneg_left hb.1 h0; have := Int.mul_neg a B; omega
  · have hna : 0 ≤ -a := by omega
    have := Int.mul_le_mul_of_nonneg_left hb.2 hna
    have := Int.mul_le_mul_of_nonneg_right (show -a ≤ A by omega) hB
    have := Int.mul_le_mul_of_nonneg_left hb.1 hna
    have := Int.neg_mul a b; have := Int.mul_neg (-a) B; omega

public theorem nk_ivMul_sym {aLo aHi bLo bHi A B : Int} {isMax : Bool} (hB : 0 ≤ B)
    (h1 : nurbsSsiInSym aLo A) (h2 : nurbsSsiInSym aHi A)
    (h3 : nurbsSsiInSym bLo B) (h4 : nurbsSsiInSym bHi B) :
    nurbsSsiInSym (nurbsSsiIvMul aLo aHi bLo bHi isMax) (A * B) := by
  have hp0 := nk_sym_mul hB h1 h3; have hp1 := nk_sym_mul hB h1 h4
  have hp2 := nk_sym_mul hB h2 h3; have hp3 := nk_sym_mul hB h2 h4
  unfold nurbsSsiIvMul; unfold nurbsSsiInSym at *
  cases isMax <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    grind

public theorem nk_ivMul_spec_of_sym {aLo aHi bLo bHi A B : Int} {isMax : Bool}
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Cont [i64]} {X : XPost}
    (hA : A < 2 ^ 63) (hB0 : 0 ≤ B) (hB : B < 2 ^ 63) (hAB : A * B < 2 ^ 63)
    (h1 : nurbsSsiInSym aLo A) (h2 : nurbsSsiInSym aHi A)
    (h3 : nurbsSsiInSym bLo B) (h4 : nurbsSsiInSym bHi B)
    (ha1 : args.1 = BitVec.ofInt 64 aLo) (ha2 : args.2.1 = BitVec.ofInt 64 aHi)
    (ha3 : args.2.2.1 = BitVec.ofInt 64 bLo) (ha4 : args.2.2.2.1 = BitVec.ofInt 64 bHi)
    (ha5 : args.2.2.2.2.1 = if isMax then 1#64 else 0#64)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiIvMul aLo aHi bLo bHi isMax), ()) m) :
    nurbsSsiIvMulSpec args m Q X :=
  ⟨aLo, aHi, bLo, bHi, isMax, ns_inI64_of_sym h1 hA, ns_inI64_of_sym h2 hA,
    ns_inI64_of_sym h3 hB, ns_inI64_of_sym h4 hB,
    ns_inI64_of_sym (nk_sym_mul hB0 h1 h3) hAB, ns_inI64_of_sym (nk_sym_mul hB0 h1 h4) hAB,
    ns_inI64_of_sym (nk_sym_mul hB0 h2 h3) hAB, ns_inI64_of_sym (nk_sym_mul hB0 h2 h4) hAB,
    ha1, ha2, ha3, ha4, ha5, hQ⟩

public theorem nk_slt_mul_iff {a b c d A B C D : Int}
    (hB0 : 0 ≤ B) (hD0 : 0 ≤ D) (hAB : A * B < 2 ^ 63) (hCD : C * D < 2 ^ 63)
    (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B)
    (hc : nurbsSsiInSym c C) (hd : nurbsSsiInSym d D) :
    BitVec.slt (BitVec.ofInt 64 a * BitVec.ofInt 64 b)
      (BitVec.ofInt 64 c * BitVec.ofInt 64 d) = decide (a * b < c * d) := by
  rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_mul,
      ns_bv64_slt_iff (ns_inI64_of_sym (nk_sym_mul hB0 ha hb) hAB)
        (ns_inI64_of_sym (nk_sym_mul hD0 hc hd) hCD)]

public theorem nk_floorDiv_range {v A B : Int} {d : Nat} (hd : 1 ≤ d)
    (hlo : A * (d : Int) ≤ v) (hhi : v ≤ B * (d : Int)) :
    A ≤ nurbsSsiFloorDiv v d ∧ nurbsSsiFloorDiv v d ≤ B := by
  have hsp := nurbsSsi_floorDiv_spec (v := v) (d := d) (by omega)
  refine ⟨Classical.byContradiction fun h => ?_, Classical.byContradiction fun h => ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right (show nurbsSsiFloorDiv v d + 1 ≤ A by omega)
      (by omega : (0 : Int) ≤ (d : Int)); omega
  · have := Int.mul_le_mul_of_nonneg_right (show B + 1 ≤ nurbsSsiFloorDiv v d by omega)
      (by omega : (0 : Int) ≤ (d : Int))
    have := Int.add_mul B 1 (d : Int); rw [Int.one_mul] at this; omega

public theorem nk_ceilDiv_range {v A B : Int} {d : Nat} (hd : 1 ≤ d)
    (hlo : A * (d : Int) ≤ v) (hhi : v ≤ B * (d : Int)) :
    A ≤ nurbsSsiCeilDiv v d ∧ nurbsSsiCeilDiv v d ≤ B := by
  have hsp := nurbsSsi_ceilDiv_spec (v := v) (d := d) (by omega)
  refine ⟨Classical.byContradiction fun h => ?_, Classical.byContradiction fun h => ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right (show nurbsSsiCeilDiv v d + 1 ≤ A by omega)
      (by omega : (0 : Int) ≤ (d : Int))
    have := Int.add_mul (nurbsSsiCeilDiv v d) 1 (d : Int); rw [Int.one_mul] at this; omega
  · have := Int.mul_le_mul_of_nonneg_right (show B ≤ nurbsSsiCeilDiv v d - 1 by omega)
      (by omega : (0 : Int) ≤ (d : Int)); omega

public theorem nk_floorDiv_le_ceilDiv {u v : Int} {d : Nat} (hd : 1 ≤ d) (huv : u ≤ v) :
    nurbsSsiFloorDiv u d ≤ nurbsSsiCeilDiv v d := by
  have hf := nurbsSsi_floorDiv_spec (v := u) (d := d) (by omega)
  have hc := nurbsSsi_ceilDiv_spec (v := v) (d := d) (by omega)
  refine Classical.byContradiction fun h => ?_
  have := Int.mul_le_mul_of_nonneg_right
    (show nurbsSsiCeilDiv v d + 1 ≤ nurbsSsiFloorDiv u d by omega)
    (by omega : (0 : Int) ≤ (d : Int))
  have := Int.add_mul (nurbsSsiCeilDiv v d) 1 (d : Int); rw [Int.one_mul] at this; omega

public theorem nk_int_div16384 (a b r : Nat) :
    (((a : Int) * (b : Int) + (r : Int)) / 16384 : Int) = (((a * b + r) / 16384 : Nat) : Int) := by
  have h1 : (a : Int) * (b : Int) + (r : Int) = ((a * b + r : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_add]
  rw [h1]; omega

public theorem nk_int_mul_ofNat (k n : Nat) :
    (k : Int) * (n : Int) = ((k * n : Nat) : Int) := (Int.natCast_mul k n).symm

public theorem nk_mul_div16384_le {a b r : Nat} (ha : a ≤ 16384) (hb : b ≤ 16384)
    (hr : r ≤ 16383) : (a * b + r) / 16384 ≤ 16384 := by
  have hm := Nat.mul_le_mul ha hb; omega

public theorem nk_floor2_spec {a b : Int} {args : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Cont [i64]} {X : XPost} (h : nurbsSsiInSym (a + b) (2 ^ 61))
    (h1 : args.1 = BitVec.ofInt 64 a + BitVec.ofInt 64 b) (h2 : args.2.1 = 2#64)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiFloorDiv (a + b) 2), ()) m) :
    nurbsSsiFloorDivSpec args m Q X :=
  ⟨a + b, 2, h, by decide, by decide, h1.trans (ns_bv64_ofInt_add a b), h2, hQ⟩

public theorem nk_floorS_spec {x : Int} {d : Nat} {args : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Cont [i64]} {X : XPost} (hx : nurbsSsiInSym (x * nurbsSsiBernScale) (2 ^ 61))
    (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 62)
    (h1 : args.1 = BitVec.ofInt 64 x * BitVec.ofInt 64 nurbsSsiBernScale)
    (h2 : args.2.1 = BitVec.ofNat 64 d)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiFloorDiv (x * nurbsSsiBernScale) d), ()) m) :
    nurbsSsiFloorDivSpec args m Q X :=
  ⟨x * nurbsSsiBernScale, d, hx, hd1, hd2, h1.trans (ns_bv64_ofInt_mul _ _), h2, hQ⟩

public theorem nk_ceilS_spec {x : Int} {d : Nat} {args : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Cont [i64]} {X : XPost} (hx : nurbsSsiInSym (x * nurbsSsiBernScale) (2 ^ 61))
    (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 62)
    (h1 : args.1 = BitVec.ofInt 64 x * BitVec.ofInt 64 nurbsSsiBernScale)
    (h2 : args.2.1 = BitVec.ofNat 64 d)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiCeilDiv (x * nurbsSsiBernScale) d), ()) m) :
    nurbsSsiCeilDivSpec args m Q X :=
  ⟨x * nurbsSsiBernScale, d, hx, hd1, hd2, h1.trans (ns_bv64_ofInt_mul _ _), h2, hQ⟩

/-! ## 3. Range Bounds for Bernstein, Patch, Ray, Krawczyk & Hint Models -/

public theorem nk_bernBound_range {d idx : Nat} {loS hiS : Int} {isMax : Bool}
    (hd : d ≤ 3) (hidx : idx ≤ d) (h0 : 0 ≤ loS) (hle : loS ≤ hiS) (hhi : hiS ≤ 16384) :
    0 ≤ nurbsSsiBernBound d idx loS hiS isMax ∧
    nurbsSsiBernBound d idx loS hiS isMax ≤ 49152 := by
  unfold nurbsSsiBernBound nurbsSsiBernScale
  by_cases hd0 : d = 0
  · simp only [hd0, ↓reduceIte]; omega
  simp only [hd0, ↓reduceIte]
  have hu : (if (!isMax) = true then loS else hiS).toNat ≤ 16384 := by
    cases isMax <;> simp <;> omega
  have hs : (if (!isMax) = true then 16384 - hiS else 16384 - loS).toNat ≤ 16384 := by
    cases isMax <;> simp <;> omega
  have hr : (if (!isMax) = true then 0 else 16383) ≤ 16383 := by cases isMax <;> simp
  have hne : (1 : Nat) ≠ 0 ∧ (2 : Nat) ≠ 0 ∧ (2 : Nat) ≠ 1 ∧
      (3 : Nat) ≠ 0 ∧ (3 : Nat) ≠ 1 ∧ (3 : Nat) ≠ 2 := by decide
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · simp only [↓reduceIte]; split <;> omega
  · simp only [hne.2.2.1, ↓reduceIte]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl <;>
      (simp only [hne.1, hne.2.1, hne.2.2.1, ↓reduceIte]; rw [nk_int_div16384]
       have := nk_mul_div16384_le hs hs hr; have := nk_mul_div16384_le hu hs hr
       have := nk_mul_div16384_le hu hu hr; omega)
  · simp only [hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
      (simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
       rw [nk_int_div16384]
       have h1 := nk_mul_div16384_le hs hs hr; have h2 := nk_mul_div16384_le hu hu hr
       have := nk_mul_div16384_le h1 hs hr; have := nk_mul_div16384_le hu h1 hr
       have := nk_mul_div16384_le h2 hs hr; have := nk_mul_div16384_le h2 hu hr; omega)

public theorem nk_foldl_add_sym {α : Type} (f : α → Int) (B : Int) (hB : 0 ≤ B) :
    ∀ (xs : List α) (acc A : Int),
      nurbsSsiInSym acc A → (∀ x, x ∈ xs → nurbsSsiInSym (f x) B) →
      nurbsSsiInSym (xs.foldl (fun a x => a + f x) acc) (A + (xs.length : Int) * B)
  | [], acc, A, hA, _ => by
    simp only [List.foldl_nil, List.length_nil]; unfold nurbsSsiInSym at *; omega
  | x :: xs, acc, A, hA, hxs => by
    simp only [List.foldl_cons, List.length_cons]; have hx := hxs x (List.Mem.head _)
    have hRec := nk_foldl_add_sym f B hB xs (acc + f x) (A + B)
      (by unfold nurbsSsiInSym at *; omega) (fun y hy => hxs y (List.Mem.tail _ hy))
    have hLen : A + B + (xs.length : Int) * B = A + ((xs.length + 1 : Nat) : Int) * B := by
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
    rwa [hLen] at hRec

public theorem nk_patchIndices_mem {du dv i j : Nat}
    (h : (i, j) ∈ nurbsSsiPatchIndices du dv) : i ≤ du ∧ j ≤ dv := by
  unfold nurbsSsiPatchIndices at h; rw [List.mem_flatMap] at h
  obtain ⟨ii, hii, hmap⟩ := h; rw [List.mem_map] at hmap
  obtain ⟨jj, hjj, heq⟩ := hmap; rw [List.mem_range] at hii hjj; cases heq; omega

public theorem nk_flatMap_len_const {α β : Type} (g : α → List β) (k : Nat)
    (hg : ∀ x, (g x).length = k) : ∀ (xs : List α), (xs.flatMap g).length = xs.length * k
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hg x,
      nk_flatMap_len_const g k hg xs]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

public theorem nk_ctrlComp_sym {pm : NurbsSsiPatchModel} {i j comp : Nat}
    (hp : NurbsSsiPatchValid pm 256 16) (hi : i ≤ pm.degU) (hj : j ≤ pm.degV) (hc : comp < 4) :
    nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) comp)
      (if comp = 3 then 16 else 256) := by
  have hpt := hp.2.2.2.2.2 i j hi hj; unfold nurbsSsiCtrlComp; unfold nurbsSsiInSym at hpt ⊢
  rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3) with rfl | rfl | rfl | rfl <;>
    simp <;> omega

public theorem nk_patchValIv_coeff_sym {pm : NurbsSsiPatchModel} {i j mode comp : Nat}
    (hp : NurbsSsiPatchValid pm 256 16) (hm : mode ≤ 2) (hc : comp < 4)
    (hi : i ≤ if mode = 1 then pm.degU - 1 else pm.degU)
    (hj : j ≤ if mode = 2 then pm.degV - 1 else pm.degV) :
    let mult : Int := if mode = 1 then (pm.degU : Int) else if mode = 2 then (pm.degV : Int) else 1
    let idx0 := i * 4 + j; let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl idx0) comp
    nurbsSsiInSym (if mode = 0 then v0 else mult * (nurbsSsiCtrlComp
      (nurbsSsiCtrlAt pm.ctrl (if mode = 1 then idx0 + 4 else idx0 + 1)) comp - v0))
      (if comp = 3 then 48 else 1536) := by
  have ⟨_, hdu1, hdu3, hdv1, hdv3, _⟩ := hp; dsimp only
  have hv0 := nk_ctrlComp_sym (i := i) (j := j) hp (by split at hi <;> omega)
    (by split at hj <;> omega) hc
  by_cases hm0 : mode = 0
  · simp only [hm0, ↓reduceIte]; unfold nurbsSsiInSym at hv0 ⊢
    by_cases hc3 : comp = 3 <;> simp only [hc3, ↓reduceIte] at hv0 ⊢ <;> omega
  · simp only [hm0, ↓reduceIte]
    let i1 := if mode = 1 then i + 1 else i; let j1 := if mode = 1 then j else j + 1
    have hi1 : i1 ≤ pm.degU := by dsimp [i1]; split at hi <;> split <;> omega
    have hj1 : j1 ≤ pm.degV := by dsimp [j1]; split at hj <;> split <;> omega
    have hIdx : (if mode = 1 then i * 4 + j + 4 else i * 4 + j + 1) = i1 * 4 + j1 := by
      dsimp [i1, j1]; split <;> omega
    rw [hIdx]; have hv1 := nk_ctrlComp_sym (i := i1) (j := j1) hp hi1 hj1 hc
    have hdS : nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i1 * 4 + j1)) comp -
        nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) comp)
        (if comp = 3 then 16 else 512) := by
      by_cases hc3 : comp = 3
      · subst hc3
        have h0w := hp.2.2.2.2.2 i j (by split at hi <;> omega) (by split at hj <;> omega)
        have h1w := hp.2.2.2.2.2 i1 j1 hi1 hj1
        simp only [nurbsSsiCtrlComp, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        unfold nurbsSsiInSym; have := h0w.2.2.2.1; have := h0w.2.2.2.2
        have := h1w.2.2.2.1; have := h1w.2.2.2.2; omega
      · simp only [hc3, ↓reduceIte] at hv0 hv1 ⊢; unfold nurbsSsiInSym at hv0 hv1 ⊢; omega
    have hmB : nurbsSsiInSym
        (if mode = 1 then (pm.degU : Int) else if mode = 2 then (pm.degV : Int) else 1) 3 := by
      unfold nurbsSsiInSym
      by_cases h1 : mode = 1
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : mode = 2 <;> simp only [h1, h2, ↓reduceIte] <;> omega
    have hp' := nk_sym_mul (by split <;> omega) hmB hdS
    unfold nurbsSsiInSym at hp' ⊢
    by_cases hc3 : comp = 3 <;> simp only [hc3, ↓reduceIte] at hp' ⊢ <;> omega

public theorem nk_patchValIv_bound {pm : NurbsSsiPatchModel} {uLoS uHiS vLoS vHiS : Int}
    {mode comp : Nat} {isMax : Bool} (hp : NurbsSsiPatchValid pm 256 16)
    (hu0 : 0 ≤ uLoS) (hu : uLoS ≤ uHiS) (huB : uHiS ≤ nurbsSsiBernScale)
    (hv0 : 0 ≤ vLoS) (hv : vLoS ≤ vHiS) (hvB : vHiS ≤ nurbsSsiBernScale)
    (hm : mode ≤ 2) (hc : comp < 4) :
    nurbsSsiInSym (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode comp isMax)
      (if comp = 3 then 120000000 else 4000000000) := by
  have ⟨_, hdu1, hdu3, hdv1, hdv3, _⟩ := hp; unfold nurbsSsiBernScale at huB hvB
  unfold nurbsSsiPatchValIv; dsimp only
  let buDeg := if mode = 1 then pm.degU - 1 else pm.degU
  let bvDeg := if mode = 2 then pm.degV - 1 else pm.degV
  let cellB : Int := if comp = 3 then 7500000 else 250000000
  apply nk_sym_mono (A := 0 + ((nurbsSsiPatchIndices buDeg bvDeg).length : Int) * cellB)
  · apply nk_foldl_add_sym (B := cellB) (hB := by dsimp only [cellB]; split <;> omega)
    · unfold nurbsSsiInSym; omega
    · rintro ⟨i, j⟩ hmem; dsimp only; have ⟨hi, hj⟩ := nk_patchIndices_mem hmem
      have hbp (im : Bool) (r : Nat) (hr : r ≤ 16383) :
          nurbsSsiInSym ((((nurbsSsiBernBound buDeg i uLoS uHiS im).toNat *
            (nurbsSsiBernBound bvDeg j vLoS vHiS im).toNat + r) / 16384 : Nat) : Int) 147456 := by
        have h1 := nk_bernBound_range (d := buDeg) (by dsimp only [buDeg]; split <;> omega)
          hi hu0 hu huB (isMax := im)
        have h2 := nk_bernBound_range (d := bvDeg) (by dsimp only [bvDeg]; split <;> omega)
          hj hv0 hv hvB (isMax := im)
        have := Nat.mul_le_mul
          (show (nurbsSsiBernBound buDeg i uLoS uHiS im).toNat ≤ 49152 by omega)
          (show (nurbsSsiBernBound bvDeg j vLoS vHiS im).toNat ≤ 49152 by omega)
        unfold nurbsSsiInSym; omega
      have hCB := nk_patchValIv_coeff_sym hp hm hc hi hj
      have hpL := nk_sym_mul (by decide : (0 : Int) ≤ 147456) hCB (hbp false 0 (by decide))
      have hpH := nk_sym_mul (by decide : (0 : Int) ≤ 147456) hCB (hbp true 16383 (by decide))
      rw [Nat.add_zero] at hpL
      have hpL' : nurbsSsiInSym _ cellB := nk_sym_mono hpL (by dsimp only [cellB]; split <;> omega)
      have hpH' : nurbsSsiInSym _ cellB := nk_sym_mono hpH (by dsimp only [cellB]; split <;> omega)
      cases isMax <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hC0 : 0 ≤ (if mode = 0 then
              nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) comp
            else (if mode = 1 then (pm.degU : Int) else if mode = 2 then (pm.degV : Int) else 1) *
              (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (if mode = 1 then i * 4 + j + 4
                else i * 4 + j + 1)) comp -
                nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) comp)) <;>
         simp only [hC0, ↓reduceIte] <;> (first | exact hpL' | exact hpH'))
  · have hLen : (nurbsSsiPatchIndices buDeg bvDeg).length ≤ 16 := by
      unfold nurbsSsiPatchIndices
      rw [nk_flatMap_len_const _ (bvDeg + 1) (fun _ => by simp), List.length_range]
      exact Nat.mul_le_mul (show buDeg + 1 ≤ 4 by dsimp only [buDeg]; split <;> omega)
        (show bvDeg + 1 ≤ 4 by dsimp only [bvDeg]; split <;> omega)
    have hMul := Int.mul_le_mul_of_nonneg_right
      (show ((nurbsSsiPatchIndices buDeg bvDeg).length : Int) ≤ 16 by omega)
      (show 0 ≤ cellB by dsimp only [cellB]; split <;> omega)
    dsimp [cellB] at hMul ⊢; by_cases hc3 : comp = 3 <;> simp only [hc3, ↓reduceIte] at hMul ⊢ <;>
      omega

public theorem nk_mid_scale {lo hi lim B : Int} {mode d : Nat}
    (hd : 1 ≤ d) (h0 : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ lim) (hB : lim * 16384 ≤ B * (d : Int)) :
    let x0 := if mode = 0 then nurbsSsiFloorDiv (lo + hi) 2 else lo
    let x1 := if mode = 0 then x0 else hi
    (0 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ lim) ∧
    (0 ≤ nurbsSsiFloorDiv (x0 * nurbsSsiBernScale) d ∧
     nurbsSsiFloorDiv (x0 * nurbsSsiBernScale) d ≤ nurbsSsiCeilDiv (x1 * nurbsSsiBernScale) d ∧
     nurbsSsiCeilDiv (x1 * nurbsSsiBernScale) d ≤ B) := by
  dsimp only; unfold nurbsSsiBernScale
  by_cases hm0 : mode = 0 <;> simp only [hm0, ↓reduceIte]
  · have hm := nk_floorDiv_range (v := lo + hi) (A := 0) (B := lim) (d := 2) (by decide)
      (by omega) (by omega)
    have h1 := nk_floorDiv_range (v := nurbsSsiFloorDiv (lo + hi) 2 * 16384) (A := 0) (B := B)
      hd (by omega) (by omega)
    have h2 := nk_ceilDiv_range (v := nurbsSsiFloorDiv (lo + hi) 2 * 16384) (A := 0) (B := B)
      hd (by omega) (by omega)
    exact ⟨⟨hm.1, Int.le_refl _, hm.2⟩, h1.1, nk_floorDiv_le_ceilDiv hd (Int.le_refl _), h2.2⟩
  · have h1 := nk_floorDiv_range (v := lo * 16384) (A := 0) (B := B) hd (by omega) (by omega)
    have h2 := nk_ceilDiv_range (v := hi * 16384) (A := 0) (B := B) hd (by omega) (by omega)
    exact ⟨⟨h0, by omega, hhi⟩, h1.1, nk_floorDiv_le_ceilDiv hd (by omega), h2.2⟩

public theorem nk_ray_box_scales {box : NurbsSsiRayBoxModel} {mode : Nat}
    (hbd1 : 1 ≤ box.boxDen) (hbd1024 : box.boxDen ≤ 1024)
    (hu0 : 0 ≤ box.uLo) (huLt : box.uLo < box.uHi) (huBd : box.uHi ≤ box.boxDen)
    (hv0 : 0 ≤ box.vLo) (hvLt : box.vLo < box.vHi) (hvBd : box.vHi ≤ box.boxDen)
    (ht0 : 0 < box.tLo) (htLt : box.tLo < box.tHi) (htBd : box.tHi ≤ 16 * box.boxDen) :
    let b := box.boxDen.toNat
    let u0 := if mode = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2 else box.uLo
    let u1 := if mode = 0 then u0 else box.uHi
    let v0 := if mode = 0 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2 else box.vLo
    let v1 := if mode = 0 then v0 else box.vHi
    let t0 := if mode = 0 then nurbsSsiFloorDiv (box.tLo + box.tHi) 2 else box.tLo
    let t1 := if mode = 0 then t0 else box.tHi
    let ul := nurbsSsiFloorDiv (u0 * nurbsSsiBernScale) b
    let uh := nurbsSsiCeilDiv (u1 * nurbsSsiBernScale) b
    let vl := nurbsSsiFloorDiv (v0 * nurbsSsiBernScale) b
    let vh := nurbsSsiCeilDiv (v1 * nurbsSsiBernScale) b
    (0 ≤ u0 ∧ u0 ≤ u1 ∧ u1 ≤ box.boxDen) ∧ (0 ≤ v0 ∧ v0 ≤ v1 ∧ v1 ≤ box.boxDen) ∧
    (0 ≤ t0 ∧ t0 ≤ t1 ∧ t1 ≤ 16 * box.boxDen) ∧
    (0 ≤ ul ∧ ul ≤ uh ∧ uh ≤ nurbsSsiBernScale) ∧ (0 ≤ vl ∧ vl ≤ vh ∧ vh ≤ nurbsSsiBernScale) ∧
    (nurbsSsiInSym (nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) b) 262144 ∧
     nurbsSsiInSym (nurbsSsiCeilDiv (t1 * nurbsSsiBernScale) b) 262144) := by
  have hbdEq : (box.boxDen.toNat : Int) = box.boxDen := Int.toNat_of_nonneg (by omega)
  have hu := nk_mid_scale (mode := mode) (B := 16384) (d := box.boxDen.toNat) (by omega)
    hu0 huLt huBd (by rw [hbdEq]; omega)
  have hv := nk_mid_scale (mode := mode) (B := 16384) (d := box.boxDen.toNat) (by omega)
    hv0 hvLt hvBd (by rw [hbdEq]; omega)
  have ht := nk_mid_scale (mode := mode) (B := 262144) (d := box.boxDen.toNat) (by omega)
    (by omega : 0 ≤ box.tLo) htLt htBd (by rw [hbdEq]; omega)
  exact ⟨hu.1, hv.1, ht.1, hu.2, hv.2,
    ⟨by unfold nurbsSsiInSym; omega, by unfold nurbsSsiInSym; omega⟩⟩

public theorem nk_rayFIv_bound {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {mode axis : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 256 16) (hr : NurbsSsiRayInputsValid ray box hint)
    (hm : mode ≤ 3) (ha : axis < 3) :
    nurbsSsiInSym (nurbsSsiRayFIv ray pm box mode axis isMax) 600000000000 := by
  rcases hr with ⟨hsc1, hsc16, hox, hoy, hoz, hdx, hdy, hdz, _, hbd1, hbd1024,
    hu0, huLt, huBd, hv0, hvLt, hvBd, ht0, htLt, htBd, _, _, _, _⟩
  let bden := box.boxDen.toNat
  let u0 := if mode = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2 else box.uLo
  let u1 := if mode = 0 then u0 else box.uHi
  let v0 := if mode = 0 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2 else box.vLo
  let v1 := if mode = 0 then v0 else box.vHi
  let t0 := if mode = 0 then nurbsSsiFloorDiv (box.tLo + box.tHi) 2 else box.tLo
  let t1 := if mode = 0 then t0 else box.tHi
  let uLoS := nurbsSsiFloorDiv (u0 * nurbsSsiBernScale) bden
  let uHiS := nurbsSsiCeilDiv (u1 * nurbsSsiBernScale) bden
  let vLoS := nurbsSsiFloorDiv (v0 * nurbsSsiBernScale) bden
  let vHiS := nurbsSsiCeilDiv (v1 * nurbsSsiBernScale) bden
  let tsLo := nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) bden
  let tsHi := nurbsSsiCeilDiv (t1 * nurbsSsiBernScale) bden
  have ⟨_, _, _, huS, hvS, htsS⟩ :=
    nk_ray_box_scales (mode := mode) hbd1 hbd1024 hu0 huLt huBd hv0 hvLt hvBd ht0 htLt htBd
  change 0 ≤ uLoS ∧ uLoS ≤ uHiS ∧ uHiS ≤ nurbsSsiBernScale at huS
  change 0 ≤ vLoS ∧ vLoS ≤ vHiS ∧ vHiS ≤ nurbsSsiBernScale at hvS
  change nurbsSsiInSym tsLo 262144 ∧ nurbsSsiInSym tsHi 262144 at htsS
  have hdaB : nurbsSsiInSym (nurbsSsiRayD ray axis) 256 := by
    unfold nurbsSsiRayD
    rcases (by omega : axis = 0 ∨ axis = 1 ∨ axis = 2) with rfl | rfl | rfl <;> simp [hdx, hdy, hdz]
  have hoaB : nurbsSsiInSym (nurbsSsiRayO ray axis) 256 := by
    unfold nurbsSsiRayO
    rcases (by omega : axis = 0 ∨ axis = 1 ∨ axis = 2) with rfl | rfl | rfl <;> simp [hox, hoy, hoz]
  have hwB (m' : Nat) (hm' : m' ≤ 2) (im : Bool) :
      nurbsSsiInSym (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS m' 3 im) 120000000 := by
    simpa using nk_patchValIv_bound hp huS.1 huS.2.1 huS.2.2 hvS.1 hvS.2.1 hvS.2.2
      (mode := m') (comp := 3) (isMax := im) hm' (by decide)
  unfold nurbsSsiRayFIv; dsimp only
  by_cases hm3 : mode = 3
  · simp only [hm3, ↓reduceIte]
    have hndB : nurbsSsiInSym (-nurbsSsiRayD ray axis) 256 := by
      unfold nurbsSsiInSym at hdaB ⊢; omega
    have hM := nk_ivMul_sym (isMax := isMax) (by decide : (0 : Int) ≤ 256)
      (hwB 0 (by decide) false) (hwB 0 (by decide) true) hndB hndB
    dsimp only [bden, u0, u1, v0, v1, t0, t1, uLoS, uHiS, vLoS, vHiS] at hM; rw [hm3] at hM
    unfold nurbsSsiInSym at hM ⊢; omega
  · simp only [hm3, ↓reduceIte]
    have hrB (im : Bool) : nurbsSsiInSym (nurbsSsiRayO ray axis * nurbsSsiBernScale +
        nurbsSsiIvMul tsLo tsHi (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) im) 72000000 := by
      have := nk_ivMul_sym (isMax := im) (by decide : (0 : Int) ≤ 256) htsS.1 htsS.2 hdaB hdaB
      unfold nurbsSsiBernScale; unfold nurbsSsiInSym at hoaB this ⊢; omega
    have hhB := nk_patchValIv_bound hp huS.1 huS.2.1 huS.2.2 hvS.1 hvS.2.1 hvS.2.2
      (mode := mode) (comp := axis) (isMax := isMax) (by omega) (by omega)
    simp only [show axis ≠ 3 by omega, ↓reduceIte] at hhB
    have hhV := nk_sym_mul (by decide : (0 : Int) ≤ 4000000000)
      (show nurbsSsiInSym ray.scaleDen 16 by unfold nurbsSsiInSym; omega) hhB
    cases isMax <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have hpH := nk_ivMul_sym (isMax := true) (by decide : (0 : Int) ≤ 72000000)
        (hwB mode (by omega) false) (hwB mode (by omega) true) (hrB false) (hrB true)
      have hcd := nk_ceilDiv_range (v := nurbsSsiIvMul
        (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode 3 false)
        (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode 3 true)
        (nurbsSsiRayO ray axis * nurbsSsiBernScale +
          nurbsSsiIvMul tsLo tsHi (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) false)
        (nurbsSsiRayO ray axis * nurbsSsiBernScale +
          nurbsSsiIvMul tsLo tsHi (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) true) true)
        (A := -528000000000) (B := 528000000000) (d := 16384) (by decide)
        (by unfold nurbsSsiInSym at hpH; omega) (by unfold nurbsSsiInSym at hpH; omega)
      dsimp only [bden, u0, u1, v0, v1, t0, t1, uLoS, uHiS, vLoS, vHiS, tsLo, tsHi] at hhV hcd
      unfold nurbsSsiInSym at hhV ⊢; omega
    · have hpL := nk_ivMul_sym (isMax := false) (by decide : (0 : Int) ≤ 72000000)
        (hwB mode (by omega) false) (hwB mode (by omega) true) (hrB false) (hrB true)
      have hfd := nk_floorDiv_range (v := nurbsSsiIvMul
        (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode 3 false)
        (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode 3 true)
        (nurbsSsiRayO ray axis * nurbsSsiBernScale +
          nurbsSsiIvMul tsLo tsHi (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) false)
        (nurbsSsiRayO ray axis * nurbsSsiBernScale +
          nurbsSsiIvMul tsLo tsHi (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) true) false)
        (A := -528000000000) (B := 528000000000) (d := 16384) (by decide)
        (by unfold nurbsSsiInSym at hpL; omega) (by unfold nurbsSsiInSym at hpL; omega)
      dsimp only [bden, u0, u1, v0, v1, t0, t1, uLoS, uHiS, vLoS, vHiS, tsLo, tsHi] at hhV hfd
      unfold nurbsSsiInSym at hhV ⊢; omega

public theorem nk_krawczykMEntry_bound {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {row col : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 256 16) (hr : NurbsSsiRayInputsValid ray box hint)
    (hrow : row < 3) (hcol : col < 3) :
    nurbsSsiInSym (nurbsSsiKrawczykMEntry ray pm box hint row col isMax) 8000000000000000 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyD1, hyD1024, hyAll⟩ := hr
  have ht (k : Nat) (hk : k < 3) := nk_ivMul_sym (isMax := !isMax)
    (by decide : (0 : Int) ≤ 600000000000) (hyAll (row * 3 + k) (by omega))
    (hyAll (row * 3 + k) (by omega))
    (nk_rayFIv_bound hp hr (mode := col + 1) (axis := k) (isMax := false) (by omega) hk)
    (nk_rayFIv_bound hp hr (mode := col + 1) (axis := k) (isMax := true) (by omega) hk)
  have ht0 := ht 0 (by decide); have ht1 := ht 1 (by decide); have ht2 := ht 2 (by decide)
  unfold nurbsSsiKrawczykMEntry nurbsSsiBernScale; unfold nurbsSsiInSym at ht0 ht1 ht2 ⊢
  dsimp only; split <;> omega

public theorem nk_krawczykYfEntry_bound {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {row : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 256 16) (hr : NurbsSsiRayInputsValid ray box hint)
    (hrow : row < 3) :
    nurbsSsiInSym (nurbsSsiKrawczykYfEntry ray pm box hint row isMax) 8000000000000000 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyAll⟩ := hr
  have ht (k : Nat) (hk : k < 3) := nk_ivMul_sym (isMax := isMax)
    (by decide : (0 : Int) ≤ 600000000000) (hyAll (row * 3 + k) (by omega))
    (hyAll (row * 3 + k) (by omega))
    (nk_rayFIv_bound hp hr (mode := 0) (axis := k) (isMax := false) (by decide) hk)
    (nk_rayFIv_bound hp hr (mode := 0) (axis := k) (isMax := true) (by decide) hk)
  have ht0 := ht 0 (by decide); have ht1 := ht 1 (by decide); have ht2 := ht 2 (by decide)
  unfold nurbsSsiKrawczykYfEntry; unfold nurbsSsiInSym at ht0 ht1 ht2 ⊢; dsimp only; omega

public theorem nk_foldl_minmax_sym (isMax : Bool) (B : Int) :
    ∀ (xs : List Int) (v0 : Int),
      nurbsSsiInSym v0 B → (∀ x, x ∈ xs → nurbsSsiInSym x B) →
      nurbsSsiInSym (xs.foldl (fun acc v =>
        if !isMax then (if v < acc then v else acc) else (if acc < v then v else acc)) v0) B
  | [], _, hv0, _ => hv0
  | x :: xs, v0, hv0, hxs => by
    simp only [List.foldl_cons]; have hx := hxs x (List.Mem.head _)
    apply nk_foldl_minmax_sym isMax B xs _ _ (fun y hy => hxs y (List.Mem.tail _ hy))
    cases isMax <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      split <;> assumption

public theorem nk_patchAxisBound_bound {pm : NurbsSsiPatchModel} {axis : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 256 16) (ha : axis < 3) :
    nurbsSsiInSym (nurbsSsiPatchAxisBound pm axis isMax) 262144 := by
  unfold nurbsSsiPatchAxisBound; dsimp only
  have hall : ∀ v, v ∈ (nurbsSsiPatchIndices pm.degU pm.degV).map (fun (i, j) =>
      let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
      let num := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale
      if !isMax then nurbsSsiFloorDiv num pt.w.toNat else nurbsSsiCeilDiv num pt.w.toNat) →
      nurbsSsiInSym v 262144 := by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨⟨i, j⟩, hmem, rfl⟩ := hv
    have ⟨hi, hj⟩ := nk_patchIndices_mem hmem; have hpt := hp.2.2.2.2.2 i j hi hj
    have hc := nk_ctrlComp_sym hp hi hj (by omega : axis < 4)
    simp only [show axis ≠ 3 by omega, ↓reduceIte] at hc
    have hw1 : 1 ≤ (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat := by omega
    have hB1 : 262144 ≤ 262144 * ((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat : Int) := by
      simpa [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
        (show (1 : Int) ≤ ((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat : Int) by omega)
        (by decide : (0 : Int) ≤ 262144)
    have hB2 := Int.neg_mul 262144 ((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat : Int)
    unfold nurbsSsiAabbScale; unfold nurbsSsiInSym at hc ⊢
    cases isMax
    · exact nk_floorDiv_range hw1 (by omega) (by omega)
    · exact nk_ceilDiv_range hw1 (by omega) (by omega)
  cases hL : (nurbsSsiPatchIndices pm.degU pm.degV).map (fun (i, j) =>
      let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
      let num := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale
      if !isMax then nurbsSsiFloorDiv num pt.w.toNat else nurbsSsiCeilDiv num pt.w.toNat) with
  | nil => simp [nurbsSsiInSym]
  | cons v0 vs =>
    exact nk_foldl_minmax_sym isMax 262144 vs v0 (hall v0 (hL ▸ List.Mem.head _))
      (fun x hx => hall x (hL ▸ List.Mem.tail _ hx))

public theorem nk_hintDet_bound {hint : NurbsSsiHintModel}
    (hy : ∀ k, k < 9 → nurbsSsiInSym (nurbsSsiHintAt hint k) 4096) :
    nurbsSsiInSym (nurbsSsiHintDet hint) 500000000000 := by
  unfold nurbsSsiHintDet; dsimp only
  have hmc (a b c d : Nat) (ha : a < 9) (hb : b < 9) (hc : c < 9) (hd : d < 9) :
      nurbsSsiInSym (nurbsSsiHintAt hint a * nurbsSsiHintAt hint b -
        nurbsSsiHintAt hint c * nurbsSsiHintAt hint d) 33554432 := by
    have := nk_sym_mul (by decide : (0 : Int) ≤ 4096) (hy a ha) (hy b hb)
    have := nk_sym_mul (by decide : (0 : Int) ≤ 4096) (hy c hc) (hy d hd)
    unfold nurbsSsiInSym at *; omega
  have := nk_sym_mul (by decide : (0 : Int) ≤ 33554432) (hy 0 (by decide))
    (hmc 4 8 5 7 (by decide) (by decide) (by decide) (by decide))
  have := nk_sym_mul (by decide : (0 : Int) ≤ 33554432) (hy 1 (by decide))
    (hmc 3 8 5 6 (by decide) (by decide) (by decide) (by decide))
  have := nk_sym_mul (by decide : (0 : Int) ≤ 33554432) (hy 2 (by decide))
    (hmc 3 7 4 6 (by decide) (by decide) (by decide) (by decide))
  unfold nurbsSsiInSym at *; omega

#assert_std3 nk_sle0_iff
#assert_std3 nk_sle0_r_iff
#assert_std3 nk_slt0_l_iff
#assert_std3 nk_slt0_r_iff
#assert_std3 nk_lt0_t
#assert_std3 nk_lt0_f
#assert_std3 nk_gt0_t
#assert_std3 nk_gt0_f
#assert_std3 nk_le0_t
#assert_std3 nk_le0_f
#assert_std3 nk_slt_t
#assert_std3 nk_slt_f
#assert_std3 nk_sle_t
#assert_std3 nk_sle_f
#assert_std3 nk_neg_ofInt
#assert_std3 nk_ofInt_toNat
#assert_std3 nk_add_ofNat
#assert_std3 nk_mul_ofNat
#assert_std3 nk_sub_ofNat
#assert_std3 nk_shr_ofNat
#assert_std3 nk_shl_ofNat
#assert_std3 nk_ofNat_toNat_eq
#assert_std3 nk_add1_toNat
#assert_std3 nk_pack16
#assert_std3 nk_unpack16_hi
#assert_std3 nk_unpack16_lo
#assert_std3 nk_unpack2_hi
#assert_std3 nk_unpack2_lo
#assert_std3 nk_patch_ctrl_addr
#assert_std3 nk_hint_addr
#assert_std3 nk_hint_row_addr
#assert_std3 nk_foldl_flatMap_range
#assert_std3 nk_foldl_range_step
#assert_std3 nk_foldl_range3
#assert_std3 nk_sym_mono
#assert_std3 nk_sym_mul
#assert_std3 nk_ivMul_sym
#assert_std3 nk_ivMul_spec_of_sym
#assert_std3 nk_slt_mul_iff
#assert_std3 nk_floorDiv_range
#assert_std3 nk_ceilDiv_range
#assert_std3 nk_floorDiv_le_ceilDiv
#assert_std3 nk_int_div16384
#assert_std3 nk_int_mul_ofNat
#assert_std3 nk_mul_div16384_le
#assert_std3 nk_floor2_spec
#assert_std3 nk_floorS_spec
#assert_std3 nk_ceilS_spec
#assert_std3 nk_bernBound_range
#assert_std3 nk_foldl_add_sym
#assert_std3 nk_patchIndices_mem
#assert_std3 nk_flatMap_len_const
#assert_std3 nk_ctrlComp_sym
#assert_std3 nk_patchValIv_coeff_sym
#assert_std3 nk_patchValIv_bound
#assert_std3 nk_mid_scale
#assert_std3 nk_ray_box_scales
#assert_std3 nk_rayFIv_bound
#assert_std3 nk_krawczykMEntry_bound
#assert_std3 nk_krawczykYfEntry_bound
#assert_std3 nk_foldl_minmax_sym
#assert_std3 nk_patchAxisBound_bound
#assert_std3 nk_hintDet_bound
end LeanQbe.T.Examples.BRep.Proofs
