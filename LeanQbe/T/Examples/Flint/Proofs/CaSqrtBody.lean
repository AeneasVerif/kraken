/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proofs for Calcium Conjugation & Mpoly Evaluation
(`Flint/Proofs/CaSqrtBody.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_conj_ext_gen` (Fn 29) and `ca_eval_mpoly_ca` (Fn 30).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem cr_two_eq : (2 : CReal) = CReal.ofRat 2 := rfl
private theorem cr_two_ne_zero : (2 : CReal) ≠ 0 := by rw [cr_two_eq]; exact cr_ofRat_two_pos.2.symm
private theorem sq_nat_rat_ne_zero {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (Rat.natCast_pos.mpr h)
private theorem sq_ofNat_lt58 {n : Nat} (h : n < 2 ^ 58) : (BitVec.ofNat 64 n).toNat = n :=
  fk_ofNat58 h
private theorem sq_ofNat_le_lt58 {k n : Nat} (h1 : k ≤ n) (h2 : n < 2 ^ 58) :
    (BitVec.ofNat 64 k).toNat = k := fk_ofNat_le58 h1 h2
private theorem sq_add1_lt58 {k n : Nat} (h1 : k < n) (h2 : n < 2 ^ 58) : k + 1 < 2 ^ 64 :=
  fk_lt64_58 (Nat.lt_of_le_of_lt h1 h2)
private theorem sq_mul8_lt64 {n : Nat} (h : n < 2 ^ 58) : 8 * n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem sq_bv_sub1_eq {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 58) :
    BitVec.ofNat 64 n - 1 = BitVec.ofNat 64 (n - 1) := bv64_ofNat_sub_one h1 (fk_lt64_58 h2)
private theorem sq_bv_add1_eq {k n : Nat} (h1 : k < n) (h2 : n < 2 ^ 58) :
    BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) :=
  bv64_ofNat_add_one (fk_lt64_58 (Nat.lt_trans h1 h2))
private theorem cc_zero_add_p (z : CComplex) : CComplex.cAdd (0, 0) z = z := CComplex.zero_cAdd z
private theorem cc_mul_zero_p (z : CComplex) :
    CComplex.cMul z (0, 0) = (0, 0) := CComplex.cMul_zero z
private theorem cc_mul_one_p (z : CComplex) : CComplex.cMul z (1, 0) = z := CComplex.cMul_one z
private theorem cc_one_mul_p (z : CComplex) : CComplex.cMul (1, 0) z = z := CComplex.one_cMul z
private theorem sq_mod2_succ_iff (i : Nat) : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by
  rw [Nat.add_mod]; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> decide
private theorem sq_mul_lt_mul_add {i v m nv : Nat} (hi : i < m) (hv : v < nv) :
    i * nv + v < m * nv := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv (i * nv)) (fk_row_le hi)
private theorem sq_align8_8n {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 58) :
    ((if (BitVec.ofNat 64 (8 * n)).toNat = 0 then 8
      else (BitVec.ofNat 64 (8 * n)).toNat) + 7) / 8 * 8 = 8 * n := by
  rw [fk_ofNat64 (sq_mul8_lt64 hlt)]
  simp only [Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 8) h1), ↓reduceIte]
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]
private theorem sq_cadd_cancel_mid (a b c : CReal) : a + b + (-b + c) = a + c := by
  rw [CReal.add_assoc, ← CReal.add_assoc b, CReal.add_neg_cancel, CReal.zero_add]
private theorem sq_cadd_cancel_neg_mid (a b c : CReal) : a + -b + (b + c) = a + c := by
  rw [CReal.add_assoc, ← CReal.add_assoc (-b), CReal.neg_add_cancel, CReal.zero_add]

public section

/-! ## 1. Shared Conjugation, Field & Mpoly Helpers -/

theorem bv64_mul_4_eq (n : Nat) : BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_96_eq (n : Nat) : BitVec.ofNat 64 n * 96#64 = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96#64 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_add_uncond (a b c : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem bv64_and_one_eq_zero_iff (j : Nat) :
    (BitVec.ofNat 64 j &&& 1#64) = 0#64 ↔ j % 2 = 0 := by
  constructor
  · intro h; have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_zero,
      show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
      show (0#64 : BitVec 64).getLsbD 0 = false from rfl, Bool.and_true] at h0
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · exact h2
    · rw [h2] at h0; simp at h0
  · intro h; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    rw [Nat.mod_mod_of_dvd j ⟨2 ^ 63, by decide⟩, h]

theorem caArbIsExactZero_contains_eq {v : ArbVal} {r : CReal}
    (hZ : caArbIsExactZero v = true) (hC : v.contains r) : r = 0 := by
  cases v with
  | indet => simp [caArbIsExactZero] at hZ
  | ball b =>
    simp only [caArbIsExactZero, decide_eq_true_eq] at hZ; rcases hZ with ⟨hm, hr⟩
    simp only [ArbVal.contains, CReal.inBall, hm, hr, Rat.sub_self, Rat.add_zero,
      CReal.ofRat_zero] at hC
    exact CReal.le_antisymm hC.2 hC.1

theorem caAcbIsReal_contains_im_zero {v : AcbVal} {z : CComplex}
    (hR : caAcbIsReal v = true) (hC : v.contains z) : z.2 = 0 :=
  caArbIsExactZero_contains_eq hR hC.2

theorem creal_mul_eq_zero_sq {a b : CReal} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  CReal.mul_eq_zero_iff.mp h

theorem evalZPolyC_one_zero_one_roots_sq {z : CComplex}
    (h : evalZPolyC [1, 0, 1] z = (0, 0)) : z = (0, 1) ∨ z = (0, -1) := by
  simp only [evalZPolyC, Rat.intCast_one, Rat.intCast_zero, CReal.ofRat_one, CReal.ofRat_zero] at h
  have hr : (1 : CReal) + (z.1 * z.1 - z.2 * z.2) = 0 := by
    have h1 := congrArg Prod.fst h
    simpa only [CComplex.cAdd, CComplex.cMul, CReal.mul_zero, CReal.add_zero, CReal.zero_add,
      CReal.sub_zero, CReal.mul_one] using h1
  have hi : z.1 * z.2 + z.2 * z.1 = 0 := by
    have h2 := congrArg Prod.snd h
    simpa only [CComplex.cAdd, CComplex.cMul, CReal.mul_zero, CReal.add_zero, CReal.zero_add,
      CReal.sub_zero, CReal.mul_one] using h2
  have hx0 : z.1 = 0 := by
    apply Classical.byContradiction; intro hne
    have h2x : (2 : CReal) * z.1 ≠ 0 :=
      fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim cr_two_ne_zero hne
    have hy0 : z.2 = 0 := (creal_mul_eq_zero_sq (by
      rw [cr_two_eq, cr_two_mul, CReal.add_mul,
        show z.1 * z.2 + z.1 * z.2 = z.1 * z.2 + z.2 * z.1 by ac_rfl, hi])).resolve_left h2x
    rw [hy0, CReal.mul_zero, CReal.sub_zero] at hr
    have hge1 : (1 : CReal) ≤ 1 + z.1 * z.1 := cr_self_le_add (CReal.sq_nonneg z.1)
    rw [hr] at hge1; exact CReal.zero_lt_one.2 (CReal.le_antisymm CReal.zero_lt_one.1 hge1)
  rw [hx0, CReal.mul_zero, CReal.zero_sub] at hr
  have hy2 : (z.2 - 1) * (z.2 + 1) = 0 := by
    rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_one, CReal.one_mul, CReal.mul_one,
      CReal.sub_eq_add_neg, CReal.neg_add, sq_cadd_cancel_mid]
    have hneg := congrArg Neg.neg hr
    rwa [CReal.neg_add, CReal.neg_neg, CReal.neg_zero, CReal.add_comm] at hneg
  rcases creal_mul_eq_zero_sq hy2 with h1 | h2
  · exact Or.inl (CComplex.ext hx0 (CReal.sub_eq_zero_iff.mp h1))
  · have h3 := congrArg (· + -1) h2
    rw [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] at h3
    exact Or.inr (CComplex.ext hx0 h3)

theorem cmpInt64_eq_zero_iff_sq {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b :=
  cmpInt64_eq_zero_iff_kit a b

theorem bigInt_denotes_zero_iff_sq {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  refine ⟨fun heq => bigInt_denotes_one_eq_zero (heq ▸ hd), fun hz => ?_⟩; subst hz
  rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
  · rw [heq]; unfold encodeInline; decide
  · exact absurd (by unfold isInlineInt; decide) hni

private theorem bigInt_denotes_one_sq {st : PoolState} : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; decide, by unfold encodeInline; decide⟩
private theorem bigInt_denotes_neg_one_sq {st : PoolState} :
    BigInt.Denotes st 0xFFFFFFFFFFFFFFFF#64 (-1) :=
  Or.inl ⟨by unfold isInlineInt; decide, by unfold encodeInline; decide⟩

private theorem bigRat_mkNorm_eq_ofRat_div_sq (n d : Int) (hd : d ≠ 0) :
    BigRat.mkNorm n d hd = BigRat.ofRat ((n : Rat) / (d : Rat)) := by
  have h1 := BigRat.toRat_mkNorm n d hd; rw [Rat.divInt_eq_div n d] at h1
  have h3 : BigRat.ofRat (BigRat.mkNorm n d hd).toRat = BigRat.mkNorm n d hd := by
    cases BigRat.mkNorm n d hd; rfl
  rw [← h1, h3]

private theorem zPolyIsNormal_quad_c2_ne {c0 c1 c2 : Int} (hn : zPolyIsNormal [c0, c1, c2]) :
    c2 ≠ 0 := by
  intro h0; subst h0
  by_cases h1 : c1 = 0 <;> by_cases h2 : c0 = 0 <;>
    simp [zPolyIsNormal, zPolyNormalise, h1, h2] at hn

theorem caExtArrayAt_split_elem_sq {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaExtArrayAt] at h1; exact ⟨_, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩)⟩

theorem caFieldArrayAt_split_elem_sq {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1; exact ⟨_, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩)⟩

theorem cConj_unit_circle {z : CComplex} (h : z.1 * z.1 + z.2 * z.2 = 1) :
    z ≠ (0, 0) ∧ caComplexInv z = CComplex.cConj z := by
  refine ⟨fun h0 => by
    rw [h0] at h; dsimp only at h; rw [CReal.mul_zero, CReal.add_zero] at h
    exact CReal.zero_lt_one.2 h, ?_⟩
  unfold caComplexInv CComplex.cConj; dsimp only; rw [h, CReal.inv_one]
  exact CComplex.ext (CReal.mul_one z.1) (CReal.mul_one (-z.2))

private theorem cConj_evalZPolyC (p : FmpzPoly) (z : CComplex) :
    CComplex.cConj (evalZPolyC p z) = evalZPolyC p (CComplex.cConj z) := by
  induction p with
  | nil => simp only [evalZPolyC, CComplex.cConj]; exact CComplex.ext rfl CReal.neg_zero
  | cons c cs ih =>
    simp only [evalZPolyC]; rw [← ih]
    apply CComplex.ext <;> dsimp only [CComplex.cConj, CComplex.cAdd, CComplex.cMul]
    · rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
    · rw [CReal.zero_add, CReal.zero_add, CReal.neg_add, CReal.neg_mul, CReal.mul_neg]

private theorem caArbNeg_caArbNeg (v : ArbVal) : caArbNeg (caArbNeg v) = v := by
  cases v with
  | indet => rfl
  | ball b => simp only [caArbNeg]; congr 1; cases b; simp only [Rat.neg_neg]

private theorem arbVal_contains_caArbNeg {v : ArbVal} {r : CReal} (h : v.contains r) :
    (caArbNeg v).contains (-r) := by
  cases v with
  | indet => trivial
  | ball b =>
    rcases h with ⟨hl, hu⟩
    constructor
    · rw [show CReal.ofRat (-b.mid - b.rad) = -CReal.ofRat (b.mid + b.rad) by
        rw [← CReal.ofRat_neg, Rat.neg_add, ← Rat.sub_eq_add_neg]]
      exact CReal.neg_le_neg hu
    · rw [show CReal.ofRat (-b.mid + b.rad) = -CReal.ofRat (b.mid - b.rad) by
        rw [← CReal.ofRat_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]]
      exact CReal.neg_le_neg hl

private theorem caQqbarQSep_conj {P : FmpzPoly} {z : CComplex} {b : AcbVal}
    (hs : CaQqbarQSep P z b) : CaQqbarQSep P (CComplex.cConj z) (b.1, caArbNeg b.2) := by
  refine ⟨⟨hs.1.1, arbVal_contains_caArbNeg hs.1.2⟩, fun w hw hroot => ?_⟩
  have hcw : b.contains (CComplex.cConj w) :=
    ⟨hw.1, by have h2 := arbVal_contains_caArbNeg hw.2; rwa [caArbNeg_caArbNeg] at h2⟩
  have hrcw : evalZPolyC P (CComplex.cConj w) = (0, 0) := by
    rw [← cConj_evalZPolyC, hroot]; exact CComplex.ext rfl CReal.neg_zero
  have heq := hs.2 (CComplex.cConj w) hcw hrcw
  rw [← heq]; exact CComplex.ext rfl (CReal.neg_neg w.2).symm

private theorem quad_nonreal_conj_eq_trace_sub {c0 c1 c2 : Int} {z : CComplex}
    (hc2 : c2 ≠ 0) (hy : z.2 ≠ 0) (hroot : evalZPolyC [c0, c1, c2] z = (0, 0)) :
    CComplex.cSub (CReal.ofRat ((-c1 : Rat) / (c2 : Rat)), 0) z = CComplex.cConj z := by
  have him : z.2 * (CReal.ofRat (c1 : Rat) + (2 : CReal) * CReal.ofRat (c2 : Rat) * z.1) = 0 := by
    have h2 := congrArg Prod.snd hroot
    simp only [evalZPolyC, CComplex.cAdd, CComplex.cMul, CReal.mul_zero,
      CReal.add_zero, CReal.zero_add, CReal.sub_zero] at h2
    rw [cr_two_eq, cr_two_mul, CReal.add_mul, CReal.mul_add, CReal.mul_add]
    rw [show z.2 * CReal.ofRat (c1 : Rat) +
        (z.2 * (CReal.ofRat (c2 : Rat) * z.1) + z.2 * (CReal.ofRat (c2 : Rat) * z.1)) =
        z.1 * (z.2 * CReal.ofRat (c2 : Rat)) +
        z.2 * (CReal.ofRat (c1 : Rat) + z.1 * CReal.ofRat (c2 : Rat)) by
      rw [CReal.mul_add]; ac_rfl]
    exact h2
  have hlin : CReal.ofRat (c1 : Rat) + (2 : CReal) * CReal.ofRat (c2 : Rat) * z.1 = 0 :=
    (creal_mul_eq_zero_sq him).resolve_left hy
  have hc2Q : (c2 : Rat) ≠ 0 := fun h => hc2 (by have := congrArg Rat.num h; simpa using this)
  have hc2R : CReal.ofRat (c2 : Rat) ≠ 0 := fun h =>
    hc2Q ((CReal.ofRat_inj (p := (c2 : Rat)) (q := 0)).mp (by simpa [CReal.ofRat_zero] using h))
  have htrMul : CReal.ofRat (c2 : Rat) * CReal.ofRat ((-c1 : Rat) / (c2 : Rat)) =
      -CReal.ofRat (c1 : Rat) := by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_neg]; congr 1
    rw [Rat.div_def, Rat.mul_comm (c2 : Rat), Rat.mul_assoc, Rat.inv_mul_cancel _ hc2Q, Rat.mul_one]
  have hdiff0 : CReal.ofRat (c2 : Rat) *
      (CReal.ofRat ((-c1 : Rat) / (c2 : Rat)) - z.1 - z.1) = 0 := by
    have h1 : CReal.ofRat (c2 : Rat) * (CReal.ofRat ((-c1 : Rat) / (c2 : Rat)) - z.1 - z.1) =
        CReal.ofRat (c2 : Rat) * CReal.ofRat ((-c1 : Rat) / (c2 : Rat)) -
          (2 : CReal) * CReal.ofRat (c2 : Rat) * z.1 := by
      rw [cr_two_eq, cr_two_mul, CReal.add_mul, CReal.mul_sub, CReal.mul_sub,
        CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add]
      ac_rfl
    rw [h1, htrMul, CReal.sub_eq_add_neg, ← CReal.neg_add, hlin, CReal.neg_zero]
  have hre : CReal.ofRat ((-c1 : Rat) / (c2 : Rat)) - z.1 = z.1 :=
    CReal.sub_eq_zero_iff.mp ((creal_mul_eq_zero_sq hdiff0).resolve_left hc2R)
  exact CComplex.ext hre (CReal.zero_sub z.2)

private theorem cComplex_normSq_pow (z : CComplex) :
    ∀ n : Nat, (caComplexPow z n).1 * (caComplexPow z n).1 +
      (caComplexPow z n).2 * (caComplexPow z n).2 = CReal.pow (z.1 * z.1 + z.2 * z.2) n
  | 0 => by simp only [caComplexPow, CReal.pow, CReal.mul_one, CReal.mul_zero, CReal.add_zero]
  | n + 1 => by
    simp only [caComplexPow, CReal.pow]
    have hns := CComplex.normSq_cMul (caComplexPow z n) z
    unfold CComplex.normSq at hns
    rw [hns, cComplex_normSq_pow z n, CReal.mul_comm]

private theorem unit_circle_of_pow_eq_pm_one {z : CComplex} {n : Nat} (hn : 1 ≤ n)
    (h : caComplexPow z n = (1, 0) ∨ caComplexPow z n = (-1, 0)) :
    z.1 * z.1 + z.2 * z.2 = 1 := by
  have hlt1 : ∀ {a : CReal} {k : Nat}, 0 ≤ a → a < 1 → 1 ≤ k → CReal.pow a k < 1 := by
    intro a k ha hlt hk; induction k with
    | zero => exact nomatch hk
    | succ m ih =>
      cases m with
      | zero => simpa only [CReal.pow, CReal.mul_one] using hlt
      | succ m' =>
        have h1 : a * CReal.pow a (m' + 1) ≤ a * 1 :=
          CReal.mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m')).1 ha
        rw [CReal.mul_one] at h1
        exact cr_lt_of_le_of_lt h1 hlt
  have hgt1 : ∀ {a : CReal} {k : Nat}, 1 < a → 1 ≤ k → 1 < CReal.pow a k := by
    intro a k hgt hk; induction k with
    | zero => exact nomatch hk
    | succ m ih =>
      cases m with
      | zero => simpa only [CReal.pow, CReal.mul_one] using hgt
      | succ m' =>
        have h1 : a * 1 ≤ a * CReal.pow a (m' + 1) :=
          CReal.mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m')).1
            (CReal.le_trans CReal.zero_lt_one.1 hgt.1)
        rw [CReal.mul_one] at h1
        exact cr_lt_of_lt_of_le hgt h1
  have hnn : (0 : CReal) ≤ z.1 * z.1 + z.2 * z.2 :=
    CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
  have hpow : CReal.pow (z.1 * z.1 + z.2 * z.2) n = 1 := by
    rw [← cComplex_normSq_pow]; rcases h with h1 | h1 <;> rw [h1]
    · dsimp only; rw [CReal.mul_one, CReal.mul_zero, CReal.add_zero]
    · dsimp only; rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.mul_one, CReal.mul_zero,
        CReal.add_zero]
  rcases CReal.le_total (z.1 * z.1 + z.2 * z.2) 1 with hle | hge
  · by_cases heq : z.1 * z.1 + z.2 * z.2 = 1
    · exact heq
    · exact absurd hpow (hlt1 hnn ⟨hle, heq⟩ hn).2
  · by_cases heq : 1 = z.1 * z.1 + z.2 * z.2
    · exact heq.symm
    · exact absurd hpow.symm (hgt1 ⟨hge, heq⟩ hn).2

private theorem evalZPolyC_zeros_append_one (z : CComplex) :
    ∀ l : List Int, (∀ c ∈ l, c = 0) → evalZPolyC (l ++ [1]) z = caComplexPow z l.length
  | [], _ => by
    simp only [List.nil_append, evalZPolyC, List.length_nil, caComplexPow, Rat.intCast_one,
      CReal.ofRat_one]
    exact CComplex.ext
      (by simp only [CComplex.cAdd, CComplex.cMul, CReal.mul_zero, CReal.sub_zero, CReal.add_zero])
      (by simp only [CComplex.cAdd, CComplex.cMul, CReal.mul_zero, CReal.add_zero])
  | c :: rest, hall => by
    have hc0 : c = 0 := hall c (List.mem_cons_self ..)
    have hih := evalZPolyC_zeros_append_one z rest (fun u hu => hall u (List.mem_cons_of_mem c hu))
    simp only [List.cons_append, evalZPolyC, hc0, Rat.intCast_zero, CReal.ofRat_zero, hih,
      List.length_cons, caComplexPow]
    rw [cc_zero_add_p, CComplex.cMul_comm]

private theorem evalZPolyC_all_one_mul (z : CComplex) :
    ∀ l : List Int, (∀ c ∈ l, c = 1) →
      CComplex.cMul (CComplex.cSub (1, 0) z) (evalZPolyC l z) =
        CComplex.cSub (1, 0) (caComplexPow z l.length)
  | [], _ => by
    simp only [evalZPolyC, List.length_nil, caComplexPow, cc_mul_zero_p]
    exact CComplex.ext (CReal.sub_self 1).symm (CReal.sub_self 0).symm
  | c :: rest, hall => by
    have hc1 : c = 1 := hall c (List.mem_cons_self ..)
    have hih := evalZPolyC_all_one_mul z rest (fun u hu => hall u (List.mem_cons_of_mem c hu))
    simp only [evalZPolyC, hc1, Rat.intCast_one, CReal.ofRat_one, List.length_cons, caComplexPow]
    rw [CComplex.cMul_cAdd, cc_mul_one_p, ← CComplex.cMul_assoc,
      CComplex.cMul_comm (CComplex.cSub (1, 0) z) z, CComplex.cMul_assoc, hih,
      CComplex.cMul_cSub, cc_mul_one_p, CComplex.cMul_comm z (caComplexPow z rest.length)]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cSub]
    · rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, sq_cadd_cancel_neg_mid]
    · rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, sq_cadd_cancel_neg_mid]

private theorem evalZPolyC_alt_one_mul (z : CComplex) :
    ∀ (l : List Int) (s : Int),
      (∀ i (hi : i < l.length), l[i]'hi = if i % 2 = 0 then s else -s) →
      CComplex.cMul (CComplex.cAdd (1, 0) z) (evalZPolyC l z) =
        CComplex.cMul (CReal.ofRat (s : Rat), 0)
          (CComplex.cSub (1, 0) (caComplexPow (caCNeg z) l.length))
  | [], s, _ => by
    simp only [evalZPolyC, List.length_nil, caComplexPow, cc_mul_zero_p]
    have hsub : CComplex.cSub ((1 : CReal), 0) (1, 0) = (0, 0) :=
      CComplex.ext (CReal.sub_self 1) (CReal.sub_self 0)
    rw [hsub, cc_mul_zero_p]
  | c :: rest, s, hall => by
    have hcs : c = s := by
      have h0 := hall 0 (Nat.succ_pos _)
      simp only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte] at h0; exact h0
    have hrest : ∀ i (hi : i < rest.length), rest[i]'hi = if i % 2 = 0 then -s else -(-s) := by
      intro i hi; have h := hall (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.getElem_cons_succ] at h
      rw [h]; by_cases hp : i % 2 = 0 <;> simp [hp, sq_mod2_succ_iff i]
    have hih := evalZPolyC_alt_one_mul z rest (-s) hrest
    simp only [evalZPolyC, hcs, List.length_cons, caComplexPow]
    have hnegS : (CReal.ofRat ((-s : Int) : Rat), (0 : CReal)) =
        CComplex.cNeg (CReal.ofRat (s : Rat), 0) :=
      CComplex.ext (by dsimp only [CComplex.cNeg]; rw [Rat.intCast_neg, CReal.ofRat_neg])
        CReal.neg_zero.symm
    rw [hnegS] at hih
    rw [CComplex.cMul_cAdd, ← CComplex.cMul_assoc,
      CComplex.cMul_comm (CComplex.cAdd (1, 0) z) z, CComplex.cMul_assoc, hih,
      CComplex.cNeg_cMul, CComplex.cMul_cNeg, ← CComplex.cMul_assoc,
      CComplex.cMul_comm z (CReal.ofRat (s : Rat), 0), CComplex.cMul_assoc,
      ← CComplex.cMul_cNeg, CComplex.cMul_comm (CComplex.cAdd (1, 0) z),
      ← CComplex.cMul_cAdd]
    congr 1
    have hnegZ : caCNeg z = CComplex.cNeg z := rfl
    rw [CComplex.cMul_cSub, cc_mul_one_p, hnegZ, CComplex.cMul_cNeg,
      CComplex.cMul_comm (caComplexPow (CComplex.cNeg z) rest.length) z]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cSub, CComplex.cNeg] <;>
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
        sq_cadd_cancel_mid]

private theorem evalZPolyC_unit_circle {P : FmpzPoly} {z : CComplex}
    (hlen : 3 ≤ P.length) (hroot : evalZPolyC P z = (0, 0))
    (hd : P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hlen) (by decide)) = 1)
    (h0 : P[0]'(Nat.lt_of_lt_of_le (by decide) hlen) = 1 ∨
          P[0]'(Nat.lt_of_lt_of_le (by decide) hlen) = -1)
    (hform :
      (∀ j (hj : j < P.length), 0 < j → j + 1 < P.length → P[j]'hj = 0) ∨
      (∀ j (hj : j < P.length), P[j]'hj = 1) ∨
      (∀ j (hj : j < P.length), P[j]'hj = if j % 2 = 0 then 1 else -1)) :
    z.1 * z.1 + z.2 * z.2 = 1 := by
  have hp1 : 1 ≤ P.length := Nat.le_trans (by decide) hlen
  rcases hform with hmid | hone | halt
  · cases P with
    | nil => exact absurd hlen (by decide)
    | cons c0 rest =>
      have hrl : 2 ≤ rest.length := Nat.le_of_succ_le_succ hlen
      have hrp : 1 ≤ rest.length := Nat.le_trans (by decide) hrl
      have hrm_lt : rest.length - 1 < rest.length := Nat.sub_lt hrp (by decide)
      have hrm_le : rest.length - 1 ≤ rest.length := Nat.sub_le _ 1
      have h3 : rest[rest.length - 1]'hrm_lt = 1 := by
        have hidx : (c0 :: rest).length - 1 = (rest.length - 1) + 1 := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          exact (Nat.sub_add_cancel hrp).symm
        have hhd : (c0 :: rest)[(rest.length - 1) + 1]'(Nat.succ_lt_succ hrm_lt) = 1 := by
          simpa only [hidx] using hd
        simpa only [List.getElem_cons_succ] using hhd
      have hsp : rest = rest.take (rest.length - 1) ++ [1] := by
        have h1 := (List.take_append_drop (rest.length - 1) rest).symm
        have h2 : rest.drop (rest.length - 1) = [rest[rest.length - 1]'hrm_lt] := by
          rw [List.drop_eq_getElem_cons hrm_lt,
            List.drop_of_length_le (Nat.le_of_eq (Nat.sub_add_cancel hrp).symm)]
        rw [h2, h3] at h1; exact h1
      have hmid0 : ∀ c ∈ rest.take (rest.length - 1), c = 0 := by
        intro c hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        have hkl : k < rest.length - 1 := by rw [List.length_take_of_le hrm_le] at hk; exact hk
        rw [List.getElem_take]
        have hk1_lt : k + 1 < rest.length := Nat.lt_sub_iff_add_lt.mp hkl
        have hm := hmid (k + 1) (Nat.succ_lt_succ (Nat.lt_trans hkl hrm_lt)) (Nat.succ_pos k)
          (Nat.succ_lt_succ hk1_lt)
        simp only [List.getElem_cons_succ] at hm; exact hm
      have hev : evalZPolyC rest z = caComplexPow z (rest.length - 1) := by
        conv => lhs; rw [hsp]
        rw [evalZPolyC_zeros_append_one z _ hmid0, List.length_take_of_le hrm_le]
      simp only [evalZPolyC, hev] at hroot
      have hpow : caComplexPow z rest.length = (-CReal.ofRat (c0 : Rat), 0) := by
        rw [← Nat.sub_add_cancel hrp, caComplexPow, CComplex.cMul_comm]
        have h1 := congrArg Prod.fst hroot; have h2 := congrArg Prod.snd hroot
        dsimp only [CComplex.cAdd] at h1 h2
        rw [CReal.zero_add] at h2
        have h1' : (CComplex.cMul z (caComplexPow z (rest.length - 1))).1 =
            -CReal.ofRat (c0 : Rat) := by
          have ha := congrArg (· + -CReal.ofRat (c0 : Rat)) h1
          rwa [CReal.add_comm (CReal.ofRat (c0 : Rat)), CReal.add_assoc, CReal.add_neg_cancel,
            CReal.add_zero, CReal.zero_add] at ha
        exact CComplex.ext h1' h2
      have hpm : caComplexPow z rest.length = (1, 0) ∨ caComplexPow z rest.length = (-1, 0) := by
        simp only [List.getElem_cons_zero] at h0
        rcases h0 with rfl | rfl
        · right; rw [hpow, Rat.intCast_one, CReal.ofRat_one]
        · left; rw [hpow, Rat.intCast_neg, Rat.intCast_one, CReal.ofRat_neg, CReal.ofRat_one,
            CReal.neg_neg]
      exact unit_circle_of_pow_eq_pm_one hrp hpm
  · have hmul := evalZPolyC_all_one_mul z P (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; exact hone j hj)
    rw [hroot, cc_mul_zero_p] at hmul
    have hpow : caComplexPow z P.length = (1, 0) :=
      CComplex.ext (CReal.sub_eq_zero_iff.mp (congrArg Prod.fst hmul).symm).symm
        (CReal.sub_eq_zero_iff.mp (congrArg Prod.snd hmul).symm).symm
    exact unit_circle_of_pow_eq_pm_one hp1 (Or.inl hpow)
  · have hmul := evalZPolyC_alt_one_mul z P 1 halt
    rw [hroot, Rat.intCast_one, CReal.ofRat_one, cc_mul_zero_p, cc_one_mul_p] at hmul
    have hpow : caComplexPow (caCNeg z) P.length = (1, 0) :=
      CComplex.ext (CReal.sub_eq_zero_iff.mp (congrArg Prod.fst hmul).symm).symm
        (CReal.sub_eq_zero_iff.mp (congrArg Prod.snd hmul).symm).symm
    have hu := unit_circle_of_pow_eq_pm_one hp1 (Or.inl hpow)
    dsimp only [caCNeg] at hu
    rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.neg_mul, CReal.mul_neg,
      CReal.neg_neg] at hu

theorem mpolyEncodeExps_length_sq {nv : Nat} : ∀ {ts : List MpolyTerm},
    (∀ t ∈ ts, t.exp.length = nv) → (mpolyEncodeExps ts).length = ts.length * nv
  | [], _ => by simp [mpolyEncodeExps]
  | t :: ts, hall => by
    have ih := mpolyEncodeExps_length_sq (fun u hu => hall u (List.mem_cons_of_mem t hu))
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at ih ⊢
    rw [hall t (List.mem_cons_self ..), ih, Nat.add_comm]

theorem mpolyEncodeExps_getElem_sq {nv : Nat} : ∀ {ts : List MpolyTerm}
    (hall : ∀ t ∈ ts, t.exp.length = nv) {i v : Nat} (hi : i < ts.length) (hv : v < nv)
    (hidx : i * nv + v < (mpolyEncodeExps ts).length),
    (mpolyEncodeExps ts)[i * nv + v]'hidx =
      BitVec.ofNat 32 ((ts[i]'hi).exp[v]'(by rw [hall _ (List.getElem_mem hi)]; exact hv))
  | [], _, _, _, hi, _, _ => nomatch hi
  | t :: ts, hall, 0, v, _, hv, hidx => by
    have htl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    simp only [mpolyEncodeExps, List.flatMap_cons, Nat.zero_mul, Nat.zero_add] at hidx ⊢
    rw [List.getElem_append_left (htl.symm ▸ hv), List.getElem_map]; rfl
  | t :: ts, hall, i + 1, v, hi, hv, hidx => by
    have htl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    simp only [mpolyEncodeExps, List.flatMap_cons] at hidx ⊢
    have hge : (t.exp.map (BitVec.ofNat 32)).length ≤ (i + 1) * nv + v := by
      rw [htl, Nat.succ_mul]
      exact Nat.le_trans (Nat.le_add_left nv (i * nv)) (Nat.le_add_right _ v)
    rw [List.getElem_append_right hge]
    have hsub : (i + 1) * nv + v - (t.exp.map (BitVec.ofNat 32)).length = i * nv + v := by
      rw [htl, Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel]
    simp only [hsub]
    have hltSub : i * nv + v < (mpolyEncodeExps ts).length := by
      rw [mpolyEncodeExps_length_sq (fun u hu => hall u (List.mem_cons_of_mem t hu))]
      exact sq_mul_lt_mul_add (Nat.lt_of_succ_lt_succ hi) hv
    exact mpolyEncodeExps_getElem_sq (fun u hu => hall u (List.mem_cons_of_mem t hu))
      (Nat.lt_of_succ_lt_succ hi) hv hltSub

theorem evalMonomialCAux_split (env : Nat → CComplex) :
    ∀ (k : Nat) (es : List Nat) (v : Nat) (hv : v < es.length),
      evalMonomialCAux env k (es.take (v + 1)) =
        CComplex.cMul (evalMonomialCAux env k (es.take v)) (caComplexPow (env (k + v)) (es[v]'hv))
  | _, [], _, hv => nomatch hv
  | k, e :: es, 0, _ => by
    simp only [List.take_succ_cons, List.take_zero, evalMonomialCAux, Nat.add_zero,
      List.getElem_cons_zero]
    rw [cc_mul_one_p, cc_one_mul_p]
  | k, e :: es, v + 1, hv => by
    simp only [List.take_succ_cons, evalMonomialCAux, List.getElem_cons_succ]
    rw [evalMonomialCAux_split env (k + 1) es v (Nat.lt_of_succ_lt_succ hv),
      Nat.add_right_comm k 1 v, Nat.add_assoc, CComplex.cMul_assoc]

theorem caSqrt_evalZPolyC_horner_step (p : List Int) (z : CComplex) (i : Nat)
    (hi : i < p.length) :
    evalZPolyC (p.drop i) z =
      CComplex.cAdd (CReal.ofRat (p[i]'hi : Rat), 0)
        (CComplex.cMul z (evalZPolyC (p.drop (i + 1)) z)) := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem qPolyOfZPoly_eq_map_sq {zcs : FmpzPoly} {den : Nat}
    (hn : zPolyIsNormal zcs) (hd : 0 < den) :
    qPolyOfZPoly zcs den = zcs.map fun c : Int => (c : Rat) / (den : Rat) := by
  have hdNe : (den : Rat) ≠ 0 := sq_nat_rat_ne_zero hd
  have hGo : ∀ l : FmpzPoly, zPolyNormalise l = l →
      qPolyNormalise (l.map fun c : Int => (c : Rat) / (den : Rat)) =
        l.map fun c : Int => (c : Rat) / (den : Rat) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hnorm; simp only [zPolyNormalise] at hnorm; simp only [List.map_cons, qPolyNormalise]
      cases hzn : zPolyNormalise rest with
      | nil =>
        rw [hzn] at hnorm
        by_cases hc : c = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at hnorm; cases hnorm
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hnorm
          have hrest : rest = [] := by cases hnorm; rfl
          subst hrest; simp only [List.map_nil, qPolyNormalise]
          have hne : (c : Rat) / (den : Rat) ≠ 0 := fun h0 => by
            have h1 : (c : Rat) = 0 := by
              have := congrArg (· * (den : Rat)) h0
              rwa [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one, Rat.zero_mul]
                at this
            exact hc (by have := congrArg Rat.num h1; simpa using this)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      | cons r rs =>
        rw [hzn] at hnorm; have hrest : rest = r :: rs := by cases hnorm; rfl
        rw [ih (by rw [hzn, hrest]), hrest]; rfl
  exact hGo zcs hn.symm

theorem evalQPolyC_eq_evalZPolyC_div {zcs : FmpzPoly} {den : Nat}
    (hn : zPolyIsNormal zcs) (hd : 0 < den) (z : CComplex) :
    evalQPolyC (qPolyOfZPoly zcs den) z =
      caComplexDiv (evalZPolyC zcs z) (CReal.ofRat (den : Rat), 0) := by
  have hdNe : (den : Rat) ≠ 0 := sq_nat_rat_ne_zero hd
  have hdRNe : (CReal.ofRat (den : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
    have h1 := congrArg Prod.fst h
    exact hdNe ((CReal.ofRat_inj (p := (den : Rat)) (q := 0)).mp
      (by simpa only [CReal.ofRat_zero] using h1))
  rw [qPolyOfZPoly_eq_map_sq hn hd]; symm; rw [cComplex_cDiv_eq_iff hdRNe]; symm
  clear hn; induction zcs with
  | nil => simp only [List.map_nil, evalQPolyC, evalZPolyC]; exact CComplex.zero_cMul _
  | cons c cs ih =>
    simp only [List.map_cons, evalQPolyC, evalZPolyC]
    have hmul : CComplex.cMul (CReal.ofRat ((c : Rat) / (den : Rat)), 0)
        (CReal.ofRat (den : Rat), 0) = (CReal.ofRat (c : Rat), 0) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul]
      · rw [CReal.mul_zero, CReal.sub_zero, ← CReal.ofRat_mul, Rat.div_def,
          Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one]
      · rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero]
    rw [CComplex.cAdd_cMul, hmul, CComplex.cMul_assoc, ih]

theorem zPolyContent_mul_right (c : FmpzPoly) (k : Nat) :
    zPolyContent (c.map (· * (k : Int))) = zPolyContent c * k := by
  have hgo : ∀ (l : FmpzPoly) (acc : Nat),
      (l.map (· * (k : Int))).foldl (fun g x => Nat.gcd g x.natAbs) (acc * k) =
        l.foldl (fun g x => Nat.gcd g x.natAbs) acc * k := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons, Int.natAbs_mul, Int.natAbs_natCast]
      rw [Nat.gcd_mul_right, ih]
  unfold zPolyContent; simpa only [Nat.zero_mul] using hgo c 0

theorem fmpqPoly_canonical_unique {c1 c2 : FmpzPoly} {d1 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hn1 : zPolyIsNormal c1) (hn2 : zPolyIsNormal c2)
    (he1 : c1 = [] → d1 = 1) (he2 : c2 = [] → d2 = 1)
    (hg1 : c1 ≠ [] → Nat.gcd (zPolyContent c1) d1 = 1)
    (hg2 : c2 ≠ [] → Nat.gcd (zPolyContent c2) d2 = 1)
    (heq : qPolyOfZPoly c1 d1 = qPolyOfZPoly c2 d2) : c1 = c2 ∧ d1 = d2 := by
  rw [qPolyOfZPoly_eq_map_sq hn1 hd1, qPolyOfZPoly_eq_map_sq hn2 hd2] at heq
  have hlen : c1.length = c2.length := by have := congrArg List.length heq; simpa using this
  have hd1Ne : (d1 : Rat) ≠ 0 := sq_nat_rat_ne_zero hd1
  have hd2Ne : (d2 : Rat) ≠ 0 := sq_nat_rat_ne_zero hd2
  have hcross : c1.map (· * (d2 : Int)) = c2.map (· * (d1 : Int)) := by
    apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp only [List.getElem_map]
    have hi : i < c1.length := by simpa using hi1
    have hi2' : i < c2.length := hlen ▸ hi
    have hqi : (c1[i]'hi : Rat) / (d1 : Rat) = (c2[i]'hi2' : Rat) / (d2 : Rat) := by
      have h0 := congrArg (fun l => l[i]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi2', Option.map_some] at h0
      exact Option.some.inj h0
    have hq2 : (c1[i]'hi : Rat) * (d2 : Rat) = (c2[i]'hi2' : Rat) * (d1 : Rat) := by
      have h1 := congrArg (fun x => x * (d1 : Rat) * (d2 : Rat)) hqi
      have hL : (c1[i]'hi : Rat) / (d1 : Rat) * (d1 : Rat) * (d2 : Rat) =
          (c1[i]'hi : Rat) * (d2 : Rat) := by
        rw [Rat.div_def, Rat.mul_assoc (c1[i]'hi : Rat), Rat.inv_mul_cancel _ hd1Ne, Rat.mul_one]
      have hR : (c2[i]'hi2' : Rat) / (d2 : Rat) * (d1 : Rat) * (d2 : Rat) =
          (c2[i]'hi2' : Rat) * (d1 : Rat) := by
        rw [Rat.mul_assoc ((c2[i]'hi2' : Rat) / (d2 : Rat)),
          Rat.mul_comm (d1 : Rat) (d2 : Rat), ← Rat.mul_assoc, Rat.div_def,
          Rat.mul_assoc (c2[i]'hi2' : Rat), Rat.inv_mul_cancel _ hd2Ne, Rat.mul_one]
      rw [hL, hR] at h1; exact h1
    have hq3 : ((c1[i]'hi * (d2 : Int) : Int) : Rat) =
        ((c2[i]'hi2' * (d1 : Int) : Int) : Rat) := by
      simpa [Rat.intCast_mul, Rat.intCast_natCast] using hq2
    have hnum := congrArg Rat.num hq3
    rw [Rat.num_intCast, Rat.num_intCast] at hnum; exact hnum
  by_cases h1 : c1 = []
  · have h2 : c2 = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, h1]; rfl)
    exact ⟨by rw [h1, h2], by rw [he1 h1, he2 h2]⟩
  · have h2 : c2 ≠ [] := fun hc2 => h1 (List.eq_nil_of_length_eq_zero (by rw [hlen, hc2]; rfl))
    have hcont : zPolyContent c1 * d2 = zPolyContent c2 * d1 := by
      rw [← zPolyContent_mul_right, ← zPolyContent_mul_right, hcross]
    have hdEq : d1 = d2 := Nat.dvd_antisymm
      ((Nat.Coprime.symm (hg1 h1)).dvd_of_dvd_mul_left
        ⟨zPolyContent c2, by rw [hcont, Nat.mul_comm]⟩)
      ((Nat.Coprime.symm (hg2 h2)).dvd_of_dvd_mul_left
        ⟨zPolyContent c1, by rw [← hcont, Nat.mul_comm]⟩)
    refine ⟨?_, hdEq⟩; subst hdEq; apply List.ext_getElem hlen; intro i hi1 hi2
    have h0 := congrArg (fun l => l[i]?) hcross
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.map_some] at h0
    exact Int.eq_of_mul_eq_mul_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd1))
      (Option.some.inj h0)

@[expose] def MpolySrcReads (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (mR : Mem 64) (pPtr : BitVec 64) (P : FmpzMpoly) : Prop :=
  FmpzMpolyReads st mR pPtr P ∨
  ∃ xPtr fi Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi Nx Dx) ∧
    ((pPtr = xPtr + 64#64 ∧ P = Nx) ∨ (pPtr = xPtr + 104#64 ∧ P = Dx))

theorem bigIntListDenotes_mono_sq {st st' : PoolState} (hst : st.Extends st') :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs → BigIntListDenotes st' hs zs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h0, hr⟩ => ⟨BigInt.Denotes.mono hst h0, bigIntListDenotes_mono_sq hst hr⟩

theorem fmpzMpolyReads_mono {st st' : PoolState} {mR : Mem 64} {pPtr : BitVec 64} {P : FmpzMpoly}
    (hst : st.Extends st') (h : FmpzMpolyReads st mR pPtr P) : FmpzMpolyReads st' mR pPtr P := by
  obtain ⟨mSub, hSub, cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, hallocLt, heTailLen, hLD,
    hCells⟩ := h
  exact ⟨mSub, hSub, cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, hallocLt, heTailLen,
    bigIntListDenotes_mono_sq hst hLD, hCells⟩

theorem mpolySrcReads_mono {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {mR : Mem 64} {pPtr : BitVec 64} {P : FmpzMpoly}
    (hst : st.Extends st') (hcs : cs.Extends cs')
    (h : MpolySrcReads L st cs mR pPtr P) : MpolySrcReads L st' cs' mR pPtr P := by
  rcases h with hMp | ⟨xPtr, fi, Nx, Dx, hRd, hW⟩
  · exact Or.inl (fmpzMpolyReads_mono hst hMp)
  · exact Or.inr ⟨xPtr, fi, Nx, Dx, CaReadable.mono hst hcs hRd, hW⟩

theorem mpolySrcReads_to_fmpzMpolyReads {L : CaCtxLayout} {ctx pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {R F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR) ⋆ F) m) :
    FmpzMpolyReads st m pPtr P := by
  obtain ⟨mL, mF, rfl, hdF, hL, _⟩ := sep_iff.mp hm
  obtain ⟨mCtx, mR, rfl, hdR, hCtx, ⟨hSrc, _⟩⟩ := sep_iff.mp hL
  rcases hSrc with ⟨mSub, hSub, hAt⟩ | ⟨xPtr, fi, Nx, Dx, hRd, hW⟩
  · exact ⟨mSub, memSub_trans hSub (memSub_trans memSub_union_right (memSub_union_left hdF)), hAt⟩
  · have hFull := caReadable_to_caReads_full (R := fun _ => True)
      (sep_iff.mpr ⟨mCtx, mR, rfl, hdR, hCtx, ⟨hRd, True.intro⟩⟩)
    obtain ⟨_, hN, hD⟩ := hFull.2.2.2
    rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨mSub, hSub, hAt⟩ := hN
      exact ⟨mSub, memSub_trans hSub (memSub_union_left hdF), hAt⟩
    · obtain ⟨mSub, hSub, hAt⟩ := hD
      exact ⟨mSub, memSub_trans hSub (memSub_union_left hdF),
        by simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
          using hAt⟩

private theorem bigIntListDenotes_snoc_sq {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} {h : BitVec 64} {z : Int},
      BigIntListDenotes st hs zs → BigInt.Denotes st h z →
      BigIntListDenotes st (hs ++ [h]) (zs ++ [z])
  | [], [], _, _, _, hz => ⟨hz, trivial⟩
  | _ :: _, _ :: _, _, _, ⟨h0, hr⟩, hz => ⟨h0, bigIntListDenotes_snoc_sq hr hz⟩

private theorem list_set_append_drop {α : Type _} {xs ys : List α} {x : α} {j : Nat}
    (hx : xs.length = j) (hy : j < ys.length) :
    (xs ++ ys.drop j).set j x = (xs ++ [x]) ++ ys.drop (j + 1) := by
  rw [List.set_append, List.drop_eq_getElem_cons hy]
  simp only [hx, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
    List.singleton_append]

/-! ## 2. Heap & Call Combinators for `ca_conj_ext_gen` -/

private abbrev CaConjExtGenPost (L : CaCtxLayout) (ctx resPtr : BitVec 64)
    (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (e : CaExtEntry)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
    (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
    (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (CComplex.cConj e.kind.denote) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

private def eqMem (m0 : Mem 64) : Mem 64 → Prop := fun m => m = m0

private theorem caCtxFullAt_split_pool_qqbar_ext {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} (hi : i < cs.exts.length)
    {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (heEq : cs.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ FmpzPolyAt st (ePtr + 32#64) poly ⋆
       AcbAt st (ePtr + 56#64) e.qEnc ⋆ AcbAt st (ePtr + 136#64) e.enc ⋆ F st ⋆ R) m ∧
      (∀ (s1 s2 : PoolState) (m0 : Mem 64), s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (BiPool.At L.poolPtr st' ⋆ FmpzPolyAt st' (ePtr + 32#64) poly ⋆
         AcbAt st' (ePtr + 56#64) e.qEnc ⋆ AcbAt st' (ePtr + 136#64) e.enc ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, ⟨_, hu0⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mQ, mT, rfl, hdisjQT, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (fperm% hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       _) mCtx)
  have hsp : cs.exts = cs.exts.take i ++ (cs.exts[i]'hi) :: cs.exts.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i cs.exts).symm
  have htkLen : (cs.exts.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have haddr : L.extsPtr + BitVec.ofNat 64 (224 * i) + 224#64 =
      L.extsPtr + BitVec.ofNat 64 (224 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_succ]
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  let argW : BitVec 64 := match e.argIdx with
    | some idx => BitVec.ofNat 64 idx | none => 0xFFFFFFFFFFFFFFFF#64
  -- Split `CaQqbarCtxPtrs` and `mT` into mutable pieces + opaque static mems.
  obtain ⟨mPool, mQRest, huQ, hdQ, hPool, hQRest⟩ := sep_iff.mp
    (fperm% hQm : (BiPool.At L.poolPtr st ⋆ _) mQ)
  obtain ⟨mExtA, mTRest, huT, hdT, hExtA, hTRest⟩ := sep_iff.mp
    (fperm% hT : (CaExtArrayAt st L.extsPtr cs.exts ⋆
      (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ (CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        _))) mT)
  obtain ⟨mFldA, mArgRest, huTR, hdTR, hFldA, hArgRest⟩ := sep_iff.mp hTRest
  obtain ⟨mArgA, mTStat, huAR, hdAR, hArgA, hTStat⟩ := sep_iff.mp hArgRest
  have hE0 : (CaExtArrayAt st L.extsPtr (cs.exts.take i) ⋆ CaExtFullAt st ePtr e ⋆
      CaExtArrayAt st (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)))
      mExtA := by
    rw [hsp, caExtArrayAt_append, htkLen, heEq] at hExtA
    simp only [CaExtArrayAt, haddr] at hExtA; fperm hExtA
  obtain ⟨mE, mExtRest, huE, hdE, ⟨hsh, aux, hEC⟩, hExtRest⟩ := sep_iff.mp
    (fperm% hE0 : (CaExtFullAt st ePtr e ⋆ _) mExtA)
  rw [hKind] at hEC; dsimp only at hEC
  have hEC' : ((FmpzPolyAt st (ePtr + 32#64) poly ⋆ AcbAt st (ePtr + 56#64) e.qEnc ⋆
      AcbAt st (ePtr + 136#64) e.enc) ⋆
      (cell64 ePtr (caExtTag (.qqbar poly z)) ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
       cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hsh ⋆ cell64 (ePtr + 216#64) aux))
      mE := by
    cases hArg : e.argIdx <;> simp only [argW, hArg] at hEC ⊢ <;> fperm hEC
  obtain ⟨mEVar, mEStat, huEV, hdEV, hEVar, hEStat⟩ := sep_iff.mp hEC'
  let PStat : Mem 64 → Prop := eqMem mEStat ⋆ eqMem mQRest ⋆ eqMem mTStat
  let F : PoolState → Mem 64 → Prop := fun s =>
    PStat ⋆ CaExtArrayAt s L.extsPtr (cs.exts.take i) ⋆
    CaExtArrayAt s (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆ CaArgArrayAt s L.argsPtr cs.args cs.argSnap
  refine ⟨F, ?_, ?_, fun st' R' m' hm' => ?_⟩
  · have hQ1 : (BiPool.At L.poolPtr st ⋆ eqMem mQRest) mQ :=
      sep_iff.mpr ⟨mPool, mQRest, huQ, hdQ, hPool, rfl⟩
    have hE1 : ((FmpzPolyAt st (ePtr + 32#64) poly ⋆ AcbAt st (ePtr + 56#64) e.qEnc ⋆
        AcbAt st (ePtr + 136#64) e.enc) ⋆ eqMem mEStat) mE :=
      sep_iff.mpr ⟨mEVar, mEStat, huEV, hdEV, hEVar, rfl⟩
    have hT1 : (CaExtArrayAt st L.extsPtr (cs.exts.take i) ⋆
        CaExtArrayAt st (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)) ⋆
        FmpzPolyAt st (ePtr + 32#64) poly ⋆ AcbAt st (ePtr + 56#64) e.qEnc ⋆
        AcbAt st (ePtr + 136#64) e.enc ⋆ eqMem mEStat ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        eqMem mTStat) mT := by
      have hArg1 : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆ eqMem mTStat) mArgRest :=
        sep_iff.mpr ⟨mArgA, mTStat, huAR, hdAR, hArgA, rfl⟩
      have h0 := sep_iff.mpr ⟨mExtA, mTRest, huT, hdT,
        sep_iff.mpr ⟨mE, mExtRest, huE, hdE, hE1, hExtRest⟩,
        sep_iff.mpr ⟨mFldA, mArgRest, huTR, hdTR, hFldA, hArg1⟩⟩
      fperm h0
    have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQ1, hT1⟩, hR⟩
    dsimp only [F, PStat]; fperm hAll
  · intro s1 s2 m0 hExt hF0; dsimp only [F] at hF0 ⊢
    fsep_apply [CaExtArrayAt.mono (p := L.extsPtr) hExt,
      CaExtArrayAt.mono (p := L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) hExt,
      CaFieldArrayAt.mono hExt, CaArgArrayAt.mono hExt] at hF0
    fperm hF0
  · dsimp only [F, PStat] at hm'
    obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (fperm% hm' :
      ((eqMem mEStat ⋆ (FmpzPolyAt st' (ePtr + 32#64) poly ⋆ AcbAt st' (ePtr + 56#64) e.qEnc ⋆
         AcbAt st' (ePtr + 136#64) e.enc)) ⋆ _) m')
    obtain ⟨mES, mEV, huE', hdE', rfl, hEV'⟩ := sep_iff.mp hE'
    have hEA : CaExtFullAt st' ePtr e mE' := by
      refine ⟨hsh, aux, ?_⟩; rw [hKind]; dsimp only
      have h0 := sep_iff.mpr ⟨mES, mEV, huE', hdE', hEStat, hEV'⟩
      cases hArg : e.argIdx <;> simp only [argW, hArg] at h0 ⊢ <;> fperm h0
    have hE := sep_mono (P' := CaExtArrayAt st' L.extsPtr cs.exts)
      (fun _ h => by
        rw [hsp, caExtArrayAt_append, htkLen, heEq]; simp only [CaExtArrayAt, haddr]; fperm h)
      (by have hT := sep_iff.mpr ⟨mE', mR', hu', hd', hEA, hR'⟩; fperm hT :
        ((CaExtArrayAt st' L.extsPtr (cs.exts.take i) ⋆ CaExtFullAt st' ePtr e ⋆
          CaExtArrayAt st' (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1))) ⋆
         _) m')
    obtain ⟨mQ', mRest', huQ', hdQ', hQ', hRest'⟩ := sep_iff.mp (fperm% hE :
      ((BiPool.At L.poolPtr st' ⋆ eqMem mQRest) ⋆ _) m')
    obtain ⟨mP', mQR, huQ1, hdQ1, hP', rfl⟩ := sep_iff.mp hQ'
    have hq' : CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st' ar mQ' := ⟨h1, h2, h3, fperm% (sep_iff.mpr ⟨mP', mQR, huQ1, hdQ1, hP', hQRest⟩)⟩
    obtain ⟨mT', mR2, huT', hdT', hT', hR2⟩ := sep_iff.mp (fperm% hRest' :
      ((eqMem mTStat ⋆ (CaExtArrayAt st' L.extsPtr cs.exts ⋆
        CaFieldArrayAt st' L.fieldsPtr cs.fields ⋆ CaArgArrayAt st' L.argsPtr cs.args cs.argSnap)) ⋆
       R') mRest')
    obtain ⟨mTS, mRestT, huS, hdS, rfl, hRestT⟩ := sep_iff.mp hT'
    have hTFull := sep_iff.mpr ⟨mTS, mRestT, huS, hdS, hTStat, hRestT⟩
    have hCtxM := sep_iff.mpr ⟨mQ', mRest', huQ', hdQ', hq',
      sep_iff.mpr ⟨mT', mR2, huT', hdT', hTFull, hR2⟩⟩
    exact caCtxFullAt_pack hwf (fperm% hCtxM)

private theorem caConj_copy_arb5_off {st : PoolState}
    {src dst s0 s1 s2 s3 s4 d0 d1 d2 d3 d4 : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs1 : s0 + 8#64 = s1) (hs2 : s0 + 16#64 = s2) (hs3 : s0 + 24#64 = s3) (hs4 : s0 + 32#64 = s4)
    (hd1 : d0 + 8#64 = d1) (hd2 : d0 + 16#64 = d2) (hd3 : d0 + 24#64 = d3) (hd4 : d0 + 32#64 = d4)
    (hm : (ArbAt st (src + s0) v ⋆ region (dst + d0) 40 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64,
      let m1 := storeMem m i64 (dst + d0) w0; let m2 := storeMem m1 i64 (dst + d1) w1
      let m3 := storeMem m2 i64 (dst + d2) w2; let m4 := storeMem m3 i64 (dst + d3) w3
      let m5 := storeMem m4 i64 (dst + d4) w4
      loadVal m i64 (src + s0) = some w0 ∧ storeOk m i64 (dst + d0) ∧
      loadVal m1 i64 (src + s1) = some w1 ∧ storeOk m1 i64 (dst + d1) ∧
      loadVal m2 i64 (src + s2) = some w2 ∧ storeOk m2 i64 (dst + d2) ∧
      loadVal m3 i64 (src + s3) = some w3 ∧ storeOk m3 i64 (dst + d3) ∧
      loadVal m4 i64 (src + s4) = some w4 ∧ storeOk m4 i64 (dst + d4) ∧
      (ArbAt st (src + s0) v ⋆ ArbAt st (dst + d0) v ⋆ R) m5 := by
  have hS1 : src + s0 + 8#64 = src + s1 := by rw [BitVec.add_assoc, hs1]
  have hS2 : src + s0 + 16#64 = src + s2 := by rw [BitVec.add_assoc, hs2]
  have hS3 : src + s0 + 24#64 = src + s3 := by rw [BitVec.add_assoc, hs3]
  have hS4 : src + s0 + 24#64 + 8#64 = src + s4 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, show 24#64 + 8#64 = 32#64 from rfl, hs4]
  have hD1 : dst + d0 + 8#64 = dst + d1 := by rw [BitVec.add_assoc, hd1]
  have hD2 : dst + d0 + 16#64 = dst + d2 := by rw [BitVec.add_assoc, hd2]
  have hD3 : dst + d0 + 24#64 = dst + d3 := by rw [BitVec.add_assoc, hd3]
  have hD4 : dst + d0 + 24#64 + 8#64 = dst + d4 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, show 24#64 + 8#64 = 32#64 from rfl, hd4]
  obtain ⟨mS, mOR, huS, hdS, ⟨mv, rv, hMatch, hArbS⟩, hOR⟩ := sep_iff.mp
    (fperm% hm : (ArbAt st (src + s0) v ⋆ (region (dst + d0) 40 ⋆ R)) m)
  obtain ⟨mF, mG, rfl, hdFG, ⟨w0, w1, w2, hArfWf, hF⟩, ⟨w3, w4, hMagWf, hMagVal, hG⟩⟩ :=
    sep_iff.mp hArbS
  rw [hS1, hS2] at hF; rw [hS4, hS3] at hG
  have hS5 := sep_iff.mpr ⟨mF.union mG, mOR, huS, hdS, sep_iff.mpr ⟨mF, mG, rfl, hdFG, hF, hG⟩, hOR⟩
  obtain ⟨mD, mOD, huD, hdD, hReg, hOD⟩ := sep_iff.mp (fperm% hS5 : (region (dst + d0) 40 ⋆ _) m)
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hReg
  obtain ⟨mD1, mD2, rfl, hdD12, hD1', hD2'⟩ := sep_iff.mp hReg
  obtain ⟨c0, c1, c2, hD1c⟩ := region24_to_cells64 hD1'
  obtain ⟨c3, c4, hD2c⟩ := region16_to_bigRatSlot hD2'
  rw [hD1, hD2] at hD1c; rw [hD4, hD3] at hD2c
  have hFlat := sep_iff.mpr ⟨mD1.union mD2, mOD, huD, hdD,
    sep_iff.mpr ⟨mD1, mD2, rfl, hdD12, hD1c, hD2c⟩, hOD⟩
  obtain ⟨hs0', hm1⟩ := store_cell64 w0 (fperm% hFlat : (cell64 (dst + d0) c0 ⋆ _) m)
  refine ⟨w0, w1, w2, w3, w4, loadVal_cell64 (fperm% hFlat), hs0', ?_⟩
  generalize storeMem m i64 (dst + d0) w0 = m1 at hm1 ⊢
  obtain ⟨hs1', hm2⟩ := store_cell64 w1 (fperm% hm1 : (cell64 (dst + d1) c1 ⋆ _) m1)
  refine ⟨loadVal_cell64 (fperm% hm1), hs1', ?_⟩
  generalize storeMem m1 i64 (dst + d1) w1 = m2 at hm2 ⊢
  obtain ⟨hs2', hm3⟩ := store_cell64 w2 (fperm% hm2 : (cell64 (dst + d2) c2 ⋆ _) m2)
  refine ⟨loadVal_cell64 (fperm% hm2), hs2', ?_⟩
  generalize storeMem m2 i64 (dst + d2) w2 = m3 at hm3 ⊢
  obtain ⟨hs3', hm4⟩ := store_cell64 w3 (fperm% hm3 : (cell64 (dst + d3) c3 ⋆ _) m3)
  refine ⟨loadVal_cell64 (fperm% hm3), hs3', ?_⟩
  generalize storeMem m3 i64 (dst + d3) w3 = m4 at hm4 ⊢
  obtain ⟨hs4', hm5⟩ := store_cell64 w4 (fperm% hm4 : (cell64 (dst + d4) c4 ⋆ _) m4)
  refine ⟨loadVal_cell64 (fperm% hm4), hs4', ?_⟩
  generalize storeMem m4 i64 (dst + d4) w4 = m5 at hm5 ⊢
  have hPack : ∀ (p o0 o1 o2 o3 o4 : BitVec 64),
      p + o0 + 8#64 = p + o1 → p + o0 + 16#64 = p + o2 →
      p + o0 + 24#64 = p + o3 → p + o0 + 24#64 + 8#64 = p + o4 →
      ∀ {F' : Mem 64 → Prop} {m' : Mem 64},
      (cell64 (p + o0) w0 ⋆ cell64 (p + o1) w1 ⋆ cell64 (p + o2) w2 ⋆
       cell64 (p + o3) w3 ⋆ cell64 (p + o4) w4 ⋆ F') m' → (ArbAt st (p + o0) v ⋆ F') m' := by
    intro p o0 o1 o2 o3 o4 e1 e2 e3 e4 F' m' h
    obtain ⟨mA, mRest, huA, hdA, hA, hRest⟩ := sep_iff.mp
      (fperm% h : (((cell64 (p + o0) w0 ⋆ cell64 (p + o1) w1 ⋆ cell64 (p + o2) w2) ⋆
        (cell64 (p + o3) w3 ⋆ cell64 (p + o4) w4)) ⋆ F') m')
    obtain ⟨mAf, mMg, rfl, hdAM, hAf, hMg⟩ := sep_iff.mp hA
    rw [← e1, ← e2] at hAf; rw [← e3, ← e4] at hMg
    exact sep_iff.mpr ⟨mAf.union mMg, mRest, huA, hdA,
      ⟨mv, rv, hMatch, sep_iff.mpr ⟨mAf, mMg, rfl, hdAM, ⟨w0, w1, w2, hArfWf, hAf⟩,
        ⟨w3, w4, hMagWf, hMagVal, hMg⟩⟩⟩, hRest⟩
  exact fperm% (hPack dst d0 d1 d2 d3 d4 hD1 hD2 hD3 hD4 (m' := m5)
    (fperm% (hPack src s0 s1 s2 s3 s4 hS1 hS2 hS3 hS4 (m' := m5) (fperm% hm5))))

private theorem caConj_store_fmpzPoly3_mem {st : PoolState} {qc csCopy : BitVec 64}
    {poly : FmpzPoly} {hs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal poly) (hLen : hs.length = poly.length) (hLt : hs.length < 2 ^ 58)
    (hDen : BigIntListDenotes st hs poly)
    (hm : (region qc 104 ⋆ array64 csCopy hs ⋆ R) m) :
    let plen := BitVec.ofNat 64 poly.length
    let m1 := storeMem m i64 qc csCopy
    let m2 := storeMem m1 i64 (qc + 8#64) plen
    let m3 := storeMem m2 i64 (qc + 16#64) plen
    storeOk m i64 qc ∧ storeOk m1 i64 (qc + 8#64) ∧ storeOk m2 i64 (qc + 16#64) ∧
    (FmpzPolyAt st qc poly ⋆ region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ R) m3 := by
  have hmSp := sep_mono (P' := region qc 24 ⋆ region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40)
    (fun _ h => by
      rw [show (104 : Nat) = 24 + (40 + 40) by decide, region_split (by decide),
        region_split (by decide),
        show qc + 24#64 + 40#64 = qc + 64#64 by rw [BitVec.add_assoc]; rfl] at h
      fperm h) (fperm% hm : (region qc 104 ⋆ _) m)
  obtain ⟨mQ, mO, huQ, hdQ, hQ, hO⟩ := sep_iff.mp (fperm% hmSp : (region qc 24 ⋆ _) m)
  obtain ⟨q0, q1, q2, hQc⟩ := region24_to_cells64 hQ
  have hFlat : (cell64 qc q0 ⋆ cell64 (qc + 8#64) q1 ⋆ cell64 (qc + 16#64) q2 ⋆
      region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ array64 csCopy hs ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mQ, mO, huQ, hdQ, hQc, hO⟩; fperm h1
  obtain ⟨hs0, hm1⟩ := store_cell64 csCopy (fperm% hFlat : (cell64 qc q0 ⋆ _) m)
  dsimp only; refine ⟨hs0, ?_⟩; generalize storeMem m i64 qc csCopy = m1 at hm1 ⊢
  let plen := BitVec.ofNat 64 poly.length
  obtain ⟨hs1, hm2⟩ := store_cell64 plen (fperm% hm1 : (cell64 (qc + 8#64) q1 ⋆ _) m1)
  refine ⟨hs1, ?_⟩; generalize storeMem m1 i64 (qc + 8#64) plen = m2 at hm2 ⊢
  obtain ⟨hs2, hm3⟩ := store_cell64 plen (fperm% hm2 : (cell64 (qc + 16#64) q2 ⋆ _) m2)
  refine ⟨hs2, ?_⟩; generalize storeMem m2 i64 (qc + 16#64) plen = m3 at hm3 ⊢
  obtain ⟨mP, mR, huP, hdP, hP, hR⟩ := sep_iff.mp
    (fperm% hm3 : ((cell64 qc csCopy ⋆ cell64 (qc + 8#64) plen ⋆
      cell64 (qc + 16#64) plen ⋆ array64 csCopy hs) ⋆
      (region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ R)) m3)
  have hFp : FmpzPolyAt st qc poly mP :=
    ⟨hNorm, csCopy, hs, [], hLen, by simpa using hLt, hDen, by
      simp only [List.length_nil, Nat.add_zero, List.append_nil, hLen]; fperm hP⟩
  exact fperm% (sep_iff.mpr ⟨mP, mR, huP, hdP, hFp, hR⟩)

private theorem ca_region144_to_caFullSlot {p : BitVec 64} {m : Mem 64} (h : region p 144 m) :
    CaFullSlot p m := caHdrSlot_to_caFullSlot h

private theorem caConj_quad_slots {nb2 tr trC : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region nb2 80 ⋆ region tr 16 ⋆ region trC 144 ⋆ F) m) :
    (AcbSlot nb2 ⋆ BigRat.Slot tr ⋆ CaFullSlot trC ⋆ F) m := by
  fsep_apply [caTail_region80_to_acbSlot, region16_to_bigRatSlot, ca_region144_to_caFullSlot] at hm
  exact fperm% hm

private theorem caConj_unary_self_pre {L : CaCtxLayout} {ctx resPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xr : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st resPtr xr ⋆ R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr resPtr xr R) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st resPtr xr ⋆ R)) m)
  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hB
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
    unfold CaUnaryPre; simp only [↓reduceIte]
    exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun h => absurd rfl h, hR⟩⟩

private theorem caConj_binPre_self_right {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st q e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs q p q e1 e2 (CaFullAt st p e1 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st q e2 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self_right (L := L) (st := st) (cs := cs) (fperm% hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (fperm% hR))⟩

private theorem caConj_qqbar_ext_unpack {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} (hi : i < cs.exts.length)
    {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex} {F' : Mem 64 → Prop} {m : Mem 64}
    (heEq : cs.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ F') m) :
    let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)) (F0 : Mem 64 → Prop),
      hs.length = poly.length ∧ hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st hs poly ∧
      (cell64 ePtr 0#64 ⋆ cell64 (ePtr + 32#64) cPtr ⋆
       cell64 (ePtr + 40#64) (BitVec.ofNat 64 poly.length) ⋆
       array64 cPtr (hs ++ tail) ⋆ AcbAt st (ePtr + 56#64) e.qEnc ⋆
       AcbAt st (ePtr + 136#64) e.enc ⋆ F0) m := by
  obtain ⟨_, hU⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hE0⟩ := caExtArrayAt_split_elem_sq hi
    (fperm% hU : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  rw [heEq] at hE0
  obtain ⟨mE, mF, huE, hdE, ⟨hash, auxF, hEC⟩, hF⟩ := sep_iff.mp hE0
  rw [hKind] at hEC; dsimp only [caExtTag] at hEC
  have hEF := sep_iff.mpr ⟨mE, mF, huE, hdE, hEC, hF⟩
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  obtain ⟨mP, mOP, huP, hdP, ⟨_, cPtr, hs, tail, hsl, htl, hld, hPC⟩, hOP⟩ := sep_iff.mp
    (fperm% hEF : (FmpzPolyAt st (ePtr + 32#64) poly ⋆ _) m)
  rw [show ePtr + 32#64 + 8#64 = ePtr + 40#64 by rw [BitVec.add_assoc]; rfl] at hPC
  exact ⟨cPtr, hs, tail, _, hsl, htl, hld, by
    have h1 := sep_iff.mpr ⟨mP, mOP, huP, hdP, hPC, hOP⟩; fperm h1⟩

private theorem caConj_qqbar_load_coeff {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i k : Nat}
    (hi : i < cs.exts.length) {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex}
    {F' : Mem 64 → Prop} {m : Mem 64}
    (heEq : cs.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z) (hk : k < poly.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ F') m) :
    ∃ cPtr h : BitVec 64,
      loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i) + 32#64) = some cPtr ∧
      loadVal m i64 (cPtr + BitVec.ofNat 64 k * 8) = some h ∧
      BigInt.Denotes st h (poly[k]'hk) := by
  obtain ⟨cPtr, hs, tail, _, hsl, _, hld, hFlat⟩ := caConj_qqbar_ext_unpack hi heEq hKind hm
  have hkHs : k < hs.length := hsl.symm ▸ hk
  have hkApp : k < (hs ++ tail).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hkHs (Nat.le_add_right _ _)
  have h1 := loadVal_array64 (i := k) hkApp (fperm% hFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
  rw [List.getElem_append_left hkHs, ← bv64_mul_8_eq k] at h1
  exact ⟨cPtr, hs[k]'hkHs, loadVal_cell64 (fperm% hFlat), h1,
    bigIntListDenotes_getElem hld k hkHs hk⟩

private theorem caConj_call_bi_cmp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {a1 a2 a3 : Arg Val i64} {a b : BitVec 64} {za zb : Int} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hst : st.Wf)
    (h1 : a1.val = L.poolPtr) (h2 : a2.val = a) (h3 : a3.val = b)
    (ha : BigInt.Denotes st a za) (hb : BigInt.Denotes st b zb)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hK : wp Γ Q X (k (cmpInt64 za zb, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp" (a1, a2, a3, ()) k) m := by
  obtain ⟨Fp, hSpP, _, _⟩ := caCtxFullAt_split_pool hm
  refine wp_call_spec hCmp ?_; dsimp only [vals]; rw [h1, h2, h3]
  exact ⟨st, za, zb, Fp st ⋆ R, hst, ha, hb, fperm% hSpP, hK⟩

private theorem caConj_call_bi_neg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx resPtr h : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xr : CaElemRef}
    {z : Int} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec) (hst : st.Wf) (hz : BigInt.Denotes st h z)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st resPtr xr ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      CaPoolStep st st' → (res = 0#64 ∨ BigInt.Denotes st' res (-z)) →
      (CaCtxFullAt L ctx st' ar cs ⋆ CaFullAt st' resPtr xr ⋆ R) m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
      (Arg.var L.poolPtr, Arg.var h, ()) k) m := by
  obtain ⟨Fp, hSp, hMo, hRe⟩ := caCtxFullAt_split_pool
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st resPtr xr ⋆ R)) m)
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, Fp st ⋆ CaFullAt st resPtr xr ⋆ R, hst, hz, fperm% hSp,
    fun res st' m' hst' hExt hRes hm' => ?_⟩
  fsep_apply [CaFullAt.mono hExt] at hm'
  have s1 := sep_mono (P' := Fp st') (hMo st st' · hExt) (fperm% hm' : (Fp st ⋆ _) m')
  exact hK res st' m' ⟨hst', hExt⟩ hRes
    (fperm% (hRe st' (CaFullAt st' resPtr xr ⋆ R) m' (fperm% s1)))

private theorem caConj_call_br_norm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx resPtr tr hn hd : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xr : CaElemRef}
    {zn zd : Int} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec) (hst : st.Wf)
    (hzn : BigInt.Denotes st hn zn) (hzd : BigInt.Denotes st hd zd)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ BigRat.Slot tr ⋆ CaFullAt st resPtr xr ⋆ R) m)
    (hOk : ∀ (st' : PoolState) (m' : Mem 64), CaPoolStep st st' →
      (CaCtxFullAt L ctx st' ar cs ⋆ BigRat.AtRat st' tr ((zn : Rat) / (zd : Rat)) ⋆
       CaFullAt st' resPtr xr ⋆ R) m' → wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), CaPoolStep st st' →
      (CaCtxFullAt L ctx st' ar cs ⋆ BigRat.Slot tr ⋆ CaFullAt st' resPtr xr ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
      (Arg.var L.poolPtr, Arg.var tr, Arg.var hn, Arg.var hd, ()) k) m := by
  obtain ⟨Fp, hSp, hMo, hRe⟩ := caCtxFullAt_split_pool (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (BigRat.Slot tr ⋆ CaFullAt st resPtr xr ⋆ R)) m)
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zn, zd, Fp st ⋆ CaFullAt st resPtr xr ⋆ R, hst, hzn, hzd, fperm% hSp,
    fun rc st' m' _ hst' hExt => ?_⟩
  dsimp only; refine ⟨fun h1R hzd0 hm' => ?_, fun h0R hm' => ?_⟩
  · subst h1R; rw [bigRat_mkNorm_eq_ofRat_div_sq zn zd hzd0] at hm'
    have hAtRat : BigRat.At st' tr (BigRat.ofRat ((zn : Rat) / (zd : Rat))) =
        BigRat.AtRat st' tr ((zn : Rat) / (zd : Rat)) := rfl
    rw [hAtRat] at hm'
    fsep_apply [CaFullAt.mono hExt] at hm'
    have s1 := sep_mono (P' := Fp st') (hMo st st' · hExt) (fperm% hm' : (Fp st ⋆ _) m')
    exact hOk st' m' ⟨hst', hExt⟩ (fperm% (hRe st' (BigRat.AtRat st' tr ((zn : Rat) / (zd : Rat)) ⋆
      CaFullAt st' resPtr xr ⋆ R) m' (fperm% s1)))
  · subst h0R
    have s1 := sep_mono (P' := Fp st') (fun _ x => hMo st st' _ hExt x)
      (fperm% hm' : (Fp st ⋆ _) m')
    have s2 := sep_mono (P' := CaFullAt st' resPtr xr) (fun _ x => CaFullAt.mono hExt x)
      (fperm% s1 : (CaFullAt st resPtr xr ⋆ _) m')
    have hC := hRe st' (BigRat.Slot tr ⋆ CaFullAt st' resPtr xr ⋆ R) m' (fperm% s2)
    exact hFail st' m' ⟨hst', hExt⟩ (fperm% hC)

private theorem caConj_call_arb_pos_ext_imag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {i : Nat} (hi : i < cs.exts.length) {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec) (hst : st.Wf)
    (heEq : cs.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hK : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ r : CReal, e.enc.2.contains r → (0 : CReal) < r) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
      (Arg.var L.poolPtr, Arg.var (L.extsPtr + BitVec.ofNat 64 (224 * i) + 176#64), ()) k) m := by
  obtain ⟨Fp, hSp, _, _⟩ := caCtxFullAt_split_pool_qqbar_ext hi heEq hKind hm
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  obtain ⟨mAc, mOAc, huAc, hdAc, hAc, hOAc⟩ := sep_iff.mp
    (fperm% hSp : (AcbAt st (ePtr + 136#64) e.enc ⋆ _) m)
  obtain ⟨mER, mEI, rfl, hdERI, hER, hEI⟩ := sep_iff.mp hAc
  rw [show ePtr + 136#64 + 40#64 = ePtr + 176#64 by rw [BitVec.add_assoc]; rfl] at hEI
  have hmArb := sep_iff.mpr ⟨mER.union mEI, mOAc, huAc, hdAc,
    sep_iff.mpr ⟨mER, mEI, rfl, hdERI, hER, hEI⟩, hOAc⟩
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  exact ⟨st, e.enc.2, _, hst, fperm% hmArb, hK⟩

private theorem caConj_call_arb_pos_acb_imag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx nb : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {v : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec) (hst : st.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ AcbAt st nb v ⋆ R) m)
    (hK : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ r : CReal, v.2.contains r → (0 : CReal) < r) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
      (Arg.var L.poolPtr, Arg.var (nb + 40#64), ()) k) m := by
  obtain ⟨Fp, hSp, _, _⟩ := caCtxFullAt_split_pool
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (AcbAt st nb v ⋆ R)) m)
  obtain ⟨mNb, mONb, huNb, hdNb, hNb, hONb⟩ := sep_iff.mp
    (fperm% hSp : (AcbAt st nb v ⋆ _) m)
  obtain ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩ := sep_iff.mp hNb
  have hm2 := sep_iff.mpr ⟨mNR.union mNI, mONb, huNb, hdNb,
    sep_iff.mpr ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩, hONb⟩
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  exact ⟨st, v.2, _, hst, fperm% hm2, hK⟩

private theorem caConj_call_acb_neg_ext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx nb : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {i : Nat} (hi : i < cs.exts.length) {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex}
    (isQEnc : Bool) {M : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec) (hst : st.Wf)
    (heEq : cs.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z)
    (hMmono : ∀ s1 s2 m0, s1.Extends s2 → M s1 m0 → M s2 m0)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot nb ⋆ M st ⋆ R) m)
    (hOk : ∀ (st' : PoolState) (m' : Mem 64), CaPoolStep st st' →
      (CaCtxFullAt L ctx st' ar cs ⋆ AcbAt st' nb (caAcbNeg (if isQEnc then e.qEnc else e.enc)) ⋆
       M st' ⋆ R) m' → wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), CaPoolStep st st' →
      (CaCtxFullAt L ctx st' ar cs ⋆ AcbSlot nb ⋆ M st' ⋆ R) m' → wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "acb_neg"
      (Arg.var L.poolPtr, Arg.var nb,
       Arg.var (L.extsPtr + BitVec.ofNat 64 (224 * i) + if isQEnc then 56#64 else 136#64), ())
      k) m := by
  obtain ⟨Fp, hSp, hMo, hRe⟩ := caCtxFullAt_split_pool_qqbar_ext hi heEq hKind
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot nb ⋆ M st ⋆ R)) m)
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  have hPack : ∀ {st' : PoolState} {P' : Mem 64 → Prop} {m0 : Mem 64},
      st.Extends st' →
      (BiPool.At L.poolPtr st' ⋆ FmpzPolyAt st' (ePtr + 32#64) poly ⋆
       AcbAt st' (ePtr + 56#64) e.qEnc ⋆ AcbAt st' (ePtr + 136#64) e.enc ⋆
       Fp st ⋆ M st ⋆ P') m0 → (CaCtxFullAt L ctx st' ar cs ⋆ M st' ⋆ P') m0 := by
    intro st' P' m0 hE h
    have s1 := sep_mono (P' := Fp st') (hMo st st' · hE) (fperm% h : (Fp st ⋆ _) m0)
    have s2 := sep_mono (P' := M st') (hMmono st st' · hE) (fperm% s1 : (M st ⋆ _) m0)
    exact fperm% (hRe st' (M st' ⋆ P') m0 (fperm% s2))
  cases isQEnc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  · refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, e.enc, _, hst, fperm% hSp, fun rc st' m' _ hPS => ?_⟩
    dsimp only; refine ⟨fun h1N hm' => ?_, fun h0N hm' => ?_⟩
    · subst h1N; fsep_apply [FmpzPolyAt.mono hPS.2, AcbAt.mono (p := ePtr + 56#64) hPS.2] at hm'
      exact hOk st' m' hPS (fperm% (hPack hPS.2 (fperm% hm')))
    · subst h0N; fsep_apply [FmpzPolyAt.mono hPS.2, AcbAt.mono (p := ePtr + 56#64) hPS.2] at hm'
      exact hFail st' m' hPS (fperm% (hPack hPS.2 (fperm% hm')))
  · refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, e.qEnc, _, hst, fperm% hSp, fun rc st' m' _ hPS => ?_⟩
    dsimp only; refine ⟨fun h1N hm' => ?_, fun h0N hm' => ?_⟩
    · subst h1N; fsep_apply [FmpzPolyAt.mono hPS.2, AcbAt.mono (p := ePtr + 136#64) hPS.2] at hm'
      exact hOk st' m' hPS (fperm% (hPack hPS.2 (fperm% hm')))
    · subst h0N; fsep_apply [FmpzPolyAt.mono hPS.2, AcbAt.mono (p := ePtr + 136#64) hPS.2] at hm'
      exact hFail st' m' hPS (fperm% (hPack hPS.2 (fperm% hm')))

private theorem caConj_copy_qqbar_conj_encl {L : CaCtxLayout} {ctx qc nb : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {i : Nat} (hi : i < cs.exts.length) {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64}
    (heEq : cs.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z)
    (hlen2 : 2 ≤ poly.length) (hRoot : evalZPolyC poly z = (0, 0))
    (hQSep : CaQqbarQSep poly z e.qEnc)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FmpzPolyAt st qc poly ⋆ region (qc + 24#64) 40 ⋆
      region (qc + 64#64) 40 ⋆ AcbAt st nb (caAcbNeg e.qEnc) ⋆ R) m) :
    let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
    ∃ r0 r1 r2 r3 r4 i0 i1 i2 i3 i4 : BitVec 64,
      let mr1 := storeMem m i64 (qc + 24#64) r0; let mr2 := storeMem mr1 i64 (qc + 32#64) r1
      let mr3 := storeMem mr2 i64 (qc + 40#64) r2; let mr4 := storeMem mr3 i64 (qc + 48#64) r3
      let mr5 := storeMem mr4 i64 (qc + 56#64) r4; let mi1 := storeMem mr5 i64 (qc + 64#64) i0
      let mi2 := storeMem mi1 i64 (qc + 72#64) i1; let mi3 := storeMem mi2 i64 (qc + 80#64) i2
      let mi4 := storeMem mi3 i64 (qc + 88#64) i3; let mi5 := storeMem mi4 i64 (qc + 96#64) i4
      loadVal m i64 (ePtr + 56#64) = some r0 ∧ storeOk m i64 (qc + 24#64) ∧
      loadVal mr1 i64 (ePtr + 64#64) = some r1 ∧ storeOk mr1 i64 (qc + 32#64) ∧
      loadVal mr2 i64 (ePtr + 72#64) = some r2 ∧ storeOk mr2 i64 (qc + 40#64) ∧
      loadVal mr3 i64 (ePtr + 80#64) = some r3 ∧ storeOk mr3 i64 (qc + 48#64) ∧
      loadVal mr4 i64 (ePtr + 88#64) = some r4 ∧ storeOk mr4 i64 (qc + 56#64) ∧
      loadVal mr5 i64 (nb + 40#64) = some i0 ∧ storeOk mr5 i64 (qc + 64#64) ∧
      loadVal mi1 i64 (nb + 48#64) = some i1 ∧ storeOk mi1 i64 (qc + 72#64) ∧
      loadVal mi2 i64 (nb + 56#64) = some i2 ∧ storeOk mi2 i64 (qc + 80#64) ∧
      loadVal mi3 i64 (nb + 64#64) = some i3 ∧ storeOk mi3 i64 (qc + 88#64) ∧
      loadVal mi4 i64 (nb + 72#64) = some i4 ∧ storeOk mi4 i64 (qc + 96#64) ∧
      (CaCtxFullAt L ctx st ar cs ⋆ CaDeps.QqbarQSepAt st qc poly (CComplex.cConj z) ⋆
       AcbAt st nb (caAcbNeg e.qEnc) ⋆ R) mi5 := by
  obtain ⟨Fp, hSp, _, hRe⟩ := caCtxFullAt_split_pool_qqbar_ext hi heEq hKind
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (FmpzPolyAt st qc poly ⋆
      region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ AcbAt st nb (caAcbNeg e.qEnc) ⋆ R)) m)
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  obtain ⟨mQE, mOQE, huQE, hdQE, hQE, hOQE⟩ := sep_iff.mp
    (fperm% hSp : (AcbAt st (ePtr + 56#64) e.qEnc ⋆ _) m)
  obtain ⟨mQR, mQI, rfl, hdQRI, hQR, hQI⟩ := sep_iff.mp hQE
  have hm1 := sep_iff.mpr ⟨mQR.union mQI, mOQE, huQE, hdQE,
    sep_iff.mpr ⟨mQR, mQI, rfl, hdQRI, hQR, hQI⟩, hOQE⟩
  obtain ⟨r0, r1, r2, r3, r4, hr0, hsr0, hr1, hsr1, hr2, hsr2, hr3, hsr3, hr4, hsr4, hmR⟩ :=
    caConj_copy_arb5_off (src := ePtr) (dst := qc) (s0 := 56#64) (s1 := 64#64) (s2 := 72#64)
      (s3 := 80#64) (s4 := 88#64) (d0 := 24#64) (d1 := 32#64) (d2 := 40#64) (d3 := 48#64)
      (d4 := 56#64) rfl rfl rfl rfl rfl rfl rfl rfl
      (fperm% hm1 : (ArbAt st (ePtr + 56#64) e.qEnc.1 ⋆ region (qc + 24#64) 40 ⋆ _) m)
  refine ⟨r0, r1, r2, r3, r4, ?_⟩; dsimp only
  generalize storeMem (storeMem (storeMem (storeMem (storeMem m i64 (qc + 24#64) r0)
    i64 (qc + 32#64) r1) i64 (qc + 40#64) r2) i64 (qc + 48#64) r3) i64 (qc + 56#64) r4 = mr5
    at hmR ⊢
  obtain ⟨mNB, mONB, huNB, hdNB, hNB, hONB⟩ := sep_iff.mp
    (fperm% hmR : (AcbAt st nb (caAcbNeg e.qEnc) ⋆ _) mr5)
  obtain ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩ := sep_iff.mp hNB
  have hmR1 := sep_iff.mpr ⟨mNR.union mNI, mONB, huNB, hdNB,
    sep_iff.mpr ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩, hONB⟩
  obtain ⟨i0, i1, i2, i3, i4, hi0, hsi0, hi1, hsi1, hi2, hsi2, hi3, hsi3, hi4, hsi4, hmI⟩ :=
    caConj_copy_arb5_off (src := nb) (dst := qc) (s0 := 40#64) (s1 := 48#64) (s2 := 56#64)
      (s3 := 64#64) (s4 := 72#64) (d0 := 64#64) (d1 := 72#64) (d2 := 80#64) (d3 := 88#64)
      (d4 := 96#64) rfl rfl rfl rfl rfl rfl rfl rfl (fperm% hmR1 :
      (ArbAt st (nb + 40#64) (caAcbNeg e.qEnc).2 ⋆ region (qc + 64#64) 40 ⋆ _) mr5)
  refine ⟨i0, i1, i2, i3, i4, hr0, hsr0, hr1, hsr1, hr2, hsr2, hr3, hsr3, hr4, hsr4,
    hi0, hsi0, hi1, hsi1, hi2, hsi2, hi3, hsi3, hi4, hsi4, ?_⟩
  generalize storeMem (storeMem (storeMem (storeMem (storeMem mr5 i64 (qc + 64#64) i0)
    i64 (qc + 72#64) i1) i64 (qc + 80#64) i2) i64 (qc + 88#64) i3) i64 (qc + 96#64) i4 = mi5
    at hmI ⊢
  have hRepQE := sep_mono (P' := AcbAt st (ePtr + 56#64) e.qEnc)
    (fun _ h => by unfold AcbAt; fperm h) (fperm% hmI :
      ((ArbAt st (ePtr + 56#64) e.qEnc.1 ⋆ ArbAt st (ePtr + 56#64 + 40#64) e.qEnc.2) ⋆ _) mi5)
  have hRepNB := sep_mono (P' := AcbAt st nb (caAcbNeg e.qEnc))
    (fun _ h => by unfold AcbAt; fperm h) (fperm% hRepQE :
      ((ArbAt st nb (caAcbNeg e.qEnc).1 ⋆ ArbAt st (nb + 40#64) (caAcbNeg e.qEnc).2) ⋆ _) mi5)
  have hQqAt := sep_mono (P' := CaDeps.QqbarQSepAt st qc poly (CComplex.cConj z))
    (fun _ h => by
      refine ⟨(e.qEnc.1, caArbNeg e.qEnc.2), hlen2, ?_, caQqbarQSep_conj hQSep, ?_⟩
      · rw [← cConj_evalZPolyC, hRoot]
        exact CComplex.ext rfl CReal.neg_zero
      · have hAcb : AcbAt st (qc + 24#64) (e.qEnc.1, caArbNeg e.qEnc.2) =
            (ArbAt st (qc + 24#64) e.qEnc.1 ⋆ ArbAt st (qc + 64#64) (caArbNeg e.qEnc.2)) := by
          funext m0; unfold AcbAt
          rw [show qc + 24#64 + 40#64 = qc + 64#64 by rw [BitVec.add_assoc]; rfl]
        rw [hAcb]; dsimp only [caAcbNeg] at h; fperm h)
    (fperm% hRepNB : ((FmpzPolyAt st qc poly ⋆
      ArbAt st (qc + 24#64) e.qEnc.1 ⋆ ArbAt st (qc + 64#64) (caAcbNeg e.qEnc).2) ⋆ _) mi5)
  have hC := hRe st (CaDeps.QqbarQSepAt st qc poly (CComplex.cConj z) ⋆
    AcbAt st nb (caAcbNeg e.qEnc) ⋆ R) mi5 (fperm% hQqAt)
  fperm hC

private theorem caConj_call_neg_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx resPtr : BitVec 64}
    {st st1 : PoolState} {ar ar1 : ArenaState} {cs cs1 : CaCtxState}
    {e : CaExtEntry} {xr1 : CaElemRef} {P R : Mem 64 → Prop} {m1 : Mem 64}
    (hNeg : Γ.Has "ca_neg" caNegFullSpec) (hStep1 : CaStep st st1 ar ar1 cs cs1)
    (hwf1 : CaElemWf cs1 xr1) (hsc1 : caFieldScale cs1 (caElemFieldIdx xr1) = 1)
    (hDen1 : caDen cs1.toRef xr1 = some e.kind.denote)
    (hNegEq : caCNeg e.kind.denote = CComplex.cConj e.kind.denote)
    (hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 resPtr xr1 ⋆ P ⋆ R) m1)
    (hQ : CaConjExtGenPost L ctx resPtr st ar cs e R Q) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
      (Arg.var ctx, Arg.var resPtr, Arg.var resPtr, ()) fun p => .ret (Arg.var p.1, ())) m1 := by
  refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st1, ar1, cs1, xr1, P ⋆ R, hStep1.1, hStep1.2.2.1, hwf1,
    caConj_unary_self_pre (fperm% hm1), fun rcN stN arN csN xrN mN hrcN hStepN => ?_⟩
  dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hmN => ?_, fun h0N hmN => ?_⟩
  · subst h1N; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := mN) (P := P) hStepN.2.2.1 (fperm% hmN)
    exact (hQ 1#64 stN arF csN xrN mN (Or.inr rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepN) (CaStep.of_arena hStepN.1 harF hExtF))).1 rfl
      hwfN (hscN hsc1) (by rw [hDenN _ hDen1 trivial, hNegEq]) (fperm% hmF)
  · subst h0N; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := mN) (P := P) hStepN.2.2.1 (fperm% hmN)
    exact (hQ 0#64 stN arF csN (.rat 0) mN (Or.inl rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepN) (CaStep.of_arena hStepN.1 harF hExtF))).2 rfl
      (fperm% hmF)

private theorem caConj_call_inv_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx resPtr : BitVec 64}
    {st st1 : PoolState} {ar ar1 : ArenaState} {cs cs1 : CaCtxState}
    {e : CaExtEntry} {z : CComplex} {xr1 : CaElemRef} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hInv : Γ.Has "ca_inv" caInvFullSpec) (hStep1 : CaStep st st1 ar ar1 cs cs1)
    (hwf1 : CaElemWf cs1 xr1) (hsc1 : caFieldScale cs1 (caElemFieldIdx xr1) = 1)
    (hDenE : e.kind.denote = z) (hDen1 : caDen cs1.toRef xr1 = some z)
    (hUnit : z.1 * z.1 + z.2 * z.2 = 1)
    (hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 resPtr xr1 ⋆ R) m1)
    (hQ : CaConjExtGenPost L ctx resPtr st ar cs e R Q) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_inv"
      (Arg.var ctx, Arg.var resPtr, Arg.var resPtr, ()) fun p => .ret (Arg.var p.1, ())) m1 := by
  obtain ⟨hzNe, hInvEq⟩ := cConj_unit_circle hUnit
  refine wp_call_spec hInv ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st1, ar1, cs1, xr1, R, hStep1.1, hStep1.2.2.1, hwf1,
    caConj_unary_self_pre hm1, fun rcI stI arI csI xrI mI hrcI hStepI => ?_⟩
  dsimp only; refine ⟨fun h1I hwfI hscI _ _ hDenI _ _ hmI => ?_, fun h0I hmI => ?_⟩
  · subst h1I; fsteps_straight
    exact (hQ 1#64 stI arI csI xrI mI (Or.inr rfl) (CaStep.trans hStep1 hStepI)).1 rfl
      hwfI (hscI hsc1) (by rw [hDenI z hDen1 hzNe, hInvEq, hDenE]) hmI
  · subst h0I; fsteps_straight
    exact (hQ 0#64 stI arI csI (.rat 0) mI (Or.inl rfl) (CaStep.trans hStep1 hStepI)).2 rfl hmI

private theorem caConj_call_set_qqbar_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx resPtr qc : BitVec 64}
    {st st1 : PoolState} {ar ar1 : ArenaState} {cs cs1 : CaCtxState}
    {i : Nat} (hi : i < cs1.exts.length)
    {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex} {xr1 : CaElemRef}
    {P R : Mem 64 → Prop} {m1 : Mem 64}
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec) (hStep1 : CaStep st st1 ar ar1 cs cs1)
    (heEq : cs1.exts[i]'hi = e) (hKind : e.kind = .qqbar poly z) (hNeI : poly ≠ [1, 0, 1])
    (hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 resPtr xr1 ⋆
      CaDeps.QqbarQSepAt st1 qc poly (CComplex.cConj z) ⋆ P ⋆ R) m1)
    (hQ : CaConjExtGenPost L ctx resPtr st ar cs e R Q) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_qqbar"
      (Arg.var ctx, Arg.var resPtr, Arg.var qc, ()) fun p => .ret (Arg.var p.1, ())) m1 := by
  have hSl := sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
    (fperm% hm1 : (CaFullAt st1 resPtr xr1 ⋆ _) m1)
  refine wp_call_spec hSetQqbar ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st1, ar1, cs1, poly, CComplex.cConj z, P ⋆ R, hStep1.1, hStep1.2.2.1,
    fperm% hSl, fun rcQ stQ arQ csQ xrQ mQ hrcQ hPSQ hcsQ hLogQ hCQQ => ?_⟩
  have hCQstep : cs1.CanonQuad → csQ.CanonQuad := fun hCQ1 => by
    refine hCQQ hCQ1 ⟨fun hp => absurd hp hNeI, fun d hd hp => ?_⟩
    have heCQ := hCQ1 e (by rw [← heEq]; exact List.getElem_mem hi)
    rw [CaExtEntry.CanonQuad, hKind] at heCQ
    rw [heCQ.2 d hd hp]; exact CComplex.ext rfl CReal.neg_zero
  have hStepQ : CaStep st1 stQ ar1 arQ cs1 csQ :=
    ⟨hPSQ.1, hPSQ.2.1, hPSQ.2.2.1, hPSQ.2.2.2, hcsQ, hCQstep, hLogQ⟩
  dsimp only; refine ⟨fun h1Q hwfQ hscQ hDenQ hmQ => ?_, fun h0Q hmQ => ?_⟩
  · subst h1Q; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mQ)
      (P := CaDeps.QqbarQSepAt stQ qc poly (CComplex.cConj z) ⋆ P) hPSQ.2.2.1
      (fperm% hmQ)
    exact (hQ 1#64 stQ arF csQ xrQ mQ (Or.inr rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepQ) (CaStep.of_arena hPSQ.1 harF hExtF))).1 rfl
      hwfQ hscQ (by rw [hKind]; exact hDenQ) (fperm% hmF)
  · subst h0Q; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mQ)
      (P := CaDeps.QqbarQSepAt stQ qc poly (CComplex.cConj z) ⋆ P) hPSQ.2.2.1
      (fperm% hmQ)
    exact (hQ 0#64 stQ arF csQ (.rat 0) mQ (Or.inl rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepQ) (CaStep.of_arena hPSQ.1 harF hExtF))).2 rfl
      (fperm% hmF)

private theorem caConj_call_sub_trace_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx resPtr trC : BitVec 64}
    {st st1 : PoolState} {ar ar1 : ArenaState} {cs cs1 : CaCtxState}
    {e : CaExtEntry} {c0 c1 c2 : Int} {z : CComplex} {xr1 : CaElemRef}
    {P R : Mem 64 → Prop} {m1 : Mem 64}
    (hSub : Γ.Has "ca_sub" caSubFullSpec) (hStep1 : CaStep st st1 ar ar1 cs cs1)
    (hwf1 : CaElemWf cs1 xr1) (hsc1 : caFieldScale cs1 (caElemFieldIdx xr1) = 1)
    (hcs1Wf : cs1.Wf L) (hDenE : e.kind.denote = z) (hDen1 : caDen cs1.toRef xr1 = some z)
    (hc2 : c2 ≠ 0) (hy : z.2 ≠ 0) (hRoot : evalZPolyC [c0, c1, c2] z = (0, 0))
    (hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 trC (.rat ((-c1 : Rat) / (c2 : Rat))) ⋆
      CaFullAt st1 resPtr xr1 ⋆ P ⋆ R) m1)
    (hQ : CaConjExtGenPost L ctx resPtr st ar cs e R Q) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
      (Arg.var ctx, Arg.var resPtr, Arg.var trC, Arg.var resPtr, ())
      fun p => .ret (Arg.var p.1, ())) m1 := by
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st1, ar1, cs1, .rat ((-c1 : Rat) / (c2 : Rat)), xr1,
    CaFullAt st1 trC (.rat ((-c1 : Rat) / (c2 : Rat))) ⋆ (P ⋆ R),
    hStep1.1, hStep1.2.2.1, trivial, hwf1,
    caConj_binPre_self_right (F := P ⋆ R) (m := m1) (fperm% hm1),
    fun rcS stS arS csS xrS mS hrcS hStepS => ?_⟩
  dsimp only; refine ⟨fun h1S hwfS hscS hDenS _ hmS => ?_, fun h0S hmS => ?_⟩
  · subst h1S; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mS)
      (P := CaFullAt st1 trC (.rat ((-c1 : Rat) / (c2 : Rat))) ⋆ P) hStepS.2.2.1
      (fperm% hmS)
    exact (hQ 1#64 stS arF csS xrS mS (Or.inr rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepS) (CaStep.of_arena hStepS.1 harF hExtF))).1 rfl
      hwfS (hscS (caFieldScale_zero hcs1Wf) hsc1)
      (by rw [hDenS _ _ rfl hDen1 trivial, quad_nonreal_conj_eq_trace_sub hc2 hy hRoot, hDenE])
      (fperm% hmF)
  · subst h0S; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mS)
      (P := CaFullAt st1 trC (.rat ((-c1 : Rat) / (c2 : Rat))) ⋆ P) hStepS.2.2.1
      (fperm% hmS)
    exact (hQ 0#64 stS arF csS (.rat 0) mS (Or.inl rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepS) (CaStep.of_arena hStepS.1 harF hExtF))).2 rfl
      (fperm% hmF)

private theorem caConj_call_set_fmpq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {L : CaCtxLayout} {ctx trC tr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {q : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec) (hst : st.Wf) (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot trC ⋆ BigRat.AtRat st tr q ⋆ R) m)
    (hK : ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ CaFullAt st trC (.rat q) ⋆ BigRat.AtRat st tr q ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpq"
      (Arg.var ctx, Arg.var trC, Arg.var tr, ()) k) m := by
  have hPre : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot trC ⋆
      (fun m0 => BigRatReads st m0 tr q ∧ (BigRat.AtRat st tr q ⋆ R) m0)) m := by
    obtain ⟨mL, mRR, hu, hd, hL, hRR⟩ := sep_iff.mp (fperm% hm :
      ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot trC) ⋆ (BigRat.AtRat st tr q ⋆ R)) m)
    obtain ⟨mTr, hSubTr, hTr⟩ := memSub_of_sep_left hRR
    have h0 : ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot trC) ⋆
        (fun m0 => BigRatReads st m0 tr q ∧ (BigRat.AtRat st tr q ⋆ R) m0)) m :=
      sep_iff.mpr ⟨mL, mRR, hu, hd, hL, ⟨⟨mTr, hSubTr, hTr⟩, hRR⟩⟩
    fperm h0
  refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, q, BigRat.AtRat st tr q ⋆ R, hst, har, hPre,
    fun ar' m' har' hExt' hm' => hK ar' m' har' hExt' (fperm% hm')⟩

/-! ## 3. `ca_conj_ext_gen_wp` (Fn 29) -/

private theorem ca_conj_ext_gen_wp_qqbar (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealSpec) (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec) (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec) (hInv : Γ.Has "ca_inv" caInvFullSpec)
    {L : CaCtxLayout} {ctx resPtr extIdx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hst : st.Wf) (har : ar.Wf)
    (hGet : cs.exts[extIdx.toNat]? = some e) (hKind : e.kind = .qqbar poly z)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ R) m)
    (hQ : CaConjExtGenPost L ctx resPtr st ar cs e R Q) :
    Func.wp Γ ca_conj_ext_gen.body (ctx, resPtr, extIdx, ()) m Q X := by
  have hlt : extIdx.toNat < cs.exts.length := (List.getElem?_eq_some_iff.mp hGet).1
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    rw [← bv64_mul_224_eq, BitVec.ofNat_toNat]; rfl
  dsimp only [Func.wp, ca_conj_ext_gen, ca_conj_ext_gen_body]; fsteps_straight
  refine wp_ld (caCtxFullAt_load_exts (fperm% hm)) ?_; fsteps_straight
  rw [hmul224]; let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)
  refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, R, hst, har, hm, fun rc1 st1 ar1 cs1 xr1 m1 hrc1 hStep1 hExtsEq => ?_⟩
  dsimp only; refine ⟨fun h1 hwf1 hsc1 hDen1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard
    have hGet1 : cs1.exts[extIdx.toNat]? = some e := hExtsEq ▸ hGet
    have hDenE : e.kind.denote = z := by rw [hKind]; rfl
    have hDen1E : caDen cs1.toRef xr1 = some z := by have h := hDen1 e hGet1; rwa [hDenE] at h
    have hcs1Wf := (caCtxFullAt_unpack (fperm% hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)).1
    have hlt1 : extIdx.toNat < cs1.exts.length := hExtsEq ▸ hlt
    have heEq1 : cs1.exts[extIdx.toNat]'hlt1 = e :=
      Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hGet1)
    have heWf1 : e.WfAt cs1 extIdx.toNat := heEq1 ▸ hcs1Wf.2.2.2.2.2.1 extIdx.toNat hlt1
    have hRootZ : evalZPolyC poly z = (0, 0) := by have hw := heWf1.1; rw [hKind] at hw; exact hw.2
    have hEncZ : e.enc.contains z := by have hc := heWf1.2.1; rwa [hDenE] at hc
    have hQwf : zPolyIsNormal poly ∧ 2 ≤ poly.length ∧ CaQqbarQSep poly z e.qEnc := by
      have h := heWf1.2.2; rw [hKind] at h; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    obtain ⟨_, hs1, tail1, _, hsl1, htl1, _, hFlat1⟩ :=
      caConj_qqbar_ext_unpack hlt1 heEq1 hKind (m := m1) (fperm% hm1)
    have hplenLt : poly.length < 2 ^ 58 :=
      Nat.lt_of_le_of_lt (hsl1 ▸ Nat.le_add_right hs1.length tail1.length) htl1
    have hplenNat := sq_ofNat_lt58 hplenLt
    have hldKind1 : loadVal m1 i64 ePtr = some 0#64 := loadVal_cell64 (fperm% hFlat1)
    have hFailR : ∀ st' ar' (P : Mem 64 → Prop) m', CaPolyStep st1 st' ar1 ar' →
        (CaCtxFullAt L ctx st' ar' cs1 ⋆ P ⋆ CaFullAt st' resPtr xr1 ⋆ R) m' → Q (0#64, ()) m' :=
      fun st' ar' P m' hPS hm' => by
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hPS.2.2.1
          (fperm% (sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (fperm% hm' : (CaFullAt st' resPtr xr1 ⋆ _) m')))
        exact (hQ 0#64 st' arF cs1 (.rat 0) m' (Or.inl rfl) (CaStep.trans hStep1 (CaStep.of_poly
          ⟨hPS.1, hPS.2.1, harF, ArenaState.Extends.trans hPS.2.2.2 hExtF⟩))).2 rfl (fperm% hmF)
    have hldP := caCtxFullAt_load_poly (fperm% hm1); have hPl := caCtxFullAt_load_pool (fperm% hm1)
    have hldAr := caCtxFullAt_load_arena (fperm% hm1)
    fsteps_straight; refine ⟨0#64, hldKind1, ?_⟩; fguard; fsteps_straight
    refine ⟨0#64, hldKind1, ?_⟩; fguard; fsteps_straight; refine ⟨L.polyPtr, hldP, ?_⟩
    fsteps_straight; refine ⟨L.poolPtr, hPl, ?_⟩; fsteps_straight; refine ⟨L.polyPtr, hldP, ?_⟩
    fsteps_straight; refine ⟨L.arenaPtr, hldAr, ?_⟩; fsteps_straight
    refine ⟨0#64, hldKind1, ?_⟩; fguard; fsteps_straight
    refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, e.enc, _, hStep1.1, fperm% hFlat1, ?_⟩; dsimp only; fsteps_straight
    fbranch hReal hNotReal
    · fsteps_straight; have hIsR : caAcbIsReal e.enc = true := by
        cases h : caAcbIsReal e.enc with | true => rfl | false => simp [h] at hReal
      exact (hQ 1#64 st1 ar1 cs1 xr1 m1 (Or.inr rfl) hStep1).1 rfl hwf1 hsc1 (by
        rw [hDen1 e hGet1, hDenE]; congr 1; exact CComplex.ext rfl (by
          dsimp only [CComplex.cConj]; rw [caAcbIsReal_contains_im_zero hIsR hEncZ,
            CReal.neg_zero])) hm1
    · fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFlat1)) ?_; fsteps_straight
      let InvMid : Mem 64 → Prop := fun m' => ∃ st' ar', CaPolyStep st1 st' ar1 ar' ∧
        poly ≠ [1, 0, 1] ∧ (CaCtxFullAt L ctx st' ar' cs1 ⋆ CaFullAt st' resPtr xr1 ⋆ R) m'
      refine wp_join0 (fun m' => m' = m1 ∧ poly ≠ [1, 0, 1]) ?_ ?_
      · rintro _ m' ⟨hm1Eq, hNeI⟩; subst m'; dsimp only [Blocks.get_here]
        refine wp_join0 InvMid ?_ ?_
        · rintro _ mU ⟨stU, arU, hPSU, hNeI, hmU⟩; dsimp only [Blocks.get_here]
          refine wp_join0 InvMid ?_ ?_
          · rintro _ mG ⟨stG, arG, hPSG, hNeI, hmG⟩; fsteps_straight
            have hAl8 := sq_align8_8n (Nat.le_trans (by decide) hQwf.2.1) hplenLt
            refine wp_ca_arena_alloc_opt (al := 104) hAlloc hPSG.2.2.1 rfl 104#64 rfl (by decide)
              (fperm% hmG) (fun qc ar2 m2 har2 hExt2 hm2 => ?_); fsteps_straight
            refine wp_ca_arena_alloc_opt (al := 80) hAlloc har2 rfl 80#64 rfl (by decide)
              (fperm% hm2) (fun nb ar3 m3 har3 hExt3 hm3 => ?_); fsteps_straight
            refine wp_ca_arena_alloc_opt (al := 8 * poly.length) hAlloc har3 rfl
              (BitVec.ofNat 64 (8 * poly.length)) (bv64_mul_8_eq poly.length) hAl8
              (fperm% hm3) (fun csCopy ar4 m4 har4 hExt4 hm4 => ?_)
            have hPSG4 : CaPolyStep st1 stG ar1 ar4 := CaPolyStep.trans hPSG ⟨hPSG.1,
              PoolState.Extends.refl stG, har4,
              ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4)⟩
            have hFail4 : Q (0#64, ()) m4 := hFailR stG ar4 _ m4 hPSG4 (fperm% hm4)
            fsteps_straight; fbranch hq0 hqNz; · fsteps_straight; exact hFail4
            fbranch hn0 hnNz; · fsteps_straight; exact hFail4
            fbranch hc0 hcNz; · fsteps_straight; exact hFail4
            simp only [show qc ≠ 0#64 from hqNz, show nb ≠ 0#64 from hnNz,
              show csCopy ≠ 0#64 from hcNz, ↓reduceIte] at hm4
            obtain ⟨mCs, mOCs, huCs, hdCs, hRegCs, hOCs⟩ := sep_iff.mp
              (fperm% hm4 : (region csCopy (8 * poly.length) ⋆ _) m4)
            obtain ⟨ws0, hwsLen, hArrCs⟩ :=
              region_to_array64C poly.length csCopy (fk_mul8_le64 hplenLt) hRegCs
            have hm4A : (CaCtxFullAt L ctx stG ar4 cs1 ⋆ region qc 104 ⋆ region nb 80 ⋆
                array64 csCopy ([] ++ ws0.drop 0) ⋆ CaFullAt stG resPtr xr1 ⋆ R) m4 := by
              have h1 := sep_iff.mpr ⟨mCs, mOCs, huCs, hdCs, hArrCs, hOCs⟩
              simp only [List.nil_append, List.drop_zero]; fperm h1
            fsteps_straight; refine wp_while_record (α := Nat × List (BitVec 64))
              (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => poly.length - s.1)
              (fun s => s.1 ≤ poly.length ∧ s.2.length = s.1 ∧
                BigIntListDenotes stG s.2 (poly.take s.1))
              (fun s => CaCtxFullAt L ctx stG ar4 cs1 ⋆ region qc 104 ⋆ region nb 80 ⋆
                array64 csCopy (s.2 ++ ws0.drop s.1) ⋆ CaFullAt stG resPtr xr1 ⋆ R) emp
              (fun Jc hJc => by
                fsteps_straight; exact hJc (0, []) m4 ⟨Nat.zero_le _, rfl, trivial⟩ (fperm% hm4A))
              (fun Jc ⟨j, copied⟩ mlJ ⟨hjLe, hcpLen, hcpDen⟩ hmlJ ihC => ?_)
            have hjNat : (BitVec.ofNat 64 j).toNat = j := sq_ofNat_le_lt58 hjLe hplenLt
            dsimp only [Blocks.get_here]; fsteps_straight; fbranch hjLt hjGe
            · have hjLtP : j < poly.length := by rw [hjNat, hplenNat] at hjLt; exact hjLt
              obtain ⟨cPtrJ, hjH, hldCP, hldCj, hDenJ⟩ :=
                caConj_qqbar_load_coeff hlt1 heEq1 hKind hjLtP (m := mlJ) (fperm% hmlJ)
              fsteps_straight; refine ⟨cPtrJ, hldCP, ?_⟩; fsteps_straight; refine ⟨hjH, hldCj, ?_⟩
              fsteps_straight
              have hjLtW : j < (copied ++ ws0.drop j).length := by
                rw [List.length_append, List.length_drop, hcpLen, hwsLen, Nat.add_sub_cancel' hjLe]
                exact hjLtP
              obtain ⟨hsOk, hmS⟩ := store_array64 hjH (i := j) hjLtW
                (fperm% hmlJ : (array64 csCopy (copied ++ ws0.drop j) ⋆ _) mlJ)
              rw [← show BitVec.ofNat 64 j * (8 : BitVec 64) = BitVec.ofNat 64 (8 * j) from
                bv64_mul_8_eq j] at hsOk hmS
              refine wp_st hsOk ?_; fsteps_straight
              rw [list_set_append_drop hcpLen (hwsLen.symm ▸ hjLtP)] at hmS
              rw [sq_bv_add1_eq hjLtP hplenLt]
              refine ihC (j + 1, copied ++ [hjH]) _ (fk_sub_dec' hjLtP)
                ⟨Nat.succ_le_of_lt hjLtP, by simp [hcpLen],
                by rw [List.take_succ_eq_append_getElem hjLtP]
                   exact bigIntListDenotes_snoc_sq hcpDen hDenJ⟩ (fperm% hmS)
            · have hjEq : j = poly.length := by
                rw [hjNat, hplenNat] at hjGe; exact Nat.le_antisymm hjLe hjGe
              subst j; rw [List.take_length] at hcpDen
              rw [List.drop_of_length_le (Nat.le_of_eq hwsLen), List.append_nil] at hmlJ
              obtain ⟨hs0, hs1, hs2, hmP3⟩ := caConj_store_fmpzPoly3_mem hQwf.1 hcpLen
                (hcpLen.symm ▸ hplenLt) hcpDen (m := mlJ) (fperm% hmlJ)
              fsteps_straight; refine wp_st hs0 ?_; fsteps_straight; refine wp_st hs1 ?_
              fsteps_straight; refine wp_st hs2 ?_; fsteps_straight
              generalize storeMem (storeMem (storeMem mlJ i64 qc csCopy) i64 (qc + 8#64)
                (BitVec.ofNat 64 poly.length)) i64 (qc + 16#64) (BitVec.ofNat 64 poly.length) = mP3
                at hmP3 ⊢
              fsep_apply [caTail_region80_to_acbSlot] at hmP3
              refine caConj_call_acb_neg_ext hlt1 true hAcbNeg hPSG.1 heEq1 hKind
                (M := fun s => FmpzPolyAt s qc poly ⋆ CaFullAt s resPtr xr1)
                (fun _ _ _ hE h => by
                  fsep_apply [FmpzPolyAt.mono hE, CaFullAt.mono hE] at h; fperm h)
                (fperm% hmP3) (fun stN mN hPSN hmN => by
                  fguard; simp only [↓reduceIte] at hmN
                  obtain ⟨r0, r1, r2, r3, r4, i0, i1, i2, i3, i4, hr0, hsr0, hr1, hsr1, hr2, hsr2,
                    hr3, hsr3, hr4, hsr4, hi0, hsi0, hi1, hsi1, hi2, hsi2, hi3, hsi3, hi4, hsi4,
                    hmC⟩ := caConj_copy_qqbar_conj_encl hlt1 heEq1 hKind hQwf.2.1 hRootZ hQwf.2.2
                      (m := mN) (fperm% hmN)
                  fsteps_straight; refine wp_ld hr0 ?_; fsteps_straight; refine wp_st hsr0 ?_
                  fsteps_straight; refine wp_ld hr1 ?_; fsteps_straight; refine wp_st hsr1 ?_
                  fsteps_straight; refine wp_ld hr2 ?_; fsteps_straight; refine wp_st hsr2 ?_
                  fsteps_straight; refine wp_ld hr3 ?_; fsteps_straight; refine wp_st hsr3 ?_
                  fsteps_straight; refine wp_ld hr4 ?_; fsteps_straight; refine wp_st hsr4 ?_
                  fsteps_straight; refine wp_ld hi0 ?_; fsteps_straight; refine wp_st hsi0 ?_
                  fsteps_straight; refine wp_ld hi1 ?_; fsteps_straight; refine wp_st hsi1 ?_
                  fsteps_straight; refine wp_ld hi2 ?_; fsteps_straight; refine wp_st hsi2 ?_
                  fsteps_straight; refine wp_ld hi3 ?_; fsteps_straight; refine wp_st hsi3 ?_
                  fsteps_straight; refine wp_ld hi4 ?_; fsteps_straight; refine wp_st hsi4 ?_
                  fsteps_straight; dsimp only [Arg.val]
                  exact caConj_call_set_qqbar_ret hlt1 hSetQqbar (CaStep.trans hStep1
                    (CaStep.of_poly (CaPolyStep.trans hPSG4
                      ⟨hPSN.1, hPSN.2, har4, ArenaState.Extends.refl ar4⟩))) heEq1 hKind hNeI
                    (P := AcbAt stN nb (caAcbNeg e.qEnc)) (fperm% hmC) hQ)
                (fun stN mN hPSN hmN => by
                  fguard; fsteps_straight; exact hFailR stN ar4 _ mN
                    (CaPolyStep.trans hPSG4 ⟨hPSN.1, hPSN.2, har4, ArenaState.Extends.refl ar4⟩)
                    (fperm% hmN))
          · intro Jgen hJgen; fsteps_straight; fbranch hGe3 hLt3
            · have hlenGe3 : 3 ≤ poly.length := by
                rw [hplenNat, show (3 : BitVec 64).toNat = 3 from rfl] at hGe3; exact hGe3
              have h0lt : 0 < poly.length := Nat.lt_of_lt_of_le (by decide) hlenGe3
              have hmlt : poly.length - 1 < poly.length := Nat.sub_lt h0lt (by decide)
              obtain ⟨cPtrU, h0H, hldCP, hld0, hDen0⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                h0lt (m := mU) (fperm% hmU)
              obtain ⟨cPtrU', hdH, hldCP', hldD, hDenD⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                hmlt (m := mU) (fperm% hmU)
              rw [← sq_bv_sub1_eq (Nat.le_trans (by decide) hlenGe3) hplenLt] at hldD
              fsteps_straight; refine ⟨cPtrU, hldCP, ?_⟩; fsteps_straight; refine ⟨h0H, hld0, ?_⟩
              fsteps_straight; refine ⟨cPtrU', hldCP', ?_⟩; fsteps_straight
              refine wp_ld hldD ?_; fsteps_straight
              refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                (fun w => w ≠ 0#64 → z.1 * z.1 + z.2 * z.2 = 1) (fun _ w hw => by
                  dsimp only [Blocks.get_here]; fsteps_straight; fbranch hwNz hwZ
                  · fsteps_straight
                    exact caConj_call_inv_ret hInv (CaStep.trans hStep1 (CaStep.of_poly hPSU))
                      hwf1 hsc1 hDenE hDen1E (hw hwNz) hmU hQ
                  · fsteps_straight; exact hJgen mU ⟨stU, arU, hPSU, hNeI, hmU⟩) (fun Ju hJu => ?_)
              fsteps_straight; refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDenD
                bigInt_denotes_one_sq (fperm% hmU) ?_
              fsteps_straight; fbranch hcdEq hcdNe
              · have hpd1 := cmpInt64_eq_zero_iff_sq.mp hcdEq; fsteps_straight
                refine wp_join0 (fun m' => m' = mU ∧
                    (poly[0]'h0lt = 1 ∨ poly[0]'h0lt = -1)) ?_ ?_
                · rintro _ m' ⟨hmU', hp0⟩; subst m'; fsteps_straight
                  let InvU : BitVec 64 × BitVec 64 × BitVec 64 × Nat → Prop :=
                    fun ⟨azm, ao, alt, j⟩ => j ≤ poly.length ∧
                      (azm ≠ 0#64 → ∀ k (hk : k < j) (hkl : k < poly.length),
                        0 < k → k + 1 < poly.length → poly[k]'hkl = 0) ∧
                      (ao ≠ 0#64 → ∀ k (hk : k < j) (hkl : k < poly.length), poly[k]'hkl = 1) ∧
                      (alt ≠ 0#64 → ∀ k (hk : k < j) (hkl : k < poly.length),
                        poly[k]'hkl = if k % 2 = 0 then 1 else -1)
                  refine wp_while_record (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat)
                    (proj := fun s => (s.1, s.2.1, s.2.2.1, BitVec.ofNat 64 s.2.2.2, ()))
                    (μ := fun s => poly.length - s.2.2.2) InvU (fun _ m' => m' = mU) emp
                    (fun Jw hJw => by
                      fsteps_straight; exact hJw (1#64, 1#64, 1#64, 0) mU ⟨Nat.zero_le _,
                        (fun _ _ hk => nomatch hk), (fun _ _ hk => nomatch hk),
                        (fun _ _ hk => nomatch hk)⟩ (by rw [sep_emp]))
                    (fun Jw ⟨azm, ao, alt, j⟩ ml ⟨hjLe, hazm, hao, halt⟩ hml ihW => ?_)
                  rw [sep_emp] at hml; subst ml
                  have hjNat : (BitVec.ofNat 64 j).toNat = j := sq_ofNat_le_lt58 hjLe hplenLt
                  dsimp only [Blocks.get_here]; fsteps_straight; fbranch hjLt hjGe
                  · have hjLtP : j < poly.length := by rw [hjNat, hplenNat] at hjLt; exact hjLt
                    obtain ⟨cPtrJ, hjH, hldCPJ, hldJ, hDenJ⟩ := caConj_qqbar_load_coeff hlt1 heEq1
                      hKind hjLtP (m := mU) (fperm% hmU)
                    fsteps_straight; refine ⟨cPtrJ, hldCPJ, ?_⟩
                    fsteps_straight; refine ⟨hjH, hldJ, ?_⟩; fsteps_straight
                    refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                      (fun w => w ≠ 0#64 → ∀ k (hk : k < j + 1) (hkl : k < poly.length),
                        0 < k → k + 1 < poly.length → poly[k]'hkl = 0) ?_ ?_
                    · intro _ azm' hazm'; dsimp only [Blocks.get_here]
                      refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                        (fun w => w ≠ 0#64 → ∀ k (hk : k < j + 1) (hkl : k < poly.length),
                          poly[k]'hkl = 1) ?_ ?_
                      · intro _ ao' hao'; dsimp only [Blocks.get_here]
                        refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                          (fun w => w = if j % 2 = 0 then 3#64 else 0xFFFFFFFFFFFFFFFF#64) ?_ ?_
                        · intro _ expA hexpA; dsimp only [Blocks.get_here]
                          refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                            (fun w => w ≠ 0#64 → ∀ k (hk : k < j + 1) (hkl : k < poly.length),
                              poly[k]'hkl = if k % 2 = 0 then 1 else -1) (fun _ alt' halt' => by
                              dsimp only [Blocks.get_here]; fsteps_straight
                              rw [sq_bv_add1_eq hjLtP hplenLt]
                              exact ihW (azm', ao', alt', j + 1) mU (fk_sub_dec' hjLtP)
                                ⟨Nat.succ_le_of_lt hjLtP, hazm', hao', halt'⟩ (by rw [sep_emp]))
                            (fun J4 hJ4 => ?_)
                          fsteps_straight
                          have hDenExp : BigInt.Denotes stU expA (if j % 2 = 0 then 1 else -1) := by
                            rw [hexpA]; split <;>
                              first | exact bigInt_denotes_one_sq | exact bigInt_denotes_neg_one_sq
                          refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDenJ hDenExp
                            (fperm% hmU) ?_
                          fsteps_straight; fbranch hne heq
                          · fsteps_straight; exact hJ4 0#64 (fun h => absurd rfl h)
                          fsteps_straight; exact hJ4 alt (fun ha k hk hkl =>
                            if hkj : k = j then by subst hkj; exact cmpInt64_eq_zero_iff_sq.mp heq
                            else halt ha k (fk_lt_succ_ne hk hkj) hkl)
                        · intro J3 hJ3; fsteps_straight; fbranch hev hod
                          · fsteps_straight
                            exact hJ3 3#64 (by simp [(bv64_and_one_eq_zero_iff j).mp hev])
                          fsteps_straight; exact hJ3 0xFFFFFFFFFFFFFFFF#64 (by
                            simp [show j % 2 ≠ 0 from fun h =>
                              hod ((bv64_and_one_eq_zero_iff j).mpr h)])
                      · intro J2 hJ2; fsteps_straight
                        refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDenJ
                          bigInt_denotes_one_sq (fperm% hmU) ?_
                        fsteps_straight; fbranch hne heq
                        · fsteps_straight; exact hJ2 0#64 (fun h => absurd rfl h)
                        fsteps_straight; exact hJ2 ao (fun ha k hk hkl =>
                          if hkj : k = j then by subst hkj; exact cmpInt64_eq_zero_iff_sq.mp heq
                          else hao ha k (fk_lt_succ_ne hk hkj) hkl)
                    · intro J1 hJ1; fsteps_straight; fbranch hjPos hj0
                      · fsteps_straight; fbranch hjpLt hjpGe
                        · fbranch hcjNz hcjZ
                          · fsteps_straight; exact hJ1 0#64 (fun h => absurd rfl h)
                          fsteps_straight; exact hJ1 azm fun ha k hk hkl hk0 hkp =>
                            if hkj : k = j then
                              by subst hkj; exact (bigInt_denotes_zero_iff_sq hDenJ).mp hcjZ
                            else hazm ha k (fk_lt_succ_ne hk hkj) hkl hk0 hkp
                        · fsteps_straight; have hjp1 : ¬ j + 1 < poly.length := by
                            rw [sq_bv_add1_eq hjLtP hplenLt, hplenNat,
                              fk_ofNat64 (sq_add1_lt58 hjLtP hplenLt)] at hjpGe
                            exact Nat.not_lt_of_ge hjpGe
                          exact hJ1 azm fun ha k hk hkl hk0 hkp =>
                            if hkj : k = j then by subst hkj; exact absurd hkp hjp1
                            else hazm ha k (fk_lt_succ_ne hk hkj) hkl hk0 hkp
                      · fsteps_straight
                        have hjEq0 : j = 0 := by rw [hjNat] at hj0; exact Nat.le_zero.mp hj0
                        exact hJ1 azm fun ha k hk hkl hk0 hkp =>
                          absurd hk0 (Nat.not_lt_of_ge (Nat.le_of_lt_succ (hjEq0 ▸ hk)))
                  · have hjEq : j = poly.length := by
                      rw [hjNat, hplenNat] at hjGe; exact Nat.le_antisymm hjLe hjGe
                    subst j; fsteps_straight
                    refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                      (fun w => w ≠ 0#64 → z.1 * z.1 + z.2 * z.2 = 1)
                      (fun _ w hw => by
                        dsimp only [Blocks.get_here]; fsteps_straight; exact hJu w hw) ?_
                    intro Jyes hJyes; have hu := evalZPolyC_unit_circle hlenGe3 hRootZ hpd1 hp0
                    fsteps_straight; fbranch h1 _h1
                    · fsteps_straight
                      exact hJyes 1#64 fun _ => hu (.inl fun k hk => hazm h1 k hk hk)
                    fbranch h2 _h2
                    · fsteps_straight
                      exact hJyes 1#64 fun _ => hu (.inr (.inl fun k hk => hao h2 k hk hk))
                    fbranch h3 _h3
                    · fsteps_straight
                      exact hJyes 1#64 fun _ => hu (.inr (.inr fun k hk => halt h3 k hk hk))
                    fsteps_straight; exact hJyes 0#64 (fun h => absurd rfl h)
                · intro Jc0 hJc0; fsteps_straight
                  refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDen0 bigInt_denotes_one_sq
                    (fperm% hmU) ?_; fsteps_straight; fbranch hc0Eq1 hc0Ne1
                  · fsteps_straight
                    exact hJc0 mU ⟨rfl, Or.inl (cmpInt64_eq_zero_iff_sq.mp hc0Eq1)⟩
                  fsteps_straight; refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDen0
                    bigInt_denotes_neg_one_sq (fperm% hmU) ?_
                  fsteps_straight; fbranch hc0EqN1 hc0NeN1
                  · fsteps_straight
                    exact hJc0 mU ⟨rfl, Or.inr (cmpInt64_eq_zero_iff_sq.mp hc0EqN1)⟩
                  fsteps_straight; exact hJu 0#64 (fun h => absurd rfl h)
              · fsteps_straight; exact hJu 0#64 (fun h => absurd rfl h)
            · fsteps_straight; exact hJgen mU ⟨stU, arU, hPSU, hNeI, hmU⟩
        · intro Junit hJunit; fsteps_straight; fbranch hEq3 hNe3
          · have hlen3 : poly.length = 3 := by
              have := congrArg BitVec.toNat hEq3
              rwa [hplenNat, show (3 : BitVec 64).toNat = 3 from rfl] at this
            rcases poly with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> simp at hlen3
            have hc2Ne : c2 ≠ 0 := zPolyIsNormal_quad_c2_ne hQwf.1; fsteps_straight
            refine wp_ca_arena_alloc_opt (al := 80) hAlloc hStep1.2.2.1 rfl 80#64 rfl (by decide)
              (fperm% hm1) (fun nb2 ar2 m2 har2 hExt2 hm2 => ?_); fsteps_straight
            refine wp_ca_arena_alloc_opt (al := 16) hAlloc har2 rfl 16#64 rfl (by decide)
              (fperm% hm2) (fun tr ar3 m3 har3 hExt3 hm3 => ?_); fsteps_straight
            refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
              (fperm% hm3) (fun trC ar4 m4 har4 hExt4 hm4 => ?_)
            have hExt14 := ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4)
            have hFail4 : Q (0#64, ()) m4 := hFailR st1 ar4 _ m4
              ⟨hStep1.1, PoolState.Extends.refl st1, har4, hExt14⟩ (fperm% hm4)
            fsteps_straight; fbranch h1 h1Nz; · fsteps_straight; exact hFail4
            fbranch h2 h2Nz; · fsteps_straight; exact hFail4
            fbranch h3 h3Nz; · fsteps_straight; exact hFail4
            simp only [show nb2 ≠ 0#64 from h1Nz, show tr ≠ 0#64 from h2Nz,
              show trC ≠ 0#64 from h3Nz, ↓reduceIte] at hm4
            have hm4Sl := caConj_quad_slots (nb2 := nb2) (tr := tr) (trC := trC) (m := m4)
              (F := CaCtxFullAt L ctx st1 ar4 cs1 ⋆ CaFullAt st1 resPtr xr1 ⋆ R) (fperm% hm4)
            fsteps_straight
            refine wp_join0 (fun m' => ∃ (st' : PoolState) (Pnb : Mem 64 → Prop),
                CaPoolStep st1 st' ∧ z.2 ≠ 0 ∧ (CaCtxFullAt L ctx st' ar4 cs1 ⋆ Pnb ⋆
                  BigRat.Slot tr ⋆ CaFullSlot trC ⋆ CaFullAt st' resPtr xr1 ⋆ R) m') ?_ ?_
            · rintro _ mZ ⟨stZ, Pnb, hPSZ, hyNz, hmZ⟩; dsimp only [Blocks.get_here]; fsteps_straight
              have hPS1Z : CaPolyStep st1 stZ ar1 ar4 := ⟨hPSZ.1, hPSZ.2, har4, hExt14⟩
              obtain ⟨cPtrZ, h1Z, hldCZ, hldC1, hDenC1⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                (by simp : 1 < [c0, c1, c2].length) (m := mZ) (fperm% hmZ)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hDenC1
              refine ⟨cPtrZ, hldCZ, ?_⟩; fsteps_straight; refine ⟨h1Z, hldC1, ?_⟩; fsteps_straight
              refine caConj_call_bi_neg hBiNeg hPSZ.1 hDenC1 (fperm% hmZ)
                (fun negC1 stB mB hPSB hNegRes hmB => ?_)
              have hPS1B : CaPolyStep st1 stB ar1 ar4 :=
                CaPolyStep.trans hPS1Z ⟨hPSB.1, hPSB.2, har4, ArenaState.Extends.refl ar4⟩
              fsteps_straight; fbranch hOom hNegNz
              · fsteps_straight; exact hFailR stB ar4 _ mB hPS1B (fperm% hmB)
              rcases hNegRes with h0 | hDenNegC1; · exact absurd h0 hNegNz
              obtain ⟨cPtrB, h2B, hldCB, hldC2, hDenC2⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                (by simp : 2 < [c0, c1, c2].length) (m := mB) (fperm% hmB)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hDenC2
              fsteps_straight; refine ⟨cPtrB, hldCB, ?_⟩; fsteps_straight; refine ⟨h2B, hldC2, ?_⟩
              fsteps_straight; refine caConj_call_br_norm hBrNorm hPSB.1 hDenNegC1 hDenC2
                (fperm% hmB) (fun stR mR hPSR hmR => by
                  fguard; fsteps_straight; rw [Rat.intCast_neg] at hmR
                  have hPS1R := CaPolyStep.trans hPS1B
                    ⟨hPSR.1, hPSR.2, har4, ArenaState.Extends.refl ar4⟩
                  refine caConj_call_set_fmpq hSetQ hPSR.1 har4 (fperm% hmR)
                    (fun arQ mQ harQ hExtQ hmQ => by
                      fguard; fsteps_straight
                      exact caConj_call_sub_trace_ret hSub (CaStep.trans hStep1 (CaStep.of_poly
                        (CaPolyStep.trans hPS1R
                          ⟨hPSR.1, PoolState.Extends.refl stR, harQ, hExtQ⟩)))
                        hwf1 hsc1 hcs1Wf hDenE hDen1E hc2Ne hyNz hRootZ
                        (P := BigRat.AtRat stR tr ((-c1 : Rat) / (c2 : Rat)) ⋆ Pnb)
                        (fperm% hmQ) hQ))
                (fun stR mR hPSR hmR => by
                  fguard; fsteps_straight; exact hFailR stR ar4 _ mR
                    (CaPolyStep.trans hPS1B ⟨hPSR.1, hPSR.2, har4, ArenaState.Extends.refl ar4⟩)
                    (fperm% hmR))
            · intro Jnz hJnz; fsteps_straight
              have hFallUnit : ∀ stN (P' : Mem 64 → Prop) mN, CaPoolStep st1 stN →
                  (CaCtxFullAt L ctx stN ar4 cs1 ⋆ P' ⋆ CaFullAt stN resPtr xr1 ⋆ R) mN →
                  Junit () mN := fun stN P' mN hPSN hmN => by
                obtain ⟨arF, harF, hExtF, hmF⟩ :=
                  caCtxFullAt_retire_any (m := mN) (P := P') har4 (fperm% hmN)
                exact hJunit mN ⟨stN, arF,
                  ⟨hPSN.1, hPSN.2, harF, ArenaState.Extends.trans hExt14 hExtF⟩, hNeI, fperm% hmF⟩
              refine caConj_call_arb_pos_ext_imag hlt1 hArbPos hStep1.1 heEq1 hKind
                (fperm% hm4Sl) (fun rcP1 hrcP1 hPos1 => ?_)
              fsteps_straight; fbranch hp1Nz hp1Z
              · fsteps_straight; exact hJnz m4 ⟨st1, AcbSlot nb2, CaPoolStep.refl hStep1.1,
                  (hPos1 (hrcP1.resolve_left hp1Nz) z.2 hEncZ.2).2.symm, fperm% hm4Sl⟩
              fsteps_straight; refine caConj_call_acb_neg_ext hlt1 false hAcbNeg hStep1.1 heEq1
                hKind (M := fun s => CaFullAt s resPtr xr1) (fun _ _ _ hE h => CaFullAt.mono hE h)
                (fperm% hm4Sl) (fun stN mN hPSN hmN => by
                  fguard; fsteps_straight; refine caConj_call_arb_pos_acb_imag hArbPos hPSN.1
                    (fperm% hmN) (fun rcP2 hrcP2 hPos2 => ?_); fsteps_straight; fbranch hp2Nz hp2Z
                  · fsteps_straight; have hnyPos :=
                      hPos2 (hrcP2.resolve_left hp2Nz) (-z.2) (arbVal_contains_caArbNeg hEncZ.2)
                    exact hJnz mN ⟨stN, AcbAt stN nb2 (caAcbNeg e.enc), hPSN,
                      fun h0 => by rw [h0, CReal.neg_zero] at hnyPos; exact hnyPos.2 rfl,
                      fperm% hmN⟩
                  fsteps_straight; exact hFallUnit stN (AcbAt stN nb2 (caAcbNeg e.enc) ⋆
                    BigRat.Slot tr ⋆ CaFullSlot trC) mN hPSN (fperm% hmN))
                (fun stN mN hPSN hmN => by
                  fguard; fsteps_straight; exact hFallUnit stN
                    (AcbSlot nb2 ⋆ BigRat.Slot tr ⋆ CaFullSlot trC) mN hPSN (fperm% hmN))
          · fsteps_straight
            exact hJunit m1 ⟨st1, ar1, CaPolyStep.refl hStep1.1 hStep1.2.2.1, hNeI, hm1⟩
      · intro Jquad hJquad; fsteps_straight; fbranch hlenEq3 hlenNe3
        · have hlen3 : poly.length = 3 := by
            have := congrArg BitVec.toNat hlenEq3
            rwa [hplenNat, show (3 : BitVec 64).toNat = 3 from rfl] at this
          have h0lt : 0 < poly.length := hlen3.symm ▸ (by decide : 0 < 3)
          have h1lt : 1 < poly.length := hlen3.symm ▸ (by decide : 1 < 3)
          have h2lt : 2 < poly.length := hlen3.symm ▸ (by decide : 2 < 3)
          have hLd := fun k hk => caConj_qqbar_load_coeff (L := L) (ctx := ctx) (st := st1)
            (ar := ar1) (F' := CaFullAt st1 resPtr xr1 ⋆ R) hlt1 heEq1 hKind (k := k) hk (m := m1)
            (fperm% hm1)
          obtain ⟨c0P, h0H, hldC0P, hldH0, hDenH0⟩ := hLd 0 h0lt
          obtain ⟨c1P, h1H, hldC1P, hldH1, hDenH1⟩ := hLd 1 h1lt
          obtain ⟨c2P, h2H, hldC2P, hldH2, hDenH2⟩ := hLd 2 h2lt
          fsteps_straight; refine ⟨c0P, hldC0P, ?_⟩; fsteps_straight; refine ⟨h0H, hldH0, ?_⟩
          fsteps_straight; refine caConj_call_bi_cmp hCmp hStep1.1 rfl rfl rfl hDenH0
            bigInt_denotes_one_sq (fperm% hm1) ?_; fsteps_straight; fbranch hc0Eq hc0Ne
          · have hp0 : poly[0]'h0lt = 1 := cmpInt64_eq_zero_iff_sq.mp hc0Eq
            fsteps_straight; refine ⟨c1P, hldC1P, ?_⟩; fsteps_straight; refine ⟨h1H, hldH1, ?_⟩
            fbranch hh1Eq hh1Ne
            · have hp1 : poly[1]'h1lt = 0 := (bigInt_denotes_zero_iff_sq hDenH1).mp hh1Eq
              fsteps_straight; refine ⟨c2P, hldC2P, ?_⟩; fsteps_straight; refine ⟨h2H, hldH2, ?_⟩
              fsteps_straight; refine caConj_call_bi_cmp hCmp hStep1.1 rfl rfl rfl hDenH2
                bigInt_denotes_one_sq (fperm% hm1) ?_; fsteps_straight; fbranch hc2Eq hc2Ne
              · fsteps_straight; have hp2 : poly[2]'h2lt = 1 := cmpInt64_eq_zero_iff_sq.mp hc2Eq
                have hPolyEq : poly = [1, 0, 1] := by
                  rcases poly with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
                  simp at hp0 hp1 hp2; rw [hp0, hp1, hp2]
                rw [hPolyEq] at hRootZ
                refine caConj_call_neg_ret hNeg hStep1 hwf1 hsc1 (by rw [hDen1E, hDenE]) ?_
                  (P := emp) (fperm% hm1) hQ
                rw [hDenE]; rcases evalZPolyC_one_zero_one_roots_sq hRootZ with rfl | rfl <;>
                  exact CComplex.ext CReal.neg_zero rfl
              · fsteps_straight; exact hJquad m1 ⟨rfl, fun hp => by subst hp; exact hc2Ne rfl⟩
            · fsteps_straight; exact hJquad m1 ⟨rfl, fun hp => by
                subst hp; exact hh1Ne ((bigInt_denotes_zero_iff_sq hDenH1).mpr rfl)⟩
          · fsteps_straight; exact hJquad m1 ⟨rfl, fun hp => by subst hp; exact hc0Ne rfl⟩
        · fsteps_straight; exact hJquad m1 ⟨rfl, fun hp => by subst hp; exact hlenNe3 rfl⟩
  · subst h0; fguard; fsteps_straight
    exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1

theorem ca_conj_ext_gen_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealSpec) (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hArbZero : Γ.Has "arb_is_zero" arbIsZeroSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec) (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec) :
    ∀ xs m Q X, caConjExtGenFullSpec xs m Q X → Func.wp Γ ca_conj_ext_gen.body xs m Q X := by
  rintro ⟨ctx, resPtr, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, e, R, hst, har, hGet, hm, hQ⟩
  by_cases hQq : ∃ poly z, e.kind = .qqbar poly z
  · rcases hQq with ⟨poly, z, hKind⟩
    exact ca_conj_ext_gen_wp_qqbar Γ hAlloc hCmp hBiNeg hBrNorm hAcbReal hAcbNeg hArbPos hSetQ
      hSetGen hSetQqbar hNeg hSub hInv hst har hGet hKind hm hQ
  have hlt : extIdx.toNat < cs.exts.length := (List.getElem?_eq_some_iff.mp hGet).1
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have heEq : cs.exts[extIdx.toNat]'hlt = e :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hGet)
  have heWf := hcsWf.2.2.2.2.2.1 extIdx.toNat hlt; rw [heEq] at heWf
  have heBv : BitVec.ofNat 64 extIdx.toNat = extIdx :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt extIdx.isLt])
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    calc extIdx * 224 = BitVec.ofNat 64 extIdx.toNat * 224#64 := by rw [heBv]; rfl
      _ = BitVec.ofNat 64 (224 * extIdx.toNat) := bv64_mul_224_eq extIdx.toNat
  dsimp only [Func.wp, ca_conj_ext_gen, ca_conj_ext_gen_body]; fsteps_straight
  refine wp_ld (caCtxFullAt_load_exts (fperm% hm)) ?_; fsteps_straight
  rw [hmul224]
  refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, R, hst, har, hm, fun rc1 st1 ar1 cs1 xr1 m1 hrc1 hStep1 hExtsEq => ?_⟩
  dsimp only; refine ⟨fun h1 hwf1 hsc1 hDen1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fguard
    have hGet1 : cs1.exts[extIdx.toNat]? = some e := by rw [hExtsEq]; exact hGet
    have hDen1E : caDen cs1.toRef xr1 = some e.kind.denote := hDen1 e hGet1
    obtain ⟨hcs1Wf, hUnp1⟩ :=
      caCtxFullAt_unpack (fperm% hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)
    have hlt1 : extIdx.toNat < cs1.exts.length := by rw [hExtsEq]; exact hlt
    have heEq1 : cs1.exts[extIdx.toNat]'hlt1 = e :=
      Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hGet1)
    obtain ⟨_, hExt0⟩ := caExtArrayAt_split_elem_sq hlt1
      (fperm% hUnp1 : (CaExtArrayAt st1 L.extsPtr cs1.exts ⋆ _) m1)
    rw [heEq1] at hExt0
    obtain ⟨mE, mF, huE, hdE, ⟨_, _, hECells⟩, hF⟩ := sep_iff.mp hExt0
    have hExtFlat := sep_iff.mpr ⟨mE, mF, huE, hdE, hECells, hF⟩
    have hldKind : loadVal m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) =
        some (caExtTag e.kind) := loadVal_cell64 (fperm% hExtFlat)
    have hRetId : e.kind.denote.2 = 0 → Q (1#64, ()) m1 := fun hIm =>
      (hQ 1#64 st1 ar1 cs1 xr1 m1 (Or.inr rfl) hStep1).1 rfl hwf1 hsc1
        (by rw [hDen1E]; congr 1
            exact CComplex.ext rfl (by dsimp only [CComplex.cConj]; rw [hIm, CReal.neg_zero])) hm1
    cases hKind : e.kind with
    | qqbar poly z => exact absurd ⟨poly, z, hKind⟩ hQq
    | atanOf _ | atanhOf _ => exfalso; have hw := heWf.2.2; rw [hKind] at hw; exact hw
    | constPi | constLog2 =>
      fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩; rw [hKind]; simp only [caExtTag]
      first | (fguard; fsteps_straight; exact hRetId (by rw [hKind]; rfl))
            | (fguard; fsteps_straight; refine ⟨2#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
               fguard; fsteps_straight; exact hRetId (by rw [hKind]; rfl))
    | sqrtOf _ | expOf _ | logOf _ =>
      have hTag : caExtTag e.kind = 5#64 ∨ caExtTag e.kind = 3#64 ∨ caExtTag e.kind = 4#64 := by
        rw [hKind]; simp [caExtTag]
      have hne1 : caExtTag e.kind ≠ 1#64 := by rcases hTag with h | h | h <;> (rw [h]; decide)
      have hne2 : caExtTag e.kind ≠ 2#64 := by rcases hTag with h | h | h <;> (rw [h]; decide)
      have hne0 : caExtTag e.kind ≠ 0#64 := by rcases hTag with h | h | h <;> (rw [h]; decide)
      have hldPoly1 := caCtxFullAt_load_poly (fperm% hm1)
      have hldPool1 := caCtxFullAt_load_pool (fperm% hm1)
      have hldAr1 := caCtxFullAt_load_arena (fperm% hm1)
      fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩; fguard
      fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩; fguard
      fsteps_straight; refine ⟨L.polyPtr, hldPoly1, ?_⟩; fsteps_straight
      refine ⟨L.poolPtr, hldPool1, ?_⟩; fsteps_straight; refine ⟨L.polyPtr, hldPoly1, ?_⟩
      fsteps_straight; refine ⟨L.arenaPtr, hldAr1, ?_⟩; fsteps_straight
      refine ⟨caExtTag e.kind, hldKind, ?_⟩; fguard; fsteps_straight
      refine wp_join0 (fun m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
          (P : Mem 64 → Prop), CaStep st st' ar ar' cs cs' ∧
          (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr1 ⋆ R) m')
        (fun _ m' ⟨st', ar', cs', P, hSt', hm'⟩ => by
          dsimp only [Blocks.get_here]; fsteps_straight; fsep_apply [caFullAt_to_caFullSlot] at hm'
          obtain ⟨arF, harF, hExtF, hmF⟩ :=
            caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
          exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
            (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF))
        (fun Jfail hJfail => ?_)
      refine wp_join0 (fun m' => m' = m1) (fun _ m' hm' => by
          subst m'; fsteps_straight
          refine wp_ca_arena_alloc_opt (al := 80) hAlloc hStep1.2.2.1 rfl 80#64 rfl (by decide)
            (fperm% hm1) (fun ball ar2 m2 har2 hExt2 hm2 => ?_)
          have hStep02 := CaStep.trans hStep1 (CaStep.of_arena hStep1.1 har2 hExt2)
          fsteps_straight; fbranch hb0 hbNz
          · fsteps_straight
            simp only [hb0, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm2
            fsep_apply [caFullAt_to_caFullSlot] at hm2
            exact (hQ 0#64 st1 ar2 cs1 (.rat 0) m2 (Or.inl rfl) hStep02).2 rfl (fperm% hm2)
          · simp only [show ball ≠ 0#64 from hbNz, ↓reduceIte] at hm2
            fsep_apply [caTail_region80_to_acbSlot] at hm2
            have hEvalPre : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ AcbSlot ball ⋆
                CaReadPre L st1 cs1 resPtr xr1 (CaFullAt st1 resPtr xr1 ⋆ R)) m2 := by
              obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp (fperm% hm2 :
                (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ (AcbSlot ball ⋆ (CaFullAt st1 resPtr xr1 ⋆ R))) m2)
              obtain ⟨mBl, mO, rfl, hdB, hBl, hO⟩ := sep_iff.mp hB
              have hRd : CaReadPre L st1 cs1 resPtr xr1 (CaFullAt st1 resPtr xr1 ⋆ R) mO :=
                ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), hO⟩
              exact fperm% (sep_iff.mpr ⟨mCtx, mBl.union mO, hu, hd, hCtx,
                sep_iff.mpr ⟨mBl, mO, rfl, hdB, hBl, hRd⟩⟩)
            fsteps_straight; refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st1, ar2, cs1, xr1, _, hStep02.1, hStep02.2.2.1, hwf1, hEvalPre,
              fun rcE stE csE vB mE hrcE hStepE => ?_⟩
            dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
            · subst h1E; fguard; have hStep0E := CaStep.trans hStep02 hStepE
              fsep_apply [CaFullAt.mono hStepE.2.1] at hmE
              have hDenE := caDen_mono_ctx hcs1Wf hStepE.2.2.2.2.1 hDen1E
              have hContZ : vB.contains e.kind.denote := hContE _ hDenE
              fsteps_straight; refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
              refine ⟨stE, vB, _, hStep0E.1, fperm% hmE, ?_⟩; dsimp only; fsteps_straight
              fbranch hRealB hNotRealB
              · fsteps_straight; have hIsR : caAcbIsReal vB = true := by
                  cases h : caAcbIsReal vB with
                  | true => rfl | false => rw [h] at hRealB; exact absurd rfl hRealB
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mE)
                  (P := AcbAt stE ball vB) hStep0E.2.2.1 (fperm% hmE)
                exact (hQ 1#64 stE arF csE xr1 mE (Or.inr rfl)
                  (CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF))).1 rfl
                  (caElemWf_mono_ctx hStepE.2.2.2.2.1 hwf1)
                  (by rw [caFieldScale_elem_mono hcs1Wf hStepE.2.2.2.2.1 hwf1]; exact hsc1)
                  (by rw [hDenE]; congr 1; exact CComplex.ext rfl (by
                        dsimp only [CComplex.cConj]
                        rw [caAcbIsReal_contains_im_zero hIsR hContZ, CReal.neg_zero]))
                  (fperm% hmF)
              · obtain ⟨mBl, mO, huB, hdB, hBl, hO⟩ := sep_iff.mp
                  (fperm% hmE : (AcbAt stE ball vB ⋆ _) mE)
                obtain ⟨mR1, mI1, rfl, hdRI, hR1, hI1⟩ := sep_iff.mp hBl
                have hmEFlat := sep_iff.mpr ⟨mR1.union mI1, mO, huB, hdB,
                  sep_iff.mpr ⟨mR1, mI1, rfl, hdRI, hR1, hI1⟩, hO⟩
                fsteps_straight; refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                refine ⟨stE, vB.1, _, hStep0E.1, fperm% hmEFlat, ?_⟩
                dsimp only; fsteps_straight; fbranch hReZ hReNz
                · fsteps_straight; have hRe0 : caArbIsExactZero vB.1 = true := by
                    cases h : caArbIsExactZero vB.1 with
                    | true => rfl | false => rw [h] at hReZ; exact absurd rfl hReZ
                  refine caConj_call_neg_ret hNeg hStep0E (caElemWf_mono_ctx hStepE.2.2.2.2.1 hwf1)
                    (by rw [caFieldScale_elem_mono hcs1Wf hStepE.2.2.2.2.1 hwf1]; exact hsc1)
                    hDenE ?_ (P := AcbAt stE ball vB) (fperm% hmE) hQ
                  have hZ1 : e.kind.denote.1 = 0 := caArbIsExactZero_contains_eq hRe0 hContZ.1
                  exact CComplex.ext
                    (by dsimp only [caCNeg, CComplex.cConj]; rw [hZ1, CReal.neg_zero]) rfl
                · fsteps_straight
                  exact hJfail mE ⟨stE, ar2, csE, AcbAt stE ball vB, hStep0E, fperm% hmE⟩
            · subst h0E; fguard; fsteps_straight; have hStep0E := CaStep.trans hStep02 hStepE
              fsep_apply [caFullAt_to_caFullSlot] at hmE
              obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mE)
                (P := AcbSlot ball) hStep0E.2.2.1 (fperm% hmE)
              exact (hQ 0#64 stE arF csE (.rat 0) mE (Or.inl rfl)
                (CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF))).2 rfl (fperm% hmF))
        (fun Jeval hJeval => by
          fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩
          fbranch _h5 hne5; · fsteps_straight; exact hJeval m1 rfl
          fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩
          fbranch _h3 hne3; · fsteps_straight; exact hJeval m1 rfl
          fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩
          fbranch _h4 hne4; · fsteps_straight; exact hJeval m1 rfl
          exfalso; rcases hTag with h | h | h
          · exact hne5 h
          · exact hne3 h
          · exact hne4 h)
  · subst h0; fguard; fsteps_straight
    exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1

/-! ## 4. `ca_eval_mpoly_ca_wp` (Fn 30) -/

private theorem caEvalMpoly_binPre_self {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st q e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p q e1 e2 (CaFullAt st q e2 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (fperm% hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (fperm% hR))⟩

private theorem caEvalMpoly_copy_pre {L : CaCtxLayout} {ctx dst src : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st src e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst src e (CaFullAt st src e ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (fperm% hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (fperm% hR))⟩

private theorem caEvalMpoly_mono_fail {L : CaCtxLayout} {st0 st1 : PoolState}
    {cs0 cs1 : CaCtxState} {valsPtr pPtr : BitVec 64} {evals : List CaElemRef}
    {P : FmpzMpoly} {R F : Mem 64 → Prop} {m : Mem 64}
    (hSt : st0.Extends st1) (hCs : cs0.Extends cs1)
    (hm : (CaFullArrayAt st0 valsPtr evals ⋆
      (fun mR => MpolySrcReads L st0 cs0 mR pPtr P ∧ R mR) ⋆ F) m) :
    (CaFullArrayAt st1 valsPtr evals ⋆
      (fun mR => MpolySrcReads L st1 cs1 mR pPtr P ∧ R mR) ⋆ F) m := by
  have hA := sep_mono (P' := CaFullArrayAt st1 valsPtr evals)
    (fun _ h => CaFullArrayAt.mono hSt h)
    (fperm% hm : (CaFullArrayAt st0 valsPtr evals ⋆ _) m)
  have hB := sep_mono (P' := fun mR => MpolySrcReads L st1 cs1 mR pPtr P ∧ R mR)
    (fun _ ⟨hS, hR0⟩ => ⟨mpolySrcReads_mono hSt hCs hS, hR0⟩)
    (fperm% hA : ((fun mR => MpolySrcReads L st0 cs0 mR pPtr P ∧ R mR) ⋆ _) m)
  fperm hB

theorem ca_eval_mpoly_ca_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hPowUi : Γ.Has "ca_pow_ui" caPowUiFullSpec) :
    ∀ xs m Q X, caEvalMpolyCaFullSpec xs m Q X → Func.wp Γ ca_eval_mpoly_ca.body xs m Q X := by
  rintro ⟨ctx, resPtr, pPtr, valsPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, P, evals, R, hst, har, hvalsLen, hwfVals, hscVals, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt st valsPtr evals ⋆
      (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR)) m := hm
  obtain ⟨mSub0, _, _, _, hs0, cTail0, _, hCan, hU32, hhsLen0, hallocLt0, _, _, _⟩ :=
    mpolySrcReads_to_fmpzMpolyReads (fperm% hmKeep :
      (CaCtxFullAt L ctx st ar cs ⋆ (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR) ⋆ _) m)
  have hlenLt : P.terms.length < 2 ^ 56 :=
    Nat.lt_of_le_of_lt (hhsLen0 ▸ Nat.le_add_right hs0.length cTail0.length) hallocLt0
  have hlenLt58 : P.terms.length < 2 ^ 58 := Nat.lt_trans hlenLt (by decide)
  have hnvLt : P.nvars < 2 ^ 58 := by
    obtain ⟨mV, _, _, _, hV, _⟩ :=
      sep_iff.mp (fperm% hmKeep : (CaFullArrayAt st valsPtr evals ⋆ _) m)
    exact Nat.lt_of_le_of_lt (hvalsLen ▸ caFullArrayAt_length_bound hV) (by decide)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := fk_ofNat56 hlenLt
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := sq_ofNat_lt58 hnvLt
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (PP : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ PP ⋆ CaFullSlot resPtr ⋆
       CaFullArrayAt st' valsPtr evals ⋆ (fun mR => MpolySrcReads L st' cs' mR pPtr P ∧ R mR)) m' →
         Q (0#64, ()) m' :=
    fun st' ar' cs' PP m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := PP) hSt'.2.2.1 (fperm% hm')
      obtain ⟨m1a, m2a, hu, hd, h1a, ⟨_, h2a⟩⟩ := sep_iff.mp
        (fperm% hmF : ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot resPtr ⋆
          CaFullArrayAt st' valsPtr evals) ⋆
            (fun mR => MpolySrcReads L st' cs' mR pPtr P ∧ R mR)) m')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
        (by have ht := sep_iff.mpr ⟨m1a, m2a, hu, hd, h1a, h2a⟩; fperm ht)
  dsimp only [Func.wp, ca_eval_mpoly_ca, ca_eval_mpoly_ca_body]
  fsteps_straight; refine wp_ld (caCtxFullAt_load_poly (fperm% hmKeep)) ?_
  fsteps_straight; refine wp_ld (caCtxFullAt_load_arena (fperm% hmKeep)) ?_; fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (fperm% hmKeep) (fun acc ar1 m1 har1 hExt1 hm1 => ?_)
  fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun term ar2 m2 har2 hExt2 hm2 => ?_)
  fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun vp ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  have hFailA : Q (0#64, ()) m3 :=
    hFail st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (fperm% hm3)
  fsteps_straight; fbranch ha0 haNz; · fsteps_straight; exact hFailA
  fbranch ht0 htNz; · fsteps_straight; exact hFailA
  fbranch hv0 hvNz; · fsteps_straight; exact hFailA
  simp only [show acc ≠ 0#64 from haNz, show term ≠ 0#64 from htNz, show vp ≠ 0#64 from hvNz,
    ↓reduceIte] at hm3
  fsep_apply! [ca_region144_to_caFullSlot] at hm3
  fsteps_straight; refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, _, hst, har3, fperm% hm3, fun ar4 m4 har4 hExt4 hm4 => ?_⟩
  dsimp only; fsteps_straight
  have hStep04 := CaStep.of_arena (cs := cs) hst har4 (ArenaState.Extends.trans hExt03 hExt4)
  obtain ⟨mSub, hSub, _, _, _, _, _, _, _, _, _, _, _, hPCells⟩ :=
    mpolySrcReads_to_fmpzMpolyReads (L := L) (st := st) (cs := cs) (fperm% hm4 :
      (CaCtxFullAt L ctx st ar4 cs ⋆ (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR) ⋆ _) m4)
  refine ⟨BitVec.ofNat 64 P.nvars,
    loadVal_of_memSub hSub (loadVal_cell64 (fperm% hPCells)), ?_⟩; fsteps_straight
  let termVal : (Nat → CComplex) → MpolyTerm → CComplex := fun env t =>
    CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux env 0 t.exp)
  let InvI : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
    fun ⟨i, stI, arI, csI, accE⟩ =>
      i ≤ P.terms.length ∧ CaStep st stI ar arI cs csI ∧
      CaElemWf csI accE ∧ caFieldScale csI (caElemFieldIdx accE) = 1 ∧
      ∀ env : Nat → CComplex,
        (∀ k, k < evals.length → caDen cs.toRef (evals.getD k (.rat 0)) = some (env k)) →
        caDen csI.toRef accE =
          some ((P.terms.take i).foldl (fun a t => CComplex.cAdd a (termVal env t)) (0, 0))
  let MemI : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
    fun ⟨_, stI, arI, csI, accE⟩ =>
      CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI acc accE ⋆ CaFullSlot term ⋆ CaFullSlot vp ⋆
      CaFullSlot resPtr ⋆ CaFullArrayAt stI valsPtr evals ⋆
        (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR)
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => P.terms.length - s.1) InvI MemI emp
    (fun Ji hJi => by
      fsteps_straight
      exact hJi (0, st, ar4, cs, .rat 0) m4
        ⟨Nat.zero_le _, hStep04, trivial, caFieldScale_zero hcsWf,
         fun _ _ => by simp [caDen, CReal.ofRat_zero]⟩
        (by dsimp only [MemI]; fperm hm4))
    (fun Ji ⟨i, stI, arI, csI, accE⟩ mlI ⟨hiLe, hStepI, hwfAcc, hscAcc, hDenAcc⟩ hmlI ihI => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := sq_ofNat_le_lt58 hiLe hlenLt58
  have hcsIWf : csI.Wf L :=
    (caCtxFullAt_unpack
      (by dsimp only [MemI] at hmlI; fperm hmlI :
        (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)).1
  dsimp only [Blocks.get_here]; fsteps_straight; dsimp only [MemI] at hmlI
  obtain ⟨mSubI, hSubI, cPtrI, _, hsI, cTailI, _, _, _, hhsLenI, _, _, hListDenI, hPCellsI⟩ :=
    mpolySrcReads_to_fmpzMpolyReads (fperm% hmlI :
      (CaCtxFullAt L ctx stI arI csI ⋆ (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR) ⋆ _)
        mlI)
  refine ⟨BitVec.ofNat 64 P.terms.length,
    loadVal_of_memSub hSubI (loadVal_cell64 (fperm% hPCellsI)), ?_⟩
  fbranch hiLt hiGe
  · have hiLtLen : i < P.terms.length := by rw [hiNat, hlenNat] at hiLt; exact hiLt
    have hiHs : i < hsI.length := hhsLenI.symm ▸ hiLtLen
    have hiApp : i < (hsI ++ cTailI).length := by
      rw [List.length_append]; exact Nat.lt_of_lt_of_le hiHs (Nat.le_add_right _ _)
    have hldCi : loadVal mlI i64 (cPtrI + BitVec.ofNat 64 i * (8 : BitVec 64)) =
        some (hsI[i]'hiHs) := by
      have h := loadVal_array64 (i := i) hiApp
        (fperm% hPCellsI : (array64 cPtrI (hsI ++ cTailI) ⋆ _) mSubI)
      rw [List.getElem_append_left hiHs, ← bv64_mul_8_eq i] at h
      exact loadVal_of_memSub hSubI h
    fsteps_straight
    refine ⟨cPtrI, loadVal_of_memSub hSubI (loadVal_cell64 (fperm% hPCellsI)), ?_⟩
    fsteps_straight; refine wp_ld hldCi ?_; fsteps_straight
    have hDenCi : BigInt.Denotes stI (hsI[i]'hiHs) (P.terms[i]'hiLtLen).coeff := by
      have h0 := bigIntListDenotes_getElem hListDenI i hiHs (by rw [List.length_map]; exact hiLtLen)
      simp only [List.getElem_map] at h0; exact h0
    refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stI, arI, csI, (P.terms[i]'hiLtLen).coeff, _, hStepI.1, hStepI.2.2.1, hDenCi,
      fperm% hmlI, fun arZ mZ harZ hExtZ hmZ => ?_⟩
    dsimp only; fguard; fsteps_straight
    have hStep0Z := CaStep.trans hStepI (CaStep.of_arena hStepI.1 harZ hExtZ)
    let ti := P.terms[i]'hiLtLen
    have htiLen : ti.exp.length = P.nvars := (hCan.1 ti (List.getElem_mem hiLtLen)).2
    let InvV : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
      fun ⟨v, stV, arV, csV, termE⟩ =>
        v ≤ P.nvars ∧ CaStep st stV ar arV cs csV ∧ csI.Extends csV ∧ stI.Extends stV ∧
        CaElemWf csV termE ∧ caFieldScale csV (caElemFieldIdx termE) = 1 ∧
        ∀ env : Nat → CComplex,
          (∀ k, k < evals.length → caDen cs.toRef (evals.getD k (.rat 0)) = some (env k)) →
          caDen csV.toRef termE = some (CComplex.cMul (CReal.ofRat (ti.coeff : Rat), 0)
            (evalMonomialCAux env 0 (ti.exp.take v)))
    let MemV : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
      fun ⟨_, stV, arV, csV, termE⟩ =>
        CaCtxFullAt L ctx stV arV csV ⋆ CaFullAt stV acc accE ⋆ CaFullAt stV term termE ⋆
        CaFullSlot vp ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stV valsPtr evals ⋆
        (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR)
    refine wp_while_record
      (α := Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => P.nvars - s.1) InvV MemV emp
      (fun Jv hJv => by
        fsteps_straight
        exact hJv (0, stI, arZ, csI, .rat (ti.coeff : Rat)) mZ
          ⟨Nat.zero_le _, hStep0Z, CaCtxState.Extends.refl csI, PoolState.Extends.refl stI,
           trivial, caFieldScale_zero hcsIWf, fun _ _ => by
            simp only [caDen, List.take_zero, evalMonomialCAux]
            exact congrArg some (CComplex.cMul_one _).symm⟩
          (by dsimp only [MemV]; fperm hmZ))
      (fun Jv ⟨v, stV, arV, csV, termE⟩ mlV
        ⟨hvLe, hStepV, hcsIV, hstIV, hwfT, hscT, hDenT⟩ hmlV ihV => ?_)
    have hvNat : (BitVec.ofNat 64 v).toNat = v := sq_ofNat_le_lt58 hvLe hnvLt
    have hcsVWf : csV.Wf L :=
      (caCtxFullAt_unpack
        (by dsimp only [MemV] at hmlV; fperm hmlV :
          (CaCtxFullAt L ctx stV arV csV ⋆ _) mlV)).1
    dsimp only [Blocks.get_here]; fsteps_straight; dsimp only [MemV] at hmlV
    fbranch hvLt hvGe
    · have hvLtN : v < P.nvars := by rw [hvNat, hnvNat] at hvLt; exact hvLt
      have hvTi : v < ti.exp.length := htiLen.symm ▸ hvLtN
      have hvEv : v < evals.length := hvalsLen.symm ▸ hvLtN
      obtain ⟨mSubV, hSubV, _, ePtrV, _, _, eTailV, _, _, _, _, _, _, hPCellsV⟩ :=
        mpolySrcReads_to_fmpzMpolyReads (L := L) (st := stV) (cs := csV) (fperm% hmlV :
          (CaCtxFullAt L ctx stV arV csV ⋆ (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR) ⋆ _)
            mlV)
      have hEncLen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars :=
        mpolyEncodeExps_length_sq (fun u hu => (hCan.1 u hu).2)
      have hivLt : i * P.nvars + v < (mpolyEncodeExps P.terms).length :=
        hEncLen.symm ▸ sq_mul_lt_mul_add hiLtLen hvLtN
      have hivApp : i * P.nvars + v < (mpolyEncodeExps P.terms ++ eTailV).length := by
        rw [List.length_append]; exact Nat.lt_of_lt_of_le hivLt (Nat.le_add_right _ _)
      have hevLt : ti.exp[v]'hvTi < 2 ^ 32 :=
        hU32 ti (List.getElem_mem hiLtLen) _ (List.getElem_mem hvTi)
      have hldEv : loadVal mlV i32
          (ePtrV + (BitVec.ofNat 64 i * BitVec.ofNat 64 P.nvars + BitVec.ofNat 64 v) *
            (4 : BitVec 64)) =
          some (BitVec.ofNat 32 (ti.exp[v]'hvTi)) := by
        have h := loadVal_array (t := i32) (by decide) (i := i * P.nvars + v) hivApp
          (fperm% hPCellsV :
            (array (t := i32) ePtrV (mpolyEncodeExps P.terms ++ eTailV) ⋆ _) mSubV)
        change loadVal mSubV i32 (ePtrV + BitVec.ofNat 64 (4 * (i * P.nvars + v))) = _ at h
        rw [List.getElem_append_left hivLt,
          mpolyEncodeExps_getElem_sq (fun u hu => (hCan.1 u hu).2) hiLtLen hvLtN hivLt,
          ← bv64_mul_4_eq _, ← bv64_mul_add_uncond i P.nvars v] at h
        exact loadVal_of_memSub hSubV h
      fsteps_straight
      refine ⟨ePtrV, loadVal_of_memSub hSubV (loadVal_cell64 (fperm% hPCellsV)), ?_⟩
      fsteps_straight; refine wp_ld hldEv ?_; fsteps_straight
      refine wp_join0 (fun m1 => ∃ st1 ar1 cs1 term1,
          InvV (v + 1, st1, ar1, cs1, term1) ∧ (MemV (v + 1, st1, ar1, cs1, term1) ⋆ emp) m1)
        (fun _ m1 ⟨st1, ar1, cs1, term1, hInv1, hMem1⟩ => by
          dsimp only [Blocks.get_here]; fsteps_straight; rw [sq_bv_add1_eq hvLtN hnvLt]
          exact ihV (v + 1, st1, ar1, cs1, term1) m1 (fk_sub_dec' hvLtN) hInv1 hMem1)
        (fun Jskip hJskip => ?_)
      fsteps_straight; fbranch heNz heZ
      · have hZext : (BitVec.zeroExtend 64 (BitVec.ofNat 32 (ti.exp[v]'hvTi))).toNat =
          ti.exp[v]'hvTi := by
          simp only
            [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hevLt (by decide))
        fsteps_straight
        have hPowPre : (CaCtxFullAt L ctx stV arV csV ⋆
            CaUnaryPre L stV csV vp (valsPtr + BitVec.ofNat 64 v * (144 : BitVec 64))
              (evals[v]'hvEv)
              (CaFullAt stV acc accE ⋆ CaFullAt stV term termE ⋆ CaFullSlot resPtr ⋆
               CaFullArrayAt stV valsPtr evals ⋆
                 (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR))) mlV := by
          rw [show BitVec.ofNat 64 v * (144 : BitVec 64) = BitVec.ofNat 64 (144 * v) from
            bv64_mul_144_eq v]
          obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
            (fperm% hmlV : (CaCtxFullAt L ctx stV arV csV ⋆ (CaFullSlot vp ⋆ _)) mlV)
          exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
            caFullSlot_caReads_to_unaryPre (L := L) (st := stV) (cs := csV) (fperm% hB)
              (fun mR hR => caFullArrayAt_getElem_reads hvEv
                (R := CaFullAt stV acc accE ⋆ CaFullAt stV term termE ⋆ CaFullSlot resPtr ⋆
                  (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR)) (fperm% hR))⟩
        have hwfVv := caElemWf_mono_ctx hStepV.2.2.2.2.1
          (hwfVals _ (List.getElem_mem hvEv))
        have hscVv : caFieldScale csV (caElemFieldIdx (evals[v]'hvEv)) = 1 := by
          rw [caFieldScale_elem_mono hcsWf hStepV.2.2.2.2.1
            (hwfVals _ (List.getElem_mem hvEv))]
          exact hscVals _ (List.getElem_mem hvEv)
        refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stV, arV, csV, evals[v]'hvEv, _, hStepV.1, hStepV.2.2.1, hwfVv, hPowPre,
          fun rcP stP arP csP vpE mP hrcP hStepP => ?_⟩
        dsimp only; refine ⟨fun h1P hwfVp hscVp hDenVp _ hmP => ?_, fun h0P hmP => ?_⟩
        · subst h1P; fguard
          have hStep0P := CaStep.trans hStepV hStepP
          fsep_apply! [CaFullAt.mono hStepP.2.1] at hmP
          have hmP1 := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mP)
            hStepP.2.1 hStepP.2.2.2.2.1 (fperm% hmP)
          have hMulPre := caEvalMpoly_binPre_self (p := term) (q := vp) (m := mP)
            (F := CaFullAt stP acc accE ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stP valsPtr evals ⋆
              (fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR)) (fperm% hmP1)
          have hscTP : caFieldScale csP (caElemFieldIdx termE) = 1 := by
            rw [caFieldScale_elem_mono hcsVWf hStepP.2.2.2.2.1 hwfT]; exact hscT
          fsteps_straight; refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stP, arP, csP, termE, vpE, _, hStep0P.1, hStep0P.2.2.1,
            caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfT, hwfVp, hMulPre,
            fun rcM stM arM csM termM mM hrcM hStepM => ?_⟩
          dsimp only; refine ⟨fun h1M hwfTM hscTM hDenTM _ _ hmM => ?_, fun h0M hmM => ?_⟩
          · subst h1M; fguard; fsteps_straight
            have hStepPM := CaStep.trans hStepP hStepM
            fsep_apply [caFullAt_to_caFullSlot (p := vp),
              CaFullAt.mono (p := acc) hStepM.2.1] at hmM
            have hmM1 := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mM)
              hStepM.2.1 hStepM.2.2.2.2.1 (fperm% hmM)
            refine hJskip mM ⟨stM, arM, csM, termM,
              ⟨Nat.succ_le_of_lt hvLtN, CaStep.trans hStepV hStepPM,
               CaCtxState.Extends.trans hcsIV hStepPM.2.2.2.2.1,
               PoolState.Extends.trans hstIV hStepPM.2.1, hwfTM, hscTM hscTP (hscVp hscVv),
               fun env hEnv => ?_⟩, by dsimp only [MemV]; fperm hmM1⟩
            have hV0 := hEnv v hvEv
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvEv, Option.getD_some] at hV0
            have hVpSome := hDenVp (env v) (caDen_mono_ctx hcsWf hStepV.2.2.2.2.1 hV0)
            rw [hZext] at hVpSome
            have hRes := hDenTM _ _
              (caDen_mono_ctx hcsVWf hStepP.2.2.2.2.1 (hDenT env hEnv)) hVpSome
            rw [hRes, evalMonomialCAux_split env 0 ti.exp v hvTi, Nat.zero_add, CComplex.cMul_assoc]
          · subst h0M; fguard; fsteps_straight
            have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mM)
              hStepM.2.1 hStepM.2.2.2.2.1 (fperm% hmM)
            exact hFail stM arM csM _ mM (CaStep.trans hStep0P hStepM) (fperm% hB)
        · subst h0P; fguard; fsteps_straight
          have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mP)
            hStepP.2.1 hStepP.2.2.2.2.1 (fperm% hmP)
          exact hFail stP arP csP _ mP (CaStep.trans hStepV hStepP) (fperm% hB)
      · fsteps_straight
        have he0 : ti.exp[v]'hvTi = 0 := by
          have := congrArg BitVec.toNat heZ
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt] at this
        refine hJskip mlV
          ⟨stV, arV, csV, termE, ⟨Nat.succ_le_of_lt hvLtN, hStepV, hcsIV, hstIV, hwfT, hscT,
            fun env hEnv => ?_⟩,
          by dsimp only [MemV]; fperm hmlV⟩
        rw [hDenT env hEnv, evalMonomialCAux_split env 0 ti.exp v hvTi, he0]
        simp only [caComplexPow, cc_mul_one_p]
    · have hvEq : v = P.nvars := by
        rw [hvNat, hnvNat] at hvGe; exact Nat.le_antisymm hvLe hvGe
      subst v; fsteps_straight
      have hTakeAll : ti.exp.take P.nvars = ti.exp := by rw [← htiLen, List.take_length]
      have hAddPre := caEvalMpoly_binPre_self (p := acc) (q := term) (m := mlV)
        (F := CaFullSlot vp ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stV valsPtr evals ⋆
          (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR)) (fperm% hmlV)
      have hscAccV : caFieldScale csV (caElemFieldIdx accE) = 1 := by
        rw [caFieldScale_elem_mono hcsIWf hcsIV hwfAcc]; exact hscAcc
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stV, arV, csV, accE, termE, _, hStepV.1, hStepV.2.2.1,
        caElemWf_mono_ctx hcsIV hwfAcc, hwfT, hAddPre, fun rcA stA arA csA acc1 mA hrcA hStepA =>
          ?_⟩
      dsimp only; refine ⟨fun h1A hwfA1 hscA1 hDenA1 _ hmA => ?_, fun h0A hmA => ?_⟩
      · subst h1A; fguard; fsteps_straight; rw [sq_bv_add1_eq hiLtLen hlenLt58]
        fsep_apply [caFullAt_to_caFullSlot (p := term)] at hmA
        have h2 := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mA)
          hStepA.2.1 hStepA.2.2.2.2.1 (fperm% hmA)
        refine ihI (i + 1, stA, arA, csA, acc1) mA (fk_sub_dec' hiLtLen)
          ⟨Nat.succ_le_of_lt hiLtLen, CaStep.trans hStepV hStepA, hwfA1, hscA1 hscAccV hscT,
            fun env hEnv => ?_⟩
          (by dsimp only [MemI]; fperm h2)
        have hTSome := hDenT env hEnv; rw [hTakeAll] at hTSome
        rw [hDenA1 _ _ (caDen_mono_ctx hcsIWf hcsIV (hDenAcc env hEnv)) hTSome trivial,
          List.take_succ_eq_append_getElem hiLtLen, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
      · subst h0A; fguard; fsteps_straight
        have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mA)
          hStepA.2.1 hStepA.2.2.2.2.1 (fperm% hmA)
        exact hFail stA arA csA _ mA (CaStep.trans hStepV hStepA) (fperm% hB)
  · have hiEq : i = P.terms.length := by
      rw [hiNat, hlenNat] at hiGe; exact Nat.le_antisymm hiLe hiGe
    subst i; fsteps_straight
    have hCpPre := caEvalMpoly_copy_pre (m := mlI)
      (F := CaFullSlot term ⋆ CaFullSlot vp ⋆ CaFullArrayAt stI valsPtr evals ⋆
        (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR)) (fperm% hmlI)
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, stI, arI, csI, accE, _, hStepI.1, hStepI.2.2.1, hwfAcc, hCpPre,
      fun rcC arC mC hrcC harC hExtC => ?_⟩
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; fsteps_straight
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
        (P := CaFullAt stI acc accE ⋆ CaFullSlot term ⋆ CaFullSlot vp) harC (fperm% hmC)
      obtain ⟨m1a, m2a, hu, hd, h1a, ⟨_, h2a⟩⟩ := sep_iff.mp
        (fperm% hmF : ((CaCtxFullAt L ctx stI arF csI ⋆ CaFullAt stI resPtr accE ⋆
          CaFullArrayAt stI valsPtr evals) ⋆
            (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR)) mC)
      refine (hQ 1#64 stI arF csI accE mC (Or.inr rfl)
        (CaStep.trans hStepI
          (CaStep.of_arena hStepI.1 harF (ArenaState.Extends.trans hExtC hExtF)))).1 rfl
        hwfAcc hscAcc (fun env hEnv => ?_)
          (by have ht := sep_iff.mpr ⟨m1a, m2a, hu, hd, h1a, h2a⟩; fperm ht)
      have h0 := hDenAcc env hEnv; rw [List.take_length] at h0; exact h0
    · subst h0C; fsteps_straight
      exact hFail stI arC csI _ mC (CaStep.trans hStepI (CaStep.of_arena hStepI.1 harC hExtC))
        (fperm% hmC)

#assert_std3 ca_conj_ext_gen_wp
#assert_std3 ca_eval_mpoly_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
