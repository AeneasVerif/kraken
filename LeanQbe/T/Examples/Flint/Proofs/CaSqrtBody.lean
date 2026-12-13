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
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared Conjugation, Field & Mpoly Helpers -/

theorem bv64_mul_4_eq (n : Nat) :
    BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_96_eq (n : Nat) :
    BitVec.ofNat 64 n * 96#64 = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96#64 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_add_uncond (a b c : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem bv64_and_one_eq_zero_iff (j : Nat) :
    (BitVec.ofNat 64 j &&& 1#64) = 0#64 ↔ j % 2 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_zero,
      show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
      show (0#64 : BitVec 64).getLsbD 0 = false from rfl, Bool.and_true] at h0
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · exact h2
    · rw [h2] at h0; simp at h0
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    omega

theorem caArbIsExactZero_contains_eq {v : ArbVal} {r : CReal}
    (hZ : caArbIsExactZero v = true) (hC : v.contains r) : r = 0 := by
  cases v with
  | indet => simp [caArbIsExactZero] at hZ
  | ball b =>
    simp only [caArbIsExactZero, decide_eq_true_eq] at hZ
    rcases hZ with ⟨hm, hr⟩
    simp only [ArbVal.contains, CReal.inBall, hm, hr] at hC
    have h0 : CReal.ofRat ((0 : Rat) - 0) = 0 := by rw [Rat.sub_self]; exact CReal.ofRat_zero
    have h1 : CReal.ofRat ((0 : Rat) + 0) = 0 := by rw [Rat.add_zero]; exact CReal.ofRat_zero
    rw [h0, h1] at hC
    exact CReal.le_antisymm hC.2 hC.1

theorem caAcbIsReal_contains_im_zero {v : AcbVal} {z : CComplex}
    (hR : caAcbIsReal v = true) (hC : v.contains z) : z.2 = 0 :=
  caArbIsExactZero_contains_eq hR hC.2

theorem creal_mul_eq_zero_sq {a b : CReal} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right; have hinv := CReal.mul_inv_cancel ha
    have h0 : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    have h1 : a⁻¹ * (a * b) = b := by grind
    exact h1 ▸ h0

theorem evalZPolyC_one_zero_one_roots_sq {z : CComplex}
    (h : evalZPolyC [1, 0, 1] z = (0, 0)) : z = (0, 1) ∨ z = (0, -1) := by
  simp only [evalZPolyC] at h
  have hr : (1 : CReal) + (z.1 * z.1 - z.2 * z.2) = 0 := by
    have := congrArg Prod.fst h; simp only [CComplex.cAdd, CComplex.cMul] at this; grind
  have hi : z.1 * z.2 + z.2 * z.1 = 0 := by
    have := congrArg Prod.snd h; simp only [CComplex.cAdd, CComplex.cMul] at this; grind
  have hx0 : z.1 = 0 := by
    apply Classical.byContradiction; intro hne
    have h2x : (2 : CReal) * z.1 ≠ 0 := by grind
    have hy0 : z.2 = 0 := by
      have : ((2 : CReal) * z.1) * z.2 = 0 := by grind
      rcases creal_mul_eq_zero_sq this with h1 | h2
      · exact absurd h1 h2x
      · exact h2
    rw [hy0] at hr
    have hsq : (0 : CReal) ≤ z.1 * z.1 := CReal.sq_nonneg z.1
    have h1lt : (0 : CReal) < 1 := CReal.zero_lt_one
    have hge1 : (1 : CReal) ≤ 1 + z.1 * z.1 := by grind
    rw [show 1 + z.1 * z.1 = 0 by grind] at hge1
    exact h1lt.2 (CReal.le_antisymm h1lt.1 hge1)
  rw [hx0] at hr
  have hy2 : (z.2 - 1) * (z.2 + 1) = 0 := by grind
  rcases creal_mul_eq_zero_sq hy2 with h1 | h2
  · exact Or.inl (by apply CComplex.ext <;> dsimp only <;> grind)
  · exact Or.inr (by apply CComplex.ext <;> dsimp only <;> grind)

theorem cmpInt64_eq_zero_iff_sq {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64; split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · split
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem bigInt_denotes_zero_iff_sq {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

private theorem bigInt_denotes_one_sq {st : PoolState} : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩

private theorem bigInt_denotes_neg_one_sq {st : PoolState} :
    BigInt.Denotes st 0xFFFFFFFFFFFFFFFF#64 (-1) :=
  Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩

private theorem bigRat_mkNorm_eq_ofRat_div_sq (n d : Int) (hd : d ≠ 0) :
    BigRat.mkNorm n d hd = BigRat.ofRat ((n : Rat) / (d : Rat)) := by
  have h1 := BigRat.toRat_mkNorm n d hd
  have h2 : Rat.divInt n d = (n : Rat) / (d : Rat) := Rat.divInt_eq_div n d
  rw [h2] at h1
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
  simp only [CaExtArrayAt] at h1
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  exact ⟨_, by framecalc using h0⟩

theorem caFieldArrayAt_split_elem_sq {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  exact ⟨_, by framecalc using h0⟩

theorem cConj_unit_circle {z : CComplex} (h : z.1 * z.1 + z.2 * z.2 = 1) :
    z ≠ (0, 0) ∧ caComplexInv z = CComplex.cConj z := by
  have hne : z ≠ (0, 0) := by
    intro h0; rw [h0] at h
    exact CReal.zero_lt_one.2 (by grind)
  refine ⟨hne, ?_⟩
  unfold caComplexInv CComplex.cConj; rw [h]
  have h1inv : (1 : CReal)⁻¹ = 1 := by
    have := CReal.mul_inv_cancel (x := (1 : CReal)) (fun h0 => CReal.zero_lt_one.2 h0.symm); grind
  apply CComplex.ext <;> dsimp only <;> rw [h1inv] <;> grind

private theorem cConj_evalZPolyC (p : FmpzPoly) (z : CComplex) :
    CComplex.cConj (evalZPolyC p z) = evalZPolyC p (CComplex.cConj z) := by
  induction p with
  | nil => simp only [evalZPolyC, CComplex.cConj]; apply CComplex.ext <;> dsimp only <;> grind
  | cons c cs ih =>
    simp only [evalZPolyC]
    have hstep : CComplex.cConj (CComplex.cAdd (CReal.ofRat (c : Rat), 0)
        (CComplex.cMul z (evalZPolyC cs z))) =
        CComplex.cAdd (CReal.ofRat (c : Rat), 0)
          (CComplex.cMul (CComplex.cConj z) (CComplex.cConj (evalZPolyC cs z))) := by
      apply CComplex.ext <;> dsimp only [CComplex.cConj, CComplex.cAdd, CComplex.cMul] <;> grind
    rw [hstep, ih]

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
        rw [← CReal.ofRat_neg]; congr 1; grind]; grind
    · rw [show CReal.ofRat (-b.mid + b.rad) = -CReal.ofRat (b.mid - b.rad) by
        rw [← CReal.ofRat_neg]; congr 1; grind]; grind

private theorem caQqbarQSep_conj {P : FmpzPoly} {z : CComplex} {b : AcbVal}
    (hs : CaQqbarQSep P z b) : CaQqbarQSep P (CComplex.cConj z) (b.1, caArbNeg b.2) := by
  refine ⟨⟨hs.1.1, arbVal_contains_caArbNeg hs.1.2⟩, fun w hw hroot => ?_⟩
  have hcw : b.contains (CComplex.cConj w) :=
    ⟨hw.1, by have h2 := arbVal_contains_caArbNeg hw.2; rwa [caArbNeg_caArbNeg] at h2⟩
  have hrcw : evalZPolyC P (CComplex.cConj w) = (0, 0) := by
    rw [← cConj_evalZPolyC, hroot]; apply CComplex.ext <;> dsimp only [CComplex.cConj] <;> grind
  have heq := hs.2 (CComplex.cConj w) hcw hrcw
  rw [← heq]; apply CComplex.ext <;> dsimp only [CComplex.cConj] <;> grind

private theorem quad_nonreal_conj_eq_trace_sub {c0 c1 c2 : Int} {z : CComplex}
    (hc2 : c2 ≠ 0) (hy : z.2 ≠ 0) (hroot : evalZPolyC [c0, c1, c2] z = (0, 0)) :
    CComplex.cSub (CReal.ofRat ((-c1 : Rat) / (c2 : Rat)), 0) z = CComplex.cConj z := by
  have him : z.2 * (CReal.ofRat (c1 : Rat) + (2 : CReal) * CReal.ofRat (c2 : Rat) * z.1) = 0 := by
    have h2 := congrArg Prod.snd hroot; simp only [evalZPolyC, CComplex.cAdd, CComplex.cMul] at h2
    grind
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
          (2 : CReal) * CReal.ofRat (c2 : Rat) * z.1 := by grind
    rw [h1, htrMul]; grind
  have hre : CReal.ofRat ((-c1 : Rat) / (c2 : Rat)) - z.1 = z.1 := by
    have := (creal_mul_eq_zero_sq hdiff0).resolve_left hc2R; grind
  apply CComplex.ext <;> dsimp only [CComplex.cSub, CComplex.cConj]
  · exact hre
  · grind

private theorem cComplex_normSq_pow (z : CComplex) :
    ∀ n : Nat, (caComplexPow z n).1 * (caComplexPow z n).1 +
      (caComplexPow z n).2 * (caComplexPow z n).2 = CReal.pow (z.1 * z.1 + z.2 * z.2) n
  | 0 => by simp only [caComplexPow, CReal.pow]; grind
  | n + 1 => by
    simp only [caComplexPow, CComplex.cMul, CReal.pow]; have ih := cComplex_normSq_pow z n; grind

private theorem unit_circle_of_pow_eq_pm_one {z : CComplex} {n : Nat} (hn : 1 ≤ n)
    (h : caComplexPow z n = (1, 0) ∨ caComplexPow z n = (-1, 0)) :
    z.1 * z.1 + z.2 * z.2 = 1 := by
  have hlt1 : ∀ {a : CReal} {k : Nat}, 0 ≤ a → a < 1 → 1 ≤ k → CReal.pow a k < 1 := by
    intro a k ha hlt hk; induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa only [CReal.pow, CReal.mul_one] using hlt
      | succ m' =>
        have h1 : a * CReal.pow a (m' + 1) ≤ a * 1 :=
          CReal.mul_le_mul_of_nonneg_left (ih (by omega)).1 ha
        rw [CReal.mul_one] at h1
        exact ⟨CReal.le_trans h1 hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ h1))⟩
  have hgt1 : ∀ {a : CReal} {k : Nat}, 1 < a → 1 ≤ k → 1 < CReal.pow a k := by
    intro a k hgt hk; induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa only [CReal.pow, CReal.mul_one] using hgt
      | succ m' =>
        have h1 : a * 1 ≤ a * CReal.pow a (m' + 1) :=
          CReal.mul_le_mul_of_nonneg_left (ih (by omega)).1
            (CReal.le_trans CReal.zero_lt_one.1 hgt.1)
        rw [CReal.mul_one] at h1
        exact ⟨CReal.le_trans hgt.1 h1, fun heq => hgt.2 (CReal.le_antisymm hgt.1 (heq ▸ h1))⟩
  have hnn : (0 : CReal) ≤ z.1 * z.1 + z.2 * z.2 :=
    CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
  have hpow : CReal.pow (z.1 * z.1 + z.2 * z.2) n = 1 := by
    rw [← cComplex_normSq_pow]; rcases h with h1 | h1 <;> (rw [h1]; dsimp only; grind)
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
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  | c :: rest, hall => by
    have hc0 : c = 0 := hall c (List.mem_cons_self ..)
    have hih := evalZPolyC_zeros_append_one z rest (fun u hu => hall u (List.mem_cons_of_mem c hu))
    simp only [List.cons_append, evalZPolyC, hc0, Rat.intCast_zero, CReal.ofRat_zero, hih,
      List.length_cons, caComplexPow]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem evalZPolyC_all_one_mul (z : CComplex) :
    ∀ l : List Int, (∀ c ∈ l, c = 1) →
      CComplex.cMul (CComplex.cSub (1, 0) z) (evalZPolyC l z) =
        CComplex.cSub (1, 0) (caComplexPow z l.length)
  | [], _ => by
    simp only [evalZPolyC, List.length_nil, caComplexPow]
    apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cSub] <;> grind
  | c :: rest, hall => by
    have hc1 : c = 1 := hall c (List.mem_cons_self ..)
    have hih := evalZPolyC_all_one_mul z rest (fun u hu => hall u (List.mem_cons_of_mem c hu))
    simp only [evalZPolyC, hc1, Rat.intCast_one, CReal.ofRat_one, List.length_cons, caComplexPow]
    have h1 := congrArg Prod.fst hih; have h2 := congrArg Prod.snd hih
    simp only [CComplex.cMul, CComplex.cSub] at h1 h2 ⊢
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub] <;> grind

private theorem evalZPolyC_alt_one_mul (z : CComplex) :
    ∀ (l : List Int) (s : Int),
      (∀ i (hi : i < l.length), l[i]'hi = if i % 2 = 0 then s else -s) →
      CComplex.cMul (CComplex.cAdd (1, 0) z) (evalZPolyC l z) =
        CComplex.cMul (CReal.ofRat (s : Rat), 0)
          (CComplex.cSub (1, 0) (caComplexPow (caCNeg z) l.length))
  | [], s, _ => by
    simp only [evalZPolyC, List.length_nil, caComplexPow]
    apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cAdd, CComplex.cSub] <;> grind
  | c :: rest, s, hall => by
    have hcs : c = s := by
      have h0 := hall 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte] at h0; exact h0
    have hrest : ∀ i (hi : i < rest.length), rest[i]'hi = if i % 2 = 0 then -s else -(-s) := by
      intro i hi; have h := hall (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at h
      rw [h]; by_cases hp : i % 2 = 0 <;> simp [hp, show (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 by omega]
    have hih := evalZPolyC_alt_one_mul z rest (-s) hrest
    simp only [evalZPolyC, hcs, List.length_cons, caComplexPow]
    rw [show CReal.ofRat ((-s : Int) : Rat) = -CReal.ofRat (s : Rat) by
      rw [Rat.intCast_neg, CReal.ofRat_neg]] at hih
    have h1 := congrArg Prod.fst hih; have h2 := congrArg Prod.snd hih
    simp only [CComplex.cMul, CComplex.cAdd, CComplex.cSub, caCNeg] at h1 h2 ⊢
    apply CComplex.ext <;>
      dsimp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub, caCNeg] <;> grind

private theorem evalZPolyC_unit_circle {P : FmpzPoly} {z : CComplex}
    (hlen : 3 ≤ P.length) (hroot : evalZPolyC P z = (0, 0))
    (hd : P[P.length - 1]'(by omega) = 1)
    (h0 : P[0]'(by omega) = 1 ∨ P[0]'(by omega) = -1)
    (hform :
      (∀ j (hj : j < P.length), 0 < j → j + 1 < P.length → P[j]'hj = 0) ∨
      (∀ j (hj : j < P.length), P[j]'hj = 1) ∨
      (∀ j (hj : j < P.length), P[j]'hj = if j % 2 = 0 then 1 else -1)) :
    z.1 * z.1 + z.2 * z.2 = 1 := by
  rcases hform with hmid | hone | halt
  · cases P with
    | nil => simp at hlen
    | cons c0 rest =>
      have hrl : 2 ≤ rest.length := by simp at hlen; omega
      have h3 : rest[rest.length - 1]'(by omega) = 1 := by
        have hidx : (c0 :: rest).length - 1 = (rest.length - 1) + 1 := by simp; omega
        have hhd : (c0 :: rest)[(rest.length - 1) + 1]'(by simp; omega) = 1 := by
          simpa only [hidx] using hd
        simpa only [List.getElem_cons_succ] using hhd
      have hsp : rest = rest.take (rest.length - 1) ++ [1] := by
        have h1 := (List.take_append_drop (rest.length - 1) rest).symm
        have h2 : rest.drop (rest.length - 1) = [rest[rest.length - 1]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega),
            List.drop_of_length_le (by omega : rest.length ≤ rest.length - 1 + 1)]
        rw [h2, h3] at h1; exact h1
      have hmid0 : ∀ c ∈ rest.take (rest.length - 1), c = 0 := by
        intro c hc; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        have hkl : k < rest.length - 1 := by rw [List.length_take_of_le (by omega)] at hk; exact hk
        rw [List.getElem_take]
        have hm := hmid (k + 1) (by simp; omega) (by omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at hm; exact hm
      have hev : evalZPolyC rest z = caComplexPow z (rest.length - 1) := by
        conv => lhs; rw [hsp]
        rw [evalZPolyC_zeros_append_one z _ hmid0, List.length_take_of_le (by omega)]
      simp only [evalZPolyC, hev] at hroot
      have hpow : caComplexPow z rest.length = (-CReal.ofRat (c0 : Rat), 0) := by
        rw [show rest.length = (rest.length - 1) + 1 by omega, caComplexPow]
        have h1 := congrArg Prod.fst hroot; have h2 := congrArg Prod.snd hroot
        simp only [CComplex.cAdd, CComplex.cMul] at h1 h2
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      have hpm : caComplexPow z rest.length = (1, 0) ∨ caComplexPow z rest.length = (-1, 0) := by
        simp only [List.getElem_cons_zero] at h0
        rcases h0 with rfl | rfl
        · right; rw [hpow, Rat.intCast_one, CReal.ofRat_one]
        · left; rw [hpow, Rat.intCast_neg, Rat.intCast_one, CReal.ofRat_neg, CReal.ofRat_one]
          apply CComplex.ext <;> dsimp only <;> grind
      exact unit_circle_of_pow_eq_pm_one (by omega) hpm
  · have hmul := evalZPolyC_all_one_mul z P (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; exact hone j hj)
    rw [hroot] at hmul
    have hpow : caComplexPow z P.length = (1, 0) := by
      have h1 := congrArg Prod.fst hmul; have h2 := congrArg Prod.snd hmul
      simp only [CComplex.cMul, CComplex.cSub] at h1 h2; apply CComplex.ext <;> grind
    exact unit_circle_of_pow_eq_pm_one (by omega) (Or.inl hpow)
  · have hmul := evalZPolyC_alt_one_mul z P 1 halt
    rw [hroot, Rat.intCast_one, CReal.ofRat_one] at hmul
    have hpow : caComplexPow (caCNeg z) P.length = (1, 0) := by
      have h1 := congrArg Prod.fst hmul; have h2 := congrArg Prod.snd hmul
      simp only [CComplex.cMul, CComplex.cAdd, CComplex.cSub] at h1 h2; apply CComplex.ext <;> grind
    have hu := unit_circle_of_pow_eq_pm_one (by omega) (Or.inl hpow)
    dsimp only [caCNeg] at hu; grind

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
    rw [List.getElem_append_left (by omega), List.getElem_map]; rfl
  | t :: ts, hall, i + 1, v, hi, hv, hidx => by
    have htl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    simp only [mpolyEncodeExps, List.flatMap_cons] at hidx ⊢
    rw [List.getElem_append_right (by rw [Nat.succ_mul]; omega)]
    have hsub : (i + 1) * nv + v - (t.exp.map (BitVec.ofNat 32)).length = i * nv + v := by
      rw [htl, Nat.succ_mul]; omega
    simp only [hsub]
    have hltSub : i * nv + v < (mpolyEncodeExps ts).length := by
      rw [mpolyEncodeExps_length_sq (fun u hu => hall u (List.mem_cons_of_mem t hu))]
      have hi' : i < ts.length := Nat.lt_of_succ_lt_succ hi
      have h1 : i * nv + v < (i + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right nv hi')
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
    apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
  | k, e :: es, v + 1, hv => by
    simp only [List.take_succ_cons, evalMonomialCAux, List.getElem_cons_succ]
    rw [evalMonomialCAux_split env (k + 1) es v (Nat.lt_of_succ_lt_succ hv),
      show k + 1 + v = k + (v + 1) by omega]
    apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind

theorem caSqrt_evalZPolyC_horner_step (p : List Int) (z : CComplex) (i : Nat)
    (hi : i < p.length) :
    evalZPolyC (p.drop i) z =
      CComplex.cAdd (CReal.ofRat (p[i]'hi : Rat), 0)
        (CComplex.cMul z (evalZPolyC (p.drop (i + 1)) z)) := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem qPolyOfZPoly_eq_map_sq {zcs : FmpzPoly} {den : Nat}
    (hn : zPolyIsNormal zcs) (hd : 0 < den) :
    qPolyOfZPoly zcs den = zcs.map fun c : Int => (c : Rat) / (den : Rat) := by
  have hdNe : (den : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this; omega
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
  have hdNe : (den : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this; omega
  have hdRNe : (CReal.ofRat (den : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
    have h1 := congrArg Prod.fst h
    exact hdNe ((CReal.ofRat_inj (p := (den : Rat)) (q := 0)).mp
      (by simpa only [CReal.ofRat_zero] using h1))
  rw [qPolyOfZPoly_eq_map_sq hn hd]; symm; rw [cComplex_cDiv_eq_iff hdRNe]; symm
  clear hn; induction zcs with
  | nil => simp only [List.map_nil, evalQPolyC, evalZPolyC]
           apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  | cons c cs ih =>
    simp only [List.map_cons, evalQPolyC, evalZPolyC]
    have hmul : CComplex.cMul (CReal.ofRat ((c : Rat) / (den : Rat)), 0)
        (CReal.ofRat (den : Rat), 0) = (CReal.ofRat (c : Rat), 0) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul]
      · rw [← CReal.ofRat_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one]
        grind
      · grind
    have h1 := congrArg Prod.fst ih; have h2 := congrArg Prod.snd ih
    have h3 := congrArg Prod.fst hmul; have h4 := congrArg Prod.snd hmul
    simp only [CComplex.cMul, CComplex.cAdd] at h1 h2 h3 h4 ⊢
    apply CComplex.ext <;> dsimp only <;> grind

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
  have hd1Ne : (d1 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this; omega
  have hd2Ne : (d2 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this; omega
  have hcross : c1.map (· * (d2 : Int)) = c2.map (· * (d1 : Int)) := by
    apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp only [List.getElem_map]
    have hi : i < c1.length := by simpa using hi1
    have hqi : (c1[i]'hi : Rat) / (d1 : Rat) = (c2[i]'(by omega) : Rat) / (d2 : Rat) := by
      have h0 := congrArg (fun l => l[i]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega : i < c2.length), Option.map_some] at h0
      exact Option.some.inj h0
    have hq2 : (c1[i]'hi : Rat) * (d2 : Rat) = (c2[i]'(by omega) : Rat) * (d1 : Rat) := by
      have h1 := congrArg (fun x => x * (d1 : Rat) * (d2 : Rat)) hqi
      have hL : (c1[i]'hi : Rat) / (d1 : Rat) * (d1 : Rat) * (d2 : Rat) =
          (c1[i]'hi : Rat) * (d2 : Rat) := by
        rw [Rat.div_def, Rat.mul_assoc (c1[i]'hi : Rat), Rat.inv_mul_cancel _ hd1Ne, Rat.mul_one]
      have hR : (c2[i]'(by omega) : Rat) / (d2 : Rat) * (d1 : Rat) * (d2 : Rat) =
          (c2[i]'(by omega) : Rat) * (d1 : Rat) := by
        rw [Rat.mul_assoc ((c2[i]'(by omega) : Rat) / (d2 : Rat)),
          Rat.mul_comm (d1 : Rat) (d2 : Rat), ← Rat.mul_assoc, Rat.div_def,
          Rat.mul_assoc (c2[i]'(by omega) : Rat), Rat.inv_mul_cancel _ hd2Ne, Rat.mul_one]
      rw [hL, hR] at h1; exact h1
    have hq3 : ((c1[i]'hi * (d2 : Int) : Int) : Rat) =
        ((c2[i]'(by omega) * (d1 : Int) : Int) : Rat) := by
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
    exact Int.eq_of_mul_eq_mul_right (by omega : (d1 : Int) ≠ 0) (Option.some.inj h0)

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
  apply List.ext_getElem (by simp [hx]; omega)
  intro k hk1 hk2
  by_cases hkj : k = j
  · subst hkj
    rw [List.getElem_set_self, List.getElem_append_left (by simp [hx]),
      List.getElem_append_right (by omega)]; simp [hx]
  · rw [List.getElem_set_ne (Ne.symm hkj)]
    by_cases hlt : k < j
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [hx]; omega),
        List.getElem_append_left (by omega)]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hx]; omega),
        List.getElem_drop, List.getElem_drop]; congr 1; simp [hx]; omega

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
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       _) mCtx)
  have hsp : cs.exts = cs.exts.take i ++ (cs.exts[i]'hi) :: cs.exts.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i cs.exts).symm
  have htkLen : (cs.exts.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have haddr : L.extsPtr + BitVec.ofNat 64 (224 * i) + 224#64 =
      L.extsPtr + BitVec.ofNat 64 (224 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, show 224 * i + 224 = 224 * (i + 1) by omega]
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  let argW : BitVec 64 := match e.argIdx with
    | some idx => BitVec.ofNat 64 idx | none => 0xFFFFFFFFFFFFFFFF#64
  have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
    sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
  have hE0 := sep_mono (P' := CaExtArrayAt st L.extsPtr (cs.exts.take i) ⋆
      CaExtFullAt st ePtr e ⋆
      CaExtArrayAt st (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)))
    (fun _ h => by
      rw [hsp, caExtArrayAt_append, htkLen, heEq] at h
      simp only [CaExtArrayAt, haddr] at h; framecalc using h)
    (by framecalc using hAll : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) ((mQ.union mT).union mR))
  obtain ⟨mE, mOE, huE, hdE, ⟨hsh, aux, hEC⟩, hOE⟩ := sep_iff.mp
    (by framecalc using hE0 : (CaExtFullAt st ePtr e ⋆ _) ((mQ.union mT).union mR))
  rw [hKind] at hEC; dsimp only at hEC
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 ePtr (caExtTag (.qqbar poly z)) ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
    cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hsh ⋆ cell64 (ePtr + 216#64) aux ⋆
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ FlintArenaAt L.arenaPtr ar ⋆
    region L.scrPtr L.scrCap ⋆ cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctxPtr + 96#64) cs.precLim ⋆
    cell64 (ctxPtr + 104#64) cs.vietaLim ⋆ cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr (cs.exts.take i) ⋆
    CaExtArrayAt s (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)) ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆ CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, fun st' R' m' hm' => ?_⟩
  · have h0 := sep_iff.mpr ⟨mE, mOE, huE, hdE, hEC, hOE⟩; dsimp only [F]
    cases hArg : e.argIdx <;> simp only [argW, hArg] at h0 ⊢ <;> framecalc using h0
  · intro s1 s2 m0 hExt hF0; dsimp only [F] at hF0 ⊢
    have hE1 := sep_mono (P' := CaExtArrayAt s2 L.extsPtr (cs.exts.take i))
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaExtArrayAt s1 L.extsPtr (cs.exts.take i) ⋆ _) m0)
    have hE2 := sep_mono
      (P' := CaExtArrayAt s2 (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)))
      (fun _ h => CaExtArrayAt.mono hExt h) (by framecalc using hE1 :
        (CaExtArrayAt s1 (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1)) ⋆ _)
          m0)
    have hFi := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE2 : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
    have hA := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFi : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using hA
  · dsimp only [F] at hm'
    obtain ⟨mE', mR', hu', hd', hE', hR'⟩ := sep_iff.mp (by framecalc using hm' :
      ((cell64 ePtr (caExtTag (.qqbar poly z)) ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
        cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hsh ⋆
        (FmpzPolyAt st' (ePtr + 32#64) poly ⋆ AcbAt st' (ePtr + 56#64) e.qEnc) ⋆
        AcbAt st' (ePtr + 136#64) e.enc ⋆ cell64 (ePtr + 216#64) aux) ⋆ _) m')
    have hEA : CaExtFullAt st' ePtr e mE' := by refine ⟨hsh, aux, ?_⟩; rw [hKind]; exact hE'
    have hE := sep_mono (P' := CaExtArrayAt st' L.extsPtr cs.exts)
      (fun _ h => by
        rw [hsp, caExtArrayAt_append, htkLen, heEq]; simp only [CaExtArrayAt, haddr]
        framecalc using h)
      (by have hT := sep_iff.mpr ⟨mE', mR', hu', hd', hEA, hR'⟩; framecalc using hT :
        ((CaExtArrayAt st' L.extsPtr (cs.exts.take i) ⋆ CaExtFullAt st' ePtr e ⋆
          CaExtArrayAt st' (L.extsPtr + BitVec.ofNat 64 (224 * (i + 1))) (cs.exts.drop (i + 1))) ⋆
         _) m')
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) h1 h2 h3
      (by framecalc using hE : (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
        cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
        cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ BiPool.At L.poolPtr st' ⋆
        FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

private theorem caConj_copy_arb5_mem {st : PoolState} {src dst : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st src v ⋆ region dst 40 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64,
      let m1 := storeMem m i64 dst w0; let m2 := storeMem m1 i64 (dst + 8#64) w1
      let m3 := storeMem m2 i64 (dst + 16#64) w2; let m4 := storeMem m3 i64 (dst + 24#64) w3
      let m5 := storeMem m4 i64 (dst + 32#64) w4
      loadVal m i64 src = some w0 ∧ storeOk m i64 dst ∧
      loadVal m1 i64 (src + 8#64) = some w1 ∧ storeOk m1 i64 (dst + 8#64) ∧
      loadVal m2 i64 (src + 16#64) = some w2 ∧ storeOk m2 i64 (dst + 16#64) ∧
      loadVal m3 i64 (src + 24#64) = some w3 ∧ storeOk m3 i64 (dst + 24#64) ∧
      loadVal m4 i64 (src + 32#64) = some w4 ∧ storeOk m4 i64 (dst + 32#64) ∧
      (ArbAt st src v ⋆ ArbAt st dst v ⋆ R) m5 := by
  obtain ⟨mS, mOR, huS, hdS, ⟨mv, rv, hMatch, hArbS⟩, hOR⟩ := sep_iff.mp
    (by framecalc using hm : (ArbAt st src v ⋆ (region dst 40 ⋆ R)) m)
  obtain ⟨mF, mG, rfl, hdFG, ⟨w0, w1, w2, hArfWf, hF⟩, ⟨w3, w4, hMagWf, hMagVal, hG⟩⟩ :=
    sep_iff.mp hArbS
  rw [show src + 24#64 + 8#64 = src + 32#64 by rw [BitVec.add_assoc]; rfl] at hG
  have hS5 : (cell64 src w0 ⋆ cell64 (src + 8#64) w1 ⋆ cell64 (src + 16#64) w2 ⋆
      cell64 (src + 24#64) w3 ⋆ cell64 (src + 32#64) w4 ⋆ region dst 40 ⋆ R) m := by
    have h1 := sep_iff.mpr
      ⟨mF.union mG, mOR, huS, hdS, sep_iff.mpr ⟨mF, mG, rfl, hdFG, hF, hG⟩, hOR⟩
    framecalc using h1
  obtain ⟨mD, mOD, huD, hdD, hReg, hOD⟩ := sep_iff.mp
    (by framecalc using hS5 : (region dst 40 ⋆ _) m)
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hReg
  obtain ⟨mD1, mD2, rfl, hdD12, hD1, hD2⟩ := sep_iff.mp hReg
  obtain ⟨d0, d1, d2, hD1c⟩ := region24_to_cells64 hD1
  obtain ⟨d3, d4, hD2c⟩ := region16_to_bigRatSlot hD2
  rw [show dst + 24#64 + 8#64 = dst + 32#64 by rw [BitVec.add_assoc]; rfl] at hD2c
  have hFlat : (cell64 src w0 ⋆ cell64 (src + 8#64) w1 ⋆ cell64 (src + 16#64) w2 ⋆
      cell64 (src + 24#64) w3 ⋆ cell64 (src + 32#64) w4 ⋆
      cell64 dst d0 ⋆ cell64 (dst + 8#64) d1 ⋆ cell64 (dst + 16#64) d2 ⋆
      cell64 (dst + 24#64) d3 ⋆ cell64 (dst + 32#64) d4 ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mD1.union mD2, mOD, huD, hdD,
      sep_iff.mpr ⟨mD1, mD2, rfl, hdD12, hD1c, hD2c⟩, hOD⟩
    framecalc using h1
  obtain ⟨hs0, hm1⟩ := store_cell64 w0 (by framecalc using hFlat : (cell64 dst d0 ⋆ _) m)
  refine ⟨w0, w1, w2, w3, w4, loadVal_cell64 (by framecalc using hFlat), hs0, ?_⟩
  generalize storeMem m i64 dst w0 = m1 at hm1 ⊢
  obtain ⟨hs1, hm2⟩ := store_cell64 w1 (by framecalc using hm1 : (cell64 (dst + 8#64) d1 ⋆ _) m1)
  refine ⟨loadVal_cell64 (by framecalc using hm1), hs1, ?_⟩
  generalize storeMem m1 i64 (dst + 8#64) w1 = m2 at hm2 ⊢
  obtain ⟨hs2, hm3⟩ := store_cell64 w2 (by framecalc using hm2 : (cell64 (dst + 16#64) d2 ⋆ _) m2)
  refine ⟨loadVal_cell64 (by framecalc using hm2), hs2, ?_⟩
  generalize storeMem m2 i64 (dst + 16#64) w2 = m3 at hm3 ⊢
  obtain ⟨hs3, hm4⟩ := store_cell64 w3 (by framecalc using hm3 : (cell64 (dst + 24#64) d3 ⋆ _) m3)
  refine ⟨loadVal_cell64 (by framecalc using hm3), hs3, ?_⟩
  generalize storeMem m3 i64 (dst + 24#64) w3 = m4 at hm4 ⊢
  obtain ⟨hs4, hm5⟩ := store_cell64 w4 (by framecalc using hm4 : (cell64 (dst + 32#64) d4 ⋆ _) m4)
  refine ⟨loadVal_cell64 (by framecalc using hm4), hs4, ?_⟩
  generalize storeMem m4 i64 (dst + 32#64) w4 = m5 at hm5 ⊢
  have hPack : ∀ (p : BitVec 64) {F' : Mem 64 → Prop} {m' : Mem 64},
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ F') m' → (ArbAt st p v ⋆ F') m' := by
    intro p F' m' h
    obtain ⟨mA, mRest, huA, hdA, hA, hRest⟩ := sep_iff.mp
      (by framecalc using h : (((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆
        (cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4)) ⋆ F') m')
    obtain ⟨mAf, mMg, rfl, hdAM, hAf, hMg⟩ := sep_iff.mp hA
    rw [← show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at hMg
    exact sep_iff.mpr ⟨mAf.union mMg, mRest, huA, hdA,
      ⟨mv, rv, hMatch, sep_iff.mpr ⟨mAf, mMg, rfl, hdAM, ⟨w0, w1, w2, hArfWf, hAf⟩,
        ⟨w3, w4, hMagWf, hMagVal, hMg⟩⟩⟩, hRest⟩
  have hp1 := hPack src (m' := m5) (by framecalc using hm5)
  have hp2 := hPack dst (m' := m5) (by framecalc using hp1)
  framecalc using hp2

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
      framecalc using h) (by framecalc using hm : (region qc 104 ⋆ _) m)
  obtain ⟨mQ, mO, huQ, hdQ, hQ, hO⟩ := sep_iff.mp (by framecalc using hmSp : (region qc 24 ⋆ _) m)
  obtain ⟨q0, q1, q2, hQc⟩ := region24_to_cells64 hQ
  have hFlat : (cell64 qc q0 ⋆ cell64 (qc + 8#64) q1 ⋆ cell64 (qc + 16#64) q2 ⋆
      region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ array64 csCopy hs ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mQ, mO, huQ, hdQ, hQc, hO⟩; framecalc using h1
  obtain ⟨hs0, hm1⟩ := store_cell64 csCopy (by framecalc using hFlat : (cell64 qc q0 ⋆ _) m)
  dsimp only; refine ⟨hs0, ?_⟩; generalize storeMem m i64 qc csCopy = m1 at hm1 ⊢
  obtain ⟨hs1, hm2⟩ := store_cell64 (BitVec.ofNat 64 poly.length)
    (by framecalc using hm1 : (cell64 (qc + 8#64) q1 ⋆ _) m1)
  refine ⟨hs1, ?_⟩
  generalize storeMem m1 i64 (qc + 8#64) (BitVec.ofNat 64 poly.length) = m2 at hm2 ⊢
  obtain ⟨hs2, hm3⟩ := store_cell64 (BitVec.ofNat 64 poly.length)
    (by framecalc using hm2 : (cell64 (qc + 16#64) q2 ⋆ _) m2)
  refine ⟨hs2, ?_⟩
  generalize storeMem m2 i64 (qc + 16#64) (BitVec.ofNat 64 poly.length) = m3 at hm3 ⊢
  obtain ⟨mP, mR, huP, hdP, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm3 : ((cell64 qc csCopy ⋆
      cell64 (qc + 8#64) (BitVec.ofNat 64 poly.length) ⋆
      cell64 (qc + 16#64) (BitVec.ofNat 64 poly.length) ⋆ array64 csCopy hs) ⋆
      (region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ R)) m3)
  have hFp : FmpzPolyAt st qc poly mP :=
    ⟨hNorm, csCopy, hs, [], hLen, by simpa using hLt, hDen, by
      simp only [List.length_nil, Nat.add_zero, List.append_nil, hLen]; framecalc using hP⟩
  have hT : (FmpzPolyAt st qc poly ⋆ (region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ R)) m3 :=
    sep_iff.mpr ⟨mP, mR, huP, hdP, hFp, hR⟩
  framecalc using hT

private theorem caConj_quad_slots {nb2 tr trC : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region nb2 80 ⋆ region tr 16 ⋆ region trC 144 ⋆ F) m) :
    (AcbSlot nb2 ⋆ BigRat.Slot tr ⋆ CaFullSlot trC ⋆ F) m := by
  have s1 := sep_mono (P' := AcbSlot nb2) (fun _ h => caTail_region80_to_acbSlot h)
    (by framecalc using hm : (region nb2 80 ⋆ _) m)
  have s2 := sep_mono (P' := BigRat.Slot tr) (fun _ h => region16_to_bigRatSlot h)
    (by framecalc using s1 : (region tr 16 ⋆ _) m)
  have s3 := sep_mono (P' := CaFullSlot trC) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s2 : (region trC 144 ⋆ _) m)
  framecalc using s3

private theorem caConj_unary_self_pre {L : CaCtxLayout} {ctx resPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xr : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st resPtr xr ⋆ R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr resPtr xr R) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st resPtr xr ⋆ R)) m)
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
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st q e2 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self_right (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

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
    (by framecalc using hU : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  rw [heEq] at hE0
  obtain ⟨mE, mF, huE, hdE, ⟨hash, auxF, hEC⟩, hF⟩ := sep_iff.mp hE0
  rw [hKind] at hEC; dsimp only [caExtTag] at hEC
  have hEF := sep_iff.mpr ⟨mE, mF, huE, hdE, hEC, hF⟩
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  obtain ⟨mP, mOP, huP, hdP, ⟨_, cPtr, hs, tail, hsl, htl, hld, hPC⟩, hOP⟩ := sep_iff.mp
    (by framecalc using hEF : (FmpzPolyAt st (ePtr + 32#64) poly ⋆ _) m)
  rw [show ePtr + 32#64 + 8#64 = ePtr + 40#64 by rw [BitVec.add_assoc]; rfl] at hPC
  exact ⟨cPtr, hs, tail, _, hsl, htl, hld, by
    have h1 := sep_iff.mpr ⟨mP, mOP, huP, hdP, hPC, hOP⟩; framecalc using h1⟩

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
  have h1 := loadVal_array64 (i := k) (by simp; omega : k < (hs ++ tail).length)
    (by framecalc using hFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
  rw [List.getElem_append_left (by omega), ← bv64_mul_8_eq k] at h1
  exact ⟨cPtr, hs[k]'(by omega), loadVal_cell64 (by framecalc using hFlat), h1,
    bigIntListDenotes_getElem hld k (by omega) hk⟩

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
  exact ⟨st, za, zb, Fp st ⋆ R, hst, ha, hb, by framecalc using hSpP, hK⟩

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
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st resPtr xr ⋆ R)) m)
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, Fp st ⋆ CaFullAt st resPtr xr ⋆ R, hst, hz, by framecalc using hSp,
    fun res st' m' hst' hExt hRes hm' => ?_⟩
  have s1 := sep_mono (P' := Fp st') (fun _ x => hMo st st' _ hExt x)
    (by framecalc using hm' : (Fp st ⋆ _) m')
  have s2 := sep_mono (P' := CaFullAt st' resPtr xr) (fun _ x => CaFullAt.mono hExt x)
    (by framecalc using s1 : (CaFullAt st resPtr xr ⋆ _) m')
  have hC := hRe st' (CaFullAt st' resPtr xr ⋆ R) m' (by framecalc using s2)
  exact hK res st' m' ⟨hst', hExt⟩ hRes (by framecalc using hC)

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
  obtain ⟨Fp, hSp, hMo, hRe⟩ := caCtxFullAt_split_pool (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (BigRat.Slot tr ⋆ CaFullAt st resPtr xr ⋆ R)) m)
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zn, zd, Fp st ⋆ CaFullAt st resPtr xr ⋆ R, hst, hzn, hzd, by framecalc using hSp,
    fun rc st' m' _ hst' hExt => ?_⟩
  dsimp only; refine ⟨fun h1R hzd0 hm' => ?_, fun h0R hm' => ?_⟩
  · subst h1R; rw [bigRat_mkNorm_eq_ofRat_div_sq zn zd hzd0] at hm'
    have hAtRat : BigRat.At st' tr (BigRat.ofRat ((zn : Rat) / (zd : Rat))) =
        BigRat.AtRat st' tr ((zn : Rat) / (zd : Rat)) := rfl
    rw [hAtRat] at hm'
    have s1 := sep_mono (P' := Fp st') (fun _ x => hMo st st' _ hExt x)
      (by framecalc using hm' : (Fp st ⋆ _) m')
    have s2 := sep_mono (P' := CaFullAt st' resPtr xr) (fun _ x => CaFullAt.mono hExt x)
      (by framecalc using s1 : (CaFullAt st resPtr xr ⋆ _) m')
    have hC := hRe st' (BigRat.AtRat st' tr ((zn : Rat) / (zd : Rat)) ⋆
      CaFullAt st' resPtr xr ⋆ R) m' (by framecalc using s2)
    exact hOk st' m' ⟨hst', hExt⟩ (by framecalc using hC)
  · subst h0R
    have s1 := sep_mono (P' := Fp st') (fun _ x => hMo st st' _ hExt x)
      (by framecalc using hm' : (Fp st ⋆ _) m')
    have s2 := sep_mono (P' := CaFullAt st' resPtr xr) (fun _ x => CaFullAt.mono hExt x)
      (by framecalc using s1 : (CaFullAt st resPtr xr ⋆ _) m')
    have hC := hRe st' (BigRat.Slot tr ⋆ CaFullAt st' resPtr xr ⋆ R) m' (by framecalc using s2)
    exact hFail st' m' ⟨hst', hExt⟩ (by framecalc using hC)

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
    (by framecalc using hSp : (AcbAt st (ePtr + 136#64) e.enc ⋆ _) m)
  obtain ⟨mER, mEI, rfl, hdERI, hER, hEI⟩ := sep_iff.mp hAc
  rw [show ePtr + 136#64 + 40#64 = ePtr + 176#64 by rw [BitVec.add_assoc]; rfl] at hEI
  have hmArb := sep_iff.mpr ⟨mER.union mEI, mOAc, huAc, hdAc,
    sep_iff.mpr ⟨mER, mEI, rfl, hdERI, hER, hEI⟩, hOAc⟩
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  exact ⟨st, e.enc.2, _, hst, by framecalc using hmArb, hK⟩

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
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (AcbAt st nb v ⋆ R)) m)
  obtain ⟨mNb, mONb, huNb, hdNb, hNb, hONb⟩ := sep_iff.mp
    (by framecalc using hSp : (AcbAt st nb v ⋆ _) m)
  obtain ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩ := sep_iff.mp hNb
  have hm2 := sep_iff.mpr ⟨mNR.union mNI, mONb, huNb, hdNb,
    sep_iff.mpr ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩, hONb⟩
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  exact ⟨st, v.2, _, hst, by framecalc using hm2, hK⟩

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
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot nb ⋆ M st ⋆ R)) m)
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  cases isQEnc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  · refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, e.enc, _, hst, by framecalc using hSp, fun rc st' m' _ hPS => ?_⟩
    have hPack : ∀ {P' : Mem 64 → Prop} {m0 : Mem 64},
        (BiPool.At L.poolPtr st' ⋆ FmpzPolyAt st (ePtr + 32#64) poly ⋆
         AcbAt st (ePtr + 56#64) e.qEnc ⋆ AcbAt st' (ePtr + 136#64) e.enc ⋆
         Fp st ⋆ M st ⋆ P') m0 → (CaCtxFullAt L ctx st' ar cs ⋆ M st' ⋆ P') m0 := by
      intro P' m0 h
      have s1 := sep_mono (P' := Fp st') (fun _ x => hMo st st' _ hPS.2 x)
        (by framecalc using h : (Fp st ⋆ _) m0)
      have s2 := sep_mono (P' := M st') (fun _ x => hMmono st st' _ hPS.2 x)
        (by framecalc using s1 : (M st ⋆ _) m0)
      have s3 := sep_mono (P' := FmpzPolyAt st' (ePtr + 32#64) poly)
        (fun _ x => FmpzPolyAt.mono hPS.2 x)
        (by framecalc using s2 : (FmpzPolyAt st (ePtr + 32#64) poly ⋆ _) m0)
      have s4 := sep_mono (P' := AcbAt st' (ePtr + 56#64) e.qEnc)
        (fun _ x => AcbAt.mono hPS.2 x)
        (by framecalc using s3 : (AcbAt st (ePtr + 56#64) e.qEnc ⋆ _) m0)
      have hC := hRe st' (M st' ⋆ P') m0 (by framecalc using s4); framecalc using hC
    dsimp only; refine ⟨fun h1N hm' => ?_, fun h0N hm' => ?_⟩
    · subst h1N; have hC := hPack (m0 := m') (by framecalc using hm')
      exact hOk st' m' hPS (by framecalc using hC)
    · subst h0N; have hC := hPack (m0 := m') (by framecalc using hm')
      exact hFail st' m' hPS (by framecalc using hC)
  · refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, e.qEnc, _, hst, by framecalc using hSp, fun rc st' m' _ hPS => ?_⟩
    have hPack : ∀ {P' : Mem 64 → Prop} {m0 : Mem 64},
        (BiPool.At L.poolPtr st' ⋆ FmpzPolyAt st (ePtr + 32#64) poly ⋆
         AcbAt st' (ePtr + 56#64) e.qEnc ⋆ AcbAt st (ePtr + 136#64) e.enc ⋆
         Fp st ⋆ M st ⋆ P') m0 → (CaCtxFullAt L ctx st' ar cs ⋆ M st' ⋆ P') m0 := by
      intro P' m0 h
      have s1 := sep_mono (P' := Fp st') (fun _ x => hMo st st' _ hPS.2 x)
        (by framecalc using h : (Fp st ⋆ _) m0)
      have s2 := sep_mono (P' := M st') (fun _ x => hMmono st st' _ hPS.2 x)
        (by framecalc using s1 : (M st ⋆ _) m0)
      have s3 := sep_mono (P' := FmpzPolyAt st' (ePtr + 32#64) poly)
        (fun _ x => FmpzPolyAt.mono hPS.2 x)
        (by framecalc using s2 : (FmpzPolyAt st (ePtr + 32#64) poly ⋆ _) m0)
      have s4 := sep_mono (P' := AcbAt st' (ePtr + 136#64) e.enc)
        (fun _ x => AcbAt.mono hPS.2 x)
        (by framecalc using s3 : (AcbAt st (ePtr + 136#64) e.enc ⋆ _) m0)
      have hC := hRe st' (M st' ⋆ P') m0 (by framecalc using s4); framecalc using hC
    dsimp only; refine ⟨fun h1N hm' => ?_, fun h0N hm' => ?_⟩
    · subst h1N; have hC := hPack (m0 := m') (by framecalc using hm')
      exact hOk st' m' hPS (by framecalc using hC)
    · subst h0N; have hC := hPack (m0 := m') (by framecalc using hm')
      exact hFail st' m' hPS (by framecalc using hC)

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
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (FmpzPolyAt st qc poly ⋆
      region (qc + 24#64) 40 ⋆ region (qc + 64#64) 40 ⋆ AcbAt st nb (caAcbNeg e.qEnc) ⋆ R)) m)
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * i)
  obtain ⟨mQE, mOQE, huQE, hdQE, hQE, hOQE⟩ := sep_iff.mp
    (by framecalc using hSp : (AcbAt st (ePtr + 56#64) e.qEnc ⋆ _) m)
  obtain ⟨mQR, mQI, rfl, hdQRI, hQR, hQI⟩ := sep_iff.mp hQE
  have hm1 := sep_iff.mpr ⟨mQR.union mQI, mOQE, huQE, hdQE,
    sep_iff.mpr ⟨mQR, mQI, rfl, hdQRI, hQR, hQI⟩, hOQE⟩
  obtain ⟨r0, r1, r2, r3, r4, hr0, hsr0, hr1, hsr1, hr2, hsr2, hr3, hsr3, hr4, hsr4, hmR⟩ :=
    caConj_copy_arb5_mem (src := ePtr + 56#64) (dst := qc + 24#64)
      (by framecalc using hm1 : (ArbAt st (ePtr + 56#64) e.qEnc.1 ⋆ region (qc + 24#64) 40 ⋆ _) m)
  simp only [BitVec.add_assoc, show 56#64 + 8#64 = 64#64 by decide,
    show 56#64 + 16#64 = 72#64 by decide, show 56#64 + 24#64 = 80#64 by decide,
    show 56#64 + 32#64 = 88#64 by decide, show 24#64 + 8#64 = 32#64 by decide,
    show 24#64 + 16#64 = 40#64 by decide, show 24#64 + 24#64 = 48#64 by decide,
    show 24#64 + 32#64 = 56#64 by decide] at hr1 hr2 hr3 hr4 hsr1 hsr2 hsr3 hsr4
  simp only [show qc + 24#64 + 8#64 = qc + 32#64 by rw [BitVec.add_assoc]; rfl,
    show qc + 24#64 + 16#64 = qc + 40#64 by rw [BitVec.add_assoc]; rfl,
    show qc + 24#64 + 24#64 = qc + 48#64 by rw [BitVec.add_assoc]; rfl,
    show qc + 24#64 + 32#64 = qc + 56#64 by rw [BitVec.add_assoc]; rfl] at hmR
  refine ⟨r0, r1, r2, r3, r4, ?_⟩; dsimp only
  generalize storeMem (storeMem (storeMem (storeMem (storeMem m i64 (qc + 24#64) r0)
    i64 (qc + 32#64) r1) i64 (qc + 40#64) r2) i64 (qc + 48#64) r3) i64 (qc + 56#64) r4 = mr5
    at hmR ⊢
  obtain ⟨mNB, mONB, huNB, hdNB, hNB, hONB⟩ := sep_iff.mp
    (by framecalc using hmR : (AcbAt st nb (caAcbNeg e.qEnc) ⋆ _) mr5)
  obtain ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩ := sep_iff.mp hNB
  have hmR1 := sep_iff.mpr ⟨mNR.union mNI, mONB, huNB, hdNB,
    sep_iff.mpr ⟨mNR, mNI, rfl, hdNRI, hNR, hNI⟩, hONB⟩
  obtain ⟨i0, i1, i2, i3, i4, hi0, hsi0, hi1, hsi1, hi2, hsi2, hi3, hsi3, hi4, hsi4, hmI⟩ :=
    caConj_copy_arb5_mem (src := nb + 40#64) (dst := qc + 64#64) (by framecalc using hmR1 :
      (ArbAt st (nb + 40#64) (caAcbNeg e.qEnc).2 ⋆ region (qc + 64#64) 40 ⋆ _) mr5)
  simp only [BitVec.add_assoc, show 40#64 + 8#64 = 48#64 by decide,
    show 40#64 + 16#64 = 56#64 by decide, show 40#64 + 24#64 = 64#64 by decide,
    show 40#64 + 32#64 = 72#64 by decide, show 64#64 + 8#64 = 72#64 by decide,
    show 64#64 + 16#64 = 80#64 by decide, show 64#64 + 24#64 = 88#64 by decide,
    show 64#64 + 32#64 = 96#64 by decide] at hi1 hi2 hi3 hi4 hsi1 hsi2 hsi3 hsi4
  simp only [show qc + 64#64 + 8#64 = qc + 72#64 by rw [BitVec.add_assoc]; rfl,
    show qc + 64#64 + 16#64 = qc + 80#64 by rw [BitVec.add_assoc]; rfl,
    show qc + 64#64 + 24#64 = qc + 88#64 by rw [BitVec.add_assoc]; rfl,
    show qc + 64#64 + 32#64 = qc + 96#64 by rw [BitVec.add_assoc]; rfl] at hmI
  refine ⟨i0, i1, i2, i3, i4, hr0, hsr0, hr1, hsr1, hr2, hsr2, hr3, hsr3, hr4, hsr4,
    hi0, hsi0, hi1, hsi1, hi2, hsi2, hi3, hsi3, hi4, hsi4, ?_⟩
  generalize storeMem (storeMem (storeMem (storeMem (storeMem mr5 i64 (qc + 64#64) i0)
    i64 (qc + 72#64) i1) i64 (qc + 80#64) i2) i64 (qc + 88#64) i3) i64 (qc + 96#64) i4 = mi5
    at hmI ⊢
  have hRepQE := sep_mono (P' := AcbAt st (ePtr + 56#64) e.qEnc)
    (fun _ h => by unfold AcbAt; framecalc using h) (by framecalc using hmI :
      ((ArbAt st (ePtr + 56#64) e.qEnc.1 ⋆ ArbAt st (ePtr + 56#64 + 40#64) e.qEnc.2) ⋆ _) mi5)
  have hRepNB := sep_mono (P' := AcbAt st nb (caAcbNeg e.qEnc))
    (fun _ h => by unfold AcbAt; framecalc using h) (by framecalc using hRepQE :
      ((ArbAt st nb (caAcbNeg e.qEnc).1 ⋆ ArbAt st (nb + 40#64) (caAcbNeg e.qEnc).2) ⋆ _) mi5)
  have hQqAt := sep_mono (P' := CaDeps.QqbarQSepAt st qc poly (CComplex.cConj z))
    (fun _ h => by
      refine ⟨(e.qEnc.1, caArbNeg e.qEnc.2), hlen2, ?_, caQqbarQSep_conj hQSep, ?_⟩
      · rw [← cConj_evalZPolyC, hRoot]
        apply CComplex.ext <;> dsimp only [CComplex.cConj] <;> grind
      · have hAcb : AcbAt st (qc + 24#64) (e.qEnc.1, caArbNeg e.qEnc.2) =
            (ArbAt st (qc + 24#64) e.qEnc.1 ⋆ ArbAt st (qc + 64#64) (caArbNeg e.qEnc.2)) := by
          funext m0; unfold AcbAt
          rw [show qc + 24#64 + 40#64 = qc + 64#64 by rw [BitVec.add_assoc]; rfl]
        rw [hAcb]; dsimp only [caAcbNeg] at h; framecalc using h)
    (by framecalc using hRepNB : ((FmpzPolyAt st qc poly ⋆
      ArbAt st (qc + 24#64) e.qEnc.1 ⋆ ArbAt st (qc + 64#64) (caAcbNeg e.qEnc).2) ⋆ _) mi5)
  have hC := hRe st (CaDeps.QqbarQSepAt st qc poly (CComplex.cConj z) ⋆
    AcbAt st nb (caAcbNeg e.qEnc) ⋆ R) mi5 (by framecalc using hQqAt)
  framecalc using hC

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
    caConj_unary_self_pre (by framecalc using hm1), fun rcN stN arN csN xrN mN hrcN hStepN => ?_⟩
  dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hmN => ?_, fun h0N hmN => ?_⟩
  · subst h1N; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := mN) (P := P) hStepN.2.2.1 (by framecalc using hmN)
    exact (hQ 1#64 stN arF csN xrN mN (Or.inr rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepN) (CaStep.of_arena hStepN.1 harF hExtF))).1 rfl
      hwfN (hscN hsc1) (by rw [hDenN _ hDen1 trivial, hNegEq]) (by framecalc using hmF)
  · subst h0N; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := mN) (P := P) hStepN.2.2.1 (by framecalc using hmN)
    exact (hQ 0#64 stN arF csN (.rat 0) mN (Or.inl rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepN) (CaStep.of_arena hStepN.1 harF hExtF))).2 rfl
      (by framecalc using hmF)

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
  · subst h1I; wp_unfold
    exact (hQ 1#64 stI arI csI xrI mI (Or.inr rfl) (CaStep.trans hStep1 hStepI)).1 rfl
      hwfI (hscI hsc1) (by rw [hDenI z hDen1 hzNe, hInvEq, hDenE]) hmI
  · subst h0I; wp_unfold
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
    (by framecalc using hm1 : (CaFullAt st1 resPtr xr1 ⋆ _) m1)
  refine wp_call_spec hSetQqbar ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st1, ar1, cs1, poly, CComplex.cConj z, P ⋆ R, hStep1.1, hStep1.2.2.1,
    by framecalc using hSl, fun rcQ stQ arQ csQ xrQ mQ hrcQ hPSQ hcsQ hLogQ hCQQ => ?_⟩
  have hCQstep : cs1.CanonQuad → csQ.CanonQuad := fun hCQ1 => by
    refine hCQQ hCQ1 ⟨fun hp => absurd hp hNeI, fun d hd hp => ?_⟩
    have heCQ := hCQ1 e (by rw [← heEq]; exact List.getElem_mem hi)
    rw [CaExtEntry.CanonQuad, hKind] at heCQ
    rw [heCQ.2 d hd hp]; apply CComplex.ext <;> dsimp only [CComplex.cConj] <;> grind
  have hStepQ : CaStep st1 stQ ar1 arQ cs1 csQ :=
    ⟨hPSQ.1, hPSQ.2.1, hPSQ.2.2.1, hPSQ.2.2.2, hcsQ, hCQstep, hLogQ⟩
  dsimp only; refine ⟨fun h1Q hwfQ hscQ hDenQ hmQ => ?_, fun h0Q hmQ => ?_⟩
  · subst h1Q; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mQ)
      (P := CaDeps.QqbarQSepAt stQ qc poly (CComplex.cConj z) ⋆ P) hPSQ.2.2.1
      (by framecalc using hmQ)
    exact (hQ 1#64 stQ arF csQ xrQ mQ (Or.inr rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepQ) (CaStep.of_arena hPSQ.1 harF hExtF))).1 rfl
      hwfQ hscQ (by rw [hKind]; exact hDenQ) (by framecalc using hmF)
  · subst h0Q; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mQ)
      (P := CaDeps.QqbarQSepAt stQ qc poly (CComplex.cConj z) ⋆ P) hPSQ.2.2.1
      (by framecalc using hmQ)
    exact (hQ 0#64 stQ arF csQ (.rat 0) mQ (Or.inl rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepQ) (CaStep.of_arena hPSQ.1 harF hExtF))).2 rfl
      (by framecalc using hmF)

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
    caConj_binPre_self_right (F := P ⋆ R) (m := m1) (by framecalc using hm1),
    fun rcS stS arS csS xrS mS hrcS hStepS => ?_⟩
  dsimp only; refine ⟨fun h1S hwfS hscS hDenS _ hmS => ?_, fun h0S hmS => ?_⟩
  · subst h1S; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mS)
      (P := CaFullAt st1 trC (.rat ((-c1 : Rat) / (c2 : Rat))) ⋆ P) hStepS.2.2.1
      (by framecalc using hmS)
    exact (hQ 1#64 stS arF csS xrS mS (Or.inr rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepS) (CaStep.of_arena hStepS.1 harF hExtF))).1 rfl
      hwfS (hscS (caFieldScale_zero hcs1Wf) hsc1)
      (by rw [hDenS _ _ rfl hDen1 trivial, quad_nonreal_conj_eq_trace_sub hc2 hy hRoot, hDenE])
      (by framecalc using hmF)
  · subst h0S; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mS)
      (P := CaFullAt st1 trC (.rat ((-c1 : Rat) / (c2 : Rat))) ⋆ P) hStepS.2.2.1
      (by framecalc using hmS)
    exact (hQ 0#64 stS arF csS (.rat 0) mS (Or.inl rfl)
      (CaStep.trans (CaStep.trans hStep1 hStepS) (CaStep.of_arena hStepS.1 harF hExtF))).2 rfl
      (by framecalc using hmF)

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
    obtain ⟨mL, mRR, hu, hd, hL, hRR⟩ := sep_iff.mp (by framecalc using hm :
      ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot trC) ⋆ (BigRat.AtRat st tr q ⋆ R)) m)
    obtain ⟨mTr, hSubTr, hTr⟩ := memSub_of_sep_left hRR
    have h0 : ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot trC) ⋆
        (fun m0 => BigRatReads st m0 tr q ∧ (BigRat.AtRat st tr q ⋆ R) m0)) m :=
      sep_iff.mpr ⟨mL, mRR, hu, hd, hL, ⟨⟨mTr, hSubTr, hTr⟩, hRR⟩⟩
    framecalc using h0
  refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, q, BigRat.AtRat st tr q ⋆ R, hst, har, hPre,
    fun ar' m' har' hExt' hm' => hK ar' m' har' hExt' (by framecalc using hm')⟩

/-! ## 3. `ca_conj_ext_gen_wp` (Fn 29) -/

private theorem ca_conj_ext_gen_wp_qqbar (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealSpec) (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec) (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec)
    {L : CaCtxLayout} {ctx resPtr extIdx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {e : CaExtEntry} {poly : FmpzPoly} {z : CComplex} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hst : st.Wf) (har : ar.Wf)
    (hGet : cs.exts[extIdx.toNat]? = some e) (hKind : e.kind = .qqbar poly z)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ R) m)
    (hQ : CaConjExtGenPost L ctx resPtr st ar cs e R Q) :
    Func.wp Γ ca_conj_ext_gen.body (ctx, resPtr, extIdx, ()) m Q X := by
  have hlt : extIdx.toNat < cs.exts.length := (List.getElem?_eq_some_iff.mp hGet).1
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    have heBv : BitVec.ofNat 64 extIdx.toNat = extIdx :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt extIdx.isLt])
    rw [← bv64_mul_224_eq, heBv]; rfl
  dsimp only [Func.wp, ca_conj_ext_gen, ca_conj_ext_gen_body]; wp_unfold
  refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm), ?_⟩
  rw [hmul224]; let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)
  refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, R, hst, har, hm, fun rc1 st1 ar1 cs1 xr1 m1 hrc1 hStep1 hExtsEq => ?_⟩
  dsimp only; refine ⟨fun h1 hwf1 hsc1 hDen1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
    have hGet1 : cs1.exts[extIdx.toNat]? = some e := by rw [hExtsEq]; exact hGet
    have hDenE : e.kind.denote = z := by rw [hKind]; rfl
    have hDen1E : caDen cs1.toRef xr1 = some z := by have h := hDen1 e hGet1; rwa [hDenE] at h
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)).1
    have hlt1 : extIdx.toNat < cs1.exts.length := by rw [hExtsEq]; exact hlt
    have heEq1 : cs1.exts[extIdx.toNat]'hlt1 = e :=
      Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hGet1)
    have heWf1 : e.WfAt cs1 extIdx.toNat := by
      rw [← heEq1]; exact hcs1Wf.2.2.2.2.2.1 extIdx.toNat hlt1
    have hRootZ : evalZPolyC poly z = (0, 0) := by have hw := heWf1.1; rw [hKind] at hw; exact hw.2
    have hEncZ : e.enc.contains z := by have hc := heWf1.2.1; rwa [hDenE] at hc
    have hQwf : zPolyIsNormal poly ∧ 2 ≤ poly.length ∧ CaQqbarQSep poly z e.qEnc := by
      have h := heWf1.2.2; rw [hKind] at h; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    obtain ⟨_, hs1, tail1, _, hsl1, htl1, _, hFlat1⟩ :=
      caConj_qqbar_ext_unpack hlt1 heEq1 hKind (m := m1) (by framecalc using hm1)
    have hplenLt : poly.length < 2 ^ 58 := by omega
    have hplenNat : (BitVec.ofNat 64 poly.length).toNat = poly.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldKind1 : loadVal m1 i64 ePtr = some 0#64 := loadVal_cell64 (by framecalc using hFlat1)
    have hFailR : ∀ st' ar' (P : Mem 64 → Prop) m', CaPolyStep st1 st' ar1 ar' →
        (CaCtxFullAt L ctx st' ar' cs1 ⋆ P ⋆ CaFullAt st' resPtr xr1 ⋆ R) m' → Q (0#64, ()) m' :=
      fun st' ar' P m' hPS hm' => by
        have hSl := sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm' : (CaFullAt st' resPtr xr1 ⋆ _) m')
        obtain ⟨arF, harF, hExtF, hmF⟩ :=
          caCtxFullAt_retire_any (m := m') (P := P) hPS.2.2.1 (by framecalc using hSl)
        exact (hQ 0#64 st' arF cs1 (.rat 0) m' (Or.inl rfl) (CaStep.trans hStep1 (CaStep.of_poly
          ⟨hPS.1, hPS.2.1, harF, ArenaState.Extends.trans hPS.2.2.2 hExtF⟩))).2 rfl
          (by framecalc using hmF)
    wp_unfold; refine ⟨0#64, hldKind1, ?_⟩; fbranch h1 _h1; · exact absurd h1 (by decide)
    refine ⟨0#64, hldKind1, ?_⟩; fbranch h2 _h2; · exact absurd h2 (by decide)
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1),
      L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm1),
      L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm1), 0#64, hldKind1, ?_⟩
    fbranch _h0 hne0; rotate_left 1; · exact absurd rfl hne0
    refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, e.enc, _, hStep1.1, by framecalc using hFlat1, ?_⟩
    dsimp only; wp_unfold; fbranch hReal hNotReal
    · have hIsR : caAcbIsReal e.enc = true := by
        cases h : caAcbIsReal e.enc with
        | true => rfl | false => rw [h] at hReal; exact absurd rfl hReal
      exact (hQ 1#64 st1 ar1 cs1 xr1 m1 (Or.inr rfl) hStep1).1 rfl hwf1 hsc1
        (by rw [hDen1 e hGet1, hDenE]; congr 1; apply CComplex.ext
            · rfl
            · dsimp only [CComplex.cConj]; rw [caAcbIsReal_contains_im_zero hIsR hEncZ]; grind) hm1
    · refine ⟨BitVec.ofNat 64 poly.length, loadVal_cell64 (by framecalc using hFlat1), ?_⟩
      let InvMid : Mem 64 → Prop := fun m' => ∃ st' ar', CaPolyStep st1 st' ar1 ar' ∧
        poly ≠ [1, 0, 1] ∧ (CaCtxFullAt L ctx st' ar' cs1 ⋆ CaFullAt st' resPtr xr1 ⋆ R) m'
      refine wp_join0 (fun m' => m' = m1 ∧ poly ≠ [1, 0, 1]) ?_ ?_
      · rintro _ m' ⟨hm1Eq, hNeI⟩; subst m'; simp only [Blocks.get]
        refine wp_join0 InvMid ?_ ?_
        · rintro _ mU ⟨stU, arU, hPSU, hNeI, hmU⟩; simp only [Blocks.get]
          refine wp_join0 InvMid ?_ ?_
          · rintro _ mG ⟨stG, arG, hPSG, hNeI, hmG⟩; wp_unfold
            have hAl8 : ((if (BitVec.ofNat 64 (8 * poly.length)).toNat = 0 then 8
                else (BitVec.ofNat 64 (8 * poly.length)).toNat) + 7) / 8 * 8 = 8 * poly.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp only [show 8 * poly.length ≠ 0 by omega, ↓reduceIte]; omega
            refine wp_ca_arena_alloc_opt (al := 104) hAlloc hPSG.2.2.1 rfl 104#64 rfl (by decide)
              (by framecalc using hmG) (fun qc ar2 m2 har2 hExt2 hm2 => ?_)
            refine wp_ca_arena_alloc_opt (al := 80) hAlloc har2 rfl 80#64 rfl (by decide)
              (by framecalc using hm2) (fun nb ar3 m3 har3 hExt3 hm3 => ?_)
            refine wp_ca_arena_alloc_opt (al := 8 * poly.length) hAlloc har3 rfl
              (BitVec.ofNat 64 (8 * poly.length)) (bv64_mul_8_eq poly.length) hAl8
              (by framecalc using hm3) (fun csCopy ar4 m4 har4 hExt4 hm4 => ?_)
            have hPSG4 : CaPolyStep st1 stG ar1 ar4 := CaPolyStep.trans hPSG ⟨hPSG.1,
              PoolState.Extends.refl stG, har4,
              ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4)⟩
            have hFail4 : Q (0#64, ()) m4 := hFailR stG ar4 _ m4 hPSG4 (by framecalc using hm4)
            fbranch hq0 hqNz; · exact hFail4
            fbranch hn0 hnNz; · exact hFail4
            fbranch hc0 hcNz; · exact hFail4
            simp only [show qc ≠ 0#64 from hqNz, show nb ≠ 0#64 from hnNz,
              show csCopy ≠ 0#64 from hcNz, ↓reduceIte] at hm4
            obtain ⟨mCs, mOCs, huCs, hdCs, hRegCs, hOCs⟩ := sep_iff.mp
              (by framecalc using hm4 : (region csCopy (8 * poly.length) ⋆ _) m4)
            obtain ⟨ws0, hwsLen, hArrCs⟩ := region_to_array64C poly.length csCopy (by omega) hRegCs
            have hm4A : (CaCtxFullAt L ctx stG ar4 cs1 ⋆ region qc 104 ⋆ region nb 80 ⋆
                array64 csCopy ([] ++ ws0.drop 0) ⋆ CaFullAt stG resPtr xr1 ⋆ R) m4 := by
              have h1 := sep_iff.mpr ⟨mCs, mOCs, huCs, hdCs, hArrCs, hOCs⟩
              simp only [List.nil_append, List.drop_zero]; framecalc using h1
            refine wp_while_record (α := Nat × List (BitVec 64))
              (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => poly.length - s.1)
              (fun s => s.1 ≤ poly.length ∧ s.2.length = s.1 ∧
                BigIntListDenotes stG s.2 (poly.take s.1))
              (fun s => CaCtxFullAt L ctx stG ar4 cs1 ⋆ region qc 104 ⋆ region nb 80 ⋆
                array64 csCopy (s.2 ++ ws0.drop s.1) ⋆ CaFullAt stG resPtr xr1 ⋆ R) emp
              (fun Jc hJc => by
                wp_unfold; exact hJc (0, []) m4 ⟨Nat.zero_le _, rfl, trivial⟩
                  (by framecalc using hm4A))
              (fun Jc ⟨j, copied⟩ mlJ ⟨hjLe, hcpLen, hcpDen⟩ hmlJ ihC => ?_)
            have hjNat : (BitVec.ofNat 64 j).toNat = j := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
            · have hjLtP : j < poly.length := by rw [hjNat, hplenNat] at hjLt; exact hjLt
              obtain ⟨cPtrJ, hjH, hldCP, hldCj, hDenJ⟩ :=
                caConj_qqbar_load_coeff hlt1 heEq1 hKind hjLtP (m := mlJ) (by framecalc using hmlJ)
              refine ⟨cPtrJ, hldCP, hjH, hldCj, ?_⟩
              rw [show BitVec.ofNat 64 j * 8 = BitVec.ofNat 64 (8 * j) from bv64_mul_8_eq j]
              obtain ⟨hsOk, hmS⟩ := store_array64 hjH (i := j) (by simp [hcpLen]; omega)
                (by framecalc using hmlJ : (array64 csCopy (copied ++ ws0.drop j) ⋆ _) mlJ)
              refine ⟨hsOk, ?_⟩
              rw [list_set_append_drop hcpLen (by omega)] at hmS; rw [bv64_ofNat_add_one (by omega)]
              refine ihC (j + 1, copied ++ [hjH]) _ (by omega) ⟨by omega, by simp [hcpLen], ?_⟩
                (by framecalc using hmS)
              rw [List.take_succ_eq_append_getElem hjLtP]
              exact bigIntListDenotes_snoc_sq hcpDen hDenJ
            · have hjEq : j = poly.length := by rw [hjNat, hplenNat] at hjGe; omega
              subst j; rw [List.take_length] at hcpDen
              rw [List.drop_of_length_le (by omega), List.append_nil] at hmlJ
              obtain ⟨hs0, hs1, hs2, hmP3⟩ := caConj_store_fmpzPoly3_mem hQwf.1 hcpLen (by omega)
                hcpDen (m := mlJ) (by framecalc using hmlJ)
              refine ⟨hs0, hs1, hs2, ?_⟩
              generalize storeMem (storeMem (storeMem mlJ i64 qc csCopy) i64 (qc + 8#64)
                (BitVec.ofNat 64 poly.length)) i64 (qc + 16#64) (BitVec.ofNat 64 poly.length) = mP3
                at hmP3 ⊢
              have hm3N := sep_mono (P' := AcbSlot nb) (fun _ h => caTail_region80_to_acbSlot h)
                (by framecalc using hmP3 : (region nb 80 ⋆ _) mP3)
              refine caConj_call_acb_neg_ext hlt1 true hAcbNeg hPSG.1 heEq1 hKind
                (M := fun s => FmpzPolyAt s qc poly ⋆ CaFullAt s resPtr xr1)
                (fun _ _ _ hE h => by
                  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp h
                  exact sep_iff.mpr ⟨ma, mb, rfl, hd, FmpzPolyAt.mono hE ha, CaFullAt.mono hE hb⟩)
                (by framecalc using hm3N)
                (fun stN mN hPSN hmN => by
                  fbranch hbadN _hokN; · exact absurd hbadN (by decide)
                  wp_unfold
                  obtain ⟨r0, r1, r2, r3, r4, i0, i1, i2, i3, i4, hr0, hsr0, hr1, hsr1, hr2, hsr2,
                    hr3, hsr3, hr4, hsr4, hi0, hsi0, hi1, hsi1, hi2, hsi2, hi3, hsi3, hi4, hsi4,
                    hmC⟩ := caConj_copy_qqbar_conj_encl hlt1 heEq1 hKind hQwf.2.1 hRootZ hQwf.2.2
                      (m := mN) (by framecalc using hmN)
                  refine ⟨r0, hr0, hsr0, r1, hr1, hsr1, r2, hr2, hsr2, r3, hr3, hsr3, r4, hr4, hsr4,
                    i0, hi0, hsi0, i1, hi1, hsi1, i2, hi2, hsi2, i3, hi3, hsi3, i4, hi4, hsi4, ?_⟩
                  exact caConj_call_set_qqbar_ret hlt1 hSetQqbar (CaStep.trans hStep1
                    (CaStep.of_poly (CaPolyStep.trans hPSG4
                      ⟨hPSN.1, hPSN.2, har4, ArenaState.Extends.refl ar4⟩))) heEq1 hKind hNeI
                    (P := AcbAt stN nb (caAcbNeg e.qEnc)) (by framecalc using hmC) hQ)
                (fun stN mN hPSN hmN => by
                  fbranch _hokN hbadN
                  · wp_unfold; exact hFailR stN ar4 _ mN
                      (CaPolyStep.trans hPSG4 ⟨hPSN.1, hPSN.2, har4, ArenaState.Extends.refl ar4⟩)
                      (by framecalc using hmN)
                  · exact absurd rfl hbadN)
          · intro Jgen hJgen; wp_unfold; fbranch hGe3 hLt3
            · have hlenGe3 : 3 ≤ poly.length := by
                rw [hplenNat, show (3 : BitVec 64).toNat = 3 from rfl] at hGe3; exact hGe3
              obtain ⟨cPtrU, h0H, hldCP, hld0, hDen0⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                (by omega : 0 < poly.length) (m := mU) (by framecalc using hmU)
              obtain ⟨cPtrU', hdH, hldCP', hldD, hDenD⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                (by omega : poly.length - 1 < poly.length) (m := mU) (by framecalc using hmU)
              refine ⟨cPtrU, hldCP, h0H, hld0, cPtrU', hldCP', ?_⟩
              rw [bv64_ofNat_sub_one (by omega) (by omega)]
              refine ⟨hdH, hldD, ?_⟩
              refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                (fun w => w ≠ 0#64 → z.1 * z.1 + z.2 * z.2 = 1) (fun _ w hw => by
                  simp only [Blocks.get]; wp_unfold; fbranch hwNz hwZ
                  · exact caConj_call_inv_ret hInv (CaStep.trans hStep1 (CaStep.of_poly hPSU))
                      hwf1 hsc1 hDenE hDen1E (hw hwNz) hmU hQ
                  · exact hJgen mU ⟨stU, arU, hPSU, hNeI, hmU⟩) (fun Ju hJu => ?_)
              wp_unfold
              refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDenD bigInt_denotes_one_sq
                (by framecalc using hmU) ?_
              wp_unfold; fbranch hcdEq hcdNe
              · have hpd1 := cmpInt64_eq_zero_iff_sq.mp hcdEq
                refine wp_join0 (fun m' => m' = mU ∧
                    (poly[0]'(by omega) = 1 ∨ poly[0]'(by omega) = -1)) ?_ ?_
                · rintro _ m' ⟨hmU', hp0⟩; subst m'; wp_unfold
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
                      wp_unfold; exact hJw (1#64, 1#64, 1#64, 0) mU ⟨Nat.zero_le _,
                        fun _ _ hk => by omega, fun _ _ hk => by omega, fun _ _ hk => by omega⟩
                        (by rw [sep_emp]))
                    (fun Jw ⟨azm, ao, alt, j⟩ ml ⟨hjLe, hazm, hao, halt⟩ hml ihW => ?_)
                  rw [sep_emp] at hml; subst ml
                  have hjNat : (BitVec.ofNat 64 j).toNat = j := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
                  · have hjLtP : j < poly.length := by rw [hjNat, hplenNat] at hjLt; exact hjLt
                    obtain ⟨cPtrJ, hjH, hldCPJ, hldJ, hDenJ⟩ := caConj_qqbar_load_coeff hlt1 heEq1
                      hKind hjLtP (m := mU) (by framecalc using hmU)
                    refine ⟨cPtrJ, hldCPJ, hjH, hldJ, ?_⟩
                    refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                      (fun w => w ≠ 0#64 → ∀ k (hk : k < j + 1) (hkl : k < poly.length),
                        0 < k → k + 1 < poly.length → poly[k]'hkl = 0) ?_ ?_
                    · intro _ azm' hazm'; simp only [Blocks.get]
                      refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                        (fun w => w ≠ 0#64 → ∀ k (hk : k < j + 1) (hkl : k < poly.length),
                          poly[k]'hkl = 1) ?_ ?_
                      · intro _ ao' hao'; simp only [Blocks.get]
                        refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                          (fun w => w = if j % 2 = 0 then 3#64 else 0xFFFFFFFFFFFFFFFF#64) ?_ ?_
                        · intro _ expA hexpA; simp only [Blocks.get]
                          refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                            (fun w => w ≠ 0#64 → ∀ k (hk : k < j + 1) (hkl : k < poly.length),
                              poly[k]'hkl = if k % 2 = 0 then 1 else -1) (fun _ alt' halt' => by
                              simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                              exact ihW (azm', ao', alt', j + 1) mU (by dsimp only; omega)
                                ⟨by omega, hazm', hao', halt'⟩ (by rw [sep_emp])) (fun J4 hJ4 => ?_)
                          wp_unfold
                          have hDenExp : BigInt.Denotes stU expA (if j % 2 = 0 then 1 else -1) := by
                            rw [hexpA]; split <;>
                              first | exact bigInt_denotes_one_sq | exact bigInt_denotes_neg_one_sq
                          refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDenJ hDenExp
                            (by framecalc using hmU) ?_
                          wp_unfold; fbranch hne heq; · exact hJ4 0#64 (fun h => absurd rfl h)
                          exact hJ4 alt (fun ha k hk hkl => by
                            by_cases hkj : k = j
                            · subst hkj; exact cmpInt64_eq_zero_iff_sq.mp heq
                            · exact halt ha k (by omega) hkl)
                        · intro J3 hJ3; wp_unfold; fbranch hev hod
                          · exact hJ3 3#64 (by simp [(bv64_and_one_eq_zero_iff j).mp hev])
                          exact hJ3 0xFFFFFFFFFFFFFFFF#64 (by
                            simp [show j % 2 ≠ 0 from fun h =>
                              hod ((bv64_and_one_eq_zero_iff j).mpr h)])
                      · intro J2 hJ2; wp_unfold
                        refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDenJ
                          bigInt_denotes_one_sq (by framecalc using hmU) ?_
                        wp_unfold; fbranch hne heq; · exact hJ2 0#64 (fun h => absurd rfl h)
                        exact hJ2 ao (fun ha k hk hkl => by
                          by_cases hkj : k = j
                          · subst hkj; exact cmpInt64_eq_zero_iff_sq.mp heq
                          · exact hao ha k (by omega) hkl)
                    · intro J1 hJ1; wp_unfold; fbranch hjPos hj0
                      · rw [bv64_ofNat_add_one (by omega)]; fbranch hjpLt hjpGe
                        · fbranch hcjNz hcjZ; · exact hJ1 0#64 (fun h => absurd rfl h)
                          exact hJ1 azm (fun ha k hk hkl hk0 hkp => by
                            by_cases hkj : k = j
                            · subst hkj; exact (bigInt_denotes_zero_iff_sq hDenJ).mp hcjZ
                            · exact hazm ha k (by omega) hkl hk0 hkp)
                        · have hjp1 : ¬ j + 1 < poly.length := by
                            have hlt64 : j + 1 < 2 ^ 64 := by have := hplenLt; omega
                            rw [hplenNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hjpGe
                            omega
                          exact hJ1 azm (fun ha k hk hkl hk0 hkp => by
                            by_cases hkj : k = j
                            · subst hkj; exact absurd hkp hjp1
                            · exact hazm ha k (by omega) hkl hk0 hkp)
                      · have hjEq0 : j = 0 := by
                          rw [hjNat, show (0 : BitVec 64).toNat = 0 from rfl] at hj0; omega
                        exact hJ1 azm (fun ha k hk hkl hk0 hkp => hazm ha k (by omega) hkl hk0 hkp)
                  · have hjEq : j = poly.length := by rw [hjNat, hplenNat] at hjGe; omega
                    subst j
                    refine wp_join_state_pure (α := BitVec 64) (proj := fun w => (w, ()))
                      (fun w => w ≠ 0#64 → z.1 * z.1 + z.2 * z.2 = 1) ?_ ?_
                    · intro _ w hw; simp only [Blocks.get]; wp_unfold; exact hJu w hw
                    · intro Jyes hJyes
                      have hu := evalZPolyC_unit_circle hlenGe3 hRootZ hpd1 hp0
                      wp_unfold; fbranch h1 _h1
                      · exact hJyes 1#64 (fun _ => hu (Or.inl fun k hk => hazm h1 k hk hk))
                      fbranch h2 _h2
                      · exact hJyes 1#64 (fun _ => hu (Or.inr (Or.inl fun k hk => hao h2 k hk hk)))
                      fbranch h3 _h3
                      · exact hJyes 1#64 (fun _ => hu (Or.inr (Or.inr fun k hk => halt h3 k hk hk)))
                      exact hJyes 0#64 (fun h => absurd rfl h)
                · intro Jc0 hJc0; wp_unfold
                  refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDen0 bigInt_denotes_one_sq
                    (by framecalc using hmU) ?_
                  wp_unfold; fbranch hc0Eq1 hc0Ne1
                  · exact hJc0 mU ⟨rfl, Or.inl (cmpInt64_eq_zero_iff_sq.mp hc0Eq1)⟩
                  refine caConj_call_bi_cmp hCmp hPSU.1 rfl rfl rfl hDen0
                    bigInt_denotes_neg_one_sq (by framecalc using hmU) ?_
                  wp_unfold; fbranch hc0EqN1 hc0NeN1
                  · exact hJc0 mU ⟨rfl, Or.inr (cmpInt64_eq_zero_iff_sq.mp hc0EqN1)⟩
                  exact hJu 0#64 (fun h => absurd rfl h)
              · exact hJu 0#64 (fun h => absurd rfl h)
            · exact hJgen mU ⟨stU, arU, hPSU, hNeI, hmU⟩
        · intro Junit hJunit; wp_unfold; fbranch hEq3 hNe3
          · have hlen3 : poly.length = 3 := by
              have := congrArg BitVec.toNat hEq3
              rwa [hplenNat, show (3 : BitVec 64).toNat = 3 from rfl] at this
            rcases poly with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> simp at hlen3
            have hc2Ne : c2 ≠ 0 := zPolyIsNormal_quad_c2_ne hQwf.1
            refine wp_ca_arena_alloc_opt (al := 80) hAlloc hStep1.2.2.1 rfl 80#64 rfl (by decide)
              (by framecalc using hm1) (fun nb2 ar2 m2 har2 hExt2 hm2 => ?_)
            refine wp_ca_arena_alloc_opt (al := 16) hAlloc har2 rfl 16#64 rfl (by decide)
              (by framecalc using hm2) (fun tr ar3 m3 har3 hExt3 hm3 => ?_)
            refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
              (by framecalc using hm3) (fun trC ar4 m4 har4 hExt4 hm4 => ?_)
            have hExt14 := ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4)
            have hFail4 : Q (0#64, ()) m4 := hFailR st1 ar4 _ m4
              ⟨hStep1.1, PoolState.Extends.refl st1, har4, hExt14⟩ (by framecalc using hm4)
            fbranch h1 h1Nz; · exact hFail4
            fbranch h2 h2Nz; · exact hFail4
            fbranch h3 h3Nz; · exact hFail4
            simp only [show nb2 ≠ 0#64 from h1Nz, show tr ≠ 0#64 from h2Nz,
              show trC ≠ 0#64 from h3Nz, ↓reduceIte] at hm4
            have hm4Sl := caConj_quad_slots (nb2 := nb2) (tr := tr) (trC := trC) (m := m4)
              (F := CaCtxFullAt L ctx st1 ar4 cs1 ⋆ CaFullAt st1 resPtr xr1 ⋆ R)
              (by framecalc using hm4)
            refine wp_join0 (fun m' => ∃ (st' : PoolState) (Pnb : Mem 64 → Prop),
                CaPoolStep st1 st' ∧ z.2 ≠ 0 ∧ (CaCtxFullAt L ctx st' ar4 cs1 ⋆ Pnb ⋆
                  BigRat.Slot tr ⋆ CaFullSlot trC ⋆ CaFullAt st' resPtr xr1 ⋆ R) m') ?_ ?_
            · rintro _ mZ ⟨stZ, Pnb, hPSZ, hyNz, hmZ⟩; simp only [Blocks.get]; wp_unfold
              have hPS1Z : CaPolyStep st1 stZ ar1 ar4 := ⟨hPSZ.1, hPSZ.2, har4, hExt14⟩
              obtain ⟨cPtrZ, h1Z, hldCZ, hldC1, hDenC1⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                (by simp : 1 < [c0, c1, c2].length) (m := mZ) (by framecalc using hmZ)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hDenC1
              refine ⟨cPtrZ, hldCZ, h1Z, hldC1, ?_⟩
              refine caConj_call_bi_neg hBiNeg hPSZ.1 hDenC1 (by framecalc using hmZ)
                (fun negC1 stB mB hPSB hNegRes hmB => ?_)
              have hPS1B : CaPolyStep st1 stB ar1 ar4 :=
                CaPolyStep.trans hPS1Z ⟨hPSB.1, hPSB.2, har4, ArenaState.Extends.refl ar4⟩
              wp_unfold; fbranch hOom hNegNz
              · exact hFailR stB ar4 _ mB hPS1B (by framecalc using hmB)
              rcases hNegRes with h0 | hDenNegC1; · exact absurd h0 hNegNz
              obtain ⟨cPtrB, h2B, hldCB, hldC2, hDenC2⟩ := caConj_qqbar_load_coeff hlt1 heEq1 hKind
                (by simp : 2 < [c0, c1, c2].length) (m := mB) (by framecalc using hmB)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hDenC2
              refine ⟨cPtrB, hldCB, h2B, hldC2, ?_⟩
              refine caConj_call_br_norm hBrNorm hPSB.1 hDenNegC1 hDenC2 (by framecalc using hmB)
                (fun stR mR hPSR hmR => by
                  fbranch hbadR _hokR; · exact absurd hbadR (by decide)
                  rw [Rat.intCast_neg] at hmR
                  have hPS1R := CaPolyStep.trans hPS1B
                    ⟨hPSR.1, hPSR.2, har4, ArenaState.Extends.refl ar4⟩
                  refine caConj_call_set_fmpq hSetQ hPSR.1 har4 (by framecalc using hmR)
                    (fun arQ mQ harQ hExtQ hmQ => by
                      fbranch hbadQ _hokQ; · exact absurd hbadQ (by decide)
                      exact caConj_call_sub_trace_ret hSub (CaStep.trans hStep1 (CaStep.of_poly
                        (CaPolyStep.trans hPS1R ⟨hPSR.1, PoolState.Extends.refl stR, harQ, hExtQ⟩)))
                        hwf1 hsc1 hcs1Wf hDenE hDen1E hc2Ne hyNz hRootZ
                        (P := BigRat.AtRat stR tr ((-c1 : Rat) / (c2 : Rat)) ⋆ Pnb)
                        (by framecalc using hmQ) hQ))
                (fun stR mR hPSR hmR => by
                  fbranch _hokR hbadR
                  · wp_unfold; exact hFailR stR ar4 _ mR
                      (CaPolyStep.trans hPS1B ⟨hPSR.1, hPSR.2, har4, ArenaState.Extends.refl ar4⟩)
                      (by framecalc using hmR)
                  · exact absurd rfl hbadR)
            · intro Jnz hJnz; wp_unfold
              have hFallUnit : ∀ stN (P' : Mem 64 → Prop) mN, CaPoolStep st1 stN →
                  (CaCtxFullAt L ctx stN ar4 cs1 ⋆ P' ⋆ CaFullAt stN resPtr xr1 ⋆ R) mN →
                  Junit () mN := fun stN P' mN hPSN hmN => by
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mN) (P := P') har4
                  (by framecalc using hmN)
                exact hJunit mN ⟨stN, arF, ⟨hPSN.1, hPSN.2, harF,
                  ArenaState.Extends.trans hExt14 hExtF⟩, hNeI, by framecalc using hmF⟩
              refine caConj_call_arb_pos_ext_imag hlt1 hArbPos hStep1.1 heEq1 hKind
                (by framecalc using hm4Sl) (fun rcP1 hrcP1 hPos1 => ?_)
              wp_unfold; fbranch hp1Nz hp1Z
              · exact hJnz m4 ⟨st1, AcbSlot nb2, CaPoolStep.refl hStep1.1,
                  (hPos1 (hrcP1.resolve_left hp1Nz) z.2 hEncZ.2).2.symm, by framecalc using hm4Sl⟩
              refine caConj_call_acb_neg_ext hlt1 false hAcbNeg hStep1.1 heEq1 hKind
                (M := fun s => CaFullAt s resPtr xr1) (fun _ _ _ hE h => CaFullAt.mono hE h)
                (by framecalc using hm4Sl)
                (fun stN mN hPSN hmN => by
                  fbranch _hOk hBad; rotate_left 1; · exact absurd hBad (by decide)
                  wp_unfold
                  refine caConj_call_arb_pos_acb_imag hArbPos hPSN.1 (by framecalc using hmN)
                    (fun rcP2 hrcP2 hPos2 => ?_)
                  wp_unfold; fbranch hp2Nz hp2Z
                  · have hnyPos :=
                      hPos2 (hrcP2.resolve_left hp2Nz) (-z.2) (arbVal_contains_caArbNeg hEncZ.2)
                    exact hJnz mN ⟨stN, AcbAt stN nb2 (caAcbNeg e.enc), hPSN,
                      fun h0 => by rw [h0] at hnyPos; exact hnyPos.2 (by grind),
                      by framecalc using hmN⟩
                  exact hFallUnit stN (AcbAt stN nb2 (caAcbNeg e.enc) ⋆ BigRat.Slot tr ⋆
                    CaFullSlot trC) mN hPSN (by framecalc using hmN))
                (fun stN mN hPSN hmN => by
                  fbranch hBad _hOk; · exact absurd rfl hBad
                  exact hFallUnit stN (AcbSlot nb2 ⋆ BigRat.Slot tr ⋆ CaFullSlot trC) mN hPSN
                    (by framecalc using hmN))
          · exact hJunit m1 ⟨st1, ar1, CaPolyStep.refl hStep1.1 hStep1.2.2.1, hNeI, hm1⟩
      · intro Jquad hJquad; wp_unfold; fbranch hlenEq3 hlenNe3
        · have hlen3 : poly.length = 3 := by
            have := congrArg BitVec.toNat hlenEq3
            rwa [hplenNat, show (3 : BitVec 64).toNat = 3 from rfl] at this
          have hLd := fun k hk => caConj_qqbar_load_coeff (L := L) (ctx := ctx) (st := st1)
            (ar := ar1) (F' := CaFullAt st1 resPtr xr1 ⋆ R) hlt1 heEq1 hKind (k := k) hk (m := m1)
            (by framecalc using hm1)
          obtain ⟨c0P, h0H, hldC0P, hldH0, hDenH0⟩ := hLd 0 (by omega)
          obtain ⟨c1P, h1H, hldC1P, hldH1, hDenH1⟩ := hLd 1 (by omega)
          obtain ⟨c2P, h2H, hldC2P, hldH2, hDenH2⟩ := hLd 2 (by omega)
          refine ⟨c0P, hldC0P, h0H, hldH0, ?_⟩
          refine caConj_call_bi_cmp hCmp hStep1.1 rfl rfl rfl hDenH0 bigInt_denotes_one_sq
            (by framecalc using hm1) ?_
          wp_unfold; fbranch hc0Eq hc0Ne
          · have hp0 : poly[0]'(by omega) = 1 := cmpInt64_eq_zero_iff_sq.mp hc0Eq
            refine ⟨c1P, hldC1P, h1H, hldH1, ?_⟩; fbranch hh1Eq hh1Ne
            · have hp1 : poly[1]'(by omega) = 0 := (bigInt_denotes_zero_iff_sq hDenH1).mp hh1Eq
              refine ⟨c2P, hldC2P, h2H, hldH2, ?_⟩
              refine caConj_call_bi_cmp hCmp hStep1.1 rfl rfl rfl hDenH2 bigInt_denotes_one_sq
                (by framecalc using hm1) ?_
              wp_unfold; fbranch hc2Eq hc2Ne
              · have hp2 : poly[2]'(by omega) = 1 := cmpInt64_eq_zero_iff_sq.mp hc2Eq
                have hPolyEq : poly = [1, 0, 1] := by
                  rcases poly with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
                  simp at hp0 hp1 hp2; rw [hp0, hp1, hp2]
                rw [hPolyEq] at hRootZ
                refine caConj_call_neg_ret hNeg hStep1 hwf1 hsc1 (by rw [hDen1E, hDenE]) ?_
                  (P := emp) (by framecalc using hm1) hQ
                rw [hDenE]
                rcases evalZPolyC_one_zero_one_roots_sq hRootZ with rfl | rfl <;>
                  (apply CComplex.ext <;> dsimp only [caCNeg, CComplex.cConj] <;> grind)
              · exact hJquad m1 ⟨rfl, fun hp => by subst hp; exact hc2Ne rfl⟩
            · exact hJquad m1 ⟨rfl, fun hp => by
                subst hp; exact hh1Ne ((bigInt_denotes_zero_iff_sq hDenH1).mpr rfl)⟩
          · exact hJquad m1 ⟨rfl, fun hp => by subst hp; exact hc0Ne rfl⟩
        · exact hJquad m1 ⟨rfl, fun hp => by subst hp; exact hlenNe3 rfl⟩
  · subst h0; fbranch _hok hbad
    · wp_unfold; exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
    · exact absurd rfl hbad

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
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have heEq : cs.exts[extIdx.toNat]'hlt = e :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hGet)
  have heWf := hcsWf.2.2.2.2.2.1 extIdx.toNat hlt; rw [heEq] at heWf
  have heBv : BitVec.ofNat 64 extIdx.toNat = extIdx :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt extIdx.isLt])
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    calc extIdx * 224 = BitVec.ofNat 64 extIdx.toNat * 224#64 := by rw [heBv]; rfl
      _ = BitVec.ofNat 64 (224 * extIdx.toNat) := bv64_mul_224_eq extIdx.toNat
  dsimp only [Func.wp, ca_conj_ext_gen, ca_conj_ext_gen_body]; wp_unfold
  refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm), ?_⟩
  rw [hmul224]
  refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, R, hst, har, hm, fun rc1 st1 ar1 cs1 xr1 m1 hrc1 hStep1 hExtsEq => ?_⟩
  dsimp only; refine ⟨fun h1 hwf1 hsc1 hDen1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
    have hGet1 : cs1.exts[extIdx.toNat]? = some e := by rw [hExtsEq]; exact hGet
    have hDen1E : caDen cs1.toRef xr1 = some e.kind.denote := hDen1 e hGet1
    obtain ⟨hcs1Wf, hUnp1⟩ :=
      caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)
    have hlt1 : extIdx.toNat < cs1.exts.length := by rw [hExtsEq]; exact hlt
    have heEq1 : cs1.exts[extIdx.toNat]'hlt1 = e :=
      Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hGet1)
    obtain ⟨_, hExt0⟩ := caExtArrayAt_split_elem_sq hlt1
      (by framecalc using hUnp1 : (CaExtArrayAt st1 L.extsPtr cs1.exts ⋆ _) m1)
    rw [heEq1] at hExt0
    obtain ⟨mE, mF, huE, hdE, ⟨_, _, hECells⟩, hF⟩ := sep_iff.mp hExt0
    have hExtFlat := sep_iff.mpr ⟨mE, mF, huE, hdE, hECells, hF⟩
    have hldKind : loadVal m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) =
        some (caExtTag e.kind) := loadVal_cell64 (by framecalc using hExtFlat)
    have hRetId : e.kind.denote.2 = 0 → Q (1#64, ()) m1 := fun hIm =>
      (hQ 1#64 st1 ar1 cs1 xr1 m1 (Or.inr rfl) hStep1).1 rfl hwf1 hsc1
        (by rw [hDen1E]; congr 1; apply CComplex.ext
            · rfl
            · dsimp only [CComplex.cConj]; rw [hIm]; grind) hm1
    cases hKind : e.kind with
    | qqbar poly z => exact absurd ⟨poly, z, hKind⟩ hQq
    | atanOf _ | atanhOf _ => exfalso; have hw := heWf.2.2; rw [hKind] at hw; exact hw
    | constPi | constLog2 =>
      wp_unfold; refine ⟨caExtTag e.kind, hldKind, ?_⟩
      rw [hKind]; simp only [caExtTag]
      first
      | (fbranch _h1 hne; · exact hRetId (by rw [hKind]; rfl)
         · exact absurd hne (by decide))
      | (fbranch h1 _h1; · exact absurd h1 (by decide)
         refine ⟨2#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
         fbranch _h2 hne; · exact hRetId (by rw [hKind]; rfl)
         · exact absurd hne (by decide))
    | sqrtOf _ | expOf _ | logOf _ =>
      have hTag : caExtTag e.kind = 5#64 ∨ caExtTag e.kind = 3#64 ∨ caExtTag e.kind = 4#64 := by
        rw [hKind]; simp [caExtTag]
      have hne1 : caExtTag e.kind ≠ 1#64 := by rcases hTag with h | h | h <;> (rw [h]; decide)
      have hne2 : caExtTag e.kind ≠ 2#64 := by rcases hTag with h | h | h <;> (rw [h]; decide)
      have hne0 : caExtTag e.kind ≠ 0#64 := by rcases hTag with h | h | h <;> (rw [h]; decide)
      wp_unfold; refine ⟨caExtTag e.kind, hldKind, ?_⟩
      fbranch h1 _h1; · exact absurd h1 hne1
      refine ⟨caExtTag e.kind, hldKind, ?_⟩; fbranch h2 _h2; · exact absurd h2 hne2
      refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1),
        L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm1),
        L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1),
        L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm1), caExtTag e.kind, hldKind, ?_⟩
      fbranch h0 _h0; · exact absurd h0 hne0
      refine wp_join0 (fun m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
          (P : Mem 64 → Prop), CaStep st st' ar ar' cs cs' ∧
          (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr1 ⋆ R) m')
        (fun _ m' ⟨st', ar', cs', P, hSt', hm'⟩ => by
          simp only [Blocks.get]; wp_unfold
          have hSl := sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm' : (CaFullAt st' resPtr xr1 ⋆ _) m')
          obtain ⟨arF, harF, hExtF, hmF⟩ :=
            caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hSl)
          exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
            (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
            (by framecalc using hmF)) (fun Jfail hJfail => ?_)
      refine wp_join0 (fun m' => m' = m1) (fun _ m' hm' => by
          subst m'; wp_unfold
          refine wp_ca_arena_alloc_opt (al := 80) hAlloc hStep1.2.2.1 rfl 80#64 rfl (by decide)
            (by framecalc using hm1) (fun ball ar2 m2 har2 hExt2 hm2 => ?_)
          have hStep02 := CaStep.trans hStep1 (CaStep.of_arena hStep1.1 har2 hExt2)
          fbranch hb0 hbNz
          · simp only [hb0, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm2
            have hSl := sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm2 : (CaFullAt st1 resPtr xr1 ⋆ _) m2)
            exact (hQ 0#64 st1 ar2 cs1 (.rat 0) m2 (Or.inl rfl) hStep02).2 rfl
              (by framecalc using hSl)
          · simp only [show ball ≠ 0#64 from hbNz, ↓reduceIte] at hm2
            have hm2B := sep_mono (P' := AcbSlot ball) (fun _ h => caTail_region80_to_acbSlot h)
              (by framecalc using hm2 : (region ball 80 ⋆ _) m2)
            have hEvalPre : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ AcbSlot ball ⋆
                CaReadPre L st1 cs1 resPtr xr1 (CaFullAt st1 resPtr xr1 ⋆ R)) m2 := by
              obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp (by framecalc using hm2B :
                (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ (AcbSlot ball ⋆ (CaFullAt st1 resPtr xr1 ⋆ R))) m2)
              obtain ⟨mBl, mO, rfl, hdB, hBl, hO⟩ := sep_iff.mp hB
              have hRd : CaReadPre L st1 cs1 resPtr xr1 (CaFullAt st1 resPtr xr1 ⋆ R) mO :=
                ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), hO⟩
              have ht := sep_iff.mpr ⟨mCtx, mBl.union mO, hu, hd, hCtx,
                sep_iff.mpr ⟨mBl, mO, rfl, hdB, hBl, hRd⟩⟩
              framecalc using ht
            refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st1, ar2, cs1, xr1, _, hStep02.1, hStep02.2.2.1, hwf1, hEvalPre,
              fun rcE stE csE vB mE hrcE hStepE => ?_⟩
            dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
            · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
              have hStep0E := CaStep.trans hStep02 hStepE
              have hmE1 :=
                sep_mono (P' := CaFullAt stE resPtr xr1) (fun _ h => CaFullAt.mono hStepE.2.1 h)
                  (by framecalc using hmE : (CaFullAt st1 resPtr xr1 ⋆ _) mE)
              have hDenE := caDen_mono_ctx hcs1Wf hStepE.2.2.2.2.1 hDen1E
              have hContZ : vB.contains e.kind.denote := hContE _ hDenE
              refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
              refine ⟨stE, vB, _, hStep0E.1, by framecalc using hmE1, ?_⟩
              dsimp only; wp_unfold; fbranch hRealB hNotRealB
              · have hIsR : caAcbIsReal vB = true := by
                  cases h : caAcbIsReal vB with
                  | true => rfl | false => rw [h] at hRealB; exact absurd rfl hRealB
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mE)
                  (P := AcbAt stE ball vB) hStep0E.2.2.1 (by framecalc using hmE1)
                exact (hQ 1#64 stE arF csE xr1 mE (Or.inr rfl)
                  (CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF))).1 rfl
                  (caElemWf_mono_ctx hStepE.2.2.2.2.1 hwf1)
                  (by rw [caFieldScale_elem_mono hcs1Wf hStepE.2.2.2.2.1 hwf1]; exact hsc1)
                  (by rw [hDenE]; congr 1; apply CComplex.ext
                      · rfl
                      · dsimp only [CComplex.cConj]
                        rw [caAcbIsReal_contains_im_zero hIsR hContZ]; grind)
                  (by framecalc using hmF)
              · obtain ⟨mBl, mO, huB, hdB, hBl, hO⟩ := sep_iff.mp
                  (by framecalc using hmE1 : (AcbAt stE ball vB ⋆ _) mE)
                obtain ⟨mR1, mI1, rfl, hdRI, hR1, hI1⟩ := sep_iff.mp hBl
                have hmEFlat := sep_iff.mpr ⟨mR1.union mI1, mO, huB, hdB,
                  sep_iff.mpr ⟨mR1, mI1, rfl, hdRI, hR1, hI1⟩, hO⟩
                refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                refine ⟨stE, vB.1, _, hStep0E.1, by framecalc using hmEFlat, ?_⟩
                dsimp only; wp_unfold; fbranch hReZ hReNz
                · have hRe0 : caArbIsExactZero vB.1 = true := by
                    cases h : caArbIsExactZero vB.1 with
                    | true => rfl | false => rw [h] at hReZ; exact absurd rfl hReZ
                  refine caConj_call_neg_ret hNeg hStep0E (caElemWf_mono_ctx hStepE.2.2.2.2.1 hwf1)
                    (by rw [caFieldScale_elem_mono hcs1Wf hStepE.2.2.2.2.1 hwf1]; exact hsc1)
                    hDenE ?_ (P := AcbAt stE ball vB) (by framecalc using hmE1) hQ
                  have hZ1 : e.kind.denote.1 = 0 := caArbIsExactZero_contains_eq hRe0 hContZ.1
                  exact CComplex.ext (by dsimp only [caCNeg, CComplex.cConj]; rw [hZ1]; grind) rfl
                · exact hJfail mE ⟨stE, ar2, csE, AcbAt stE ball vB, hStep0E,
                    by framecalc using hmE1⟩
            · subst h0E; fbranch _hokE hbadE
              · wp_unfold
                have hStep0E := CaStep.trans hStep02 hStepE
                have hSl := sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using hmE : (CaFullAt st1 resPtr xr1 ⋆ _) mE)
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mE)
                  (P := AcbSlot ball) hStep0E.2.2.1 (by framecalc using hSl)
                exact (hQ 0#64 stE arF csE (.rat 0) mE (Or.inl rfl)
                  (CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF))).2 rfl
                  (by framecalc using hmF)
              · exact absurd rfl hbadE)
        (fun Jeval hJeval => by
          wp_unfold; refine ⟨caExtTag e.kind, hldKind, ?_⟩
          fbranch _h5 hne5; · exact hJeval m1 rfl
          refine ⟨caExtTag e.kind, hldKind, ?_⟩
          fbranch _h3 hne3; · exact hJeval m1 rfl
          refine ⟨caExtTag e.kind, hldKind, ?_⟩
          fbranch _h4 hne4; · exact hJeval m1 rfl
          exfalso; rcases hTag with h | h | h
          · exact hne5 h
          · exact hne3 h
          · exact hne4 h)
  · subst h0; fbranch _hok hbad
    · wp_unfold; exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
    · exact absurd rfl hbad

/-! ## 4. `ca_eval_mpoly_ca_wp` (Fn 30) -/

private theorem caEvalMpoly_binPre_self {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st q e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p q e1 e2 (CaFullAt st q e2 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caEvalMpoly_copy_pre {L : CaCtxLayout} {ctx dst src : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st src e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst src e (CaFullAt st src e ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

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
    (by framecalc using hm : (CaFullArrayAt st0 valsPtr evals ⋆ _) m)
  have hB := sep_mono (P' := fun mR => MpolySrcReads L st1 cs1 mR pPtr P ∧ R mR)
    (fun _ ⟨hS, hR0⟩ => ⟨mpolySrcReads_mono hSt hCs hS, hR0⟩)
    (by framecalc using hA : ((fun mR => MpolySrcReads L st0 cs0 mR pPtr P ∧ R mR) ⋆ _) m)
  framecalc using hB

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
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt st valsPtr evals ⋆
      (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR)) m := hm
  obtain ⟨mSub0, _, _, _, hs0, cTail0, _, hCan, hU32, hhsLen0, hallocLt0, _, _, _⟩ :=
    mpolySrcReads_to_fmpzMpolyReads (by framecalc using hmKeep :
      (CaCtxFullAt L ctx st ar cs ⋆ (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR) ⋆ _) m)
  have hlenLt : P.terms.length < 2 ^ 56 := by omega
  have hnvLt : P.nvars < 2 ^ 58 := by
    obtain ⟨mV, _, _, _, hV, _⟩ :=
      sep_iff.mp (by framecalc using hmKeep : (CaFullArrayAt st valsPtr evals ⋆ _) m)
    have := caFullArrayAt_length_bound hV; omega
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (PP : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ PP ⋆ CaFullSlot resPtr ⋆
       CaFullArrayAt st' valsPtr evals ⋆ (fun mR => MpolySrcReads L st' cs' mR pPtr P ∧ R mR)) m' →
         Q (0#64, ()) m' :=
    fun st' ar' cs' PP m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := PP) hSt'.2.2.1 (by framecalc using hm')
      obtain ⟨m1a, m2a, hu, hd, h1a, ⟨_, h2a⟩⟩ := sep_iff.mp
        (by framecalc using hmF : ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot resPtr ⋆
          CaFullArrayAt st' valsPtr evals) ⋆
            (fun mR => MpolySrcReads L st' cs' mR pPtr P ∧ R mR)) m')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
        (by have ht := sep_iff.mpr ⟨m1a, m2a, hu, hd, h1a, h2a⟩; framecalc using ht)
  dsimp only [Func.wp, ca_eval_mpoly_ca, ca_eval_mpoly_ca_body]; wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmKeep),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmKeep), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hmKeep) (fun acc ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun term ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun vp ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  have hFailA : Q (0#64, ()) m3 :=
    hFail st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (by framecalc using hm3)
  fbranch ha0 haNz; · exact hFailA
  fbranch ht0 htNz; · exact hFailA
  fbranch hv0 hvNz; · exact hFailA
  simp only [show acc ≠ 0#64 from haNz, show term ≠ 0#64 from htNz, show vp ≠ 0#64 from hvNz,
    ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot acc ⋆ CaFullSlot term ⋆ CaFullSlot vp ⋆
      CaFullSlot resPtr ⋆ CaFullArrayAt st valsPtr evals ⋆
        (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR)) m3 := by
    have h1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm3 : (region acc 144 ⋆ _) m3)
    have h2 := sep_mono (P' := CaFullSlot term) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using h1 : (region term 144 ⋆ _) m3)
    have h3 := sep_mono (P' := CaFullSlot vp) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using h2 : (region vp 144 ⋆ _) m3)
    framecalc using h3
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, _, hst, har3, by framecalc using hm3Sl, fun ar4 m4 har4 hExt4 hm4 => ?_⟩
  dsimp only; wp_unfold
  have hStep04 := CaStep.of_arena (cs := cs) hst har4 (ArenaState.Extends.trans hExt03 hExt4)
  obtain ⟨mSub, hSub, _, _, _, _, _, _, _, _, _, _, _, hPCells⟩ :=
    mpolySrcReads_to_fmpzMpolyReads (L := L) (st := st) (cs := cs) (by framecalc using hm4 :
      (CaCtxFullAt L ctx st ar4 cs ⋆ (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR) ⋆ _) m4)
  refine ⟨BitVec.ofNat 64 P.nvars,
    loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hPCells)), ?_⟩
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
      wp_unfold
      exact hJi (0, st, ar4, cs, .rat 0) m4
        ⟨Nat.zero_le _, hStep04, trivial, caFieldScale_zero hcsWf,
         fun _ _ => by simp [caDen, CReal.ofRat_zero]⟩
        (by dsimp only [MemI]; framecalc using hm4))
    (fun Ji ⟨i, stI, arI, csI, accE⟩ mlI ⟨hiLe, hStepI, hwfAcc, hscAcc, hDenAcc⟩ hmlI ihI => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsIWf : csI.Wf L :=
    (caCtxFullAt_unpack
      (by dsimp only [MemI] at hmlI; framecalc using hmlI :
        (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)).1
  simp only [Blocks.get]; wp_unfold; dsimp only [MemI] at hmlI
  obtain ⟨mSubI, hSubI, cPtrI, _, hsI, cTailI, _, _, _, hhsLenI, _, _, hListDenI, hPCellsI⟩ :=
    mpolySrcReads_to_fmpzMpolyReads (by framecalc using hmlI :
      (CaCtxFullAt L ctx stI arI csI ⋆ (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR) ⋆ _)
        mlI)
  refine ⟨BitVec.ofNat 64 P.terms.length,
    loadVal_of_memSub hSubI (loadVal_cell64 (by framecalc using hPCellsI)), ?_⟩
  fbranch hiLt hiGe
  · have hiLtLen : i < P.terms.length := by rw [hiNat, hlenNat] at hiLt; exact hiLt
    have hldCi : loadVal mlI i64 (cPtrI + BitVec.ofNat 64 (8 * i)) = some (hsI[i]'(by omega)) := by
      have h := loadVal_array64 (i := i) (by simp; omega : i < (hsI ++ cTailI).length)
        (by framecalc using hPCellsI : (array64 cPtrI (hsI ++ cTailI) ⋆ _) mSubI)
      rw [List.getElem_append_left (by omega)] at h
      exact loadVal_of_memSub hSubI h
    refine ⟨cPtrI, loadVal_of_memSub hSubI (loadVal_cell64 (by framecalc using hPCellsI)), ?_⟩
    rw [show BitVec.ofNat 64 i * 8 = BitVec.ofNat 64 (8 * i) from bv64_mul_8_eq i]
    refine ⟨hsI[i]'(by omega), hldCi, ?_⟩
    have hDenCi : BigInt.Denotes stI (hsI[i]'(by omega)) (P.terms[i]'hiLtLen).coeff := by
      have h0 := bigIntListDenotes_getElem hListDenI i (by omega) (by simp; exact hiLtLen)
      simp only [List.getElem_map] at h0; exact h0
    refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stI, arI, csI, (P.terms[i]'hiLtLen).coeff, _, hStepI.1, hStepI.2.2.1, hDenCi,
      by framecalc using hmlI, fun arZ mZ harZ hExtZ hmZ => ?_⟩
    dsimp only; fbranch hbadZ _hokZ; · exact absurd hbadZ (by decide)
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
        wp_unfold
        exact hJv (0, stI, arZ, csI, .rat (ti.coeff : Rat)) mZ
          ⟨Nat.zero_le _, hStep0Z, CaCtxState.Extends.refl csI, PoolState.Extends.refl stI,
           trivial, caFieldScale_zero hcsIWf, fun _ _ => by
            simp only [caDen, List.take_zero, evalMonomialCAux]
            congr 1; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind⟩
          (by dsimp only [MemV]; framecalc using hmZ))
      (fun Jv ⟨v, stV, arV, csV, termE⟩ mlV
        ⟨hvLe, hStepV, hcsIV, hstIV, hwfT, hscT, hDenT⟩ hmlV ihV => ?_)
    have hvNat : (BitVec.ofNat 64 v).toNat = v := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcsVWf : csV.Wf L :=
      (caCtxFullAt_unpack
        (by dsimp only [MemV] at hmlV; framecalc using hmlV :
          (CaCtxFullAt L ctx stV arV csV ⋆ _) mlV)).1
    simp only [Blocks.get]; wp_unfold; dsimp only [MemV] at hmlV
    fbranch hvLt hvGe
    · have hvLtN : v < P.nvars := by rw [hvNat, hnvNat] at hvLt; exact hvLt
      obtain ⟨mSubV, hSubV, _, ePtrV, _, _, eTailV, _, _, _, _, _, _, hPCellsV⟩ :=
        mpolySrcReads_to_fmpzMpolyReads (L := L) (st := stV) (cs := csV) (by framecalc using hmlV :
          (CaCtxFullAt L ctx stV arV csV ⋆ (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR) ⋆ _)
            mlV)
      have hEncLen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars :=
        mpolyEncodeExps_length_sq (fun u hu => (hCan.1 u hu).2)
      have hivLt : i * P.nvars + v < (mpolyEncodeExps P.terms).length := by
        rw [hEncLen]
        calc i * P.nvars + v < i * P.nvars + P.nvars := by omega
          _ = (i + 1) * P.nvars := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ P.terms.length * P.nvars := Nat.mul_le_mul_right P.nvars (by omega)
      have hevLt : ti.exp[v]'(by omega) < 2 ^ 32 :=
        hU32 ti (List.getElem_mem hiLtLen) _ (List.getElem_mem (by omega))
      have hldEv : loadVal mlV i32 (ePtrV + BitVec.ofNat 64 (4 * (i * P.nvars + v))) =
          some (BitVec.ofNat 32 (ti.exp[v]'(by omega))) := by
        have h := loadVal_array (t := i32) (by decide) (i := i * P.nvars + v)
          (by simp; omega : i * P.nvars + v < (mpolyEncodeExps P.terms ++ eTailV).length)
          (by framecalc using hPCellsV :
            (array (t := i32) ePtrV (mpolyEncodeExps P.terms ++ eTailV) ⋆ _) mSubV)
        rw [List.getElem_append_left hivLt,
          mpolyEncodeExps_getElem_sq (fun u hu => (hCan.1 u hu).2) hiLtLen hvLtN hivLt] at h
        exact loadVal_of_memSub hSubV h
      refine ⟨ePtrV, loadVal_of_memSub hSubV (loadVal_cell64 (by framecalc using hPCellsV)), ?_⟩
      rw [bv64_mul_add_uncond i P.nvars v,
        show BitVec.ofNat 64 (i * P.nvars + v) * 4 =
          BitVec.ofNat 64 (4 * (i * P.nvars + v)) from bv64_mul_4_eq _]
      refine ⟨BitVec.ofNat 32 (ti.exp[v]'(by omega)), hldEv, ?_⟩
      refine wp_join0 (fun m1 => ∃ st1 ar1 cs1 term1,
          InvV (v + 1, st1, ar1, cs1, term1) ∧ (MemV (v + 1, st1, ar1, cs1, term1) ⋆ emp) m1)
        (fun _ m1 ⟨st1, ar1, cs1, term1, hInv1, hMem1⟩ => by
          simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          exact ihV (v + 1, st1, ar1, cs1, term1) m1 (by omega) hInv1 hMem1)
        (fun Jskip hJskip => ?_)
      wp_unfold; fbranch heNz heZ
      · have hZext : (BitVec.zeroExtend 64 (BitVec.ofNat 32 (ti.exp[v]'(by omega)))).toNat =
          ti.exp[v]'(by omega) := by
          simp only
            [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt]
          exact Nat.mod_eq_of_lt (by omega)
        rw [show BitVec.ofNat 64 v * 144 = BitVec.ofNat 64 (144 * v) from bv64_mul_144_eq v]
        have hPowPre : (CaCtxFullAt L ctx stV arV csV ⋆
            CaUnaryPre L stV csV vp (valsPtr + BitVec.ofNat 64 (144 * v)) (evals[v]'(by omega))
              (CaFullAt stV acc accE ⋆ CaFullAt stV term termE ⋆ CaFullSlot resPtr ⋆
               CaFullArrayAt stV valsPtr evals ⋆
                 (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR))) mlV := by
          obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
            (by framecalc using hmlV : (CaCtxFullAt L ctx stV arV csV ⋆ (CaFullSlot vp ⋆ _)) mlV)
          exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
            caFullSlot_caReads_to_unaryPre (L := L) (st := stV) (cs := csV) (by framecalc using hB)
              (fun mR hR => caFullArrayAt_getElem_reads (by omega)
                (R := CaFullAt stV acc accE ⋆ CaFullAt stV term termE ⋆ CaFullSlot resPtr ⋆
                  (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR)) (by framecalc using hR))⟩
        have hwfVv := caElemWf_mono_ctx hStepV.2.2.2.2.1
          (hwfVals _ (List.getElem_mem (l := evals) (n := v) (by omega)))
        have hscVv : caFieldScale csV (caElemFieldIdx (evals[v]'(by omega))) = 1 := by
          rw [caFieldScale_elem_mono hcsWf hStepV.2.2.2.2.1
            (hwfVals _ (List.getElem_mem (l := evals) (n := v) (by omega)))]
          exact hscVals _ (List.getElem_mem (l := evals) (n := v) (by omega))
        refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stV, arV, csV, evals[v]'(by omega), _, hStepV.1, hStepV.2.2.1, hwfVv, hPowPre,
          fun rcP stP arP csP vpE mP hrcP hStepP => ?_⟩
        dsimp only; refine ⟨fun h1P hwfVp hscVp hDenVp _ hmP => ?_, fun h0P hmP => ?_⟩
        · subst h1P; fbranch hbadP _hokP; · exact absurd hbadP (by decide)
          have hStep0P := CaStep.trans hStepV hStepP
          have hmP1 :
            (CaCtxFullAt L ctx stP arP csP ⋆ CaFullAt stP acc accE ⋆ CaFullAt stP term termE ⋆
              CaFullAt stP vp vpE ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stP valsPtr evals ⋆
              (fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR)) mP := by
            have h1 := sep_mono (P' := CaFullAt stP acc accE)
              (fun _ h => CaFullAt.mono hStepP.2.1 h)
              (by framecalc using hmP : (CaFullAt stV acc accE ⋆ _) mP)
            have h2 := sep_mono (P' := CaFullAt stP term termE)
              (fun _ h => CaFullAt.mono hStepP.2.1 h)
              (by framecalc using h1 : (CaFullAt stV term termE ⋆ _) mP)
            have h3 := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mP)
              hStepP.2.1 hStepP.2.2.2.2.1 (by framecalc using h2)
            framecalc using h3
          have hMulPre := caEvalMpoly_binPre_self (p := term) (q := vp) (m := mP)
            (F := CaFullAt stP acc accE ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stP valsPtr evals ⋆
              (fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR)) (by framecalc using hmP1)
          have hscTP : caFieldScale csP (caElemFieldIdx termE) = 1 := by
            rw [caFieldScale_elem_mono hcsVWf hStepP.2.2.2.2.1 hwfT]; exact hscT
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stP, arP, csP, termE, vpE, _, hStep0P.1, hStep0P.2.2.1,
            caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfT, hwfVp, hMulPre,
            fun rcM stM arM csM termM mM hrcM hStepM => ?_⟩
          dsimp only; refine ⟨fun h1M hwfTM hscTM hDenTM _ _ hmM => ?_, fun h0M hmM => ?_⟩
          · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
            have hStepPM := CaStep.trans hStepP hStepM
            have hmM1 : (MemV (v + 1, stM, arM, csM, termM) ⋆ emp) mM := by
              have h1 := sep_mono (P' := CaFullSlot vp) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hmM : (CaFullAt stP vp vpE ⋆ _) mM)
              have h2 := sep_mono (P' := CaFullAt stM acc accE)
                (fun _ h => CaFullAt.mono hStepM.2.1 h)
                (by framecalc using h1 : (CaFullAt stP acc accE ⋆ _) mM)
              have h3 := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mM)
                hStepM.2.1 hStepM.2.2.2.2.1 (by framecalc using h2)
              dsimp only [MemV]; framecalc using h3
            refine hJskip mM ⟨stM, arM, csM, termM,
              ⟨by omega, CaStep.trans hStepV hStepPM,
               CaCtxState.Extends.trans hcsIV hStepPM.2.2.2.2.1,
               PoolState.Extends.trans hstIV hStepPM.2.1, hwfTM, hscTM hscTP (hscVp hscVv),
               fun env hEnv => ?_⟩, hmM1⟩
            have hV0 := hEnv v (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              at hV0
            have hVpSome := hDenVp (env v) (caDen_mono_ctx hcsWf hStepV.2.2.2.2.1 hV0)
            rw [hZext] at hVpSome
            have hRes := hDenTM _ _
              (caDen_mono_ctx hcsVWf hStepP.2.2.2.2.1 (hDenT env hEnv)) hVpSome
            rw [hRes, evalMonomialCAux_split env 0 ti.exp v (by omega), Nat.zero_add]
            congr 1; apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
          · subst h0M; fbranch _hokM hbadM
            · wp_unfold
              have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mM)
                hStepM.2.1 hStepM.2.2.2.2.1 (by framecalc using hmM)
              exact hFail stM arM csM _ mM (CaStep.trans hStep0P hStepM) (by framecalc using hB)
            · exact absurd rfl hbadM
        · subst h0P; fbranch _hokP hbadP
          · wp_unfold
            have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mP)
              hStepP.2.1 hStepP.2.2.2.2.1 (by framecalc using hmP)
            exact hFail stP arP csP _ mP (CaStep.trans hStepV hStepP) (by framecalc using hB)
          · exact absurd rfl hbadP
      · have he0 : ti.exp[v]'(by omega) = 0 := by
          have := congrArg BitVec.toNat heZ
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt] at this
        refine hJskip mlV
          ⟨stV, arV, csV, termE, ⟨by omega, hStepV, hcsIV, hstIV, hwfT, hscT, fun env hEnv => ?_⟩,
          by dsimp only [MemV]; framecalc using hmlV⟩
        rw [hDenT env hEnv, evalMonomialCAux_split env 0 ti.exp v (by omega), he0]
        congr 1; simp only [caComplexPow]
        apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
    · have hvEq : v = P.nvars := by rw [hvNat, hnvNat] at hvGe; omega
      subst v
      have hTakeAll : ti.exp.take P.nvars = ti.exp := by rw [← htiLen, List.take_length]
      have hAddPre := caEvalMpoly_binPre_self (m := mlV)
        (F := CaFullSlot vp ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stV valsPtr evals ⋆
          (fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR)) (by framecalc using hmlV)
      have hscAccV : caFieldScale csV (caElemFieldIdx accE) = 1 := by
        rw [caFieldScale_elem_mono hcsIWf hcsIV hwfAcc]; exact hscAcc
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stV, arV, csV, accE, termE, _, hStepV.1, hStepV.2.2.1,
        caElemWf_mono_ctx hcsIV hwfAcc, hwfT, hAddPre, fun rcA stA arA csA acc1 mA hrcA hStepA =>
          ?_⟩
      dsimp only; refine ⟨fun h1A hwfA1 hscA1 hDenA1 _ hmA => ?_, fun h0A hmA => ?_⟩
      · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
        wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        have h1 := sep_mono (P' := CaFullSlot term) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hmA : (CaFullAt stV term termE ⋆ _) mA)
        have h2 := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mA)
          hStepA.2.1 hStepA.2.2.2.2.1 (by framecalc using h1)
        refine ihI (i + 1, stA, arA, csA, acc1) mA (by omega)
          ⟨by omega, CaStep.trans hStepV hStepA, hwfA1, hscA1 hscAccV hscT, fun env hEnv => ?_⟩
          (by dsimp only [MemI]; framecalc using h2)
        have hTSome := hDenT env hEnv; rw [hTakeAll] at hTSome
        rw [hDenA1 _ _ (caDen_mono_ctx hcsIWf hcsIV (hDenAcc env hEnv)) hTSome trivial,
          List.take_succ_eq_append_getElem hiLtLen, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
      · subst h0A; fbranch _hokA hbadA
        · wp_unfold
          have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mA)
            hStepA.2.1 hStepA.2.2.2.2.1 (by framecalc using hmA)
          exact hFail stA arA csA _ mA (CaStep.trans hStepV hStepA) (by framecalc using hB)
        · exact absurd rfl hbadA
  · have hiEq : i = P.terms.length := by rw [hiNat, hlenNat] at hiGe; omega
    subst i
    have hCpPre := caEvalMpoly_copy_pre (m := mlI)
      (F := CaFullSlot term ⋆ CaFullSlot vp ⋆ CaFullArrayAt stI valsPtr evals ⋆
        (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR)) (by framecalc using hmlI)
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, stI, arI, csI, accE, _, hStepI.1, hStepI.2.2.1, hwfAcc, hCpPre,
      fun rcC arC mC hrcC harC hExtC => ?_⟩
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
        (P := CaFullAt stI acc accE ⋆ CaFullSlot term ⋆ CaFullSlot vp) harC (by framecalc using hmC)
      obtain ⟨m1a, m2a, hu, hd, h1a, ⟨_, h2a⟩⟩ := sep_iff.mp
        (by framecalc using hmF : ((CaCtxFullAt L ctx stI arF csI ⋆ CaFullAt stI resPtr accE ⋆
          CaFullArrayAt stI valsPtr evals) ⋆
            (fun mR => MpolySrcReads L stI csI mR pPtr P ∧ R mR)) mC)
      refine (hQ 1#64 stI arF csI accE mC (Or.inr rfl)
        (CaStep.trans hStepI
          (CaStep.of_arena hStepI.1 harF (ArenaState.Extends.trans hExtC hExtF)))).1 rfl
        hwfAcc hscAcc (fun env hEnv => ?_)
          (by have ht := sep_iff.mpr ⟨m1a, m2a, hu, hd, h1a, h2a⟩; framecalc using ht)
      have h0 := hDenAcc env hEnv; rw [List.take_length] at h0; exact h0
    · subst h0C; wp_unfold
      exact hFail stI arC csI _ mC (CaStep.trans hStepI (CaStep.of_arena hStepI.1 harC hExtC))
        (by framecalc using hmC)

#assert_std3 ca_conj_ext_gen_wp
#assert_std3 ca_eval_mpoly_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
