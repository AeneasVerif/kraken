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
# FrameCalc WP Soundness Proofs for Calcium Conjugation & `Re`/`Im`/`Abs2`
(`Flint/Proofs/CaSqrt.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` functions of `Flint/Src/Ca.lean` (Fns 29–34):
`ca_conj_ext_gen`, `ca_eval_mpoly_ca`, `ca_conj`, `ca_re`, `ca_im`, `ca_abs2`.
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
    have hsq : (0 : CReal) ≤ z.1 * z.1 := by
      rcases CReal.le_total 0 z.1 with hge | hle
      · exact CReal.mul_nonneg hge hge
      · have hneg : (0 : CReal) ≤ -z.1 := by grind
        have := CReal.mul_nonneg hneg hneg; grind
    have h1lt : (0 : CReal) < 1 := by
      have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
      simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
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

theorem caFieldArrayAt_split_elem_sq {st : PoolState} {p : BitVec 64}
  {fs : List CaFieldEntry}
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
    have h1 : (0 : CReal) = 1 := by grind
    have hlt : (0 : CReal) < 1 := by
      have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
      simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
    exact hlt.2 h1
  refine ⟨hne, ?_⟩
  unfold caComplexInv CComplex.cConj; rw [h]
  apply CComplex.ext <;> dsimp only
  · rw [show (1 : CReal)⁻¹ = 1 by
      have := CReal.mul_inv_cancel (x := (1 : CReal)) (fun h0 => by
        have hlt : (0 : CReal) < 1 := by
          have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
          simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
        exact hlt.2 h0.symm)
      grind]
    grind
  · rw [show (1 : CReal)⁻¹ = 1 by
      have := CReal.mul_inv_cancel (x := (1 : CReal)) (fun h0 => by
        have hlt : (0 : CReal) < 1 := by
          have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
          simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
        exact hlt.2 h0.symm)
      grind]
    grind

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
    have :=
      (CReal.ofRat_inj (p := (den : Rat)) (q := 0)).mp (by simpa only [CReal.ofRat_zero] using h1)
    exact hdNe this
  rw [qPolyOfZPoly_eq_map_sq hn hd]; symm; rw [cComplex_cDiv_eq_iff hdRNe]; symm
  clear hn
  induction zcs with
  | nil =>
    simp only [List.map_nil, evalQPolyC, evalZPolyC]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  | cons c cs ih =>
    simp only [List.map_cons, evalQPolyC, evalZPolyC]
    have hmul : CComplex.cMul (CReal.ofRat ((c : Rat) / (den : Rat)), 0)
      (CReal.ofRat (den : Rat), 0) =
        (CReal.ofRat (c : Rat), 0) := by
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
  unfold zPolyContent
  simpa only [Nat.zero_mul] using hgo c 0

theorem fmpqPoly_canonical_unique {c1 c2 : FmpzPoly} {d1 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hn1 : zPolyIsNormal c1) (hn2 : zPolyIsNormal c2)
    (he1 : c1 = [] → d1 = 1) (he2 : c2 = [] → d2 = 1)
    (hg1 : c1 ≠ [] → Nat.gcd (zPolyContent c1) d1 = 1)
    (hg2 : c2 ≠ [] → Nat.gcd (zPolyContent c2) d2 = 1)
    (heq : qPolyOfZPoly c1 d1 = qPolyOfZPoly c2 d2) : c1 = c2 ∧ d1 = d2 := by
  rw [qPolyOfZPoly_eq_map_sq hn1 hd1, qPolyOfZPoly_eq_map_sq hn2 hd2] at heq
  have hlen : c1.length = c2.length := by
    have := congrArg List.length heq; simpa using this
  have hd1Ne : (d1 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this; omega
  have hd2Ne : (d2 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this; omega
  have hcross : c1.map (· * (d2 : Int)) = c2.map (· * (d1 : Int)) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have hi : i < c1.length := by simpa using hi1
    have hqi : (c1[i]'hi : Rat) / (d1 : Rat) = (c2[i]'(by omega) : Rat) / (d2 : Rat) := by
      have h0 := congrArg (fun l => l[i]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega : i < c2.length), Option.map_some] at h0
      exact Option.some.inj h0
    have hq2 : (c1[i]'hi : Rat) * (d2 : Rat) = (c2[i]'(by omega) : Rat) * (d1 : Rat) := by
      have h1 := congrArg (fun x => x * (d1 : Rat) * (d2 : Rat)) hqi
      have hL : (c1[i]'hi : Rat) / (d1 : Rat) * (d1 : Rat) * (d2 : Rat) = (c1[i]'hi : Rat) *
        (d2 : Rat) := by
        rw [Rat.div_def, Rat.mul_assoc (c1[i]'hi : Rat), Rat.inv_mul_cancel _ hd1Ne, Rat.mul_one]
      have hR : (c2[i]'(by omega) : Rat) / (d2 : Rat) * (d1 : Rat) * (d2 : Rat) =
        (c2[i]'(by omega) : Rat) * (d1 : Rat) := by
        rw [Rat.mul_assoc ((c2[i]'(by omega) : Rat) / (d2 : Rat)),
          Rat.mul_comm (d1 : Rat) (d2 : Rat),
          ← Rat.mul_assoc, Rat.div_def, Rat.mul_assoc (c2[i]'(by omega) : Rat),
            Rat.inv_mul_cancel _ hd2Ne, Rat.mul_one]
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
    have hd12 : d1 ∣ d2 :=
      (Nat.Coprime.symm (hg1 h1)).dvd_of_dvd_mul_left ⟨zPolyContent c2, by rw [hcont, Nat.mul_comm]⟩
    have hd21 : d2 ∣ d1 :=
      (Nat.Coprime.symm (hg2 h2)).dvd_of_dvd_mul_left
        ⟨zPolyContent c1, by rw [← hcont, Nat.mul_comm]⟩
    have hdEq : d1 = d2 := Nat.dvd_antisymm hd12 hd21
    refine ⟨?_, hdEq⟩
    subst hdEq
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have h0 := congrArg (fun l => l[i]?) hcross
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.map_some] at h0
    have hmul := Option.some.inj h0
    exact Int.eq_of_mul_eq_mul_right (by omega : (d1 : Int) ≠ 0) hmul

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

theorem fmpzMpolyReads_mono {st st' : PoolState} {mR : Mem 64} {pPtr : BitVec 64}
  {P : FmpzMpoly}
    (hst : st.Extends st') (h : FmpzMpolyReads st mR pPtr P) : FmpzMpolyReads st' mR pPtr P := by
  obtain
    ⟨mSub, hSub, cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, hallocLt, heTailLen, hLD,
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
        by
          simpa only
            [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hAt⟩

/-! ## 2. `ca_conj_ext_gen_wp` (Fn 29) -/

theorem ca_conj_ext_gen_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealSpec)
    (hArbZero : Γ.Has "arb_is_zero" arbIsZeroSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec) :
    ∀ xs m Q X, caConjExtGenFullSpec xs m Q X → Func.wp Γ ca_conj_ext_gen.body xs m Q X := by
  rintro ⟨ctx, resPtr, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, e, R, hst, har, hGet, hm, hQ⟩
  have hlt : extIdx.toNat < cs.exts.length := (List.getElem?_eq_some_iff.mp hGet).1
  have heBv : BitVec.ofNat 64 extIdx.toNat = extIdx :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt extIdx.isLt])
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    calc extIdx * 224 = BitVec.ofNat 64 extIdx.toNat * 224#64 := by rw [heBv]; rfl
      _ = BitVec.ofNat 64 (224 * extIdx.toNat) := bv64_mul_224_eq extIdx.toNat
  dsimp only [Func.wp, ca_conj_ext_gen, ca_conj_ext_gen_body]
  wp_unfold
  refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm), ?_⟩
  rw [hmul224]
  -- `ca_set_ext_gen(ctx, res, ext_idx)`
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
    have heWf1 : e.WfAt cs1 extIdx.toNat := by
      rw [← heEq1]; exact hcs1Wf.2.2.2.2.2.1 extIdx.toNat hlt1
    obtain ⟨Fext, hExt0⟩ := caExtArrayAt_split_elem_sq hlt1
      (by framecalc using hUnp1 : (CaExtArrayAt st1 L.extsPtr cs1.exts ⋆ _) m1)
    rw [heEq1] at hExt0
    obtain ⟨mE, mF, huE, hdE, ⟨hash, auxFlag, hECells⟩, hF⟩ := sep_iff.mp hExt0
    have hExtFlat := sep_iff.mpr ⟨mE, mF, huE, hdE, hECells, hF⟩
    have hldKind : loadVal m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) =
        some (caExtTag e.kind) := loadVal_cell64 (by framecalc using hExtFlat)
    have hRetId : (e.ConjSound → e.kind.denote.2 = 0) → Q (1#64, ()) m1 := fun hIm =>
      (hQ 1#64 st1 ar1 cs1 xr1 m1 (Or.inr rfl) hStep1).1 rfl hwf1 hsc1
        (fun hCS => Or.inl (by
          rw [hDen1E]; congr 1; apply CComplex.ext
          · rfl
          · dsimp only [CComplex.cConj]; rw [hIm hCS]; grind)) hm1
    have hNegCall : (e.ConjSound → caCNeg e.kind.denote = CComplex.cConj e.kind.denote) →
        wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
          (Arg.var ctx, Arg.var resPtr, Arg.var resPtr, ()) fun p => .ret (Arg.var p.1, ())) m1 :=
            fun hNegEq => by
      have hNegPre :
        (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaUnaryPre L st1 cs1 resPtr resPtr xr1 R) m1 := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp (by framecalc using hm1 :
          (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ (CaFullAt st1 resPtr xr1 ⋆ R)) m1)
        obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hB
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
          unfold CaUnaryPre; simp only [↓reduceIte]
          exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun h => absurd rfl h, hR⟩⟩
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs1, xr1, R, hStep1.1, hStep1.2.2.1, hwf1, hNegPre,
        fun rcN stN arN csN xrN mN hrcN hStepN => ?_⟩
      dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hmN => ?_, fun h0N hmN => ?_⟩
      · subst h1N; wp_unfold
        exact (hQ 1#64 stN arN csN xrN mN (Or.inr rfl) (CaStep.trans hStep1 hStepN)).1 rfl
          hwfN (hscN hsc1) (fun hCS => Or.inl (by rw [hDenN _ hDen1E trivial, hNegEq hCS])) hmN
      · subst h0N; wp_unfold
        exact (hQ 0#64 stN arN csN (.rat 0) mN (Or.inl rfl) (CaStep.trans hStep1 hStepN)).2 rfl hmN
    wp_unfold; refine ⟨caExtTag e.kind, hldKind, ?_⟩
    cases hKind : e.kind with
    | constPi =>
      simp only [caExtTag]; fbranch _h1 hne; · exact hRetId (fun _ => by rw [hKind]; rfl)
      exact absurd hne (by decide)
    | constLog2 =>
      simp only [caExtTag]; fbranch hbad _h; · exact absurd hbad (by decide)
      refine ⟨2#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
      fbranch _h2 hne; · exact hRetId (fun _ => by rw [hKind]; rfl)
      exact absurd hne (by decide)
    | qqbar poly z =>
      simp only [caExtTag]; fbranch h1 _h1; · exact absurd h1 (by decide)
      refine ⟨0#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
      fbranch h2 _h2; · exact absurd h2 (by decide)
      refine ⟨0#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
      fbranch _h0 hne0
      · -- `e->kind == CA_EXT_QQBAR`
        refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, e.enc, _, hStep1.1, by framecalc using hExtFlat, ?_⟩
        dsimp only; wp_unfold; fbranch hReal hNotReal
        · have hIsR : caAcbIsReal e.enc = true := by
            cases h : caAcbIsReal e.enc with
            | true => rfl
            | false => rw [h] at hReal; exact absurd rfl hReal
          exact hRetId (fun _ => caAcbIsReal_contains_im_zero hIsR heWf1.2.1)
        · have hNotR : caAcbIsReal e.enc = false := by
            cases h : caAcbIsReal e.enc with
            | false => rfl
            | true => rw [h] at hNotReal; exact absurd hNotReal (by decide)
          refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1),
            L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm1), ?_⟩
          refine wp_join0 (fun m' => m' = m1 ∧ poly ≠ [1, 0, 1]) (fun _ m' ⟨hm', hNeI⟩ => by
            subst m'
            have hInvPre :
              (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaUnaryPre L st1 cs1 resPtr resPtr xr1 R) m1 := by
              obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp (by framecalc using hm1 :
                (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ (CaFullAt st1 resPtr xr1 ⋆ R)) m1)
              obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hB
              exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
                unfold CaUnaryPre; simp only [↓reduceIte]
                exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun h => absurd rfl h, hR⟩⟩
            refine wp_call_spec hInv ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st1, ar1, cs1, xr1, R, hStep1.1, hStep1.2.2.1, hwf1, hInvPre,
              fun rcI stI arI csI xrI mI hrcI hStepI => ?_⟩
            dsimp only; refine ⟨fun h1I hwfI hscI _ _ hDenI _ hmI => ?_, fun h0I hmI => ?_⟩
            · subst h1I; wp_unfold
              refine (hQ 1#64 stI arI csI xrI mI (Or.inr rfl) (CaStep.trans hStep1 hStepI)).1 rfl
                hwfI (hscI hsc1) (fun hCS => ?_) hmI
              rw [CaExtEntry.ConjSound, hKind] at hCS
              rcases hCS with ⟨hr, _⟩ | hp | hunit
              · rw [hNotR] at hr; cases hr
              · exact absurd hp hNeI
              · obtain ⟨hzNe, hInvEq⟩ := cConj_unit_circle hunit
                have hRes := (hDenI hsc1).1 z (by rw [hDen1E, hKind]; rfl) hzNe
                rw [hKind]; dsimp only [CaExtKind.denote]
                rcases hRes with hS | hSp
                · exact Or.inl (by rw [hS, hInvEq])
                · exact Or.inr ⟨3, hSp⟩
            · subst h0I; wp_unfold
              exact
                (hQ 0#64 stI arI csI (.rat 0) mI (Or.inl rfl) (CaStep.trans hStep1 hStepI)).2 rfl
                  hmI)
            (fun Jinv hJinv => ?_)
          rw [hKind] at hExtFlat; dsimp only at hExtFlat
          obtain
            ⟨mPoly, mOP, huP, hdP, ⟨_, cPtr, hs, tail, hhsLen, htotLt, hListDen, hPolyCells⟩,
              hOP⟩ :=
            sep_iff.mp (by framecalc using hExtFlat :
              (FmpzPolyAt st1 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) poly ⋆ _)
                m1)
          have hPFlat := sep_iff.mpr ⟨mPoly, mOP, huP, hdP, hPolyCells, hOP⟩
          have hldLen : loadVal m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64) =
              some (BitVec.ofNat 64 poly.length) := by
            have h := loadVal_cell64 (by framecalc using hPFlat :
              (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64)
                (BitVec.ofNat 64 poly.length) ⋆ _) m1)
            rwa [show L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64 =
              L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) +
                40#64 by rw [BitVec.add_assoc]; rfl] at h
          wp_unfold
          refine ⟨BitVec.ofNat 64 poly.length, hldLen, ?_⟩
          fbranch hlenEq3 hlenNe3
          · have hlen3 : poly.length = 3 := by
              have := congrArg BitVec.toNat hlenEq3
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (3 : BitVec 64).toNat = 3 from rfl] at this
            have hldCPtr : loadVal m1 i64
              (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) =
                some cPtr := loadVal_cell64 (by framecalc using hPFlat)
            have hldH0 : loadVal m1 i64 (cPtr + 0#64) = some (hs[0]'(by omega)) := by
              have h := loadVal_array64 (i := 0) (by simp; omega : 0 < (hs ++ tail).length)
                (by framecalc using hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m1)
              rw [List.getElem_append_left (by omega)] at h; simpa only [Nat.mul_zero] using h
            have hldH1 : loadVal m1 i64 (cPtr + 8#64) = some (hs[1]'(by omega)) := by
              have h := loadVal_array64 (i := 1) (by simp; omega : 1 < (hs ++ tail).length)
                (by framecalc using hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m1)
              rw [List.getElem_append_left (by omega)] at h
              simpa only [show 8 * 1 = 8 by decide] using h
            have hldH2 : loadVal m1 i64 (cPtr + 16#64) = some (hs[2]'(by omega)) := by
              have h := loadVal_array64 (i := 2) (by simp; omega : 2 < (hs ++ tail).length)
                (by framecalc using hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m1)
              rw [List.getElem_append_left (by omega)] at h
              simpa only [show 8 * 2 = 16 by decide] using h
            obtain ⟨Fp, hSpP, _, _⟩ :=
              caCtxFullAt_split_pool
                (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)
            have hOneDen : BigInt.Denotes st1 3#64 1 :=
              Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
            refine ⟨cPtr, hldCPtr, ?_⟩
            rw [show cPtr + (0 : BitVec 64) * 8 = cPtr + 0#64 by bv_normalize]
            refine ⟨hs[0]'(by omega), hldH0, ?_⟩
            refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, poly[0]'(by omega), 1, _, hStep1.1,
              bigIntListDenotes_getElem hListDen 0 (by omega) (by omega), hOneDen,
                by framecalc using hSpP, ?_⟩
            dsimp only; wp_unfold; fbranch hc0Eq hc0Ne
            · have hp0 : poly[0]'(by omega) = 1 := cmpInt64_eq_zero_iff_sq.mp hc0Eq
              refine ⟨cPtr, hldCPtr, ?_⟩
              rw [show cPtr + (1 : BitVec 64) * 8 = cPtr + 8#64 by bv_normalize]
              refine ⟨hs[1]'(by omega), hldH1, ?_⟩
              fbranch hh1Eq hh1Ne
              · have hp1 : poly[1]'(by omega) = 0 :=
                  (bigInt_denotes_zero_iff_sq
                    (bigIntListDenotes_getElem hListDen 1 (by omega) (by omega))).mp hh1Eq
                refine ⟨cPtr, hldCPtr, ?_⟩
                rw [show cPtr + (2 : BitVec 64) * 8 = cPtr + 16#64 by bv_normalize]
                refine ⟨hs[2]'(by omega), hldH2, ?_⟩
                refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, poly[2]'(by omega), 1, _, hStep1.1,
                  bigIntListDenotes_getElem hListDen 2 (by omega) (by omega), hOneDen,
                    by framecalc using hSpP, ?_⟩
                dsimp only; wp_unfold; fbranch hc2Eq hc2Ne
                · have hp2 : poly[2]'(by omega) = 1 := cmpInt64_eq_zero_iff_sq.mp hc2Eq
                  have hPolyEq : poly = [1, 0, 1] := by
                    rcases poly with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
                    simp at hp0 hp1 hp2; rw [hp0, hp1, hp2]
                  have hRoot : evalZPolyC [1, 0, 1] z = (0, 0) := by
                    have hw := heWf1.1; rw [hKind, hPolyEq] at hw; exact hw.2
                  refine hNegCall (fun _ => ?_)
                  rw [hKind]; dsimp only [CaExtKind.denote]
                  rcases evalZPolyC_one_zero_one_roots_sq hRoot with rfl | rfl <;>
                    (apply CComplex.ext <;> dsimp only [caCNeg, CComplex.cConj] <;> grind)
                · exact hJinv m1 ⟨rfl, fun hp => by subst hp; exact hc2Ne rfl⟩
              · exact hJinv m1 ⟨rfl, fun hp => by
                  subst hp; exact hh1Ne ((bigInt_denotes_zero_iff_sq
                    (bigIntListDenotes_getElem hListDen 1 (by omega) (by omega))).mpr rfl)⟩
            · exact hJinv m1 ⟨rfl, fun hp => by subst hp; exact hc0Ne rfl⟩
          · exact hJinv m1 ⟨rfl, fun hp => by subst hp; exact hlenNe3 rfl⟩
      · exact absurd rfl hne0
    | sqrtOf arg =>
      simp only [caExtTag]; fbranch h1 _h1; · exact absurd h1 (by decide)
      refine ⟨5#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
      fbranch h2 _h2; · exact absurd h2 (by decide)
      refine ⟨5#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
      fbranch h3 _h3; · exact absurd h3 (by decide)
      refine wp_join0 (fun m' => ∃ st' ar' cs', CaStep st st' ar ar' cs cs' ∧ cs1.Extends cs' ∧
          (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr1 ⋆ R) m')
        (fun _ m' ⟨st', ar', cs', hSt', hcs1', hm'⟩ => by
          simp only [Blocks.get]; wp_unfold
          refine (hQ 1#64 st' ar' cs' xr1 m' (Or.inr rfl) hSt').1 rfl
            (caElemWf_mono_ctx hcs1' hwf1)
            (by rw [caFieldScale_elem_mono hcs1Wf hcs1' hwf1]; exact hsc1)
            (fun hCS => Or.inl (by
              rw [caDen_mono_ctx hcs1Wf hcs1' hDen1E]; congr 1
              rw [CaExtEntry.ConjSound, hKind] at hCS
              apply CComplex.ext
              · rfl
              · dsimp only [CComplex.cConj]; rw [hKind, hCS]; grind)) hm')
        (fun Jend hJend => ?_)
      wp_unfold; refine ⟨5#64, by rw [hKind] at hldKind; exact hldKind, ?_⟩
      fbranch _h5 hne5
      · refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1),
          L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm1), ?_⟩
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
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hm2B : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆
                (AcbSlot ball ⋆ (CaFullAt st1 resPtr xr1 ⋆ R))) m2)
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
            refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
            refine ⟨stE, vB, _, hStep0E.1, by framecalc using hmE1, ?_⟩
            dsimp only; wp_unfold; fbranch hRealB hNotRealB
            · obtain ⟨arF, harF, hExtF, hmF⟩ :=
                caCtxFullAt_retire_any (m := mE) (P := AcbAt stE ball vB)
                hStep0E.2.2.1 (by framecalc using hmE1)
              exact (hQ 1#64 stE arF csE xr1 mE (Or.inr rfl)
                (CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF))).1 rfl
                (caElemWf_mono_ctx hStepE.2.2.2.2.1 hwf1)
                (by rw [caFieldScale_elem_mono hcs1Wf hStepE.2.2.2.2.1 hwf1]; exact hsc1)
                (fun hCS => Or.inl (by
                  rw [caDen_mono_ctx hcs1Wf hStepE.2.2.2.2.1 hDen1E]; congr 1
                  rw [CaExtEntry.ConjSound, hKind] at hCS
                  apply CComplex.ext
                  · rfl
                  · dsimp only [CComplex.cConj]; rw [hKind, hCS]; grind)) (by framecalc using hmF)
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
                have hNegPre : (CaCtxFullAt L ctx stE ar2 csE ⋆
                    CaUnaryPre L stE csE resPtr resPtr xr1 (AcbAt stE ball vB ⋆ R)) mE := by
                  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                    (by framecalc using hmE1 :
                      (CaCtxFullAt L ctx stE ar2 csE ⋆ (CaFullAt stE resPtr xr1 ⋆ _)) mE)
                  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hB
                  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
                    unfold CaUnaryPre; simp only [↓reduceIte]
                    exact sep_iff.mpr
                      ⟨mA, mR, hu2, hd2, hA, fun h => absurd rfl h, by framecalc using hR⟩⟩
                refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stE, ar2, csE, xr1, _, hStep0E.1, hStep0E.2.2.1,
                  caElemWf_mono_ctx hStepE.2.2.2.2.1 hwf1, hNegPre,
                  fun rcN stN arN csN xrN mN hrcN hStepN => ?_⟩
                dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hmN => ?_, fun h0N hmN => ?_⟩
                · subst h1N; wp_unfold
                  obtain ⟨arF, harF, hExtF, hmF⟩ :=
                    caCtxFullAt_retire_any (m := mN) (P := AcbAt stE ball vB)
                    hStepN.2.2.1 (by framecalc using hmN)
                  refine (hQ 1#64 stN arF csN xrN mN (Or.inr rfl)
                    (CaStep.trans (CaStep.trans hStep0E hStepN)
                      (CaStep.of_arena hStepN.1 harF hExtF))).1 rfl
                    hwfN
                      (hscN
                        (by rw [caFieldScale_elem_mono hcs1Wf hStepE.2.2.2.2.1 hwf1]; exact hsc1))
                    (fun hCS => Or.inl (by
                      have hDenE := caDen_mono_ctx hcs1Wf hStepE.2.2.2.2.1 hDen1E
                      rw [hDenN _ hDenE trivial]
                      have hC := hContE _ hDenE
                      have hZ1 : e.kind.denote.1 = 0 := caArbIsExactZero_contains_eq hRe0 hC.1
                      have hZ2 : e.kind.denote.2 = 0 :=
                        by rw [CaExtEntry.ConjSound, hKind] at hCS; rw [hKind]; exact hCS
                      congr 1; apply CComplex.ext
                      · dsimp only [caCNeg, CComplex.cConj]; rw [hZ1]; grind
                      · rfl)) (by framecalc using hmF)
                · subst h0N; wp_unfold
                  obtain ⟨arF, harF, hExtF, hmF⟩ :=
                    caCtxFullAt_retire_any (m := mN) (P := AcbAt stE ball vB)
                    hStepN.2.2.1 (by framecalc using hmN)
                  exact (hQ 0#64 stN arF csN (.rat 0) mN (Or.inl rfl)
                    (CaStep.trans (CaStep.trans hStep0E hStepN)
                      (CaStep.of_arena hStepN.1 harF hExtF))).2 rfl
                    (by framecalc using hmF)
              · obtain ⟨arF, harF, hExtF, hmF⟩ :=
                  caCtxFullAt_retire_any (m := mE) (P := AcbAt stE ball vB)
                  hStep0E.2.2.1 (by framecalc using hmE1)
                exact hJend mE
                  ⟨stE, arF, csE, CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF),
                  hStepE.2.2.2.2.1, by framecalc using hmF⟩
          · subst h0E; fbranch _hokE hbadE
            · wp_unfold
              have hStep0E := CaStep.trans hStep02 hStepE
              have hSl := sep_mono (P' := CaFullSlot resPtr) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hmE : (CaFullAt st1 resPtr xr1 ⋆ _) mE)
              obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mE) (P := AcbSlot ball)
                hStep0E.2.2.1 (by framecalc using hSl)
              exact (hQ 0#64 stE arF csE (.rat 0) mE (Or.inl rfl)
                (CaStep.trans hStep0E (CaStep.of_arena hStep0E.1 harF hExtF))).2 rfl
                  (by framecalc using hmF)
            · exact absurd rfl hbadE
      · exact absurd rfl hne5
    | expOf _ | logOf _ | atanOf _ | atanhOf _ =>
      simp only [caExtTag]
      fbranch h1 _h1; · exact absurd h1 (by decide)
      refine ⟨caExtTag e.kind, hldKind, ?_⟩
      rw [hKind]; simp only [caExtTag]
      fbranch h2 _h2; · exact absurd h2 (by decide)
      refine ⟨caExtTag e.kind, hldKind, ?_⟩
      rw [hKind]; simp only [caExtTag]
      fbranch h3 _h3; · exact absurd h3 (by decide)
      refine wp_join0 (fun m' => m' = m1) (fun _ m' hm' => by
        subst m'; simp only [Blocks.get]; wp_unfold
        exact hRetId (fun hCS => by rw [CaExtEntry.ConjSound, hKind] at hCS; rw [hKind]; exact hCS))
        (fun Jend hJend => by
          wp_unfold; refine ⟨caExtTag e.kind, hldKind, ?_⟩
          rw [hKind]; simp only [caExtTag]; fbranch h5 _h5; · exact absurd h5 (by decide)
          exact hJend m1 rfl)
  · subst h0; fbranch _hok hbad
    · wp_unfold; exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
    · exact absurd rfl hbad

/-! ## 3. `ca_eval_mpoly_ca_wp` (Fn 30) -/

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
  dsimp only [Func.wp, ca_eval_mpoly_ca, ca_eval_mpoly_ca_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmKeep),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmKeep), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hmKeep)
    (fun acc ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1)
    (fun term ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2)
    (fun vp ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  have hFailA : Q (0#64, ()) m3 :=
    hFail st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (by framecalc using hm3)
  fbranch ha0 haNz; · exact hFailA
  fbranch ht0 htNz; · exact hFailA
  fbranch hv0 hvNz; · exact hFailA
  simp only
    [show acc ≠ 0#64 from haNz, show term ≠ 0#64 from htNz, show vp ≠ 0#64 from hvNz, ↓reduceIte]
      at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot acc ⋆ CaFullSlot term ⋆ CaFullSlot vp ⋆
      CaFullSlot resPtr ⋆ CaFullArrayAt st valsPtr evals ⋆
        (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR)) m3 := by
    have h1 :=
      sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm3 : (region acc 144 ⋆ _) m3)
    have h2 :=
      sep_mono (P' := CaFullSlot term) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using h1 : (region term 144 ⋆ _) m3)
    have h3 :=
      sep_mono (P' := CaFullSlot vp) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using h2 : (region vp 144 ⋆ _) m3)
    framecalc using h3
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, _, hst, har3, by framecalc using hm3Sl, fun ar4 m4 har4 hExt4 hm4 => ?_⟩
  dsimp only; wp_unfold
  have hStep04 := CaStep.of_arena (cs := cs) hst har4 (ArenaState.Extends.trans hExt03 hExt4)
  have hldNv4 : loadVal m4 i64 (pPtr + 32#64) = some (BitVec.ofNat 64 P.nvars) := by
    obtain ⟨mSub, hSub, _, _, _, _, _, _, _, _, _, _, _, hPCells⟩ :=
      mpolySrcReads_to_fmpzMpolyReads (L := L) (st := st) (cs := cs) (by framecalc using hm4 :
        (CaCtxFullAt L ctx st ar4 cs ⋆ (fun mR => MpolySrcReads L st cs mR pPtr P ∧ R mR) ⋆ _) m4)
    exact loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hPCells))
  refine ⟨BitVec.ofNat 64 P.nvars, hldNv4, ?_⟩
  let termVal : (Nat → CComplex) → MpolyTerm → CComplex := fun env t =>
    CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux env 0 t.exp)
  let InvI : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
    fun ⟨i, stI, arI, csI, accE⟩ =>
      i ≤ P.terms.length ∧ CaStep st stI ar arI cs csI ∧
      CaElemWf csI accE ∧ caFieldScale csI (caElemFieldIdx accE) = 1 ∧
      ∀ env : Nat → CComplex,
        (∀ k, k < evals.length → caDen cs.toRef (evals.getD k (.rat 0)) = some (env k) ∨
          ∃ tag, evals.getD k (.rat 0) = .special tag) →
        caDen csI.toRef accE =
          some ((P.terms.take i).foldl (fun a t => CComplex.cAdd a (termVal env t)) (0, 0)) ∨
          ∃ tag, accE = .special tag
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
         fun _ _ => Or.inl (by simp [caDen, CReal.ofRat_zero])⟩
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
  refine
    ⟨BitVec.ofNat 64 P.terms.length,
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
    -- Inner variable loop `v = 0 .. nv`
    let InvV : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
      fun ⟨v, stV, arV, csV, termE⟩ =>
        v ≤ P.nvars ∧ CaStep st stV ar arV cs csV ∧ csI.Extends csV ∧ stI.Extends stV ∧
        CaElemWf csV termE ∧ caFieldScale csV (caElemFieldIdx termE) = 1 ∧
        ∀ env : Nat → CComplex,
          (∀ k, k < evals.length → caDen cs.toRef (evals.getD k (.rat 0)) = some (env k) ∨
            ∃ tag, evals.getD k (.rat 0) = .special tag) →
          caDen csV.toRef termE = some (CComplex.cMul (CReal.ofRat (ti.coeff : Rat), 0)
            (evalMonomialCAux env 0 (ti.exp.take v))) ∨ ∃ tag, termE = .special tag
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
           trivial, caFieldScale_zero hcsIWf, fun _ _ => Or.inl (by
            simp only [caDen, List.take_zero, evalMonomialCAux]
            congr 1; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind)⟩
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
      wp_unfold
      fbranch heNz heZ
      · have hePos : 0 < ti.exp[v]'(by omega) := by
          cases h : ti.exp[v]'(by omega) with
          | zero => exact absurd (by rw [h]; rfl) heNz
          | succ _ => exact Nat.zero_lt_succ _
        have hZext : (BitVec.zeroExtend 64 (BitVec.ofNat 32 (ti.exp[v]'(by omega)))).toNat =
          ti.exp[v]'(by omega) := by
          simp only
            [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt]
          exact Nat.mod_eq_of_lt (by omega)
        have hZextNe : BitVec.zeroExtend 64 (BitVec.ofNat 32 (ti.exp[v]'(by omega))) ≠ 0#64 :=
          fun h0 => by
          have := congrArg BitVec.toNat h0
          rw [hZext, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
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
        have hwfVv :=
          caElemWf_mono_ctx hStepV.2.2.2.2.1
            (hwfVals _ (List.getElem_mem (l := evals) (n := v) (by omega)))
        have hscVv : caFieldScale csV (caElemFieldIdx (evals[v]'(by omega))) = 1 := by
          rw [caFieldScale_elem_mono hcsWf hStepV.2.2.2.2.1
            (hwfVals _ (List.getElem_mem (l := evals) (n := v) (by omega)))]
          exact hscVals _ (List.getElem_mem (l := evals) (n := v) (by omega))
        refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stV, arV, csV, evals[v]'(by omega), _, hStepV.1, hStepV.2.2.1, hwfVv, hPowPre,
          fun rcP stP arP csP vpE mP hrcP hStepP => ?_⟩
        dsimp only; refine ⟨fun h1P hwfVp hscVp hDenVp hSpVp hmP => ?_, fun h0P hmP => ?_⟩
        · subst h1P; fbranch hbadP _hokP; · exact absurd hbadP (by decide)
          have hStep0P := CaStep.trans hStepV hStepP
          have hmP1 :
            (CaCtxFullAt L ctx stP arP csP ⋆ CaFullAt stP acc accE ⋆ CaFullAt stP term termE ⋆
              CaFullAt stP vp vpE ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt stP valsPtr evals ⋆
              (fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR)) mP := by
            have h1 :=
              sep_mono (P' := CaFullAt stP acc accE) (fun _ h => CaFullAt.mono hStepP.2.1 h)
                (by framecalc using hmP : (CaFullAt stV acc accE ⋆ _) mP)
            have h2 :=
              sep_mono (P' := CaFullAt stP term termE) (fun _ h => CaFullAt.mono hStepP.2.1 h)
                (by framecalc using h1 : (CaFullAt stV term termE ⋆ _) mP)
            have h3 :=
              sep_mono (P' := CaFullArrayAt stP valsPtr evals)
                (fun _ h => CaFullArrayAt.mono hStepP.2.1 h)
                  (by framecalc using h2 : (CaFullArrayAt stV valsPtr evals ⋆ _) mP)
            have h4 := sep_mono (P' := fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR)
              (fun _ ⟨hS, hR0⟩ => ⟨mpolySrcReads_mono hStepP.2.1 hStepP.2.2.2.2.1 hS, hR0⟩)
              (by framecalc using h3 :
                ((fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR) ⋆ _) mP)
            framecalc using h4
          have hMulPre : (CaCtxFullAt L ctx stP arP csP ⋆
              CaBinPre L stP csP term term vp termE vpE
                (CaFullAt stP acc accE ⋆ CaFullAt stP vp vpE ⋆ CaFullSlot resPtr ⋆
                 CaFullArrayAt stP valsPtr evals ⋆
                   (fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR))) mP := by
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hmP1 :
                (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP term termE ⋆ _)) mP)
            exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
              caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP)
                (by framecalc using hB)
                (fun mR hR => caFullAt_to_caReads (R := CaFullAt stP acc accE ⋆ CaFullSlot resPtr ⋆
                  CaFullArrayAt stP valsPtr evals ⋆
                    (fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR)) (by framecalc using hR))⟩
          have hscTP : caFieldScale csP (caElemFieldIdx termE) = 1 := by
            rw [caFieldScale_elem_mono hcsVWf hStepP.2.2.2.2.1 hwfT]; exact hscT
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stP, arP, csP, termE, vpE, _, hStep0P.1, hStep0P.2.2.1,
            caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfT, hwfVp, hMulPre,
            fun rcM stM arM csM termM mM hrcM hStepM => ?_⟩
          dsimp only; refine ⟨fun h1M hwfTM hscTM hDenTM hSpTM hmM => ?_, fun h0M hmM => ?_⟩
          · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
            have hStepPM := CaStep.trans hStepP hStepM
            have hmM1 : (MemV (v + 1, stM, arM, csM, termM) ⋆ emp) mM := by
              have h1 :=
                sep_mono (P' := CaFullSlot vp) (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using hmM : (CaFullAt stP vp vpE ⋆ _) mM)
              have h2 :=
                sep_mono (P' := CaFullAt stM acc accE) (fun _ h => CaFullAt.mono hStepM.2.1 h)
                  (by framecalc using h1 : (CaFullAt stP acc accE ⋆ _) mM)
              have h3 :=
                sep_mono (P' := CaFullArrayAt stM valsPtr evals)
                  (fun _ h => CaFullArrayAt.mono hStepM.2.1 h)
                    (by framecalc using h2 : (CaFullArrayAt stP valsPtr evals ⋆ _) mM)
              have h4 := sep_mono (P' := fun mR => MpolySrcReads L stM csM mR pPtr P ∧ R mR)
                (fun _ ⟨hS, hR0⟩ => ⟨mpolySrcReads_mono hStepM.2.1 hStepM.2.2.2.2.1 hS, hR0⟩)
                (by framecalc using h3 :
                  ((fun mR => MpolySrcReads L stP csP mR pPtr P ∧ R mR) ⋆ _) mM)
              dsimp only [MemV]; framecalc using h4
            refine hJskip mM ⟨stM, arM, csM, termM,
              ⟨by omega, CaStep.trans hStepV hStepPM,
                CaCtxState.Extends.trans hcsIV hStepPM.2.2.2.2.1,
               PoolState.Extends.trans hstIV hStepPM.2.1, hwfTM, hscTM hscTP (hscVp hscVv),
                 fun env hEnv => ?_⟩, hmM1⟩
            rcases hDenT env hEnv with hTSome | hTSp
            · have hV0 := hEnv v (by omega)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                at hV0
              rcases hV0 with hVSome | hVSp
              · left
                have hVpSome := hDenVp hscVv (env v) (caDen_mono_ctx hcsWf hStepV.2.2.2.2.1 hVSome)
                rw [hZext] at hVpSome
                have hRes := (hDenTM (caFieldCompatible_of_scale_one hscTP (hscVp hscVv))).1 _ _
                  (caDen_mono_ctx hcsVWf hStepP.2.2.2.2.1 hTSome) hVpSome
                rw [hRes, evalMonomialCAux_split env 0 ti.exp v (by omega), Nat.zero_add]
                congr 1; apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
              · exact Or.inr (hSpTM (Or.inr (hSpVp hZextNe hVSp)))
            · exact Or.inr (hSpTM (Or.inl hTSp))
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
        rcases hDenT env hEnv with hTSome | hTSp
        · left; rw [hTSome, evalMonomialCAux_split env 0 ti.exp v (by omega), he0]
          congr 1; simp only [caComplexPow]
          apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
        · exact Or.inr hTSp
    · -- Inner loop done (`v = P.nvars`): `ca_add(ctx, acc, acc, term)`
      have hvEq : v = P.nvars := by rw [hvNat, hnvNat] at hvGe; omega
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
      dsimp only; refine ⟨fun h1A hwfA1 hscA1 hDenA1 hSpA1 hmA => ?_, fun h0A hmA => ?_⟩
      · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
        wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        have h1 := sep_mono (P' := CaFullSlot term) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hmA : (CaFullAt stV term termE ⋆ _) mA)
        have h2 :=
          sep_mono (P' := CaFullArrayAt stA valsPtr evals)
            (fun _ h => CaFullArrayAt.mono hStepA.2.1 h)
          (by framecalc using h1 : (CaFullArrayAt stV valsPtr evals ⋆ _) mA)
        have h3 := sep_mono (P' := fun mR => MpolySrcReads L stA csA mR pPtr P ∧ R mR)
          (fun _ ⟨hS, hR0⟩ => ⟨mpolySrcReads_mono hStepA.2.1 hStepA.2.2.2.2.1 hS, hR0⟩)
          (by framecalc using h2 : ((fun mR => MpolySrcReads L stV csV mR pPtr P ∧ R mR) ⋆ _) mA)
        refine ihI (i + 1, stA, arA, csA, acc1) mA (by omega)
          ⟨by omega, CaStep.trans hStepV hStepA, hwfA1, hscA1 hscAccV hscT, fun env hEnv => ?_⟩
          (by dsimp only [MemI]; framecalc using h3)
        rcases hDenAcc env hEnv with hASome | hASp
        · rcases hDenT env hEnv with hTSome | hTSp
          · left; rw [hTakeAll] at hTSome
            rw [hDenA1 (caFieldCompatible_of_scale_one hscAccV hscT) _ _
              (caDen_mono_ctx hcsIWf hcsIV hASome) hTSome trivial,
              List.take_succ_eq_append_getElem hiLtLen, List.foldl_append, List.foldl_cons,
                List.foldl_nil]
          · exact Or.inr (hSpA1 (Or.inr hTSp))
        · exact Or.inr (hSpA1 (Or.inl hASp))
      · subst h0A; fbranch _hokA hbadA
        · wp_unfold
          have hB := caEvalMpoly_mono_fail (L := L) (pPtr := pPtr) (P := P) (R := R) (m := mA)
            hStepA.2.1 hStepA.2.2.2.2.1 (by framecalc using hmA)
          exact hFail stA arA csA _ mA (CaStep.trans hStepV hStepA) (by framecalc using hB)
        · exact absurd rfl hbadA
  · -- Outer loop done (`i = P.terms.length`): `ca_copy_struct(ctx, res, acc)`
    have hiEq : i = P.terms.length := by rw [hiNat, hlenNat] at hiGe; omega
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
