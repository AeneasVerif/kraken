/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.FloatModelLattice

/-!
# FloatModelConnections: Join Characterization, 4-Way Normal Collapse, Complete Pinning Matrix & 1-Hop Transfers

Machine-verified, zero-external-dependency connection theorems completing the 8-model float
lattice (`FloatModelLattice`):

1. **Exact Join Characterization (`NondetMaybeFlushFloat = NondetFloat ⊔ NondetFlushFloat`):**
   - `Rounds`, `SqrtRounds`, and `realize` exact join (`↔`).
   - Unconditional single-side join (`MaybeFlush ↔ Float ∧ Flush`) on `ofRat`, `ofInt`, `neg`,
     `abs`, `copysign`, `compare`, `cmpPred`, `minMax`, `minMaxNum`, `minMaxSSE`, `toIntBy`,
     `toInt`, `toIntTrunc`, `toIntOpt`.
   - Non-subnormal-input exact join on `add`, `sub`, `mul`, `nmul`, `div`, `fma`, `sqrt`, `convert`.
   - Sharp mixed-MXCSR (`DAZ = 0, FTZ = 1`) strict separation counterexample (`add`, `sub`, `fma`)
     parametric over every IEEE `Format`: `Float ∧ Flush ⊄ MaybeFlush` on subnormal inputs.
2. **Full 4-Way Normal-Range Collapse (`↔`) Across ALL FOUR Rounded Models**
   (`NondetFloat ↔ NondetNormalFloat ↔ NondetMaybeFlushFloat ↔ NondetFlushFloat`):
   - `Rounds`, `SqrtRounds`, `realize` (`IdealNormal`) and all 22 operations (both general
     `IdealNormal` form covering `NaN`/`±∞` and finite `toNormalRat?` form).
3. **Complete Exact-Pinning `↔` Matrix** (completing Section 8 of `FloatModelLattice`):
   - Exact `NondetFlushFloat.Rounds` uniqueness characterization (`NormalRep f q ∧ q = y ∨
     y = 0 ∧ q.abs ≤ afterTinyBound f`) plus sharp `y = 0` flush-separation counterexample.
   - `NondetExactNormalFloat ↔ NondetFlushFloat` (base & `havoc`, pinning `toNormalRat?`) across
     `ofRat`, `ofInt`, `add`, `sub`, `mul`, `nmul`, `div`, `fma`, `sqrt`, `convert`, `toInt`,
     `toIntTrunc`.
   - `ExactNormalFloat ↔ NondetMaybeFlushFloat` (Option-level, unconditional) and
     `ExactNormalFloat ↔ NondetFlushFloat` (Option-level) across `ofRat`, `ofInt`, `add`, `sub`,
     `mul`, `nmul`, `div`, `fma`, `sqrt`, `convert`, `toInt`, `toIntTrunc`.
4. **Direct 1-Hop Transfer Rules** (`ExactFloat → NondetFloat` and
   `ExactNormalFloat → {NondetNormalFloat, NondetMaybeFlushFloat, NondetFlushFloat}`), both
   partial (`exactPartialToBitsWP` / `exactNormalPartialToBitsWP`) and `havoc` (`exactToBitsWP` /
   `exactNormalToBitsWP`), across all shared operations.
5. **Direct Transitive Diamond Shortcuts** (`NondetNormalFloat → NondetFloat` and
   `NondetNormalFloat → NondetFlushFloat`) across `Rounds`, `SqrtRounds`, `realize`, all 22
   operations, plus `convertWith`.
-/

@[expose] public section

namespace FloatModelConnections

open Float.Model
open NondetFloatCore (Bits Val Ideal WP havoc Representable NormalRep BracketsOn SignOk
  emin emax minNormal maxFinite afterTinyBound ratTrunc IntRnd InRange CmpPred qnan)
open NondetExactBridge
open FloatModelLattice

/-- Exact-result normality condition on an `Ideal`: `NaN`, `±∞`, `0`, or `≥ minNormal f`
(and `x = 0 ∨ minNormal f * minNormal f ≤ x` for `sqrt`). -/
def IdealNormal (f : Format) : Ideal → Prop
  | .nan => True
  | .inf _ => True
  | .fin q _ => q = 0 ∨ minNormal f ≤ q.abs
  | .sqrt x => x = 0 ∨ minNormal f * minNormal f ≤ x

end FloatModelConnections

end

public section

namespace FloatModelConnections

open Float.Model
open NondetFloatCore (Bits Val Ideal WP havoc Representable NormalRep BracketsOn SignOk
  emin emax minNormal maxFinite afterTinyBound ratTrunc IntRnd InRange CmpPred qnan)
open NondetExactBridge
open FloatModelLattice

/-! ## Section 0: Shared Internal Helpers & Local Macros -/

private theorem not_subnormal_of_val_zero {f : Format} {r : Bits f} {s : Bool}
    (hv : r.val = .fin s 0) : r.isSubnormal = false := by
  cases hs : r.isSubnormal
  · rfl
  · obtain ⟨q, hqv, hpos, _, _⟩ := bits_subnormal_val_bounds hs
    rw [hv, Val.fin.injEq] at hqv; rw [← hqv.2] at hpos; simp at hpos

private theorem normVal?_of_val_zero {f : Format} {r : Bits f} {s : Bool}
    (hv : r.val = .fin s 0) : r.normVal? = some (.fin s 0) := by
  rw [bits_normVal?_of_not_subnormal (not_subnormal_of_val_zero hv), hv]

private theorem flushVal_eq_val_flush_true' {f : Format} (a : Bits f) :
    NondetFlushFloat.flushVal a = (a.flush true).val := (bits_val_flush_true a).symm

private theorem flushVal_of_not_subnormal' {f : Format} {a : Bits f} (h : a.isSubnormal = false) :
    NondetFlushFloat.flushVal a = a.val := by
  rw [flushVal_eq_val_flush_true', bits_flush_of_not_subnormal h]

private theorem inVal_of_not_subnormal {f : Format} {a : Bits f} (h : a.isSubnormal = false)
    {v : Val} : NondetNormalFloat.InVal a v ↔ v = a.val := by
  unfold NondetNormalFloat.InVal; rw [bits_normVal?_of_not_subnormal h]

private theorem val_of_norm' {f : Format} {a : Bits f} {q : Rat}
    (h : a.toNormalRat? = some q) : a.val = .fin a.sign q :=
  bits_toRat?_eq_some_iff.mp (bits_toNormalRat?_eq_some_imp_toRat? h)

private theorem flushVal_of_norm {f : Format} {a : Bits f} {q : Rat}
    (h : a.toNormalRat? = some q) : NondetFlushFloat.flushVal a = .fin a.sign q := by
  rw [flushVal_of_not_subnormal' (bits_isSubnormal_false_of_toNormalRat? h), val_of_norm' h]

private theorem bracketsOn_exact' {g below above : Rat → Prop} {q rv : Rat}
    (h : BracketsOn g below above rv) (hg : g q) (hb : below q) (ha : above q) : rv = q := by
  have ⟨h1, h2⟩ := h q hg; grind [h1 hb, h2 ha]

private theorem val_mul_fin_fin' (s t : Bool) (x y : Rat) :
    (Val.fin s x).mul (Val.fin t y) = .fin (s ^^ t) (x * y) := rfl

private theorem val_add_fin_fin' (s t : Bool) (x y : Rat) :
    (Val.fin s x).add (Val.fin t y) = .fin (x + y) (if s = t then some s else none) := rfl

private theorem val_div_fin_fin' {s t : Bool} {x y : Rat} (hy : y ≠ 0) :
    (Val.fin s x).div (Val.fin t y) = .fin (s ^^ t) (x / y) := by simp [Val.div, hy]

private theorem not_qnan_toNormalRat?' (f : Format) (y : Rat) :
    ¬ qnan (f := f) (fun r => r.toNormalRat? = some y) := fun h => by
  obtain ⟨r, hr⟩ := exists_qnan f
  simp [Bits.isQNaN, bits_isNaN_false_of_toNormalRat? (h r hr)] at hr

private theorem minNormalBits_neg (f : Format) (s : Bool) :
    (minNormalBits f s).neg = minNormalBits f (!s) := by
  apply bits_ext_fields
  · rw [(bits_neg_fields _).1]; unfold minNormalBits; rw [(packBits_fields f s _ _).1, (packBits_fields f (!s) _ _).1]
  · rw [(bits_neg_fields _).2.1]; unfold minNormalBits; rw [(packBits_fields f s _ _).2.1, (packBits_fields f (!s) _ _).2.1]
  · rw [(bits_neg_fields _).2.2]; unfold minNormalBits; rw [(packBits_fields f s _ _).2.2, (packBits_fields f (!s) _ _).2.2]

private theorem representable_neg_maxSubnormal (f : Format) :
    Representable f (-maxSubnormal f) := by
  have h1 : 1 ≤ 2 ^ f.mantissaBitsWithoutImplicit := Nat.one_le_two_pow
  have hlt_e : 0 < 2 ^ f.exponentBits - 1 := by have := two_pow_expBits f; have := bias_pos f; omega
  have hpk := packBits_ofNat_toRat? f true (e := 0) (m := 2 ^ f.mantissaBitsWithoutImplicit - 1) hlt_e (by omega)
  have heq : ((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Rat) * (2 : Rat) ^ f.minExponent = maxSubnormal f := by
    have : ((2 ^ f.mantissaBitsWithoutImplicit - 1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel h1]
    have : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ f.minExponent = minNormal f := by
      rw [rat_pow2_mul, show (f.mantissaBitsWithoutImplicit : Int) + f.minExponent = emin f by rw [minExponent_eq]; omega]; rfl
    have : ((1 : Nat) : Rat) = 1 := rfl
    unfold maxSubnormal; grind
  simp only [↓reduceIte, heq] at hpk; exact ⟨_, hpk⟩

private theorem int_zero_or_ge_minNormal (f : Format) (n : Int) :
    (n : Rat) = 0 ∨ minNormal f ≤ (n : Rat).abs := by
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn])
  · right; have := minNormal_le_one f
    have h1 : (1 : Rat) ≤ (n : Rat).abs := by
      have hcast : ((n.natAbs : Nat) : Rat) = (n : Rat).abs := by
        cases n with
        | ofNat k => simp [Rat.intCast_natCast, Rat.abs_of_nonneg Rat.natCast_nonneg]
        | negSucc k =>
          have hv : ((Int.negSucc k : Int) : Rat) = -((k + 1 : Nat) : Rat) := by
            rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]; rfl
          rw [hv, Rat.abs_neg, Rat.abs_of_nonneg Rat.natCast_nonneg]; rfl
      rw [← hcast]; exact Rat.natCast_le_natCast.mpr (show 1 ≤ n.natAbs by omega)
    grind

private theorem four_chain {A B C D : Prop} (hnm : B ↔ C) (hmf : A ↔ C) (hmfl : C ↔ D) :
    (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ D) := ⟨hmf.trans hnm.symm, hnm, hmfl⟩

private theorem four_of_eqv {A B C D E F G : Prop} (h : (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ D))
    (hB : E ↔ B) (hC : F ↔ C) (hD : G ↔ D) : (A ↔ E) ∧ (E ↔ F) ∧ (F ↔ G) :=
  ⟨h.1.trans hB.symm, hB.trans (h.2.1.trans hC.symm), hC.trans (h.2.2.trans hD.symm)⟩

private theorem forall_four_chain {α : Type} {P Q R S : α → Prop}
    (h : ∀ x, (P x ↔ Q x) ∧ (Q x ↔ R x) ∧ (R x ↔ S x)) {T : α → Prop} :
    ((∀ x, P x → T x) ↔ (∀ x, Q x → T x)) ∧
    ((∀ x, Q x → T x) ↔ (∀ x, R x → T x)) ∧
    ((∀ x, R x → T x) ↔ (∀ x, S x → T x)) :=
  ⟨⟨fun f x hx => f x ((h x).1.mpr hx), fun f x hx => f x ((h x).1.mp hx)⟩,
   ⟨fun f x hx => f x ((h x).2.1.mpr hx), fun f x hx => f x ((h x).2.1.mp hx)⟩,
   ⟨fun f x hx => f x ((h x).2.2.mpr hx), fun f x hx => f x ((h x).2.2.mp hx)⟩⟩

/-- Local shorthand expanding `mf_join op args*` to
`NondetMaybeFlushFloat.op args* ↔ NondetFloat.op args* ∧ NondetFlushFloat.op args*`. -/
local macro "mf_join" op:ident args:term:max* : term => do
  let m := Lean.mkIdent (`NondetMaybeFlushFloat ++ op.getId)
  let f := Lean.mkIdent (`NondetFloat ++ op.getId)
  let l := Lean.mkIdent (`NondetFlushFloat ++ op.getId)
  `($m $args* ↔ $f $args* ∧ $l $args*)

/-- Local shorthand expanding `four_way op args*` to the 3-link equivalence chain across
`NondetFloat`, `NondetNormalFloat`, `NondetMaybeFlushFloat`, and `NondetFlushFloat`. -/
local macro "four_way" op:ident args:term:max* : term => do
  let f := Lean.mkIdent (`NondetFloat ++ op.getId)
  let n := Lean.mkIdent (`NondetNormalFloat ++ op.getId)
  let m := Lean.mkIdent (`NondetMaybeFlushFloat ++ op.getId)
  let l := Lean.mkIdent (`NondetFlushFloat ++ op.getId)
  `(($f $args* ↔ $n $args*) ∧ ($n $args* ↔ $m $args*) ∧ ($m $args* ↔ $l $args*))

/-! ## Section 1: Exact Join Characterization (`NondetMaybeFlushFloat = NondetFloat ⊔ NondetFlushFloat`) -/

/-- Exact join characterization of `NondetMaybeFlushFloat.Rounds` as the disjunction of
`NondetFloat.Rounds` and `NondetFlushFloat.Rounds`. -/
theorem maybeFlush_rounds_iff_float_or_flush (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    NondetMaybeFlushFloat.Rounds f q zs r ↔
      NondetFloat.Rounds f q zs r ∨ NondetFlushFloat.Rounds f q zs r := by
  refine ⟨fun hr => ?_, fun h => h.elim float_rounds_imp_maybeFlush flush_rounds_imp_maybeFlush⟩
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal at hr
  cases hv : r.val with
  | nan => rw [hv] at hr; exact hr.elim
  | inf _ => rw [hv] at hr; left; unfold NondetFloat.Rounds NondetFloat.RoundsVal; rw [hv]; exact hr
  | fin _ _ =>
    rw [hv] at hr; rcases hr.2 with hbr | ⟨rfl, hlt⟩
    · left; unfold NondetFloat.Rounds NondetFloat.RoundsVal; rw [hv]; exact ⟨hr.1, hbr⟩
    · right; unfold NondetFlushFloat.Rounds; rw [normVal?_of_val_zero hv]; exact ⟨hr.1, Or.inr ⟨rfl, hlt⟩⟩

/-- Exact join characterization of `NondetMaybeFlushFloat.SqrtRounds` as the disjunction of
`NondetFloat.SqrtRounds` and `NondetFlushFloat.SqrtRounds`. -/
theorem maybeFlush_sqrtRounds_iff_float_or_flush (f : Format) (x : Rat) (r : Bits f) :
    NondetMaybeFlushFloat.SqrtRounds f x r ↔
      NondetFloat.SqrtRounds f x r ∨ NondetFlushFloat.SqrtRounds f x r := by
  refine ⟨fun ⟨rv, hv, hbr⟩ => ?_,
    fun h => h.elim float_sqrtRounds_imp_maybeFlush flush_sqrtRounds_imp_maybeFlush⟩
  rcases hbr with hbr | ⟨rfl, hlt⟩
  · exact Or.inl ⟨rv, hv, hbr⟩
  · right; unfold NondetFlushFloat.SqrtRounds; rw [normVal?_of_val_zero hv]; exact Or.inr ⟨rfl, hlt⟩

/-- Exact join characterization of `realize`: `MaybeFlush.realize = Float.realize ∧ Flush.realize`. -/
theorem maybeFlush_realize_iff_float_and_flush (f : Format) (ideal : Ideal) (Q : Bits f → Prop) :
    mf_join realize f ideal Q := by
  refine ⟨fun h => ⟨maybeFlush_realize_imp_float h, maybeFlush_realize_imp_flush h⟩, fun ⟨hf, hfl⟩ => ?_⟩
  cases ideal with
  | nan | inf _ => exact hf
  | fin q zs => exact fun r hr => ((maybeFlush_rounds_iff_float_or_flush f q zs r).mp hr).elim (hf r) (hfl r)
  | sqrt x => exact fun r hr => ((maybeFlush_sqrtRounds_iff_float_or_flush f x r).mp hr).elim (hf r) (hfl r)

/-! ### Unconditional Single-Side Join (`MaybeFlush ↔ Float ∧ Flush`) -/

theorem maybeFlush_ofRat_iff_float_and_flush {f : Format} (q : Rat) (Q : Bits f → Prop) :
    NondetMaybeFlushFloat.ofRat (f := f) q Q ↔
      NondetFloat.ofRat (f := f) q Q ∧ NondetFlushFloat.ofRat (f := f) q Q :=
  maybeFlush_realize_iff_float_and_flush f (.fin q (some false)) Q

theorem maybeFlush_ofInt_iff_float_and_flush {f : Format} (n : Int) (Q : Bits f → Prop) :
    NondetMaybeFlushFloat.ofInt (f := f) n Q ↔
      NondetFloat.ofInt (f := f) n Q ∧ NondetFlushFloat.ofInt (f := f) n Q :=
  maybeFlush_ofRat_iff_float_and_flush n Q

theorem maybeFlush_neg_iff_float_and_flush {f : Format} (a : Bits f) (Q : Bits f → Prop) :
    mf_join neg a Q := ⟨fun h => ⟨h, h⟩, And.left⟩

theorem maybeFlush_abs_iff_float_and_flush {f : Format} (a : Bits f) (Q : Bits f → Prop) :
    mf_join abs a Q := ⟨fun h => ⟨h, h⟩, And.left⟩

theorem maybeFlush_copysign_iff_float_and_flush {f : Format} (x y : Bits f) (Q : Bits f → Prop) :
    mf_join copysign x y Q := ⟨fun h => ⟨h, h⟩, And.left⟩

theorem maybeFlush_compare_iff_float_and_flush {f : Format} (a b : Bits f)
    (Q : Option Ordering → Prop) : mf_join compare a b Q := by
  refine ⟨fun h => ⟨maybeFlush_imp_float_compare a b Q h, maybeFlush_imp_flush_compare a b Q h⟩,
    fun ⟨hf, hfl⟩ d => ?_⟩
  cases d
  · simpa [bits_flush_false, NondetFloat.compare] using hf
  · unfold NondetFlushFloat.compare at hfl; simpa [flushVal_eq_val_flush_true'] using hfl

theorem maybeFlush_cmpPred_iff_float_and_flush {f : Format} (p : CmpPred) (a b : Bits f)
    (Q : Bool → Prop) : mf_join cmpPred p a b Q := maybeFlush_compare_iff_float_and_flush a b _

theorem maybeFlush_minMax_iff_float_and_flush {f : Format} (max : Bool) (key : Bits f → Bits f)
    (a b : Bits f) (Q : Bits f → Prop) : mf_join minMax max key a b Q := by
  refine ⟨fun h => ⟨maybeFlush_imp_float_minMax max key a b Q h, maybeFlush_imp_flush_minMax max key a b Q h⟩,
    fun ⟨hf, hfl⟩ d => ?_⟩
  cases d
  · unfold NondetFloat.minMax NondetFloat.compare at hf; simpa [bits_flush_false] using hf
  · exact hfl

theorem maybeFlush_minMaxNum_iff_float_and_flush {f : Format} (max : Bool) (key : Bits f → Bits f)
    (a b : Bits f) (Q : Bits f → Prop) : mf_join minMaxNum max key a b Q := by
  refine ⟨fun h => ⟨maybeFlush_imp_float_minMaxNum max key a b Q h, maybeFlush_imp_flush_minMaxNum max key a b Q h⟩,
    fun ⟨hf, hfl⟩ d => ?_⟩
  cases d
  · unfold NondetFloat.minMaxNum NondetFloat.compare at hf; simpa [bits_flush_false] using hf
  · exact hfl

theorem maybeFlush_minMaxSSE_iff_float_and_flush {f : Format} (max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) : mf_join minMaxSSE max a b Q := by
  refine ⟨fun h => ⟨maybeFlush_imp_float_minMaxSSE max a b Q h, maybeFlush_imp_flush_minMaxSSE max a b Q h⟩,
    fun ⟨hf, hfl⟩ d => ?_⟩
  cases d
  · unfold NondetFloat.minMaxSSE NondetFloat.compare at hf; simpa [bits_flush_false] using hf
  · unfold NondetFlushFloat.minMaxSSE NondetFlushFloat.daz2 NondetFloatCore.minMaxSSECore NondetFlushFloat.compare at hfl
    rwa [flushVal_of_not_subnormal' (bits_isSubnormal_flush_true a),
         flushVal_of_not_subnormal' (bits_isSubnormal_flush_true b)] at hfl

theorem maybeFlush_toIntBy_iff_float_and_flush {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat)
    (a : Bits f) (Q : BitVec w → Prop) : mf_join toIntBy rnd signed w a Q := by
  refine ⟨fun h => ⟨maybeFlush_imp_float_toIntBy rnd signed w a Q h, maybeFlush_imp_flush_toIntBy rnd signed w a Q h⟩,
    fun ⟨hf, hfl⟩ d => ?_⟩
  cases d
  · rw [bits_flush_false]; exact hf
  · unfold Bits.toRat?; unfold NondetFlushFloat.toIntBy at hfl; rw [flushVal_eq_val_flush_true'] at hfl
    cases hv : (a.flush true).val <;> rw [hv] at hfl <;> exact hfl

theorem maybeFlush_toInt_iff_float_and_flush {f : Format} (signed : Bool) (w : Nat) (a : Bits f)
    (Q : BitVec w → Prop) : mf_join toInt signed w a Q :=
  maybeFlush_toIntBy_iff_float_and_flush .dyn signed w a Q

theorem maybeFlush_toIntTrunc_iff_float_and_flush {f : Format} (signed : Bool) (w : Nat)
    (a : Bits f) (Q : BitVec w → Prop) : mf_join toIntTrunc signed w a Q :=
  maybeFlush_toIntBy_iff_float_and_flush .trunc signed w a Q

theorem maybeFlush_toIntOpt_iff_float_and_flush {f : Format} (lo hi : Int) (a : Bits f)
    (Q : Option Int → Prop) : mf_join toIntOpt lo hi a Q :=
  ⟨fun h => ⟨maybeFlush_imp_float_toIntOpt lo hi a Q h, maybeFlush_imp_flush_toIntOpt lo hi a Q h⟩,
   fun ⟨_, hfl⟩ => (toIntOpt_maybeFlush_iff_flush lo hi a Q).mpr hfl⟩

/-! ### Non-Subnormal-Input Exact Join (`MaybeFlush ↔ Float ∧ Flush`) -/

private theorem maybeFlush_const_join {f : Format} {id : Ideal} {g : Bool → Ideal} {id' : Ideal}
    (hg : ∀ d, g d = id) (hfl : id' = id) (Q : Bits f → Prop) :
    (∀ d, NondetMaybeFlushFloat.realize f (g d) Q) ↔
      NondetFloat.realize f id Q ∧ NondetFlushFloat.realize f id' Q := by
  rw [hfl]; simp only [hg, forall_const]; exact maybeFlush_realize_iff_float_and_flush f id Q

private theorem maybeFlush_binop_join {f : Format} (op : Val → Val → Ideal) {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) :
    (∀ d, NondetMaybeFlushFloat.realize f (op (a.flush d).val (b.flush d).val) Q) ↔
      NondetFloat.realize f (op a.val b.val) Q ∧
      NondetFlushFloat.realize f (op (NondetFlushFloat.flushVal a) (NondetFlushFloat.flushVal b)) Q :=
  maybeFlush_const_join (fun _ => by rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb])
    (by rw [flushVal_of_not_subnormal' ha, flushVal_of_not_subnormal' hb]) Q

theorem maybeFlush_sqrt_iff_float_and_flush {f : Format} {a : Bits f} (ha : a.isSubnormal = false)
    (Q : Bits f → Prop) : mf_join sqrt a Q :=
  maybeFlush_const_join (fun _ => by rw [bits_flush_of_not_subnormal ha])
    (by rw [flushVal_of_not_subnormal' ha]) Q

section JoinBinOps
variable {f : Format} {a b : Bits f} (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop)
include ha hb

theorem maybeFlush_add_iff_float_and_flush : mf_join add a b Q := maybeFlush_binop_join Val.add ha hb Q
theorem maybeFlush_sub_iff_float_and_flush : mf_join sub a b Q := maybeFlush_add_iff_float_and_flush ha (by rwa [bits_neg_isSubnormal]) Q
theorem maybeFlush_mul_iff_float_and_flush : mf_join mul a b Q := maybeFlush_binop_join (fun x y => x.mul y) ha hb Q
theorem maybeFlush_nmul_iff_float_and_flush : mf_join nmul a b Q := maybeFlush_mul_iff_float_and_flush (by rwa [bits_neg_isSubnormal]) hb Q
theorem maybeFlush_div_iff_float_and_flush : mf_join div a b Q := maybeFlush_binop_join (fun x y => x.div y) ha hb Q
end JoinBinOps

theorem maybeFlush_fma_iff_float_and_flush {f : Format} {x y z : Bits f}
    (hx : x.isSubnormal = false) (hy : y.isSubnormal = false) (hz : z.isSubnormal = false)
    (Q : Bits f → Prop) : mf_join fma x y z Q :=
  maybeFlush_const_join
    (fun _ => by rw [bits_flush_of_not_subnormal hx, bits_flush_of_not_subnormal hy, bits_flush_of_not_subnormal hz])
    (by rw [flushVal_of_not_subnormal' hx, flushVal_of_not_subnormal' hy, flushVal_of_not_subnormal' hz]) Q

theorem maybeFlush_convert_iff_float_and_flush {src dst : Format} {a : Bits src}
    (ha : a.isSubnormal = false) (Q : Bits dst → Prop) : mf_join convert a Q := by
  have hfl : NondetFlushFloat.convert a Q = NondetFlushFloat.realize dst a.val Q := by
    unfold NondetFlushFloat.convert NondetFlushFloat.convertWith
    simp only [↓reduceIte, flushVal_of_not_subnormal' ha]; cases a.val <;> rfl
  rw [hfl]; exact maybeFlush_const_join (fun _ => by rw [bits_flush_of_not_subnormal ha]) rfl Q

/-! ### Sharp Mixed-MXCSR (`DAZ = 0, FTZ = 1`) Strict Separation Counterexample -/

private theorem mixed_mxcsr_witness (f : Format) :
    NondetFloat.add (sub1 f) (minNormalBits f true) (fun r => r.toRat? ≠ some 0) ∧
    NondetFlushFloat.add (sub1 f) (minNormalBits f true) (fun r => r.toRat? ≠ some 0) ∧
    ¬ NondetMaybeFlushFloat.add (sub1 f) (minNormalBits f true) (fun r => r.toRat? ≠ some 0) := by
  have ha_val : (sub1 f).val = .fin false ((2 : Rat) ^ f.minExponent) := by
    have hs : (sub1 f).sign = false := (packBits_fields f false 0#_ _).1
    have htr := bits_toRat?_eq_some_iff.mp (sub1_toRat? f); rwa [hs] at htr
  have hb_val : (minNormalBits f true).val = .fin true (-minNormal f) := by
    have hs : (minNormalBits f true).sign = true := (packBits_fields f true _ _).1
    have htr := bits_toRat?_eq_some_iff.mp (minNormalBits_toRat? f true); simpa [hs] using htr
  have hsum : (2 : Rat) ^ f.minExponent + (-minNormal f) = -maxSubnormal f := by unfold maxSubnormal; grind
  have hmax_pos : 0 < maxSubnormal f := by have := rat_zpow_pos f.minExponent; have := minSubnormal_le_maxSubnormal f; grind
  have hmax_lt : maxSubnormal f < minNormal f := by have := maxSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f; grind
  refine ⟨?_, ?_, ?_⟩
  · unfold NondetFloat.add; rw [ha_val, hb_val, val_add_fin_fin', hsum]
    intro r hr h0; have htr := float_rounds_exact (representable_neg_maxSubnormal f) hr
    rw [h0, Option.some.injEq] at htr; grind
  · unfold NondetFlushFloat.add
    have hfa : NondetFlushFloat.flushVal (sub1 f) = .fin false 0 := by
      have hs : (sub1 f).sign = false := (packBits_fields f false 0#_ _).1
      unfold NondetFlushFloat.flushVal; rw [(bits_normVal?_eq_none_iff_isSubnormal (sub1 f)).mpr (sub1_isSubnormal f), hs]; rfl
    rw [hfa, flushVal_of_not_subnormal' (bits_isSubnormal_false_of_toNormalRat? (minNormalBits_toNormalRat? f true)), hb_val, val_add_fin_fin']
    intro r hr h0
    have htr := bits_toNormalRat?_eq_some_imp_toRat?
      (normal_rounds_exact (by simpa [Rat.zero_add] using normalRep_minNormal f true)
        (maybeFlush_rounds_imp_normal (flush_rounds_imp_maybeFlush hr)))
    rw [h0, Option.some.injEq] at htr; have := minNormal_pos f; grind
  · intro hmf; have hd := hmf false; simp only [bits_flush_false] at hd
    rw [ha_val, hb_val, val_add_fin_fin', hsum] at hd
    refine hd (Bits.zero f true) ?_ (bits_toRat?_zero f true)
    unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal; rw [bits_val_zero]
    exact ⟨⟨fun _ => rfl, by grind, by grind⟩, Or.inr ⟨rfl, by rw [Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt hmax_pos)]; exact hmax_lt⟩⟩

/-- **Sharp Mixed-MXCSR (`DAZ = 0, FTZ = 1`) Strict Separation (`add`, every IEEE `Format`).** -/
theorem not_float_and_flush_imp_maybeFlush_add (f : Format) :
    ¬ (∀ (a b : Bits f) (Q : Bits f → Prop),
      (NondetFloat.add a b Q ∧ NondetFlushFloat.add a b Q) → NondetMaybeFlushFloat.add a b Q) := fun h =>
  let ⟨h1, h2, h3⟩ := mixed_mxcsr_witness f; h3 (h (sub1 f) (minNormalBits f true) _ ⟨h1, h2⟩)

/-- **Sharp Mixed-MXCSR (`DAZ = 0, FTZ = 1`) Strict Separation (`sub`, every IEEE `Format`).** -/
theorem not_float_and_flush_imp_maybeFlush_sub (f : Format) :
    ¬ (∀ (a b : Bits f) (Q : Bits f → Prop),
      (NondetFloat.sub a b Q ∧ NondetFlushFloat.sub a b Q) → NondetMaybeFlushFloat.sub a b Q) := fun h => by
  obtain ⟨h1, h2, h3⟩ := mixed_mxcsr_witness f
  have hsub := h (sub1 f) (minNormalBits f false) (fun r => r.toRat? ≠ some 0)
  unfold NondetFloat.sub NondetFlushFloat.sub NondetMaybeFlushFloat.sub at hsub
  rw [minNormalBits_neg f false] at hsub; exact h3 (hsub ⟨h1, h2⟩)

/-- **Sharp Mixed-MXCSR (`DAZ = 0, FTZ = 1`) Strict Separation (`fma`, every IEEE `Format`).** -/
theorem not_float_and_flush_imp_maybeFlush_fma (f : Format) :
    ¬ (∀ (x y z : Bits f) (Q : Bits f → Prop),
      (NondetFloat.fma x y z Q ∧ NondetFlushFloat.fma x y z Q) → NondetMaybeFlushFloat.fma x y z Q) := fun h => by
  obtain ⟨h1, h2, h3⟩ := mixed_mxcsr_witness f
  obtain ⟨b1, hb1⟩ := (exactNormal_representable_iff f 1).mp (ExactNormalFloat.one_representable f)
  have h1ns := bits_isSubnormal_false_of_toNormalRat? hb1
  have h1val : b1.val = .fin false 1 := by
    have htr := bits_toNormalRat?_eq_some_imp_toRat? hb1
    have := bits_toRat?_eq_some_iff.mp htr; rwa [bits_sign_of_toRat?_pos htr (by decide)] at this
  have hmul : ∀ d : Bool, (b1.flush d).val.mul ((sub1 f).flush d).val = ((sub1 f).flush d).val := fun d => by
    rw [bits_flush_of_not_subnormal h1ns, h1val]
    have hs : (sub1 f).sign = false := (packBits_fields f false 0#_ _).1
    cases d
    · rw [bits_flush_false]; have hv := bits_toRat?_eq_some_iff.mp (sub1_toRat? f); rw [hs] at hv
      rw [hv, val_mul_fin_fin', Bool.false_xor, Rat.one_mul]
    · have hv : ((sub1 f).flush true).val = .fin false 0 := by
        rw [bits_val_flush_true, (bits_normVal?_eq_none_iff_isSubnormal (sub1 f)).mpr (sub1_isSubnormal f), hs]; rfl
      rw [hv, val_mul_fin_fin', Bool.false_xor, Rat.one_mul]
  have hmf := h b1 (sub1 f) (minNormalBits f true) _ ⟨by
    unfold NondetFloat.fma; have hm := hmul false; simp only [bits_flush_false] at hm; rw [hm]; exact h1, by
    unfold NondetFlushFloat.fma; rw [flushVal_eq_val_flush_true', flushVal_eq_val_flush_true', hmul true, ← flushVal_eq_val_flush_true']; exact h2⟩
  exact h3 fun d => by have hd := hmf d; dsimp only at hd ⊢; rwa [hmul d] at hd

/-! ## Section 2: Full 4-Way Normal-Range Collapse (`↔`) Across ALL FOUR Rounded Models -/

theorem maybeFlush_rounds_imp_float_of_normal {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hq : q = 0 ∨ minNormal f ≤ q.abs) (hr : NondetMaybeFlushFloat.Rounds f q zs r) :
    NondetFloat.Rounds f q zs r := by
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal at hr
  unfold NondetFloat.Rounds NondetFloat.RoundsVal
  cases hv : r.val with
  | nan | inf _ => rw [hv] at hr; exact hr
  | fin _ _ =>
    rw [hv] at hr; refine ⟨hr.1, hr.2.elim id ?_⟩
    rintro ⟨rfl, _⟩; rcases hq with rfl | _
    · exact fun _ _ => ⟨id, id⟩
    · grind

theorem maybeFlush_rounds_imp_flush_of_normal {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hq : q = 0 ∨ minNormal f ≤ q.abs) (hr : NondetMaybeFlushFloat.Rounds f q zs r) :
    NondetFlushFloat.Rounds f q zs r := by
  have hnr := maybeFlush_rounds_imp_normal hr
  unfold NondetNormalFloat.Rounds at hnr; unfold NondetFlushFloat.Rounds
  cases hn : r.normVal? with
  | none => rw [hn] at hnr; rcases hq with rfl | _ <;> cases r.sign <;> simp at hnr <;> grind [Rat.abs]
  | some v =>
    rw [hn] at hnr; cases v with
    | nan | inf _ => exact hnr
    | fin _ _ =>
      refine ⟨hnr.1, ?_⟩; rcases hq with rfl | _
      · exact Or.inr ⟨bracketsOn_exact' hnr.2 (normalRep_zero f) Rat.le_refl Rat.le_refl, by simpa using minNormal_pos f⟩
      · have := afterTinyBound_lt_minNormal f; exact Or.inl ⟨by grind, hnr.2⟩

/-- **4-Way Normal-Range Collapse on `Rounds`.** -/
theorem all_four_rounds_iff_of_normal {f : Format} {q : Rat} {zs : Option Bool}
    (hq : q = 0 ∨ minNormal f ≤ q.abs) (r : Bits f) : four_way Rounds f q zs r :=
  four_chain (normal_rounds_iff_maybeFlush_of_normal hq r)
    ⟨float_rounds_imp_maybeFlush, maybeFlush_rounds_imp_float_of_normal hq⟩
    ⟨maybeFlush_rounds_imp_flush_of_normal hq, flush_rounds_imp_maybeFlush⟩

theorem maybeFlush_sqrtRounds_imp_float_of_normal {f : Format} {x : Rat} {r : Bits f}
    (hx : x = 0 ∨ minNormal f * minNormal f ≤ x) (hr : NondetMaybeFlushFloat.SqrtRounds f x r) :
    NondetFloat.SqrtRounds f x r := by
  obtain ⟨rv, hv, hbr⟩ := hr; refine ⟨rv, hv, hbr.elim id ?_⟩
  rintro ⟨rfl, _⟩; rcases hx with rfl | _
  · intro y _; refine ⟨fun h => h.elim id fun hsq => ?_, And.left⟩
    rcases Rat.le_total (a := 0) (b := y) with hy | hy
    · have := Rat.mul_nonneg hy hy; rcases Rat.mul_eq_zero.mp (by grind : y * y = 0) with rfl | rfl <;> exact Rat.le_refl
    · exact hy
  · grind

theorem maybeFlush_sqrtRounds_imp_flush_of_normal {f : Format} {x : Rat} {r : Bits f}
    (hx : x = 0 ∨ minNormal f * minNormal f ≤ x) (hr : NondetMaybeFlushFloat.SqrtRounds f x r) :
    NondetFlushFloat.SqrtRounds f x r := by
  have hnr := maybeFlush_sqrtRounds_imp_normal hr
  unfold NondetNormalFloat.SqrtRounds at hnr; unfold NondetFlushFloat.SqrtRounds
  cases hn : r.normVal? with
  | none => rw [hn] at hnr; rcases hx with rfl | _ <;> grind
  | some v =>
    rw [hn] at hnr; cases v with
    | fin s _ =>
      cases s with
      | true => exact hnr.elim
      | false =>
        rcases hx with rfl | _
        · exact Or.inr ⟨bracketsOn_exact' hnr (normalRep_zero f) (Or.inl Rat.le_refl) ⟨Rat.le_refl, by rw [Rat.zero_mul]; exact Rat.le_refl⟩,
            Rat.mul_pos (minNormal_pos f) (minNormal_pos f)⟩
        · have hat_lt := afterTinyBound_lt_minNormal f
          have := Rat.mul_lt_mul_of_pos_left hat_lt (afterTinyBound_pos f)
          have := Rat.mul_lt_mul_of_pos_right hat_lt (minNormal_pos f)
          exact Or.inl ⟨by grind, hnr⟩
    | _ => exact hnr.elim

/-- **4-Way Normal-Range Collapse on `SqrtRounds`.** -/
theorem all_four_sqrtRounds_iff_of_normal {f : Format} {x : Rat}
    (hx : x = 0 ∨ minNormal f * minNormal f ≤ x) (r : Bits f) : four_way SqrtRounds f x r :=
  four_chain (normal_sqrtRounds_iff_maybeFlush_of_normal hx r)
    ⟨float_sqrtRounds_imp_maybeFlush, maybeFlush_sqrtRounds_imp_float_of_normal hx⟩
    ⟨maybeFlush_sqrtRounds_imp_flush_of_normal hx, flush_sqrtRounds_imp_maybeFlush⟩

/-- **4-Way Normal-Range Collapse on `realize`.** -/
theorem all_four_realize_iff_of_normal {f : Format} {ideal : Ideal}
    (h : IdealNormal f ideal) (Q : Bits f → Prop) : four_way realize f ideal Q := by
  cases ideal with
  | nan | inf _ => exact ⟨.rfl, .rfl, .rfl⟩
  | fin _ _ => exact forall_four_chain (all_four_rounds_iff_of_normal h)
  | sqrt _ => exact forall_four_chain (all_four_sqrtRounds_iff_of_normal h)

/-! ### 4-Way Op Equivalences (`ofRat`, `ofInt`, Arithmetic, `sqrt`, `convert`, Sign/Cmp/MinMax/Int) -/

theorem all_four_ofRat_iff {f : Format} {q : Rat} (hq : q = 0 ∨ minNormal f ≤ q.abs)
    (Q : Bits f → Prop) :
    (NondetFloat.ofRat (f := f) q Q ↔ NondetNormalFloat.ofRat (f := f) q Q) ∧
    (NondetNormalFloat.ofRat (f := f) q Q ↔ NondetMaybeFlushFloat.ofRat (f := f) q Q) ∧
    (NondetMaybeFlushFloat.ofRat (f := f) q Q ↔ NondetFlushFloat.ofRat (f := f) q Q) :=
  all_four_realize_iff_of_normal (ideal := .fin q (some false)) hq Q

/-- Unconditional 4-way collapse of `ofInt` across ALL 4 rounded models (for every `n : Int` and `Q`). -/
theorem all_four_ofInt_iff {f : Format} (n : Int) (Q : Bits f → Prop) :
    (NondetFloat.ofInt (f := f) n Q ↔ NondetNormalFloat.ofInt (f := f) n Q) ∧
    (NondetNormalFloat.ofInt (f := f) n Q ↔ NondetMaybeFlushFloat.ofInt (f := f) n Q) ∧
    (NondetMaybeFlushFloat.ofInt (f := f) n Q ↔ NondetFlushFloat.ofInt (f := f) n Q) :=
  all_four_ofRat_iff (int_zero_or_ge_minNormal f n) Q

private theorem all_four_binop_of_idealNormal {f : Format} (op : Val → Val → Ideal)
    {a b : Bits f} (ha : a.isSubnormal = false) (hb : b.isSubnormal = false)
    (hres : IdealNormal f (op a.val b.val)) (Q : Bits f → Prop) :
    (NondetFloat.realize f (op a.val b.val) Q ↔
      ∀ va vb, NondetNormalFloat.InVal a va → NondetNormalFloat.InVal b vb →
        NondetNormalFloat.realize f (op va vb) Q) ∧
    ((∀ va vb, NondetNormalFloat.InVal a va → NondetNormalFloat.InVal b vb →
        NondetNormalFloat.realize f (op va vb) Q) ↔
      ∀ d, NondetMaybeFlushFloat.realize f (op (a.flush d).val (b.flush d).val) Q) ∧
    ((∀ d, NondetMaybeFlushFloat.realize f (op (a.flush d).val (b.flush d).val) Q) ↔
      NondetFlushFloat.realize f (op (NondetFlushFloat.flushVal a) (NondetFlushFloat.flushVal b)) Q) :=
  four_of_eqv (all_four_realize_iff_of_normal hres Q)
    ⟨fun h => h _ _ ((inVal_of_not_subnormal ha).mpr rfl) ((inVal_of_not_subnormal hb).mpr rfl),
     fun h _ _ hva hvb => by rw [(inVal_of_not_subnormal ha).mp hva, (inVal_of_not_subnormal hb).mp hvb]; exact h⟩
    ⟨fun h => by simpa [bits_flush_false] using h false,
     fun h _ => by rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; exact h⟩
    (by rw [flushVal_of_not_subnormal' ha, flushVal_of_not_subnormal' hb])

section AllFourBin
variable {f : Format} {a b : Bits f}

theorem all_four_add_iff_of_idealNormal (ha : a.isSubnormal = false) (hb : b.isSubnormal = false)
    (hres : IdealNormal f (a.val.add b.val)) (Q : Bits f → Prop) : four_way add a b Q :=
  all_four_binop_of_idealNormal Val.add ha hb hres Q

theorem all_four_add_iff {qa qb : Rat} (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hres : qa + qb = 0 ∨ minNormal f ≤ (qa + qb).abs) (Q : Bits f → Prop) : four_way add a b Q :=
  all_four_add_iff_of_idealNormal (bits_isSubnormal_false_of_toNormalRat? ha)
    (bits_isSubnormal_false_of_toNormalRat? hb) (by rw [val_of_norm' ha, val_of_norm' hb]; exact hres) Q

theorem all_four_sub_iff_of_idealNormal (ha : a.isSubnormal = false) (hb : b.isSubnormal = false)
    (hres : IdealNormal f (a.val.add b.neg.val)) (Q : Bits f → Prop) : four_way sub a b Q :=
  all_four_add_iff_of_idealNormal ha (by rwa [bits_neg_isSubnormal]) hres Q

theorem all_four_sub_iff {qa qb : Rat} (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hres : qa - qb = 0 ∨ minNormal f ≤ (qa - qb).abs) (Q : Bits f → Prop) : four_way sub a b Q :=
  all_four_add_iff ha (bits_neg_toNormalRat? hb) (by simpa [Rat.sub_eq_add_neg] using hres) Q

theorem all_four_mul_iff_of_idealNormal (ha : a.isSubnormal = false) (hb : b.isSubnormal = false)
    (hres : IdealNormal f (a.val.mul b.val)) (Q : Bits f → Prop) : four_way mul a b Q :=
  all_four_binop_of_idealNormal (fun x y => x.mul y) ha hb hres Q

theorem all_four_mul_iff {qa qb : Rat} (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hres : qa * qb = 0 ∨ minNormal f ≤ (qa * qb).abs) (Q : Bits f → Prop) : four_way mul a b Q :=
  all_four_mul_iff_of_idealNormal (bits_isSubnormal_false_of_toNormalRat? ha)
    (bits_isSubnormal_false_of_toNormalRat? hb) (by rw [val_of_norm' ha, val_of_norm' hb]; exact hres) Q

theorem all_four_nmul_iff_of_idealNormal (ha : a.isSubnormal = false) (hb : b.isSubnormal = false)
    (hres : IdealNormal f (a.neg.val.mul b.val)) (Q : Bits f → Prop) : four_way nmul a b Q :=
  all_four_mul_iff_of_idealNormal (by rwa [bits_neg_isSubnormal]) hb hres Q

theorem all_four_nmul_iff {qa qb : Rat} (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hres : (-qa) * qb = 0 ∨ minNormal f ≤ ((-qa) * qb).abs) (Q : Bits f → Prop) : four_way nmul a b Q :=
  all_four_mul_iff (bits_neg_toNormalRat? ha) hb hres Q

theorem all_four_div_iff_of_idealNormal (ha : a.isSubnormal = false) (hb : b.isSubnormal = false)
    (hres : IdealNormal f (a.val.div b.val)) (Q : Bits f → Prop) : four_way div a b Q :=
  all_four_binop_of_idealNormal (fun x y => x.div y) ha hb hres Q

theorem all_four_div_iff {qa qb : Rat} (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hres : qb = 0 ∨ qa / qb = 0 ∨ minNormal f ≤ (qa / qb).abs) (Q : Bits f → Prop) : four_way div a b Q := by
  refine all_four_div_iff_of_idealNormal (bits_isSubnormal_false_of_toNormalRat? ha)
    (bits_isSubnormal_false_of_toNormalRat? hb) ?_ Q
  rw [val_of_norm' ha, val_of_norm' hb]
  by_cases hb0 : qb = 0
  · unfold Val.div; simp only [hb0, ↓reduceIte]; split <;> trivial
  · rw [val_div_fin_fin' hb0]; exact hres.resolve_left hb0
end AllFourBin

theorem all_four_fma_iff_of_idealNormal {f : Format} {x y z : Bits f}
    (hx : x.isSubnormal = false) (hy : y.isSubnormal = false) (hz : z.isSubnormal = false)
    (hres : IdealNormal f ((x.val.mul y.val).add z.val)) (Q : Bits f → Prop) : four_way fma x y z Q :=
  four_of_eqv (all_four_realize_iff_of_normal hres Q)
    ⟨fun h => h _ _ _ ((inVal_of_not_subnormal hx).mpr rfl) ((inVal_of_not_subnormal hy).mpr rfl) ((inVal_of_not_subnormal hz).mpr rfl),
     fun h _ _ _ hvx hvy hvz => by rw [(inVal_of_not_subnormal hx).mp hvx, (inVal_of_not_subnormal hy).mp hvy, (inVal_of_not_subnormal hz).mp hvz]; exact h⟩
    ⟨fun h => by simpa [bits_flush_false] using h false,
     fun h _ => by rw [bits_flush_of_not_subnormal hx, bits_flush_of_not_subnormal hy, bits_flush_of_not_subnormal hz]; exact h⟩
    (by unfold NondetFlushFloat.fma; rw [flushVal_of_not_subnormal' hx, flushVal_of_not_subnormal' hy, flushVal_of_not_subnormal' hz])

theorem all_four_fma_iff {f : Format} {x y z : Bits f} {qx qy qz : Rat}
    (hx : x.toNormalRat? = some qx) (hy : y.toNormalRat? = some qy) (hz : z.toNormalRat? = some qz)
    (hres : qx * qy + qz = 0 ∨ minNormal f ≤ (qx * qy + qz).abs) (Q : Bits f → Prop) : four_way fma x y z Q :=
  all_four_fma_iff_of_idealNormal (bits_isSubnormal_false_of_toNormalRat? hx)
    (bits_isSubnormal_false_of_toNormalRat? hy) (bits_isSubnormal_false_of_toNormalRat? hz)
    (by rw [val_of_norm' hx, val_of_norm' hy, val_of_norm' hz]; exact hres) Q

/-- **Unconditional non-subnormal 4-way collapse of `sqrt`.** -/
theorem all_four_sqrt_iff {f : Format} {a : Bits f} (ha : a.isSubnormal = false)
    (Q : Bits f → Prop) : four_way sqrt a Q := by
  have hres : IdealNormal f a.val.sqrt := by
    have hnv := bits_normVal?_of_not_subnormal ha
    cases hv : a.val with
    | nan => trivial
    | inf s => cases s <;> trivial
    | fin s qa =>
      by_cases hq0 : qa = 0
      · simp only [Val.sqrt, hq0, ↓reduceIte]; exact Or.inl rfl
      · cases s with
        | true => simp only [Val.sqrt, hq0, ↓reduceIte]; trivial
        | false =>
          simp only [Val.sqrt, hq0, Bool.false_eq_true, ↓reduceIte]
          have htn : a.toNormalRat? = some qa := by simp [Bits.toNormalRat?, hnv, hv]
          have hpos : 0 ≤ qa := by simpa [bits_val_sign_eq hv] using bits_toRat?_sign_bound (bits_toNormalRat?_eq_some_imp_toRat? htn)
          have hge : minNormal f ≤ qa := (bits_normal_zero_or_ge_minNormal htn).elim (fun h0 => absurd h0 hq0) (fun h => by rwa [Rat.abs_of_nonneg hpos] at h)
          have := Rat.mul_le_mul_of_nonneg_left (minNormal_le_one f) (Rat.le_of_lt (minNormal_pos f))
          exact Or.inr (by grind)
  exact four_of_eqv (all_four_realize_iff_of_normal hres Q)
    ⟨fun h => h _ ((inVal_of_not_subnormal ha).mpr rfl), fun h _ hva => by rw [(inVal_of_not_subnormal ha).mp hva]; exact h⟩
    ⟨fun h => by simpa [bits_flush_false] using h false, fun h _ => by rw [bits_flush_of_not_subnormal ha]; exact h⟩
    (by unfold NondetFlushFloat.sqrt; rw [flushVal_of_not_subnormal' ha])

theorem all_four_convert_iff_of_idealNormal {src dst : Format} {a : Bits src}
    (ha : a.isSubnormal = false) (hres : IdealNormal dst a.val) (Q : Bits dst → Prop) : four_way convert a Q :=
  four_of_eqv (all_four_realize_iff_of_normal hres Q)
    ⟨fun h => h _ ((inVal_of_not_subnormal ha).mpr rfl), fun h _ hva => by rw [(inVal_of_not_subnormal ha).mp hva]; exact h⟩
    ⟨fun h => by simpa [bits_flush_false] using h false, fun h _ => by rw [bits_flush_of_not_subnormal ha]; exact h⟩
    (by unfold NondetFlushFloat.convert NondetFlushFloat.convertWith; simp only [↓reduceIte, flushVal_of_not_subnormal' ha]; cases a.val <;> rfl)

theorem all_four_convert_iff {src dst : Format} {a : Bits src} {qa : Rat}
    (ha : a.toNormalRat? = some qa) (hres : qa = 0 ∨ minNormal dst ≤ qa.abs)
    (Q : Bits dst → Prop) : four_way convert a Q :=
  all_four_convert_iff_of_idealNormal (bits_isSubnormal_false_of_toNormalRat? ha) (by rw [val_of_norm' ha]; exact hres) Q

theorem all_four_neg_iff {f : Format} (a : Bits f) (Q : Bits f → Prop) : four_way neg a Q := ⟨.rfl, .rfl, .rfl⟩
theorem all_four_abs_iff {f : Format} (a : Bits f) (Q : Bits f → Prop) : four_way abs a Q := ⟨.rfl, .rfl, .rfl⟩
theorem all_four_copysign_iff {f : Format} (x y : Bits f) (Q : Bits f → Prop) : four_way copysign x y Q := ⟨.rfl, .rfl, .rfl⟩

theorem all_four_compare_iff {f : Format} {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Option Ordering → Prop) : four_way compare a b Q :=
  four_chain (normal_compare_iff_maybeFlush ha hb Q)
    ⟨fun h _ => by rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; exact h, maybeFlush_imp_float_compare a b Q⟩
    ⟨maybeFlush_imp_flush_compare a b Q, fun h _ => by
      rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; unfold NondetFlushFloat.compare at h
      rwa [flushVal_of_not_subnormal' ha, flushVal_of_not_subnormal' hb] at h⟩

theorem all_four_cmpPred_iff {f : Format} (p : CmpPred) {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bool → Prop) : four_way cmpPred p a b Q :=
  all_four_compare_iff ha hb _

theorem all_four_minMax_iff {f : Format} (max : Bool) (key : Bits f → Bits f)
    (hkey : ∀ x : Bits f, x.isSubnormal = false → (key x).isSubnormal = false)
    {a b : Bits f} (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) :
    four_way minMax max key a b Q :=
  four_chain (normal_minMax_iff_maybeFlush max key hkey ha hb Q)
    ⟨fun h _ => by rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; exact h, maybeFlush_imp_float_minMax max key a b Q⟩
    ⟨maybeFlush_imp_flush_minMax max key a b Q, fun h _ => by
      rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; unfold NondetFlushFloat.minMax NondetFlushFloat.daz2 at h
      rwa [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb] at h⟩

theorem all_four_minMaxNum_iff {f : Format} (max : Bool) (key : Bits f → Bits f)
    (hkey : ∀ x : Bits f, x.isSubnormal = false → (key x).isSubnormal = false)
    {a b : Bits f} (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) :
    four_way minMaxNum max key a b Q :=
  four_chain (normal_minMaxNum_iff_maybeFlush max key hkey ha hb Q)
    ⟨fun h _ => by rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; exact h, maybeFlush_imp_float_minMaxNum max key a b Q⟩
    ⟨maybeFlush_imp_flush_minMaxNum max key a b Q, fun h _ => by
      rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; unfold NondetFlushFloat.minMaxNum NondetFlushFloat.daz2 at h
      rwa [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb] at h⟩

theorem all_four_minMaxSSE_iff {f : Format} (max : Bool) {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) : four_way minMaxSSE max a b Q :=
  four_chain (normal_minMaxSSE_iff_maybeFlush max ha hb Q)
    ⟨fun h _ => by rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]; exact h, maybeFlush_imp_float_minMaxSSE max a b Q⟩
    ⟨maybeFlush_imp_flush_minMaxSSE max a b Q, fun h _ => by
      rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb]
      unfold NondetFlushFloat.minMaxSSE NondetFlushFloat.daz2 NondetFloatCore.minMaxSSECore NondetFlushFloat.compare at h
      rwa [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb, flushVal_of_not_subnormal' ha, flushVal_of_not_subnormal' hb] at h⟩

theorem all_four_toIntBy_iff {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat) {a : Bits f}
    (ha : a.isSubnormal = false) (Q : BitVec w → Prop) : four_way toIntBy rnd signed w a Q :=
  four_chain (normal_toIntBy_iff_maybeFlush rnd signed w ha Q)
    ⟨fun h _ => by dsimp only; rw [bits_flush_of_not_subnormal ha]; exact h, maybeFlush_imp_float_toIntBy rnd signed w a Q⟩
    ⟨maybeFlush_imp_flush_toIntBy rnd signed w a Q, fun h _ => by
      dsimp only; rw [bits_flush_of_not_subnormal ha]; unfold NondetFlushFloat.toIntBy at h; rw [flushVal_of_not_subnormal' ha] at h
      unfold Bits.toRat?; cases hv : a.val <;> rw [hv] at h <;> exact h⟩

theorem all_four_toInt_iff {f : Format} (signed : Bool) (w : Nat) {a : Bits f}
    (ha : a.isSubnormal = false) (Q : BitVec w → Prop) : four_way toInt signed w a Q :=
  all_four_toIntBy_iff .dyn signed w ha Q

theorem all_four_toIntTrunc_iff {f : Format} (signed : Bool) (w : Nat) {a : Bits f}
    (ha : a.isSubnormal = false) (Q : BitVec w → Prop) : four_way toIntTrunc signed w a Q :=
  all_four_toIntBy_iff .trunc signed w ha Q

theorem all_four_toIntOpt_iff {f : Format} (lo hi : Int) (a : Bits f) (Q : Option Int → Prop) :
    four_way toIntOpt lo hi a Q := toIntOpt_all_four_iff lo hi a Q

/-! ## Section 3: Complete Exact-Pinning `↔` Matrix (`Flush` & `MaybeFlush`) -/

/-! ### Master `NondetFlushFloat.Rounds` & `SqrtRounds` Uniqueness Characterizations -/

private theorem exactNormal_pin_toNormalRat?_iff' {f : Format} (q y : Rat) :
    NondetExactNormalFloat.pin f q (fun r => r.toNormalRat? = some y) ↔ NormalRep f q ∧ q = y :=
  ⟨fun ⟨⟨r, hr⟩, hQ⟩ => ⟨⟨r, hr⟩, Option.some.inj (hr.symm.trans (hQ r hr))⟩,
   fun ⟨hn, hqy⟩ => ⟨hn, fun _ hr => hqy ▸ hr⟩⟩

private theorem flush_rounds_exact {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hnorm : NormalRep f q) (hr : NondetFlushFloat.Rounds f q zs r) :
    r.toNormalRat? = some q :=
  normal_rounds_exact hnorm (maybeFlush_rounds_imp_normal (flush_rounds_imp_maybeFlush hr))

/-- **Exact characterization of `NondetFlushFloat.Rounds` unique-value pinning.** -/
theorem flush_rounds_unique_iff {f : Format} (q : Rat) (zs : Option Bool) (y : Rat) :
    (∀ r : Bits f, NondetFlushFloat.Rounds f q zs r → r.toNormalRat? = some y) ↔
    (NormalRep f q ∧ q = y) ∨ (y = 0 ∧ q.abs ≤ afterTinyBound f) := by
  have := afterTinyBound_lt_minNormal f; have := minNormal_le_one f; have := one_lt_maxFinite f
  constructor
  · intro hall; by_cases htiny : q.abs ≤ afterTinyBound f
    · right
      have hz := hall (Bits.zero f (if q = 0 then zs.getD false else decide (q < 0))) (by
        unfold NondetFlushFloat.Rounds; rw [bits_normVal?_zero]
        exact ⟨⟨fun h => by simp [show q ≠ 0 by grind, h], fun _ => by simp [show q ≠ 0 by grind, show ¬ q < 0 by grind],
                fun h z hz => by simp [h]; cases zs <;> cases hz; rfl⟩, Or.inr ⟨rfl, by grind⟩⟩)
      rw [bits_toNormalRat?_zero, Option.some.injEq] at hz; exact ⟨hz.symm, htiny⟩
    · have hgt_at : afterTinyBound f < q.abs := by grind
      have hge_mn : minNormal f ≤ q.abs := Decidable.byContradiction fun hlt_mn => by
        have hqne : q ≠ 0 := by have := afterTinyBound_pos f; grind [Rat.abs]
        have hz := hall (Bits.zero f (decide (q < 0))) (by
          unfold NondetFlushFloat.Rounds; rw [bits_normVal?_zero]
          exact ⟨⟨fun h => by simp [h], fun _ => by simp [show ¬ q < 0 by grind], fun h => absurd h hqne⟩, Or.inr ⟨rfl, by grind⟩⟩)
        rw [bits_toNormalRat?_zero, Option.some.injEq] at hz
        let s := decide (q < 0)
        have hmn := hall (minNormalBits f s) (by
          unfold NondetFlushFloat.Rounds; have hs : (minNormalBits f s).sign = s := (packBits_fields f s _ _).1
          rw [bits_toNormalRat?_eq_some_iff_normVal?.mp (minNormalBits_toNormalRat? f s), hs]
          refine ⟨⟨fun h => by simp [s, h], fun _ => by simp [s, show ¬ q < 0 by grind], fun h => absurd h hqne⟩,
            Or.inl ⟨hgt_at, fun v hv => ?_⟩⟩
          have hbd := ((normalRep_iff f v).mp hv).2; have := afterTinyBound_pos f
          cases hs' : s
          · have hqp : 0 < q := by have : ¬ q < 0 := of_decide_eq_false hs'; grind [Rat.abs]
            have : q < minNormal f := by rw [Rat.abs_of_nonneg (Rat.le_of_lt hqp)] at hlt_mn; grind
            exact ⟨fun _ => by grind, fun _ => by rcases hbd with rfl | _ <;> grind [Rat.abs]⟩
          · have hqn : q < 0 := of_decide_eq_true hs'
            have : -minNormal f < q := by rw [Rat.abs_of_nonpos (Rat.le_of_lt hqn)] at hlt_mn; grind
            exact ⟨fun _ => by rcases hbd with rfl | _ <;> grind [Rat.abs], fun _ => by grind⟩)
        rw [minNormalBits_toNormalRat?] at hmn; have := minNormal_pos f
        cases s <;> simp only [Option.some.injEq] at hmn <;> grind
      left; exact (normal_rounds_unique_iff q zs y).mp fun r hr =>
        hall r ((all_four_rounds_iff_of_normal (Or.inr hge_mn) r).2.2.mp ((all_four_rounds_iff_of_normal (Or.inr hge_mn) r).2.1.mp hr))
  · rintro (⟨hnorm, hqy⟩ | ⟨rfl, hle⟩) r hr
    · exact hqy ▸ flush_rounds_exact hnorm hr
    · unfold NondetFlushFloat.Rounds at hr; cases hn : r.normVal? with
      | none => rw [hn] at hr; exact hr.elim
      | some v =>
        rw [hn] at hr; cases v with
        | nan => exact hr.elim
        | inf _ => grind [Rat.abs, hr.2]
        | fin _ _ => rcases hr.2 with ⟨_, _⟩ | ⟨rfl, _⟩; grind; simp [Bits.toNormalRat?, hn]

theorem flush_rounds_unique_iff_of_ne_zero {f : Format} (q : Rat) (zs : Option Bool)
    {y : Rat} (hy : y ≠ 0) :
    (∀ r : Bits f, NondetFlushFloat.Rounds f q zs r → r.toNormalRat? = some y) ↔
    (NormalRep f q ∧ q = y) := by rw [flush_rounds_unique_iff]; simp [hy]

theorem flush_rounds_unique_iff_of_not_tiny {f : Format} {q : Rat} (zs : Option Bool)
    (hq : q = 0 ∨ afterTinyBound f < q.abs) (y : Rat) :
    (∀ r : Bits f, NondetFlushFloat.Rounds f q zs r → r.toNormalRat? = some y) ↔
    (NormalRep f q ∧ q = y) := by
  rw [flush_rounds_unique_iff]
  refine ⟨fun h => h.elim id fun ⟨hy0, _⟩ => ?_, Or.inl⟩
  rcases hq with rfl | _; exact ⟨normalRep_zero f, hy0.symm⟩; grind

theorem flush_sqrtRounds_unique_iff {f : Format} {x : Rat}
    (hx_lo : minNormal f ≤ x) (hx_hi : x ≤ maxFinite f) (y : Rat) :
    (∀ r : Bits f, NondetFlushFloat.SqrtRounds f x r → r.toNormalRat? = some y) ↔
    (0 ≤ y ∧ y * y = x ∧ NormalRep f y) := by
  have hsq : minNormal f * minNormal f ≤ x := by
    have := Rat.mul_le_mul_of_nonneg_left (minNormal_le_one f) (Rat.le_of_lt (minNormal_pos f)); grind
  rw [← normal_sqrtRounds_unique_iff hx_lo hx_hi y]
  exact ⟨fun h r hr => h r ((all_four_sqrtRounds_iff_of_normal (Or.inr hsq) r).2.2.mp ((all_four_sqrtRounds_iff_of_normal (Or.inr hsq) r).2.1.mp hr)),
    fun h r hr => h r (maybeFlush_sqrtRounds_imp_normal (flush_sqrtRounds_imp_maybeFlush hr))⟩

/-- **Sharp `y = 0` Flush Pinning Separation (every IEEE `Format`).** -/
theorem not_flush_ofRat_zero_imp_exactNormal (f : Format) :
    ¬ (∀ q : Rat,
      NondetFlushFloat.ofRat (f := f) q (fun r => r.toNormalRat? = some 0) →
        NondetExactNormalFloat.ofRat (f := f) q (fun r => r.toNormalRat? = some 0)) := fun h => by
  let q : Rat := (2 : Rat) ^ f.minExponent
  have hpos := rat_zpow_pos f.minExponent; have := minSubnormal_lt_afterTinyBound f
  have hfl : NondetFlushFloat.ofRat (f := f) q (fun r => r.toNormalRat? = some 0) :=
    (flush_rounds_unique_iff q (some false) 0).mpr (Or.inr ⟨rfl, by rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)]; grind⟩)
  have ⟨_, hq0⟩ := (exactNormal_pin_toNormalRat?_iff' q 0).mp (h q hfl); grind

private theorem toIntTrunc_unique_of_trunc {signed : Bool} {w : Nat} (hw : w ≠ 0) {q : Rat}
    {r : BitVec w}
    (h0 : ∀ t : Int, IntRnd.trunc q t →
      if InRange signed w t then BitVec.ofInt w t = r else ∀ bv, bv = r) :
    InRange signed w (ratTrunc q) ∧ BitVec.ofInt w (ratTrunc q) = r := by
  have h1 := h0 (ratTrunc q) rfl
  by_cases hin : InRange signed w (ratTrunc q)
  · exact ⟨hin, by simpa [hin] using h1⟩
  · simp only [hin, ↓reduceIte] at h1
    have := congrArg BitVec.toNat ((h1 (0#w)).trans (h1 (1#w)).symm)
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw)] at this

/-! ### `NondetExactNormalFloat ↔ NondetFlushFloat` (Base & `havoc`, Pinning `toNormalRat?`) -/

/-- Local macro generating a `(base, havoc)` pair of exact-pinning `↔` theorems. -/
local macro "pin_havoc_pair" base:ident hav:ident bs:bracketedBinder* ":"
    lhs:term "=>" rhs:term "," P:term ":=" prf:term "|" hHav:term : command =>
  `(theorem $base $bs* : $lhs $P ↔ $rhs $P := $prf
    theorem $hav $bs* : havoc ($lhs) $P ↔ $rhs $P := Iff.trans $hHav (by apply $base; all_goals assumption))

pin_havoc_pair exactNormal_ofRat_iff_flush_of_ne_zero havoc_exactNormal_ofRat_iff_flush_of_ne_zero
    {f : Format} (q : Rat) {y : Rat} (hy : y ≠ 0) :
    NondetExactNormalFloat.ofRat (f := f) q => NondetFlushFloat.ofRat (f := f) q,
    (fun r => r.toNormalRat? = some y) :=
    (exactNormal_pin_toNormalRat?_iff' q y).trans (flush_rounds_unique_iff_of_ne_zero q (some false) hy).symm
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_ofRat_iff_flush_of_not_tiny havoc_exactNormal_ofRat_iff_flush_of_not_tiny
    {f : Format} {q : Rat} (hq : q = 0 ∨ afterTinyBound f < q.abs) (y : Rat) :
    NondetExactNormalFloat.ofRat (f := f) q => NondetFlushFloat.ofRat (f := f) q,
    (fun r => r.toNormalRat? = some y) :=
    (exactNormal_pin_toNormalRat?_iff' q y).trans (flush_rounds_unique_iff_of_not_tiny (some false) hq y).symm
  | havoc_iff_of_toNormalRat?

-- Unconditional exact-pinning equivalence on `ofInt` (including `y = 0`).
pin_havoc_pair exactNormal_ofInt_iff_flush havoc_exactNormal_ofInt_iff_flush
    {f : Format} (n : Int) (y : Rat) :
    NondetExactNormalFloat.ofInt (f := f) n => NondetFlushFloat.ofInt (f := f) n,
    (fun r => r.toNormalRat? = some y) :=
    exactNormal_ofRat_iff_flush_of_not_tiny ((int_zero_or_ge_minNormal f n).imp_right fun _ => by have := afterTinyBound_lt_minNormal f; grind) y
  | havoc_iff_of_toNormalRat?

section ExactNormalPinFlushBin
variable {f : Format} {a b : Bits f} {qa qb : Rat}
  (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb) {y : Rat} (hy : y ≠ 0)
include ha hb hy

pin_havoc_pair exactNormal_add_iff_flush havoc_exactNormal_add_iff_flush :
    NondetExactNormalFloat.add a b => NondetFlushFloat.add a b,
    (fun r => r.toNormalRat? = some y) := by
    refine ⟨fun h => maybeFlush_imp_flush_add a b _ (normal_imp_maybeFlush_add a b _ (exactNormal_imp_normal_add a b _ h)), fun h => ?_⟩
    unfold NondetFlushFloat.add at h; rw [flushVal_of_norm ha, flushVal_of_norm hb, val_add_fin_fin'] at h
    exact ⟨qa, qb, ha, hb, (exactNormal_pin_toNormalRat?_iff' _ y).mpr ((flush_rounds_unique_iff_of_ne_zero _ _ hy).mp h)⟩
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_sub_iff_flush havoc_exactNormal_sub_iff_flush :
    NondetExactNormalFloat.sub a b => NondetFlushFloat.sub a b,
    (fun r => r.toNormalRat? = some y) := exactNormal_add_iff_flush ha (bits_neg_toNormalRat? hb) hy
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_mul_iff_flush havoc_exactNormal_mul_iff_flush :
    NondetExactNormalFloat.mul a b => NondetFlushFloat.mul a b,
    (fun r => r.toNormalRat? = some y) := by
    refine ⟨fun h => maybeFlush_imp_flush_mul a b _ (normal_imp_maybeFlush_mul a b _ (exactNormal_imp_normal_mul a b _ h)), fun h => ?_⟩
    unfold NondetFlushFloat.mul at h; rw [flushVal_of_norm ha, flushVal_of_norm hb, val_mul_fin_fin'] at h
    exact ⟨qa, qb, ha, hb, (exactNormal_pin_toNormalRat?_iff' _ y).mpr ((flush_rounds_unique_iff_of_ne_zero _ _ hy).mp h)⟩
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_nmul_iff_flush havoc_exactNormal_nmul_iff_flush :
    NondetExactNormalFloat.nmul a b => NondetFlushFloat.nmul a b,
    (fun r => r.toNormalRat? = some y) := exactNormal_mul_iff_flush (bits_neg_toNormalRat? ha) hb hy
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_div_iff_flush havoc_exactNormal_div_iff_flush :
    NondetExactNormalFloat.div a b => NondetFlushFloat.div a b,
    (fun r => r.toNormalRat? = some y) := by
    refine ⟨fun h => maybeFlush_imp_flush_div a b _ (normal_imp_maybeFlush_div a b _ (exactNormal_imp_normal_div a b _ h)), fun h => ?_⟩
    unfold NondetFlushFloat.div at h; rw [flushVal_of_norm ha, flushVal_of_norm hb] at h
    by_cases hb0 : qb = 0
    · exfalso; unfold Val.div at h; simp only [hb0, ↓reduceIte] at h
      by_cases ha0 : qa = 0 <;> simp only [ha0, ↓reduceIte] at h
      · exact not_qnan_toNormalRat?' f y h
      · change (Bits.inf f (a.sign ^^ b.sign)).toNormalRat? = some y at h; rw [bits_toNormalRat?_inf] at h; cases h
    · rw [val_div_fin_fin' hb0] at h
      exact ⟨qa, qb, ha, hb, hb0, (exactNormal_pin_toNormalRat?_iff' _ y).mpr ((flush_rounds_unique_iff_of_ne_zero _ _ hy).mp h)⟩
  | havoc_iff_of_toNormalRat?
end ExactNormalPinFlushBin

pin_havoc_pair exactNormal_fma_iff_flush havoc_exactNormal_fma_iff_flush
    {f : Format} {x y z : Bits f} {qx qy qz : Rat}
    (hx : x.toNormalRat? = some qx) (hy : y.toNormalRat? = some qy)
    (hz : z.toNormalRat? = some qz) {out : Rat} (hout : out ≠ 0) :
    NondetExactNormalFloat.fma x y z => NondetFlushFloat.fma x y z,
    (fun r => r.toNormalRat? = some out) := by
    refine ⟨fun h => maybeFlush_imp_flush_fma x y z _ (normal_imp_maybeFlush_fma x y z _ (exactNormal_imp_normal_fma x y z _ h)), fun h => ?_⟩
    unfold NondetFlushFloat.fma at h; rw [flushVal_of_norm hx, flushVal_of_norm hy, flushVal_of_norm hz, val_mul_fin_fin', val_add_fin_fin'] at h
    exact ⟨qx, qy, qz, hx, hy, hz, (exactNormal_pin_toNormalRat?_iff' _ out).mpr ((flush_rounds_unique_iff_of_ne_zero _ _ hout).mp h)⟩
  | havoc_iff_of_toNormalRat?

-- Unconditional exact-pinning equivalence on `sqrt` (including `y = 0`).
pin_havoc_pair exactNormal_sqrt_iff_flush havoc_exactNormal_sqrt_iff_flush
    {f : Format} {a : Bits f} {qa : Rat} (ha : a.toNormalRat? = some qa) (y : Rat) :
    NondetExactNormalFloat.sqrt a => NondetFlushFloat.sqrt a,
    (fun r => r.toNormalRat? = some y) := by
    have ⟨_, hnm, hmfl⟩ := all_four_sqrt_iff (bits_isSubnormal_false_of_toNormalRat? ha) (fun r => r.toNormalRat? = some y)
    exact (exactNormal_sqrt_iff_normal ha y).trans (hnm.trans hmfl)
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_convert_iff_flush havoc_exactNormal_convert_iff_flush
    {src dst : Format} {a : Bits src} {qa : Rat} (ha : a.toNormalRat? = some qa) {y : Rat} (hy : y ≠ 0) :
    NondetExactNormalFloat.convert (dst := dst) a => NondetFlushFloat.convert (dst := dst) a,
    (fun r => r.toNormalRat? = some y) := by
    refine ⟨fun h => maybeFlush_imp_flush_convert a _ (normal_imp_maybeFlush_convert a _ (exactNormal_imp_normal_convert a _ h)), fun h => ?_⟩
    unfold NondetFlushFloat.convert NondetFlushFloat.convertWith at h
    simp only [↓reduceIte, flushVal_of_norm ha] at h
    exact ⟨qa, ha, (exactNormal_pin_toNormalRat?_iff' _ y).mpr ((flush_rounds_unique_iff_of_ne_zero _ _ hy).mp h)⟩
  | havoc_iff_of_toNormalRat?

pin_havoc_pair exactNormal_toInt_iff_flush havoc_exactNormal_toInt_iff_flush
    {f : Format} (signed : Bool) {w : Nat} (hw : w ≠ 0) {a : Bits f} {qa : Rat} (ha : a.toNormalRat? = some qa) (r : BitVec w) :
    NondetExactNormalFloat.toInt signed w a => NondetFlushFloat.toInt signed w a, (· = r) := by
    have ⟨_, hnm, hmfl⟩ := all_four_toInt_iff signed w (bits_isSubnormal_false_of_toNormalRat? ha) (· = r)
    exact (exactNormal_toInt_iff_normal signed hw ha r).trans (hnm.trans hmfl)
  | havoc_iff_of_eq_bv hw

pin_havoc_pair exactNormal_toIntTrunc_iff_flush havoc_exactNormal_toIntTrunc_iff_flush
    {f : Format} (signed : Bool) {w : Nat} (hw : w ≠ 0) {a : Bits f} {qa : Rat} (ha : a.toNormalRat? = some qa) (r : BitVec w) :
    NondetExactNormalFloat.toIntTrunc signed w a => NondetFlushFloat.toIntTrunc signed w a, (· = r) := by
    refine ⟨fun h => maybeFlush_imp_flush_toIntTrunc signed w a _ (normal_imp_maybeFlush_toIntTrunc signed w a _ (exactNormal_imp_normal_toIntTrunc signed w a _ h)), fun h => ?_⟩
    unfold NondetFlushFloat.toIntTrunc NondetFlushFloat.toIntBy at h; rw [flushVal_of_norm ha] at h
    obtain ⟨hin, hbv⟩ := toIntTrunc_unique_of_trunc hw h; exact ⟨qa, ha, hin, hbv⟩
  | havoc_iff_of_eq_bv hw

/-! ### `ExactNormalFloat ↔ NondetMaybeFlushFloat` & `ExactNormalFloat ↔ NondetFlushFloat` (Option-Level Exact-Pinning `↔`) -/

private theorem exactNormalPartial_toNormalRat?_iff' {f : Format} (o : Option (ExactNormalFloat f)) (y : Rat) :
    exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption o) (fun r => r.toNormalRat? = some y) ↔
    ∃ x : ExactNormalFloat f, o = some x ∧ x.val = y := by
  cases o with
  | none => simp [exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption]
  | some x =>
    simp only [exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption, Option.some.injEq, exists_eq_left']
    exact ⟨fun hQ => let ⟨r, hr⟩ := (exactNormal_representable_iff f x.val).mp x.exact; Option.some.inj (hr.symm.trans (hQ r hr)),
           fun h _ hr => h ▸ hr⟩

private theorem exactNormalPartial_toRat?_iff' {f : Format} (o : Option (ExactNormalFloat f)) (y : Rat) :
    exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption o) (fun r => r.toRat? = some y) ↔
    ∃ x : ExactNormalFloat f, o = some x ∧ x.val = y := by
  cases o with
  | none => simp [exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption]
  | some x =>
    simp only [exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption, Option.some.injEq, exists_eq_left']
    exact ⟨fun hQ => let ⟨r, hr⟩ := (exactNormal_representable_iff f x.val).mp x.exact
                     Option.some.inj ((bits_toNormalRat?_eq_some_imp_toRat? hr).symm.trans (hQ r hr)),
           fun h _ hr => bits_toNormalRat?_eq_some_imp_toRat? (h ▸ hr)⟩

theorem exactNormal_ofInt_iff_maybeFlush {f : Format} (n : Int) (y : Rat) :
    NondetExactNormalFloat.ofInt (f := f) n (fun r => r.toRat? = some y) ↔
    NondetMaybeFlushFloat.ofInt (f := f) n (fun r => r.toRat? = some y) :=
  exactNormal_ofRat_iff_maybeFlush n y

theorem exactNormal_nmul_iff_maybeFlush {f : Format} {a b : Bits f} {qa qb : Rat}
    (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb) (y : Rat) :
    NondetExactNormalFloat.nmul a b (fun r => r.toRat? = some y) ↔
    NondetMaybeFlushFloat.nmul a b (fun r => r.toRat? = some y) :=
  exactNormal_mul_iff_maybeFlush (bits_neg_toNormalRat? ha) hb y

theorem exactNormal_toIntTrunc_iff_maybeFlush {f : Format} (signed : Bool) {w : Nat} (hw : w ≠ 0)
    {a : Bits f} {qa : Rat} (ha : a.toNormalRat? = some qa) (r : BitVec w) :
    NondetExactNormalFloat.toIntTrunc signed w a (· = r) ↔
    NondetMaybeFlushFloat.toIntTrunc signed w a (· = r) :=
  (exactNormal_toIntTrunc_iff_flush signed hw ha r).trans
    (all_four_toIntTrunc_iff signed w (bits_isSubnormal_false_of_toNormalRat? ha) (· = r)).2.2.symm

/-- Local macro generating the 12 Option-level exact-pinning `↔` theorems for `ExactNormalFloat`
against `NondetMaybeFlushFloat` or `NondetFlushFloat`. -/
local macro "opt_normal_pin_suite" sfx:ident ofRatSfx:ident outDec:ident partialIff:ident R:ident
    yId:ident yArg:term:max yBs:bracketedBinder* : command => do
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 ("optExactNormal_" ++ k ++ sfx.getId.toString))
  let pn (k : String) := Lean.mkIdent (Lean.Name.mkStr1 ("exactNormal_" ++ k ++ sfx.getId.toString))
  let pnOfRat := Lean.mkIdent (Lean.Name.mkStr1 ("exactNormal_ofRat" ++ ofRatSfx.getId.toString))
  let br (k : String) := Lean.mkIdent (Lean.Name.mkStr1 ("exactNormal_" ++ k ++ "_iff"))
  let rOp (k : String) := Lean.mkIdent (R.getId ++ Lean.Name.mkStr1 k)
  let decF := Lean.mkIdent (`NondetFloatCore.Bits ++ outDec.getId)
  let binSpec : List (String × Lean.Term) :=
    [("add", ← `(a.add b)), ("sub", ← `(a.sub b)), ("mul", ← `(a.mul b)),
     ("nmul", ← `(a.neg.mul b)), ("div", ← `(a.div b))]
  let mut cmds : Array Lean.Command := #[
    ← `(theorem $(mk "ofRat") {f : Format} (q : Rat) $yBs* : (∃ x : ExactNormalFloat f, ExactNormalFloat.ofRat? f q = some x ∧ x.val = $yId) ↔ $(rOp "ofRat") (f := f) q (fun r => $decF r = some $yId) := ($partialIff _ $yId).symm.trans (($(br "ofRat") q _).symm.trans ($pnOfRat q $yArg))),
    ← `(theorem $(mk "ofInt") {f : Format} (n : Int) (y : Rat) : (∃ x : ExactNormalFloat f, ExactNormalFloat.ofInt? f n = some x ∧ x.val = y) ↔ $(rOp "ofInt") (f := f) n (fun r => $decF r = some y) := ($partialIff _ y).symm.trans (($(br "ofInt") n _).symm.trans ($(pn "ofInt") n y)))]
  for (k, e) in binSpec do
    cmds := cmds.push (← `(theorem $(mk k) {f : Format} (a b : ExactNormalFloat f) (ba bb : Bits f) (ha : ba.toNormalRat? = some a.val) (hb : bb.toNormalRat? = some b.val) $yBs* : (∃ x : ExactNormalFloat f, $e = some x ∧ x.val = $yId) ↔ $(rOp k) ba bb (fun r => $decF r = some $yId) := ($partialIff _ $yId).symm.trans (($(br k) a b ba bb ha hb _).symm.trans ($(pn k) ha hb $yArg))))
  cmds := cmds ++ #[
    ← `(theorem $(mk "fma") {f : Format} (a b c : ExactNormalFloat f) (ba bb bc : Bits f) (ha : ba.toNormalRat? = some a.val) (hb : bb.toNormalRat? = some b.val) (hc : bc.toNormalRat? = some c.val) $yBs* : (∃ x : ExactNormalFloat f, a.fma b c = some x ∧ x.val = $yId) ↔ $(rOp "fma") ba bb bc (fun r => $decF r = some $yId) := ($partialIff _ $yId).symm.trans (($(br "fma") a b c ba bb bc ha hb hc _).symm.trans ($(pn "fma") ha hb hc $yArg))),
    ← `(theorem $(mk "sqrt") {f : Format} (a : ExactNormalFloat f) (ba : Bits f) (ha : ba.toNormalRat? = some a.val) (y : Rat) : (∃ x : ExactNormalFloat f, a.sqrt = some x ∧ x.val = y) ↔ $(rOp "sqrt") ba (fun r => $decF r = some y) := ($partialIff _ y).symm.trans (($(br "sqrt") a ba ha _).symm.trans ($(pn "sqrt") ha y))),
    ← `(theorem $(mk "convert") {src dst : Format} (a : ExactNormalFloat src) (ba : Bits src) (ha : ba.toNormalRat? = some a.val) $yBs* : (∃ x : ExactNormalFloat dst, a.convert dst = some x ∧ x.val = $yId) ↔ $(rOp "convert") (dst := dst) ba (fun r => $decF r = some $yId) := ($partialIff _ $yId).symm.trans (($(br "convert") a ba ha _).symm.trans ($(pn "convert") ha $yArg)))]
  for (k, fn) in [("toInt", ← `(a.toInt? signed w)), ("toIntTrunc", ← `(a.toIntTrunc? signed w))] do
    cmds := cmds.push (← `(theorem $(mk k) {f : Format} (signed : Bool) {w : Nat} (hw : w ≠ 0) (a : ExactNormalFloat f) (ba : Bits f) (ha : ba.toNormalRat? = some a.val) (r : BitVec w) : $fn = some r ↔ $(rOp k) signed w ba (· = r) := by rw [← $(pn k) signed hw ha r, $(br k) signed w a ba ha]; cases ($fn) <;> simp [ExactNormalFloat.WP.ofOption, eq_comm]))
  return ⟨Lean.mkNullNode cmds⟩

opt_normal_pin_suite _iff_maybeFlush _iff_maybeFlush toRat? exactNormalPartial_toRat?_iff' NondetMaybeFlushFloat y y (y : Rat)
opt_normal_pin_suite _iff_flush _iff_flush_of_ne_zero toNormalRat? exactNormalPartial_toNormalRat?_iff' NondetFlushFloat y hy {y : Rat} (hy : y ≠ 0)

theorem optExactNormal_ofRat_iff_flush_of_not_tiny {f : Format} {q : Rat}
    (hq : q = 0 ∨ afterTinyBound f < q.abs) (y : Rat) :
    (∃ x : ExactNormalFloat f, ExactNormalFloat.ofRat? f q = some x ∧ x.val = y) ↔
    NondetFlushFloat.ofRat (f := f) q (fun r => r.toNormalRat? = some y) :=
  (exactNormalPartial_toNormalRat?_iff' _ y).symm.trans
    ((exactNormal_ofRat_iff q _).symm.trans (exactNormal_ofRat_iff_flush_of_not_tiny hq y))

/-! ## Section 4: Direct 1-Hop Transfer Rules (`Exact* → Rounded`) -/

/-- Local macro generating the 43 direct 1-hop transfer theorems (partial and `havoc`) from an
option-level exact model `OptT` to a rounded model `R`, either directly via a bridge/arrow pair
(`direct`) or by composing through an intermediate transfer suite (`via`). -/
local macro "opt_transfer_suite" mode:ident pfx:ident hpfx:ident OptT:ident dec:ident
    partWP:ident havWP:ident R:ident s1:ident s2:ident : command => do
  let isDirect := mode.getId == `direct
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pfx.getId.toString ++ k))
  let mkh (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (hpfx.getId.toString ++ k))
  let rOp (k : String) := Lean.mkIdent (R.getId ++ Lean.Name.mkStr1 k)
  let decF := Lean.mkIdent (`NondetFloatCore.Bits ++ dec.getId)
  let ofRatF := Lean.mkIdent (OptT.getId ++ `ofRat?)
  let ofIntF := Lean.mkIdent (OptT.getId ++ `ofInt?)
  let ofOptF := Lean.mkIdent (OptT.getId ++ `WP.ofOption)
  let ofHavF := Lean.mkIdent (OptT.getId ++ `WP.ofOptionHavoc)
  let prf (isHav : Bool) (op : String) (dirArgs : Array Lean.Term) (brOp : String)
      (viaOp : String) (viaArgs : Array Lean.Term) (srcArgs : Array Lean.Term) : Lean.MacroM Lean.Term := do
    if isDirect then
      let arr := Lean.mkIdent (Lean.Name.mkStr1 ((if isHav then "havoc_" else "") ++ s1.getId.toString ++ op))
      let br  := Lean.mkIdent (Lean.Name.mkStr1 ((if isHav then "havoc_" else "") ++ s2.getId.toString ++ brOp ++ "_iff"))
      `(fun h => $arr $dirArgs* (($br $srcArgs*).mpr h))
    else
      let arr := Lean.mkIdent (Lean.Name.mkStr1 (s1.getId.toString ++ viaOp))
      let prv := Lean.mkIdent (Lean.Name.mkStr1 ((if isHav then "havoc_" else "") ++ s2.getId.toString ++ op))
      `(fun h => $arr $viaArgs* ($prv $srcArgs* h))
  let signPrf (isHav : Bool) (op : String) : Lean.MacroM Lean.Term := do
    let f := if isDirect then Lean.mkIdent (Lean.Name.mkStr1 (s2.getId.toString ++ op ++ "_imp"))
             else Lean.mkIdent (Lean.Name.mkStr1 ((if isHav then "havoc_" else "") ++ s2.getId.toString ++ op))
    `($f a ba ha Q)
  let qId ← `(q); let QId ← `(Q)
  let aId ← `(a); let bId ← `(b); let cId ← `(c)
  let baId ← `(ba); let bbId ← `(bb); let bcId ← `(bc)
  let haId ← `(ha); let hbId ← `(hb); let hcId ← `(hc)
  let pId ← `(p); let sgId ← `(signed); let wId ← `(w)
  let loId ← `(lo); let hiId ← `(hi)
  let fId ← `(false); let tId ← `(true); let iId ← `(id)
  let binArgs := #[baId, bbId, QId]
  let binSrc  := #[aId, bId, baId, bbId, haId, hbId, QId]
  let unArgs  := #[baId, QId]
  let unSrc   := #[aId, baId, haId, QId]
  let mut cmds : Array Lean.Command := #[
    ← `(theorem $(mk "ofRat") {f : Format} (q : Rat) (Q : Bits f → Prop) : $partWP ($ofOptF ($ofRatF f q)) Q → $(rOp "ofRat") (f := f) q Q := $(← prf false "ofRat" #[qId, QId] "ofRat" "ofRat" #[qId, QId] #[qId, QId])),
    ← `(theorem $(mkh "ofRat") {f : Format} (q : Rat) (Q : Bits f → Prop) : $havWP ($ofRatF f q) Q → $(rOp "ofRat") (f := f) q Q := $(← prf true "ofRat" #[qId, QId] "ofRat" "ofRat" #[qId, QId] #[qId, QId])),
    ← `(theorem $(mk "ofInt") {f : Format} (n : Int) (Q : Bits f → Prop) : $partWP ($ofOptF ($ofIntF f n)) Q → $(rOp "ofInt") (f := f) n Q := $(mk "ofRat") n Q),
    ← `(theorem $(mkh "ofInt") {f : Format} (n : Int) (Q : Bits f → Prop) : $havWP ($ofIntF f n) Q → $(rOp "ofInt") (f := f) n Q := $(mkh "ofRat") n Q)]
  let binOps : List (String × Lean.Term × String × String × Array Lean.Term × Lean.Term) := [
    ("add",  ← `(a.add b),     "add",  "add",  binArgs, ← `($(rOp "add") ba bb Q)),
    ("sub",  ← `(a.sub b),     "sub",  "sub",  binArgs, ← `($(rOp "sub") ba bb Q)),
    ("mul",  ← `(a.mul b),     "mul",  "mul",  binArgs, ← `($(rOp "mul") ba bb Q)),
    ("nmul", ← `(a.neg.mul b), "nmul", "nmul", binArgs, ← `($(rOp "nmul") ba bb Q)),
    ("div",  ← `(a.div b),     "div",  "div",  binArgs, ← `($(rOp "div") ba bb Q)),
    ("min_minMax",    ← `(some (a.min b)), "min", "minMax",    #[fId, iId, baId, bbId, QId], ← `($(rOp "minMax") false id ba bb Q)),
    ("max_minMax",    ← `(some (a.max b)), "max", "minMax",    #[tId, iId, baId, bbId, QId], ← `($(rOp "minMax") true id ba bb Q)),
    ("min_minMaxNum", ← `(some (a.min b)), "min", "minMaxNum", #[fId, iId, baId, bbId, QId], ← `($(rOp "minMaxNum") false id ba bb Q)),
    ("max_minMaxNum", ← `(some (a.max b)), "max", "minMaxNum", #[tId, iId, baId, bbId, QId], ← `($(rOp "minMaxNum") true id ba bb Q)),
    ("min_minMaxSSE", ← `(some (a.min b)), "min", "minMaxSSE", #[fId, baId, bbId, QId],      ← `($(rOp "minMaxSSE") false ba bb Q)),
    ("max_minMaxSSE", ← `(some (a.max b)), "max", "minMaxSSE", #[tId, baId, bbId, QId],      ← `($(rOp "minMaxSSE") true ba bb Q))]
  for (op, optE, brOp, viaOp, viaArgs, rhs) in binOps do
    cmds := cmds.push (← `(theorem $(mk op) {f : Format} (a b : $OptT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (Q : Bits f → Prop) : $partWP ($ofOptF $optE) Q → $rhs := $(← prf false op binArgs brOp viaOp viaArgs binSrc)))
    cmds := cmds.push (← `(theorem $(mkh op) {f : Format} (a b : $OptT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (Q : Bits f → Prop) : $havWP $optE Q → $rhs := $(← prf true op binArgs brOp viaOp viaArgs binSrc)))
  cmds := cmds ++ #[
    ← `(theorem $(mk "fma") {f : Format} (a b c : $OptT f) (ba bb bc : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (hc : $decF bc = some c.val) (Q : Bits f → Prop) : $partWP ($ofOptF (a.fma b c)) Q → $(rOp "fma") ba bb bc Q := $(← prf false "fma" #[baId, bbId, bcId, QId] "fma" "fma" #[baId, bbId, bcId, QId] #[aId, bId, cId, baId, bbId, bcId, haId, hbId, hcId, QId])),
    ← `(theorem $(mkh "fma") {f : Format} (a b c : $OptT f) (ba bb bc : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (hc : $decF bc = some c.val) (Q : Bits f → Prop) : $havWP (a.fma b c) Q → $(rOp "fma") ba bb bc Q := $(← prf true "fma" #[baId, bbId, bcId, QId] "fma" "fma" #[baId, bbId, bcId, QId] #[aId, bId, cId, baId, bbId, bcId, haId, hbId, hcId, QId])),
    ← `(theorem $(mk "sqrt") {f : Format} (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : Bits f → Prop) : $partWP ($ofOptF a.sqrt) Q → $(rOp "sqrt") ba Q := $(← prf false "sqrt" unArgs "sqrt" "sqrt" unArgs unSrc)),
    ← `(theorem $(mkh "sqrt") {f : Format} (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : Bits f → Prop) : $havWP a.sqrt Q → $(rOp "sqrt") ba Q := $(← prf true "sqrt" unArgs "sqrt" "sqrt" unArgs unSrc)),
    ← `(theorem $(mk "convert") {src dst : Format} (a : $OptT src) (ba : Bits src) (ha : $decF ba = some a.val) (Q : Bits dst → Prop) : $partWP ($ofOptF (a.convert dst)) Q → $(rOp "convert") ba Q := $(← prf false "convert" unArgs "convert" "convert" unArgs unSrc)),
    ← `(theorem $(mkh "convert") {src dst : Format} (a : $OptT src) (ba : Bits src) (ha : $decF ba = some a.val) (Q : Bits dst → Prop) : $havWP (a.convert dst) Q → $(rOp "convert") ba Q := $(← prf true "convert" unArgs "convert" "convert" unArgs unSrc))]
  for (op, optE) in [("neg", ← `(some a.neg)), ("abs", ← `(some a.abs))] do
    cmds := cmds.push (← `(theorem $(mk op) {f : Format} (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : Bits f → Prop) : $partWP ($ofOptF $optE) Q → $(rOp op) ba Q := $(← signPrf false op)))
    cmds := cmds.push (← `(theorem $(mkh op) {f : Format} (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : Bits f → Prop) : $havWP $optE Q → $(rOp op) ba Q := $(← signPrf true op)))
  cmds := cmds ++ #[
    ← `(theorem $(mk "compare") {f : Format} (a b : $OptT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (Q : Option Ordering → Prop) : Q (some (a.compare b)) → $(rOp "compare") ba bb Q := $(← prf false "compare" binArgs "compare" "compare" binArgs binSrc)),
    ← `(theorem $(mk "cmpPred") {f : Format} (p : CmpPred) (a b : $OptT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (Q : Bool → Prop) : Q (p.holds (some (a.compare b))) → $(rOp "cmpPred") p ba bb Q := $(← prf false "cmpPred" #[pId, baId, bbId, QId] "cmpPred" "cmpPred" #[pId, baId, bbId, QId] #[pId, aId, bId, baId, bbId, haId, hbId, QId])),
    ← `(theorem $(mk "toIntOpt") {f : Format} (lo hi : Int) (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : Option Int → Prop) : Q (exactToIntOpt lo hi a.val) → $(rOp "toIntOpt") lo hi ba Q := $(← prf false "toIntOpt" #[loId, hiId, baId, QId] "toIntOpt" "toIntOpt" #[loId, hiId, baId, QId] #[loId, hiId, aId, baId, haId, QId]))]
  for (op, optE) in [("toInt", ← `(a.toInt? signed w)), ("toIntTrunc", ← `(a.toIntTrunc? signed w))] do
    cmds := cmds.push (← `(theorem $(mk op) {f : Format} (signed : Bool) (w : Nat) (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : BitVec w → Prop) : $ofOptF $optE Q → $(rOp op) signed w ba Q := $(← prf false op #[sgId, wId, baId, QId] op op #[sgId, wId, baId, QId] #[sgId, wId, aId, baId, haId, QId])))
    cmds := cmds.push (← `(theorem $(mkh op) {f : Format} (signed : Bool) (w : Nat) (a : $OptT f) (ba : Bits f) (ha : $decF ba = some a.val) (Q : BitVec w → Prop) : $ofHavF $optE Q → $(rOp op) signed w ba Q := $(← prf true op #[sgId, wId, baId, QId] op op #[sgId, wId, baId, QId] #[sgId, wId, aId, baId, haId, QId])))
  return ⟨Lean.mkNullNode cmds⟩

/-! ### Section 4A: `ExactFloat → NondetFloat` (Partial & `havoc`, All Shared Ops) -/
opt_transfer_suite direct optExact_imp_float_ havoc_optExact_imp_float_ ExactFloat toRat?
  exactPartialToBitsWP exactToBitsWP NondetFloat exact_imp_float_ exact_

/-! ### Section 4B: `ExactNormalFloat → NondetNormalFloat` (Partial & `havoc`, All Shared Ops) -/
opt_transfer_suite direct optExactNormal_imp_normal_ havoc_optExactNormal_imp_normal_ ExactNormalFloat toNormalRat?
  exactNormalPartialToBitsWP exactNormalToBitsWP NondetNormalFloat exactNormal_imp_normal_ exactNormal_

/-! ### Section 4C: `ExactNormalFloat → NondetMaybeFlushFloat` (Partial & `havoc`, All Shared Ops) -/
opt_transfer_suite via optExactNormal_imp_maybeFlush_ havoc_optExactNormal_imp_maybeFlush_ ExactNormalFloat toNormalRat?
  exactNormalPartialToBitsWP exactNormalToBitsWP NondetMaybeFlushFloat normal_imp_maybeFlush_ optExactNormal_imp_normal_

/-! ### Section 4D: `ExactNormalFloat → NondetFlushFloat` (Partial & `havoc`, All Shared Ops + `convertWith`) -/
opt_transfer_suite via optExactNormal_imp_flush_ havoc_optExactNormal_imp_flush_ ExactNormalFloat toNormalRat?
  exactNormalPartialToBitsWP exactNormalToBitsWP NondetFlushFloat maybeFlush_imp_flush_ optExactNormal_imp_maybeFlush_

theorem optExactNormal_imp_flush_convertWith (flushIn flushOut : Bool) {src dst : Format}
    (a : ExactNormalFloat src) (ba : Bits src) (ha : ba.toNormalRat? = some a.val) (Q : Bits dst → Prop) :
    exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption (a.convert dst)) Q →
      NondetFlushFloat.convertWith flushIn flushOut ba Q :=
  fun h => maybeFlush_imp_flush_convertWith flushIn flushOut ba Q (optExactNormal_imp_maybeFlush_convert a ba ha Q h)

theorem havoc_optExactNormal_imp_flush_convertWith (flushIn flushOut : Bool) {src dst : Format}
    (a : ExactNormalFloat src) (ba : Bits src) (ha : ba.toNormalRat? = some a.val) (Q : Bits dst → Prop) :
    exactNormalToBitsWP (a.convert dst) Q → NondetFlushFloat.convertWith flushIn flushOut ba Q :=
  fun h => maybeFlush_imp_flush_convertWith flushIn flushOut ba Q (havoc_optExactNormal_imp_maybeFlush_convert a ba ha Q h)

/-! ## Section 5: Direct Transitive Diamond Shortcuts (`Normal → Float` & `Normal → Flush`) -/

/-- Local macro generating the 25 transitive diamond shortcut theorems (`Rounds`, `SqrtRounds`,
`realize`, and all 22 ops) from `NondetNormalFloat` through `NondetMaybeFlushFloat` to `T`. -/
local macro "diamond_arrow_suite" tag:ident T:ident : command => do
  let s := tag.getId.toString
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 ("normal_imp_" ++ s ++ "_" ++ k))
  let st (k : String) := Lean.mkIdent (Lean.Name.mkStr1 ("maybeFlush_imp_" ++ s ++ "_" ++ k))
  let nm (k : String) := Lean.mkIdent (Lean.Name.mkStr1 ("normal_imp_maybeFlush_" ++ k))
  let t (k : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkStr1 k)
  let n (k : String) := Lean.mkIdent (`NondetNormalFloat ++ Lean.Name.mkStr1 k)
  let mut cmds : Array Lean.Command := #[
    ← `(theorem $(Lean.mkIdent (Lean.Name.mkStr1 (s ++ "_rounds_imp_normal"))) {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f} (hr : $(t "Rounds") f q zs r) : NondetNormalFloat.Rounds f q zs r := maybeFlush_rounds_imp_normal ($(Lean.mkIdent (Lean.Name.mkStr1 (s ++ "_rounds_imp_maybeFlush"))) hr)),
    ← `(theorem $(Lean.mkIdent (Lean.Name.mkStr1 (s ++ "_sqrtRounds_imp_normal"))) {f : Format} {x : Rat} {r : Bits f} (hr : $(t "SqrtRounds") f x r) : NondetNormalFloat.SqrtRounds f x r := maybeFlush_sqrtRounds_imp_normal ($(Lean.mkIdent (Lean.Name.mkStr1 (s ++ "_sqrtRounds_imp_maybeFlush"))) hr)),
    ← `(theorem $(Lean.mkIdent (Lean.Name.mkStr1 ("normal_realize_imp_" ++ s))) {f : Format} {id : Ideal} {Q : Bits f → Prop} (h : NondetNormalFloat.realize f id Q) : $(t "realize") f id Q := $(Lean.mkIdent (Lean.Name.mkStr1 ("maybeFlush_realize_imp_" ++ s))) (normal_realize_imp_maybeFlush h)),
    ← `(theorem $(mk "ofRat") {f : Format} (q : Rat) (Q : Bits f → Prop) : NondetNormalFloat.ofRat (f := f) q Q → $(t "ofRat") (f := f) q Q := fun h => $(st "ofRat") q Q ($(nm "ofRat") q Q h)),
    ← `(theorem $(mk "ofInt") {f : Format} (n : Int) (Q : Bits f → Prop) : NondetNormalFloat.ofInt (f := f) n Q → $(t "ofInt") (f := f) n Q := $(mk "ofRat") n Q)]
  for k in ["add", "sub", "mul", "nmul", "div"] do
    cmds := cmds.push (← `(theorem $(mk k) {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(n k) a b Q → $(t k) a b Q := fun h => $(st k) a b Q ($(nm k) a b Q h)))
  for k in ["neg", "abs"] do
    cmds := cmds.push (← `(theorem $(mk k) {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(n k) a Q → $(t k) a Q := id))
  for k in ["minMax", "minMaxNum"] do
    cmds := cmds.push (← `(theorem $(mk k) {f : Format} (max : Bool) (key : Bits f → Bits f) (a b : Bits f) (Q : Bits f → Prop) : $(n k) max key a b Q → $(t k) max key a b Q := fun h => $(st k) max key a b Q ($(nm k) max key a b Q h)))
  cmds := cmds ++ #[
    ← `(theorem $(mk "fma") {f : Format} (x y z : Bits f) (Q : Bits f → Prop) : NondetNormalFloat.fma x y z Q → $(t "fma") x y z Q := fun h => $(st "fma") x y z Q ($(nm "fma") x y z Q h)),
    ← `(theorem $(mk "sqrt") {f : Format} (a : Bits f) (Q : Bits f → Prop) : NondetNormalFloat.sqrt a Q → $(t "sqrt") a Q := fun h => $(st "sqrt") a Q ($(nm "sqrt") a Q h)),
    ← `(theorem $(mk "convert") {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) : NondetNormalFloat.convert a Q → $(t "convert") a Q := fun h => $(st "convert") a Q ($(nm "convert") a Q h)),
    ← `(theorem $(mk "copysign") {f : Format} (x y : Bits f) (Q : Bits f → Prop) : NondetNormalFloat.copysign x y Q → $(t "copysign") x y Q := id),
    ← `(theorem $(mk "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) : NondetNormalFloat.compare a b Q → $(t "compare") a b Q := fun h => $(st "compare") a b Q ($(nm "compare") a b Q h)),
    ← `(theorem $(mk "cmpPred") {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) : NondetNormalFloat.cmpPred p a b Q → $(t "cmpPred") p a b Q := fun h => $(st "cmpPred") p a b Q ($(nm "cmpPred") p a b Q h)),
    ← `(theorem $(mk "minMaxSSE") {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) : NondetNormalFloat.minMaxSSE max a b Q → $(t "minMaxSSE") max a b Q := fun h => $(st "minMaxSSE") max a b Q ($(nm "minMaxSSE") max a b Q h)),
    ← `(theorem $(mk "toIntBy") {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : NondetNormalFloat.toIntBy rnd signed w a Q → $(t "toIntBy") rnd signed w a Q := fun h => $(st "toIntBy") rnd signed w a Q ($(nm "toIntBy") rnd signed w a Q h)),
    ← `(theorem $(mk "toInt") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : NondetNormalFloat.toInt signed w a Q → $(t "toInt") signed w a Q := $(mk "toIntBy") .dyn signed w a Q),
    ← `(theorem $(mk "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : NondetNormalFloat.toIntTrunc signed w a Q → $(t "toIntTrunc") signed w a Q := $(mk "toIntBy") .trunc signed w a Q),
    ← `(theorem $(mk "toIntOpt") {f : Format} (lo hi : Int) (a : Bits f) (Q : Option Int → Prop) : NondetNormalFloat.toIntOpt lo hi a Q → $(t "toIntOpt") lo hi a Q := fun h => $(st "toIntOpt") lo hi a Q ($(nm "toIntOpt") lo hi a Q h))]
  return ⟨Lean.mkNullNode cmds⟩

/-! ### Section 5A: `NondetNormalFloat → NondetFloat` (All 22 Ops + `Rounds`/`SqrtRounds`/`realize`) -/
diamond_arrow_suite float NondetFloat

/-! ### Section 5B: `NondetNormalFloat → NondetFlushFloat` (All 22 Ops + `convertWith` + `Rounds`/`SqrtRounds`/`realize`) -/
diamond_arrow_suite flush NondetFlushFloat

theorem normal_imp_flush_convertWith (flushIn flushOut : Bool) {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) :
    NondetNormalFloat.convert a Q → NondetFlushFloat.convertWith flushIn flushOut a Q :=
  fun h => maybeFlush_imp_flush_convertWith flushIn flushOut a Q (normal_imp_maybeFlush_convert a Q h)

end FloatModelConnections

end
