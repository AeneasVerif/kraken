/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetExactBridge
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetMaybeFlushFloat
public import Kraken.Float.NondetFlushFloat

/-!
# FloatModelLattice: Complete 8-Model Lattice, Sharp Converses, & Strict Separations

Machine-verified, zero-external-dependency connection and lattice proof suite uniting ALL 8 float
models (`ExactFloat`, `ExactNormalFloat`, `NondetExactFloat`, `NondetExactNormalFloat`,
`NondetFloat`, `NondetNormalFloat`, `NondetMaybeFlushFloat`, `NondetFlushFloat`) on the shared
`NondetFloatCore.Bits f` carrier (zero bit-wrapper casts):

1. **All 5 Rounded-Side & Exact→Rounded Lattice Arrows** (complementing `ExactNormal → Exact`
   and the `Option ↔ WP` exact bridges in `NondetExactBridge`):
   - `NondetExactNormalFloat → NondetNormalFloat` (base + `havoc`, all shared ops)
   - `NondetExactFloat → NondetFloat` (base + `havoc`, all shared ops)
   - `NondetNormalFloat → NondetMaybeFlushFloat` (all 22 ops)
   - `NondetMaybeFlushFloat → NondetFloat` (all 22 ops)
   - `NondetMaybeFlushFloat → NondetFlushFloat` (all 23 ops including `convertWith`)
2. **4-Way `toIntOpt` Extensional Equality** across `NondetFloat`, `NondetNormalFloat`,
   `NondetMaybeFlushFloat`, and `NondetFlushFloat`.
3. **Sharp Exact-Pinning `↔` Converses** across `ofRat`, `add`, `sub`, `mul`, `div`, `fma`,
   `sqrt`, `convert`, `toInt`:
   - `NondetExactNormalFloat ↔ NondetNormalFloat` & `ExactNormalFloat ↔ NondetNormalFloat`
   - `NondetExactNormalFloat ↔ NondetMaybeFlushFloat`
   - `NondetExactFloat ↔ NondetFloat` & `ExactFloat ↔ NondetFloat`
4. **Normal-Range Exact Agreement (`NondetNormalFloat ↔ NondetMaybeFlushFloat`)** for every `Q`
   whenever inputs are normal-or-zero and the exact result satisfies `q = 0 ∨ minNormal f ≤ q.abs`.
5. **All Strict Separation / Non-Arrow Counterexamples** (parametric in every IEEE `Format`),
   proving the 8-model Hasse diagram is sharp with zero collapsed edges.
-/

public section

namespace FloatModelLattice

open Float.Model
open NondetFloatCore (Bits Val Ideal WP havoc Representable NormalRep BracketsOn SignOk
  emin emax minNormal maxFinite afterTinyBound ratTrunc IntRnd InRange CmpPred qnan)
open NondetExactBridge

/-! ## Section 1: Shared Structural, Rounding, & Finite-Grid Extremum Helpers -/

private theorem not_qnan_toRat? (f : Format) (y : Rat) :
    ¬ qnan (f := f) (fun r => r.toRat? = some y) := fun h => by
  obtain ⟨r, hr⟩ := exists_qnan f
  simp [Bits.isQNaN, bits_isNaN_false_of_toRat? (h r hr)] at hr

private theorem not_qnan_toNormalRat? (f : Format) (y : Rat) :
    ¬ qnan (f := f) (fun r => r.toNormalRat? = some y) := fun h =>
  not_qnan_toRat? f y (fun r hr => bits_toNormalRat?_eq_some_imp_toRat? (h r hr))

private theorem ratTrunc_subnormal {f : Format} {a : Bits f} {q : Rat}
    (hs : a.isSubnormal = true) (ha : a.toRat? = some q) : ratTrunc q = 0 := by
  obtain ⟨q', hv', _, hle, _⟩ := bits_subnormal_val_bounds hs
  have hq : q' = q := (Val.fin.inj (hv'.symm.trans (bits_toRat?_eq_some_iff.mp ha))).2
  rw [hq] at hle
  have := maxSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f
  have := minNormal_le_one f
  unfold ratTrunc; split
  · rename_i h; have : (0 : Int) ≤ q.floor := Rat.le_floor_iff.mpr h
    have : q.floor < (1 : Int) := Rat.floor_lt_iff.mpr (by grind [Rat.abs]); omega
  · rename_i h; have : q.ceil ≤ (0 : Int) := Rat.ceil_le_iff.mpr (by grind)
    have : (-1 : Int) < q.ceil := Rat.lt_ceil_iff.mpr (by grind [Rat.abs]); omega

private theorem val_mul_fin_fin (s t : Bool) (x y : Rat) :
    (Val.fin s x).mul (Val.fin t y) = .fin (s ^^ t) (x * y) := rfl

private theorem val_add_fin_fin (s t : Bool) (x y : Rat) :
    (Val.fin s x).add (Val.fin t y) = .fin (x + y) (if s = t then some s else none) := rfl

private theorem val_div_fin_fin {s t : Bool} {x y : Rat} (hy : y ≠ 0) :
    (Val.fin s x).div (Val.fin t y) = .fin (s ^^ t) (x / y) := by simp [Val.div, hy]

private theorem val_of_norm {f : Format} {a : Bits f} {q : Rat}
    (h : a.toNormalRat? = some q) : a.val = .fin a.sign q :=
  bits_toRat?_eq_some_iff.mp (bits_toNormalRat?_eq_some_imp_toRat? h)

private theorem inVal_of_normVal?_eq_some {f : Format} {a : Bits f} {u v : Val}
    (h : a.normVal? = some u) : NondetNormalFloat.InVal a v ↔ v = u := by
  simp [NondetNormalFloat.InVal, h]

private theorem inVal_of_toNormalRat? {f : Format} {a : Bits f} {q : Rat} {v : Val}
    (h : a.toNormalRat? = some q) : NondetNormalFloat.InVal a v ↔ v = .fin a.sign q :=
  inVal_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff_normVal?.mp h)

private theorem inVal_flush {f : Format} (a : Bits f) (d : Bool) :
    NondetNormalFloat.InVal a (a.flush d).val := by
  unfold NondetNormalFloat.InVal
  cases h : a.normVal? with
  | some u =>
    have hns : a.isSubnormal = false := by
      cases hs : a.isSubnormal
      · rfl
      · rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr hs] at h; cases h
    rw [bits_flush_of_not_subnormal hns, bits_val_of_normVal?_eq_some h]
  | none =>
    have hs := (bits_normVal?_eq_none_iff_isSubnormal a).mp h
    cases d
    · obtain ⟨q, hv, _, _, hbd⟩ := bits_subnormal_val_bounds hs
      refine ⟨q, by simpa [bits_flush_false] using hv, ?_⟩
      cases ha : a.sign <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hbd ⊢ <;> grind
    · refine ⟨0, by simp [Bits.flush, hs, bits_val_zero], ?_⟩
      have := minNormal_pos f; cases a.sign <;> simp <;> grind

private theorem inVal_self {f : Format} (a : Bits f) : NondetNormalFloat.InVal a a.val := by
  simpa [bits_flush_false] using inVal_flush a false

private theorem flushVal_eq_val_flush_true {f : Format} (a : Bits f) :
    NondetFlushFloat.flushVal a = (a.flush true).val := (bits_val_flush_true a).symm

private theorem flushVal_of_not_subnormal {f : Format} {a : Bits f} (h : a.isSubnormal = false) :
    NondetFlushFloat.flushVal a = a.val := by
  rw [flushVal_eq_val_flush_true, bits_flush_of_not_subnormal h]

private theorem bracketsOn_mono {g1 g2 below above : Rat → Prop} {rv : Rat}
    (hsub : ∀ y, g2 y → g1 y) (h : BracketsOn g1 below above rv) :
    BracketsOn g2 below above rv := fun y hy => h y (hsub y hy)

private theorem bracketsOn_exact {g below above : Rat → Prop} {q rv : Rat}
    (h : BracketsOn g below above rv) (hg : g q) (hb : below q) (ha : above q) : rv = q := by
  have ⟨h1, h2⟩ := h q hg; grind [h1 hb, h2 ha]

private theorem exists_max_of_list {α : Type} (val : α → Rat) :
    ∀ (l : List α), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, val x ≤ val m
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun _ hy => by simp at hy; subst hy; exact Rat.le_refl⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max_of_list val (y :: rest) (by simp)
    rcases Rat.le_total (a := val x) (b := val m) with hle | hge
    · exact ⟨m, List.mem_cons_of_mem x hm, fun z hz => (List.mem_cons.mp hz).elim (· ▸ hle) (hmax z)⟩
    · exact ⟨x, List.mem_cons_self, fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ Rat.le_refl) (fun hz' => Rat.le_trans (hmax z hz') hge)⟩

private theorem exists_opt_rat (f : Format) (P : Rat → Bool) (score : Rat → Rat)
    (h : ∃ q, Representable f q ∧ P q = true) :
    ∃ (a : Bits f) (q : Rat), a.toRat? = some q ∧ P q = true ∧
      ∀ y : Rat, Representable f y → P y = true → score y ≤ score q := by
  let l := ((List.finRange (2 ^ f.numBits)).filterMap fun i => (Bits.mk (BitVec.ofFin i)).toRat?).filter P
  have hmem : ∀ q, q ∈ l ↔ Representable f q ∧ P q = true := fun q => by
    simp only [l, List.mem_filter, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨⟨_, hi⟩, hp⟩ => ⟨⟨_, hi⟩, hp⟩,
      fun ⟨⟨b, hb⟩, hp⟩ => ⟨⟨b.raw.toFin, by cases b; simpa using hb⟩, hp⟩⟩
  obtain ⟨q0, h0⟩ := h
  obtain ⟨qm, hqm, hopt⟩ := exists_max_of_list score l (fun he => by simpa [he] using (hmem q0).mpr h0)
  obtain ⟨⟨a, ha⟩, hpm⟩ := (hmem qm).mp hqm
  exact ⟨a, qm, ha, hpm, fun y hry hpy => hopt y ((hmem y).mpr ⟨hry, hpy⟩)⟩

private theorem exists_bracket_pair_rat (f : Format)
    (below above : Rat → Prop) [DecidablePred below] [DecidablePred above]
    (hlo : ∃ q, Representable f q ∧ below q) (hhi : ∃ q, Representable f q ∧ above q)
    (hmono : ∀ x y, below x → above y → x ≤ y) :
    ∃ (al ah : Bits f) (ql qh : Rat),
      al.toRat? = some ql ∧ ah.toRat? = some qh ∧ below ql ∧ above qh ∧ ql ≤ qh ∧
      BracketsOn (Representable f) below above ql ∧ BracketsOn (Representable f) below above qh := by
  obtain ⟨q0, hr0, hb0⟩ := hlo; obtain ⟨q1, hr1, ha1⟩ := hhi
  obtain ⟨al, ql, hal, hql_b, hmax⟩ := exists_opt_rat f (fun v => decide (below v)) id ⟨q0, hr0, decide_eq_true hb0⟩
  obtain ⟨ah, qh, hah, hqh_b, hmin⟩ := exists_opt_rat f (fun v => decide (above v)) (-·) ⟨q1, hr1, decide_eq_true ha1⟩
  have hql := decide_eq_true_eq.mp hql_b; have hqh := decide_eq_true_eq.mp hqh_b
  exact ⟨al, ah, ql, qh, hal, hah, hql, hqh, hmono ql qh hql hqh,
    fun v hv => ⟨fun hb => hmax v hv (decide_eq_true hb), fun ha => hmono ql v hql ha⟩,
    fun v hv => ⟨fun hb => hmono v qh hb hqh, fun ha => by have := hmin v hv (decide_eq_true ha); grind⟩⟩

private theorem normal_realize_of_forall {f : Format} {id : Ideal} {Q : Bits f → Prop}
    (hall : ∀ r, Q r) : NondetNormalFloat.realize f id Q := by
  cases id with | inf _ => exact hall _ | _ => exact fun _ _ => hall _

private theorem float_realize_of_forall {f : Format} {id : Ideal} {Q : Bits f → Prop}
    (hall : ∀ r, Q r) : NondetFloat.realize f id Q := by
  cases id with | inf _ => exact hall _ | _ => exact fun _ _ => hall _

private theorem minMaxCore_mono {f : Format} {cmp1 cmp2 : Bits f → Bits f → WP (Option Ordering)}
    {max : Bool} {key : Bits f → Bits f} {a b : Bits f} {Q : Bits f → Prop}
    (h : ∀ P, cmp1 (key a) (key b) P → cmp2 (key a) (key b) P) :
    NondetFloatCore.minMaxCore cmp1 max key a b Q →
    NondetFloatCore.minMaxCore cmp2 max key a b Q := by
  unfold NondetFloatCore.minMaxCore; split; exact id; exact h _

private theorem minMaxNumCore_mono {f : Format} {cmp1 cmp2 : Bits f → Bits f → WP (Option Ordering)}
    {max : Bool} {key : Bits f → Bits f} {a b : Bits f} {Q : Bits f → Prop}
    (h : ∀ P, cmp1 (key a) (key b) P → cmp2 (key a) (key b) P) :
    NondetFloatCore.minMaxNumCore cmp1 max key a b Q →
    NondetFloatCore.minMaxNumCore cmp2 max key a b Q := by
  unfold NondetFloatCore.minMaxNumCore; split; exact id; split; exact id; split; exact id; exact h _

private theorem minMaxCore_of_forall {f : Format} {cmp : Bits f → Bits f → WP (Option Ordering)}
    (hcmp : ∀ a b (P : Option Ordering → Prop), (∀ c, P c) → cmp a b P)
    (max : Bool) (key : Bits f → Bits f) (a b : Bits f) {Q : Bits f → Prop} (hall : ∀ r, Q r) :
    NondetFloatCore.minMaxCore cmp max key a b Q := by
  unfold NondetFloatCore.minMaxCore; split
  · exact fun _ _ => hall _
  · exact hcmp _ _ _ fun | some .lt | some .gt => hall _ | some .eq | none => ⟨hall a, hall b⟩

private theorem minMaxNumCore_of_forall {f : Format} {cmp : Bits f → Bits f → WP (Option Ordering)}
    (hcmp : ∀ a b (P : Option Ordering → Prop), (∀ c, P c) → cmp a b P)
    (max : Bool) (key : Bits f → Bits f) (a b : Bits f) {Q : Bits f → Prop} (hall : ∀ r, Q r) :
    NondetFloatCore.minMaxNumCore cmp max key a b Q := by
  unfold NondetFloatCore.minMaxNumCore; split
  · exact fun _ _ => hall _
  · split
    · exact ⟨hall b, fun _ _ _ => hall _⟩
    · split
      · exact ⟨hall a, fun _ _ _ => hall _⟩
      · exact hcmp _ _ _ fun | some .lt | some .gt => hall _ | some .eq | none => ⟨hall a, hall b⟩

private theorem minmax_of_val_cmp {f : Format} {dec : Bits f → Option Rat} {isMax : Bool}
    {a b : Bits f} {qa qb : Rat} {Q : Bits f → Prop}
    (ha : dec a = some qa) (hb : dec b = some qb)
    (hQ : ∀ r, dec r = some (if isMax then (if qa ≤ qb then qb else qa) else (if qa ≤ qb then qa else qb)) → Q r) :
    (match Val.cmp (.fin a.sign qa) (.fin b.sign qb) with
      | some .lt => Q (if isMax then b else a)
      | some .gt => Q (if isMax then a else b)
      | _ => Q a ∧ Q b) ∧
    Q (if (Val.cmp (.fin a.sign qa) (.fin b.sign qb) == some (if isMax then .gt else .lt)) then a else b) := by
  dsimp only [Val.cmp]
  by_cases hlt : qa < qb
  · have hle : qa ≤ qb := by grind
    cases isMax <;> simp only [hlt, hle, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Option.some.injEq, reduceCtorEq] at hQ ⊢
    · exact ⟨hQ a ha, hQ a ha⟩
    · exact ⟨hQ b hb, hQ b hb⟩
  · by_cases hgt : qb < qa
    · have hle : ¬ qa ≤ qb := by grind
      cases isMax <;> simp only [hlt, hgt, hle, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Option.some.injEq, reduceCtorEq] at hQ ⊢
      · exact ⟨hQ b hb, hQ b hb⟩
      · exact ⟨hQ a ha, hQ a ha⟩
    · have heq : qa = qb := by grind
      subst heq; have hle : qa ≤ qa := Rat.le_refl
      cases isMax <;> simp only [hlt, hle, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Option.some.injEq, reduceCtorEq] at hQ ⊢ <;>
        exact ⟨⟨hQ a ha, hQ b hb⟩, hQ b hb⟩

private theorem normVal?_fin_sign {f : Format} {r : Bits f} {s : Bool} {rv : Rat}
    (h : r.normVal? = some (.fin s rv)) : if s then rv ≤ 0 else 0 ≤ rv := by
  have hs := bits_normVal?_sign_eq h
  have htr := bits_toRat?_eq_some_iff.mpr (by rw [hs]; exact bits_val_of_normVal?_eq_some h)
  simpa [hs] using bits_toRat?_sign_bound htr

private theorem normal_toIntBy_of_forall {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat)
    (a : Bits f) {Q : BitVec w → Prop} (hall : ∀ r, Q r) :
    NondetNormalFloat.toIntBy rnd signed w a Q := fun va _ => by
  cases va with | fin _ _ => intro _ _; split; exact hall _; exact hall | _ => exact hall

private theorem float_toIntBy_of_forall {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat)
    (a : Bits f) {Q : BitVec w → Prop} (hall : ∀ r, Q r) :
    NondetFloat.toIntBy rnd signed w a Q := by
  unfold NondetFloat.toIntBy; cases a.toRat? with
  | none => exact hall
  | some _ => intro _ _; split; exact hall _; exact hall

/-- Local macro generating the 15 `(base, havoc)` arrow pairs for arithmetic, rounding, sign, and
comparison ops from an exact model `S` to a rounded model `T`. -/
local macro "exact_arith_arrow_suite" pfx:ident hpfx:ident S:ident T:ident
    hOfRat:term:max hAdd:term:max hMul:term:max hDiv:term:max hFma:term:max hSqrt:term:max
    hConv:term:max hCmp:term:max hTop0:term:max hTop1:term:max hTop2:term:max hTop3:term:max
    hTopCmp:term:max : command => do
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pfx.getId.toString ++ k))
  let mkh (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (hpfx.getId.toString ++ k))
  let s (k : String) := Lean.mkIdent (S.getId ++ Lean.Name.mkStr1 k)
  let t (k : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkStr1 k)
  `(
    theorem $(mk "ofRat") {f : Format} (q : Rat) (Q : Bits f → Prop) : $(s "ofRat") (f := f) q Q → $(t "ofRat") (f := f) q Q := $hOfRat
    theorem $(mkh "ofRat") {f : Format} (q : Rat) (Q : Bits f → Prop) : havoc ($(s "ofRat") (f := f) q) Q → $(t "ofRat") (f := f) q Q := fun h => h.elim ($(mk "ofRat") q Q) $hTop0
    theorem $(mk "ofInt") {f : Format} (n : Int) (Q : Bits f → Prop) : $(s "ofInt") (f := f) n Q → $(t "ofInt") (f := f) n Q := $(mk "ofRat") n Q
    theorem $(mkh "ofInt") {f : Format} (n : Int) (Q : Bits f → Prop) : havoc ($(s "ofInt") (f := f) n) Q → $(t "ofInt") (f := f) n Q := $(mkh "ofRat") n Q
    theorem $(mk "add") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "add") a b Q → $(t "add") a b Q := $hAdd
    theorem $(mkh "add") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "add") a b) Q → $(t "add") a b Q := fun h => h.elim ($(mk "add") a b Q) $hTop2
    theorem $(mk "sub") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "sub") a b Q → $(t "sub") a b Q := $(mk "add") a b.neg Q
    theorem $(mkh "sub") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "sub") a b) Q → $(t "sub") a b Q := $(mkh "add") a b.neg Q
    theorem $(mk "mul") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "mul") a b Q → $(t "mul") a b Q := $hMul
    theorem $(mkh "mul") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "mul") a b) Q → $(t "mul") a b Q := fun h => h.elim ($(mk "mul") a b Q) $hTop2
    theorem $(mk "nmul") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "nmul") a b Q → $(t "nmul") a b Q := $(mk "mul") a.neg b Q
    theorem $(mkh "nmul") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "nmul") a b) Q → $(t "nmul") a b Q := $(mkh "mul") a.neg b Q
    theorem $(mk "div") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "div") a b Q → $(t "div") a b Q := $hDiv
    theorem $(mkh "div") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "div") a b) Q → $(t "div") a b Q := fun h => h.elim ($(mk "div") a b Q) $hTop2
    theorem $(mk "fma") {f : Format} (x y z : Bits f) (Q : Bits f → Prop) : $(s "fma") x y z Q → $(t "fma") x y z Q := $hFma
    theorem $(mkh "fma") {f : Format} (x y z : Bits f) (Q : Bits f → Prop) : havoc ($(s "fma") x y z) Q → $(t "fma") x y z Q := fun h => h.elim ($(mk "fma") x y z Q) $hTop3
    theorem $(mk "sqrt") {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(s "sqrt") a Q → $(t "sqrt") a Q := $hSqrt
    theorem $(mkh "sqrt") {f : Format} (a : Bits f) (Q : Bits f → Prop) : havoc ($(s "sqrt") a) Q → $(t "sqrt") a Q := fun h => h.elim ($(mk "sqrt") a Q) $hTop1
    theorem $(mk "convert") {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) : $(s "convert") a Q → $(t "convert") a Q := $hConv
    theorem $(mkh "convert") {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) : havoc ($(s "convert") a) Q → $(t "convert") a Q := fun h => h.elim ($(mk "convert") a Q) $hTop1
    theorem $(mk "neg") {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(s "neg") a Q → $(t "neg") a Q := id
    theorem $(mkh "neg") {f : Format} (a : Bits f) (Q : Bits f → Prop) : havoc ($(s "neg") a) Q → $(t "neg") a Q := (havoc_pure_iff _ Q).mp
    theorem $(mk "abs") {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(s "abs") a Q → $(t "abs") a Q := id
    theorem $(mkh "abs") {f : Format} (a : Bits f) (Q : Bits f → Prop) : havoc ($(s "abs") a) Q → $(t "abs") a Q := (havoc_pure_iff _ Q).mp
    theorem $(mk "copysign") {f : Format} (x y : Bits f) (Q : Bits f → Prop) : $(s "copysign") x y Q → $(t "copysign") x y Q := id
    theorem $(mkh "copysign") {f : Format} (x y : Bits f) (Q : Bits f → Prop) : havoc ($(s "copysign") x y) Q → $(t "copysign") x y Q := (havoc_pure_iff _ Q).mp
    theorem $(mk "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) : $(s "compare") a b Q → $(t "compare") a b Q := $hCmp
    theorem $(mkh "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) : havoc ($(s "compare") a b) Q → $(t "compare") a b Q := fun h => h.elim ($(mk "compare") a b Q) $hTopCmp
    theorem $(mk "cmpPred") {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) : $(s "cmpPred") p a b Q → $(t "cmpPred") p a b Q := $(mk "compare") a b _
    theorem $(mkh "cmpPred") {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) : havoc ($(s "cmpPred") p a b) Q → $(t "cmpPred") p a b Q := fun h => h.elim ($(mk "cmpPred") p a b Q) $hTopCmp
  )

/-- Local macro generating the 9 `(base, havoc)` arrow pairs for min/max and integer-conversion
ops from an exact model `S` to a rounded model `T`. -/
local macro "exact_misc_arrow_suite" pfx:ident hpfx:ident S:ident T:ident
    hMinMax:term:max hToInt:term:max hToIntTrunc:term:max hToIntOpt:term:max
    hTopMM:term:max hTopMMN:term:max hTopSSE:term:max hTopToInt:term:max : command => do
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pfx.getId.toString ++ k))
  let mkh (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (hpfx.getId.toString ++ k))
  let s (k : String) := Lean.mkIdent (S.getId ++ Lean.Name.mkStr1 k)
  let t (k : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkStr1 k)
  `(
    theorem $(mk "min_minMax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "min") a b Q → $(t "minMax") false id a b Q := fun h => ($hMinMax false a b Q h).1
    theorem $(mkh "min_minMax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "min") a b) Q → $(t "minMax") false id a b Q := fun h => h.elim ($(mk "min_minMax") a b Q) ($hTopMM false a b)
    theorem $(mk "max_minMax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "max") a b Q → $(t "minMax") true id a b Q := fun h => ($hMinMax true a b Q h).1
    theorem $(mkh "max_minMax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "max") a b) Q → $(t "minMax") true id a b Q := fun h => h.elim ($(mk "max_minMax") a b Q) ($hTopMM true a b)
    theorem $(mk "min_minMaxNum") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "min") a b Q → $(t "minMaxNum") false id a b Q := fun h => ($hMinMax false a b Q h).2.1
    theorem $(mkh "min_minMaxNum") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "min") a b) Q → $(t "minMaxNum") false id a b Q := fun h => h.elim ($(mk "min_minMaxNum") a b Q) ($hTopMMN false a b)
    theorem $(mk "max_minMaxNum") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "max") a b Q → $(t "minMaxNum") true id a b Q := fun h => ($hMinMax true a b Q h).2.1
    theorem $(mkh "max_minMaxNum") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "max") a b) Q → $(t "minMaxNum") true id a b Q := fun h => h.elim ($(mk "max_minMaxNum") a b Q) ($hTopMMN true a b)
    theorem $(mk "min_minMaxSSE") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "min") a b Q → $(t "minMaxSSE") false a b Q := fun h => ($hMinMax false a b Q h).2.2
    theorem $(mkh "min_minMaxSSE") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "min") a b) Q → $(t "minMaxSSE") false a b Q := fun h => h.elim ($(mk "min_minMaxSSE") a b Q) $hTopSSE
    theorem $(mk "max_minMaxSSE") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "max") a b Q → $(t "minMaxSSE") true a b Q := fun h => ($hMinMax true a b Q h).2.2
    theorem $(mkh "max_minMaxSSE") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : havoc ($(s "max") a b) Q → $(t "minMaxSSE") true a b Q := fun h => h.elim ($(mk "max_minMaxSSE") a b Q) $hTopSSE
    theorem $(mk "toInt") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : $(s "toInt") signed w a Q → $(t "toInt") signed w a Q := $hToInt
    theorem $(mkh "toInt") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : havoc ($(s "toInt") signed w a) Q → $(t "toInt") signed w a Q := fun h => h.elim ($(mk "toInt") signed w a Q) ($hTopToInt .dyn signed w a)
    theorem $(mk "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : $(s "toIntTrunc") signed w a Q → $(t "toIntTrunc") signed w a Q := $hToIntTrunc
    theorem $(mkh "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : havoc ($(s "toIntTrunc") signed w a) Q → $(t "toIntTrunc") signed w a Q := fun h => h.elim ($(mk "toIntTrunc") signed w a Q) ($hTopToInt .trunc signed w a)
    theorem $(mk "toIntOpt") {f : Format} (lo hi : Int) (a : Bits f) (Q : Option Int → Prop) : $(s "toIntOpt") lo hi a Q → $(t "toIntOpt") lo hi a Q := $hToIntOpt
    theorem $(mkh "toIntOpt") {f : Format} (lo hi : Int) (a : Bits f) (Q : Option Int → Prop) : havoc ($(s "toIntOpt") lo hi a) Q → $(t "toIntOpt") lo hi a Q := fun h => h.elim ($(mk "toIntOpt") lo hi a Q) (fun hall => hall _)
  )

/-- Local macro generating the 21 shared rounded-model lattice arrow theorems. -/
local macro "rounded_arrow_suite" pfx:ident S:ident T:ident
    hReal:term:max hAdd:term:max hMul:term:max hDiv:term:max hFma:term:max hSqrt:term:max
    hConv:term:max hToIntBy:term:max hCmp:term:max hMM:term:max hMMN:term:max hSSE:term:max : command => do
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pfx.getId.toString ++ k))
  let s (k : String) := Lean.mkIdent (S.getId ++ Lean.Name.mkStr1 k)
  let t (k : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkStr1 k)
  `(
    theorem $(mk "ofRat") {f : Format} (q : Rat) (Q : Bits f → Prop) : $(s "ofRat") (f := f) q Q → $(t "ofRat") (f := f) q Q := $hReal
    theorem $(mk "ofInt") {f : Format} (n : Int) (Q : Bits f → Prop) : $(s "ofInt") (f := f) n Q → $(t "ofInt") (f := f) n Q := $hReal
    theorem $(mk "add") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "add") a b Q → $(t "add") a b Q := $hAdd
    theorem $(mk "sub") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "sub") a b Q → $(t "sub") a b Q := $(mk "add") a b.neg Q
    theorem $(mk "mul") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "mul") a b Q → $(t "mul") a b Q := $hMul
    theorem $(mk "nmul") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "nmul") a b Q → $(t "nmul") a b Q := $(mk "mul") a.neg b Q
    theorem $(mk "div") {f : Format} (a b : Bits f) (Q : Bits f → Prop) : $(s "div") a b Q → $(t "div") a b Q := $hDiv
    theorem $(mk "fma") {f : Format} (x y z : Bits f) (Q : Bits f → Prop) : $(s "fma") x y z Q → $(t "fma") x y z Q := $hFma
    theorem $(mk "sqrt") {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(s "sqrt") a Q → $(t "sqrt") a Q := $hSqrt
    theorem $(mk "convert") {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) : $(s "convert") a Q → $(t "convert") a Q := $hConv
    theorem $(mk "neg") {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(s "neg") a Q → $(t "neg") a Q := id
    theorem $(mk "abs") {f : Format} (a : Bits f) (Q : Bits f → Prop) : $(s "abs") a Q → $(t "abs") a Q := id
    theorem $(mk "copysign") {f : Format} (x y : Bits f) (Q : Bits f → Prop) : $(s "copysign") x y Q → $(t "copysign") x y Q := id
    theorem $(mk "toIntBy") : ∀ {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop), $(s "toIntBy") rnd signed w a Q → $(t "toIntBy") rnd signed w a Q := $hToIntBy
    theorem $(mk "toInt") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : $(s "toInt") signed w a Q → $(t "toInt") signed w a Q := $(mk "toIntBy") .dyn signed w a Q
    theorem $(mk "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) : $(s "toIntTrunc") signed w a Q → $(t "toIntTrunc") signed w a Q := $(mk "toIntBy") .trunc signed w a Q
    theorem $(mk "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) : $(s "compare") a b Q → $(t "compare") a b Q := $hCmp
    theorem $(mk "cmpPred") {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) : $(s "cmpPred") p a b Q → $(t "cmpPred") p a b Q := $(mk "compare") a b _
    theorem $(mk "minMax") {f : Format} (max : Bool) (key : Bits f → Bits f) (a b : Bits f) (Q : Bits f → Prop) : $(s "minMax") max key a b Q → $(t "minMax") max key a b Q := $hMM
    theorem $(mk "minMaxNum") {f : Format} (max : Bool) (key : Bits f → Bits f) (a b : Bits f) (Q : Bits f → Prop) : $(s "minMaxNum") max key a b Q → $(t "minMaxNum") max key a b Q := $hMMN
    theorem $(mk "minMaxSSE") : ∀ {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop), $(s "minMaxSSE") max a b Q → $(t "minMaxSSE") max a b Q := $hSSE
  )

/-! ## Section 2: Arrow 1 — `NondetExactNormalFloat → NondetNormalFloat` (Base & `havoc`) -/

theorem normal_rounds_exact {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hnorm : NormalRep f q) (hr : NondetNormalFloat.Rounds f q zs r) :
    r.toNormalRat? = some q := by
  have := representable_abs_le_maxFinite (normalRep_imp_representable hnorm)
  have hbd := ((normalRep_iff f q).mp hnorm).2
  unfold NondetNormalFloat.Rounds at hr
  cases hv : r.normVal? with
  | none =>
    rw [hv] at hr; rcases hbd with rfl | _ <;> cases r.sign <;> simp at hr <;> grind [Rat.abs]
  | some v =>
    rw [hv] at hr; cases v with
    | nan => exact hr.elim
    | inf _ => grind [Rat.abs, hr.2]
    | fin _ rv =>
      have := bracketsOn_exact hr.2 hnorm Rat.le_refl Rat.le_refl
      subst this; simp [Bits.toNormalRat?, hv]

theorem normal_sqrtRounds_exact {f : Format} {x y : Rat} {r : Bits f}
    (hy0 : 0 ≤ y) (hsq : y * y = x) (hnorm : NormalRep f y)
    (hr : NondetNormalFloat.SqrtRounds f x r) : r.toNormalRat? = some y := by
  have hbd := ((normalRep_iff f y).mp hnorm).2
  unfold NondetNormalFloat.SqrtRounds at hr
  cases hv : r.normVal? with
  | none =>
    rw [hv] at hr; rcases hbd with rfl | hge
    · rw [← hsq, Rat.zero_mul] at hr; grind
    · rw [Rat.abs_of_nonneg hy0] at hge
      have := Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt (minNormal_pos f))
      have := Rat.mul_le_mul_of_nonneg_right hge hy0; grind
  | some v =>
    rw [hv] at hr; cases v with
    | fin s rv =>
      cases s with
      | true => exact hr.elim
      | false =>
        have := bracketsOn_exact hr hnorm (Or.inr (by rw [hsq]; exact Rat.le_refl))
          ⟨hy0, by rw [hsq]; exact Rat.le_refl⟩
        subst this; simp [Bits.toNormalRat?, hv]
    | _ => exact hr.elim

private theorem exactNormal_minmax_core {f : Format} (isMax : Bool) (a b : Bits f) (Q : Bits f → Prop)
    (h : NondetExactNormalFloat.lift2
      (fun x y => if isMax then (if x ≤ y then y else x) else (if x ≤ y then x else y)) a b Q) :
    NondetNormalFloat.minMax isMax id a b Q ∧
    NondetNormalFloat.minMaxNum isMax id a b Q ∧
    NondetNormalFloat.minMaxSSE isMax a b Q := by
  obtain ⟨qa, qb, ha, hb, _, hQ⟩ := h
  have hnsa := bits_isSubnormal_false_of_toNormalRat? ha; have hnsb := bits_isSubnormal_false_of_toNormalRat? hb
  have hnana := bits_isNaN_false_of_toNormalRat? ha; have hnanb := bits_isNaN_false_of_toNormalRat? hb
  have ⟨hc, hsse⟩ := minmax_of_val_cmp ha hb hQ
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ va vb hva hvb => ?_⟩
  · simp only [bits_flush_of_not_subnormal hnsa, bits_flush_of_not_subnormal hnsb,
      NondetFloatCore.minMaxCore, hnana, hnanb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, id]
    intro va vb hva hvb; rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]; exact hc
  · simp only [bits_flush_of_not_subnormal hnsa, bits_flush_of_not_subnormal hnsb,
      NondetFloatCore.minMaxNumCore, hnana, hnanb, Bool.and_self, Bool.false_eq_true, ↓reduceIte, id]
    intro va vb hva hvb; rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]; exact hc
  · simp only [bits_flush_of_not_subnormal hnsa, bits_flush_of_not_subnormal hnsb] at hva hvb ⊢
    rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]; exact hsse

private theorem normal_pin_rounds {f : Format} {q : Rat} {zs : Option Bool} {Q : Bits f → Prop}
    (h : NondetExactNormalFloat.pin f q Q) : NondetNormalFloat.realize f (.fin q zs) Q :=
  fun r hr => h.2 r (normal_rounds_exact h.1 hr)

exact_arith_arrow_suite exactNormal_imp_normal_ havoc_exactNormal_imp_normal_
  NondetExactNormalFloat NondetNormalFloat
  normal_pin_rounds
  (by rintro ⟨_, _, ha, hb, hp⟩ _ _ hva hvb
      rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]; exact normal_pin_rounds hp)
  (by rintro ⟨_, _, ha, hb, hp⟩ _ _ hva hvb; dsimp only
      rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]; exact normal_pin_rounds hp)
  (by rintro ⟨_, _, ha, hb, hne, hp⟩ _ _ hva hvb; dsimp only
      rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb, val_div_fin_fin hne]
      exact normal_pin_rounds hp)
  (by rintro ⟨_, _, _, hx, hy, hz, hp⟩ _ _ _ hvx hvy hvz; dsimp only
      rw [(inVal_of_toNormalRat? hx).mp hvx, (inVal_of_toNormalRat? hy).mp hvy, (inVal_of_toNormalRat? hz).mp hvz]
      exact normal_pin_rounds hp)
  (by rintro ⟨qa, y, ha, hy0, hsq, hn, hQ⟩ _ hva; rw [(inVal_of_toNormalRat? ha).mp hva]
      by_cases ha0 : qa = 0
      · have hy0' : y = 0 := (Rat.mul_eq_zero.mp (ha0 ▸ hsq)).elim id id
        subst hy0'; simp only [Val.sqrt, ha0, ↓reduceIte]; exact normal_pin_rounds ⟨hn, hQ⟩
      · have hpos : 0 < qa := by have := hsq ▸ Rat.mul_nonneg hy0 hy0; grind
        have hs := bits_sign_of_toRat?_pos (bits_toNormalRat?_eq_some_imp_toRat? ha) hpos
        simp only [Val.sqrt, ha0, hs, Bool.false_eq_true, ↓reduceIte]
        exact fun r hr => hQ r (normal_sqrtRounds_exact hy0 hsq hn hr))
  (by rintro ⟨_, ha, hp⟩ _ hva; rw [(inVal_of_toNormalRat? ha).mp hva]; exact normal_pin_rounds hp)
  (by rintro ⟨_, _, ha, hb, hQ⟩ _ _ hva hvb
      rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]; exact hQ)
  normal_realize_of_forall
  (fun hall _ _ => normal_realize_of_forall hall)
  (fun hall _ _ _ _ => normal_realize_of_forall hall)
  (fun hall _ _ _ _ _ _ => normal_realize_of_forall hall)
  (fun hall _ _ _ _ => hall _)

private theorem normal_minMax_of_forall {f : Format} (m : Bool) (a b : Bits f) {Q : Bits f → Prop}
    (hall : ∀ r, Q r) : NondetNormalFloat.minMax m id a b Q :=
  fun _ => minMaxCore_of_forall (fun _ _ _ hP _ _ _ _ => hP _) m id _ _ hall

private theorem normal_minMaxNum_of_forall {f : Format} (m : Bool) (a b : Bits f) {Q : Bits f → Prop}
    (hall : ∀ r, Q r) : NondetNormalFloat.minMaxNum m id a b Q :=
  fun _ => minMaxNumCore_of_forall (fun _ _ _ hP _ _ _ _ => hP _) m id _ _ hall

exact_misc_arrow_suite exactNormal_imp_normal_ havoc_exactNormal_imp_normal_
  NondetExactNormalFloat NondetNormalFloat
  exactNormal_minmax_core
  (by rintro ⟨_, ha, hin, hQ⟩ va hva; rw [(inVal_of_toNormalRat? ha).mp hva]
      intro t' ht'; simp only [IntRnd.dyn, Rat.floor_intCast, Rat.ceil_intCast, or_self] at ht'
      subst ht'; simpa [hin] using hQ)
  (by rintro ⟨_, ha, hin, hQ⟩ va hva; rw [(inVal_of_toNormalRat? ha).mp hva]
      intro t' ht'; unfold IntRnd.trunc at ht'; subst ht'; simpa [hin] using hQ)
  (by rintro ⟨_, ha, hQ⟩; unfold NondetNormalFloat.toIntOpt
      rw [bits_toNormalRat?_eq_some_iff_normVal?.mp ha]; exact hQ)
  normal_minMax_of_forall
  normal_minMaxNum_of_forall
  (fun hall _ _ _ _ _ => hall _)
  normal_toIntBy_of_forall

/-! ## Section 3: Arrow 2 — `NondetExactFloat → NondetFloat` (Base & `havoc`) -/

theorem float_rounds_exact {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : Representable f q) (hr : NondetFloat.Rounds f q zs r) : r.toRat? = some q := by
  have := representable_abs_le_maxFinite hrep
  unfold NondetFloat.Rounds NondetFloat.RoundsVal at hr
  cases hv : r.val with
  | nan => rw [hv] at hr; exact hr.elim
  | inf _ => rw [hv] at hr; grind [Rat.abs, hr.2]
  | fin _ rv =>
    rw [hv] at hr; have := bracketsOn_exact hr.2 hrep Rat.le_refl Rat.le_refl
    subst this; simp [Bits.toRat?, hv]

theorem float_sqrtRounds_exact {f : Format} {x y : Rat} {r : Bits f}
    (hy0 : 0 ≤ y) (hsq : y * y = x) (hrep : Representable f y)
    (hr : NondetFloat.SqrtRounds f x r) : r.toRat? = some y := by
  obtain ⟨rv, hrv_val, hbr⟩ := hr
  have := bracketsOn_exact hbr hrep (Or.inr (by rw [hsq]; exact Rat.le_refl))
    ⟨hy0, by rw [hsq]; exact Rat.le_refl⟩
  subst this; simp [Bits.toRat?, hrv_val]

private theorem exact_minmax_core {f : Format} (isMax : Bool) (a b : Bits f) (Q : Bits f → Prop)
    (h : NondetExactFloat.lift2
      (fun x y => if isMax then (if x ≤ y then y else x) else (if x ≤ y then x else y)) a b Q) :
    NondetFloat.minMax isMax id a b Q ∧
    NondetFloat.minMaxNum isMax id a b Q ∧
    NondetFloat.minMaxSSE isMax a b Q := by
  obtain ⟨qa, qb, ha, hb, _, hQ⟩ := h
  have hnana := bits_isNaN_false_of_toRat? ha; have hnanb := bits_isNaN_false_of_toRat? hb
  have ⟨hc, hsse⟩ := minmax_of_val_cmp ha hb hQ
  refine ⟨?_, ?_, ?_⟩
  · simp only [NondetFloat.minMax, NondetFloatCore.minMaxCore, hnana, hnanb,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, id, NondetFloat.compare]
    rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]; exact hc
  · simp only [NondetFloat.minMaxNum, NondetFloatCore.minMaxNumCore, hnana, hnanb,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte, id, NondetFloat.compare]
    rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]; exact hc
  · unfold NondetFloat.minMaxSSE NondetFloatCore.minMaxSSECore NondetFloat.compare
    rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]; exact hsse

private theorem float_pin_rounds {f : Format} {q : Rat} {zs : Option Bool} {Q : Bits f → Prop}
    (h : NondetExactFloat.pin f q Q) : NondetFloat.realize f (.fin q zs) Q :=
  fun r hr => h.2 r (float_rounds_exact h.1 hr)

exact_arith_arrow_suite exact_imp_float_ havoc_exact_imp_float_
  NondetExactFloat NondetFloat
  float_pin_rounds
  (by rintro ⟨_, _, ha, hb, hp⟩; unfold NondetFloat.add
      rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]; exact float_pin_rounds hp)
  (by rintro ⟨_, _, ha, hb, hp⟩; unfold NondetFloat.mul
      rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]; exact float_pin_rounds hp)
  (by rintro ⟨_, _, ha, hb, hne, hp⟩; unfold NondetFloat.div
      rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb, val_div_fin_fin hne]; exact float_pin_rounds hp)
  (by rintro ⟨_, _, _, hx, hy, hz, hp⟩; unfold NondetFloat.fma
      rw [bits_toRat?_eq_some_iff.mp hx, bits_toRat?_eq_some_iff.mp hy, bits_toRat?_eq_some_iff.mp hz]
      exact float_pin_rounds hp)
  (by rintro ⟨qa, y, ha, hy0, hsq, hrep, hQ⟩; unfold NondetFloat.sqrt; rw [bits_toRat?_eq_some_iff.mp ha]
      by_cases ha0 : qa = 0
      · have hy0' : y = 0 := (Rat.mul_eq_zero.mp (ha0 ▸ hsq)).elim id id
        subst hy0'; simp only [Val.sqrt, ha0, ↓reduceIte]; exact float_pin_rounds ⟨hrep, hQ⟩
      · have hpos : 0 < qa := by have := hsq ▸ Rat.mul_nonneg hy0 hy0; grind
        have hs := bits_sign_of_toRat?_pos ha hpos
        simp only [Val.sqrt, ha0, hs, Bool.false_eq_true, ↓reduceIte]
        exact fun r hr => hQ r (float_sqrtRounds_exact hy0 hsq hrep hr))
  (by rintro ⟨_, ha, hp⟩; unfold NondetFloat.convert; rw [bits_toRat?_eq_some_iff.mp ha]; exact float_pin_rounds hp)
  (by rintro ⟨_, _, ha, hb, hQ⟩; unfold NondetFloat.compare
      rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]; exact hQ)
  float_realize_of_forall float_realize_of_forall float_realize_of_forall float_realize_of_forall (fun hall => hall _)

exact_misc_arrow_suite exact_imp_float_ havoc_exact_imp_float_
  NondetExactFloat NondetFloat
  exact_minmax_core
  (by rintro ⟨_, ha, hin, hQ⟩; unfold NondetFloat.toInt NondetFloat.toIntBy; rw [ha]
      intro t' ht'; simp only [IntRnd.dyn, Rat.floor_intCast, Rat.ceil_intCast, or_self] at ht'
      subst ht'; simpa [hin] using hQ)
  (by rintro ⟨_, ha, hin, hQ⟩; unfold NondetFloat.toIntTrunc NondetFloat.toIntBy; rw [ha]
      intro t' ht'; unfold IntRnd.trunc at ht'; subst ht'; simpa [hin] using hQ)
  (by rintro ⟨_, ha, hQ⟩; unfold NondetFloat.toIntOpt; rw [ha]; exact hQ)
  (fun m a b hall => minMaxCore_of_forall (fun _ _ _ hP => hP _) m id a b hall)
  (fun m a b hall => minMaxNumCore_of_forall (fun _ _ _ hP => hP _) m id a b hall)
  (fun hall => hall _)
  float_toIntBy_of_forall

/-! ## Section 4: Arrow 3 — `NondetNormalFloat → NondetMaybeFlushFloat` (ALL 22 Ops) -/

theorem maybeFlush_rounds_imp_normal {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : NondetMaybeFlushFloat.Rounds f q zs r) : NondetNormalFloat.Rounds f q zs r := by
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal at hr
  unfold NondetNormalFloat.Rounds
  cases hn : r.normVal? with
  | some v =>
    rw [bits_val_of_normVal?_eq_some hn] at hr
    cases v with
    | nan | inf _ => exact hr
    | fin _ rv =>
      refine ⟨hr.1, hr.2.elim (bracketsOn_mono (fun _ => normalRep_imp_representable)) ?_⟩
      rintro ⟨rfl, _⟩ y hy; have hbd := ((normalRep_iff f y).mp hy).2
      exact ⟨fun _ => by rcases hbd with rfl | _ <;> grind [Rat.abs],
             fun _ => by rcases hbd with rfl | _ <;> grind [Rat.abs]⟩
  | none =>
    obtain ⟨rv, hv, hpos, _, hbd⟩ := bits_subnormal_val_bounds ((bits_normVal?_eq_none_iff_isSubnormal r).mp hn)
    rw [hv] at hr
    have hbr := hr.2.elim id (fun ⟨h0, _⟩ => by simp [h0] at hpos)
    cases hsr : r.sign <;> simp only [hsr, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
    · exact ⟨Decidable.byContradiction fun _ => by have := (hbr 0 (representable_zero f)).2 (by grind); grind,
             Decidable.byContradiction fun _ => by have := (hbr (minNormal f) (representable_minNormal f false)).1 (by grind); grind⟩
    · exact ⟨Decidable.byContradiction fun _ => by have := (hbr (-minNormal f) (representable_minNormal f true)).2 (by grind); grind,
             Decidable.byContradiction fun _ => by have := (hbr 0 (representable_zero f)).1 (by grind); grind⟩

theorem maybeFlush_sqrtRounds_imp_normal {f : Format} {x : Rat} {r : Bits f}
    (hr : NondetMaybeFlushFloat.SqrtRounds f x r) : NondetNormalFloat.SqrtRounds f x r := by
  obtain ⟨rv, hv, hbr⟩ := hr; unfold NondetNormalFloat.SqrtRounds
  cases hn : r.normVal? with
  | some v =>
    have := (bits_val_of_normVal?_eq_some hn).symm.trans hv; subst this
    refine hbr.elim (bracketsOn_mono (fun _ => normalRep_imp_representable)) ?_
    rintro ⟨rfl, _⟩ y hy; have hbd := ((normalRep_iff f y).mp hy).2
    refine ⟨fun h => h.elim id fun _ => ?_, fun h => h.1⟩
    rcases hbd with rfl | hge
    · exact Rat.le_refl
    · by_cases hy0 : y ≤ 0
      · exact hy0
      · rw [Rat.abs_of_nonneg (by grind)] at hge
        have := Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt (minNormal_pos f))
        have := Rat.mul_le_mul_of_nonneg_right hge (by grind : 0 ≤ y); grind
  | none =>
    obtain ⟨rv', hv', hpos, _, hbd⟩ := bits_subnormal_val_bounds ((bits_normVal?_eq_none_iff_isSubnormal r).mp hn)
    rw [hv'] at hv; obtain ⟨hsr, rfl⟩ := Val.fin.inj hv
    simp only [hsr, Bool.false_eq_true, ↓reduceIte] at hbd
    have hbr' := hbr.elim id (fun ⟨h0, _⟩ => by simp [h0] at hpos)
    exact ⟨hsr,
      Decidable.byContradiction fun _ => by have := (hbr' 0 (representable_zero f)).2 ⟨Rat.le_refl, by grind⟩; grind,
      Decidable.byContradiction fun _ => by have := (hbr' (minNormal f) (representable_minNormal f false)).1 (Or.inr (by grind)); grind⟩

theorem normal_realize_imp_maybeFlush {f : Format} {id : Ideal} {Q : Bits f → Prop}
    (h : NondetNormalFloat.realize f id Q) : NondetMaybeFlushFloat.realize f id Q := by
  cases id with
  | nan | inf _ => exact h
  | fin _ _ => exact fun r hr => h r (maybeFlush_rounds_imp_normal hr)
  | sqrt _ => exact fun r hr => h r (maybeFlush_sqrtRounds_imp_normal hr)

rounded_arrow_suite normal_imp_maybeFlush_ NondetNormalFloat NondetMaybeFlushFloat
  normal_realize_imp_maybeFlush
  (fun h d => normal_realize_imp_maybeFlush (h _ _ (inVal_flush _ d) (inVal_flush _ d)))
  (fun h d => normal_realize_imp_maybeFlush (h _ _ (inVal_flush _ d) (inVal_flush _ d)))
  (fun h d => normal_realize_imp_maybeFlush (h _ _ (inVal_flush _ d) (inVal_flush _ d)))
  (fun h d => normal_realize_imp_maybeFlush (h _ _ _ (inVal_flush _ d) (inVal_flush _ d) (inVal_flush _ d)))
  (fun h d => normal_realize_imp_maybeFlush (h _ (inVal_flush _ d)))
  (fun h d => normal_realize_imp_maybeFlush (h _ (inVal_flush _ d)))
  (fun _ _ _ a _ h d => by have hv := h (a.flush d).val (inVal_flush a d); dsimp only; unfold Bits.toRat?; cases hval : (a.flush d).val <;> rw [hval] at hv <;> exact hv)
  (fun h d => h _ _ (inVal_flush _ d) (inVal_flush _ d))
  (fun h d => minMaxCore_mono (fun _ hcmp => hcmp _ _ (inVal_self _) (inVal_self _)) (h d))
  (fun h d => minMaxNumCore_mono (fun _ hcmp => hcmp _ _ (inVal_self _) (inVal_self _)) (h d))
  (fun _ _ _ _ h d => h d _ _ (inVal_self _) (inVal_self _))

/-! ## Section 5: Arrow 4 — `NondetMaybeFlushFloat → NondetFloat` (ALL 22 Ops) -/

theorem float_rounds_imp_maybeFlush {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : NondetFloat.Rounds f q zs r) : NondetMaybeFlushFloat.Rounds f q zs r := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal at hr
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal
  cases hv : r.val <;> rw [hv] at hr
  · exact hr
  · exact hr
  · exact ⟨hr.1, Or.inl hr.2⟩

theorem float_sqrtRounds_imp_maybeFlush {f : Format} {x : Rat} {r : Bits f}
    (hr : NondetFloat.SqrtRounds f x r) : NondetMaybeFlushFloat.SqrtRounds f x r :=
  let ⟨rv, hv, hbr⟩ := hr; ⟨rv, hv, Or.inl hbr⟩

theorem maybeFlush_realize_imp_float {f : Format} {id : Ideal} {Q : Bits f → Prop}
    (h : NondetMaybeFlushFloat.realize f id Q) : NondetFloat.realize f id Q := by
  cases id with
  | nan | inf _ => exact h
  | fin _ _ => exact fun r hr => h r (float_rounds_imp_maybeFlush hr)
  | sqrt _ => exact fun r hr => h r (float_sqrtRounds_imp_maybeFlush hr)

rounded_arrow_suite maybeFlush_imp_float_ NondetMaybeFlushFloat NondetFloat
  maybeFlush_realize_imp_float
  (fun h => maybeFlush_realize_imp_float (by simpa [bits_flush_false] using h false))
  (fun h => maybeFlush_realize_imp_float (by simpa [bits_flush_false] using h false))
  (fun h => maybeFlush_realize_imp_float (by simpa [bits_flush_false] using h false))
  (fun h => maybeFlush_realize_imp_float (by simpa [bits_flush_false] using h false))
  (fun h => maybeFlush_realize_imp_float (by simpa [bits_flush_false] using h false))
  (fun h => maybeFlush_realize_imp_float (by simpa [bits_flush_false] using h false))
  (fun _ _ _ a _ h => by have hd := h false; dsimp only at hd; rw [bits_flush_false] at hd; unfold NondetFloat.toIntBy; cases htr : a.toRat? <;> rw [htr] at hd <;> exact hd)
  (fun h => by unfold NondetFloat.compare; simpa [bits_flush_false] using h false)
  (fun h => by have hd := h false; simp only [bits_flush_false] at hd; exact minMaxCore_mono (fun _ => id) hd)
  (fun h => by have hd := h false; simp only [bits_flush_false] at hd; exact minMaxNumCore_mono (fun _ => id) hd)
  (fun _ _ _ _ h => by have hd := h false; simp only [bits_flush_false] at hd; exact hd)

theorem maybeFlush_imp_float_toIntOpt {f : Format} (lo hi : Int) (a : Bits f)
    (Q : Option Int → Prop) :
    NondetMaybeFlushFloat.toIntOpt lo hi a Q → NondetFloat.toIntOpt lo hi a Q :=
  fun h => by
    have hd := h false; dsimp only at hd; rw [bits_flush_false] at hd
    unfold NondetFloat.toIntOpt; cases htr : a.toRat? <;> rw [htr] at hd <;> exact hd

/-! ## Section 6: Arrow 5 — `NondetMaybeFlushFloat → NondetFlushFloat` (ALL 23 Ops) -/

private theorem subnormal_rep_lt_afterTiny {f : Format} {y : Rat}
    (hrep : Representable f y) (hn : ¬ NormalRep f y) : y.abs < afterTinyBound f := by
  obtain ⟨b, hb⟩ := hrep
  have hs : b.isSubnormal = true := by
    cases hs' : b.isSubnormal
    · exact absurd ⟨b, bits_toNormalRat?_eq_some_iff_not_subnormal.mpr ⟨hs', hb⟩⟩ hn
    · rfl
  obtain ⟨y', hv', _, hle, _⟩ := bits_subnormal_val_bounds hs
  have hy : y' = y := (Val.fin.inj (hv'.symm.trans (bits_toRat?_eq_some_iff.mp hb))).2
  subst hy; have := maxSubnormal_lt_afterTinyBound f; grind

theorem flush_rounds_imp_maybeFlush {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hr : NondetFlushFloat.Rounds f q zs r) : NondetMaybeFlushFloat.Rounds f q zs r := by
  unfold NondetFlushFloat.Rounds at hr
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal
  cases hn : r.normVal? with
  | none => rw [hn] at hr; exact hr.elim
  | some v =>
    rw [hn] at hr; rw [bits_val_of_normVal?_eq_some hn]
    cases v with
    | nan => exact hr.elim
    | inf _ => exact hr
    | fin s rv =>
      refine ⟨hr.1, ?_⟩
      rcases hr.2 with ⟨hgt, hbr⟩ | ⟨rfl, hlt⟩
      · have hbd_rv := ((normalRep_iff f rv).mp ⟨r, by simp [Bits.toNormalRat?, hn]⟩).2
        have := afterTinyBound_pos f; have := afterTinyBound_lt_minNormal f
        by_cases hqpos : 0 < q
        · have hs : s = false := hr.1.2.1 hqpos; subst hs
          have hrv_nn : 0 ≤ rv := normVal?_fin_sign hn
          rcases hbd_rv with rfl | hge_rv
          · right; refine ⟨rfl, ?_⟩
            have : q < minNormal f := Decidable.byContradiction fun _ => by
              have := (hbr (minNormal f) (normalRep_minNormal f false)).1 (by grind)
              have := minNormal_pos f; grind
            grind [Rat.abs]
          · left; intro y hy; by_cases hny : NormalRep f y
            · exact hbr y hny
            · have := subnormal_rep_lt_afterTiny hy hny
              exact ⟨fun _ => by grind [Rat.abs], fun _ => by grind [Rat.abs]⟩
        · have hs : s = true := hr.1.1 (by grind [Rat.abs]); subst hs
          have hrv_np : rv ≤ 0 := normVal?_fin_sign hn
          rcases hbd_rv with rfl | hge_rv
          · right; refine ⟨rfl, ?_⟩
            have : -minNormal f < q := Decidable.byContradiction fun _ => by
              have := (hbr (-minNormal f) (normalRep_minNormal f true)).2 (by grind)
              have := minNormal_pos f; grind
            grind [Rat.abs]
          · left; intro y hy; by_cases hny : NormalRep f y
            · exact hbr y hny
            · have := subnormal_rep_lt_afterTiny hy hny
              exact ⟨fun _ => by grind [Rat.abs], fun _ => by grind [Rat.abs]⟩
      · exact Or.inr ⟨rfl, hlt⟩

theorem flush_sqrtRounds_imp_maybeFlush {f : Format} {x : Rat} {r : Bits f}
    (hr : NondetFlushFloat.SqrtRounds f x r) : NondetMaybeFlushFloat.SqrtRounds f x r := by
  unfold NondetFlushFloat.SqrtRounds at hr
  cases hn : r.normVal? with
  | none => rw [hn] at hr; exact hr.elim
  | some v =>
    rw [hn] at hr; cases v with
    | fin s rv =>
      cases s with
      | true => exact hr.elim
      | false =>
        refine ⟨rv, bits_val_of_normVal?_eq_some hn, ?_⟩
        rcases hr with ⟨hxgt, hbr⟩ | ⟨rfl, hxlt⟩
        · have hbd_rv := ((normalRep_iff f rv).mp ⟨r, by simp [Bits.toNormalRat?, hn]⟩).2
          have hrv_nn : 0 ≤ rv := normVal?_fin_sign hn
          rcases hbd_rv with rfl | hge_rv
          · right; exact ⟨rfl, Decidable.byContradiction fun _ => by
              have := (hbr (minNormal f) (normalRep_minNormal f false)).1 (Or.inr (by grind))
              have := minNormal_pos f; grind⟩
          · left; have hat_pos := afterTinyBound_pos f; have := afterTinyBound_lt_minNormal f
            intro y hy; by_cases hny : NormalRep f y
            · exact hbr y hny
            · have hyabs := subnormal_rep_lt_afterTiny hy hny
              refine ⟨fun _ => by grind [Rat.abs], fun ⟨hy0, _⟩ => ?_⟩
              have hylt : y < afterTinyBound f := by rwa [Rat.abs_of_nonneg hy0] at hyabs
              have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hylt) hy0
              have := Rat.mul_lt_mul_of_pos_right hylt hat_pos; grind
        · exact Or.inr ⟨rfl, hxlt⟩
    | _ => exact hr.elim

theorem maybeFlush_realize_imp_flush {f : Format} {id : Ideal} {Q : Bits f → Prop}
    (h : NondetMaybeFlushFloat.realize f id Q) : NondetFlushFloat.realize f id Q := by
  cases id with
  | nan | inf _ => exact h
  | fin _ _ => exact fun r hr => h r (flush_rounds_imp_maybeFlush hr)
  | sqrt _ => exact fun r hr => h r (flush_sqrtRounds_imp_maybeFlush hr)

/-- `NondetMaybeFlushFloat.convert` refines `NondetFlushFloat.convertWith` for ALL four
combinations of `(flushIn, flushOut)` (covering F32↔F64, AArch64 F16 `fcvt`, and x86 F16C)! -/
theorem maybeFlush_imp_flush_convertWith (flushIn flushOut : Bool) {src dst : Format}
    (a : Bits src) (Q : Bits dst → Prop) :
    NondetMaybeFlushFloat.convert a Q → NondetFlushFloat.convertWith flushIn flushOut a Q := by
  intro h; have hd := h flushIn; dsimp only at hd
  have hval : (if flushIn then NondetFlushFloat.flushVal a else a.val) = (a.flush flushIn).val := by
    cases flushIn <;> simp [bits_flush_false, flushVal_eq_val_flush_true]
  unfold NondetFlushFloat.convertWith; rw [hval]
  cases hv : (a.flush flushIn).val with
  | nan | inf _ => rw [hv] at hd; exact hd
  | fin _ _ =>
    rw [hv] at hd; cases flushOut
    · exact fun r hr => hd r (float_rounds_imp_maybeFlush hr)
    · exact fun r hr => hd r (flush_rounds_imp_maybeFlush hr)

rounded_arrow_suite maybeFlush_imp_flush_ NondetMaybeFlushFloat NondetFlushFloat
  maybeFlush_realize_imp_flush
  (fun h => by unfold NondetFlushFloat.add; simp only [flushVal_eq_val_flush_true]; exact maybeFlush_realize_imp_flush (h true))
  (fun h => by unfold NondetFlushFloat.mul; simp only [flushVal_eq_val_flush_true]; exact maybeFlush_realize_imp_flush (h true))
  (fun h => by unfold NondetFlushFloat.div; simp only [flushVal_eq_val_flush_true]; exact maybeFlush_realize_imp_flush (h true))
  (fun h => by unfold NondetFlushFloat.fma; simp only [flushVal_eq_val_flush_true]; exact maybeFlush_realize_imp_flush (h true))
  (fun h => by unfold NondetFlushFloat.sqrt; rw [flushVal_eq_val_flush_true]; exact maybeFlush_realize_imp_flush (h true))
  (maybeFlush_imp_flush_convertWith true true _ _)
  (fun _ _ _ a _ h => by have hd := h true; dsimp only at hd; unfold Bits.toRat? at hd; unfold NondetFlushFloat.toIntBy; rw [flushVal_eq_val_flush_true]; cases hv : (a.flush true).val <;> rw [hv] at hd <;> exact hd)
  (fun h => by unfold NondetFlushFloat.compare; simp only [flushVal_eq_val_flush_true]; exact h true)
  (fun h => h true)
  (fun h => h true)
  (fun _ a b _ h => by
    have hd := h true
    unfold NondetFlushFloat.minMaxSSE NondetFlushFloat.daz2 NondetFloatCore.minMaxSSECore NondetFlushFloat.compare
    unfold NondetFloatCore.minMaxSSECore at hd
    rw [flushVal_of_not_subnormal (bits_isSubnormal_flush_true a),
        flushVal_of_not_subnormal (bits_isSubnormal_flush_true b)]
    exact hd)

theorem maybeFlush_imp_flush_toIntOpt {f : Format} (lo hi : Int) (a : Bits f)
    (Q : Option Int → Prop) :
    NondetMaybeFlushFloat.toIntOpt lo hi a Q → NondetFlushFloat.toIntOpt lo hi a Q :=
  fun h => by
    have hd := h true; dsimp only at hd; unfold Bits.toRat? at hd
    unfold NondetFlushFloat.toIntOpt; rw [flushVal_eq_val_flush_true]
    cases hv : (a.flush true).val <;> rw [hv] at hd <;> exact hd

section MinMaxFlushSpecializations
variable {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop)
theorem maybeFlush_imp_flush_minMax_id : NondetMaybeFlushFloat.minMax max id a b Q → NondetFlushFloat.minMax max id a b Q := fun h => h true
theorem maybeFlush_imp_flush_minMax_abs : NondetMaybeFlushFloat.minMax max Bits.abs a b Q → NondetFlushFloat.minMax max Bits.abs a b Q := fun h => h true
theorem maybeFlush_imp_flush_minMaxNum_id : NondetMaybeFlushFloat.minMaxNum max id a b Q → NondetFlushFloat.minMaxNum max id a b Q := fun h => h true
theorem maybeFlush_imp_flush_minMaxNum_abs : NondetMaybeFlushFloat.minMaxNum max Bits.abs a b Q → NondetFlushFloat.minMaxNum max Bits.abs a b Q := fun h => h true
end MinMaxFlushSpecializations

/-! ## Section 7: 4-Way `toIntOpt` Extensional Equality Across ALL 4 Rounded Models -/

section ToIntOptEq
variable {f : Format} (lo hi : Int) (a : Bits f) (Q : Option Int → Prop)

theorem toIntOpt_float_iff_normal :
    NondetFloat.toIntOpt lo hi a Q ↔ NondetNormalFloat.toIntOpt lo hi a Q := by
  unfold NondetFloat.toIntOpt NondetNormalFloat.toIntOpt
  cases hs : a.isSubnormal
  · rw [bits_normVal?_of_not_subnormal hs]; unfold Bits.toRat?; cases a.val <;> rfl
  · rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr hs]
    obtain ⟨q, hv, _, _, _⟩ := bits_subnormal_val_bounds hs
    have htr := bits_toRat?_eq_some_iff.mpr hv
    rw [htr]; dsimp only; rw [ratTrunc_subnormal hs htr]

theorem toIntOpt_normal_iff_maybeFlush :
    NondetNormalFloat.toIntOpt lo hi a Q ↔ NondetMaybeFlushFloat.toIntOpt lo hi a Q := by
  refine ⟨fun h d => ?_, fun h => (toIntOpt_float_iff_normal lo hi a Q).mp (maybeFlush_imp_float_toIntOpt lo hi a Q h)⟩
  have hf := (toIntOpt_float_iff_normal lo hi a Q).mpr h
  unfold NondetFloat.toIntOpt at hf
  cases d
  · dsimp only; rw [bits_flush_false]; cases htr : a.toRat? <;> rw [htr] at hf <;> exact hf
  · cases hs : a.isSubnormal
    · dsimp only; rw [bits_flush_of_not_subnormal hs]; cases htr : a.toRat? <;> rw [htr] at hf <;> exact hf
    · unfold NondetNormalFloat.toIntOpt at h
      rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr hs] at h
      simpa [Bits.flush, hs, bits_toRat?_zero, show ratTrunc 0 = 0 by decide] using h

theorem toIntOpt_maybeFlush_iff_flush :
    NondetMaybeFlushFloat.toIntOpt lo hi a Q ↔ NondetFlushFloat.toIntOpt lo hi a Q := by
  refine ⟨maybeFlush_imp_flush_toIntOpt lo hi a Q, fun h => ?_⟩
  rw [← toIntOpt_normal_iff_maybeFlush]
  unfold NondetFlushFloat.toIntOpt NondetFlushFloat.flushVal at h; unfold NondetNormalFloat.toIntOpt
  cases hn : a.normVal? with
  | none => rw [hn] at h; simpa [show ratTrunc 0 = 0 by decide] using h
  | some v => rw [hn] at h; cases v <;> exact h

theorem toIntOpt_float_iff_flush :
    NondetFloat.toIntOpt lo hi a Q ↔ NondetFlushFloat.toIntOpt lo hi a Q :=
  (toIntOpt_float_iff_normal lo hi a Q).trans
    ((toIntOpt_normal_iff_maybeFlush lo hi a Q).trans (toIntOpt_maybeFlush_iff_flush lo hi a Q))

theorem normal_imp_maybeFlush_toIntOpt :
    NondetNormalFloat.toIntOpt lo hi a Q → NondetMaybeFlushFloat.toIntOpt lo hi a Q :=
  (toIntOpt_normal_iff_maybeFlush lo hi a Q).mp

/-- Combined 4-way extensional equality of `toIntOpt` across all 4 rounded models. -/
theorem toIntOpt_all_four_iff :
    (NondetFloat.toIntOpt lo hi a Q ↔ NondetNormalFloat.toIntOpt lo hi a Q) ∧
    (NondetNormalFloat.toIntOpt lo hi a Q ↔ NondetMaybeFlushFloat.toIntOpt lo hi a Q) ∧
    (NondetMaybeFlushFloat.toIntOpt lo hi a Q ↔ NondetFlushFloat.toIntOpt lo hi a Q) :=
  ⟨toIntOpt_float_iff_normal lo hi a Q, toIntOpt_normal_iff_maybeFlush lo hi a Q,
   toIntOpt_maybeFlush_iff_flush lo hi a Q⟩
end ToIntOptEq

/-! ## Section 8: Sharp Exact-Pinning `↔` Converses -/

/-! ### Master `Rounds` & `SqrtRounds` Exact-Pinning Characterizations -/

theorem float_rounds_unique_iff {f : Format} (q : Rat) (zs : Option Bool) (y : Rat) :
    (∀ r : Bits f, NondetFloat.Rounds f q zs r → r.toRat? = some y) ↔
    (Representable f q ∧ q = y) := by
  refine ⟨fun hall => ?_, fun ⟨hrep, hqy⟩ _ hr => hqy ▸ float_rounds_exact hrep hr⟩
  have := one_lt_maxFinite f
  have ⟨hge, hle⟩ : -maxFinite f ≤ q ∧ q ≤ maxFinite f :=
    Decidable.byContradiction fun _ => by
      have htr := hall (Bits.inf f (decide (q < 0))) (by
        unfold NondetFloat.Rounds NondetFloat.RoundsVal; rw [bits_val_inf]
        exact ⟨⟨fun hq => by simp [hq], fun _ => by simp [show ¬ q < 0 by grind], by grind⟩, by grind⟩)
      rw [bits_toRat?_inf] at htr; cases htr
  by_cases hq0 : q = 0
  · subst hq0
    have hz := hall (Bits.zero f (zs.getD false)) (by
      unfold NondetFloat.Rounds NondetFloat.RoundsVal; rw [bits_val_zero]
      exact ⟨⟨by grind, by grind, fun _ z hz => by cases zs <;> cases hz; rfl⟩, fun _ _ => ⟨id, id⟩⟩)
    rw [bits_toRat?_zero, Option.some.injEq] at hz
    exact ⟨representable_zero f, hz⟩
  · obtain ⟨al, ah, ql, qh, hal, hah, hql, hqh, _, hbr_l, hbr_h⟩ :=
      exists_bracket_pair_rat f (· ≤ q) (q ≤ ·)
        ⟨-maxFinite f, representable_maxFinite f true, hge⟩
        ⟨maxFinite f, representable_maxFinite f false, hle⟩ (fun _ _ => Rat.le_trans)
    have hcall : ∀ {a : Bits f} {qv : Rat}, a.toRat? = some qv →
        BracketsOn (Representable f) (· ≤ q) (q ≤ ·) qv → SignOk q zs a.sign → qv = y :=
      fun ha hbr hsg => by
        have htr := hall _ (by unfold NondetFloat.Rounds NondetFloat.RoundsVal; rw [bits_toRat?_eq_some_iff.mp ha]; exact ⟨hsg, hbr⟩)
        rw [ha, Option.some.injEq] at htr; exact htr
    have ⟨hyl, hyh⟩ : ql = y ∧ qh = y := by
      rcases Rat.le_total (a := 0) (b := q) with hqp | hqn
      · have := (hbr_l 0 (representable_zero f)).1 hqp
        refine ⟨?_, hcall hah hbr_h ⟨by grind, fun _ => bits_sign_of_toRat?_pos hah (by grind), fun h => absurd h hq0⟩⟩
        by_cases hql0 : ql = 0
        · subst hql0; exact hcall (bits_toRat?_zero f false) hbr_l ⟨by grind, fun _ => (bits_zero_fields f false).1, fun h => absurd h hq0⟩
        · exact hcall hal hbr_l ⟨by grind, fun _ => bits_sign_of_toRat?_pos hal (by grind), fun h => absurd h hq0⟩
      · have := (hbr_h 0 (representable_zero f)).2 hqn
        refine ⟨hcall hal hbr_l ⟨fun _ => bits_sign_of_toRat?_neg hal (by grind), by grind, fun h => absurd h hq0⟩, ?_⟩
        by_cases hqh0 : qh = 0
        · subst hqh0; exact hcall (bits_toRat?_zero f true) hbr_h ⟨fun _ => (bits_zero_fields f true).1, by grind, fun h => absurd h hq0⟩
        · exact hcall hah hbr_h ⟨fun _ => bits_sign_of_toRat?_neg hah (by grind), by grind, fun h => absurd h hq0⟩
    have hqy : q = y := by grind
    subst hqy; exact ⟨⟨al, by rw [hal, hyl]⟩, rfl⟩

theorem maybeFlush_rounds_unique_iff {f : Format} (q : Rat) (zs : Option Bool) (y : Rat) :
    (∀ r : Bits f, NondetMaybeFlushFloat.Rounds f q zs r → r.toRat? = some y) ↔
    (NormalRep f q ∧ q = y) := by
  refine ⟨fun hall => ?_, fun ⟨hn, hqy⟩ _ hr =>
    bits_toNormalRat?_eq_some_imp_toRat? (hqy ▸ normal_rounds_exact hn (maybeFlush_rounds_imp_normal hr))⟩
  have ⟨hrep, hqy⟩ := (float_rounds_unique_iff q zs y).mp fun r hr => hall r (float_rounds_imp_maybeFlush hr)
  refine ⟨(normalRep_iff f q).mpr ⟨hrep, ?_⟩, hqy⟩
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · right; exact Decidable.byContradiction fun hlt => by
      have hz := hall (Bits.zero f (decide (q < 0))) (by
        unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal; rw [bits_val_zero]
        exact ⟨⟨fun h => by simp [h], fun _ => by simp [show ¬ q < 0 by grind], fun h => absurd h hq0⟩,
          Or.inr ⟨rfl, by grind⟩⟩)
      rw [bits_toRat?_zero, Option.some.injEq] at hz; grind

theorem normal_rounds_unique_toRat?_iff {f : Format} (q : Rat) (zs : Option Bool) (y : Rat) :
    (∀ r : Bits f, NondetNormalFloat.Rounds f q zs r → r.toRat? = some y) ↔
    (NormalRep f q ∧ q = y) :=
  ⟨fun hall => (maybeFlush_rounds_unique_iff q zs y).mp fun r hr => hall r (maybeFlush_rounds_imp_normal hr),
   fun ⟨hn, hqy⟩ _ hr => bits_toNormalRat?_eq_some_imp_toRat? (hqy ▸ normal_rounds_exact hn hr)⟩

theorem normal_rounds_unique_iff {f : Format} (q : Rat) (zs : Option Bool) (y : Rat) :
    (∀ r : Bits f, NondetNormalFloat.Rounds f q zs r → r.toNormalRat? = some y) ↔
    (NormalRep f q ∧ q = y) :=
  ⟨fun hall => (normal_rounds_unique_toRat?_iff q zs y).mp
      fun r hr => bits_toNormalRat?_eq_some_imp_toRat? (hall r hr),
   fun ⟨hn, hqy⟩ _ hr => hqy ▸ normal_rounds_exact hn hr⟩

private theorem sqrt_bracket_mono {x a b : Rat}
    (ha : a ≤ 0 ∨ a * a ≤ x) (hb : 0 ≤ b ∧ x ≤ b * b) : a ≤ b :=
  ha.elim (by grind) fun _ => Decidable.byContradiction fun _ => by
    have hlt : b < a := by grind
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hb.1
    have := Rat.mul_lt_mul_of_pos_right hlt (by grind : 0 < a); grind

theorem float_sqrtRounds_unique_iff {f : Format} {x : Rat}
    (hx_pos : 0 < x) (hx_hi : x ≤ maxFinite f) (y : Rat) :
    (∀ r : Bits f, NondetFloat.SqrtRounds f x r → r.toRat? = some y) ↔
    (0 ≤ y ∧ y * y = x ∧ Representable f y) := by
  have hmax := one_lt_maxFinite f
  have hx_sq : x ≤ maxFinite f * maxFinite f := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hmax) (by grind : 0 ≤ maxFinite f); grind
  refine ⟨fun hall => ?_, fun ⟨hy0, hysq, hyrep⟩ _ hr => float_sqrtRounds_exact hy0 hysq hyrep hr⟩
  obtain ⟨al, ah, ql, qh, hal, hah, hql_ok, ⟨_, hqh_sq⟩, _, hbr_l, hbr_h⟩ :=
    exists_bracket_pair_rat f
      (fun v => v ≤ 0 ∨ v * v ≤ x) (fun v => 0 ≤ v ∧ x ≤ v * v)
      ⟨0, representable_zero f, Or.inl Rat.le_refl⟩
      ⟨maxFinite f, representable_maxFinite f false, ⟨by grind, hx_sq⟩⟩ (fun _ _ => sqrt_bracket_mono)
  have hql_nn : 0 ≤ ql := (hbr_l 0 (representable_zero f)).1 (Or.inl Rat.le_refl)
  have hqh_pos : 0 < qh := by
    have : qh ≠ 0 := fun h0 => by rw [h0, Rat.zero_mul] at hqh_sq; grind
    grind
  have hyh := hall ah ⟨qh, by rw [bits_toRat?_eq_some_iff.mp hah, bits_sign_of_toRat?_pos hah hqh_pos], hbr_h⟩
  rw [hah, Option.some.injEq] at hyh
  have hyl : ql = y := by
    by_cases hql0 : ql = 0
    · subst hql0; have h0 := hall (Bits.zero f false) ⟨0, bits_val_zero f false, hbr_l⟩
      rw [bits_toRat?_zero, Option.some.injEq] at h0; exact h0
    · have h0 := hall al ⟨ql, by rw [bits_toRat?_eq_some_iff.mp hal, bits_sign_of_toRat?_pos hal (by grind)], hbr_l⟩
      rw [hal, Option.some.injEq] at h0; exact h0
  subst hyl; have : ql = qh := hyh.symm; subst this
  have : ql * ql ≤ x := hql_ok.elim (by grind) id
  exact ⟨hql_nn, by grind, ⟨al, hal⟩⟩

theorem maybeFlush_sqrtRounds_unique_iff {f : Format} {x : Rat}
    (hx_lo : minNormal f ≤ x) (hx_hi : x ≤ maxFinite f) (y : Rat) :
    (∀ r : Bits f, NondetMaybeFlushFloat.SqrtRounds f x r → r.toRat? = some y) ↔
    (0 ≤ y ∧ y * y = x ∧ NormalRep f y) := by
  refine ⟨fun hall => ?_, fun ⟨hy0, hysq, hyn⟩ _ hr =>
    bits_toNormalRat?_eq_some_imp_toRat? (normal_sqrtRounds_exact hy0 hysq hyn (maybeFlush_sqrtRounds_imp_normal hr))⟩
  have hmn := minNormal_pos f
  have ⟨hy0, hysq, hyrep⟩ :=
    (float_sqrtRounds_unique_iff (by grind) hx_hi y).mp fun r hr => hall r (float_sqrtRounds_imp_maybeFlush hr)
  refine ⟨hy0, hysq, (normalRep_iff f y).mpr ⟨hyrep, Or.inr ?_⟩⟩
  rw [Rat.abs_of_nonneg hy0]
  exact Decidable.byContradiction fun hlt => by
    have := Rat.mul_le_mul_of_nonneg_left (by grind : y ≤ minNormal f) hy0
    have := Rat.mul_le_mul_of_nonneg_left (minNormal_le_one f) (Rat.le_of_lt hmn)
    have := Rat.mul_lt_mul_of_pos_right (by grind : y < minNormal f) hmn; grind

theorem normal_sqrtRounds_unique_iff {f : Format} {x : Rat}
    (hx_lo : minNormal f ≤ x) (hx_hi : x ≤ maxFinite f) (y : Rat) :
    (∀ r : Bits f, NondetNormalFloat.SqrtRounds f x r → r.toNormalRat? = some y) ↔
    (0 ≤ y ∧ y * y = x ∧ NormalRep f y) :=
  ⟨fun hall => (maybeFlush_sqrtRounds_unique_iff hx_lo hx_hi y).mp
      fun r hr => bits_toNormalRat?_eq_some_imp_toRat? (hall r (maybeFlush_sqrtRounds_imp_normal hr)),
   fun ⟨hy0, hysq, hyn⟩ _ hr => normal_sqrtRounds_exact hy0 hysq hyn hr⟩

/-! ### Helper for `toInt` Exact-Pinning Converse (`w ≠ 0`) -/

private theorem toInt_unique_of_dyn {signed : Bool} {w : Nat} (hw : w ≠ 0) {q : Rat} {r : BitVec w}
    (h0 : ∀ t : Int, IntRnd.dyn q t → if InRange signed w t then BitVec.ofInt w t = r else ∀ bv, bv = r) :
    ∃ t : Int, (t : Rat) = q ∧ InRange signed w t ∧ BitVec.ofInt w t = r := by
  have hget : ∀ t, IntRnd.dyn q t → InRange signed w t ∧ BitVec.ofInt w t = r := fun t ht => by
    have h1 := h0 t ht
    by_cases hin : InRange signed w t
    · exact ⟨hin, by simpa [hin] using h1⟩
    · simp only [hin, ↓reduceIte] at h1
      have := congrArg BitVec.toNat ((h1 (0#w)).trans (h1 (1#w)).symm)
      simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw)] at this
  obtain ⟨hin_fl, heq_fl⟩ := hget q.floor (Or.inl rfl)
  obtain ⟨hin_cl, heq_cl⟩ := hget q.ceil (Or.inr rfl)
  have hfl_eq_cl : q.floor = q.ceil := by
    have hbv := heq_fl.trans heq_cl.symm
    cases signed
    · have h1 := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofInt] at h1
      simp only [InRange, Bool.false_eq_true, ↓reduceIte] at hin_fl hin_cl
      rw [Int.emod_eq_of_lt hin_fl.1 (by simpa [Int.natCast_pow] using hin_fl.2),
          Int.emod_eq_of_lt hin_cl.1 (by simpa [Int.natCast_pow] using hin_cl.2)] at h1; omega
    · have h1 := congrArg BitVec.toInt hbv
      simp only [BitVec.toInt_ofInt] at h1; simp only [InRange, ↓reduceIte] at hin_fl hin_cl
      have : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
        rw [show w = w - 1 + 1 by omega, Nat.pow_succ', Int.natCast_mul, Int.natCast_pow]; simp
      rw [Int.bmod_eq_of_le_mul_two (by omega) (by omega),
          Int.bmod_eq_of_le_mul_two (by omega) (by omega)] at h1; exact h1
  have := Rat.floor_le q; have := hfl_eq_cl ▸ (Rat.le_ceil (x := q))
  exact ⟨q.floor, by grind, hin_fl, heq_fl⟩

/-! ### Generic `havoc` Equivalence on Pinning Postconditions -/

theorem havoc_iff_of_toRat? {f : Format} {w : WP (Bits f)} {y : Rat} :
    havoc w (fun r => r.toRat? = some y) ↔ w (fun r => r.toRat? = some y) :=
  ⟨fun h => h.elim id (fun hall => by
    have h1 : (Bits.inf f false).toRat? = some y := hall _; rw [bits_toRat?_inf] at h1; cases h1), Or.inl⟩

theorem havoc_iff_of_toNormalRat? {f : Format} {w : WP (Bits f)} {y : Rat} :
    havoc w (fun r => r.toNormalRat? = some y) ↔ w (fun r => r.toNormalRat? = some y) :=
  ⟨fun h => h.elim id (fun hall => by
    have h1 : (Bits.inf f false).toNormalRat? = some y := hall _; rw [bits_toNormalRat?_inf] at h1; cases h1), Or.inl⟩

theorem havoc_iff_of_eq_bv {w : Nat} (hw : w ≠ 0) {wp : WP (BitVec w)} {r : BitVec w} :
    havoc wp (· = r) ↔ wp (· = r) :=
  ⟨fun h => h.elim id fun hall => by
    have := congrArg BitVec.toNat ((hall (0#w)).trans (hall (1#w)).symm)
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw)] at this, Or.inl⟩

private theorem sqrt_pin_rev {f : Format} {a : Bits f} {qa y : Rat}
    {P : Rat → Prop} {real : Ideal → WP (Bits f)} {Q : Bits f → Prop}
    (ha : a.toRat? = some qa) (hp0 : P 0) (hqnan : ¬ qnan Q)
    (h0 : real (.fin 0 (some a.sign)) Q → y = 0)
    (hpos : 0 < qa → real (.sqrt qa) Q → 0 ≤ y ∧ y * y = qa ∧ P y)
    (hneg : real .nan Q → qnan Q)
    (h : real ((Val.fin a.sign qa).sqrt) Q) :
    ∃ y' : Rat, 0 ≤ y' ∧ y' * y' = qa ∧ P y' ∧ y' = y := by
  by_cases ha0 : qa = 0
  · simp only [Val.sqrt, ha0, ↓reduceIte] at h
    exact ⟨0, Rat.le_refl, by rw [ha0]; exact Rat.zero_mul 0, hp0, (h0 h).symm⟩
  · rcases Rat.le_total (a := 0) (b := qa) with _ | _
    · have hp : 0 < qa := by grind
      simp only [Val.sqrt, ha0, bits_sign_of_toRat?_pos ha hp, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hy0, hysq, hpy⟩ := hpos hp h; exact ⟨y, hy0, hysq, hpy, rfl⟩
    · simp only [Val.sqrt, ha0, bits_sign_of_toRat?_neg ha (by grind), ↓reduceIte] at h
      exact absurd (hneg h) hqnan

private theorem div_pin_rev {f : Format} {s t : Bool} {qa qb : Rat} {Q : Bits f → Prop}
    {real : Ideal → WP (Bits f)}
    (hqnan : ¬ qnan Q) (hinf : ∀ u, ¬ Q (Bits.inf f u))
    (hnan : real .nan Q → qnan Q) (hinf' : ∀ u, real (.inf u) Q → Q (Bits.inf f u))
    (h : real ((Val.fin s qa).div (.fin t qb)) Q) :
    qb ≠ 0 ∧ real (.fin (qa / qb) (some (s ^^ t))) Q := by
  by_cases hb0 : qb = 0
  · subst hb0; unfold Val.div at h; simp only [↓reduceIte] at h
    by_cases ha0 : qa = 0 <;> simp only [ha0, ↓reduceIte] at h
    · exact absurd (hnan h) hqnan
    · exact absurd (hinf' _ h) (hinf _)
  · exact ⟨hb0, by rwa [val_div_fin_fin hb0] at h⟩

private theorem normal_pos_bounds {f : Format} {a : Bits f} {qa : Rat}
    (ha : a.toNormalRat? = some qa) (hp : 0 < qa) : minNormal f ≤ qa ∧ qa ≤ maxFinite f := by
  have hnn : 0 ≤ qa := Rat.le_of_lt hp
  exact ⟨(bits_normal_zero_or_ge_minNormal ha).elim (by grind) (fun h => by rwa [Rat.abs_of_nonneg hnn] at h),
         by have := representable_abs_le_maxFinite ⟨a, bits_toNormalRat?_eq_some_imp_toRat? ha⟩
            rwa [Rat.abs_of_nonneg hnn] at this⟩

/-- Local macro generating the 9 exact-pinning `↔` converse theorems between an exact model `E`
and a rounded model `R`. -/
local macro "exact_pin_iff_suite" pfx:ident sfx:ident E:ident R:ident
    inDec:ident outDec:ident negDec:ident
    hOfRat:term:max hAdd:term:max hMul:term:max hDiv:term:max hFma:term:max
    hSqrt:term:max hConv:term:max hToInt:term:max : command => do
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pfx.getId.toString ++ k ++ sfx.getId.toString))
  let e (k : String) := Lean.mkIdent (E.getId ++ Lean.Name.mkStr1 k)
  let r (k : String) := Lean.mkIdent (R.getId ++ Lean.Name.mkStr1 k)
  let inF := Lean.mkIdent (`NondetFloatCore.Bits ++ inDec.getId)
  let outF := Lean.mkIdent (`NondetFloatCore.Bits ++ outDec.getId)
  `(
    theorem $(mk "ofRat") : ∀ {f : Format} (q y : Rat), $(e "ofRat") (f := f) q (fun r => $outF r = some y) ↔ $(r "ofRat") (f := f) q (fun r => $outF r = some y) := $hOfRat
    theorem $(mk "add") : ∀ {f : Format} {a b : Bits f} {qa qb : Rat} (_ : $inF a = some qa) (_ : $inF b = some qb) (y : Rat), $(e "add") a b (fun r => $outF r = some y) ↔ $(r "add") a b (fun r => $outF r = some y) := $hAdd
    theorem $(mk "sub") {f : Format} {a b : Bits f} {qa qb : Rat} (ha : $inF a = some qa) (hb : $inF b = some qb) (y : Rat) : $(e "sub") a b (fun r => $outF r = some y) ↔ $(r "sub") a b (fun r => $outF r = some y) := $(mk "add") ha ($negDec hb) y
    theorem $(mk "mul") : ∀ {f : Format} {a b : Bits f} {qa qb : Rat} (_ : $inF a = some qa) (_ : $inF b = some qb) (y : Rat), $(e "mul") a b (fun r => $outF r = some y) ↔ $(r "mul") a b (fun r => $outF r = some y) := $hMul
    theorem $(mk "div") : ∀ {f : Format} {a b : Bits f} {qa qb : Rat} (_ : $inF a = some qa) (_ : $inF b = some qb) (y : Rat), $(e "div") a b (fun r => $outF r = some y) ↔ $(r "div") a b (fun r => $outF r = some y) := $hDiv
    theorem $(mk "fma") : ∀ {f : Format} {x y z : Bits f} {qx qy qz : Rat} (_ : $inF x = some qx) (_ : $inF y = some qy) (_ : $inF z = some qz) (out : Rat), $(e "fma") x y z (fun r => $outF r = some out) ↔ $(r "fma") x y z (fun r => $outF r = some out) := $hFma
    theorem $(mk "sqrt") : ∀ {f : Format} {a : Bits f} {qa : Rat} (_ : $inF a = some qa) (y : Rat), $(e "sqrt") a (fun r => $outF r = some y) ↔ $(r "sqrt") a (fun r => $outF r = some y) := $hSqrt
    theorem $(mk "convert") : ∀ {src dst : Format} {a : Bits src} {qa : Rat} (_ : $inF a = some qa) (y : Rat), $(e "convert") (dst := dst) a (fun r => $outF r = some y) ↔ $(r "convert") (dst := dst) a (fun r => $outF r = some y) := $hConv
    theorem $(mk "toInt") : ∀ {f : Format} (signed : Bool) {w : Nat} (_ : w ≠ 0) {a : Bits f} {qa : Rat} (_ : $inF a = some qa) (r : BitVec w), $(e "toInt") signed w a (· = r) ↔ $(r "toInt") signed w a (· = r) := $hToInt
  )

/-- Local macro generating the 9 option-level exact-pinning `↔` theorems (`ofRat`, `add`, `sub`,
`mul`, `div`, `fma`, `sqrt`, `convert`, `toInt`) between `Exact*Float` and a rounded model `R`. -/
local macro "opt_pin_iff_suite" pfx:ident sfx:ident optT:ident dec:ident
    partialIff:ident bridgePfx:ident pinPfx:ident R:ident : command => do
  let mk (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pfx.getId.toString ++ k ++ sfx.getId.toString))
  let br (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (bridgePfx.getId.toString ++ k ++ "_iff"))
  let pn (k : String) := Lean.mkIdent (Lean.Name.mkStr1 (pinPfx.getId.toString ++ k ++ sfx.getId.toString))
  let rOp (k : String) := Lean.mkIdent (R.getId ++ Lean.Name.mkStr1 k)
  let decF := Lean.mkIdent (`NondetFloatCore.Bits ++ dec.getId)
  let ofRatF := Lean.mkIdent (optT.getId ++ `ofRat?)
  let ofOptF := Lean.mkIdent (optT.getId ++ `WP.ofOption)
  `(
    theorem $(mk "ofRat") {f : Format} (q y : Rat) : (∃ x : $optT f, $ofRatF f q = some x ∧ x.val = y) ↔ $(rOp "ofRat") (f := f) q (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "ofRat") q _).symm.trans ($(pn "ofRat") q y))
    theorem $(mk "add") {f : Format} (a b : $optT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (y : Rat) : (∃ x : $optT f, a.add b = some x ∧ x.val = y) ↔ $(rOp "add") ba bb (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "add") a b ba bb ha hb _).symm.trans ($(pn "add") ha hb y))
    theorem $(mk "sub") {f : Format} (a b : $optT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (y : Rat) : (∃ x : $optT f, a.sub b = some x ∧ x.val = y) ↔ $(rOp "sub") ba bb (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "sub") a b ba bb ha hb _).symm.trans ($(pn "sub") ha hb y))
    theorem $(mk "mul") {f : Format} (a b : $optT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (y : Rat) : (∃ x : $optT f, a.mul b = some x ∧ x.val = y) ↔ $(rOp "mul") ba bb (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "mul") a b ba bb ha hb _).symm.trans ($(pn "mul") ha hb y))
    theorem $(mk "div") {f : Format} (a b : $optT f) (ba bb : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (y : Rat) : (∃ x : $optT f, a.div b = some x ∧ x.val = y) ↔ $(rOp "div") ba bb (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "div") a b ba bb ha hb _).symm.trans ($(pn "div") ha hb y))
    theorem $(mk "fma") {f : Format} (a b c : $optT f) (ba bb bc : Bits f) (ha : $decF ba = some a.val) (hb : $decF bb = some b.val) (hc : $decF bc = some c.val) (y : Rat) : (∃ x : $optT f, a.fma b c = some x ∧ x.val = y) ↔ $(rOp "fma") ba bb bc (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "fma") a b c ba bb bc ha hb hc _).symm.trans ($(pn "fma") ha hb hc y))
    theorem $(mk "sqrt") {f : Format} (a : $optT f) (ba : Bits f) (ha : $decF ba = some a.val) (y : Rat) : (∃ x : $optT f, a.sqrt = some x ∧ x.val = y) ↔ $(rOp "sqrt") ba (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "sqrt") a ba ha _).symm.trans ($(pn "sqrt") ha y))
    theorem $(mk "convert") {src dst : Format} (a : $optT src) (ba : Bits src) (ha : $decF ba = some a.val) (y : Rat) : (∃ x : $optT dst, a.convert dst = some x ∧ x.val = y) ↔ $(rOp "convert") (dst := dst) ba (fun r => $decF r = some y) :=
      ($partialIff _ y).symm.trans (($(br "convert") a ba ha _).symm.trans ($(pn "convert") ha y))
    theorem $(mk "toInt") {f : Format} (signed : Bool) {w : Nat} (hw : w ≠ 0) (a : $optT f) (ba : Bits f) (ha : $decF ba = some a.val) (r : BitVec w) : a.toInt? signed w = some r ↔ $(rOp "toInt") signed w ba (· = r) := by
      rw [← $(pn "toInt") signed hw ha r, $(br "toInt") signed w a ba ha]
      cases a.toInt? signed w <;> (unfold $ofOptF; simp [eq_comm])
  )

/-! ### `NondetExactNormalFloat ↔ NondetNormalFloat` (Pinning `fun r => r.toNormalRat? = some y`) -/

private theorem exactNormal_pin_toNormalRat?_iff {f : Format} (q y : Rat) :
    NondetExactNormalFloat.pin f q (fun r => r.toNormalRat? = some y) ↔ NormalRep f q ∧ q = y :=
  ⟨fun ⟨⟨r, hr⟩, hQ⟩ => ⟨⟨r, hr⟩, Option.some.inj (hr.symm.trans (hQ r hr))⟩,
   fun ⟨hn, hqy⟩ => ⟨hn, fun _ hr => hqy ▸ hr⟩⟩

exact_pin_iff_suite exactNormal_ _iff_normal NondetExactNormalFloat NondetNormalFloat
  toNormalRat? toNormalRat? bits_neg_toNormalRat?
  (fun q y => (exactNormal_pin_toNormalRat?_iff q y).trans (normal_rounds_unique_iff q (some false) y).symm)
  (fun ha hb y => ⟨exactNormal_imp_normal_add _ _ _, fun h => by
    have h1 := h _ _ ((inVal_of_toNormalRat? ha).mpr rfl) ((inVal_of_toNormalRat? hb).mpr rfl)
    exact ⟨_, _, ha, hb, (exactNormal_pin_toNormalRat?_iff _ y).mpr ((normal_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun ha hb y => ⟨exactNormal_imp_normal_mul _ _ _, fun h => by
    have h1 := h _ _ ((inVal_of_toNormalRat? ha).mpr rfl) ((inVal_of_toNormalRat? hb).mpr rfl)
    exact ⟨_, _, ha, hb, (exactNormal_pin_toNormalRat?_iff _ y).mpr ((normal_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun {f _ _ _ _} ha hb y => ⟨exactNormal_imp_normal_div _ _ _, fun h => by
    have ⟨hb0, h1⟩ := div_pin_rev (not_qnan_toNormalRat? f y) (fun _ hs => by rw [bits_toNormalRat?_inf] at hs; cases hs)
      id (fun _ => id) (h _ _ ((inVal_of_toNormalRat? ha).mpr rfl) ((inVal_of_toNormalRat? hb).mpr rfl))
    exact ⟨_, _, ha, hb, hb0, (exactNormal_pin_toNormalRat?_iff _ y).mpr ((normal_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun hx hy hz out => ⟨exactNormal_imp_normal_fma _ _ _ _, fun h => by
    have h1 := h _ _ _ ((inVal_of_toNormalRat? hx).mpr rfl) ((inVal_of_toNormalRat? hy).mpr rfl) ((inVal_of_toNormalRat? hz).mpr rfl)
    exact ⟨_, _, _, hx, hy, hz, (exactNormal_pin_toNormalRat?_iff _ out).mpr ((normal_rounds_unique_iff _ _ out).mp h1)⟩⟩)
  (fun {f _ _} ha y => ⟨exactNormal_imp_normal_sqrt _ _, fun h => by
    obtain ⟨y', hy0, hsq, hyn, rfl⟩ := sqrt_pin_rev (bits_toNormalRat?_eq_some_imp_toRat? ha) (normalRep_zero f)
      (not_qnan_toNormalRat? f y) (fun h1 => ((normal_rounds_unique_iff _ _ y).mp h1).2.symm)
      (fun hp h1 => let ⟨hlo, hhi⟩ := normal_pos_bounds ha hp; (normal_sqrtRounds_unique_iff hlo hhi y).mp h1)
      id (h _ ((inVal_of_toNormalRat? ha).mpr rfl))
    exact ⟨_, y', ha, hy0, hsq, hyn, fun _ hr => hr⟩⟩)
  (fun ha y => ⟨exactNormal_imp_normal_convert _ _, fun h =>
    ⟨_, ha, (exactNormal_pin_toNormalRat?_iff _ y).mpr ((normal_rounds_unique_iff _ _ y).mp (h _ ((inVal_of_toNormalRat? ha).mpr rfl)))⟩⟩)
  (fun _ _ hw _ _ ha _ => ⟨exactNormal_imp_normal_toInt _ _ _ _, fun h =>
    let ⟨t, ht, hin, hbv⟩ := toInt_unique_of_dyn hw (h _ ((inVal_of_toNormalRat? ha).mpr rfl))
    ⟨t, ht.symm ▸ ha, hin, hbv⟩⟩)

/-! ### `ExactNormalFloat ↔ NondetNormalFloat` (Option-Level Exact-Pinning `↔`) -/

private theorem exactNormalPartial_toNormalRat?_iff {f : Format} (o : Option (ExactNormalFloat f))
    (y : Rat) :
    exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption o) (fun r => r.toNormalRat? = some y) ↔
    ∃ x : ExactNormalFloat f, o = some x ∧ x.val = y := by
  cases o with
  | none => simp [exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption]
  | some x =>
    simp only [exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption, Option.some.injEq, exists_eq_left']
    exact ⟨fun hQ => by obtain ⟨r, hr⟩ := (exactNormal_representable_iff f x.val).mp x.exact
                        exact Option.some.inj (hr.symm.trans (hQ r hr)),
           fun h _ hr => h ▸ hr⟩

opt_pin_iff_suite optExactNormal_ _iff_normal ExactNormalFloat toNormalRat?
  exactNormalPartial_toNormalRat?_iff exactNormal_ exactNormal_ NondetNormalFloat

/-! ### `NondetExactNormalFloat ↔ NondetMaybeFlushFloat` (Pinning `fun r => r.toRat? = some y`) -/

private theorem exactNormal_pin_toRat?_iff {f : Format} (q y : Rat) :
    NondetExactNormalFloat.pin f q (fun r => r.toRat? = some y) ↔ NormalRep f q ∧ q = y :=
  ⟨fun ⟨⟨r, hr⟩, hQ⟩ => ⟨⟨r, hr⟩, Option.some.inj ((bits_toNormalRat?_eq_some_imp_toRat? hr).symm.trans (hQ r hr))⟩,
   fun ⟨hn, hqy⟩ => ⟨hn, fun _ hr => bits_toNormalRat?_eq_some_imp_toRat? (hqy ▸ hr)⟩⟩

exact_pin_iff_suite exactNormal_ _iff_maybeFlush NondetExactNormalFloat NondetMaybeFlushFloat
  toNormalRat? toRat? bits_neg_toNormalRat?
  (fun q y => (exactNormal_pin_toRat?_iff q y).trans (maybeFlush_rounds_unique_iff q (some false) y).symm)
  (fun ha hb y => ⟨fun h => normal_imp_maybeFlush_add _ _ _ (exactNormal_imp_normal_add _ _ _ h), fun h => by
    have h1 := h false; simp only [bits_flush_false, val_of_norm ha, val_of_norm hb] at h1
    exact ⟨_, _, ha, hb, (exactNormal_pin_toRat?_iff _ y).mpr ((maybeFlush_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun ha hb y => ⟨fun h => normal_imp_maybeFlush_mul _ _ _ (exactNormal_imp_normal_mul _ _ _ h), fun h => by
    have h1 := h false; simp only [bits_flush_false, val_of_norm ha, val_of_norm hb] at h1
    exact ⟨_, _, ha, hb, (exactNormal_pin_toRat?_iff _ y).mpr ((maybeFlush_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun {f _ _ _ _} ha hb y => ⟨fun h => normal_imp_maybeFlush_div _ _ _ (exactNormal_imp_normal_div _ _ _ h), fun h => by
    have h1 := h false; simp only [bits_flush_false, val_of_norm ha, val_of_norm hb] at h1
    have ⟨hb0, h2⟩ := div_pin_rev (not_qnan_toRat? f y) (fun _ hs => by rw [bits_toRat?_inf] at hs; cases hs) id (fun _ => id) h1
    exact ⟨_, _, ha, hb, hb0, (exactNormal_pin_toRat?_iff _ y).mpr ((maybeFlush_rounds_unique_iff _ _ y).mp h2)⟩⟩)
  (fun hx hy hz out => ⟨fun h => normal_imp_maybeFlush_fma _ _ _ _ (exactNormal_imp_normal_fma _ _ _ _ h), fun h => by
    have h1 := h false; simp only [bits_flush_false, val_of_norm hx, val_of_norm hy, val_of_norm hz] at h1
    exact ⟨_, _, _, hx, hy, hz, (exactNormal_pin_toRat?_iff _ out).mpr ((maybeFlush_rounds_unique_iff _ _ out).mp h1)⟩⟩)
  (fun {f _ _} ha y => ⟨fun h => normal_imp_maybeFlush_sqrt _ _ (exactNormal_imp_normal_sqrt _ _ h), fun h => by
    have h1 := h false; rw [bits_flush_false, val_of_norm ha] at h1
    obtain ⟨y', hy0, hsq, hyn, rfl⟩ := sqrt_pin_rev (bits_toNormalRat?_eq_some_imp_toRat? ha) (normalRep_zero f)
      (not_qnan_toRat? f y) (fun h2 => ((maybeFlush_rounds_unique_iff _ _ y).mp h2).2.symm)
      (fun hp h2 => let ⟨hlo, hhi⟩ := normal_pos_bounds ha hp; (maybeFlush_sqrtRounds_unique_iff hlo hhi y).mp h2)
      id h1
    exact ⟨_, y', ha, hy0, hsq, hyn, fun _ hr => bits_toNormalRat?_eq_some_imp_toRat? hr⟩⟩)
  (fun ha y => ⟨fun h => normal_imp_maybeFlush_convert _ _ (exactNormal_imp_normal_convert _ _ h), fun h => by
    have h1 := h false; rw [bits_flush_false, val_of_norm ha] at h1
    exact ⟨_, ha, (exactNormal_pin_toRat?_iff _ y).mpr ((maybeFlush_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun _ _ hw _ _ ha _ => ⟨fun h => normal_imp_maybeFlush_toInt _ _ _ _ (exactNormal_imp_normal_toInt _ _ _ _ h), fun h => by
    have h0 := h false; rw [bits_flush_false, bits_toNormalRat?_eq_some_imp_toRat? ha] at h0
    let ⟨t, ht, hin, hbv⟩ := toInt_unique_of_dyn hw h0; exact ⟨t, ht.symm ▸ ha, hin, hbv⟩⟩)

/-! ### `NondetExactFloat ↔ NondetFloat` (Pinning `fun r => r.toRat? = some y`) -/

private theorem exact_pin_toRat?_iff {f : Format} (q y : Rat) :
    NondetExactFloat.pin f q (fun r => r.toRat? = some y) ↔ Representable f q ∧ q = y :=
  ⟨fun ⟨⟨r, hr⟩, hQ⟩ => ⟨⟨r, hr⟩, Option.some.inj (hr.symm.trans (hQ r hr))⟩,
   fun ⟨hrep, hqy⟩ => ⟨hrep, fun _ hr => hqy ▸ hr⟩⟩

exact_pin_iff_suite exact_ _iff_float NondetExactFloat NondetFloat
  toRat? toRat? bits_neg_toRat?
  (fun q y => (exact_pin_toRat?_iff q y).trans (float_rounds_unique_iff q (some false) y).symm)
  (fun ha hb y => ⟨exact_imp_float_add _ _ _, fun h => by
    unfold NondetFloat.add at h; rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb] at h
    exact ⟨_, _, ha, hb, (exact_pin_toRat?_iff _ y).mpr ((float_rounds_unique_iff _ _ y).mp h)⟩⟩)
  (fun ha hb y => ⟨exact_imp_float_mul _ _ _, fun h => by
    unfold NondetFloat.mul at h; rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb] at h
    exact ⟨_, _, ha, hb, (exact_pin_toRat?_iff _ y).mpr ((float_rounds_unique_iff _ _ y).mp h)⟩⟩)
  (fun {f _ _ _ _} ha hb y => ⟨exact_imp_float_div _ _ _, fun h => by
    unfold NondetFloat.div at h; rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb] at h
    have ⟨hb0, h1⟩ := div_pin_rev (not_qnan_toRat? f y) (fun _ hs => by rw [bits_toRat?_inf] at hs; cases hs) id (fun _ => id) h
    exact ⟨_, _, ha, hb, hb0, (exact_pin_toRat?_iff _ y).mpr ((float_rounds_unique_iff _ _ y).mp h1)⟩⟩)
  (fun hx hy hz out => ⟨exact_imp_float_fma _ _ _ _, fun h => by
    unfold NondetFloat.fma at h
    rw [bits_toRat?_eq_some_iff.mp hx, bits_toRat?_eq_some_iff.mp hy, bits_toRat?_eq_some_iff.mp hz] at h
    exact ⟨_, _, _, hx, hy, hz, (exact_pin_toRat?_iff _ out).mpr ((float_rounds_unique_iff _ _ out).mp h)⟩⟩)
  (fun {f a qa} ha y => ⟨exact_imp_float_sqrt _ _, fun h => by
    unfold NondetFloat.sqrt at h; rw [bits_toRat?_eq_some_iff.mp ha] at h
    obtain ⟨y', hy0, hsq, hyrep, rfl⟩ := sqrt_pin_rev ha (representable_zero f) (not_qnan_toRat? f y)
      (fun h1 => ((float_rounds_unique_iff _ _ y).mp h1).2.symm)
      (fun hp h1 => by
        have hhi := representable_abs_le_maxFinite ⟨a, ha⟩
        rw [Rat.abs_of_nonneg (Rat.le_of_lt hp)] at hhi
        exact (float_sqrtRounds_unique_iff hp hhi y).mp h1) id h
    exact ⟨_, y', ha, hy0, hsq, hyrep, fun _ hr => hr⟩⟩)
  (fun ha y => ⟨exact_imp_float_convert _ _, fun h => by
    unfold NondetFloat.convert at h; rw [bits_toRat?_eq_some_iff.mp ha] at h
    exact ⟨_, ha, (exact_pin_toRat?_iff _ y).mpr ((float_rounds_unique_iff _ _ y).mp h)⟩⟩)
  (fun _ _ hw _ _ ha _ => ⟨exact_imp_float_toInt _ _ _ _, fun h => by
    unfold NondetFloat.toInt NondetFloat.toIntBy at h; rw [ha] at h
    let ⟨t, ht, hin, hbv⟩ := toInt_unique_of_dyn hw h; exact ⟨t, ht.symm ▸ ha, hin, hbv⟩⟩)

/-! ### `ExactFloat ↔ NondetFloat` (Option-Level Exact-Pinning `↔`) -/

private theorem exactPartial_toRat?_iff {f : Format} (o : Option (ExactFloat f)) (y : Rat) :
    exactPartialToBitsWP (ExactFloat.WP.ofOption o) (fun r => r.toRat? = some y) ↔
    ∃ x : ExactFloat f, o = some x ∧ x.val = y := by
  cases o with
  | none => simp [exactPartialToBitsWP, ExactFloat.WP.ofOption]
  | some x =>
    simp only [exactPartialToBitsWP, ExactFloat.WP.ofOption, Option.some.injEq, exists_eq_left']
    exact ⟨fun hQ => by obtain ⟨r, hr⟩ := (exact_representable_iff f x.val).mp x.exact
                        exact Option.some.inj (hr.symm.trans (hQ r hr)),
           fun h _ hr => h ▸ hr⟩

opt_pin_iff_suite optExact_ _iff_float ExactFloat toRat?
  exactPartial_toRat?_iff exact_ exact_ NondetFloat

/-! ## Section 9: Normal-Range Exact Agreement (`NondetNormalFloat ↔ NondetMaybeFlushFloat`) -/

theorem normal_rounds_iff_maybeFlush_of_normal {f : Format} {q : Rat} {zs : Option Bool}
    (hq : q = 0 ∨ minNormal f ≤ q.abs) (r : Bits f) :
    NondetNormalFloat.Rounds f q zs r ↔ NondetMaybeFlushFloat.Rounds f q zs r := by
  refine ⟨fun hr => ?_, maybeFlush_rounds_imp_normal⟩
  unfold NondetNormalFloat.Rounds at hr
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal
  cases hn : r.normVal? with
  | none =>
    rw [hn] at hr; rcases hq with rfl | _ <;> cases r.sign <;> simp at hr <;> grind [Rat.abs]
  | some v =>
    rw [hn] at hr; rw [bits_val_of_normVal?_eq_some hn]
    cases v with
    | nan | inf _ => exact hr
    | fin _ rv =>
      refine ⟨hr.1, Or.inl fun y hy => ?_⟩
      by_cases hny : NormalRep f y
      · exact hr.2 y hny
      · have := subnormal_rep_lt_afterTiny hy hny; have := afterTinyBound_lt_minNormal f
        rcases hq with rfl | hge
        · have := bracketsOn_exact hr.2 (normalRep_zero f) Rat.le_refl Rat.le_refl; subst this; exact ⟨id, id⟩
        · rcases Rat.le_total (a := 0) (b := q) with hqp | hqn
          · have := (hr.2 (minNormal f) (normalRep_minNormal f false)).1 (by rwa [Rat.abs_of_nonneg hqp] at hge)
            exact ⟨fun _ => by grind [Rat.abs], fun _ => by grind [Rat.abs]⟩
          · have := (hr.2 (-minNormal f) (normalRep_minNormal f true)).2 (by rw [Rat.abs_of_nonpos hqn] at hge; grind)
            exact ⟨fun _ => by grind [Rat.abs], fun _ => by grind [Rat.abs]⟩

theorem normal_sqrtRounds_iff_maybeFlush_of_normal {f : Format} {x : Rat}
    (hx : x = 0 ∨ minNormal f * minNormal f ≤ x) (r : Bits f) :
    NondetNormalFloat.SqrtRounds f x r ↔ NondetMaybeFlushFloat.SqrtRounds f x r := by
  refine ⟨fun hr => ?_, maybeFlush_sqrtRounds_imp_normal⟩
  unfold NondetNormalFloat.SqrtRounds at hr
  cases hn : r.normVal? with
  | none => rw [hn] at hr; rcases hx with rfl | _ <;> grind
  | some v =>
    rw [hn] at hr; cases v with
    | fin s rv =>
      cases s with
      | true => exact hr.elim
      | false =>
        refine ⟨rv, bits_val_of_normVal?_eq_some hn, ?_⟩
        rcases hx with rfl | hge
        · right
          have hrv0 := bracketsOn_exact hr (normalRep_zero f) (Or.inl Rat.le_refl) ⟨Rat.le_refl, by rw [Rat.zero_mul]; exact Rat.le_refl⟩
          exact ⟨hrv0, Rat.mul_pos (minNormal_pos f) (minNormal_pos f)⟩
        · left; have := (hr (minNormal f) (normalRep_minNormal f false)).1 (Or.inr hge)
          intro y hy; by_cases hny : NormalRep f y
          · exact hr y hny
          · have hyabs := subnormal_rep_lt_afterTiny hy hny; have := afterTinyBound_lt_minNormal f
            refine ⟨fun _ => by grind [Rat.abs], fun ⟨hy0, _⟩ => ?_⟩
            have hylt : y < minNormal f := by rw [Rat.abs_of_nonneg hy0] at hyabs; grind
            have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hylt) hy0
            have := Rat.mul_lt_mul_of_pos_right hylt (minNormal_pos f); grind
    | _ => exact hr.elim

theorem normal_ofRat_iff_maybeFlush {f : Format} {q : Rat}
    (hq : q = 0 ∨ minNormal f ≤ q.abs) (Q : Bits f → Prop) :
    NondetNormalFloat.ofRat (f := f) q Q ↔ NondetMaybeFlushFloat.ofRat (f := f) q Q :=
  ⟨normal_imp_maybeFlush_ofRat q Q, fun h r hr => h r ((normal_rounds_iff_maybeFlush_of_normal hq r).mp hr)⟩

/-- For every integer `n`, `NondetNormalFloat.ofInt n` and `NondetMaybeFlushFloat.ofInt n`
agree unconditionally (for EVERY `Q`)! -/
theorem normal_ofInt_iff_maybeFlush {f : Format} (n : Int) (Q : Bits f → Prop) :
    NondetNormalFloat.ofInt (f := f) n Q ↔ NondetMaybeFlushFloat.ofInt (f := f) n Q := by
  apply normal_ofRat_iff_maybeFlush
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

section NormalRangeBin
variable {f : Format} {a b : Bits f} {qa qb : Rat}
  (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
include ha hb

theorem normal_add_iff_maybeFlush
    (hres : qa + qb = 0 ∨ minNormal f ≤ (qa + qb).abs) (Q : Bits f → Prop) :
    NondetNormalFloat.add a b Q ↔ NondetMaybeFlushFloat.add a b Q := by
  refine ⟨normal_imp_maybeFlush_add a b Q, fun h va vb hva hvb => ?_⟩
  rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb, val_add_fin_fin]
  have hd := h false; simp only [bits_flush_false] at hd; rw [val_of_norm ha, val_of_norm hb, val_add_fin_fin] at hd
  exact fun r hr => hd r ((normal_rounds_iff_maybeFlush_of_normal hres r).mp hr)

theorem normal_sub_iff_maybeFlush
    (hres : qa - qb = 0 ∨ minNormal f ≤ (qa - qb).abs) (Q : Bits f → Prop) :
    NondetNormalFloat.sub a b Q ↔ NondetMaybeFlushFloat.sub a b Q :=
  normal_add_iff_maybeFlush ha (bits_neg_toNormalRat? hb) (by simpa [Rat.sub_eq_add_neg] using hres) Q

theorem normal_mul_iff_maybeFlush
    (hres : qa * qb = 0 ∨ minNormal f ≤ (qa * qb).abs) (Q : Bits f → Prop) :
    NondetNormalFloat.mul a b Q ↔ NondetMaybeFlushFloat.mul a b Q := by
  refine ⟨normal_imp_maybeFlush_mul a b Q, fun h va vb hva hvb => ?_⟩
  dsimp only; rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb, val_mul_fin_fin]
  have hd := h false; simp only [bits_flush_false] at hd; rw [val_of_norm ha, val_of_norm hb, val_mul_fin_fin] at hd
  exact fun r hr => hd r ((normal_rounds_iff_maybeFlush_of_normal hres r).mp hr)

theorem normal_nmul_iff_maybeFlush
    (hres : (-qa) * qb = 0 ∨ minNormal f ≤ ((-qa) * qb).abs) (Q : Bits f → Prop) :
    NondetNormalFloat.nmul a b Q ↔ NondetMaybeFlushFloat.nmul a b Q :=
  normal_mul_iff_maybeFlush (bits_neg_toNormalRat? ha) hb hres Q

theorem normal_div_iff_maybeFlush
    (hres : qb = 0 ∨ qa / qb = 0 ∨ minNormal f ≤ (qa / qb).abs) (Q : Bits f → Prop) :
    NondetNormalFloat.div a b Q ↔ NondetMaybeFlushFloat.div a b Q := by
  refine ⟨normal_imp_maybeFlush_div a b Q, fun h va vb hva hvb => ?_⟩
  dsimp only; rw [(inVal_of_toNormalRat? ha).mp hva, (inVal_of_toNormalRat? hb).mp hvb]
  have hd := h false; simp only [bits_flush_false] at hd; rw [val_of_norm ha, val_of_norm hb] at hd
  by_cases hb0 : qb = 0
  · unfold Val.div at hd ⊢; simp only [hb0, ↓reduceIte] at hd ⊢
    by_cases ha0 : qa = 0 <;> simp only [ha0, ↓reduceIte] at hd ⊢ <;> exact hd
  · rw [val_div_fin_fin hb0] at hd ⊢
    exact fun r hr => hd r ((normal_rounds_iff_maybeFlush_of_normal (hres.resolve_left hb0) r).mp hr)
end NormalRangeBin

theorem normal_fma_iff_maybeFlush {f : Format} {x y z : Bits f} {qx qy qz : Rat}
    (hx : x.toNormalRat? = some qx) (hy : y.toNormalRat? = some qy)
    (hz : z.toNormalRat? = some qz)
    (hres : qx * qy + qz = 0 ∨ minNormal f ≤ (qx * qy + qz).abs) (Q : Bits f → Prop) :
    NondetNormalFloat.fma x y z Q ↔ NondetMaybeFlushFloat.fma x y z Q := by
  refine ⟨normal_imp_maybeFlush_fma x y z Q, fun h vx vy vz hvx hvy hvz => ?_⟩
  dsimp only
  rw [(inVal_of_toNormalRat? hx).mp hvx, (inVal_of_toNormalRat? hy).mp hvy,
    (inVal_of_toNormalRat? hz).mp hvz, val_mul_fin_fin, val_add_fin_fin]
  have hd := h false; simp only [bits_flush_false] at hd
  rw [val_of_norm hx, val_of_norm hy, val_of_norm hz, val_mul_fin_fin, val_add_fin_fin] at hd
  exact fun r hr => hd r ((normal_rounds_iff_maybeFlush_of_normal hres r).mp hr)

/-- For EVERY non-subnormal input `a` (normal, zero, `±∞`, or `NaN`), `NondetNormalFloat.sqrt a`
and `NondetMaybeFlushFloat.sqrt a` agree for EVERY `Q` (no separate result condition needed)! -/
theorem normal_sqrt_iff_maybeFlush {f : Format} {a : Bits f} (ha : a.isSubnormal = false)
    (Q : Bits f → Prop) :
    NondetNormalFloat.sqrt a Q ↔ NondetMaybeFlushFloat.sqrt a Q := by
  refine ⟨normal_imp_maybeFlush_sqrt a Q, fun h va hva => ?_⟩
  have hnv := bits_normVal?_of_not_subnormal ha
  rw [(inVal_of_normVal?_eq_some hnv).mp hva]
  have hd := h false; rw [bits_flush_false] at hd
  cases hv : a.val with
  | nan => rw [hv] at hd; exact hd
  | inf s => rw [hv] at hd; cases s <;> exact hd
  | fin s qa =>
    rw [hv] at hd; by_cases hq0 : qa = 0
    · simp only [Val.sqrt, hq0, ↓reduceIte] at hd ⊢
      exact fun r hr => hd r ((normal_rounds_iff_maybeFlush_of_normal (Or.inl rfl) r).mp hr)
    · cases s with
      | true => simp only [Val.sqrt, hq0, ↓reduceIte] at hd ⊢; exact hd
      | false =>
        simp only [Val.sqrt, hq0, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        have htn : a.toNormalRat? = some qa := by simp [Bits.toNormalRat?, hnv, hv]
        have hpos : 0 ≤ qa := by
          simpa [bits_val_sign_eq hv] using bits_toRat?_sign_bound (bits_toNormalRat?_eq_some_imp_toRat? htn)
        have hge : minNormal f ≤ qa := by
          rcases bits_normal_zero_or_ge_minNormal htn with h0 | hge
          · exact absurd h0 hq0
          · rwa [Rat.abs_of_nonneg hpos] at hge
        have hsq_le : minNormal f * minNormal f ≤ qa := by
          have := Rat.mul_le_mul_of_nonneg_left (minNormal_le_one f) (Rat.le_of_lt (minNormal_pos f)); grind
        exact fun r hr => hd r ((normal_sqrtRounds_iff_maybeFlush_of_normal (Or.inr hsq_le) r).mp hr)

theorem normal_convert_iff_maybeFlush {src dst : Format} {a : Bits src} {qa : Rat}
    (ha : a.toNormalRat? = some qa) (hres : qa = 0 ∨ minNormal dst ≤ qa.abs)
    (Q : Bits dst → Prop) :
    NondetNormalFloat.convert a Q ↔ NondetMaybeFlushFloat.convert a Q := by
  refine ⟨normal_imp_maybeFlush_convert a Q, fun h va hva => ?_⟩
  rw [(inVal_of_toNormalRat? ha).mp hva]
  have hd := h false; rw [bits_flush_false, val_of_norm ha] at hd
  exact fun r hr => hd r ((normal_rounds_iff_maybeFlush_of_normal hres r).mp hr)

theorem normal_compare_iff_maybeFlush {f : Format} {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Option Ordering → Prop) :
    NondetNormalFloat.compare a b Q ↔ NondetMaybeFlushFloat.compare a b Q := by
  refine ⟨normal_imp_maybeFlush_compare a b Q, fun h va vb hva hvb => ?_⟩
  rw [(inVal_of_normVal?_eq_some (bits_normVal?_of_not_subnormal ha)).mp hva,
      (inVal_of_normVal?_eq_some (bits_normVal?_of_not_subnormal hb)).mp hvb]
  simpa [bits_flush_false] using h false

theorem normal_cmpPred_iff_maybeFlush {f : Format} (p : CmpPred) {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bool → Prop) :
    NondetNormalFloat.cmpPred p a b Q ↔ NondetMaybeFlushFloat.cmpPred p a b Q :=
  normal_compare_iff_maybeFlush ha hb _

theorem normal_toIntBy_iff_maybeFlush {f : Format} (rnd : IntRnd) (signed : Bool) (w : Nat)
    {a : Bits f} (ha : a.isSubnormal = false) (Q : BitVec w → Prop) :
    NondetNormalFloat.toIntBy rnd signed w a Q ↔ NondetMaybeFlushFloat.toIntBy rnd signed w a Q := by
  refine ⟨normal_imp_maybeFlush_toIntBy rnd signed w a Q, fun h va hva => ?_⟩
  rw [(inVal_of_normVal?_eq_some (bits_normVal?_of_not_subnormal ha)).mp hva]
  have hd := h false; dsimp only at hd; rw [bits_flush_false] at hd; unfold Bits.toRat? at hd
  cases hv : a.val <;> rw [hv] at hd <;> exact hd

theorem normal_toInt_iff_maybeFlush {f : Format} (signed : Bool) (w : Nat)
    {a : Bits f} (ha : a.isSubnormal = false) (Q : BitVec w → Prop) :
    NondetNormalFloat.toInt signed w a Q ↔ NondetMaybeFlushFloat.toInt signed w a Q :=
  normal_toIntBy_iff_maybeFlush .dyn signed w ha Q

theorem normal_toIntTrunc_iff_maybeFlush {f : Format} (signed : Bool) (w : Nat)
    {a : Bits f} (ha : a.isSubnormal = false) (Q : BitVec w → Prop) :
    NondetNormalFloat.toIntTrunc signed w a Q ↔ NondetMaybeFlushFloat.toIntTrunc signed w a Q :=
  normal_toIntBy_iff_maybeFlush .trunc signed w ha Q

theorem normal_minMax_iff_maybeFlush {f : Format} (max : Bool) (key : Bits f → Bits f)
    (hkey : ∀ x : Bits f, x.isSubnormal = false → (key x).isSubnormal = false)
    {a b : Bits f} (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) :
    NondetNormalFloat.minMax max key a b Q ↔ NondetMaybeFlushFloat.minMax max key a b Q := by
  refine ⟨normal_imp_maybeFlush_minMax max key a b Q, fun h d => ?_⟩
  have hd := h d; rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb] at hd ⊢
  exact minMaxCore_mono (fun _ hcmp => (normal_compare_iff_maybeFlush (hkey a ha) (hkey b hb) _).mpr fun _ => by
    simpa [bits_flush_of_not_subnormal (hkey a ha), bits_flush_of_not_subnormal (hkey b hb)] using hcmp) hd

theorem normal_minMaxNum_iff_maybeFlush {f : Format} (max : Bool) (key : Bits f → Bits f)
    (hkey : ∀ x : Bits f, x.isSubnormal = false → (key x).isSubnormal = false)
    {a b : Bits f} (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) :
    NondetNormalFloat.minMaxNum max key a b Q ↔ NondetMaybeFlushFloat.minMaxNum max key a b Q := by
  refine ⟨normal_imp_maybeFlush_minMaxNum max key a b Q, fun h d => ?_⟩
  have hd := h d; rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb] at hd ⊢
  exact minMaxNumCore_mono (fun _ hcmp => (normal_compare_iff_maybeFlush (hkey a ha) (hkey b hb) _).mpr fun _ => by
    simpa [bits_flush_of_not_subnormal (hkey a ha), bits_flush_of_not_subnormal (hkey b hb)] using hcmp) hd

theorem normal_minMaxSSE_iff_maybeFlush {f : Format} (max : Bool) {a b : Bits f}
    (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) (Q : Bits f → Prop) :
    NondetNormalFloat.minMaxSSE max a b Q ↔ NondetMaybeFlushFloat.minMaxSSE max a b Q := by
  refine ⟨normal_imp_maybeFlush_minMaxSSE max a b Q, fun h d => ?_⟩
  have hd := h d; rw [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb] at hd ⊢
  exact (normal_compare_iff_maybeFlush ha hb _).mpr fun _ => by
    simpa [bits_flush_of_not_subnormal ha, bits_flush_of_not_subnormal hb, NondetFloatCore.minMaxSSECore] using hd

/-! ## Section 10: All Strict Separation / Non-Arrow Counterexamples (Every IEEE `Format`) -/

private theorem two_pow_mod_three_ne_zero : ∀ k : Nat, 2 ^ k % 3 ≠ 0
  | 0 => by decide
  | k + 1 => by have := two_pow_mod_three_ne_zero k; rw [Nat.pow_succ]; omega

private theorem not_rep_one_third (f : Format) : ¬ Representable f ((1 : Rat) / 3) := fun h => by
  obtain ⟨m, e, _, _, _, hq⟩ := (exact_representable_iff f _).mpr h
  have h3 : (3 : Rat) * ((1 : Rat) / 3) = 1 := by rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 3 (by decide)]
  by_cases he : 0 ≤ e
  · let k := e.toNat; have hek : e = (k : Int) := by omega
    rw [hek, Rat.zpow_natCast] at hq
    have hcast : ((3 * (m * (2 ^ k : Nat)) : Int) : Rat) = ((1 : Int) : Rat) := by
      have h2 : (2 : Rat) ^ k = ((2 ^ k : Nat) : Rat) := (Rat.natCast_pow 2 k).symm
      rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, ← h2, ← hq]; exact h3
    have := Rat.intCast_inj.mp hcast; omega
  · let k := (-e).toNat; have hek : e = -(k : Int) := by omega
    rw [hek, Rat.zpow_neg, Rat.zpow_natCast] at hq
    have hinv := Rat.inv_mul_cancel ((2 : Rat) ^ k) (Rat.ne_of_gt (Rat.pow_pos (by decide : (0 : Rat) < 2)))
    have hmul : (((2 ^ k : Nat) : Int) : Rat) = ((3 * m : Int) : Rat) := by
      rw [Rat.intCast_natCast, Rat.natCast_pow, Rat.intCast_mul]
      calc (2 : Rat) ^ k = (3 : Rat) * ((1 : Rat) / 3) * (2 : Rat) ^ k := by rw [h3, Rat.one_mul]
        _ = (3 : Rat) * ((m : Rat) * ((2 : Rat) ^ k)⁻¹) * (2 : Rat) ^ k := by rw [hq]
        _ = (3 : Rat) * (m : Rat) * (((2 : Rat) ^ k)⁻¹ * (2 : Rat) ^ k) := by grind
        _ = (3 : Rat) * (m : Rat) := by rw [hinv, Rat.mul_one]
    have := Rat.intCast_inj.mp hmul; have := two_pow_mod_three_ne_zero k; omega

private theorem normalRep_three (f : Format) : NormalRep f 3 := by
  refine (exactNormal_representable_iff f 3).mp ⟨?_, Or.inr ?_⟩
  · have := bias_pos f; have := f.hm
    have h2 : 2 ^ f.mantissaBits = 4 * 2 ^ (f.mantissaBitsWithoutImplicit - 1) := by
      rw [two_pow_mantBits]
      have : 2 ^ f.mantissaBitsWithoutImplicit = 2 * 2 ^ (f.mantissaBitsWithoutImplicit - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    refine ⟨((3 * 2 ^ (f.mantissaBitsWithoutImplicit - 1) : Nat) : Int), 1 - (f.mantissaBitsWithoutImplicit : Int),
      by rw [Int.natAbs_natCast, h2]; have := Nat.two_pow_pos (f.mantissaBitsWithoutImplicit - 1); omega,
      by rw [minQExp_eq]; unfold emin; omega, by unfold ExactFloat.maxQExp; omega, ?_⟩
    rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.mul_assoc, rat_pow2_mul,
      show ((f.mantissaBitsWithoutImplicit - 1 : Nat) : Int) + (1 - (f.mantissaBitsWithoutImplicit : Int)) = 0 by omega,
      Rat.zpow_zero, Rat.mul_one]; rfl
  · have := minNormal_le_one f; change minNormal f ≤ (3 : Rat).abs
    have : (3 : Rat).abs = 3 := by decide
    grind

private theorem normal_rounds_one_third_finite (f : Format) (zs : Option Bool) :
    ∀ r : Bits f, NondetNormalFloat.Rounds f ((1 : Rat) / 3) zs r → r.toRat? ≠ none := by
  intro r hr; unfold NondetNormalFloat.Rounds at hr
  cases hn : r.normVal? with
  | none =>
    obtain ⟨_, hv, _, _, _⟩ := bits_subnormal_val_bounds ((bits_normVal?_eq_none_iff_isSubnormal r).mp hn)
    simp [Bits.toRat?, hv]
  | some v =>
    rw [hn] at hr; cases v with
    | nan => exact hr.elim
    | inf _ => have := one_lt_maxFinite f; grind [hr.2]
    | fin _ _ => simp [Bits.toRat?, bits_val_of_normVal?_eq_some hn]

private theorem flush_rounds_zero_sub1 (f : Format) :
    NondetFlushFloat.Rounds f ((2 : Rat) ^ f.minExponent) (some false) (Bits.zero f false) := by
  unfold NondetFlushFloat.Rounds; rw [bits_normVal?_zero]
  have hpos := rat_zpow_pos f.minExponent; have hlt := minSubnormal_lt_minNormal f
  exact ⟨⟨by grind, fun _ => rfl, by grind⟩, Or.inr ⟨rfl, by rwa [Rat.abs_of_nonneg (Rat.le_of_lt hpos)]⟩⟩

/-- **Strict Separation (`NondetExactFloat ⊄ NondetFlushFloat`):** `NondetExactFloat` does NOT
refine `NondetFlushFloat`. -/
theorem not_exact_imp_flush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetExactFloat.ofRat (f := f) q Q → NondetFlushFloat.ofRat (f := f) q Q) := fun h => by
  have hz := h _ _ ⟨⟨sub1 f, sub1_toRat? f⟩, fun _ hr => hr⟩ (Bits.zero f false) (flush_rounds_zero_sub1 f)
  rw [bits_toRat?_zero, Option.some.injEq] at hz; have := rat_zpow_pos f.minExponent; grind

/-- **Strict Separation (`NondetFloat ⊄ NondetFlushFloat`):** `NondetFloat` does NOT refine
`NondetFlushFloat` (subnormal `2 ^ f.minExponent` is preserved by `NondetFloat`, flushed to `0` by
`NondetFlushFloat`). -/
theorem not_float_imp_flush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetFloat.ofRat (f := f) q Q → NondetFlushFloat.ofRat (f := f) q Q) := fun h =>
  not_exact_imp_flush f fun q Q hx => h q Q (exact_imp_float_ofRat q Q hx)

/-- **Strict Separation (`NondetFlushFloat ⊄ NondetFloat`):** `NondetFlushFloat` does NOT refine
`NondetFloat` (with `FTZ = 1`, `2 ^ f.minExponent < afterTinyBound f` always flushes to `0`, which
`NondetFloat` forbids). Combined with `not_float_imp_flush`, `NondetFloat ⊥ NondetFlushFloat`. -/
theorem not_flush_imp_float (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetFlushFloat.ofRat (f := f) q Q → NondetFloat.ofRat (f := f) q Q) := fun h => by
  have hpos := rat_zpow_pos f.minExponent; have := minSubnormal_lt_afterTinyBound f
  have hfl : NondetFlushFloat.ofRat (f := f) ((2 : Rat) ^ f.minExponent) (fun r => r.toRat? = some 0) := by
    intro r hr; unfold NondetFlushFloat.Rounds at hr
    cases hn : r.normVal? with
    | none => rw [hn] at hr; exact hr.elim
    | some v =>
      rw [hn] at hr; cases v with
      | nan => exact hr.elim
      | inf _ => have := representable_abs_le_maxFinite ⟨sub1 f, sub1_toRat? f⟩; grind [Rat.abs, hr.2]
      | fin _ _ =>
        rcases hr.2 with ⟨hgt, _⟩ | ⟨rfl, _⟩
        · rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)] at hgt; grind
        · exact bits_toRat?_eq_some_iff.mpr (by rw [bits_normVal?_sign_eq hn]; exact bits_val_of_normVal?_eq_some hn)
  have hsub := h _ _ hfl (sub1 f) (by
    unfold NondetFloat.Rounds NondetFloat.RoundsVal; rw [bits_toRat?_eq_some_iff.mp (sub1_toRat? f)]
    exact ⟨⟨by grind, fun _ => (packBits_fields f false 0#_ _).1, by grind⟩, fun _ _ => ⟨id, id⟩⟩)
  rw [sub1_toRat?, Option.some.injEq] at hsub; grind

/-- **Strict Separation (`NondetFloat ⊄ NondetMaybeFlushFloat`):** `NondetMaybeFlushFloat` sits
strictly above `NondetFloat`. -/
theorem not_float_imp_maybeFlush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetFloat.ofRat (f := f) q Q → NondetMaybeFlushFloat.ofRat (f := f) q Q) := fun h =>
  not_float_imp_flush f fun q Q hfl => maybeFlush_imp_flush_ofRat q Q (h q Q hfl)

/-- **Strict Separation (`NondetFlushFloat ⊄ NondetMaybeFlushFloat`):** `NondetMaybeFlushFloat`
sits strictly above `NondetFlushFloat`. -/
theorem not_flush_imp_maybeFlush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetFlushFloat.ofRat (f := f) q Q → NondetMaybeFlushFloat.ofRat (f := f) q Q) := fun h =>
  not_flush_imp_float f fun q Q hfl => maybeFlush_imp_float_ofRat q Q (h q Q hfl)

/-- **Strict Separation (`NondetExactFloat ⊄ NondetMaybeFlushFloat`):** `NondetExactFloat` does
NOT refine `NondetMaybeFlushFloat`. -/
theorem not_exact_imp_maybeFlush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetExactFloat.ofRat (f := f) q Q → NondetMaybeFlushFloat.ofRat (f := f) q Q) := fun h =>
  not_exact_imp_flush f fun q Q hx => maybeFlush_imp_flush_ofRat q Q (h q Q hx)

/-- **Strict Separation (`NondetExactFloat ⊄ NondetNormalFloat`):** `NondetExactFloat` does NOT
refine `NondetNormalFloat`. -/
theorem not_exact_imp_normal (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetExactFloat.ofRat (f := f) q Q → NondetNormalFloat.ofRat (f := f) q Q) := fun h =>
  not_exact_imp_maybeFlush f fun q Q hx => normal_imp_maybeFlush_ofRat q Q (h q Q hx)

/-- **Strict Separation (`ExactFloat ⊄ NondetFlushFloat`):** `ExactFloat` (via `exactToBitsWP`)
does NOT refine `NondetFlushFloat`. -/
theorem not_optExact_imp_flush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      exactToBitsWP (ExactFloat.ofRat? f q) Q → NondetFlushFloat.ofRat (f := f) q Q) := fun h =>
  not_exact_imp_flush f fun q Q hx => h q Q ((havoc_exact_ofRat_iff q Q).mp (Or.inl hx))

/-- **Strict Separation (`ExactFloat ⊄ NondetMaybeFlushFloat`):** `ExactFloat` does NOT refine
`NondetMaybeFlushFloat`. -/
theorem not_optExact_imp_maybeFlush (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      exactToBitsWP (ExactFloat.ofRat? f q) Q → NondetMaybeFlushFloat.ofRat (f := f) q Q) := fun h =>
  not_optExact_imp_flush f fun q Q hx => maybeFlush_imp_flush_ofRat q Q (h q Q hx)

/-- **Strict Separation (`ExactFloat ⊄ NondetNormalFloat`):** `ExactFloat` does NOT refine
`NondetNormalFloat`. -/
theorem not_optExact_imp_normal (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      exactToBitsWP (ExactFloat.ofRat? f q) Q → NondetNormalFloat.ofRat (f := f) q Q) := fun h =>
  not_optExact_imp_maybeFlush f fun q Q hx => normal_imp_maybeFlush_ofRat q Q (h q Q hx)

/-- **Strict Separation (`NondetMaybeFlushFloat ⊄ NondetNormalFloat`):** `NondetMaybeFlushFloat`
is strictly tighter than `NondetNormalFloat` in the subnormal band (`2 ^ f.minExponent` cannot
round up to `minNormal f` in `NondetMaybeFlushFloat`, but can in `NondetNormalFloat`). -/
theorem not_maybeFlush_imp_normal (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetMaybeFlushFloat.ofRat (f := f) q Q → NondetNormalFloat.ofRat (f := f) q Q) := fun h => by
  let q : Rat := (2 : Rat) ^ f.minExponent
  let Q : Bits f → Prop := fun r => r.toRat? = some 0 ∨ r.toRat? = some q
  have := rat_zpow_pos f.minExponent; have := minSubnormal_lt_minNormal f
  have hmf : NondetMaybeFlushFloat.ofRat (f := f) q Q := by
    intro r hr; unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal at hr
    cases hv : r.val with
    | nan => rw [hv] at hr; exact hr.elim
    | inf _ => rw [hv] at hr; have := representable_abs_le_maxFinite ⟨sub1 f, sub1_toRat? f⟩; grind [Rat.abs, hr.2]
    | fin _ rv =>
      rw [hv] at hr; rcases hr.2 with hbr | ⟨rfl, _⟩
      · right; have hrv : rv = q := bracketsOn_exact hbr ⟨sub1 f, sub1_toRat? f⟩ Rat.le_refl Rat.le_refl
        subst hrv; simp [Bits.toRat?, hv]
      · left; simp [Bits.toRat?, hv]
  have hmn : NondetNormalFloat.Rounds f q (some false) (minNormalBits f false) := by
    unfold NondetNormalFloat.Rounds
    have hs : (minNormalBits f false).sign = false := (packBits_fields f false _ _).1
    rw [bits_toNormalRat?_eq_some_iff_normVal?.mp (minNormalBits_toNormalRat? f false), hs]
    refine ⟨⟨by grind, fun _ => rfl, by grind⟩, fun v hv => ?_⟩
    have hbd := ((normalRep_iff f v).mp hv).2
    exact ⟨fun _ => by grind, fun _ => by rcases hbd with rfl | _ <;> grind [Rat.abs]⟩
  rcases h q Q hmf (minNormalBits f false) hmn with h0 | hq <;>
    (rw [minNormalBits_toRat?] at *; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at *)
  · have := minNormal_pos f; grind
  · grind

/-- **Strict Separation (`NondetNormalFloat ⊄ NondetExactNormalFloat`, base & `havoc`, `ofRat`):**
faithful models prove finite bounds on inexact `1 / 3` where exact-only models fail (or havoc). -/
theorem not_normal_imp_exactNormal (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetNormalFloat.ofRat (f := f) q Q → havoc (NondetExactNormalFloat.ofRat (f := f) q) Q) := fun h => by
  rcases h _ _ (normal_rounds_one_third_finite f (some false)) with ⟨hrep, _⟩ | hall
  · exact not_rep_one_third f (normalRep_imp_representable hrep)
  · exact hall (Bits.inf f false) (bits_toRat?_inf f false)

/-- **Strict Separation (`NondetFloat ⊄ NondetExactFloat`, base & `havoc`, `ofRat`):**
faithful `NondetFloat` strictly beats `NondetExactFloat` on inexact `1 / 3`. -/
theorem not_float_imp_exact (f : Format) :
    ¬ (∀ (q : Rat) (Q : Bits f → Prop),
      NondetFloat.ofRat (f := f) q Q → havoc (NondetExactFloat.ofRat (f := f) q) Q) := fun h => by
  rcases h _ _ (maybeFlush_imp_float_ofRat _ _ (normal_imp_maybeFlush_ofRat _ _ (normal_rounds_one_third_finite f (some false)))) with ⟨hrep, _⟩ | hall
  · exact not_rep_one_third f hrep
  · exact hall (Bits.inf f false) (bits_toRat?_inf f false)

/-- **Strict Separation on `div` (`1 / 3`):** `NondetNormalFloat.div` (and `NondetFloat.div`) prove
finiteness on `1 / 3` where `havoc (NondetExactNormalFloat.div)` and `havoc (NondetExactFloat.div)`
both fail! -/
theorem not_normal_imp_exactNormal_div (f : Format) :
    ¬ (∀ (a b : Bits f) (Q : Bits f → Prop),
      NondetNormalFloat.div a b Q → havoc (NondetExactNormalFloat.div a b) Q) := fun h => by
  obtain ⟨b1, hb1⟩ := (exactNormal_representable_iff f 1).mp (ExactNormalFloat.one_representable f)
  obtain ⟨b3, hb3⟩ := normalRep_three f
  have hnorm : NondetNormalFloat.div b1 b3 (fun r => r.toRat? ≠ none) := fun va vb hva hvb => by
    dsimp only; rw [(inVal_of_toNormalRat? hb1).mp hva, (inVal_of_toNormalRat? hb3).mp hvb,
      val_div_fin_fin (by decide : (3 : Rat) ≠ 0)]
    exact normal_rounds_one_third_finite f _
  rcases h b1 b3 _ hnorm with ⟨_, _, ha, hb, _, hrep, _⟩ | hall
  · rw [hb1, Option.some.injEq] at ha; rw [hb3, Option.some.injEq] at hb; subst ha; subst hb
    exact not_rep_one_third f (normalRep_imp_representable hrep)
  · exact hall (Bits.inf f false) (bits_toRat?_inf f false)

theorem not_float_imp_exact_div (f : Format) :
    ¬ (∀ (a b : Bits f) (Q : Bits f → Prop),
      NondetFloat.div a b Q → havoc (NondetExactFloat.div a b) Q) := fun h => by
  obtain ⟨b1, hb1⟩ := (exactNormal_representable_iff f 1).mp (ExactNormalFloat.one_representable f)
  obtain ⟨b3, hb3⟩ := normalRep_three f
  have h1tr := bits_toNormalRat?_eq_some_imp_toRat? hb1
  have h3tr := bits_toNormalRat?_eq_some_imp_toRat? hb3
  have hfl : NondetFloat.div b1 b3 (fun r => r.toRat? ≠ none) :=
    maybeFlush_imp_float_div b1 b3 _ (normal_imp_maybeFlush_div b1 b3 _ fun va vb hva hvb => by
      dsimp only; rw [(inVal_of_toNormalRat? hb1).mp hva, (inVal_of_toNormalRat? hb3).mp hvb,
        val_div_fin_fin (by decide : (3 : Rat) ≠ 0)]
      exact normal_rounds_one_third_finite f _)
  rcases h b1 b3 _ hfl with ⟨_, _, ha, hb, _, hrep, _⟩ | hall
  · rw [h1tr, Option.some.injEq] at ha; rw [h3tr, Option.some.injEq] at hb; subst ha; subst hb
    exact not_rep_one_third f hrep
  · exact hall (Bits.inf f false) (bits_toRat?_inf f false)

end FloatModelLattice

end
