/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactFloat.WP
public import Kraken.Float.ExactNormalFloat.WP
public import IEEEFloat.Policy
public import IEEEFloat.Spec.Generic
public import IEEEFloat.C.Permitted
public import X86Float.API.Basic
public import X86Float.APIEnv.Basic
public import X86Float.X87.Policy
public import AArch64Float.API.Basic
public import IEEEFloat.Theory.Representable
import X86Float.Theory.Policy
import X86Float.Theory.Representable
import X86Float.Theory.Env
import AArch64Float.Theory.Policy

/-!
# ExactFloatSoundness: Soundness of `ExactFloat` & `ExactNormalFloat` Against Hardware

Standalone soundness proofs (completely independent of `NondetFloat`) proving:
1. **Representability bridge (`↔`)** between `ExactFloat` / `ExactNormalFloat` and
   `IEEEFloat.Grid.Representable f`.
2. **Generic `IEEEFloat.Policy` soundness** across **all 6 rounding modes** and **both
   tininess rules**:
   - **`ExactFloat` (all finite including subnormals)**: valid for **every** lawful
     non-flushing policy (`P.flushInput f = none ∧ P.flushOutput f = none`);
   - **`ExactNormalFloat` (normal-or-zero)**: valid for **every** lawful policy, with or without
     input/output subnormal flushing (`DAZ`/`FTZ`/`FZ`/`FIZ`).
3. **Concrete architecture soundness**:
   - **x86-64**: all **65,536 MXCSR states** (`X86Float.EnvOps.*`) for `ExactNormalFloat`, plus
     `x86Policy` & `x87Policy` (all 6 rounding modes) for both `ExactFloat` and `ExactNormalFloat`;
   - **AArch64**: all **4,096 FPCR states × all `TrapImpl`** (`AArch64Float.EnvOps.*`) for
     `ExactNormalFloat`, plus non-FZ AArch64 for `ExactFloat`;
   - **C11 Annex F**: `IEEEFloat.C.BinOp.Permitted` for both `ExactFloat` and `ExactNormalFloat`.
-/

namespace ExactFloatSoundness

open IEEEFloat Spec Grid RatPow

public section

variable {f : Format} [hf : f.IsWF]

/-! ## Section 1: Format & Representability Bridge (`ExactFloat` ↔ `IEEEFloat.Grid`) -/

/-- `ExactFloat.Representable f.toCore q` is equivalent to `IEEEFloat.Representable f q`. -/
theorem exact_representable_iff (q : Rat) :
    ExactFloat.Representable f.toCore q ↔ Representable f q := by
  have := hf.wf.2; have : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
  have hm : f.toCore.mantissaBits = f.p := by
    simp [Float.Model.Format.mantissaBits, Format.toCore, Format.fracBits]; omega
  have hq : ExactFloat.minQExp f.toCore = f.minQuantumExp := by
    have : ((2 ^ (f.e - 1) : Nat) : Int) = (2 : Int) ^ (f.e - 1) := by simp
    simp [ExactFloat.minQExp, Float.Model.Format.minExponent, Float.Model.Format.mantissaBits,
      Format.toCore, Format.minQuantumExp, Format.emin, Format.bias, Format.fracBits]; omega
  simp only [ExactFloat.Representable, hm, hq]; constructor
  · rintro ⟨m, e, hhi, he1, he2, rfl⟩
    have ha : ((m : Rat) * 2 ^ e).abs = (m.natAbs : Rat) * 2 ^ e := by
      cases m <;> (try rw [Int.negSucc_eq, Rat.intCast_neg, Rat.neg_mul, Rat.abs_neg]) <;>
        exact Rat.abs_of_nonneg (natMul_pow_nonneg _ _)
    refine (representable_iff hf.wf).2
      ⟨by rw [← onGrid_abs, ha]; exact onGrid_natMul_lt hf.wf hhi he1,
      ha ▸ Rat.le_trans ((mul_pow_le_iff e).2 (Rat.natCast_le_natCast.2 (by omega)))
        (Rat.mul_le_mul_of_nonneg_left (two_zpow_le_two_zpow he2) Rat.natCast_nonneg)⟩
  · intro h
    obtain ⟨s, be, m, hv, htr⟩ := h.exists_finite
    have F := Value.finite_facts hf.wf hv
    rw [Value.toRat?_finite, Option.some.injEq] at htr
    let v : Value f := .finite s be m
    exact ⟨if s then -(v.sig : Int) else v.sig, v.qexp,
      by cases s <;> simpa [v] using F.1, F.2.1, F.2.2.1,
      by rw [← htr]; cases s <;> simp [v, Value.signRat, Rat.neg_mul, Rat.intCast_natCast]⟩

/-- `ExactNormalFloat.Representable f.toCore q` is equivalent to `IEEEFloat.Representable f q`
AND normal-or-zero (`q = 0 ∨ 2^f.emin ≤ |q|`). -/
theorem exactNormal_representable_iff (q : Rat) :
    ExactNormalFloat.Representable f.toCore q ↔
      Representable f q ∧ (q = 0 ∨ (2 : Rat) ^ f.emin ≤ q.abs) := by
  rw [ExactNormalFloat.Representable, exact_representable_iff]; rfl

/-! ## Section 2: Core Exact Rounding & Square-Root Soundness Under Any `Policy` -/

omit hf in
private theorem decode_finite {a : Bits f} {q} (ha : (decode a).toRat? = some q) :
    ∃ s be m, decode a = .finite s be m ∧ (Value.finite s be m : Value f).rat = q := by
  cases h : decode a with
  | finite s be m => exact ⟨s, be, m, rfl, by unfold Value.rat; rw [← h, ha]; rfl⟩
  | _ => simp [h, Value.toRat?] at ha

omit hf in
private theorem notNaNInf {a : Bits f} {q} (ha : (decode a).toRat? = some q) :
    a.isNaN = false ∧ (decode a).isInf = false := by
  cases h : decode a <;> simp_all [Bits.isNaN, Value.toRat?, Value.isNaN, Value.isInf]

omit hf in
private theorem notZero {a : Bits f} {q : Rat} (ha : (decode a).toRat? = some q) (hq : q ≠ 0) :
    (decode a).isZero = false := isZero_of_rat_ne_zero (by rw [Value.rat, ha]; exact hq)

private theorem notSubnormal {a : ExactNormalFloat f.toCore} {ba : Bits f}
    (ha : (decode ba).toRat? = some a.val) : ba.isSubnormal = false := by
  obtain ⟨s, be, m, hd, -⟩ := decode_finite ha
  unfold Bits.isSubnormal Value.isSubnormal Value.cls; rw [hd]
  rcases be with _ | _ <;> rcases m with _ | m <;> simp
  rw [hd, Value.toRat?_finite, Option.some.injEq, Rat.mul_assoc] at ha
  have habs : a.val.abs = ((m + 1 : Nat) : Rat) * 2 ^ f.minQuantumExp :=
    ha ▸ abs_signRat_mul s (natMul_pow_nonneg _ _)
  have : a.val.abs < 2 ^ f.emin := by
    rw [habs, show f.emin = f.minQuantumExp + (f.fracBits : Nat) by
      unfold Format.minQuantumExp; omega, natMul_lt_pow]
    exact (hd ▸ decode_valid ba).2
  have := natMul_pow_pos (Nat.succ_pos m) f.minQuantumExp
  have : a.val = 0 ∨ (2 : Rat) ^ f.emin ≤ a.val.abs := a.exact.2; grind [Rat.abs]

private theorem packFinite (P : Policy) (rm) {q : Rat} (zs) (hr : Representable f q)
    (hfo : P.flushOutput f = none ∨ q = 0 ∨ (2 : Rat) ^ f.emin ≤ q.abs) :
    (decode (P.finite f rm q zs).1).toRat? = some q := by
  unfold Policy.finite; split
  · subst_vars; have := decode_zero hf.wf zs
    unfold zero at this; simp [this, Value.toRat?, Value.sig]
  · rename_i h0
    have hres : (decode (encode (roundWith P.tininess f rm q).1)).toRat? = some q := by
      rw [roundWith_fst, decode_encode (round_valid hf.wf rm q)]
      exact round_toRat?_of_representable hf.wf rm hr
    unfold Policy.roundBits Policy.round
    cases h : P.flushOutput f with
    | none => cases P.exactTinyUnderflow && P.isTiny f rm q <;> exact hres
    | some _ =>
      have hge : (2 : Rat) ^ f.emin ≤ q.abs := by grind
      suffices isTinyWith P.tininess f rm q = false by simp [h0, this, hres]
      cases P.tininess with
      | beforeRounding => simp [isTinyWith, isTinyBefore]; grind [Rat.abs]
      | afterRounding =>
        have ha := abs_pos_of_ne h0
        simp only [isTinyWith, isTiny, abs_eq_ite,
          (quantumExp_of_le (le_floorLog2_of_pow_le ha hge)).symm]
        change decide (rmag f rm (decide (q < 0)) q.abs < 2 ^ f.emin) = false
        rw [rmag_of_onGrid hf.wf ha (onGrid_abs.2 (hr.onGrid hf.wf).1)]
        exact decide_eq_false (by grind)

/-! ## Section 3: Generic `IEEEFloat.Policy` Soundness (`ExactFloat` & `ExactNormalFloat`) -/

omit hf in
private theorem unpack1_fst {α} (P : Policy) (a : Bits f) (k : Bits f → α × Flags)
    (h : P.flushInput f = none ∨ a.isSubnormal = false) : (P.unpack1 a k).1 = (k a).1 := by
  cases h' : P.flushInput f <;> simp_all [Policy.unpack1, flushIn]

private theorem sqrt_sound_core (P : Policy) (hL : P.nan.Lawful) (rm) {ba : Bits f} {qa r : Rat}
    (ha : (decode ba).toRat? = some qa) (hr0 : 0 ≤ r) (hsq : r * r = qa) (hr : Representable f r)
    (hfi : P.flushInput f = none ∨ ba.isSubnormal = false)
    (hfo : P.flushOutput f = none ∨ r = 0 ∨ (2 : Rat) ^ f.emin ≤ r.abs) :
    (decode (sqrt P f rm ba).1).toRat? = some r := by
  obtain ⟨sa, bea, ma, hd, hqa⟩ := decode_finite ha
  unfold sqrt; rw [unpack1_fst P ba _ hfi, hL.nan1_none _ (notNaNInf ha).1, hd]; dsimp only
  by_cases h0 : qa = 0
  · have hz := isZero_of_rat_eq_zero (a := ba) (by simp [Bits.isFinite, hd, Value.isFinite])
      (by rw [hd, hqa, h0])
    rw [Bits.isZero, hd] at hz
    simp [hz, ha, h0, (Rat.mul_eq_zero.1 (hsq.trans h0)).elim id id]
  · have hnz := notZero ha h0
    rw [hd] at hnz
    have hrp : 0 < r := by grind
    have hx : 0 < qa := hsq ▸ Rat.mul_pos hrp hrp
    have hsa : sa = false := by have := Value.sign_eq_of_toRat? (hd ▸ ha) h0; grind
    subst hsa; simp only [hnz, Bool.false_eq_true, ↓reduceIte, Value.sign, hqa]
    have z2 (k : Int) : (2 : Rat) ^ (2 * k) = 2 ^ k * 2 ^ k := by
      rw [← two_zpow_add]; congr 1; omega
    have sqle {a b : Rat} (h1 : 0 ≤ a) (h2 : a ≤ b) : a * a ≤ b * b :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 h1)
        (Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_trans h1 h2))
    have hfl := floorLog2_spec hrp
    have := le_floorLog2_of_pow_le hx (by rw [← hsq, z2]; exact sqle (two_zpow_nonneg _) hfl.1)
    have := floorLog2_le_of_lt_pow hx (by
      rw [← hsq, show 2 * floorLog2 r + 1 + 1 = 2 * (floorLog2 r + 1) by omega, z2]
      have := Rat.mul_lt_mul_of_pos_left hfl.2 hrp
      have := Rat.mul_lt_mul_of_pos_right hfl.2 (two_zpow_pos (floorLog2 r + 1)); grind)
    have hE : (floorLog2 qa).fdiv 2 = floorLog2 r := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
    obtain ⟨k, hk, -, -⟩ := OnGrid.canonical hf.wf (hr.onGrid hf.wf).1 hrp
    let Q := f.quantumExp (floorLog2 r)
    have hxd : qa / 2 ^ (2 * Q) = (((k * k : Nat) : Int) : Rat) := by
      rw [Rat.intCast_natCast, show qa = ((k * k : Nat) : Rat) * 2 ^ (2 * Q) by
        rw [← hsq, hk, Rat.natCast_mul, z2]; grind, Rat.mul_div_cancel (two_zpow_ne_zero _)]
    have hsqk : (k * k).sqrt = k := by
      have := Nat.sqrt_le (k * k); have := Nat.lt_succ_sqrt (k * k)
      rcases Nat.lt_trichotomy (k * k).sqrt k with h | h | h <;>
        (try have := Nat.mul_le_mul h h) <;> grind
    have hch : (sqrtChoose rm qa (f.quantumExp ((floorLog2 qa).fdiv 2))).1 = r := by
      rw [hE]; unfold sqrtChoose sqrtCandidates; dsimp only
      rw [hxd, Rat.floor_intCast, Int.toNat_natCast, hsqk, ← hk]; simp [hsq]
    have hex : (decode (sqrtPosWith P.tininess f rm qa).1).toRat? = some r := by
      simp only [sqrtPosWith, hch, roundBits_def, decode_encode (round_valid hf.wf rm r),
        round_toRat?_of_representable hf.wf rm hr]
    unfold sqrtPosP; cases hfl : P.flushOutput f with
    | none => cases P.exactTinyUnderflow && sqrtTiny P.tininess f rm qa <;> exact hex
    | some _ =>
      have hge : (2 : Rat) ^ f.emin ≤ r := by grind [Rat.abs]
      suffices sqrtTiny P.tininess f rm qa = false by simp [this, hex]
      cases P.tininess with
      | afterRounding =>
        have hq := quantumExp_of_le (le_floorLog2_of_pow_le hrp hge)
        rw [← hE] at hq; simp [sqrtTiny, ← hq, hch]; grind
      | beforeRounding =>
        have : (2 : Rat) ^ (2 * f.emin) ≤ qa := by
          rw [← hsq, z2]; exact sqle (two_zpow_nonneg _) hge
        simp [sqrtTiny]; grind

open ExactNormalFloat (div_eq_some_iff sqrt_eq_some_iff ofRat?_eq_some_iff)

omit hf in
private theorem flushIn_eq {fl} {x : Bits f} (h : x.isSubnormal = false) :
    flushIn fl x = (x, {}) := by simp [flushIn, h]

local macro "proveSpec" r:ident h:ident : term => `(by
  have hr := ($r).exact
  first
    | have ⟨_, hv⟩ := div_eq_some_iff.1 $h
    | have hv := ofRat?_eq_some_iff.1 $h
    | have ⟨_, hv⟩ := ExactFloat.div_eq_some_iff.1 $h
    | have hv := ExactFloat.ofRat?_eq_some_iff.1 $h
  first | rw [exactNormal_representable_iff] at hr | rw [exact_representable_iff] at hr
  rw [hv] at hr ⊢; clear $h
  dsimp only [add, sub, mul, div, fma, Policy.unpack2, Policy.unpack3]
  split <;> try (simp_all; done)
  all_goals
    repeat (rw [flushIn_eq (notSubnormal ‹_›)]; dsimp only)
    first
      | rw [NaNRules.Lawful.nan2_none ‹_› _ _ (notNaNInf ‹_›).1 (notNaNInf ‹_›).1]
      | rw [NaNRules.Lawful.nan3_none ‹_› _ _ _
          (notNaNInf ‹_›).1 (notNaNInf ‹_›).1 (notNaNInf ‹_›).1]
    dsimp only
    repeat rw [(notNaNInf ‹_›).2]
    try split
    all_goals try (simp_all [Value.toRat?]; done)
    all_goals
      try rw [notZero ‹_› ‹_ ≠ (0 : Rat)›]
      simp_all [Value.rat]
      exact packFinite _ _ _ (by grind) (by grind))

/-! ### `ExactNormalFloat` (Normal-or-Zero: Valid Under ALL Policies, With or Without Flushing!) -/

theorem spec_ofInt_normal_sound (P : Policy) (rm : RoundingMode) (n : Int)
    {r : ExactNormalFloat f.toCore} (h : ExactNormalFloat.ofInt? f.toCore n = some r) :
    (decode (ofInt P f rm n).1).toRat? = some r.val := by
  have ⟨hr, hn⟩ := (exactNormal_representable_iff r.val).1 r.exact
  rw [ofRat?_eq_some_iff.1 h] at hr hn ⊢; exact packFinite P rm false hr (.inr hn)

section
variable (P : Policy) (hL : P.nan.Lawful) (rm : RoundingMode)
  {a b c r : ExactNormalFloat f.toCore} {ba bb bc : Bits f}
  (ha : (decode ba).toRat? = some a.val) (hb : (decode bb).toRat? = some b.val)
  (hc : (decode bc).toRat? = some c.val)
include hL ha

theorem spec_sqrt_normal_sound (h : a.sqrt = some r) :
    (decode (sqrt P f rm ba).1).toRat? = some r.val :=
  let ⟨h0, hsq⟩ := sqrt_eq_some_iff.1 h
  let ⟨hr, hn⟩ := (exactNormal_representable_iff r.val).1 r.exact
  sqrt_sound_core P hL rm ha h0 hsq hr (.inr (notSubnormal ha)) (.inr hn)

include hb
theorem spec_add_normal_sound (h : a.add b = some r) :
    (decode (add P f rm ba bb).1).toRat? = some r.val := proveSpec r h
theorem spec_sub_normal_sound (h : a.sub b = some r) :
    (decode (sub P f rm ba bb).1).toRat? = some r.val := proveSpec r h
theorem spec_mul_normal_sound (h : a.mul b = some r) :
    (decode (mul P f rm ba bb).1).toRat? = some r.val := proveSpec r h
theorem spec_div_normal_sound (h : a.div b = some r) :
    (decode (div P f rm ba bb).1).toRat? = some r.val := proveSpec r h

include hc
theorem spec_fma_normal_sound (h : a.fma b c = some r) :
    (decode (fma P f rm ba bb bc).1).toRat? = some r.val := proveSpec r h
end

omit f hf in
theorem spec_convert_normal_sound {src dst : Format} [hsrc : src.IsWF] [hdst : dst.IsWF]
    (P : Policy) (rm : RoundingMode)
    {a : ExactNormalFloat src.toCore} {r : ExactNormalFloat dst.toCore}
    {ba : Bits src} (hconv : P.convertHook rm src dst ba = none)
    (ha : (decode ba).toRat? = some a.val) (h : a.convert dst.toCore = some r) :
    (decode (convert P rm src dst ba).1).toRat? = some r.val := by
  have hc := ofRat?_eq_some_iff.1 h
  have ⟨hr, hn⟩ := (exactNormal_representable_iff (f := dst) a.val).1 (hc ▸ r.exact)
  obtain ⟨sa, _, _, hd, hq⟩ := decode_finite ha
  unfold convert; rw [hconv, unpack1_fst (f := src) P ba _ (.inr (notSubnormal ha)), hd]
  simpa [Value.sign, hq, hc] using packFinite P rm sa hr (.inr hn)

/-! ### `ExactFloat` (All Finite Including Subnormals: Any Non-Flushing Policy!) -/

section
variable (P : Policy) (hL : P.nan.Lawful)
  (hfi : P.flushInput f = none) (hfo : P.flushOutput f = none) (rm : RoundingMode)
  {a b c r : ExactFloat f.toCore} {ba bb bc : Bits f}
  (ha : (decode ba).toRat? = some a.val) (hb : (decode bb).toRat? = some b.val)
  (hc : (decode bc).toRat? = some c.val)
include hL hfi hfo ha

theorem spec_sqrt_sound (h : a.sqrt = some r) :
    (decode (sqrt P f rm ba).1).toRat? = some r.val :=
  let ⟨h0, hsq⟩ := ExactFloat.sqrt_eq_some_iff.1 h
  sqrt_sound_core P hL rm ha h0 hsq ((exact_representable_iff r.val).1 r.exact)
    (.inl hfi) (.inl hfo)

include hb
theorem spec_add_sound (h : a.add b = some r) :
    (decode (add P f rm ba bb).1).toRat? = some r.val := proveSpec r h
theorem spec_sub_sound (h : a.sub b = some r) :
    (decode (sub P f rm ba bb).1).toRat? = some r.val := proveSpec r h
theorem spec_mul_sound (h : a.mul b = some r) :
    (decode (mul P f rm ba bb).1).toRat? = some r.val := proveSpec r h
theorem spec_div_sound (h : a.div b = some r) :
    (decode (div P f rm ba bb).1).toRat? = some r.val := proveSpec r h

include hc
theorem spec_fma_sound (h : a.fma b c = some r) :
    (decode (fma P f rm ba bb bc).1).toRat? = some r.val := proveSpec r h
end

/-! ## Section 4: x86-64 (All 65,536 MXCSR States), AArch64 (All 4,096 FPCR States), & C11 -/

section
open X86Float EnvOps

private theorem wide_isWF : f.wide.IsWF :=
  ⟨⟨by unfold Format.wide; have := hf.wf.1; lia, hf.wf.2⟩⟩

omit hf in
private theorem wide_exp_le : f.e ≤ f.wide.e := by unfold Format.wide; lia

private def widenNormal (a : ExactNormalFloat f.toCore) :
    @ExactNormalFloat (f.wide.toCore (h := wide_isWF)) :=
  ⟨a.val, by
    haveI := wide_isWF (f := f)
    have ⟨hr, hn⟩ := (exactNormal_representable_iff a.val).1 a.exact
    refine (exactNormal_representable_iff (f := f.wide) a.val).2
      ⟨hr.widen hf.wf wide_isWF.wf .refl wide_exp_le,
        hn.imp_right (Rat.le_trans (two_zpow_le_two_zpow ?_))⟩
    have := bias_mono (wide_exp_le (f := f)); unfold Format.emin; omega⟩

private theorem decode_rounded {w} (env) {n : Bits f × Flags} {wi : Bits w × Flags}
    {res fl} {r : ExactNormalFloat f.toCore} (hok : rounded env n wi = .ok res fl)
    (hN : (decode n.1).toRat? = some r.val)
    (hW : (decode wi.1).toRat? = some (widenNormal r).val) :
    (decode res).toRat? = some r.val := by
  have : tinyWide f wi.1 = false := by
    unfold tinyWide; rw [hW]
    have : r.val = 0 ∨ (2 : Rat) ^ f.emin ≤ r.val.abs := r.exact.2; grind [Rat.abs, widenNormal]
  grind [rounded]

private theorem decode_widen {a : ExactNormalFloat f.toCore} {ba : Bits f}
    (ha : (decode ba).toRat? = some a.val) :
    (decode (widen (f := f) ba)).toRat? = some (widenNormal a).val := by
  obtain ⟨_, _, _, hd, -⟩ := decode_finite ha
  obtain ⟨_, h1, h2, -, -, h5⟩ := convert_finite hf.wf wide_isWF.wf .refl
    wide_exp_le .nearestEven ba (by rw [hd]; rfl)
  rw [widen, h1, decode_encode h2, h5, ha]; rfl

variable (env : Env) {a b c r : ExactNormalFloat f.toCore} {ba bb bc res : Bits f} {fl : Flags}
  (ha : (decode ba).toRat? = some a.val) (hb : (decode bb).toRat? = some b.val)
  (hc : (decode bc).toRat? = some c.val)

local macro "proveX86" s:ident h:ident : term => `(by
  haveI := wide_isWF (f := ‹Format›)
  dsimp only [EnvOps.add, EnvOps.sub, EnvOps.mul, EnvOps.div, EnvOps.fma, EnvOps.sqrt] at *
  repeat rw [daz_not_subnormal _ _ (notSubnormal ‹_›)] at *
  refine decode_rounded _ ‹_› (by apply $s _ x86Policy_nan_lawful _ <;> assumption)
    (by apply $s _ x86Policy_nan_lawful _
        all_goals first
          | exact decode_widen ‹_›
          | (have w := div_eq_some_iff.1 $h; exact div_eq_some_iff.2 w)
          | (have w := sqrt_eq_some_iff.1 $h; exact sqrt_eq_some_iff.2 w)
          | (have w := ofRat?_eq_some_iff.1 $h; exact ofRat?_eq_some_iff.2 w)))

include ha
/-- **x86-64 `EnvOps.sqrt` Soundness (All 65,536 MXCSR States)** for `ExactNormalFloat`. -/
theorem x86_envOps_sqrt_sound (h : a.sqrt = some r) (hok : EnvOps.sqrt f env ba = .ok res fl) :
    (decode res).toRat? = some r.val := proveX86 spec_sqrt_normal_sound h

include hb
/-- **x86-64 `EnvOps.add` Soundness (All 65,536 MXCSR States)** for `ExactNormalFloat`. -/
theorem x86_envOps_add_sound (h : a.add b = some r) (hok : EnvOps.add f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveX86 spec_add_normal_sound h

/-- **x86-64 `EnvOps.sub` Soundness (All 65,536 MXCSR States)** for `ExactNormalFloat`. -/
theorem x86_envOps_sub_sound (h : a.sub b = some r) (hok : EnvOps.sub f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveX86 spec_sub_normal_sound h

/-- **x86-64 `EnvOps.mul` Soundness (All 65,536 MXCSR States)** for `ExactNormalFloat`. -/
theorem x86_envOps_mul_sound (h : a.mul b = some r) (hok : EnvOps.mul f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveX86 spec_mul_normal_sound h

/-- **x86-64 `EnvOps.div` Soundness (All 65,536 MXCSR States)** for `ExactNormalFloat`. -/
theorem x86_envOps_div_sound (h : a.div b = some r) (hok : EnvOps.div f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveX86 spec_div_normal_sound h

include hc
/-- **x86-64 `EnvOps.fma` Soundness (All 65,536 MXCSR States)** for `ExactNormalFloat`. -/
theorem x86_envOps_fma_sound (h : a.fma b c = some r)
    (hok : EnvOps.fma f env ba bb bc = .ok res fl) :
    (decode res).toRat? = some r.val := proveX86 spec_fma_normal_sound h
end

section
open AArch64Float

omit hf in
private theorem decode_finish {impl env flushed} {p : Bits f × Flags} {res fl q}
    (hok : finish impl env flushed p = .ok res fl) (hp : (decode p.1).toRat? = some q) :
    (decode res).toRat? = some q := by
  have h := finish_permitted impl env flushed p; rw [hok] at h; rwa [h.2.1]

variable (impl : TrapImpl) (env : Env) {a b c r : ExactNormalFloat f.toCore}
  {ba bb bc res : Bits f} {fl : Flags}
  (ha : (decode ba).toRat? = some a.val) (hb : (decode bb).toRat? = some b.val)
  (hc : (decode bc).toRat? = some c.val)

local macro "proveAArch64" s:ident : term =>
  `(decode_finish ‹_› (by apply $s _ (aarch64Policy_nan_lawful _) _ <;> assumption))

include ha
/-- **AArch64 `EnvOps.fsqrt` Soundness (All 4,096 FPCR States × All `TrapImpl`)**
for `ExactNormalFloat`. -/
theorem aarch64_envOps_fsqrt_sound (h : a.sqrt = some r)
    (hok : EnvOps.fsqrt impl f env ba = .ok res fl) :
    (decode res).toRat? = some r.val := proveAArch64 spec_sqrt_normal_sound

include hb
/-- **AArch64 `EnvOps.fadd` Soundness (All 4,096 FPCR States × All `TrapImpl`)**
for `ExactNormalFloat`. -/
theorem aarch64_envOps_fadd_sound (h : a.add b = some r)
    (hok : EnvOps.fadd impl f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveAArch64 spec_add_normal_sound

/-- **AArch64 `EnvOps.fsub` Soundness (All 4,096 FPCR States × All `TrapImpl`)**
for `ExactNormalFloat`. -/
theorem aarch64_envOps_fsub_sound (h : a.sub b = some r)
    (hok : EnvOps.fsub impl f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveAArch64 spec_sub_normal_sound

/-- **AArch64 `EnvOps.fmul` Soundness (All 4,096 FPCR States × All `TrapImpl`)**
for `ExactNormalFloat`. -/
theorem aarch64_envOps_fmul_sound (h : a.mul b = some r)
    (hok : EnvOps.fmul impl f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveAArch64 spec_mul_normal_sound

/-- **AArch64 `EnvOps.fdiv` Soundness (All 4,096 FPCR States × All `TrapImpl`)**
for `ExactNormalFloat`. -/
theorem aarch64_envOps_fdiv_sound (h : a.div b = some r)
    (hok : EnvOps.fdiv impl f env ba bb = .ok res fl) :
    (decode res).toRat? = some r.val := proveAArch64 spec_div_normal_sound

include hc
/-- **AArch64 `EnvOps.fmadd` Soundness (All 4,096 FPCR States × All `TrapImpl`)**
for `ExactNormalFloat`. -/
theorem aarch64_envOps_fmadd_sound (h : a.fma b c = some r)
    (hok : EnvOps.fmadd impl f env ba bb bc = .ok res fl) :
    (decode res).toRat? = some r.val := proveAArch64 spec_fma_normal_sound
end

section
open C BinOp
/-- **C11 Annex F `BinOp.Permitted` Soundness** (for both `ExactFloat` and `ExactNormalFloat`). -/
theorem c_add_sound {a b r : ExactFloat f.toCore} {ba bb res : Bits f}
    (ha : (decode ba).toRat? = some a.val) (hb : (decode bb).toRat? = some b.val)
    (h : a.add b = some r) (hperm : Permitted (f := f) .add ba bb res) :
    (decode res).toRat? = some r.val := by
  have h1 := spec_add_sound refPolicy refNaN_lawful rfl rfl .nearestEven ha hb h
  rwa [(by simpa [Permitted, PermittedBy, zeroTie, ref,
    Bits.isSNaN_of_not_isNaN (notNaNInf ha).1,
    Bits.isSNaN_of_not_isNaN (notNaNInf hb).1] using hperm :
    QuietRel res _).1 (notNaNInf h1).1]

theorem c_add_normal_sound {a b r : ExactNormalFloat f.toCore} {ba bb res : Bits f}
    (ha : (decode ba).toRat? = some a.val) (hb : (decode bb).toRat? = some b.val)
    (h : a.add b = some r) (hperm : Permitted (f := f) .add ba bb res) :
    (decode res).toRat? = some r.val :=
  c_add_sound ha hb (ExactNormalFloat.toExactFloat_add h) hperm
end

end

end ExactFloatSoundness
