/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Soundness.Round
public import IEEEFloat.CmpPred
import IEEEFloat.Theory.ToInt
import IEEEFloat.Theory.RoundInterval

public section

/-!
# Generic `IEEEFloat.Policy` Soundness Across All 6 Rounding Modes

Proves every generic `IEEEFloat.Spec` operation sound against both `NondetFloat` (gradual underflow)
and `NondetMaybeFlushFloat` (flush-oblivious) for any `PolicyAdmissible` policy across all 6
rounding modes and both tininess rules.
-/

namespace Soundness

open IEEEFloat IEEEFloat.Spec Soundness.Bridge Soundness.Round
open NondetFloatCore (Ideal WP Val InRange IntRnd fl1 fl2 minMaxCore minMaxNumCore)
open NondetFloatCore renaming Bits → CoreBits, Format → CoreFormat, CmpPred → CoreCmpPred

/-- Minimal admissibility on an `IEEEFloat.Policy`: every NaN rule returns a quiet NaN. -/
structure PolicyAdmissible (P : Policy) (f : Format) : Prop where
  lawful : P.nan.Lawful
  nan1_isQNaN : ∀ a : Bits f, a.isNaN = true → ∃ r fl, P.nan.nan1 a = some (r, fl) ∧ r.isQNaN = true
  nan2_isQNaN : ∀ a b : Bits f, (a.isNaN || b.isNaN) = true →
    ∃ r fl, P.nan.nan2 a b = some (r, fl) ∧ r.isQNaN = true
  nan3_isQNaN : ∀ x y z : Bits f, (x.isNaN || y.isNaN || z.isNaN) = true →
    ∃ r fl, P.nan.nan3 x y z = some (r, fl) ∧ r.isQNaN = true
  defaultNaN_isQNaN : (P.nan.defaultNaN f).isQNaN = true

/-- Parametric realization soundness bundle for arithmetic and conversion operations. -/
structure RealizeSound (P : Policy) (f : Format) [f.IsWF] (rm : RoundingMode)
    (R : Ideal → WP (CoreBits f.toCore)) : Prop where
  nan_ok : ∀ r : Bits f, r.isQNaN = true → (R .nan).Allows (ofIEEE r)
  inf_ok : ∀ s : Bool, (R (.inf s)).Allows (ofIEEE (Spec.inf f s))
  fin_ok : ∀ (q : Rat) (zs : Bool) (ozs : Option Bool), (q = 0 → ∀ s ∈ ozs, zs = s) →
    (R (.fin q ozs)).Allows (ofIEEE (P.finite f rm q zs).1)
  zero_ok : ∀ (s : Bool) (ozs : Option Bool), (∀ t ∈ ozs, s = t) →
    (R (.fin 0 ozs)).Allows (ofIEEE (Spec.zero f s))
  sqrt_ok : ∀ a : Bits f, 0 < (decode a).rat →
    (R (.sqrt (decode a).rat)).Allows (ofIEEE (Spec.sqrtPosP P f rm (decode a).rat).1)

private theorem bne_eq_xor (a b : Bool) : (a != b) = (a ^^ b) := by cases a <;> cases b <;> rfl

private theorem bif_underflow_fst {α : Type} (c : Bool) (p : α × Flags) :
    (bif c then (p.1, { p.2 with underflow := true }) else p).1 = p.1 := by cases c <;> rfl

private def negVal : Val → Val
  | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q)

private theorem mul_negVal (x y : Val) : (negVal x).mul y = negVal (x.mul y) := by
  cases x with
  | nan => cases y <;> rfl
  | inf sx => cases y with
    | nan => rfl
    | inf sy => cases sx <;> cases sy <;> rfl
    | fin sy qy => by_cases h : qy = 0 <;> (cases sx <;> cases sy <;> simp [negVal, Val.mul, h])
  | fin sx qx => cases y with
    | nan => rfl
    | inf sy =>
      have h0 : (-qx = 0) ↔ qx = 0 := by grind
      by_cases h : qx = 0 <;> (cases sx <;> cases sy <;> simp [negVal, Val.mul, h, h0])
    | fin sy qy =>
      simp only [negVal, Val.mul, Val.fin.injEq]
      exact ⟨by cases sx <;> cases sy <;> decide, by grind⟩

private theorem inRange_to_bounds {signed : Bool} {w : Nat} {t : Int} (h : InRange signed w t) :
    (if signed = true then -(2 ^ (w - 1) : Int) else 0) ≤ t ∧
      t ≤ (if signed = true then 2 ^ (w - 1) - 1 else 2 ^ w - 1) := by
  unfold InRange at h; cases signed <;> simp_all <;> lia

theorem PolicyAdmissible.noFlush {P : Policy} {f : Format} (hP : PolicyAdmissible P f) :
    PolicyAdmissible { P with flushInput := fun _ => none } f :=
  ⟨hP.lawful, hP.nan1_isQNaN, hP.nan2_isQNaN, hP.nan3_isQNaN, hP.defaultNaN_isQNaN⟩

/-! ## `NondetFloat` → `NondetMaybeFlushFloat` Lattice Refinement -/

section LatticeRefinement

theorem realize_gradual_to_maybeFlush {fm : CoreFormat} {ideal : Ideal} {r : CoreBits fm}
    (h : (NondetFloat.realize fm ideal).Allows r) :
    (NondetMaybeFlushFloat.realize fm ideal).Allows r := fun Q hQ =>
  h Q <| match ideal with
    | .nan | .inf _ => hQ
    | .fin _ _ => fun x hx => hQ x (rounds_gradual_to_maybeFlush hx)
    | .sqrt _ => fun x hx => hQ x (sqrtRounds_gradual_to_maybeFlush hx)

theorem convert_gradual_to_maybeFlush {src dst : CoreFormat}
    {a : CoreBits src} {r : CoreBits dst}
    (h : (NondetFloat.convert a).Allows r) : (NondetMaybeFlushFloat.convert a).Allows r :=
  fun Q hQ => realize_gradual_to_maybeFlush h Q (by simpa using hQ false)

section
variable {fm : CoreFormat}

local macro "mk_binop_gradual_to_maybeFlush" name:ident gOp:ident sOp:ident : command => `(
  theorem $name {a b r : CoreBits fm} (h : ($gOp a b).Allows r) : ($sOp a b).Allows r :=
    fun Q hQ => realize_gradual_to_maybeFlush h Q (by simpa using hQ false))

mk_binop_gradual_to_maybeFlush add_gradual_to_maybeFlush NondetFloat.add NondetMaybeFlushFloat.add

theorem sub_gradual_to_maybeFlush {a b r : CoreBits fm} (h : (NondetFloat.sub a b).Allows r) :
    (NondetMaybeFlushFloat.sub a b).Allows r := add_gradual_to_maybeFlush h

mk_binop_gradual_to_maybeFlush mul_gradual_to_maybeFlush NondetFloat.mul NondetMaybeFlushFloat.mul

theorem nmul_gradual_to_maybeFlush {a b r : CoreBits fm} (h : (NondetFloat.nmul a b).Allows r) :
    (NondetMaybeFlushFloat.nmul a b).Allows r := mul_gradual_to_maybeFlush h

mk_binop_gradual_to_maybeFlush div_gradual_to_maybeFlush NondetFloat.div NondetMaybeFlushFloat.div

theorem sqrt_gradual_to_maybeFlush {a r : CoreBits fm} (h : (NondetFloat.sqrt a).Allows r) :
    (NondetMaybeFlushFloat.sqrt a).Allows r :=
  fun Q hQ => realize_gradual_to_maybeFlush h Q (by simpa using hQ false)

theorem fma_gradual_to_maybeFlush {x y z r : CoreBits fm} (h : (NondetFloat.fma x y z).Allows r) :
    (NondetMaybeFlushFloat.fma x y z).Allows r :=
  fun Q hQ => realize_gradual_to_maybeFlush h Q (by simpa using hQ false)

theorem ofInt_gradual_to_maybeFlush {n : Int} {r : CoreBits fm}
    (h : (NondetFloat.ofInt (f := fm) n).Allows r) :
    (NondetMaybeFlushFloat.ofInt (f := fm) n).Allows r := realize_gradual_to_maybeFlush h

private theorem fl1_allows_false {fm : CoreFormat} {β : Type} {W : CoreBits fm → WP β}
    {a : CoreBits fm} {r : β} (h : (W a).Allows r) : (fl1 W a).Allows r :=
  fun Q hQ => h Q (by simpa using hQ false)

private theorem fl2_allows_false {fm : CoreFormat} {β : Type} {W : CoreBits fm → CoreBits fm → WP β}
    {a b : CoreBits fm} {r : β} (h : (W a b).Allows r) : (fl2 W a b).Allows r :=
  fun Q hQ => h Q (by simpa using hQ false)

theorem toIntBy_gradual_to_maybeFlush {rnd : IntRnd} {signed : Bool} {w : Nat}
    {a : CoreBits fm} {r : BitVec w} (h : (NondetFloat.toIntBy rnd signed w a).Allows r) :
    (NondetMaybeFlushFloat.toIntBy rnd signed w a).Allows r := fl1_allows_false h

theorem toIntOpt_gradual_to_maybeFlush {lo hi : Int} {a : CoreBits fm} {r : Option Int}
    (h : (NondetFloat.toIntOpt lo hi a).Allows r) :
    (NondetMaybeFlushFloat.toIntOpt lo hi a).Allows r := fl1_allows_false h

theorem compare_gradual_to_maybeFlush {a b : CoreBits fm} {r : Option Ordering}
    (h : (NondetFloat.compare a b).Allows r) : (NondetMaybeFlushFloat.compare a b).Allows r :=
  fl2_allows_false h

theorem cmpPred_gradual_to_maybeFlush {p : CoreCmpPred} {a b : CoreBits fm} {r : Bool}
    (h : (NondetFloat.cmpPred p a b).Allows r) : (NondetMaybeFlushFloat.cmpPred p a b).Allows r :=
  fl2_allows_false h

theorem minMax_gradual_to_maybeFlush {max : Bool} {key : CoreBits fm → CoreBits fm}
    {a b r : CoreBits fm} (h : (NondetFloat.minMax max key a b).Allows r) :
    (NondetMaybeFlushFloat.minMax max key a b).Allows r := fl2_allows_false h

theorem minMaxNum_gradual_to_maybeFlush {max : Bool} {key : CoreBits fm → CoreBits fm}
    {a b r : CoreBits fm} (h : (NondetFloat.minMaxNum max key a b).Allows r) :
    (NondetMaybeFlushFloat.minMaxNum max key a b).Allows r := fl2_allows_false h

theorem minMaxSSE_gradual_to_maybeFlush {max : Bool} {a b r : CoreBits fm}
    (h : (NondetFloat.minMaxSSE max a b).Allows r) :
    (NondetMaybeFlushFloat.minMaxSSE max a b).Allows r := fl2_allows_false h

end
end LatticeRefinement

/-! ## Policy-Independent Helpers & Exact Operations -/

section PolicyFree
variable {f : Format}

private theorem value_rat_sign (v : Value f) : if v.sign then v.rat ≤ 0 else 0 ≤ v.rat := by
  cases hs : v.sign
  · exact Spec.rat_nonneg_of_sign_false hs
  · exact Spec.rat_nonpos_of_sign_true hs

private theorem mul_rat_sign (x y : Value f) :
    if x.sign ^^ y.sign then x.rat * y.rat ≤ 0 else 0 ≤ x.rat * y.rat := by
  have hx := value_rat_sign x; have hy := value_rat_sign y
  cases hx' : x.sign <;> cases hy' : y.sign <;> simp [hx', hy'] at hx hy ⊢
  · exact Rat.mul_nonneg hx hy
  · have := Rat.mul_nonneg hx (show 0 ≤ -y.rat by grind); grind
  · have := Rat.mul_nonneg (show 0 ≤ -x.rat by grind) hy; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x.rat by grind) (show 0 ≤ -y.rat by grind); grind

private theorem isZero_iff_rat_zero {a : Bits f} (hn : a.isNaN = false) (hi : (decode a).isInf =
    false) :
    (decode a).isZero = true ↔ (decode a).rat = 0 :=
  ⟨Spec.rat_eq_zero_of_isZero, Spec.isZero_of_rat_eq_zero (Bits.isFinite_of_not hn hi)⟩

section
variable [hf : f.IsWF]

private theorem val_of_isInf {a : Bits f} (hi : (decode a).isInf = true) :
    (ofIEEE a).val = .inf (decode a).sign := by
  cases hd : decode a <;> simp_all [Value.isInf, Value.sign]; exact val_inf hd

private theorem val_of_not_inf {a : Bits f} (hn : a.isNaN = false) (hi : (decode a).isInf = false) :
    (ofIEEE a).val = .fin (decode a).sign (decode a).rat := by
  cases hd : decode a with
  | nan _ _ => simp [Bits.isNaN, hd, Value.isNaN] at hn
  | inf _ => simp [hd, Value.isInf] at hi
  | finite _ _ _ => exact val_toCore_finite a hd

private theorem val_mul_nonNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    let vx := decode a; let vy := decode b
    (ofIEEE a).val.mul (ofIEEE b).val =
      if (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero) then .nan
      else if vx.isInf || vy.isInf then .inf (vx.sign ^^ vy.sign)
      else .fin (vx.sign ^^ vy.sign) (vx.rat * vy.rat) := by
  intro vx vy
  cases hia : vx.isInf <;> cases hib : vy.isInf
  · rw [val_of_not_inf ha hia, val_of_not_inf hb hib]; simp [vx, vy]
  · rw [val_of_not_inf ha hia, val_of_isInf hib]
    have hza := isZero_iff_rat_zero ha hia
    by_cases hz : vx.isZero = true <;> simp [vx, vy, ← hza, hz, Val.mul, Bool.xor_comm]
  · rw [val_of_isInf hia, val_of_not_inf hb hib]
    have hzb := isZero_iff_rat_zero hb hib
    by_cases hz : vy.isZero = true <;> simp [vx, vy, ← hzb, hz, Val.mul]
  · rw [val_of_isInf hia, val_of_isInf hib]
    have hza : vx.isZero = false := Spec.isZero_of_isInf hia
    have hzb : vy.isZero = false := Spec.isZero_of_isInf hib
    simp [vx, vy, hza, hzb, Val.mul]

private theorem val_neg (x : CoreBits f.toCore) : x.neg.val = negVal x.val := by
  rcases x with ⟨xb⟩; let a : Bits f := xb
  change (ofIEEE a).neg.val = negVal (ofIEEE a).val; rw [neg_toCore]
  cases hd : decode a with
  | nan _ _ =>
    rw [val_nan (by simp [Bits.isNaN, RoundInterval.decode_neg, hd, Value.isNaN, Value.negate]),
      val_nan (by simp [Bits.isNaN, hd, Value.isNaN])]; rfl
  | inf _ => rw [val_inf hd, val_inf (by rw [RoundInterval.decode_neg, hd]; rfl)]; rfl
  | finite s _ _ =>
    rw [val_toCore_finite a hd, val_toCore_finite _ (by rw [RoundInterval.decode_neg, hd]; rfl)]
    simp only [negVal, Val.fin.injEq, true_and, Value.rat, Value.toRat?_finite, Option.getD_some,
        Value.sig, Value.qexp]
    cases s <;> simp [Value.signRat] <;> grind

private theorem rounds_neg_gradual {q : Rat} {zs : Option Bool} {r : CoreBits f.toCore}
    (hr : NondetFloat.Rounds f.toCore q zs r) :
    NondetFloat.Rounds f.toCore (-q) (zs.map (!·)) r.neg := by
  have hsignOk : ∀ {s : Bool}, NondetFloatCore.SignOk q zs s →
      NondetFloatCore.SignOk (-q) (zs.map (!·)) (!s) :=
    fun h => ⟨fun _ => by rw [h.2.1 (by grind)]; rfl, fun _ => by rw [h.1 (by grind)]; rfl,
      fun _ _ ht => by
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht; rw [h.2.2 (by grind) u hu]⟩
  unfold NondetFloat.Rounds at hr ⊢; rw [val_neg]
  cases hv : r.val with
  | nan => rw [hv] at hr; exact hr.elim
  | inf _ => rw [hv] at hr; have := hr.2; exact ⟨hsignOk hr.1, by grind⟩
  | fin _ _ =>
    rw [hv] at hr; refine ⟨hsignOk hr.1, fun y hy => ?_⟩
    have ⟨h1, h2⟩ := hr.2 (-y) ((representable_toCore (-y)).mpr (representable_neg.mpr
        ((representable_toCore y).mp hy)))
    exact ⟨fun _ => by have := h2 (by grind); grind, fun _ => by have := h1 (by grind); grind⟩

private theorem realize_negVal_gradual {v : Val} {Q : CoreBits f.toCore → Prop}
    (h : NondetFloat.realize f.toCore (negVal v).exact Q) :
    NondetFloat.realize f.toCore v.exact (fun r => Q r.neg) := by
  cases v with
  | nan =>
    intro r hr; apply h r.neg; rcases r with ⟨rb⟩; let rbb : Bits f := rb
    change (ofIEEE rbb).isQNaN = true at hr; change (ofIEEE rbb).neg.isQNaN = true
    rw [neg_toCore, isQNaN_toCore]; rw [isQNaN_toCore] at hr
    unfold Bits.isQNaN at hr ⊢; rw [RoundInterval.decode_neg]
    cases hd : decode rbb <;> rw [hd] at hr <;> simp_all [Value.isQNaN, Value.cls, Value.negate]
  | inf s =>
    have hinf : (CoreBits.inf f.toCore s).neg = CoreBits.inf f.toCore (!s) := by
      rw [inf_toCore, inf_toCore, neg_toCore]; congr 1; apply decode_injective
      rw [RoundInterval.decode_neg, Spec.inf, Spec.inf,
        decode_encode (v := Value.inf _) trivial, decode_encode (v := Value.inf _) trivial]; rfl
    simpa [negVal, NondetFloat.realize, hinf] using h
  | fin _ _ => exact fun r hr => h r.neg (rounds_neg_gradual hr)

theorem gradual_toInt?_sound (lo hi : Int) (a : Bits f) :
    (NondetFloat.toIntOpt lo hi (ofIEEE a)).Allows (Spec.toInt? f lo hi a) := fun Q hQ => by
  unfold NondetFloat.toIntOpt at hQ; rw [toRat?_toCore] at hQ; unfold Bits.toRat? at hQ;
      unfold Spec.toInt?
  cases hda : decode a with
  | nan _ _ | inf _ => rw [hda] at hQ; exact hQ
  | finite s be m =>
    have htr := ratTrunc_eq_truncate (Value.finite s be m : Value f)
    rw [hda, Value.toRat?_finite] at hQ
    simpa [Value.rat, Value.toRat?_finite] using (by rw [← htr]; exact hQ : _)

theorem spec_toInt?_sound (lo hi : Int) (a : Bits f) :
    (NondetMaybeFlushFloat.toIntOpt lo hi (ofIEEE a)).Allows (Spec.toInt? f lo hi a) :=
  toIntOpt_gradual_to_maybeFlush (gradual_toInt?_sound lo hi a)

theorem minMaxSel_allows (max : Bool) {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    WP.Allows (fun Q => match (ofIEEE a).val.cmp (ofIEEE b).val with
        | some .lt => Q (if max then ofIEEE b else ofIEEE a)
        | some .gt => Q (if max then ofIEEE a else ofIEEE b)
        | _ => Q (ofIEEE a) ∧ Q (ofIEEE b))
      (ofIEEE (Spec.minMaxSel f max a b)) := fun Q hQ => by
  rw [val_cmp_eq_cmp] at hQ; unfold Spec.minMaxSel
  by_cases hzz : (a.isZero && b.isZero) = true
  · have ⟨haz, hbz⟩ := Bool.and_eq_true_iff.mp hzz
    rw [Spec.cmp_of_isZero haz hbz] at hQ
    simp only [Spec.Cmp.toOrdering, hzz, ↓reduceIte] at hQ ⊢
    cases a.sign != max <;> first | exact hQ.2 | exact hQ.1
  · simp only [hzz, Bool.false_eq_true, ↓reduceIte]
    cases hcmp : Spec.cmp f a b with
    | unordered => rcases (Spec.cmp_unordered_iff a b).mp hcmp with h | h <;> simp_all
    | lt | gt => rw [hcmp] at hQ; cases max <;> exact hQ
    | eq => rw [hcmp] at hQ; cases max <;> first | exact hQ.1 | exact hQ.2

theorem gradual_neg_sound (a : Bits f) : (NondetFloat.neg (ofIEEE a)).Allows (ofIEEE (Spec.neg f
    a)) :=
  fun _ hQ => by rwa [← neg_toCore]

theorem gradual_abs_sound (a : Bits f) : (NondetFloat.abs (ofIEEE a)).Allows (ofIEEE (Spec.abs f
    a)) :=
  fun _ hQ => by rwa [← abs_toCore]

theorem gradual_copysign_sound (x y : Bits f) :
    (NondetFloat.copysign (ofIEEE x) (ofIEEE y)).Allows (ofIEEE (C.copysign x y)) :=
  fun _ hQ => by rwa [← copysign_toCore]

theorem spec_neg_sound (a : Bits f) :
    (NondetMaybeFlushFloat.neg (ofIEEE a)).Allows (ofIEEE (Spec.neg f a)) := gradual_neg_sound a

theorem spec_abs_sound (a : Bits f) :
    (NondetMaybeFlushFloat.abs (ofIEEE a)).Allows (ofIEEE (Spec.abs f a)) := gradual_abs_sound a

theorem c_copysign_sound (x y : Bits f) :
    (NondetMaybeFlushFloat.copysign (ofIEEE x) (ofIEEE y)).Allows (ofIEEE (C.copysign x y)) :=
  gradual_copysign_sound x y

end
end PolicyFree

section Core
variable {P : Policy} {f : Format} [hf : f.IsWF]

/-! ## `unpack` & Input-Flush Lifting -/

theorem unpack1_flush {α β : Type} (g : α → β) (W : CoreBits f.toCore → WP β)
    (a : Bits f) (k : Bits f → α × Flags)
    (hk : ∀ x : Bits f, (W (ofIEEE x)).Allows (g (k x).1)) :
    WP.Allows (fun Q => ∀ d : Bool, W ((ofIEEE a).flush d) Q) (g (P.unpack1 a k).1) := fun Q hQ =>
        by
  unfold Policy.unpack1
  cases hfl : P.flushInput f with
  | none => exact hk a Q (by simpa using hQ false)
  | some fl => exact hk (flushIn fl a).1 Q (by simpa [flush_true_eq_flushIn fl] using hQ true)

theorem unpack2_flush {α β : Type} (g : α → β) (W : CoreBits f.toCore → CoreBits f.toCore → WP β)
    (a b : Bits f) (k : Bits f → Bits f → α × Flags)
    (hk : ∀ x y : Bits f, (W (ofIEEE x) (ofIEEE y)).Allows (g (k x y).1)) :
    WP.Allows (fun Q => ∀ d : Bool, W ((ofIEEE a).flush d) ((ofIEEE b).flush d) Q)
      (g (P.unpack2 a b k).1) := fun Q hQ => by
  unfold Policy.unpack2
  cases hfl : P.flushInput f with
  | none => exact hk a b Q (by simpa using hQ false)
  | some fl =>
    exact hk (flushIn fl a).1 (flushIn fl b).1 Q
      (by simpa [flush_true_eq_flushIn fl] using hQ true)

theorem unpack3_flush {α β : Type} (g : α → β)
    (W : CoreBits f.toCore → CoreBits f.toCore → CoreBits f.toCore → WP β)
    (x y z : Bits f) (k : Bits f → Bits f → Bits f → α × Flags)
    (hk : ∀ a b c : Bits f, (W (ofIEEE a) (ofIEEE b) (ofIEEE c)).Allows (g (k a b c).1)) :
    WP.Allows (fun Q => ∀ d : Bool, W ((ofIEEE x).flush d) ((ofIEEE y).flush d) ((ofIEEE z).flush
        d) Q)
      (g (P.unpack3 x y z k).1) := fun Q hQ => by
  unfold Policy.unpack3
  cases hfl : P.flushInput f with
  | none => exact hk x y z Q (by simpa using hQ false)
  | some fl =>
    exact hk (flushIn fl x).1 (flushIn fl y).1 (flushIn fl z).1 Q
      (by simpa [flush_true_eq_flushIn fl] using hQ true)

/-! ## Parametric No-Flush Arithmetic & Conversion Soundness (`RealizeSound`) -/

private theorem binop_noFlush_gen {R : Ideal → WP (CoreBits f.toCore)} {rm : RoundingMode}
    (hR : RealizeSound P f rm R) {ideal : Ideal}
    (hP : PolicyAdmissible P f) (hfl : P.flushInput f = none)
    {a b : Bits f} {k : Bits f → Bits f → Bits f × Flags}
    (hnl : a.isNaN = true → ideal = .nan) (hnr : b.isNaN = true → ideal = .nan)
    (hk : a.isNaN = false → b.isNaN = false → (R ideal).Allows (ofIEEE (k a b).1)) :
    (R ideal).Allows
      (ofIEEE (P.unpack2 a b fun x y =>
        match P.nan.nan2 x y with | some r => r | none => k x y).1) := by
  unfold Policy.unpack2; rw [hfl]; dsimp only
  by_cases hnan : (a.isNaN || b.isNaN) = true
  · obtain ⟨r, _, hsome, hq⟩ := hP.nan2_isQNaN a b hnan; rw [hsome]
    rcases Bool.or_eq_true_iff.mp hnan with ha | hb
    · rw [hnl ha]; exact hR.nan_ok r hq
    · rw [hnr hb]; exact hR.nan_ok r hq
  · have ha : a.isNaN = false := by cases h : a.isNaN <;> simp_all
    have hb : b.isNaN = false := by cases h : b.isNaN <;> simp_all
    rw [hP.lawful.nan2_none a b ha hb]; exact hk ha hb

section NoFlushGen
variable {R : Ideal → WP (CoreBits f.toCore)}
variable (hP : PolicyAdmissible P f) (hfl : P.flushInput f = none) (rm : RoundingMode)
variable (hR : RealizeSound P f rm R)
include hP hfl hR

theorem spec_add_noFlush_gen (a b : Bits f) :
    (R ((ofIEEE a).val.add (ofIEEE b).val)).Allows (ofIEEE (Spec.add P f rm a b).1) := by
  refine binop_noFlush_gen hR hP hfl (fun h => by rw [val_nan h]; rfl)
    (fun h => by rw [val_nan h]; cases (ofIEEE a).val <;> rfl) fun ha hb => ?_
  cases hda : decode a <;> cases hdb : decode b
  all_goals try (simp [Bits.isNaN, *, Value.isNaN] at ha hb; done)
  · rename_i sa _ _ sb _ _
    rw [val_toCore_finite a hda, val_toCore_finite b hdb]; simp only [val_add_fin_fin]
    exact hR.fin_ok _ _ _ fun h0 s hs => by
      by_cases hst : sa = sb
      · subst hst; simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hs
        have h1 := value_rat_sign (decode a); have h2 := value_rat_sign (decode b)
        rw [hda] at h1; rw [hdb] at h2
        have ha0 := (isZero_iff_rat_zero ha (by simp [hda, Value.isInf])).mpr
          (by rw [hda]; cases sa <;> simp [Value.sign] at h1 h2 <;> grind)
        have hb0 := (isZero_iff_rat_zero hb (by simp [hdb, Value.isInf])).mpr
          (by rw [hdb]; cases sa <;> simp [Value.sign] at h1 h2 <;> grind)
        rw [hda] at ha0; rw [hdb] at hb0; rw [← hs]; simp [Spec.sumZeroSign, ha0, hb0, Value.sign]
      · simp [hst] at hs
  · rw [val_toCore_finite a hda, val_inf hdb]; exact hR.inf_ok _
  · rw [val_inf hda, val_toCore_finite b hdb]; exact hR.inf_ok _
  · rename_i sa sb; rw [val_inf hda, val_inf hdb]
    by_cases hst : sa = sb
    · subst hst; simp only [beq_self_eq_true, ↓reduceIte, Val.add]; exact hR.inf_ok _
    · simp only [show (sa == sb) = false from by simp [hst], hst, Bool.false_eq_true, ↓reduceIte,
        Val.add]
      exact hR.nan_ok _ hP.defaultNaN_isQNaN

theorem spec_sub_noFlush_gen (a b : Bits f) :
    (R ((ofIEEE a).val.add (ofIEEE b).neg.val)).Allows (ofIEEE (Spec.sub P f rm a b).1) := by
  refine binop_noFlush_gen hR hP hfl (fun h => by rw [val_nan h]; rfl)
    (fun h => by
      rw [neg_toCore, val_nan (a := Spec.neg f b) (by rwa [Spec.isNaN_neg])];
        cases (ofIEEE a).val <;> rfl)
    fun ha hb => ?_
  rw [neg_toCore]
  refine Eq.subst (motive := fun r => (R _).Allows (ofIEEE r)) ?_ (spec_add_noFlush_gen hP hfl rm
      hR a (Spec.neg f b))
  unfold Spec.add Policy.unpack2; rw [hfl]; dsimp only
  rw [hP.lawful.nan2_none a (Spec.neg f b) ha (by rwa [Spec.isNaN_neg]), Spec.decode_neg]
  have hrat := Spec.rat_neg b; rw [Spec.decode_neg] at hrat
  cases hda : decode a <;> cases hdb : decode b
  all_goals try (simp [Bits.isNaN, *, Value.isNaN] at ha hb; done)
  · rw [hdb] at hrat; simp only [hrat, Rat.sub_eq_add_neg]
  · rfl
  · rfl
  · rename_i sa sb; cases sa <;> cases sb <;> rfl

theorem spec_mul_noFlush_gen (a b : Bits f) :
    (R ((ofIEEE a).val.mul (ofIEEE b).val)).Allows (ofIEEE (Spec.mul P f rm a b).1) := by
  refine binop_noFlush_gen hR hP hfl (fun h => by rw [val_nan h]; rfl)
    (fun h => by rw [val_nan h]; cases (ofIEEE a).val <;> rfl) fun ha hb => ?_
  rw [val_mul_nonNaN ha hb, ← Ref.decode_sign a, ← Ref.decode_sign b, bne_eq_xor]; dsimp only
  cases hda : decode a <;> cases hdb : decode b
  all_goals try (simp [Bits.isNaN, *, Value.isNaN] at ha hb; done)
  · simp only [Value.isInf, Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, val_exact_fin]
    exact hR.fin_ok _ _ _ fun _ _ hs => by simpa using hs
  · simp only [Value.isInf, Bool.and_true, Bool.false_and, Bool.or_false, Bool.false_or, ↓reduceIte]
    split; exact hR.nan_ok _ hP.defaultNaN_isQNaN; exact hR.inf_ok _
  · simp only [Value.isInf, Bool.true_and, Bool.and_false, Bool.false_or, Bool.true_or, ↓reduceIte]
    split; exact hR.nan_ok _ hP.defaultNaN_isQNaN; exact hR.inf_ok _
  · simp only [Value.isInf, Value.isZero, Value.cls, Bool.or_self, ↓reduceIte]; exact hR.inf_ok _

theorem spec_div_noFlush_gen (a b : Bits f) :
    (R ((ofIEEE a).val.div (ofIEEE b).val)).Allows (ofIEEE (Spec.div P f rm a b).1) := by
  refine binop_noFlush_gen hR hP hfl (fun h => by rw [val_nan h]; rfl)
    (fun h => by rw [val_nan h]; cases (ofIEEE a).val <;> rfl) fun ha hb => ?_
  rw [← Ref.decode_sign a, ← Ref.decode_sign b, bne_eq_xor]
  cases hda : decode a <;> cases hdb : decode b
  all_goals try (simp [Bits.isNaN, *, Value.isNaN] at ha hb; done)
  · rename_i sa bea ma sb beb mb
    rw [val_toCore_finite a hda, val_toCore_finite b hdb]
    have hza := isZero_iff_rat_zero ha (by simp [hda, Value.isInf]); rw [hda] at hza
    have hzb := isZero_iff_rat_zero hb (by simp [hdb, Value.isInf]); rw [hdb] at hzb
    by_cases hyz : (Value.finite sb beb mb : Value f).isZero = true
    · by_cases hxz : (Value.finite sa bea ma : Value f).isZero = true
      · simp only [hyz, hxz, hza.mp hxz, hzb.mp hyz, ↓reduceIte, Val.div, val_exact_nan]
        exact hR.nan_ok _ hP.defaultNaN_isQNaN
      · simp only [hyz, hxz, hzb.mp hyz,
          show (Value.finite sa bea ma : Value f).rat ≠ 0 from fun h => hxz (hza.mpr h),
          ↓reduceIte, Val.div, val_exact_inf, Value.sign]
        exact hR.inf_ok _
    · simp only [hyz, show (Value.finite sb beb mb : Value f).rat ≠ 0 from fun h => hyz (hzb.mpr h),
        Bool.false_eq_true, ↓reduceIte, Val.div, val_exact_fin, Value.sign]
      exact hR.fin_ok _ _ _ fun _ _ hs => by simpa using hs
  · rw [val_toCore_finite a hda, val_inf hdb]; simp only [Val.div, val_exact_fin, Value.sign]
    exact hR.zero_ok _ _ fun _ hs => by simpa using hs
  · rw [val_inf hda, val_toCore_finite b hdb]; simp only [Val.div, val_exact_inf, Value.sign];
      exact hR.inf_ok _
  · rw [val_inf hda, val_inf hdb]; exact hR.nan_ok _ hP.defaultNaN_isQNaN

theorem spec_sqrt_noFlush_gen (a : Bits f) :
    (R (ofIEEE a).val.sqrt).Allows (ofIEEE (Spec.sqrt P f rm a).1) := by
  unfold Spec.sqrt Policy.unpack1; rw [hfl]; dsimp only
  by_cases hnan : a.isNaN = true
  · obtain ⟨r, _, hsome, hq⟩ := hP.nan1_isQNaN a hnan; rw [hsome, val_nan hnan];
      exact hR.nan_ok r hq
  · have ha : a.isNaN = false := by cases h : a.isNaN <;> simp_all
    rw [hP.lawful.nan1_none a ha]
    cases hdx : decode a with
    | nan _ _ => simp [Bits.isNaN, hdx, Value.isNaN] at ha
    | inf sx =>
      rw [val_inf hdx]; cases sx; exact hR.inf_ok false; exact hR.nan_ok _ hP.defaultNaN_isQNaN
    | finite sx bex mx =>
      have hxz_iff := isZero_iff_rat_zero ha (by simp [hdx, Value.isInf]); rw [hdx] at hxz_iff
      rw [val_toCore_finite a hdx]
      by_cases hxz : (Value.finite sx bex mx : Value f).isZero = true
      · simp only [hxz, hxz_iff.mp hxz, ↓reduceIte, Val.sqrt]
        have hs : a.sign = sx := by rw [← Ref.decode_sign, hdx]; rfl
        have ha_eq : a = Spec.zero f sx := by
          rw [← hs]; exact Spec.eq_zero_of_isZero hf.wf (by simpa [Bits.isZero, hdx] using hxz)
        rw [ha_eq]
        exact hR.zero_ok _ _ fun _ hs => by simpa using hs
      · have hxr : (Value.finite sx bex mx : Value f).rat ≠ 0 := fun h0 => hxz (hxz_iff.mpr h0)
        cases sx
        · have hpos : 0 < (decode a).rat := by
            have := Spec.rat_nonneg_of_sign_false (f := f) (v :=
                Value.finite false bex mx) rfl; rw [hdx]; grind
          simp only [hxz, hxr, Value.sign, Bool.false_eq_true, ↓reduceIte, Val.sqrt]
          simpa [hdx] using hR.sqrt_ok a hpos
        · simp only [hxz, hxr, Value.sign, ↓reduceIte, Val.sqrt];
            exact hR.nan_ok _ hP.defaultNaN_isQNaN

theorem spec_fma_noFlush_gen (a b c : Bits f) :
    (R (((ofIEEE a).val.mul (ofIEEE b).val).add (ofIEEE c).val)).Allows
      (ofIEEE (Spec.fma P f rm a b c).1) := by
  unfold Spec.fma Policy.unpack3; rw [hfl]; dsimp only
  by_cases hnan : (a.isNaN || b.isNaN || c.isNaN) = true
  · obtain ⟨r, fl, hsome, hq⟩ := hP.nan3_isQNaN a b c hnan; rw [hsome]
    have hres_qnan : (bif P.fmaZeroInfQNaN &&
        ((decode a).isZero && (decode b).isInf || (decode a).isInf && (decode b).isZero) &&
        c.isQNaN && !a.isNaN && !b.isNaN then P.invalid f else (r, fl)).1.isQNaN = true := by
      cases P.fmaZeroInfQNaN &&
        ((decode a).isZero && (decode b).isInf || (decode a).isInf && (decode b).isZero) &&
        c.isQNaN && !a.isNaN && !b.isNaN
      · exact hq
      · exact hP.defaultNaN_isQNaN
    have hval_nan : ((ofIEEE a).val.mul (ofIEEE b).val).add (ofIEEE c).val = .nan := by
      rcases Bool.or_eq_true_iff.mp hnan with hab | hc
      · rcases Bool.or_eq_true_iff.mp hab with ha | hb
        · rw [val_nan ha]; rfl
        · rw [val_nan hb]; cases (ofIEEE a).val <;> rfl
      · rw [val_nan hc]; cases ((ofIEEE a).val.mul (ofIEEE b).val) <;> rfl
    rw [hval_nan]; exact hR.nan_ok _ hres_qnan
  · have ha : a.isNaN = false := by cases h : a.isNaN <;> simp_all
    have hb : b.isNaN = false := by cases h : b.isNaN <;> simp_all
    have hc : c.isNaN = false := by cases h : c.isNaN <;> simp_all
    rw [hP.lawful.nan3_none a b c ha hb hc, val_mul_nonNaN ha hb]; dsimp only
    by_cases hzi : (((decode a).isZero && (decode b).isInf) || ((decode a).isInf && (decode
        b).isZero)) = true
    · simp only [hzi, ↓reduceIte, Val.add]; exact hR.nan_ok _ hP.defaultNaN_isQNaN
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte, bne_eq_xor]
      by_cases hiab : ((decode a).isInf || (decode b).isInf) = true
      · simp only [hiab, ↓reduceIte]
        cases hic : (decode c).isInf
        · rw [val_of_not_inf hc hic]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Val.add]
          exact hR.inf_ok _
        · rw [val_of_isInf hic]
          by_cases hs : ((decode a).sign ^^ (decode b).sign) = (decode c).sign
          · simp only [hs, Bool.xor_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Val.add]
            exact hR.inf_ok _
          · have hne : ((decode c).sign ^^ ((decode a).sign ^^ (decode b).sign)) = true := by
              revert hs; cases (decode a).sign <;> cases (decode b).sign <;>
                  cases (decode c).sign <;> decide
            simp only [hs, hne, Bool.and_true, ↓reduceIte, Val.add];
                exact hR.nan_ok _ hP.defaultNaN_isQNaN
      · simp only [hiab, Bool.false_eq_true, ↓reduceIte]
        cases hic : (decode c).isInf
        · rw [val_of_not_inf hc hic]; simp only [Bool.false_eq_true, ↓reduceIte, val_add_fin_fin]
          exact hR.fin_ok _ _ _ fun h0 s hs => by
            by_cases hst : ((decode a).sign ^^ (decode b).sign) = (decode c).sign
            · simp only [hst, ↓reduceIte, Option.mem_def, Option.some.injEq] at hs
              have hp := mul_rat_sign (decode a) (decode b); have hz := value_rat_sign (decode c)
              have hp0 : (decode a).rat * (decode b).rat = 0 := by
                rw [hst] at hp; cases hcs : (decode c).sign <;> simp [hcs] at hp hz <;> grind
              have hcz := (isZero_iff_rat_zero hc hic).mpr (by grind)
              rw [← hs, hst]; simp [hp0, hcz]
            · simp [hst] at hs
        · rw [val_of_isInf hic]; simp only [↓reduceIte, Val.add]; exact hR.inf_ok _

end NoFlushGen

omit f hf in
theorem spec_convert_noFlush_gen {src dst : Format} [src.IsWF] [dst.IsWF]
    {R : Ideal → WP (CoreBits dst.toCore)}
    (hfl : P.flushInput src = none) (rm : RoundingMode) (hR : RealizeSound P dst rm R)
    (hnc : ∀ a : Bits src, a.isNaN = true → (P.nan.convert src dst a).1.isQNaN = true)
    (a : Bits src) (hhook : P.convertHook rm src dst a = none) :
    (R (ofIEEE a).val).Allows (ofIEEE (Spec.convert P rm src dst a).1) := by
  unfold Spec.convert Policy.unpack1; rw [hhook, hfl]; dsimp only
  cases hdx : decode a with
  | nan _ _ =>
    have hxn : a.isNaN = true := by simp [Bits.isNaN, hdx, Value.isNaN]
    rw [val_nan hxn]; exact hR.nan_ok _ (hnc a hxn)
  | inf sx => rw [val_inf hdx]; exact hR.inf_ok sx
  | finite _ _ _ =>
    rw [val_toCore_finite a hdx]; exact hR.fin_ok _ _ _ fun _ s hs => by simpa [Value.sign] using hs

/-! ## Section 1: Gradual-Underflow (`NondetFloat`, `DAZ = FTZ = 0`) Generic `Policy` Soundness -/

theorem policy_finite_rounds_gradual (hfo : P.flushOutput f = none) (rm : RoundingMode)
    (q : Rat) (zs : Bool) {ozs : Option Bool} (hz : q = 0 → ∀ s ∈ ozs, zs = s) :
    NondetFloat.Rounds f.toCore q ozs (ofIEEE (P.finite f rm q zs).1) := by
  unfold Policy.finite Policy.roundBits Policy.round Policy.isTiny
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte]; exact rounds_zero_of_sign_gradual ozs zs (hz rfl)
  · simp only [hq, ↓reduceIte, hfo, bif_underflow_fst]
    exact roundWith_rounds_gradual P.tininess rm q hq ozs

theorem realizeSound_gradual (hfo : P.flushOutput f = none) (rm : RoundingMode) :
    RealizeSound P f rm (NondetFloat.realize f.toCore) where
  nan_ok r hq _ hQ := hQ _ ((isQNaN_toCore r).trans hq)
  inf_ok s _ hQ := by rw [← inf_toCore]; exact hQ
  fin_ok q zs ozs hz _ hQ := hQ _ (policy_finite_rounds_gradual hfo rm q zs hz)
  zero_ok s ozs hs _ hQ := hQ _ (rounds_zero_of_sign_gradual ozs s hs)
  sqrt_ok a hpos _ hQ := by
    unfold Spec.sqrtPosP; rw [hfo, bif_underflow_fst]
    exact hQ _ (sqrtPosWith_sqrtRounds_gradual P.tininess rm hpos)

theorem policy_finite_rounds (rm : RoundingMode) (q : Rat) (zs : Bool)
    {ozs : Option Bool} (hz : q = 0 → ∀ s ∈ ozs, zs = s) :
    NondetMaybeFlushFloat.Rounds f.toCore q ozs (ofIEEE (P.finite f rm q zs).1) := by
  unfold Policy.finite Policy.roundBits Policy.round Policy.isTiny
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte]; exact rounds_zero_of_sign ozs zs (hz rfl)
  · simp only [hq, ↓reduceIte]
    cases P.flushOutput f with
    | none => rw [bif_underflow_fst]; exact roundWith_rounds P.tininess rm q hq ozs
    | some _ =>
      by_cases htiny : isTinyWith P.tininess f rm q = true
      · simp only [hq, ne_eq, not_false_eq_true, htiny, and_self, ↓reduceIte]
        exact rounds_flush_zero hq ozs (isTinyWith_abs_lt_emin P.tininess rm hq htiny)
      · simp only [hq, ne_eq, not_false_eq_true, htiny, Bool.false_eq_true, and_false, ↓reduceIte]
        exact roundWith_rounds P.tininess rm q hq ozs

theorem realizeSound_maybeFlush (rm : RoundingMode) :
    RealizeSound P f rm (NondetMaybeFlushFloat.realize f.toCore) where
  nan_ok r hq _ hQ := hQ _ ((isQNaN_toCore r).trans hq)
  inf_ok s _ hQ := by rw [← inf_toCore]; exact hQ
  fin_ok q zs ozs hz _ hQ := hQ _ (policy_finite_rounds rm q zs hz)
  zero_ok s ozs hs _ hQ := hQ _ (rounds_zero_of_sign ozs s hs)
  sqrt_ok a hpos _ hQ := by
    unfold Spec.sqrtPosP
    cases P.flushOutput f with
    | none => rw [bif_underflow_fst]; exact hQ _ (sqrtPosWith_sqrtRounds P.tininess rm hpos)
    | some _ =>
      by_cases htiny : Spec.sqrtTiny P.tininess f rm (decode a).rat = true
      · simp only [htiny, ↓reduceIte]
        exact hQ _ (sqrtRounds_flush_zero (sqrtTiny_lt_two_emin P.tininess rm hpos htiny))
      · simp only [htiny, Bool.false_eq_true, ↓reduceIte]
        exact hQ _ (sqrtPosWith_sqrtRounds P.tininess rm hpos)

local macro "mk_binop_sound_bundle" gName:ident nfName:ident sName:ident
    gOp:ident sOp:ident valOp:ident specOp:ident genThm:ident : command => `(
  theorem $gName (hP : PolicyAdmissible P f) (hfi : P.flushInput f = none)
      (hfo : P.flushOutput f = none) (rm : RoundingMode) (a b : Bits f) :
      ($gOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($specOp P f rm a b).1) :=
    $genThm hP hfi rm (realizeSound_gradual hfo rm) a b
  theorem $nfName (hP : PolicyAdmissible P f) (hfl : P.flushInput f = none)
      (rm : RoundingMode) (a b : Bits f) :
      (NondetMaybeFlushFloat.realize f.toCore ($valOp (ofIEEE a).val (ofIEEE b).val)).Allows
        (ofIEEE ($specOp P f rm a b).1) :=
    $genThm hP hfl rm (realizeSound_maybeFlush rm) a b
  theorem $sName (hP : PolicyAdmissible P f) (rm : RoundingMode) (a b : Bits f) :
      ($sOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($specOp P f rm a b).1) :=
    unpack2_flush ofIEEE (fun x y => NondetMaybeFlushFloat.realize f.toCore ($valOp x.val y.val)) a
        b _
      ($nfName hP.noFlush rfl rm))

mk_binop_sound_bundle gradual_add_sound spec_add_noFlush spec_add_sound
  NondetFloat.add NondetMaybeFlushFloat.add Val.add Spec.add spec_add_noFlush_gen
mk_binop_sound_bundle gradual_mul_sound spec_mul_noFlush spec_mul_sound
  NondetFloat.mul NondetMaybeFlushFloat.mul Val.mul Spec.mul spec_mul_noFlush_gen
mk_binop_sound_bundle gradual_div_sound spec_div_noFlush spec_div_sound
  NondetFloat.div NondetMaybeFlushFloat.div Val.div Spec.div spec_div_noFlush_gen

section GradualArith
variable (hP : PolicyAdmissible P f) (hfi : P.flushInput f = none) (hfo : P.flushOutput f = none)
    (rm : RoundingMode)
include hP hfi hfo rm

theorem gradual_sub_sound (a b : Bits f) :
    (NondetFloat.sub (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.sub P f rm a b).1) :=
  spec_sub_noFlush_gen hP hfi rm (realizeSound_gradual hfo rm) a b

theorem gradual_nmul_sound (a b : Bits f) :
    (NondetFloat.nmul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.neg f (Spec.mul P f rm a b).1)) :=
  fun Q hQ => by
    rw [← neg_toCore]
    refine gradual_mul_sound hP hfi hfo rm a b (fun r => Q r.neg) ?_
    unfold NondetFloat.nmul NondetFloat.mul at hQ; rw [val_neg, mul_negVal] at hQ
    exact realize_negVal_gradual hQ

theorem gradual_sqrt_sound (a : Bits f) :
    (NondetFloat.sqrt (ofIEEE a)).Allows (ofIEEE (Spec.sqrt P f rm a).1) :=
  spec_sqrt_noFlush_gen hP hfi rm (realizeSound_gradual hfo rm) a

theorem gradual_fma_sound (x y z : Bits f) :
    (NondetFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE (Spec.fma P f rm x y z).1) :=
  spec_fma_noFlush_gen hP hfi rm (realizeSound_gradual hfo rm) x y z

end GradualArith

omit f hf in
theorem gradual_convert_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (hfi : P.flushInput src = none) (hfo : P.flushOutput dst = none)
    (hnc : ∀ a : Bits src, a.isNaN = true → (P.nan.convert src dst a).1.isQNaN = true)
    (rm : RoundingMode) (a : Bits src) (hhook : P.convertHook rm src dst a = none) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.convert P rm src dst a).1) :=
  spec_convert_noFlush_gen hfi rm (realizeSound_gradual hfo rm) hnc a hhook

theorem gradual_ofInt_sound (hfo : P.flushOutput f = none) (rm : RoundingMode) (n : Int) :
    (NondetFloat.ofInt (f := f.toCore) n).Allows (ofIEEE (Spec.ofInt P f rm n).1) :=
  fun _ hQ => hQ _ (policy_finite_rounds_gradual hfo rm n false fun _ s hs => by simpa using hs)

private theorem gradual_toIntBy_sound (hfi : P.flushInput f = none) (rm : RoundingMode)
    {rnd : Rat → Int → Prop} (hrnd : ∀ v : Value f, rnd v.rat (Spec.roundInt f rm v))
    (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetFloat.toIntBy rnd signed w (ofIEEE a)).Allows (Spec.toInt P f rm signed w a).1 :=
        fun Q hQ => by
  unfold Spec.toInt Policy.unpack1; rw [hfi]; dsimp only
  unfold NondetFloat.toIntBy at hQ; rw [toRat?_toCore] at hQ; unfold Bits.toRat? at hQ
  cases hdx : decode a with
  | nan _ _ | inf _ => rw [hdx] at hQ; exact hQ _
  | finite sx bex mx =>
    simp only [hdx, Value.toRat?_finite] at hQ
    have hspec := hQ (Spec.roundInt f rm (Value.finite sx bex mx)) (hrnd (Value.finite sx bex mx))
    by_cases hin : InRange signed w (Spec.roundInt f rm (Value.finite sx bex mx))
    · simp only [hin, ↓reduceIte] at hspec
      have hsome : Spec.toIntRound? f rm (if signed = true then -(2 ^ (w - 1) : Int) else 0)
          (if signed = true then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a =
          some (Spec.roundInt f rm (Value.finite sx bex mx)) := by
        unfold Spec.toIntRound?; rw [hdx]; simp [inRange_to_bounds hin]
      simp only [cond_eq_ite, hsome]; exact hspec
    · simp only [hin, ↓reduceIte] at hspec; exact hspec _

theorem gradual_toInt_sound (hfi : P.flushInput f = none) (rm : RoundingMode)
    (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetFloat.toInt signed w (ofIEEE a)).Allows (Spec.toInt P f rm signed w a).1 :=
  gradual_toIntBy_sound hfi rm (roundInt_intRnd_dyn rm) signed w a

theorem gradual_toInt_trunc_sound (hfi : P.flushInput f = none) (signed : Bool) (w : Nat) (a : Bits
    f) :
    (NondetFloat.toIntTrunc signed w (ofIEEE a)).Allows (Spec.toInt P f .towardZero signed w a).1 :=
  gradual_toIntBy_sound hfi .towardZero (fun v =>
      (intRnd_trunc_iff_truncate v _).mpr rfl) signed w a

theorem gradual_compare_sound (hfi : P.flushInput f = none) (signaling : Bool) (a b : Bits f) :
    (NondetFloat.compare (ofIEEE a) (ofIEEE b)).Allows (Spec.compare P f signaling a
        b).1.toOrdering :=
  fun _ hQ => by
    unfold Spec.compare Policy.unpack2; rw [hfi]; dsimp only
    unfold NondetFloat.compare at hQ; rwa [← val_cmp_eq_cmp]

theorem gradual_cmpPred_sound (hfi : P.flushInput f = none) (p : CmpPred) (a b : Bits f) :
    (NondetFloat.cmpPred (cmpPredToCore p) (ofIEEE a) (ofIEEE b)).Allows (CmpPred.spec P f p a b) :=
  fun Q hQ => by
    rw [CmpPred.spec_eq_holds, ← cmpPred_holds_eq, ← CmpPred.compare_fst]
    exact gradual_compare_sound hfi false a b (fun c => Q ((cmpPredToCore p).holds c)) hQ

theorem gradual_minMax754_sound (hP : PolicyAdmissible P f) (hfi : P.flushInput f = none)
    (max : Bool) (a b : Bits f) :
    (NondetFloat.minMax max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMax754 P f max a
        b).1) :=
  fun Q hQ => by
    unfold Spec.minMax754 Policy.unpack2; rw [hfi]; dsimp only
    unfold NondetFloat.minMax minMaxCore NondetFloat.compare at hQ; simp only [id_eq] at hQ
    by_cases hnan : (a.isNaN || b.isNaN) = true
    · obtain ⟨r, _, hsome, hq⟩ := hP.nan2_isQNaN a b hnan
      rw [hsome]; rw [isNaN_toCore, isNaN_toCore, hnan] at hQ;
          exact hQ _ ((isQNaN_toCore r).trans hq)
    · have ha : a.isNaN = false := by cases h : a.isNaN <;> simp_all
      have hb : b.isNaN = false := by cases h : b.isNaN <;> simp_all
      rw [hP.lawful.nan2_none a b ha hb]
      rw [isNaN_toCore, isNaN_toCore, show (a.isNaN || b.isNaN) = false by simp [ha, hb]] at hQ
      exact minMaxSel_allows max ha hb Q hQ

theorem gradual_minMaxNumber754_sound (hP : PolicyAdmissible P f) (hfi : P.flushInput f = none)
    (max : Bool) (a b : Bits f) :
    (NondetFloat.minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (Spec.minMaxNumber754 P f max a b).1) := fun Q hQ => by
  unfold Spec.minMaxNumber754 Policy.unpack2; rw [hfi]; dsimp only
  unfold NondetFloat.minMaxNum minMaxNumCore NondetFloat.compare at hQ;
      simp only [id_eq, isNaN_toCore] at hQ
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp only [ha, hb, Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true,
        ↓reduceIte] at hQ ⊢
  · exact minMaxSel_allows max ha hb Q hQ
  · exact hQ.1
  · exact hQ.1
  · obtain ⟨r, _, hsome, hq⟩ := hP.nan2_isQNaN a b (by simp [ha])
    rw [hsome]; exact hQ _ ((isQNaN_toCore r).trans hq)

/-! ## Section 2: Flush-Oblivious (`NondetMaybeFlushFloat`) Generic `Policy` Soundness -/

section MaybeFlushNoFlush
variable (hP : PolicyAdmissible P f) (hfl : P.flushInput f = none) (rm : RoundingMode)
include hP hfl rm

theorem spec_sub_noFlush (a b : Bits f) :
    (NondetMaybeFlushFloat.realize f.toCore ((ofIEEE a).val.add (ofIEEE b).neg.val)).Allows
      (ofIEEE (Spec.sub P f rm a b).1) :=
  spec_sub_noFlush_gen hP hfl rm (realizeSound_maybeFlush rm) a b

theorem spec_sqrt_noFlush (a : Bits f) :
    (NondetMaybeFlushFloat.realize f.toCore (ofIEEE a).val.sqrt).Allows
      (ofIEEE (Spec.sqrt P f rm a).1) :=
  spec_sqrt_noFlush_gen hP hfl rm (realizeSound_maybeFlush rm) a

theorem spec_fma_noFlush (a b c : Bits f) :
    (NondetMaybeFlushFloat.realize f.toCore (((ofIEEE a).val.mul (ofIEEE b).val).add (ofIEEE
        c).val)).Allows
      (ofIEEE (Spec.fma P f rm a b c).1) :=
  spec_fma_noFlush_gen hP hfl rm (realizeSound_maybeFlush rm) a b c

end MaybeFlushNoFlush

section MaybeFlushSound
variable (hP : PolicyAdmissible P f) (rm : RoundingMode)
include hP rm

theorem spec_sub_sound (a b : Bits f) :
    (NondetMaybeFlushFloat.sub (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.sub P f rm a b).1) := by
  unfold NondetMaybeFlushFloat.sub NondetMaybeFlushFloat.add NondetMaybeFlushFloat.round2 fl2
      Spec.sub
  rw [neg_toCore]
  have hflush_neg : ∀ (d : Bool) (c : Bits f),
      (ofIEEE (Spec.neg f c)).flush d = ((ofIEEE c).flush d).neg := fun d c => by
    unfold CoreBits.flush
    rw [← neg_toCore, isSubnormal_toCore, neg_toCore, isSubnormal_toCore,
      Spec.isSubnormal_neg, sign_toCore, sign_toCore, Spec.sign_neg]
    cases d <;> cases c.isSubnormal <;> simp [neg_toCore, zero_toCore]
    congr 1; apply decode_injective; rw [Spec.decode_neg, Spec.decode_zero hf.wf,
        Spec.decode_zero hf.wf]
  intro Q hQ
  exact unpack2_flush (P := P) ofIEEE
    (fun x y => NondetMaybeFlushFloat.realize f.toCore (x.val.add y.neg.val)) a b _
    (spec_sub_noFlush hP.noFlush rfl rm) Q (fun d => by simpa [hflush_neg d b] using hQ d)

theorem spec_sqrt_sound (a : Bits f) :
    (NondetMaybeFlushFloat.sqrt (ofIEEE a)).Allows (ofIEEE (Spec.sqrt P f rm a).1) :=
  unpack1_flush ofIEEE (fun x => NondetMaybeFlushFloat.realize f.toCore x.val.sqrt) a _
    (spec_sqrt_noFlush hP.noFlush rfl rm)

theorem spec_fma_sound (x y z : Bits f) :
    (NondetMaybeFlushFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE (Spec.fma P f rm x
        y z).1) :=
  unpack3_flush ofIEEE (fun a b c => NondetMaybeFlushFloat.realize f.toCore ((a.val.mul b.val).add
      c.val))
    x y z _ (spec_fma_noFlush hP.noFlush rfl rm)

end MaybeFlushSound

omit f hf in
theorem spec_convert_noFlush {src dst : Format} [src.IsWF] [dst.IsWF]
    (hfl : P.flushInput src = none)
    (hnc : ∀ a : Bits src, a.isNaN = true → (P.nan.convert src dst a).1.isQNaN = true)
    (rm : RoundingMode) (a : Bits src) (hhook : P.convertHook rm src dst a = none) :
    (NondetMaybeFlushFloat.realize dst.toCore (ofIEEE a).val).Allows (ofIEEE (Spec.convert P rm src
        dst a).1) :=
  spec_convert_noFlush_gen hfl rm (realizeSound_maybeFlush rm) hnc a hhook

omit f hf in
theorem spec_convert_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (hnc : ∀ a : Bits src, a.isNaN = true → (P.nan.convert src dst a).1.isQNaN = true)
    (rm : RoundingMode) (a : Bits src) (hhook : P.convertHook rm src dst a = none) :
    (NondetMaybeFlushFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.convert P rm src dst a).1) := by
  unfold NondetMaybeFlushFloat.convert NondetMaybeFlushFloat.round1 fl1 Spec.convert; rw [hhook]
  exact unpack1_flush (f := src) ofIEEE (fun x =>
      NondetMaybeFlushFloat.realize dst.toCore x.val) a _ fun x =>
    spec_convert_noFlush (P := { P with flushInput := fun _ => none, convertHook := fun _ _ _ _ =>
        none })
      rfl hnc rm x rfl

theorem spec_ofInt_sound (rm : RoundingMode) (n : Int) :
    (NondetMaybeFlushFloat.ofInt (f := f.toCore) n).Allows (ofIEEE (Spec.ofInt P f rm n).1) :=
  fun _ hQ => hQ _ (policy_finite_rounds rm n false fun _ s hs => by simpa using hs)

private theorem spec_toIntBy_sound (rm : RoundingMode) {rnd : Rat → Int → Prop}
    (hrnd : ∀ v : Value f, rnd v.rat (Spec.roundInt f rm v))
    (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toIntBy rnd signed w (ofIEEE a)).Allows (Spec.toInt P f rm signed w
        a).1 := by
  unfold NondetMaybeFlushFloat.toIntBy fl1 Spec.toInt
  refine unpack1_flush (P := P) id (fun x Q =>
    match x.toRat? with
    | none => ∀ r, Q r
    | some q => ∀ t : Int, rnd q t → if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r,
        Q r) a _
    fun x => gradual_toIntBy_sound (P := { P with flushInput := fun _ =>
        none }) rfl rm hrnd signed w x

theorem spec_toInt_sound (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toInt signed w (ofIEEE a)).Allows (Spec.toInt P f rm signed w a).1 :=
  spec_toIntBy_sound rm (roundInt_intRnd_dyn rm) signed w a

theorem spec_toInt_trunc_sound (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toIntTrunc signed w (ofIEEE a)).Allows (Spec.toInt P f .towardZero
        signed w a).1 :=
  spec_toIntBy_sound .towardZero (fun v => (intRnd_trunc_iff_truncate v _).mpr rfl) signed w a

theorem spec_compare_sound (signaling : Bool) (a b : Bits f) :
    (NondetMaybeFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows (Spec.compare P f signaling a
        b).1.toOrdering :=
  unpack2_flush Spec.Cmp.toOrdering (fun x y Q => Q (x.val.cmp y.val)) a b _
    fun _ _ _ hQ => by rwa [← val_cmp_eq_cmp]

theorem spec_cmpPred_sound (p : CmpPred) (a b : Bits f) :
    (NondetMaybeFlushFloat.cmpPred (cmpPredToCore p) (ofIEEE a) (ofIEEE b)).Allows (CmpPred.spec P
        f p a b) :=
  fun Q hQ => by
    rw [CmpPred.spec_eq_holds, ← cmpPred_holds_eq, ← CmpPred.compare_fst]
    exact spec_compare_sound false a b (fun c => Q ((cmpPredToCore p).holds c)) hQ

theorem spec_minMax754_sound (hP : PolicyAdmissible P f) (max : Bool) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMax max id (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (Spec.minMax754 P f max a b).1) := by
  unfold NondetMaybeFlushFloat.minMax fl2 Spec.minMax754
  exact unpack2_flush ofIEEE (minMaxCore (fun x y Q => Q (x.val.cmp y.val)) max id) a b _
    fun x y => gradual_minMax754_sound hP.noFlush rfl max x y

theorem spec_minMaxNumber754_sound (hP : PolicyAdmissible P f) (max : Bool) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (Spec.minMaxNumber754 P f max a b).1) := by
  unfold NondetMaybeFlushFloat.minMaxNum fl2 Spec.minMaxNumber754
  exact unpack2_flush ofIEEE (minMaxNumCore (fun x y Q => Q (x.val.cmp y.val)) max id) a b _
    fun x y => gradual_minMaxNumber754_sound hP.noFlush rfl max x y

end Core

end Soundness
