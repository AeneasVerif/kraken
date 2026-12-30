/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Soundness.Policy
public import X86Float.API.Basic
public import X86Float.APIEnv.Basic
public import X86Float.CmpPred
public import X86Float.C.Basic
public import X86Float.X87.Policy
import X86Float.Theory.Policy
import X86Float.Theory.QuietNaN
import X86Float.Theory.Representable
import X86Float.Theory.Env

public section

/-!
# x86-64 Soundness (All 65,536 MXCSR States, SSE/AVX/FMA3, C11 Annex F, & x87)

Proves every `X86Float` operation sound against both `NondetMaybeFlushFloat` (all 65,536 MXCSR
states) and `NondetFloat` (`env.daz = false ∧ env.ftz = false`), including `x86Policy`,
`x87Policy`, `x87StorePolicy`, SSE `min`/`max`, and `X86Float.C.toUIntAnnexF`.
-/

namespace Soundness.X86

open IEEEFloat IEEEFloat.Spec IEEEFloat.RatPow IEEEFloat.Grid
open Soundness.Bridge Soundness.Round
open X86Float
open NondetFloatCore (Ideal WP Val InRange ratTrunc SignOk)
open NondetFloatCore renaming Bits → CoreBits, Format → CoreFormat

/-! ## `x86Policy`, `x87Policy`, & `x87StorePolicy` Admissibility -/

private theorem x86_propagate_qnan {f : Format} (hf : f.WF)
    {ops : List (Bits f)} (h : ops.any Bits.isNaN = true) :
    ∃ r fl, NaN.propagate ops = some (r, fl) ∧ r.isQNaN = true := by
  unfold NaN.propagate
  cases hn : ops.find? Bits.isNaN with
  | none => obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp h; simp_all [List.find?_eq_none]
  | some n => exact ⟨_, _, rfl, Bits.isQNaN_quiet hf (List.find?_some hn)⟩

theorem x86Policy_admissible {f : Format} [hf : f.IsWF] : PolicyAdmissible x86Policy f where
  lawful := x86Policy_nan_lawful
  nan1_isQNaN a ha := x86_propagate_qnan hf.wf (by simp [ha])
  nan2_isQNaN a b hab := x86_propagate_qnan hf.wf (by simp [hab])
  nan3_isQNaN x y z hxyz := x86_propagate_qnan hf.wf (by simpa [Bool.or_assoc] using hxyz)
  defaultNaN_isQNaN := (NaN.default_spec hf.wf).1

theorem x86_convert_qnan (src dst : Format) [hdst : dst.IsWF] (a : Bits src)
    (_ : a.isNaN = true) : (x86Policy.nan.convert src dst a).1.isQNaN = true :=
  (NaN.convert_isQNaN src dst hdst.wf a).1

private theorem x87_foldl_isNaN {f : Format} :
    ∀ (ns : List (Bits f)) (w : Bits f), w.isNaN = true → (∀ x ∈ ns, x.isNaN = true) →
      (ns.foldl (fun w c => if X87.nanWins c w then c else w) w).isNaN = true
  | [], _, hw, _ => hw
  | c :: cs, w, hw, hall =>
    x87_foldl_isNaN cs _ (by dsimp only; split; exact hall c List.mem_cons_self; exact hw)
      (fun x hx => hall x (List.mem_cons_of_mem c hx))

private theorem x87_propagate_none {f : Format} {ops : List (Bits f)}
    (h : ∀ x ∈ ops, x.isNaN = false) : X87.propagate ops = none := by
  unfold X87.propagate; rw [List.filter_eq_nil_iff.mpr fun x hx => by simp [h x hx]]

private theorem x87_propagate_qnan {f : Format} (hf : f.WF)
    {ops : List (Bits f)} (h : ops.any Bits.isNaN = true) :
    ∃ r fl, X87.propagate ops = some (r, fl) ∧ r.isQNaN = true := by
  unfold X87.propagate
  cases hfilt : ops.filter Bits.isNaN with
  | nil => obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp h; simp_all [List.filter_eq_nil_iff]
  | cons n ns =>
    have hmem : ∀ x ∈ n :: ns, x.isNaN = true := fun x hx => (List.mem_filter.mp (hfilt ▸ hx)).2
    exact ⟨_, _, rfl, Bits.isQNaN_quiet hf (x87_foldl_isNaN ns n (hmem n List.mem_cons_self)
      (fun x hx => hmem x (List.mem_cons_of_mem n hx)))⟩

private theorem x87_nan_lawful : x87Policy.nan.Lawful where
  nan1_none a ha := x87_propagate_none (by simp [ha])
  nan2_none a b ha hb := x87_propagate_none (by simp [ha, hb])
  nan3_none x y z hx hy hz := x87_propagate_none (by simp [hx, hy, hz])
  defaultNaN_isNaN _ hf := NaN.default_isNaN hf

theorem x87Policy_admissible {f : Format} [hf : f.IsWF] : PolicyAdmissible x87Policy f where
  lawful := x87_nan_lawful
  nan1_isQNaN a ha := x87_propagate_qnan hf.wf (by simp [ha])
  nan2_isQNaN a b hab := x87_propagate_qnan hf.wf (by simp [hab])
  nan3_isQNaN x y z hxyz := x87_propagate_qnan hf.wf (by simpa [Bool.or_assoc] using hxyz)
  defaultNaN_isQNaN := (NaN.default_spec hf.wf).1

theorem x87StorePolicy_admissible {f : Format} [hf : f.IsWF] : PolicyAdmissible x87StorePolicy f :=
  { x87Policy_admissible with }

/-! ## Master MXCSR Environment Soundness (`EnvOps.rounded`, `unrounded`, `daz`) -/

private theorem rep_two_emin {f : Format} (hf : f.WF) (s : Bool) :
    Representable f (if s then -((2 : Rat) ^ f.emin) else (2 : Rat) ^ f.emin) := by
  have hpos : Representable f ((2 : Rat) ^ f.emin) :=
    representable_of_onGrid_nonneg hf (pow_onGrid hf (Int.le_refl _))
      (Rat.le_of_lt (two_zpow_pos _))
      (Rat.le_trans (two_zpow_le_iff.mpr (emin_le_emax hf)) (pow_emax_le_maxFiniteRat hf))
  cases s; exact hpos; exact representable_neg.mpr hpos

theorem format_wide_isWF (f : Format) [hf : f.IsWF] : f.wide.IsWF :=
  ⟨⟨by unfold Format.wide; have := hf.wf.1; lia, hf.wf.2⟩⟩

theorem format_convWide_isWF (src dst : Format) [hdst : dst.IsWF] :
    (Format.convWide src dst).IsWF :=
  ⟨⟨by unfold Format.convWide Format.wide; have := hdst.wf.1; lia, hdst.wf.2⟩⟩

theorem format_intWide_isWF (f : Format) [hf : f.IsWF] (n : Int) : (f.intWide n).IsWF :=
  ⟨⟨by unfold Format.intWide Format.wide; have := hf.wf.1; lia, hf.wf.2⟩⟩

private theorem wide_e_le (f : Format) : f.e ≤ f.wide.e := by unfold Format.wide; lia

theorem daz_eq_flush {f : Format} [f.IsWF] (env : Env) (a : Bits f) :
    ofIEEE (EnvOps.daz env a) = (ofIEEE a).flush env.daz := by
  unfold EnvOps.daz CoreBits.flush; rw [isSubnormal_toCore, sign_toCore, zero_toCore]
  cases env.daz <;> cases a.isSubnormal <;> rfl

/-- Exact widening `EnvOps.widen` preserves `NondetFloatCore.Bits.val` identically. -/
theorem val_widen {f : Format} [hf : f.IsWF] (a : Bits f) :
    letI : f.wide.IsWF := format_wide_isWF f
    (ofIEEE (EnvOps.widen a)).val = (ofIEEE a).val := by
  letI : f.wide.IsWF := format_wide_isWF f
  cases hda : decode a with
  | nan _ _ =>
    have han : a.isNaN = true := by simp [Bits.isNaN, hda, Value.isNaN]
    have hq : (EnvOps.widen a).isQNaN = true := by
      simp only [EnvOps.widen, SSE.convert_eq_cases, hda]
      exact (NaN.convert_isQNaN f f.wide (format_wide_isWF f).wf a).1
    rw [val_nan han, val_nan (by rw [Bits.isQNaN_eq] at hq; exact (Bool.and_eq_true_iff.mp hq).1)]
  | inf s =>
    have hinf : decode (EnvOps.widen a) = Value.inf s := by
      simp only [EnvOps.widen, SSE.convert_eq_cases, hda]; exact decode_encode trivial
    rw [val_inf hda, val_inf hinf]
  | finite _ _ _ =>
    obtain ⟨v, hconv, hv, hfin, hs, htr⟩ := convert_finite hf.wf (format_wide_isWF f).wf
      (Nat.le_refl _) (wide_e_le f) .nearestEven a (by simp [hda, Value.isFinite])
    cases v with
    | nan _ _ | inf _ => simp [Value.isFinite] at hfin
    | finite _ _ _ =>
      simp only [EnvOps.widen, hconv, val_toCore_finite a hda,
          val_toCore_finite _ (decode_encode hv)]
      simp only [hda, Value.sign] at hs; subst hs; congr 1; unfold Value.rat; rw [htr, hda]

private theorem rat_abs_lt_iff {q b : Rat} : q.abs < b ↔ -b < q ∧ q < b := by
  unfold Rat.abs; split <;> grind

private theorem rounds_signOk {fm : CoreFormat} {q : Rat} {zs : Option Bool}
    {r : CoreBits fm} (hr : NondetMaybeFlushFloat.Rounds fm q zs r) : SignOk q zs r.sign := by
  unfold NondetMaybeFlushFloat.Rounds at hr
  cases hv : r.val with
  | nan => rw [hv] at hr; exact hr.elim
  | inf _ => rw [hv] at hr; rw [bits_val_inf_sign_eq hv]; exact hr.1
  | fin _ _ => rw [hv] at hr; rw [bits_val_sign_eq hv]; exact hr.1

private theorem rounds_flush_same_sign {f : Format} [f.IsWF] {q : Rat} {zs : Option Bool} {r : Bits
    f}
    (hr : NondetMaybeFlushFloat.Rounds f.toCore q zs (ofIEEE r)) (htiny : q.abs < (2 : Rat) ^
        f.emin) :
    NondetMaybeFlushFloat.Rounds f.toCore q zs (ofIEEE (Spec.zero f r.sign)) := by
  unfold NondetMaybeFlushFloat.Rounds; rw [val_zero]
  exact ⟨sign_toCore r ▸ rounds_signOk hr, Or.inr ⟨rfl, toCore_minNormal (f := f) ▸ htiny⟩⟩

/-- Master x86-64 MXCSR rounding theorem across all 65,536 MXCSR states. -/
theorem rounded_allows {f w : Format} [hf : f.IsWF] [hw : w.IsWF]
    (hp : f.p ≤ w.p) (he : f.e ≤ w.e) (env : Env)
    {ideal : Ideal} {narrow : Bits f × Flags} {wide : Bits w × Flags} {res : Bits f} {fl : Flags}
    (hok : EnvOps.rounded env narrow wide = .ok res fl)
    (hN : (NondetMaybeFlushFloat.realize f.toCore ideal).Allows (ofIEEE narrow.1))
    (hW : (NondetMaybeFlushFloat.realize w.toCore ideal).Allows (ofIEEE wide.1)) :
    (NondetMaybeFlushFloat.realize f.toCore ideal).Allows (ofIEEE res) := by
  rcases narrow with ⟨r0, fl0⟩
  unfold EnvOps.rounded at hok; dsimp only at hok hN
  repeat (split at hok; · cases hok)
  split at hok
  · rename_i hftz; split at hok; · cases hok
    cases hok
    have htinyW : EnvOps.tinyWide f wide.1 = true := (Bool.and_eq_true_iff.mp hftz).2
    unfold EnvOps.tinyWide at htinyW
    cases htrW : (decode wide.1).toRat? with
    | none => simp [htrW] at htinyW
    | some q' =>
      rw [htrW, decide_eq_true_eq] at htinyW; obtain ⟨hq'0, hq'lt⟩ := htinyW
      have hq'b : -((2 : Rat) ^ f.emin) < q' ∧ q' < (2 : Rat) ^ f.emin := by
        split at hq'lt <;> grind
      have htrW' : (ofIEEE wide.1).toRat? = some q' := (toRat?_toCore wide.1).trans htrW
      have hvalW := bits_toRat?_eq_some_iff.mp htrW'
      have hrep : ∀ s : Bool, NondetFloatCore.Representable w.toCore
          (if s then -((2 : Rat) ^ f.emin) else (2 : Rat) ^ f.emin) := fun s =>
        (representable_toCore _).mpr ((rep_two_emin hf.wf s).widen hf.wf hw.wf hp he)
      cases ideal with
      | nan =>
        have hq := hW _ fun _ h => h
        simp [CoreBits.isQNaN, bits_isNaN_false_of_toRat? htrW'] at hq
      | inf s =>
        have hi := congrArg CoreBits.val (hW (· = CoreBits.inf w.toCore s) rfl)
        rw [hvalW, inf_toCore, val_inf (a := Spec.inf w s) (decode_encode (v :=
            Value.inf s) trivial)] at hi
        cases hi
      | fin q zs =>
        have hrW : NondetMaybeFlushFloat.Rounds w.toCore q zs (ofIEEE wide.1) := hW _ fun _ h => h
        unfold NondetMaybeFlushFloat.Rounds at hrW; rw [hvalW] at hrW
        have hbrW := hrW.2.resolve_right fun h => hq'0 h.1
        have hq_abs : q.abs < (2 : Rat) ^ f.emin := rat_abs_lt_iff.mpr ⟨
          Rat.not_le.mp fun hle => by have := (hbrW _ (hrep true)).2 hle; grind,
          Rat.not_le.mp fun hle => by have := (hbrW _ (hrep false)).1 hle; grind⟩
        exact fun _ hQ => hQ _ (rounds_flush_same_sign (hN _ fun _ h => h) hq_abs)
      | sqrt x =>
        obtain ⟨rvW, hrvW, hcaseW⟩ := hW _ fun _ h => h
        rw [hvalW] at hrvW; injection hrvW with _ hqeq; subst hqeq
        have hbrW := hcaseW.resolve_right fun h => hq'0 h.1
        have hx_lt : x < (2 : Rat) ^ (2 * f.emin) := Rat.not_le.mp fun hge => by
          have hsq : (2 : Rat) ^ f.emin * (2 : Rat) ^ f.emin = (2 : Rat) ^ (2 * f.emin) := by
            rw [← two_zpow_add, show f.emin + f.emin = 2 * f.emin by lia]
          have := (hbrW _ (by simpa using hrep false)).1 (Or.inr (by rw [hsq]; exact hge)); grind
        obtain ⟨_, hvalN, _⟩ := hN _ fun _ h => h
        have hsign : r0.sign = false := sign_toCore r0 ▸ bits_val_sign_eq hvalN
        show (NondetMaybeFlushFloat.realize f.toCore (.sqrt x)).Allows (ofIEEE (Spec.zero f
            r0.sign))
        rw [hsign]; exact fun _ hQ => hQ _ (sqrtRounds_flush_zero hx_lt)
  · split at hok; · cases hok
    cases hok; exact hN

theorem rounded_ok_noFtz {f w : Format} {env : Env} (hftz : env.ftz = false)
    {narrow : Bits f × Flags} {wide : Bits w × Flags} {res : Bits f} {fl : Flags}
    (hok : EnvOps.rounded env narrow wide = .ok res fl) : res = narrow.1 := by
  rcases narrow with ⟨_, _⟩; unfold EnvOps.rounded at hok; dsimp only at hok
  repeat (split at hok; · cases hok)
  simp only [hftz, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
  split at hok; · cases hok
  cases hok; rfl

theorem unrounded_ok_eq {α : Type} {env : Env} {p : α × Flags} {r : α} {fl : Flags}
    (hok : EnvOps.unrounded env p = .ok r fl) : r = p.1 := by
  rcases p with ⟨_, _⟩; unfold EnvOps.unrounded at hok; dsimp only at hok
  repeat (split at hok; · cases hok)
  cases hok; rfl

/-! ## All 65,536 MXCSR States (`NondetMaybeFlushFloat`) & `DAZ = FTZ = 0` (`NondetFloat`) -/

section EnvOpsSound
variable {f : Format} [hf : f.IsWF]

private theorem flush_neg_eq (d : Bool) (c : Bits f) :
    (ofIEEE c).neg.flush d = ((ofIEEE c).flush d).neg := by
  unfold CoreBits.flush
  rw [neg_toCore, isSubnormal_toCore, isSubnormal_toCore, Spec.isSubnormal_neg,
    sign_toCore, sign_toCore, Spec.sign_neg]
  cases d <;> cases c.isSubnormal <;> simp only [Bool.false_and, Bool.and_false, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, zero_toCore, neg_toCore]
  congr 1; apply decode_injective
  rw [RoundInterval.decode_neg, Spec.zero, Spec.zero,
    decode_encode (zero_valid _), decode_encode (zero_valid _)]; rfl

private theorem val_neg {f : Format} [f.IsWF] (a : Bits f) :
    (ofIEEE a).neg.val = match (ofIEEE a).val with
      | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q) := by
  rw [neg_toCore]
  cases hd : decode a with
  | nan _ _ =>
    rw [val_nan (by simp [Bits.isNaN, RoundInterval.decode_neg, hd, Value.isNaN, Value.negate]),
      val_nan (by simp [Bits.isNaN, hd, Value.isNaN])]
  | inf _ => rw [val_inf hd, val_inf (by rw [RoundInterval.decode_neg, hd]; rfl)]
  | finite s _ _ =>
    rw [val_toCore_finite a hd, val_toCore_finite _ (by rw [RoundInterval.decode_neg, hd]; rfl)]
    congr 1; simp only [Value.rat, Value.toRat?_finite, Option.getD_some, Value.sig, Value.qexp]
    cases s <;> simp [Value.signRat] <;> grind

private theorem flush_flush (d1 d2 : Bool) (a : Bits f) :
    ((ofIEEE a).flush d1).flush d2 = (ofIEEE a).flush (d1 || d2) := by
  unfold CoreBits.flush; cases d1 <;> cases hsub : (ofIEEE a).isSubnormal <;> simp [hsub]
  have hz : (CoreBits.zero f.toCore (ofIEEE a).sign).isSubnormal = false := by
    rw [zero_toCore, isSubnormal_toCore]; unfold Bits.isSubnormal Spec.zero
    rw [decode_encode (zero_valid _)]; rfl
  simp [hz]

private theorem envOps_round2 {op : Val → Val → Ideal}
    (spec : ∀ (f : Format), RoundingMode → Bits f → Bits f → Bits f × Flags)
    (hspec : ∀ (f : Format) [f.IsWF] (rm : RoundingMode) (a b : Bits f),
      (NondetMaybeFlushFloat.realize f.toCore (op (ofIEEE a).val (ofIEEE b).val)).Allows (ofIEEE
          (spec f rm a b).1))
    (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.rounded env (spec f env.mode (EnvOps.daz env a) (EnvOps.daz env b))
      (spec f.wide env.mode (EnvOps.widen (EnvOps.daz env a)) (EnvOps.widen (EnvOps.daz env b))) =
          .ok r fl) :
    (NondetMaybeFlushFloat.round2 op (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := fun Q hQ => by
  haveI := format_wide_isWF f
  have hW := hspec f.wide env.mode (EnvOps.widen (EnvOps.daz env a)) (EnvOps.widen (EnvOps.daz env
      b))
  rw [val_widen, val_widen] at hW
  exact rounded_allows (f := f) (w := f.wide) (Nat.le_refl _) (wide_e_le f) env hok
    (hspec f env.mode _ _) hW Q (daz_eq_flush env a ▸ daz_eq_flush env b ▸ hQ env.daz)

theorem envOps_add_sound (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.add f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.add (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  envOps_round2 (Spec.add x86Policy) (fun _ _ =>
      spec_add_noFlush x86Policy_admissible rfl) env a b hok

theorem envOps_sub_sound (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.sub f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.sub (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := fun Q hQ => by
  haveI := format_wide_isWF f; unfold EnvOps.sub at hok
  have hW := spec_sub_noFlush (f := f.wide) x86Policy_admissible rfl env.mode
    (EnvOps.widen (EnvOps.daz env a)) (EnvOps.widen (EnvOps.daz env b))
  rw [val_widen, val_neg, val_widen, ← val_neg] at hW
  exact rounded_allows (f := f) (w := f.wide) (Nat.le_refl _) (wide_e_le f) env hok
    (spec_sub_noFlush x86Policy_admissible rfl env.mode _ _) hW Q
    (daz_eq_flush env a ▸ daz_eq_flush env b ▸ flush_neg_eq env.daz b ▸ hQ env.daz)

theorem envOps_mul_sound (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.mul f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.mul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  envOps_round2 (Spec.mul x86Policy) (fun _ _ =>
      spec_mul_noFlush x86Policy_admissible rfl) env a b hok

theorem envOps_div_sound (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.div f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.div (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  envOps_round2 (Spec.div x86Policy) (fun _ _ =>
      spec_div_noFlush x86Policy_admissible rfl) env a b hok

theorem envOps_sqrt_sound (env : Env) (a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.sqrt f env a = .ok r fl) :
    (NondetMaybeFlushFloat.sqrt (ofIEEE a)).Allows (ofIEEE r) := fun Q hQ => by
  haveI := format_wide_isWF f; unfold EnvOps.sqrt at hok
  have hW := spec_sqrt_noFlush (f := f.wide) x86Policy_admissible rfl env.mode (EnvOps.widen
      (EnvOps.daz env a))
  rw [val_widen] at hW
  exact rounded_allows (f := f) (w := f.wide) (Nat.le_refl _) (wide_e_le f) env hok
    (spec_sqrt_noFlush x86Policy_admissible rfl env.mode _) hW Q (daz_eq_flush env a ▸ hQ env.daz)

theorem envOps_fma_sound (env : Env) (x y z : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fma f env x y z = .ok r fl) :
    (NondetMaybeFlushFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE r) := fun Q hQ => by
  haveI := format_wide_isWF f; unfold EnvOps.fma at hok
  have hW := spec_fma_noFlush (f := f.wide) x86Policy_admissible rfl env.mode
    (EnvOps.widen (EnvOps.daz env x)) (EnvOps.widen (EnvOps.daz env y)) (EnvOps.widen (EnvOps.daz
        env z))
  rw [val_widen, val_widen, val_widen] at hW
  exact rounded_allows (f := f) (w := f.wide) (Nat.le_refl _) (wide_e_le f) env hok
    (spec_fma_noFlush x86Policy_admissible rfl env.mode _ _ _) hW Q
    (daz_eq_flush env x ▸ daz_eq_flush env y ▸ daz_eq_flush env z ▸ hQ env.daz)

omit f hf in
theorem envOps_convert_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (a : Bits src) {r : Bits dst} {fl : Flags} (hok : EnvOps.convert src dst env a =
        .ok r fl) :
    (NondetMaybeFlushFloat.convert (src := src.toCore) (dst :=
        dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  fun Q hQ => by
    haveI := format_convWide_isWF src dst; unfold EnvOps.convert at hok
    exact rounded_allows (f := dst) (w := Format.convWide src dst) (Nat.le_refl _)
      (by unfold Format.convWide Format.wide; lia) env hok
      (spec_convert_noFlush (P := x86Policy) rfl (x86_convert_qnan src dst) env.mode _ rfl)
      (spec_convert_noFlush (P := x86Policy) (dst := Format.convWide src dst)
        rfl (x86_convert_qnan src _) env.mode _ rfl) Q (daz_eq_flush env a ▸ hQ env.daz)

theorem envOps_ofInt_sound (env : Env) (n : Int) {r : Bits f} {fl : Flags}
    (hok : EnvOps.ofInt f env n = .ok r fl) :
    (NondetMaybeFlushFloat.ofInt (f := f.toCore) n).Allows (ofIEEE r) := by
  haveI := format_intWide_isWF f n; unfold EnvOps.ofInt at hok
  exact rounded_allows (f := f) (w := f.intWide n) (Nat.le_refl _)
    (by unfold Format.intWide Format.wide; lia) env hok
    (spec_ofInt_sound (P := x86Policy) env.mode n)
    (spec_ofInt_sound (P := x86Policy) (f := f.intWide n) env.mode n)

theorem envOps_cvtt_sound (env : Env) (w : Nat) (a : Bits f) {r : BitVec w} {fl : Flags}
    (hok : EnvOps.cvtt f env w a = .ok r fl) :
    (NondetMaybeFlushFloat.toIntTrunc true w (ofIEEE a)).Allows r := fun Q hQ => by
  rw [unrounded_ok_eq hok]
  exact spec_toInt_trunc_sound (P := x86Policy) true w (EnvOps.daz env a) Q fun d => by
    simpa [daz_eq_flush, flush_flush] using hQ (env.daz || d)

private theorem sse_minMax_allows (max d : Bool) (a b : Bits f) {a' b' : Bits f}
    (ha : ofIEEE a' = (ofIEEE a).flush d) (hb : ofIEEE b' = (ofIEEE b).flush d) :
    (NondetMaybeFlushFloat.minMaxSSE max (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (if Spec.cmp f a' b' == (if max then .gt else .lt) then a' else b')) := fun Q hQ => by
  have h := hQ d; unfold NondetFloatCore.minMaxSSECore at h
  rw [← ha, ← hb, val_cmp_eq_cmp] at h
  cases hcmp : Spec.cmp f a' b' <;> cases max <;> simpa [hcmp, Spec.Cmp.toOrdering] using h

theorem sse_min_gradual_sound (a b : Bits f) :
    (NondetFloat.minMaxSSE false (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (SSE.min f a b).1) :=
        fun Q hQ => by
  unfold NondetFloat.minMaxSSE NondetFloatCore.minMaxSSECore NondetFloat.compare at hQ
  rw [val_cmp_eq_cmp] at hQ; unfold SSE.min; dsimp only
  cases hcmp : Spec.cmp f a b <;> simpa [hcmp, Spec.Cmp.toOrdering] using hQ

theorem sse_max_gradual_sound (a b : Bits f) :
    (NondetFloat.minMaxSSE true (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (SSE.max f a b).1) :=
        fun Q hQ => by
  unfold NondetFloat.minMaxSSE NondetFloatCore.minMaxSSECore NondetFloat.compare at hQ
  rw [val_cmp_eq_cmp] at hQ; unfold SSE.max; dsimp only
  cases hcmp : Spec.cmp f a b <;> simpa [hcmp, Spec.Cmp.toOrdering] using hQ

theorem sse_min_sound (a b : Bits f) :
    (NondetMaybeFlushFloat.minMaxSSE false (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (SSE.min f a
        b).1) :=
  minMaxSSE_gradual_to_maybeFlush (sse_min_gradual_sound a b)

theorem sse_max_sound (a b : Bits f) :
    (NondetMaybeFlushFloat.minMaxSSE true (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (SSE.max f a
        b).1) :=
  minMaxSSE_gradual_to_maybeFlush (sse_max_gradual_sound a b)

theorem envOps_min_sound (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.min f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.minMaxSSE false (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  unrounded_ok_eq hok ▸ sse_minMax_allows false env.daz a b (daz_eq_flush env a) (daz_eq_flush env
      b)

theorem envOps_max_sound (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.max f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.minMaxSSE true (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  unrounded_ok_eq hok ▸ sse_minMax_allows true env.daz a b (daz_eq_flush env a) (daz_eq_flush env b)

private theorem envOps_cmp_sound (env : Env) (sig : Bool) (a b : Bits f) {c : Spec.Cmp} {fl : Flags}
    (hok : EnvOps.unrounded env (Spec.compare x86Policy f sig (EnvOps.daz env a) (EnvOps.daz env
        b)) = .ok c fl) :
    (NondetMaybeFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering := fun Q hQ => by
  rw [unrounded_ok_eq hok]; have h := hQ env.daz
  rwa [← daz_eq_flush env a, ← daz_eq_flush env b, val_cmp_eq_cmp] at h

theorem envOps_ucomi_sound (env : Env) (a b : Bits f) {c : Spec.Cmp} {fl : Flags}
    (hok : EnvOps.ucomi f env a b = .ok c fl) :
    (NondetMaybeFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering :=
  envOps_cmp_sound env false a b hok

theorem envOps_comi_sound (env : Env) (a b : Bits f) {c : Spec.Cmp} {fl : Flags}
    (hok : EnvOps.comi f env a b = .ok c fl) :
    (NondetMaybeFlushFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering :=
  envOps_cmp_sound env true a b hok

/-! ### `NondetFloat` Gradual-Underflow Soundness (`env.daz = false ∧ env.ftz = false`, all 4 modes)
-/

local macro "mk_envOps_binop_gradual" name:ident op:ident envOp:ident gradual:ident : command => `(
  theorem $name (env : Env) (hdaz : env.daz = false) (hftz : env.ftz = false)
      (a b : Bits f) {r : Bits f} {fl : Flags} (hok : $envOp f env a b = .ok r fl) :
      ($op (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
    rw [rounded_ok_noFtz hftz hok, EnvOps.daz_of_not env hdaz, EnvOps.daz_of_not env hdaz]
    exact $gradual x86Policy_admissible rfl rfl env.mode a b)

mk_envOps_binop_gradual envOps_add_gradual_sound NondetFloat.add EnvOps.add gradual_add_sound
mk_envOps_binop_gradual envOps_sub_gradual_sound NondetFloat.sub EnvOps.sub gradual_sub_sound
mk_envOps_binop_gradual envOps_mul_gradual_sound NondetFloat.mul EnvOps.mul gradual_mul_sound
mk_envOps_binop_gradual envOps_div_gradual_sound NondetFloat.div EnvOps.div gradual_div_sound

theorem envOps_sqrt_gradual_sound (env : Env) (hdaz : env.daz = false) (hftz : env.ftz = false)
    (a : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.sqrt f env a = .ok r fl) :
    (NondetFloat.sqrt (ofIEEE a)).Allows (ofIEEE r) := by
  rw [rounded_ok_noFtz hftz hok, EnvOps.daz_of_not env hdaz]
  exact gradual_sqrt_sound x86Policy_admissible rfl rfl env.mode a

theorem envOps_fma_gradual_sound (env : Env) (hdaz : env.daz = false) (hftz : env.ftz = false)
    (x y z : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.fma f env x y z = .ok r fl) :
    (NondetFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE r) := by
  rw [rounded_ok_noFtz hftz hok, EnvOps.daz_of_not env hdaz, EnvOps.daz_of_not env hdaz,
    EnvOps.daz_of_not env hdaz]
  exact gradual_fma_sound x86Policy_admissible rfl rfl env.mode x y z

omit f hf in
theorem envOps_convert_gradual_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (hdaz : env.daz = false) (hftz : env.ftz = false) (a : Bits src)
    {r : Bits dst} {fl : Flags} (hok : EnvOps.convert src dst env a = .ok r fl) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) := by
  rw [rounded_ok_noFtz hftz hok, EnvOps.daz_of_not env hdaz]
  exact gradual_convert_sound (P := x86Policy) rfl rfl (x86_convert_qnan src dst) env.mode a rfl

theorem envOps_ofInt_gradual_sound (env : Env) (hftz : env.ftz = false) (n : Int)
    {r : Bits f} {fl : Flags} (hok : EnvOps.ofInt f env n = .ok r fl) :
    (NondetFloat.ofInt (f := f.toCore) n).Allows (ofIEEE r) := by
  rw [rounded_ok_noFtz hftz hok]; exact gradual_ofInt_sound (P := x86Policy) rfl env.mode n

theorem envOps_cvtt_gradual_sound (env : Env) (hdaz : env.daz = false) (w : Nat)
    (a : Bits f) {r : BitVec w} {fl : Flags} (hok : EnvOps.cvtt f env w a = .ok r fl) :
    (NondetFloat.toIntTrunc true w (ofIEEE a)).Allows r := by
  rw [unrounded_ok_eq hok, EnvOps.daz_of_not env hdaz]
  exact gradual_toInt_trunc_sound (P := x86Policy) rfl true w a

theorem envOps_min_gradual_sound (env : Env) (hdaz : env.daz = false)
    (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.min f env a b = .ok r fl) :
    (NondetFloat.minMaxSSE false (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
  rw [unrounded_ok_eq hok, EnvOps.daz_of_not env hdaz, EnvOps.daz_of_not env hdaz]
  exact sse_min_gradual_sound a b

theorem envOps_max_gradual_sound (env : Env) (hdaz : env.daz = false)
    (a b : Bits f) {r : Bits f} {fl : Flags} (hok : EnvOps.max f env a b = .ok r fl) :
    (NondetFloat.minMaxSSE true (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := by
  rw [unrounded_ok_eq hok, EnvOps.daz_of_not env hdaz, EnvOps.daz_of_not env hdaz]
  exact sse_max_gradual_sound a b

theorem envOps_ucomi_gradual_sound (env : Env) (hdaz : env.daz = false)
    (a b : Bits f) {c : Spec.Cmp} {fl : Flags} (hok : EnvOps.ucomi f env a b = .ok c fl) :
    (NondetFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering := by
  rw [unrounded_ok_eq hok, EnvOps.daz_of_not env hdaz, EnvOps.daz_of_not env hdaz]
  exact gradual_compare_sound (P := x86Policy) rfl false a b

theorem envOps_comi_gradual_sound (env : Env) (hdaz : env.daz = false)
    (a b : Bits f) {c : Spec.Cmp} {fl : Flags} (hok : EnvOps.comi f env a b = .ok c fl) :
    (NondetFloat.compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering := by
  rw [unrounded_ok_eq hok, EnvOps.daz_of_not env hdaz, EnvOps.daz_of_not env hdaz]
  exact gradual_compare_sound (P := x86Policy) rfl true a b

/-! ### `x87Policy` & `x87StorePolicy` Gradual (`NondetFloat`) Soundness -/

local macro "mk_x87_binop_gradual" name:ident op:ident specOp:ident gradual:ident : command => `(
  theorem $name (rm : RoundingMode) (a b : Bits f) :
      ($op (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($specOp x87Policy f rm a b).1) :=
    $gradual x87Policy_admissible rfl rfl rm a b)

mk_x87_binop_gradual x87_add_gradual_sound NondetFloat.add Spec.add gradual_add_sound
mk_x87_binop_gradual x87_sub_gradual_sound NondetFloat.sub Spec.sub gradual_sub_sound
mk_x87_binop_gradual x87_mul_gradual_sound NondetFloat.mul Spec.mul gradual_mul_sound
mk_x87_binop_gradual x87_div_gradual_sound NondetFloat.div Spec.div gradual_div_sound

theorem x87_sqrt_gradual_sound (rm : RoundingMode) (a : Bits f) :
    (NondetFloat.sqrt (ofIEEE a)).Allows (ofIEEE (Spec.sqrt x87Policy f rm a).1) :=
  gradual_sqrt_sound x87Policy_admissible rfl rfl rm a

omit f hf in
theorem x87_convert_gradual_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (rm : RoundingMode) (a : Bits src) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.convert x87Policy rm src dst a).1) :=
  gradual_convert_sound (P := x87Policy) rfl rfl (x86_convert_qnan src dst) rm a rfl

omit f hf in
theorem x87Store_convert_gradual_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (rm : RoundingMode) (a : Bits src) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.convert x87StorePolicy rm src dst a).1) :=
  gradual_convert_sound (P := x87StorePolicy) rfl rfl (x86_convert_qnan src dst) rm a rfl

theorem x87_ofInt_gradual_sound (rm : RoundingMode) (n : Int) :
    (NondetFloat.ofInt (f := f.toCore) n).Allows (ofIEEE (Spec.ofInt x87Policy f rm n).1) :=
  gradual_ofInt_sound (P := x87Policy) rfl rm n

theorem x87_toInt_gradual_sound (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetFloat.toInt signed w (ofIEEE a)).Allows (Spec.toInt x87Policy f rm signed w a).1 :=
  gradual_toInt_sound (P := x87Policy) rfl rm signed w a

theorem x87_compare_gradual_sound (signaling : Bool) (a b : Bits f) :
    (NondetFloat.compare (ofIEEE a) (ofIEEE b)).Allows (Spec.compare x87Policy f signaling a
        b).1.toOrdering :=
  gradual_compare_sound (P := x87Policy) rfl signaling a b

/-! ## C11 Annex F (`X86Float.C.toUIntAnnexF`) -/

theorem toUIntAnnexF_gradual_sound (w : Nat) (a : Bits f) :
    (NondetFloat.toIntTrunc false w (ofIEEE a)).Allows (X86Float.C.toUIntAnnexF w a).1 :=
        fun Q hQ => by
  have heq : Spec.toInt? f 0 (2 ^ w - 1) a = _ := gradual_toInt?_sound (f :=
      f) 0 (2 ^ w - 1) a (· = _) rfl
  unfold X86Float.C.toUIntAnnexF; rw [heq]
  unfold NondetFloat.toIntTrunc NondetFloat.toIntBy at hQ
  cases htr : (ofIEEE a).toRat? with
  | none => exact (htr ▸ hQ) _
  | some q =>
    have hspec := (htr ▸ hQ) (ratTrunc q) rfl
    have hiff : (0 ≤ ratTrunc q ∧ ratTrunc q ≤ 2 ^ w - 1) ↔ InRange false w (ratTrunc q) := by
      simp [InRange]; lia
    by_cases hb : 0 ≤ ratTrunc q ∧ ratTrunc q ≤ 2 ^ w - 1
    · simp only [hb, hiff.mp hb, and_self, ↓reduceIte] at hspec ⊢
      rwa [show BitVec.ofNat w (ratTrunc q).toNat = BitVec.ofInt w (ratTrunc q) by
        conv => rhs; rw [← Int.toNat_of_nonneg hb.1, BitVec.ofInt_natCast]]
    · simp only [hb, mt hiff.mpr hb, ↓reduceIte] at hspec ⊢; exact hspec _

theorem toUIntAnnexF_sound (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toIntTrunc false w (ofIEEE a)).Allows (X86Float.C.toUIntAnnexF w a).1 :=
  toIntBy_gradual_to_maybeFlush (toUIntAnnexF_gradual_sound w a)

end EnvOpsSound

/-! ## `X86Float.F32` & `X86Float.F64` Surface API Soundness -/

section SurfaceAPI

abbrev ofF32 (a : IEEEFloat.F32) : CoreBits Format.binary32.toCore := ofIEEE (f :=
    Format.binary32) a.toBits
abbrev ofF64 (a : IEEEFloat.F64) : CoreBits Format.binary64.toCore := ofIEEE (f :=
    Format.binary64) a.toBits

private theorem map_ok_allows {α β γ : Type} {o : Outcome α} {g : α → β} {h : β → γ}
    {r : β} {fl : Flags} {W : WP γ}
    (hok : o.map g = .ok r fl) (hsound : ∀ {x fl'}, o = .ok x fl' → W.Allows (h (g x))) :
    W.Allows (h r) := by
  cases ho : o with
  | fault _ => rw [ho] at hok; cases hok
  | ok _ _ => rw [ho] at hok; cases hok; exact hsound ho

local macro "mk_with_binop_quad" g32:ident s32:ident g64:ident s64:ident
    gop:ident sop:ident x32:ident x64:ident gradual:ident lift:ident : command => `(
  theorem $g32 (rm : RoundingMode) (a b : IEEEFloat.F32) :
      ($gop (ofF32 a) (ofF32 b)).Allows (ofF32 ($x32 rm a b).1) :=
    $gradual (f := .binary32) x86Policy_admissible rfl rfl rm a.toBits b.toBits
  theorem $s32 (rm : RoundingMode) (a b : IEEEFloat.F32) :
      ($sop (ofF32 a) (ofF32 b)).Allows (ofF32 ($x32 rm a b).1) := $lift ($g32 rm a b)
  theorem $g64 (rm : RoundingMode) (a b : IEEEFloat.F64) :
      ($gop (ofF64 a) (ofF64 b)).Allows (ofF64 ($x64 rm a b).1) :=
    $gradual (f := .binary64) x86Policy_admissible rfl rfl rm a.toBits b.toBits
  theorem $s64 (rm : RoundingMode) (a b : IEEEFloat.F64) :
      ($sop (ofF64 a) (ofF64 b)).Allows (ofF64 ($x64 rm a b).1) := $lift ($g64 rm a b))

local macro "mk_f64_env_binop" name:ident sop:ident xop:ident envThm:ident : command => `(
  theorem $name (env : Env) (a b : IEEEFloat.F64) {r : IEEEFloat.F64} {fl : Flags}
      (hok : $xop env a b = .ok r fl) : ($sop (ofF64 a) (ofF64 b)).Allows (ofF64 r) :=
    map_ok_allows hok ($envThm (f := .binary64) env a.toBits b.toBits))

mk_with_binop_quad f32_addWith_gradual_sound f32_addWith_sound f64_addWith_gradual_sound
    f64_addWith_sound
  NondetFloat.add NondetMaybeFlushFloat.add X86Float.F32.addWith X86Float.F64.addWith
      gradual_add_sound add_gradual_to_maybeFlush
mk_with_binop_quad f32_subWith_gradual_sound f32_subWith_sound f64_subWith_gradual_sound
    f64_subWith_sound
  NondetFloat.sub NondetMaybeFlushFloat.sub X86Float.F32.subWith X86Float.F64.subWith
      gradual_sub_sound sub_gradual_to_maybeFlush
mk_with_binop_quad f32_mulWith_gradual_sound f32_mulWith_sound f64_mulWith_gradual_sound
    f64_mulWith_sound
  NondetFloat.mul NondetMaybeFlushFloat.mul X86Float.F32.mulWith X86Float.F64.mulWith
      gradual_mul_sound mul_gradual_to_maybeFlush
mk_with_binop_quad f32_divWith_gradual_sound f32_divWith_sound f64_divWith_gradual_sound
    f64_divWith_sound
  NondetFloat.div NondetMaybeFlushFloat.div X86Float.F32.divWith X86Float.F64.divWith
      gradual_div_sound div_gradual_to_maybeFlush

local macro "mk_with_sqrt_fma" ty:ident fmt:ident ofF:ident
    sqG:ident sqS:ident fmaG:ident fmaS:ident sqOp:ident fmaOp:ident : command => `(
  theorem $sqG (rm : RoundingMode) (a : $ty) : (NondetFloat.sqrt ($ofF a)).Allows ($ofF ($sqOp rm
      a).1) :=
    gradual_sqrt_sound (f := $fmt) x86Policy_admissible rfl rfl rm a.toBits
  theorem $sqS (rm : RoundingMode) (a : $ty) : (NondetMaybeFlushFloat.sqrt ($ofF a)).Allows ($ofF
      ($sqOp rm a).1) :=
    sqrt_gradual_to_maybeFlush ($sqG rm a)
  theorem $fmaG (rm : RoundingMode) (x y z : $ty) :
      (NondetFloat.fma ($ofF x) ($ofF y) ($ofF z)).Allows ($ofF ($fmaOp rm x y z).1) :=
    gradual_fma_sound (f := $fmt) x86Policy_admissible rfl rfl rm x.toBits y.toBits z.toBits
  theorem $fmaS (rm : RoundingMode) (x y z : $ty) :
      (NondetMaybeFlushFloat.fma ($ofF x) ($ofF y) ($ofF z)).Allows ($ofF ($fmaOp rm x y z).1) :=
    fma_gradual_to_maybeFlush ($fmaG rm x y z))

mk_with_sqrt_fma IEEEFloat.F32 Format.binary32 ofF32 f32_sqrtWith_gradual_sound f32_sqrtWith_sound
  f32_fmaWith_gradual_sound f32_fmaWith_sound X86Float.F32.sqrtWith X86Float.F32.fmaWith
mk_with_sqrt_fma IEEEFloat.F64 Format.binary64 ofF64 f64_sqrtWith_gradual_sound f64_sqrtWith_sound
  f64_fmaWith_gradual_sound f64_fmaWith_sound X86Float.F64.sqrtWith X86Float.F64.fmaWith

theorem f32_addEnv_sound (env : Env) (a b : IEEEFloat.F32) {r : IEEEFloat.F32} {fl : Flags}
    (hok : X86Float.F32.addEnv env a b = .ok r fl) :
    (NondetMaybeFlushFloat.add (ofF32 a) (ofF32 b)).Allows (ofF32 r) :=
  map_ok_allows hok (envOps_add_sound (f := .binary32) env a.toBits b.toBits)

mk_f64_env_binop f64_addEnv_sound NondetMaybeFlushFloat.add X86Float.F64.addEnv envOps_add_sound
mk_f64_env_binop f64_subEnv_sound NondetMaybeFlushFloat.sub X86Float.F64.subEnv envOps_sub_sound
mk_f64_env_binop f64_mulEnv_sound NondetMaybeFlushFloat.mul X86Float.F64.mulEnv envOps_mul_sound
mk_f64_env_binop f64_divEnv_sound NondetMaybeFlushFloat.div X86Float.F64.divEnv envOps_div_sound

theorem f64_sqrtEnv_sound (env : Env) (a : IEEEFloat.F64) {r : IEEEFloat.F64} {fl : Flags}
    (hok : X86Float.F64.sqrtEnv env a = .ok r fl) :
    (NondetMaybeFlushFloat.sqrt (ofF64 a)).Allows (ofF64 r) :=
  map_ok_allows hok (envOps_sqrt_sound (f := .binary64) env a.toBits)

theorem f64_fmaEnv_sound (env : Env) (x y z : IEEEFloat.F64) {r : IEEEFloat.F64} {fl : Flags}
    (hok : X86Float.F64.fmaEnv env x y z = .ok r fl) :
    (NondetMaybeFlushFloat.fma (ofF64 x) (ofF64 y) (ofF64 z)).Allows (ofF64 r) :=
  map_ok_allows hok (envOps_fma_sound (f := .binary64) env x.toBits y.toBits z.toBits)

theorem f64_cmpPred_gradual_sound (p : CmpPred) (a b : IEEEFloat.F64) :
    (NondetFloat.cmpPred (cmpPredToCore p) (ofF64 a) (ofF64 b)).Allows (X86Float.F64.cmpPred p a
        b) :=
  X86Float.F64.cmpPred_eq_spec p a b ▸ gradual_cmpPred_sound (P := x86Policy) (f :=
      .binary64) rfl p a.toBits b.toBits

theorem f32_cmpPred_gradual_sound (p : CmpPred) (a b : IEEEFloat.F32) :
    (NondetFloat.cmpPred (cmpPredToCore p) (ofF32 a) (ofF32 b)).Allows (X86Float.F32.cmpPred p a
        b) :=
  X86Float.F32.cmpPred_eq_spec p a b ▸ gradual_cmpPred_sound (P := x86Policy) (f :=
      .binary32) rfl p a.toBits b.toBits

theorem f64_cmpPred_sound (p : CmpPred) (a b : IEEEFloat.F64) :
    (NondetMaybeFlushFloat.cmpPred (cmpPredToCore p) (ofF64 a) (ofF64 b)).Allows
        (X86Float.F64.cmpPred p a b) :=
  cmpPred_gradual_to_maybeFlush (f64_cmpPred_gradual_sound p a b)

theorem f32_cmpPred_sound (p : CmpPred) (a b : IEEEFloat.F32) :
    (NondetMaybeFlushFloat.cmpPred (cmpPredToCore p) (ofF32 a) (ofF32 b)).Allows
        (X86Float.F32.cmpPred p a b) :=
  cmpPred_gradual_to_maybeFlush (f32_cmpPred_gradual_sound p a b)

end SurfaceAPI

end Soundness.X86
