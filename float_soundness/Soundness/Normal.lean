/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetNormalFloat
public import Soundness.X86
public import Soundness.AArch64
public import Soundness.CoreAndC

public section

/-!
# `NondetNormalFloat` Complete Hardware Soundness

Lattice refinement `NondetNormalFloat → NondetMaybeFlushFloat` and derived soundness across
`IEEEFloat.Policy`, x86-64/x87, AArch64, C11 Annex F, and Lean core `Float`/`Float32`.
-/

namespace Soundness
namespace Normal

open IEEEFloat IEEEFloat.RatPow IEEEFloat.Grid Soundness.Bridge NondetNormalFloat
open NondetFloatCore (WP Ideal Representable)
open Lean (mkIdent mkNullNode)

local notation "CBits" => NondetFloatCore.Bits

/-! ## Section 1: `NondetNormalFloat` → `NondetMaybeFlushFloat` Lattice Refinement -/

section Lattice

variable {f : Format} [hf : f.IsWF]

private theorem representable_zero : Representable f.toCore 0 :=
  ⟨ofIEEE (Spec.zero f false), by unfold NondetFloatCore.Bits.toRat?; rw [val_zero]⟩

private theorem representable_minNormal (s : Bool) :
    Representable f.toCore
      (if s then -NondetFloatCore.minNormal f.toCore else NondetFloatCore.minNormal f.toCore) := by
  rw [toCore_minNormal, representable_toCore]
  have hp : IEEEFloat.Representable f ((2 : Rat) ^ f.emin) :=
    representable_of_onGrid_nonneg hf.wf (pow_onGrid hf.wf (Int.le_refl _))
      (Rat.le_of_lt (two_zpow_pos _))
      (Rat.le_trans (two_zpow_le (emin_le_emax hf.wf)) (pow_emax_le_maxFiniteRat hf.wf))
  cases s
  · exact hp
  · exact representable_neg.mpr hp

private theorem val_flush_subnormal {b : Bits f} (hs : b.isSubnormal = true) :
    ((ofIEEE b).flush true).val = .fin b.sign 0 := by
  unfold NondetFloatCore.Bits.flush
  rw [Bool.true_and, isSubnormal_toCore, hs, sign_toCore, zero_toCore]
  simp [val_zero]

theorem inVal_flush (a : CBits f.toCore) (d : Bool) : InVal a (a.flush d).val := by
  rcases a with ⟨b⟩
  let b : Bits f := b
  change InVal (ofIEEE b) ((ofIEEE b).flush d).val
  unfold InVal
  cases hs : b.isSubnormal
  · rw [normVal?_of_not_subnormal hs, bits_flush_of_not_subnormal ((isSubnormal_toCore b).trans hs)]
  · rw [(normVal?_none_iff b).mpr hs, sign_toCore, toCore_minNormal]
    cases d
    · rw [bits_flush_false]
      obtain ⟨q, hv, hb⟩ := subnormal_val_bounds hs
      exact ⟨q, hv, by cases h : b.sign <;> simp [h] at hb ⊢ <;> grind⟩
    · rw [val_flush_subnormal hs]
      have := two_zpow_pos f.emin
      exact ⟨0, rfl, by cases b.sign <;> simp <;> grind⟩

theorem inVal_self (a : CBits f.toCore) : InVal a a.val := by simpa using inVal_flush a false

theorem rounds_maybeFlush_to_normal {q : Rat} {zs : Option Bool} {r : CBits f.toCore}
    (hr : NondetMaybeFlushFloat.Rounds f.toCore q zs r) : Rounds f.toCore q zs r := by
  rcases r with ⟨b⟩; let b : Bits f := b
  change NondetMaybeFlushFloat.Rounds f.toCore q zs (ofIEEE b) at hr
  change Rounds f.toCore q zs (ofIEEE b); unfold Rounds
  cases hs : b.isSubnormal
  · rw [normVal?_of_not_subnormal hs]; unfold NondetMaybeFlushFloat.Rounds at hr
    cases hv : (ofIEEE b).val with
    | nan | inf _ => rwa [hv] at hr
    | fin s rv =>
      rw [hv] at hr; refine ⟨hr.1, ?_⟩
      rcases hr.2 with hbr | ⟨rfl, ha⟩
      · exact bracketsOn_mono (fun _ => normalRep_imp_representable toCore_exponentBits_ne_zero) hbr
      · intro y hy; rw [toCore_minNormal] at ha
        rcases normalRep_zero_or_abs_ge_minNormal hy with rfl | hge
        · exact ⟨fun _ => Rat.le_refl, fun _ => Rat.le_refl⟩
        · constructor <;> intro _ <;> grind [Rat.abs]
  · rw [(normVal?_none_iff b).mpr hs, sign_toCore, toCore_minNormal]
    obtain ⟨rv, hv, hb⟩ := subnormal_val_bounds hs
    unfold NondetMaybeFlushFloat.Rounds at hr; rw [hv] at hr
    have hbr := hr.2.resolve_right fun h => by cases h' : b.sign <;> simp [h'] at hb <;> grind
    have h0 := hbr 0 representable_zero
    have hP := hbr _ (by simpa using representable_minNormal false)
    have hN := hbr _ (by simpa using representable_minNormal true)
    rw [toCore_minNormal] at hP hN
    cases h' : b.sign <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at hb ⊢
    · exact ⟨Rat.not_le.mp fun h => by
        have := h0.2 h; grind, Rat.not_le.mp fun h => by have := hP.1 h; grind⟩
    · exact ⟨Rat.not_le.mp fun h => by
        have := hN.2 h; grind, Rat.not_le.mp fun h => by have := h0.1 h; grind⟩

theorem sqrtRounds_maybeFlush_to_normal {x : Rat} {r : CBits f.toCore}
    (hr : NondetMaybeFlushFloat.SqrtRounds f.toCore x r) : SqrtRounds f.toCore x r := by
  rcases r with ⟨b⟩; let b : Bits f := b
  change NondetMaybeFlushFloat.SqrtRounds f.toCore x (ofIEEE b) at hr
  change SqrtRounds f.toCore x (ofIEEE b)
  obtain ⟨rv, hv, hc⟩ := hr; unfold SqrtRounds; cases hs : b.isSubnormal
  · rw [normVal?_of_not_subnormal hs, hv]
    rcases hc with hbr | ⟨rfl, hlt⟩
    · exact bracketsOn_mono (fun _ => normalRep_imp_representable toCore_exponentBits_ne_zero) hbr
    · intro y hy; rw [toCore_minNormal] at hlt
      rcases normalRep_zero_or_abs_ge_minNormal hy with rfl | hge
      · exact ⟨fun _ => Rat.le_refl, fun _ => Rat.le_refl⟩
      · have hp := two_zpow_pos f.emin
        refine ⟨?_, fun ⟨h, _⟩ => h⟩
        rintro (h | h); · exact h
        rcases rat_lt_or_le y 0 with h0 | h0
        · exact Rat.le_of_lt h0
        · rw [Rat.abs_of_nonneg h0] at hge
          have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hge (Rat.le_of_lt hp))
            (Rat.mul_le_mul_of_nonneg_right hge h0); grind
  · rw [(normVal?_none_iff b).mpr hs, sign_toCore, toCore_minNormal]
    obtain ⟨qv, hv', hb⟩ := subnormal_val_bounds hs
    rw [hv] at hv'; injection hv' with heq hq; subst hq
    simp only [← heq, Bool.false_eq_true, ↓reduceIte] at hb
    have hbr := hc.resolve_right fun h => by grind
    have h0 := hbr 0 representable_zero
    have hP := hbr _ (by simpa using representable_minNormal false); rw [toCore_minNormal] at hP
    refine ⟨heq.symm, Rat.not_le.mp fun h => ?_, Rat.not_le.mp fun h => ?_⟩
    · have := h0.2 ⟨Rat.le_refl, by simpa using h⟩; grind
    · have := hP.1 (Or.inr h); grind

theorem realize_normal_to_maybeFlush {ideal : Ideal} {Q : CBits f.toCore → Prop}
    (h : realize f.toCore ideal Q) : NondetMaybeFlushFloat.realize f.toCore ideal Q := by
  cases ideal with
  | nan | inf _ => exact h
  | fin _ _ => exact fun _ hr => h _ (rounds_maybeFlush_to_normal hr)
  | sqrt _ => exact fun _ hr => h _ (sqrtRounds_maybeFlush_to_normal hr)

local macro "mkLatticeBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let thm := mkIdent <| .mkSimple (op.getId.toString ++ "_normal_to_maybeFlush")
    let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
    let mOp := mkIdent <| `NondetMaybeFlushFloat ++ op.getId
    `(theorem $thm {a b : CBits f.toCore} {Q : CBits f.toCore →
        Prop} (h : $nOp a b Q) : $mOp a b Q :=
        fun d => realize_normal_to_maybeFlush (h _ _ (inVal_flush _ d) (inVal_flush _ d)))
  return ⟨mkNullNode cmds⟩

mkLatticeBinOps add sub mul nmul div

theorem sqrt_normal_to_maybeFlush {a : CBits f.toCore} {Q : CBits f.toCore → Prop}
    (h : sqrt a Q) : NondetMaybeFlushFloat.sqrt a Q :=
  fun d => realize_normal_to_maybeFlush (h _ (inVal_flush a d))

theorem fma_normal_to_maybeFlush {x y z : CBits f.toCore} {Q : CBits f.toCore → Prop}
    (h : fma x y z Q) : NondetMaybeFlushFloat.fma x y z Q :=
  fun d => realize_normal_to_maybeFlush (h _ _ _ (inVal_flush x d) (inVal_flush y d) (inVal_flush z
      d))

theorem convert_normal_to_maybeFlush {src dst : Format} [src.IsWF] [dst.IsWF]
    {a : CBits src.toCore} {Q : CBits dst.toCore → Prop}
    (h : convert a Q) : NondetMaybeFlushFloat.convert a Q :=
  fun d => realize_normal_to_maybeFlush (h _ (inVal_flush a d))

theorem ofInt_normal_to_maybeFlush {n : Int} {Q : CBits f.toCore → Prop}
    (h : ofInt (f := f.toCore) n Q) : NondetMaybeFlushFloat.ofInt (f := f.toCore) n Q :=
  realize_normal_to_maybeFlush h

theorem toIntBy_normal_to_maybeFlush {rnd : NondetFloatCore.IntRnd} {signed : Bool} {w : Nat}
    {a : CBits f.toCore} {Q : BitVec w → Prop}
    (h : toIntBy rnd signed w a Q) : NondetMaybeFlushFloat.toIntBy rnd signed w a Q := fun d => by
  have hd := h _ (inVal_flush a d)
  dsimp only [NondetMaybeFlushFloat.toIntBy, NondetFloatCore.fl1, NondetFloatCore.Bits.toRat?]
  cases hv : (a.flush d).val <;> rwa [hv] at hd

theorem toIntOpt_normal_to_maybeFlush {lo hi : Int} {a : CBits f.toCore} {Q : Option Int → Prop}
    (h : toIntOpt lo hi a Q) : NondetMaybeFlushFloat.toIntOpt lo hi a Q := by
  rcases a with ⟨b⟩; let b : Bits f := b
  change toIntOpt lo hi (ofIEEE b) Q at h
  change NondetMaybeFlushFloat.toIntOpt lo hi (ofIEEE b) Q
  intro d; unfold toIntOpt at h; unfold NondetFloatCore.Bits.toRat?
  cases hs : b.isSubnormal
  · rw [normVal?_of_not_subnormal hs] at h
    rw [bits_flush_of_not_subnormal ((isSubnormal_toCore b).trans hs)]
    cases hv : (ofIEEE b).val <;> rwa [hv] at h
  · rw [(normVal?_none_iff b).mpr hs] at h
    have he1 : (2 : Rat) ^ f.emin ≤ 1 := by simpa using two_zpow_le (emin_nonpos (f := f))
    cases d
    · rw [bits_flush_false]; obtain ⟨q, hv, hb⟩ := subnormal_val_bounds hs; rw [hv]
      have ht : NondetFloatCore.ratTrunc q = 0 := by
        unfold NondetFloatCore.ratTrunc; cases h' : b.sign <;>
            simp only [h', Bool.false_eq_true, ↓reduceIte] at hb
        · simp only [Rat.le_of_lt hb.1, ↓reduceIte]
          have : (0 : Int) ≤ q.floor := Rat.le_floor_iff.mpr (by simpa using Rat.le_of_lt hb.1)
          have : q.floor < (1 : Int) :=
              Rat.floor_lt_iff.mpr (by simpa using Std.lt_of_lt_of_le hb.2 he1); lia
        · simp only [Rat.not_le.mpr hb.2, ↓reduceIte]
          have : (-1 : Int) < q.ceil :=
              Rat.lt_ceil_iff.mpr (by simpa using Std.lt_of_le_of_lt (by grind) hb.1)
          have : q.ceil ≤ (0 : Int) := Rat.ceil_le_iff.mpr (by simpa using Rat.le_of_lt hb.2); lia
      simpa [ht] using h
    · rw [val_flush_subnormal hs]; simpa [show NondetFloatCore.ratTrunc 0 = 0 by decide] using h

theorem compare_normal_to_maybeFlush {a b : CBits f.toCore} {Q : Option Ordering → Prop}
    (h : compare a b Q) : NondetMaybeFlushFloat.compare a b Q :=
  fun d => h _ _ (inVal_flush a d) (inVal_flush b d)

theorem cmpPred_normal_to_maybeFlush {p : NondetFloatCore.CmpPred} {a b : CBits f.toCore}
    {Q : Bool → Prop} (h : cmpPred p a b Q) : NondetMaybeFlushFloat.cmpPred p a b Q :=
  compare_normal_to_maybeFlush h

theorem minMax_normal_to_maybeFlush {max : Bool} {key : CBits f.toCore → CBits f.toCore}
    {a b : CBits f.toCore} {Q : CBits f.toCore → Prop}
    (h : minMax max key a b Q) : NondetMaybeFlushFloat.minMax max key a b Q := fun d => by
  have hd := h d; unfold NondetFloatCore.minMaxCore at hd ⊢
  split at hd <;> simp_all only [↓reduceIte]
  exact hd _ _ (inVal_self _) (inVal_self _)

theorem minMaxNum_normal_to_maybeFlush {max : Bool} {key : CBits f.toCore → CBits f.toCore}
    {a b : CBits f.toCore} {Q : CBits f.toCore → Prop}
    (h : minMaxNum max key a b Q) : NondetMaybeFlushFloat.minMaxNum max key a b Q := fun d => by
  have hd := h d; unfold NondetFloatCore.minMaxNumCore at hd ⊢
  cases ha : (a.flush d).isNaN <;> cases hb : (b.flush d).isNaN <;> simp [ha, hb] at hd ⊢
  · exact hd _ _ (inVal_self _) (inVal_self _)
  all_goals exact hd

theorem minMaxSSE_normal_to_maybeFlush {max : Bool} {a b : CBits f.toCore}
    {Q : CBits f.toCore → Prop} (h : minMaxSSE max a b Q) : NondetMaybeFlushFloat.minMaxSSE max a b
        Q :=
  fun d => h d _ _ (inVal_self _) (inVal_self _)

/-! ### `Allows` Transfer Helper -/

theorem allows_of_imp {α : Type} {w₁ w₂ : WP α} {r : α}
    (himp : ∀ Q, w₂ Q → w₁ Q) (h : w₁.Allows r) : w₂.Allows r :=
  fun Q hQ => h Q (himp Q hQ)

private theorem liftAllows {α : Type} {w₁ w₂ : WP α} {r : α}
    (f : ∀ {Q}, w₂ Q → w₁ Q) (h : w₁.Allows r) : w₂.Allows r :=
  fun _ hQ => h _ (f hQ)

end Lattice

/-! ## Section 2: Generic `Policy` Soundness (`NondetNormalFloat`) -/

section PolicyNormal

variable {P : Policy} {f : Format} [hf : f.IsWF]

local macro "mkPolicyBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString
    let thm := mkIdent <| .mkSimple ("spec_" ++ s ++ "_sound")
    let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
    let sOp := mkIdent <| `IEEEFloat.Spec ++ op.getId
    let lft := mkIdent <| .mkSimple (s ++ "_normal_to_maybeFlush")
    let bas := mkIdent <| `Soundness ++ .mkSimple ("spec_" ++ s ++ "_sound")
    `(theorem $thm (hP : PolicyAdmissible P f) (rm : RoundingMode) (a b : Bits f) :
          ($nOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($sOp P f rm a b).1) :=
        liftAllows $lft ($bas hP rm a b))
  return ⟨mkNullNode cmds⟩

mkPolicyBinOps add sub mul div

theorem spec_sqrt_sound (hP : PolicyAdmissible P f) (rm : RoundingMode) (a : Bits f) :
    (sqrt (ofIEEE a)).Allows (ofIEEE (Spec.sqrt P f rm a).1) :=
  liftAllows sqrt_normal_to_maybeFlush (Soundness.spec_sqrt_sound hP rm a)

theorem spec_fma_sound (hP : PolicyAdmissible P f) (rm : RoundingMode) (x y z : Bits f) :
    (fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE (Spec.fma P f rm x y z).1) :=
  liftAllows fma_normal_to_maybeFlush (Soundness.spec_fma_sound hP rm x y z)

theorem spec_convert_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (hnc : ∀ a : Bits src, a.isNaN = true → (P.nan.convert src dst a).1.isQNaN = true)
    (rm : RoundingMode) (a : Bits src) (hhook : P.convertHook rm src dst a = none) :
    (convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.convert P rm src dst a).1) :=
  liftAllows convert_normal_to_maybeFlush (Soundness.spec_convert_sound hnc rm a hhook)

theorem spec_ofInt_sound (rm : RoundingMode) (n : Int) :
    (ofInt (f := f.toCore) n).Allows (ofIEEE (Spec.ofInt P f rm n).1) :=
  liftAllows ofInt_normal_to_maybeFlush (Soundness.spec_ofInt_sound rm n)

theorem spec_toInt_sound (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (toInt signed w (ofIEEE a)).Allows (Spec.toInt P f rm signed w a).1 :=
  liftAllows toIntBy_normal_to_maybeFlush (Soundness.spec_toInt_sound rm signed w a)

theorem spec_toInt_trunc_sound (signed : Bool) (w : Nat) (a : Bits f) :
    (toIntTrunc signed w (ofIEEE a)).Allows (Spec.toInt P f .towardZero signed w a).1 :=
  liftAllows toIntBy_normal_to_maybeFlush (Soundness.spec_toInt_trunc_sound signed w a)

omit P in
theorem spec_toInt?_sound (lo hi : Int) (a : Bits f) :
    (toIntOpt lo hi (ofIEEE a)).Allows (Spec.toInt? f lo hi a) :=
  liftAllows toIntOpt_normal_to_maybeFlush (Soundness.spec_toInt?_sound lo hi a)

theorem spec_compare_sound (signaling : Bool) (a b : Bits f) :
    (compare (ofIEEE a) (ofIEEE b)).Allows (Spec.compare P f signaling a b).1.toOrdering :=
  liftAllows compare_normal_to_maybeFlush (Soundness.spec_compare_sound signaling a b)

theorem spec_cmpPred_sound (p : CmpPred) (a b : Bits f) :
    (cmpPred (cmpPredToCore p) (ofIEEE a) (ofIEEE b)).Allows (CmpPred.spec P f p a b) :=
  liftAllows cmpPred_normal_to_maybeFlush (Soundness.spec_cmpPred_sound p a b)

theorem spec_minMax754_sound (hP : PolicyAdmissible P f) (max : Bool) (a b : Bits f) :
    (minMax max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMax754 P f max a b).1) :=
  liftAllows minMax_normal_to_maybeFlush (Soundness.spec_minMax754_sound hP max a b)

theorem spec_minMaxNumber754_sound (hP : PolicyAdmissible P f) (max : Bool) (a b : Bits f) :
    (minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMaxNumber754 P f max a b).1) :=
  liftAllows minMaxNum_normal_to_maybeFlush (Soundness.spec_minMaxNumber754_sound hP max a b)

omit P in
theorem spec_neg_sound (a : Bits f) : (neg (ofIEEE a)).Allows (ofIEEE (Spec.neg f a)) :=
  Soundness.spec_neg_sound a

omit P in
theorem spec_abs_sound (a : Bits f) : (abs (ofIEEE a)).Allows (ofIEEE (Spec.abs f a)) :=
  Soundness.spec_abs_sound a

omit P in
theorem c_copysign_sound (x y : Bits f) :
    (copysign (ofIEEE x) (ofIEEE y)).Allows (ofIEEE (C.copysign x y)) :=
  Soundness.c_copysign_sound x y

end PolicyNormal

/-! ## Section 3: All 65,536 x86-64 MXCSR States & x87 (`NondetNormalFloat`) -/

section X86Normal

open X86Float

variable {f : Format} [hf : f.IsWF]

local macro "mkX86EnvBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString
    let thm := mkIdent <| .mkSimple ("x86_envOps_" ++ s ++ "_sound")
    let eOp := mkIdent <| `X86Float.EnvOps ++ op.getId
    let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
    let lft := mkIdent <| .mkSimple (s ++ "_normal_to_maybeFlush")
    let bas := mkIdent <| `Soundness.X86 ++ .mkSimple ("envOps_" ++ s ++ "_sound")
    `(theorem $thm (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
          (hok : $eOp f env a b = .ok r fl) : ($nOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
        liftAllows $lft ($bas env a b hok))
  return ⟨mkNullNode cmds⟩

mkX86EnvBinOps add sub mul div

theorem x86_envOps_sqrt_sound (env : Env) (a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.sqrt f env a = .ok r fl) : (sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows sqrt_normal_to_maybeFlush (X86.envOps_sqrt_sound env a hok)

theorem x86_envOps_fma_sound (env : Env) (x y z : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fma f env x y z = .ok r fl) :
    (fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE r) :=
  liftAllows fma_normal_to_maybeFlush (X86.envOps_fma_sound env x y z hok)

theorem x86_envOps_convert_sound {src dst : Format} [src.IsWF] [dst.IsWF] (env : Env)
    (a : Bits src) {r : Bits dst} {fl : Flags} (hok : EnvOps.convert src dst env a = .ok r fl) :
    (convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows convert_normal_to_maybeFlush (X86.envOps_convert_sound env a hok)

theorem x86_envOps_ofInt_sound (env : Env) (n : Int) {r : Bits f} {fl : Flags}
    (hok : EnvOps.ofInt f env n = .ok r fl) : (ofInt (f := f.toCore) n).Allows (ofIEEE r) :=
  liftAllows ofInt_normal_to_maybeFlush (X86.envOps_ofInt_sound env n hok)

theorem x86_envOps_cvtt_sound (env : Env) (w : Nat) (a : Bits f) {r : BitVec w} {fl : Flags}
    (hok : EnvOps.cvtt f env w a = .ok r fl) : (toIntTrunc true w (ofIEEE a)).Allows r :=
  liftAllows toIntBy_normal_to_maybeFlush (X86.envOps_cvtt_sound env w a hok)

local macro "mkX86EnvMinMax " envOp:ident isMax:term : command => do
  let s := envOp.getId.toString
  let thm := mkIdent <| .mkSimple ("x86_envOps_" ++ s ++ "_sound")
  let eOp := mkIdent <| `X86Float.EnvOps ++ envOp.getId
  let bas := mkIdent <| `Soundness.X86 ++ .mkSimple ("envOps_" ++ s ++ "_sound")
  `(theorem $thm (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
        (hok : $eOp f env a b = .ok r fl) :
        (minMaxSSE $isMax (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
      liftAllows minMaxSSE_normal_to_maybeFlush ($bas env a b hok))

mkX86EnvMinMax min false
mkX86EnvMinMax max true

local macro "mkX86EnvCmps " ops:ident* : command => do
  let cmds ← ops.mapM fun envOp => do
    let s := envOp.getId.toString
    let thm := mkIdent <| .mkSimple ("x86_envOps_" ++ s ++ "_sound")
    let eOp := mkIdent <| `X86Float.EnvOps ++ envOp.getId
    let bas := mkIdent <| `Soundness.X86 ++ .mkSimple ("envOps_" ++ s ++ "_sound")
    `(theorem $thm (env : Env) (a b : Bits f) {c : Spec.Cmp} {fl : Flags}
          (hok : $eOp f env a b = .ok c fl) : (compare (ofIEEE a) (ofIEEE b)).Allows c.toOrdering :=
        liftAllows compare_normal_to_maybeFlush ($bas env a b hok))
  return ⟨mkNullNode cmds⟩

mkX86EnvCmps ucomi comi

theorem x86_toUIntAnnexF_sound (w : Nat) (a : Bits f) :
    (toIntTrunc false w (ofIEEE a)).Allows (X86Float.C.toUIntAnnexF w a).1 :=
  liftAllows toIntBy_normal_to_maybeFlush (X86.toUIntAnnexF_sound w a)

local macro "mkX87BinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString
    let thm := mkIdent <| .mkSimple ("x87_" ++ s ++ "_sound")
    let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
    let sOp := mkIdent <| `IEEEFloat.Spec ++ op.getId
    let bas := mkIdent <| .mkSimple ("spec_" ++ s ++ "_sound")
    `(theorem $thm (rm : RoundingMode) (a b : Bits f) :
          ($nOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($sOp x87Policy f rm a b).1) :=
        $bas X86.x87Policy_admissible rm a b)
  return ⟨mkNullNode cmds⟩

mkX87BinOps add sub mul div

theorem x87_sqrt_sound (rm : RoundingMode) (a : Bits f) :
    (sqrt (ofIEEE a)).Allows (ofIEEE (Spec.sqrt x87Policy f rm a).1) :=
  spec_sqrt_sound X86.x87Policy_admissible rm a

local macro "mkX87Convert " thm:ident pol:ident : command =>
  `(theorem $thm {src dst : Format} [src.IsWF] [dst.IsWF] (rm : RoundingMode) (a : Bits src) :
        (convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
          (ofIEEE (Spec.convert $pol rm src dst a).1) :=
      spec_convert_sound (P := $pol) (X86.x86_convert_qnan src dst) rm a rfl)

mkX87Convert x87_convert_sound x87Policy
mkX87Convert x87Store_convert_sound x87StorePolicy

end X86Normal

/-! ## Section 4: All 4,096 AArch64 FPCR States × All `TrapImpl` (`NondetNormalFloat`) -/

section AArch64Normal

open AArch64Float

variable {f : Format} [hf : f.IsWF]

local macro "mkA64EnvBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString; let es := "f" ++ s
    let thm := mkIdent <| .mkSimple ("a64_envOps_" ++ es ++ "_sound")
    let eOp := mkIdent <| `AArch64Float.EnvOps ++ .mkSimple es
    let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
    let lft := mkIdent <| .mkSimple (s ++ "_normal_to_maybeFlush")
    let bas := mkIdent <| `Soundness.AArch64 ++ .mkSimple ("envOps_" ++ es ++ "_sound")
    `(theorem $thm (impl : TrapImpl) (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
          (hok : $eOp impl f env a b = .ok r fl) : ($nOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
        liftAllows $lft ($bas impl env a b hok))
  return ⟨mkNullNode cmds⟩

mkA64EnvBinOps add sub mul div nmul

theorem a64_envOps_fsqrt_sound (impl : TrapImpl) (env : Env) (a : Bits f) {r : Bits f}
    {fl : Flags} (hok : EnvOps.fsqrt impl f env a = .ok r fl) :
    (sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows sqrt_normal_to_maybeFlush (AArch64.envOps_fsqrt_sound impl env a hok)

theorem a64_envOps_fmadd_sound (impl : TrapImpl) (env : Env) (n m a : Bits f) {r : Bits f}
    {fl : Flags} (hok : EnvOps.fmadd impl f env n m a = .ok r fl) :
    (fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows fma_normal_to_maybeFlush (AArch64.envOps_fmadd_sound impl env n m a hok)

local macro "mkA64EnvMinMax " envOp:ident op:ident isMax:term : command => do
  let es := envOp.getId.toString
  let thm := mkIdent <| .mkSimple ("a64_envOps_" ++ es ++ "_sound")
  let eOp := mkIdent <| `AArch64Float.EnvOps ++ envOp.getId
  let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
  let lft := mkIdent <| .mkSimple (op.getId.toString ++ "_normal_to_maybeFlush")
  let bas := mkIdent <| `Soundness.AArch64 ++ .mkSimple ("envOps_" ++ es ++ "_sound")
  `(theorem $thm (impl : TrapImpl) (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
        (hok : $eOp impl f env a b = .ok r fl) :
        ($nOp $isMax id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
      liftAllows $lft ($bas impl env a b hok))

mkA64EnvMinMax fmin minMax false
mkA64EnvMinMax fmax minMax true
mkA64EnvMinMax fminnm minMaxNum false
mkA64EnvMinMax fmaxnm minMaxNum true

theorem a64_envOps_toFixed_sound (impl : TrapImpl) (env : Env) (rm : RoundingMode) (signed : Bool)
    (w : Nat) (a : Bits f) {r : BitVec w} {fl : Flags}
    (hok : EnvOps.toFixed impl f env rm signed w a = .ok r fl) :
    (toInt signed w (ofIEEE a)).Allows r :=
  liftAllows toIntBy_normal_to_maybeFlush (AArch64.envOps_toFixed_sound impl env rm signed w a hok)

theorem a64_envOps_fcvt_sound {src dst : Format} [src.IsWF] [dst.IsWF] (impl : TrapImpl) (env : Env)
    (hahp : env.ahp = false) (a : Bits src) {r : Bits dst} {fl : Flags}
    (hok : EnvOps.fcvt impl env src dst a = .ok r fl) :
    (convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows convert_normal_to_maybeFlush (AArch64.envOps_fcvt_sound impl env hahp a hok)

theorem a64_bfcvt_sound (env : Env) (a : Bits Format.binary32) :
    (convert (src := Format.binary32.toCore) (dst := Format.bfloat16.toCore) (ofIEEE a)).Allows
      (ofIEEE (AArch64Float.Spec.bfcvt env a).1) :=
  liftAllows convert_normal_to_maybeFlush (AArch64.bfcvt_sound env a)

theorem a64_scvtf_sound (env : Env) {w : Nat} (x : BitVec w) :
    (ofInt (f := f.toCore) x.toInt).Allows (ofIEEE (AArch64Float.Spec.scvtf f env x).1) :=
  liftAllows ofInt_normal_to_maybeFlush (AArch64.scvtf_sound env x)

theorem a64_ucvtf_sound (env : Env) {w : Nat} (x : BitVec w) :
    (ofInt (f := f.toCore) (x.toNat : Int)).Allows (ofIEEE (AArch64Float.Spec.ucvtf f env x).1) :=
  liftAllows ofInt_normal_to_maybeFlush (AArch64.ucvtf_sound env x)

theorem a64_fcmp_sound (env : Env) (a b : Bits f) :
    WP.Allows
      (fun Q => compare (ofIEEE a) (ofIEEE b) fun o => Q (match o with
        | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none => 0b0011#4))
      (AArch64Float.Spec.fcmp f env a b).1 :=
  fun Q hQ => AArch64.fcmp_sound env a b Q (compare_normal_to_maybeFlush hQ)

local macro "mkA64CmpPredEnv " thm:ident ty:ident cmpFn:ident toBits:ident bas:ident : command =>
  `(theorem $thm (env : Env) (signaling : Bool) (p : CmpPred) (a b : $ty) (impl : TrapImpl)
        {r : Bool} {fl : Flags} (hok : $cmpFn env signaling p a b impl = .ok r fl) :
        (cmpPred (cmpPredToCore p) ($toBits a) ($toBits b)).Allows r :=
      liftAllows cmpPred_normal_to_maybeFlush ($bas env signaling p a b impl hok))

mkA64CmpPredEnv a64_f64_cmpPredEnv_sound F64 F64.cmpPredEnv AArch64.ofF64
    AArch64.f64_cmpPredEnv_sound
mkA64CmpPredEnv a64_f32_cmpPredEnv_sound F32 F32.cmpPredEnv AArch64.ofF32
    AArch64.f32_cmpPredEnv_sound

end AArch64Normal

/-! ## Section 5: C11 Annex F & Lean Core `Float`/`Float32` (`NondetNormalFloat`) -/

section CoreAndCNormal

open CoreAndC

variable {f : Format} [hf : f.IsWF]

local macro "mkCBinOps " ops:ident* : command => do
  let cmds ← ops.mapM fun op => do
    let s := op.getId.toString
    let thm := mkIdent <| .mkSimple ("c_" ++ s ++ "_permitted_sound")
    let nOp := mkIdent <| `NondetNormalFloat ++ op.getId
    let cOp := mkIdent <| `IEEEFloat.C.BinOp ++ op.getId
    let lft := mkIdent <| .mkSimple (s ++ "_normal_to_maybeFlush")
    let bas := mkIdent <| `Soundness.CoreAndC ++ .mkSimple ("c_" ++ s ++ "_permitted_sound")
    `(theorem $thm {a b r : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false)
          (hperm : C.BinOp.Permitted $cOp a b r) : ($nOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
        liftAllows $lft ($bas ha hb hperm))
  return ⟨mkNullNode cmds⟩

mkCBinOps add sub mul div

theorem c_sqrt_permitted_sound {a r : Bits f} (ha : a.isSNaN = false)
    (hperm : C.UnOp.Permitted .sqrt a r) : (sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows sqrt_normal_to_maybeFlush (CoreAndC.c_sqrt_permitted_sound ha hperm)

theorem c_fma_permitted_sound {x y z r : Bits f} (hx : x.isSNaN = false) (hy : y.isSNaN = false)
    (hz : z.isSNaN = false) (hperm : C.FmaPermitted x y z r) :
    (fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE r) :=
  liftAllows fma_normal_to_maybeFlush (CoreAndC.c_fma_permitted_sound hx hy hz hperm)

theorem c_convert_permitted_sound {src dst : Format} [src.IsWF] [dst.IsWF] (hne : src ≠ dst)
    {a : Bits src} {r : Bits dst} (ha : a.isSNaN = false)
    (hperm : C.ConvertPermitted src dst a r) :
    (convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  liftAllows convert_normal_to_maybeFlush (CoreAndC.c_convert_permitted_sound hne ha hperm)

theorem c_toInt_permitted_sound {signed : Bool} {w : Nat} {a : Bits f} {r : BitVec w} {fl : Flags}
    (ha : a.isSNaN = false) (hperm : C.ToIntPermitted signed w a r fl) :
    (toIntTrunc signed w (ofIEEE a)).Allows r :=
  liftAllows toIntBy_normal_to_maybeFlush (CoreAndC.c_toInt_permitted_sound ha hperm)

/-! ### Lean Core `Float` (`binary64`) & `Float32` (`binary32`) -/

local macro "mkCoreFloatSuite " pfx:ident ty:ident fmt:ident toBits:ident : command => do
  let p := pfx.getId.toString ++ "_"
  let mk (s : String) := mkIdent <| .mkSimple (p ++ s ++ "_sound")
  let mkB (s : String) := mkIdent <| `Soundness.CoreAndC ++ .mkSimple (p ++ s ++ "_sound")
  let mkF (s : String) := mkIdent <| ty.getId ++ .mkSimple s
  let fmtId := mkIdent <| `IEEEFloat.Format ++ fmt.getId
  let mm (s op : String) (b : Bool) := do
    let mOp := mkIdent <| `NondetNormalFloat ++ .mkSimple op
    let lft := mkIdent <| .mkSimple (op ++ "_normal_to_maybeFlush")
    let bLit := mkIdent <| if b then `true else `false
    `(theorem $(mk s) (a b : $ty) : ($mOp $bLit id ($toBits a) ($toBits b)).Allows ($toBits ($(mkF
        s) a b)) :=
        liftAllows $lft ($(mkB s) a b))
  let cmp (s pr : String) := do
    let prId := mkIdent <| `NondetFloatCore.CmpPred ++ .mkSimple pr
    `(theorem $(mk s) (a b : $ty) : (cmpPred $prId ($toBits a) ($toBits b)).Allows ($(mkF s) a b) :=
        liftAllows cmpPred_normal_to_maybeFlush ($(mkB s) a b))
  let ti (s : String) (sg : Bool) (w : Nat) := do
    let sLit := mkIdent <| if sg then `true else `false
    let wLit := Lean.Syntax.mkNumLit (toString w)
    `(theorem $(mk s) (a : $ty) : (toIntTrunc $sLit $wLit ($toBits a)).Allows ($(mkF s)
        a).toBitVec :=
        liftAllows toIntBy_normal_to_maybeFlush ($(mkB s) a))
  let bin (s : String) (op : Lean.Term → Lean.Term → Lean.MacroM Lean.Term) := do
    let nOp := mkIdent <| `NondetNormalFloat ++ .mkSimple s
    let lft := mkIdent <| .mkSimple (s ++ "_normal_to_maybeFlush")
    `(theorem $(mk s) (a b : $ty) : ($nOp ($toBits a) ($toBits b)).Allows ($toBits $(← op (← `(a))
        (← `(b)))) :=
        liftAllows $lft ($(mkB s) a b))
  let base ← `(
    theorem $(mk "sqrt") (a : $ty) : (sqrt ($toBits a)).Allows ($toBits ($(mkF "sqrt") a)) :=
      liftAllows sqrt_normal_to_maybeFlush ($(mkB "sqrt") a)
    theorem $(mk "fma") (x y z : $ty) : (fma ($toBits x) ($toBits y) ($toBits z)).Allows ($toBits
        ($(mkF "fma") x y z)) :=
      liftAllows fma_normal_to_maybeFlush ($(mkB "fma") x y z)
    theorem $(mk "ofInt") (n : Int) : (ofInt (f :=
        ($fmtId).toCore) n).Allows ($toBits ($(mkF "ofInt") n)) :=
      liftAllows ofInt_normal_to_maybeFlush ($(mkB "ofInt") n)
    theorem $(mk "ofNat") (n : Nat) : (ofInt (f :=
        ($fmtId).toCore) n).Allows ($toBits ($(mkF "ofNat") n)) :=
      liftAllows ofInt_normal_to_maybeFlush ($(mkB "ofNat") n)
  )
  let extra ← #[
    bin "add" (fun x y => `($x + $y)), bin "sub" (fun x y => `($x - $y)),
    bin "mul" (fun x y => `($x * $y)), bin "div" (fun x y => `($x / $y)),
    mm "minimum" "minMax" false, mm "maximum" "minMax" true,
    mm "minimumNumber" "minMaxNum" false, mm "maximumNumber" "minMaxNum" true,
    cmp "lt" "lt", cmp "le" "le", cmp "beq" "eq",
    ti "toInt32" true 32, ti "toInt64" true 64, ti "toUInt32" false 32,
        ti "toUInt64" false 64].mapM id
  return ⟨mkNullNode (#[base] ++ extra)⟩

mkCoreFloatSuite float Float binary64 ofFloat
mkCoreFloatSuite float32 Float32 binary32 ofFloat32

end CoreAndCNormal

end Normal
end Soundness
