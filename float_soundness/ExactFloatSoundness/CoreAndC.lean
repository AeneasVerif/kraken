/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import ExactFloatSoundness
public import IEEEFloat.Core.LeanFloat

/-!
# ExactFloatSoundness.CoreAndC: Lean Core `Float` & `Float32` Soundness

Isolated bridge module for host `Float` (`binary64`) and `Float32` (`binary32`), proving
that exact operations in both `ExactFloat` (all finite) and `ExactNormalFloat` (zero + normals)
match Lean core `Float`/`Float32` `+`, `-`, `*`, `/`, `sqrt`.
-/

namespace ExactFloatSoundness.Core

open IEEEFloat Core C Format

public section

private theorem ofRef {f : Format} [hf : f.IsWF] {res q} {op : Policy → RoundingMode → Bits f}
    (hc : refPolicy.CoreCompatible f → res = canon (op refPolicy .nearestEven))
    (hs : ∀ P, P.nan.Lawful → P.flushInput f = none → P.flushOutput f = none →
      ∀ rm, (decode (op P rm)).toRat? = some q) :
    (decode res).toRat? = some q := by
  have := hs refPolicy refNaN_lawful rfl rfl .nearestEven
  rwa [hc (by constructor <;> grind [refPolicy, refNaN, refNaN_lawful, refQNaN_isNaN hf.wf]),
    canon_of_not_isNaN (by simp [Bits.isNaN, Value.isNaN]; split <;> simp_all [Value.toRat?])]

section
variable {a b r : ExactFloat binary64.toCore} {fa fb : Float}
  (ha : (decode (f := binary64) fa.toBits.toBitVec).toRat? = some a.val)
  (hb : (decode (f := binary64) fb.toBits.toBitVec).toRat? = some b.val)
include ha

theorem float_sqrt_sound (h : a.sqrt = some r) :
    (decode (f := binary64) fa.sqrt.toBits.toBitVec).toRat? = some r.val :=
  ofRef (float64_sqrt · fa) (spec_sqrt_sound · · · · · ha h)

include hb

theorem float_add_sound (h : a.add b = some r) :
    (decode (f := binary64) (fa + fb).toBits.toBitVec).toRat? = some r.val :=
  ofRef (float64_add · fa fb) (spec_add_sound · · · · · ha hb h)

theorem float_sub_sound (h : a.sub b = some r) :
    (decode (f := binary64) (fa - fb).toBits.toBitVec).toRat? = some r.val :=
  ofRef (float64_sub · fa fb) (spec_sub_sound · · · · · ha hb h)

theorem float_mul_sound (h : a.mul b = some r) :
    (decode (f := binary64) (fa * fb).toBits.toBitVec).toRat? = some r.val :=
  ofRef (float64_mul · fa fb) (spec_mul_sound · · · · · ha hb h)

theorem float_div_sound (h : a.div b = some r) :
    (decode (f := binary64) (fa / fb).toBits.toBitVec).toRat? = some r.val :=
  ofRef (float64_div · fa fb) (spec_div_sound · · · · · ha hb h)
end

theorem float_add_normal_sound {a b r : ExactNormalFloat binary64.toCore} {fa fb : Float}
    (ha : (decode (f := binary64) fa.toBits.toBitVec).toRat? = some a.val)
    (hb : (decode (f := binary64) fb.toBits.toBitVec).toRat? = some b.val)
    (h : a.add b = some r) :
    (decode (f := binary64) (fa + fb).toBits.toBitVec).toRat? = some r.val :=
  float_add_sound ha hb (ExactNormalFloat.toExactFloat_add h)

section
variable {a b r : ExactFloat binary32.toCore} {fa fb : Float32}
  (ha : (decode (f := binary32) fa.toBits.toBitVec).toRat? = some a.val)
include ha

theorem float32_add_sound
    (hb : (decode (f := binary32) fb.toBits.toBitVec).toRat? = some b.val)
    (h : a.add b = some r) :
    (decode (f := binary32) (fa + fb).toBits.toBitVec).toRat? = some r.val :=
  ofRef (float32_add · fa fb) (spec_add_sound · · · · · ha hb h)

theorem float32_sqrt_sound (h : a.sqrt = some r) :
    (decode (f := binary32) fa.sqrt.toBits.toBitVec).toRat? = some r.val :=
  ofRef (float32_sqrt · fa) (spec_sqrt_sound · · · · · ha h)
end

end

end ExactFloatSoundness.Core
