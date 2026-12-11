module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `FrameCalc` Packed `f64` Vector (`v4f64` & `v8f64`) Head-Step Tests

Verifies that `sym => fsteps` steps in `O(1)` through `Ty.vec k f64` (`v2f64`, `v4f64`, `v8f64`)
`load`, `store` (both exact-length and sliced `array64`), `fadd`, `fsub`, `fmul`, `ffma`, `fabs`,
`fneg`, `mkpair`, and `unpair` with `set_option framecalc.check true` and `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FrameCalcVecF64Test

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head

private abbrev v2f64 : Ty := Ty.vec 1 f64
private abbrev v4f64 : Ty := Ty.vec 2 f64
private abbrev v8f64 : Ty := Ty.vec 3 f64

/-! ## 1. `v4f64` arithmetic, `fabs`, `fneg`, `mkpair`, `unpair` -/

theorem v4f64_ops_fsteps (Γ : Env) (m : Mem 64)
    (a b c : Val v4f64) (X : XPost)
    (Q : Post [v4f64])
    (hQ : ∀ r1 r2 r3 r4 : Val v4f64,
      vecFloatRel2 Float.Model.UnpackedFloat.add 2 a b r1 →
      vecFloatRel2 Float.Model.UnpackedFloat.sub 2 r1 c r2 →
      vecFloatRel2 Float.Model.UnpackedFloat.mul 2 r2 a r3 →
      vecFloatRel3 Float.Model.UnpackedFloat.fma 2
        (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) 2 r3)
        (vecF64Map (· ^^^ 0x8000000000000000#64) 2 b) c r4 →
      Q (r4, ()) m) :
    wp Γ Q X
      (.let_ (op2 (.fadd v4f64) (.var a) (.var b)) fun (r1, ()) =>
       .let_ (op2 (.fsub v4f64) (.var r1) (.var c)) fun (r2, ()) =>
       .let_ (op2 (.fmul v4f64) (.var r2) (.var a)) fun (r3, ()) =>
       .let_ (op1 (.fabs v4f64) (.var r3)) fun (r3a, ()) =>
       .let_ (op1 (.fneg v4f64) (.var b)) fun (bn, ()) =>
       .let_ (op3 (.ffma v4f64) (.var r3a) (.var bn) (.var c)) fun (r4, ()) =>
       .ret (.var r4, ())) m := by
  sym =>
  fsteps
  ftactic =>
    exact hQ _ _ _ _ ‹_› ‹_› ‹_› ‹_›

theorem v4f64_mkpair_unpair_fsteps (Γ : Env) (m : Mem 64)
    (x0 x1 x2 x3 : BitVec 64) (X : XPost) (Q : Post [f64])
    (hQ : Q (x3, ()) m) :
    wp Γ Q X
      (.let_ (op2 (.mkpair f64 f64) (.var x0) (.var x1)) fun (lo, ()) =>
       .let_ (op2 (.mkpair f64 f64) (.var x2) (.var x3)) fun (hi, ()) =>
       .let_ (op2 (.mkpair v2f64 v2f64) (.var lo) (.var hi)) fun (v, ()) =>
       .let_ (op1 (.unpair v2f64 v2f64) (.var v)) fun (_lo', hi', ()) =>
       .let_ (op1 (.unpair f64 f64) (.var hi')) fun (_s2, s3, ()) =>
       .ret (.var s3, ())) m := by
  sym =>
  fsteps

/-! ## 2. `v8f64` arithmetic, `fabs`, `fneg`, `mkpair`, `unpair` -/

theorem v8f64_ops_mkpair_unpair_fsteps (Γ : Env) (m : Mem 64)
    (lo hi b c : Val v4f64) (X : XPost) (Q : Post [v4f64])
    (hQ : ∀ r1 r2 : Val v8f64,
      vecFloatRel2 Float.Model.UnpackedFloat.add 3 (lo, hi) (b, c) r1 →
      vecFloatRel3 Float.Model.UnpackedFloat.fma 3
        (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) 3 r1) (b, c)
        (vecF64Map (· ^^^ 0x8000000000000000#64) 3 (lo, hi)) r2 →
      Q (r2.2, ()) m) :
    wp Γ Q X
      (.let_ (op2 (.mkpair v4f64 v4f64) (.var lo) (.var hi)) fun (a8, ()) =>
       .let_ (op2 (.mkpair v4f64 v4f64) (.var b) (.var c)) fun (b8, ()) =>
       .let_ (op2 (.fadd v8f64) (.var a8) (.var b8)) fun (r1, ()) =>
       .let_ (op1 (.fabs v8f64) (.var r1)) fun (r1a, ()) =>
       .let_ (op1 (.fneg v8f64) (.var a8)) fun (a8n, ()) =>
       .let_ (op3 (.ffma v8f64) (.var r1a) (.var b8) (.var a8n)) fun (r2, ()) =>
       .let_ (op1 (.unpair v4f64 v4f64) (.var r2)) fun (_r2lo, r2hi, ()) =>
       .ret (.var r2hi, ())) m := by
  sym =>
  fsteps
  ftactic =>
    exact hQ _ _ ‹_› ‹_›

/-! ## 3. `v4f64` `load` & `store` on exact `array64` and sliced `array64` -/

theorem v4f64_load_store_exact_fsteps (Γ : Env) (m : Mem 64) (p q : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (R : Mem 64 → Prop) (X : XPost)
    (hm : (array64 p [a0, a1, a2, a3] ⋆ array64 q [b0, b1, b2, b3] ⋆ R) m) :
    wp (rs := []) Γ (fun _ m' => ∃ r : Val v4f64,
        vecFloatRel2 Float.Model.UnpackedFloat.add 2
          ((a0, a1), (a2, a3)) ((b0, b1), (b2, b3)) r ∧
        (array64 p [a0, a1, a2, a3] ⋆ array64 q (vecF64ToList 2 r) ⋆ R) m') X
      (.load v4f64 (.var p) fun va =>
       .load v4f64 (.var q) fun vb =>
       .let_ (op2 (.fadd v4f64) (.var va) (.var vb)) fun (r, ()) =>
       .store (.var r) (.var q)
       (.ret ())) m := by
  sym =>
  fsteps
  ftactic =>
    refine ⟨_, ‹_›, ?_⟩
  framecalc

theorem v4f64_load_store_slice_fsteps (Γ : Env) (m : Mem 64) (p : BitVec 64)
    (xs : List (BitVec 64)) (i : Nat) (R : Mem 64 → Prop) (X : XPost)
    (hi : i + 4 ≤ xs.length) (_hfit : 8 * xs.length < 2 ^ 64)
    (hm : (array64 p xs ⋆ R) m) :
    wp (rs := []) Γ (fun _ m' => ∃ ys : List (BitVec 64),
        (array64 p ys ⋆ R) m' ∧ ys.length = xs.length) X
      (.load v4f64 (.var (p + BitVec.ofNat 64 (8 * i))) fun va =>
       .let_ (op1 (.fabs v4f64) (.var va)) fun (va', ()) =>
       .store (.var va') (.var (p + BitVec.ofNat 64 (8 * i)))
       (.ret ())) m := by
  sym =>
  fsteps
  ftactic =>
    exact ⟨_, ‹_›, ‹_›⟩

/-! ## 4. `v8f64` `load` & `store` on exact `array64` and sliced `array64` -/

theorem v8f64_load_store_exact_fsteps (Γ : Env) (m : Mem 64) (p q : BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64)
    (R : Mem 64 → Prop) (X : XPost)
    (hm : (array64 p [a0, a1, a2, a3, a4, a5, a6, a7] ⋆
           array64 q [b0, b1, b2, b3, b4, b5, b6, b7] ⋆ R) m) :
    wp (rs := []) Γ (fun _ m' => ∃ r : Val v8f64,
        vecFloatRel3 Float.Model.UnpackedFloat.fma 3
          (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7)))
          (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7)))
          (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))) r ∧
        (array64 p [a0, a1, a2, a3, a4, a5, a6, a7] ⋆
         array64 q (vecF64ToList 3 r) ⋆ R) m') X
      (.load v8f64 (.var p) fun va =>
       .load v8f64 (.var q) fun vb =>
       .let_ (op3 (.ffma v8f64) (.var va) (.var vb) (.var vb)) fun (r, ()) =>
       .store (.var r) (.var q)
       (.ret ())) m := by
  sym =>
  fsteps
  ftactic =>
    refine ⟨_, ‹_›, ?_⟩
  framecalc

theorem v8f64_load_store_slice_fsteps (Γ : Env) (m : Mem 64) (p : BitVec 64)
    (xs : List (BitVec 64)) (i : Nat) (R : Mem 64 → Prop) (X : XPost)
    (hi : i + 8 ≤ xs.length) (_hfit : 8 * xs.length < 2 ^ 64)
    (hm : (array64 p xs ⋆ R) m) :
    wp (rs := []) Γ (fun _ m' => ∃ ys : List (BitVec 64),
        (array64 p ys ⋆ R) m' ∧ ys.length = xs.length) X
      (.load v8f64 (.var (p + BitVec.ofNat 64 (8 * i))) fun va =>
       .let_ (op1 (.fabs v8f64) (.var va)) fun (va', ()) =>
       .store (.var va') (.var (p + BitVec.ofNat 64 (8 * i)))
       (.ret ())) m := by
  sym =>
  fsteps
  ftactic =>
    exact ⟨_, ‹_›, ‹_›⟩

#assert_std3 v4f64_ops_fsteps
#assert_std3 v4f64_mkpair_unpair_fsteps
#assert_std3 v8f64_ops_mkpair_unpair_fsteps
#assert_std3 v4f64_load_store_exact_fsteps
#assert_std3 v4f64_load_store_slice_fsteps
#assert_std3 v8f64_load_store_exact_fsteps
#assert_std3 v8f64_load_store_slice_fsteps

end FrameCalcVecF64Test
