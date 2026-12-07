module

import LeanQbe.T.LicmLemmas
import LeanQbe.T.OptFlatLoop
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Licm
meta import LeanQbe.T.OptFlatLoop
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tests of Total Zero-Safe Division/Remainder LICM Hoisting (`M5-LICM`)

Verifies that total zero-safe division and remainder ops (`udiv0`, `sdiv0`, `urem0`, `srem0`)
are accepted by `OpCode.isLicmPure`, hoisted out of loops by both `Func.licm` and
`OptFlatLoop.licmFlat`, preserve `Wf`, `supportsSource` (x64 & Arm64), and `Func.spec`
(including `0`-trip / zero-divisor safety), while partial `udiv`/`sdiv`/`urem`/`srem` remain
unhoisted.
-/

set_option autoImplicit false

section

namespace LeanQbe.T.LicmDivTest

open LeanQbe.T

/-- Loop with invariant total `udiv0`, `sdiv0`, `urem0`, `srem0` operations. -/
def totalDivRemLoop : Func [i64, i64, i64] [i64] := fun _ _ (n, a, b, ()) =>
  loop1 (ts := [i64, i64])
    (fun lp (i, acc, ()) =>
      .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z, ()) =>
      .jnz (.var z) (.ret (.var acc, ()))
        (.let_ (op2 (.udiv0 64) (.var a) (.var b)) fun (q1, ()) =>
         .let_ (op2 (.sdiv0 64) (.var a) (.var b)) fun (q2, ()) =>
         .let_ (op2 (.urem0 64) (.var a) (.var b)) fun (r1, ()) =>
         .let_ (op2 (.srem0 64) (.var a) (.var b)) fun (r2, ()) =>
         .let_ (op2 (.add i64) (.var q1) (.var q2)) fun (s1, ()) =>
         .let_ (op2 (.add i64) (.var r1) (.var r2)) fun (s2, ()) =>
         .let_ (op2 (.add i64) (.var s1) (.var s2)) fun (s, ()) =>
         .let_ (op2 (.add i64) (.var acc) (.var s)) fun (acc', ()) =>
         .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
         .jump lp (.var i', .var acc', ())))
    (fun lp => .jump lp (.var n, .imm 0, ()))

theorem totalDivRemLoop_wf : totalDivRemLoop.Wf := by t_wf_reify

/-- All four total division/remainder ops and their transitive sum hoist before the loop. -/
theorem totalDivRemLoop_licm_out : Func.licm totalDivRemLoop = fun _ _ (n, a, b, ()) =>
    .let_ (op2 (.udiv0 64) (.var a) (.var b)) fun (q1, ()) =>
    .let_ (op2 (.sdiv0 64) (.var a) (.var b)) fun (q2, ()) =>
    .let_ (op2 (.urem0 64) (.var a) (.var b)) fun (r1, ()) =>
    .let_ (op2 (.srem0 64) (.var a) (.var b)) fun (r2, ()) =>
    .let_ (op2 (.add i64) (.var q1) (.var q2)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.var r2)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var s2)) fun (s, ()) =>
    loop1 (ts := [i64, i64])
      (fun lp (i, acc, ()) =>
        .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z, ()) =>
        .jnz (.var z) (.ret (.var acc, ()))
          (.let_ (op2 (.add i64) (.var acc) (.var s)) fun (acc', ()) =>
           .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
           .jump lp (.var i', .var acc', ())))
      (fun lp => .jump lp (.var n, .imm 0, ())) := by
  t_kernel_rfl

theorem totalDivRemLoop_licm_wf : (Func.licm totalDivRemLoop).Wf :=
  Func.licm_wf totalDivRemLoop_wf

theorem totalDivRemLoop_licm_checkTFlat : Func.checkTFlat (Func.licm totalDivRemLoop) = true := by
  t_kernel_rfl

theorem totalDivRemLoop_licm_supportsX64 :
    (Func.licm totalDivRemLoop).supportsSource (LegalTarget.x64 [128, 256, 512]) = true :=
  Func.licm_supportsSource _ totalDivRemLoop_wf (by t_kernel_rfl)

theorem totalDivRemLoop_licm_supportsArm64 :
    (Func.licm totalDivRemLoop).supportsSource LegalTarget.aarch64 = true :=
  Func.licm_supportsSource _ totalDivRemLoop_wf (by t_kernel_rfl)

/-- Flat LICM matches `reifyFunc (Func.licm totalDivRemLoop)` bit-for-bit. -/
theorem totalDivRemLoop_licmFlat_eq :
    OptFlatLoop.licmFlat [i64, i64, i64] (reifyFunc totalDivRemLoop) =
      reifyFunc (Func.licm totalDivRemLoop) := by
  t_kernel_rfl

/-- Concrete `0`-trip safety with divisor `b = 0`: hoisting total `div0`/`rem0` introduces no UB. -/
theorem totalDivRemLoop_licm_zero_spec (Γ : Env) (a : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.spec Γ (Func.licm totalDivRemLoop) (0#64, a, 0#64, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ m' = m) X :=
  Func.licm_spec totalDivRemLoop_wf (by
    dsimp only [Func.spec, Func.wp, totalDivRemLoop]
    refine wp_loop1 _ _
      (fun k (x : Tup Val [i64, i64]) m' => k = 0 ∧ x.1 = 0#64 ∧ x.2.1 = 0#64 ∧ m' = m) ?_ ?_
    · rintro _ _ ⟨i, acc, ⟨⟩⟩ m' _ ⟨_, rfl, rfl, rfl⟩
      simp only [wp, Op.wp, op2, vals, Arg.val, OpCode.wp_cmp, liftCmp, CmpOp.evalBits,
        Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, cast_eq]
      exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => by simp at h⟩
    · intro J hJ
      dsimp only [wp, vals, Arg.val]
      exact hJ 0 (0#64, 0#64, ()) m ⟨rfl, rfl, rfl, rfl⟩)

/-- 32-bit `udiv0`/`sdiv0`/`urem0`/`srem0` also hoist cleanly out of loops. -/
def totalDivRem32Loop : Func [i64, i32, i32] [i32] := fun _ _ (n, a, b, ()) =>
  loop1 (ts := [i64, i32])
    (fun lp (i, acc, ()) =>
      .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z, ()) =>
      .jnz (.var z) (.ret (.var acc, ()))
        (.let_ (op2 (.udiv0 32) (.var a) (.var b)) fun (q1, ()) =>
         .let_ (op2 (.urem0 32) (.var a) (.var b)) fun (r1, ()) =>
         .let_ (op2 (.add i32) (.var q1) (.var r1)) fun (s, ()) =>
         .let_ (op2 (.add i32) (.var acc) (.var s)) fun (acc', ()) =>
         .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
         .jump lp (.var i', .var acc', ())))
    (fun lp => .jump lp (.var n, .imm 0, ()))

theorem totalDivRem32Loop_licm_out : Func.licm totalDivRem32Loop = fun _ _ (n, a, b, ()) =>
    .let_ (op2 (.udiv0 32) (.var a) (.var b)) fun (q1, ()) =>
    .let_ (op2 (.urem0 32) (.var a) (.var b)) fun (r1, ()) =>
    .let_ (op2 (.add i32) (.var q1) (.var r1)) fun (s, ()) =>
    loop1 (ts := [i64, i32])
      (fun lp (i, acc, ()) =>
        .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z, ()) =>
        .jnz (.var z) (.ret (.var acc, ()))
          (.let_ (op2 (.add i32) (.var acc) (.var s)) fun (acc', ()) =>
           .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
           .jump lp (.var i', .var acc', ())))
      (fun lp => .jump lp (.var n, .imm 0, ())) := by
  t_kernel_rfl

/-- Partial `udiv`/`sdiv`/`urem`/`srem` remain excluded from `isLicmPure`. -/
theorem partialDivRem_not_licmPure :
    (OpCode.udiv 64).isLicmPure = false ∧
    (OpCode.sdiv 64).isLicmPure = false ∧
    (OpCode.urem 64).isLicmPure = false ∧
    (OpCode.srem 64).isLicmPure = false ∧
    (OpCode.udiv0 64).isLicmPure = true ∧
    (OpCode.sdiv0 64).isLicmPure = true ∧
    (OpCode.urem0 64).isLicmPure = true ∧
    (OpCode.srem0 64).isLicmPure = true := by
  decide

#assert_std3 LeanQbe.T.OpCode.isLicmPure_spec
#assert_std3 LeanQbe.T.Func.licm_wf
#assert_std3 LeanQbe.T.Func.licm_spec
#assert_std3 LeanQbe.T.Func.licm_supportsSource
#assert_std3 totalDivRemLoop_licm_zero_spec

end LeanQbe.T.LicmDivTest

end
