/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit Tests for `FrameCalcExt.SubExpr` v2

Exercises `to_group`, `to_jnz`, `to_call`, `to_load`, `to_store`, `skip`, chained extraction,
`private c0_subexpr!` / `private c0_subexpr_slice!`, continuation-hole slicing (`cut [...]`) with
0, partial, full, `Cont`, and multiple inner binders, compact `*_eq` proofs, and upgraded
`fsplit_wp` auto-rewrite (`<= std3`, `0` sorry, `0` warnings).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.SubExprV2Test

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

c0_decl! subExprV2Mod "
u64 helper_a(u64 x) {
  return x + 1ULL;
}

u64 helper_b(u64 x) {
  return x + 2ULL;
}

u64 nav_demo(u64 *p, u64 n) {
  u64 v0 = p[0];
  u64 v1 = helper_a(v0);
  u64 v2 = helper_b(v1);
  u64 v3 = helper_a(v2);
  if (v3 == 0ULL) {
    return 0ULL;
  }
  if (n == 0ULL) {
    return 1ULL;
  }
  u64 i = 0ULL;
  u64 acc = v3;
  while (i < n) {
    if (p[i] == 0ULL) {
      break;
    }
    acc = acc + p[i];
    i = i + 1ULL;
  }
  u64 out = acc + 7ULL;
  return out;
}

u64 slice_loop_demo(u64 *a, u64 n) {
  u64 i = 0ULL;
  u64 s = 0ULL;
  while (i < n) {
    s = s + a[i];
    i = i + 1ULL;
  }
  u64 tail = s + 42ULL;
  return tail;
}

u64 multi_cut_demo(u64 flag, u64 x) {
  u64 y = x + 1ULL;
  if (flag != 0ULL) {
    u64 a = helper_a(y);
    return a + 10ULL;
  } else {
    u64 b = helper_b(y);
    return b + 20ULL;
  }
}
"

/-! ## 1. Structural Navigation (`to_call`, `to_jnz`, `to_group`, `to_load`, `skip`, chaining) -/

c0_subexpr! navCallB from nav_demo.body at [to_call "helper_b"]
c0_subexpr! navCallA2 from nav_demo.body at [to_call "helper_a" 2]
c0_subexpr! navSecondJnz from nav_demo.body at [to_jnz 2]
c0_subexpr! navBreakGrp from nav_demo.body at [to_jnz 2, jnzF, to_group]
c0_subexpr! navInnerLoopGrp from nav_demo.body at [to_jnz 2, jnzF, to_group 2]
c0_subexpr! navChainedBody from navInnerLoopGrp at [body 0]
private c0_subexpr! navPrivLoad from nav_demo.body at [to_load]

theorem nav_call_b_head (p n v1 : Val i64) :
    ∃ args k, navCallB p n v1 = Expr.call (as := [i64]) (bs := [i64]) "helper_b" args k := by
  exact ⟨_, _, rfl⟩

theorem nav_call_a2_head (p n v2 : Val i64) :
    ∃ args k, navCallA2 p n v2 = Expr.call (as := [i64]) (bs := [i64]) "helper_a" args k := by
  exact ⟨_, _, rfl⟩

theorem nav_break_grp_head (p n v3 : Val i64) :
    ∃ sig bodies k, navBreakGrp p n v3 = @Expr.group Val Cont [i64] sig bodies k := by
  exact ⟨_, _, _, rfl⟩

theorem nav_inner_loop_head (p n v3 : Val i64) (jb : Tup Cont [[i64, i64]]) :
    ∃ sig bodies k, navInnerLoopGrp p n v3 jb = @Expr.group Val Cont [i64] sig bodies k := by
  exact ⟨_, _, _, rfl⟩

theorem nav_priv_load_head (p n a : Val i64) :
    ∃ addr k, navPrivLoad p n a = Expr.load i64 addr k := by
  exact ⟨_, _, rfl⟩

/-! ## 2. Continuation-Hole Slicing (`c0_subexpr_slice!`) -/

-- Slice the `while (i < n)` loop in `slice_loop_demo`, abstracting the post-loop continuation
-- (`s + 42ULL; return tail`) into a hole `k_exit : Val i64 → Expr Val Cont [i64]`!
-- Notice: `i` is unused in the exit continuation, so `flattenInnerBinders` drops `i` automatically!
c0_subexpr_slice! sliceLoopOnly from slice_loop_demo.body
  at [to_group]
  cut [k_exit at [body 0, to_jnz, jnzF]]

-- Verify `k_exit` only takes `Val i64` (for `s`, dropping unused `i`)!
theorem slice_loop_type_check (a n : Val i64) (k_exit : Val i64 → Expr Val Cont [i64]) :
    sliceLoopOnly a n k_exit = sliceLoopOnly a n k_exit := rfl

-- Prove a parametric WP lemma over `sliceLoopOnly` with arbitrary continuation `k_exit`!
private theorem slice_loop_only_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (a n : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (k_exit : Val i64 → Expr Val Cont [i64])
    (hlen : xs.length = n.toNat)
    (hm : (array64 a xs ⋆ R) m)
    (hExit : ∀ s : BitVec 64, wp Γ Q X (k_exit s) m) :
    wp Γ Q X (sliceLoopOnly a n k_exit) m := by
  sym =>
    fwhile (proj := fun st : Tup Val [i64, i64] => st)
      (μ := fun st => n.toNat - st.1.toNat)
      (inv := fun st => st.1.toNat ≤ n.toNat)
    · fsteps_nogrp
      tactic => exact Nat.zero_le _
    · fsteps_nogrp
      · tactic => bv_omega
      · tactic => bv_omega
      · ftactic => exact hExit _

-- Use `slice_loop_only_wp` directly inside `slice_loop_demo_safe` via `fsplit_wp`!
theorem slice_loop_demo_safe (Γ : Env) (Q : Post [i64]) (X : XPost)
    (a n : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = n.toNat)
    (hm : (array64 a xs ⋆ R) m)
    (hQ : ∀ r : BitVec 64, Q (r, ()) m) :
    Func.wp Γ slice_loop_demo_body (a, n, ()) m Q X := by
  unfold Func.wp
  sym =>
    fsplit_wp slice_loop_only_wp Γ Q X a n xs R m _ hlen hm
    ftactic =>
      intro s
      sym =>
        fsteps_nogrp

-- Multi-cut test: slice BOTH branches of `multi_cut_demo` after their helper calls!
private c0_subexpr_slice! multiCutHead from multi_cut_demo.body
  at [to_jnz]
  cut [k_t at [jnzT, to_call "helper_a", callSkip],
       k_f at [jnzF, to_call "helper_b", callSkip]]

theorem multi_cut_eq_check (p0 : Tup Val [i64, i64]) (y : Val i64) (p : Val .bool) :
    ∃ kt kf,
      exprLetK [.bool] (p, ()) (exprLetK [i64] (y, ()) (multi_cut_demo.body Val Cont p0)) =
        multiCutHead y p kt kf :=
  ⟨_, _, multiCutHead_eq p0 y p⟩

/-! ## 3. Upgraded `fsplit_wp` Auto-Rewrite via `*_eq` -/

private theorem nav_call_b_wp_stub (Γ : Env) (Q : Post [i64]) (X : XPost)
    (p n v1 : Val i64) (m : Mem 64)
    (h : wp Γ Q X (navCallB p n v1) m) :
    wp Γ Q X (navCallB p n v1) m := h

theorem fsplit_wp_auto_eq_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (p n : Val i64) (a0 : Tup Val [i64]) (a1 : Tup Val [i64]) (a2 : Tup Val [i64])
    (v0 : Val i64) (v1 : Val i64) (m : Mem 64)
    (h : wp Γ Q X (navCallB p n v1) m) :
    wp Γ Q X
      (exprCallK [i64] (v1, ())
        (exprLoadK i64 v0
          (exprLetK [i64] a2
            (exprLetK [i64] a1
              (exprLetK [i64] a0 (nav_demo.body Val Cont (p, n, ()))))))) m := by
  fsplit_wp nav_call_b_wp_stub Γ Q X p n v1 m h

theorem fsplit_wp_eq_direct_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (p n : Val i64) (a0 a1 a2 : Tup Val [i64]) (v0 v1 : Val i64) (m : Mem 64)
    (h : wp Γ Q X (navCallB p n v1) m) :
    wp Γ Q X
      (exprCallK [i64] (v1, ())
        (exprLoadK i64 v0
          (exprLetK [i64] a2
            (exprLetK [i64] a1
              (exprLetK [i64] a0 (nav_demo.body Val Cont (p, n, ()))))))) m := by
  fsplit_wp navCallB_eq p n a0 a1 a2 v0 v1
  exact h

/-! ## 4. Non-Reserved Keyword Hygiene (`cut`, `raw`, `computable`, `skip`) -/

c0_subexpr! computable navCallBComp from nav_demo.body at [to_call "helper_b"]

def navCallBCompWrap (p n v : Val i64) : Expr Val Cont [i64] :=
  navCallBComp p n v

theorem nonreserved_keywords_usable (cut raw computable skip : Nat) :
    cut + raw + computable + skip = skip + computable + raw + cut := by omega


#assert_std3 nav_call_b_head
#assert_std3 nav_call_a2_head
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``nav_break_grp_head, ``nav_inner_loop_head, ``nav_priv_load_head, ``slice_loop_type_check,
  ``slice_loop_only_wp, ``slice_loop_demo_safe, ``multi_cut_eq_check, ``nav_call_b_wp_stub,
  ``fsplit_wp_auto_eq_test, ``fsplit_wp_eq_direct_test, ``nonreserved_keywords_usable]

end LeanQbeTest.T.SubExprV2Test
