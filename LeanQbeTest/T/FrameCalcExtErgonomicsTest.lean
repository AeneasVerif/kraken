/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Frontend.C0
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Comprehensive Ergonomics Suite for `FrameCalcExt`

Verifies all `FrameCalcExt` ergonomics deliverables (`<= std3`, `0` sorry, `0` warnings):
1. `c0_subexpr!` / `c0_subexpr_slice!` complete `_eq` & `wpRo` bridge coverage (`roAddr`,
   `callTable`, `stackalloc` body & continuation, `fsplit_wp` on `wpRo` / `Func.wpRo`,
   `c0_ast_rfl` / `c0_ast_eq`).
2. `StateLens` multi-slice `fcall!` repack (read+write and dual-write on `Ws.At`), upgraded
   multi-hop `Ws.AgreeOutside`, `slice_congr` / `ws_congr` (`by` & `sym =>`), call-boundary
   `FC.registerFcallPureCloser` discharge, `array`/`array64`/`bytes` slice reassembly, and SLRO
   `updateSlice*_wpRo` combinators.
3. Scoped `[grind]` `List`, `Array`, & `LeanQbe.T.Trie` packs (`open scoped LeanQbe.T.FC.Ext`).
4. `#assert_std3` & `AxiomAudit.checkDeclsStd3` purity audit over all new theorems.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalcExtErgonomicsTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC

/-! ## 1. `c0_subexpr!` Complete `_eq` & SLRO `wpRo` Coverage -/

private def tblA : CallTable := { name := "tbl_a", targets := ["fn_a0", "fn_a1"] }
private def tblB : CallTable := { name := "tbl_b", targets := ["fn_b0", "fn_b1"] }

/-- Combined SLRO `.rodata` + dual `.stackalloc` + dual `.callTable` + `.group` `Func`. -/
private def slroComboFn : Func [i64, i32] [i64] :=
  fun _V _L args =>
    let (x, idx) := (args.1, args.2.1)
    .roAddr "k_hdr" fun ph =>
    .roAddr "k_lut" fun pl =>
    .stackalloc 16 8 (ts := [i64])
      (fun sp done =>
        .store (t := i64) (.var x) (.var sp) <|
        .load i64 (.var ph) fun hv =>
        .jump done (.var hv, ()))
      (fun r1 =>
        .stackalloc 8 8 (ts := [i64])
          (fun sp2 done2 =>
            .load i64 (.var pl) fun lv =>
            .store (t := i64) (.var lv) (.var sp2) <|
            .jump done2 (.var lv, ()))
          (fun _r2 =>
            .callTable tblA (as := [i64]) (bs := [i64]) (.var idx) (.var r1.1, ()) fun c1 =>
            .callTable tblB (as := [i64]) (bs := [i64]) (.var idx) (.var c1.1, ()) fun c2 =>
            .group (sig := [[i64]])
              (fun _Js => .cons (fun b => .ret (.var b.1, ())) .nil)
              (fun Js => .jump Js.1 (.var c2.1, ()))))

private c0_subexpr! comboRoLut from slroComboFn at [to_roaddr "k_lut"]
private c0_subexpr! comboAfterRo from slroComboFn at [roAddrSkip, roAddrSkip]
private c0_subexpr! comboStack1Body from slroComboFn at [to_stackalloc, stackBody]
private c0_subexpr! comboStack2 from slroComboFn at [to_stackalloc 2]
private c0_subexpr! comboStack2Body from slroComboFn at [to_stackalloc 2, stackBody]
private c0_subexpr! comboTblA from slroComboFn at [to_call_table]
private c0_subexpr! comboTblB from slroComboFn at [to_call_table "tbl_b"]
private c0_subexpr! comboAfterTbls from slroComboFn
  at [to_call_table "tbl_b", callTableSkip]
private c0_subexpr! comboBlock0 from slroComboFn
  at [to_call_table "tbl_b", callTableSkip, body 0]

private c0_subexpr_slice! comboStack1Slice from slroComboFn
  at [to_stackalloc]
  cut [kBody at [stackBody, to_load, loadSkip],
       kCont at [stackSkip, to_call_table "tbl_b", callTableSkip]]

private theorem combo_ro_lut_head (x : Val i64) (idx : Val i32) (ph : Val i64) :
    ∃ k, comboRoLut x idx ph = Expr.roAddr "k_lut" k :=
  ⟨_, rfl⟩

private theorem combo_stack1_body_head (x ph sp : Val i64) (done : Cont [i64]) :
    ∃ v a k, comboStack1Body x ph sp done = Expr.store (t := i64) v a k :=
  ⟨_, _, _, rfl⟩

private theorem combo_stack2_head (idx : Val i32) (pl r1 : Val i64) :
    ∃ body k, comboStack2 idx pl r1 = Expr.stackalloc 8 8 (ts := [i64]) body k :=
  ⟨_, _, rfl⟩

private theorem combo_tbl_b_head (idx : Val i32) (c1 : Val i64) :
    ∃ i args k, comboTblB idx c1 =
      Expr.callTable tblB (as := [i64]) (bs := [i64]) i args k :=
  ⟨_, _, _, rfl⟩

private theorem combo_slice_eq_check (x : Val i64) (idx : Val i32) (ph pl : Val i64) :
    ∃ kb kc,
      exprRoAddrK pl (exprRoAddrK ph (slroComboFn Val Cont (x, idx, ()))) =
        comboStack1Slice x idx ph pl kb kc :=
  ⟨_, _, comboStack1Slice_eq x idx ph pl⟩

private theorem combo_tbl_b_wpRo_stub (ro : RoState) (Γ : Env) (Q : Post [i64]) (X : XPost)
    (idx : Val i32) (c1 : Val i64) (m : Mem 64)
    (h : wpRo ro Γ Q X (comboTblB idx c1) m) :
    wpRo ro Γ Q X (comboTblB idx c1) m := h

/-- `fsplit_wp` auto-lookup of `*_eq` on an SLRO `wpRo` goal (peeling `roAddr`, `stackalloc`,
and `callTable` projections without hitting `maxRecDepth`). -/
private theorem fsplit_wpRo_auto_eq_test (ro : RoState) (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : Val i64) (idx : Val i32) (ph pl : Val i64) (r1 r2 c1 : Tup Val [i64]) (m : Mem 64)
    (h : wpRo ro Γ Q X (comboTblB idx c1.1) m) :
    wpRo ro Γ Q X
      (exprCallTableK [i64] c1
        (exprStackallocK [i64] r2
          (exprStackallocK [i64] r1
            (exprRoAddrK pl
              (exprRoAddrK ph (slroComboFn Val Cont (x, idx, ()))))))) m := by
  fsplit_wp combo_tbl_b_wpRo_stub ro Γ Q X idx c1.1 m h

/-- `fsplit_wp` direct `_eq` rewrite on an SLRO `wpRo` goal. -/
private theorem fsplit_wpRo_direct_eq_test (ro : RoState) (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : Val i64) (idx : Val i32) (ph pl sp : Val i64) (done : Cont [i64]) (m : Mem 64)
    (h : wpRo ro Γ Q X (comboStack1Body x ph sp done) m) :
    wpRo ro Γ Q X
      (exprStackallocBody [i64] sp done
        (exprRoAddrK pl
          (exprRoAddrK ph (slroComboFn Val Cont (x, idx, ()))))) m := by
  fsplit_wp comboStack1Body_eq x idx ph pl sp done
  exact h

/-- `fsplit_wp` directly on `Func.wpRo` (via `func_wpRo_eq`) without manually unfolding
`Func.wpRo`. -/
private theorem fsplit_func_wpRo_test (ro : RoState) (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : Val i64) (idx : Val i32) (m : Mem 64)
    (h : wpRo ro Γ Q X (slroComboFn Val Cont (x, idx, ())) m) :
    Func.wpRo ro Γ slroComboFn (x, idx, ()) m Q X := by
  have heq : slroComboFn Val Cont (x, idx, ()) = slroComboFn Val Cont (x, idx, ()) := rfl
  fsplit_wp heq
  exact h

/-- `fsplit_wp` inside `sym =>` on an already-unfolded `Expr` head whose `*_eq` theorem has
extra unused binders must restore `MetaM` state and fall back cleanly to `apply`. -/
private theorem fsplit_wp_sym_unfolded_fallback_test (ro : RoState) (Γ : Env) (Q : Post [i64])
    (X : XPost) (idx : Val i32) (c1 : Val i64) (m : Mem 64)
    (h : wpRo ro Γ Q X (comboTblB idx c1) m) :
    wpRo ro Γ Q X
      (.callTable tblB (as := [i64]) (bs := [i64]) (.var idx) (.var c1, ()) fun c2 =>
        .group (sig := [[i64]])
          (fun _Js => .cons (fun b => .ret (.var b.1, ())) .nil)
          (fun Js => .jump Js.1 (.var c2.1, ()))) m := by
  sym =>
    ftactic =>
      fsplit_wp combo_tbl_b_wpRo_stub ro Γ Q X idx c1 m h

/-- Audit R98 `P1-21` (a): `fsplit_wp` with a conditional `Eq` lemma exposes unassigned
side-condition metavariables as subgoals rather than dropping them. -/
private theorem cond_stack1_body_eq (x : Val i64) (idx : Val i32) (ph pl sp : Val i64)
    (done : Cont [i64]) (_hCond : x = x) :
    exprStackallocBody [i64] sp done
      (exprRoAddrK pl (exprRoAddrK ph (slroComboFn Val Cont (x, idx, ())))) =
    comboStack1Body x ph sp done :=
  comboStack1Body_eq x idx ph pl sp done

private theorem fsplit_wp_cond_eq_no_dropped_mvar_test (ro : RoState) (Γ : Env) (Q : Post [i64])
    (X : XPost) (x : Val i64) (idx : Val i32) (ph pl sp : Val i64) (done : Cont [i64])
    (m : Mem 64) (h : wpRo ro Γ Q X (comboStack1Body x ph sp done) m) :
    wpRo ro Γ Q X
      (exprStackallocBody [i64] sp done
        (exprRoAddrK pl
          (exprRoAddrK ph (slroComboFn Val Cont (x, idx, ()))))) m := by
  fsplit_wp cond_stack1_body_eq
  · exact h
  · rfl

/-- Audit R98 `P1-21` (b): `fsplit_wp` auto-lookup of a conditional `*_eq` lemma exposes its
unassigned `Prop` side-condition instead of leaking a dangling metavariable. -/
private def condLhsExpr (x : Val i64) : Expr Val Cont [i64] :=
  .ret (Arg.var x, ())

private def condTargetExpr (y : Val i64) : Expr Val Cont [i64] :=
  .ret (Arg.var y, ())

private theorem condTargetExpr_eq (x y : Val i64) (hEq : x = y) :
    condLhsExpr x = condTargetExpr y := by
  subst hEq; rfl

private theorem condTargetExpr_wp_stub (Γ : Env) (Q : Post [i64]) (X : XPost)
    (y : Val i64) (m : Mem 64) (h : wp Γ Q X (condTargetExpr y) m) :
    wp Γ Q X (condTargetExpr y) m := h

private theorem fsplit_wp_cond_auto_eq_no_dropped_mvar_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x y : Val i64) (hxy : x = y) (m : Mem 64) (h : wp Γ Q X (condTargetExpr y) m) :
    wp Γ Q X (condLhsExpr x) m := by
  fsplit_wp condTargetExpr_wp_stub Γ Q X y m h
  exact hxy

/-- Audit R98 `P2-18`: `c0_subexpr!` on a non-binder `Expr Val Cont [i64]` term must not panic
in `bindingName!`. -/
private def plainRoExpr : Expr Val Cont [i64] :=
  .roAddr "k_plain" (fun p => .ret (Arg.var p, ()))

private c0_subexpr! plainRoAfter from plainRoExpr at [roAddrSkip]

private theorem plain_ro_after_head (p : Val i64) :
    plainRoAfter p = .ret (Arg.var p, ()) := rfl

/-- `wpRo_blocks_get_here` projection bridge on SLRO `group` blocks. -/
private theorem wpRo_blocks_get_here_test (ro : RoState) (Γ : Env) (Q : Post [i64]) (X : XPost)
    (b : Val i64) (m : Mem 64) (h : Q (b, ()) m) :
    wpRo ro Γ Q X
      (Blocks.get (.cons (fun p : Tup Val [i64] => .ret (.var p.1, ())) .nil)
        .here (b, ())) m :=
  wpRo_blocks_get_here _ _ _ h

/-- `c0_ast_rfl` / `c0_ast_eq` over ASTs containing `roAddr`, `callTable`, and `stackalloc`. -/
private theorem c0_ast_eq_slro_stackalloc_test (x : Val i64) (idx : Val i32) :
    slroComboFn Val Cont (x, idx, ()) =
      .roAddr "k_hdr" (fun ph =>
        .roAddr "k_lut" (fun pl =>
          .stackalloc 16 8 (ts := [i64])
            (fun sp done =>
              .store (t := i64) (.var x) (.var sp) <|
              .load i64 (.var ph) fun hv =>
              .jump done (.var hv, ()))
            (fun r1 =>
              .stackalloc 8 8 (ts := [i64])
                (fun sp2 done2 =>
                  .load i64 (.var pl) fun lv =>
                  .store (t := i64) (.var lv) (.var sp2) <|
                  .jump done2 (.var lv, ()))
                (fun _r2 =>
                  .callTable tblA (as := [i64]) (bs := [i64]) (.var idx) (.var r1.1, ()) fun c1 =>
                  .callTable tblB (as := [i64]) (bs := [i64]) (.var idx) (.var c1.1, ()) fun c2 =>
                  .group (sig := [[i64]])
                    (fun _Js => .cons (fun b => .ret (.var b.1, ())) .nil)
                    (fun Js => .jump Js.1 (.var c2.1, ())))))) := by
  c0_ast_rfl

/-! ## 2. `StateLens` Multi-Slice `fcall!` Repack, `slice_congr`, & Call-Boundary Hooks -/

private c0_state_lens! ErgoWs (p0 p1 p2 p3 : BitVec 64) where
  [a0 : u64 at p0, a1 : u64 at p1, b0 : u32 at p2, buf : bytes at p3]

c0_decl! ergoWsMod "
u64 rw_two_helper(u64 *a0, u64 *a1) {
  u64 v = a0[0];
  a1[0] = v + 1ULL;
  return v;
}

u64 mut_two_helper(u64 *a0, u64 *a1) {
  u64 v0 = a0[0];
  u64 v1 = a1[0];
  a0[0] = v0 + 1ULL;
  a1[0] = v1 + 2ULL;
  return v0 + v1;
}

u64 caller_rw_two(u64 *a0, u64 *a1) {
  u64 r = rw_two_helper(a0, a1);
  return r;
}

u64 caller_mut_two(u64 *a0, u64 *a1) {
  u64 r = mut_two_helper(a0, a1);
  return r;
}

u64 caller_slice_guard(u64 *a0, u64 *a1) {
  u64 r = rw_two_helper(a0, a1);
  return r;
}
"

private def RwTwoSpec : Spec [i64, i64] [i64] := fun (p0, p1, ()) m Q _ =>
  ∃ (xs0 xs1 : List (BitVec 64)) (R : Mem 64 → Prop),
    0 < xs0.length ∧ 0 < xs1.length ∧
    (array64 p0 xs0 ⋆ array64 p1 xs1 ⋆ R) m ∧
    ∀ m', (array64 p0 xs0 ⋆ array64 p1 (xs1.set 0 (xs0[0]?.getD 0#64 + 1#64)) ⋆ R) m' →
      Q (xs0[0]?.getD 0#64, ()) m'

private def MutTwoSpec : Spec [i64, i64] [i64] := fun (p0, p1, ()) m Q _ =>
  ∃ (xs0 xs1 : List (BitVec 64)) (R : Mem 64 → Prop),
    0 < xs0.length ∧ 0 < xs1.length ∧
    (array64 p0 xs0 ⋆ array64 p1 xs1 ⋆ R) m ∧
    ∀ m', (array64 p0 (xs0.set 0 (xs0[0]?.getD 0#64 + 1#64)) ⋆
      array64 p1 (xs1.set 0 (xs1[0]?.getD 0#64 + 2#64)) ⋆ R) m' →
      Q (xs0[0]?.getD 0#64 + xs1[0]?.getD 0#64, ()) m'

private def RwTwoSlicePreSpec (p0 p1 p2 p3 : BitVec 64) (s0 s1 : ErgoWs) (k : Nat) :
    Spec [i64, i64] [i64] := fun (a0, a1, ()) m Q _ =>
  ∃ (xs0 xs1 : List (BitVec 64)) (R : Mem 64 → Prop),
    Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a0, .a1] s0 s1 ∧
    (s1.a0.set k 99#64).take k = s1.a0.take k ∧
    0 < xs0.length ∧ 0 < xs1.length ∧
    (array64 a0 xs0 ⋆ array64 a1 xs1 ⋆ R) m ∧
    ∀ m', (array64 a0 xs0 ⋆ array64 a1 (xs1.set 0 (xs0[0]?.getD 0#64 + 1#64)) ⋆ R) m' →
      Q (xs0[0]?.getD 0#64, ()) m'

private theorem rw_two_helper_spec (Γ : Env) (X : XPost)
    (p0 p1 : BitVec 64) (xs0 xs1 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : 0 < xs0.length) (h1 : 0 < xs1.length)
    (hm : (array64 p0 xs0 ⋆ array64 p1 xs1 ⋆ R) m) :
    Func.wp Γ rw_two_helper_body (p0, p1, ()) m
      (fun r m' =>
        r.1 = xs0[0] ∧
        (array64 p0 xs0 ⋆ array64 p1 (xs1.set 0 (xs0[0] + 1#64)) ⋆ R) m') X := by
  sym =>
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    framecalc

private theorem mut_two_helper_spec (Γ : Env) (X : XPost)
    (p0 p1 : BitVec 64) (xs0 xs1 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : 0 < xs0.length) (h1 : 0 < xs1.length)
    (hm : (array64 p0 xs0 ⋆ array64 p1 xs1 ⋆ R) m) :
    Func.wp Γ mut_two_helper_body (p0, p1, ()) m
      (fun r m' =>
        r.1 = xs0[0] + xs1[0] ∧
        (array64 p0 (xs0.set 0 (xs0[0] + 1#64)) ⋆
          array64 p1 (xs1.set 0 (xs1[0] + 2#64)) ⋆ R) m') X := by
  sym =>
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    framecalc

/-- Multi-slice `fcall!` directly on `ErgoWs.At` where `.a0` is read-only and `.a1` is updated:
automatically carves both slices and repacks to `ErgoWs.At ... (s.set .a1 ...)` with NO redundant
`.set .a0`! -/
private theorem fcall_multislice_rw_repack_test (Γ : Env) (X : XPost)
    (hRw : Γ.Has "rw_two_helper" RwTwoSpec)
    (p0 p1 p2 p3 : BitVec 64) (s : ErgoWs) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : 0 < s.a0.length) (h1 : 0 < s.a1.length)
    (hm : (ErgoWs.At p0 p1 p2 p3 s ⋆ R) m) :
    Func.wp Γ caller_rw_two_body (p0, p1, ()) m
      (fun r m' =>
        r.1 = s.a0[0]?.getD 0#64 ∧
        (ErgoWs.At p0 p1 p2 p3 (s.set .a1 (s.a1.set 0 (s.a0[0]?.getD 0#64 + 1#64))) ⋆ R) m') X := by
  sym =>
    fsteps
    fcall! hRw
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    framecalc

/-- Multi-slice `fcall!` directly on `ErgoWs.At` where BOTH `.a0` and `.a1` are mutated:
automatically carves both slices, repacks back into a single `ErgoWs.At`, and matches even with
commuted `.set` order (`.set .a0 ... |>.set .a1 ...`) via `wsAtTProcImpl` congruence! -/
private theorem fcall_multislice_mut2_repack_test (Γ : Env) (X : XPost)
    (hMut : Γ.Has "mut_two_helper" MutTwoSpec)
    (p0 p1 p2 p3 : BitVec 64) (s : ErgoWs) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : 0 < s.a0.length) (h1 : 0 < s.a1.length)
    (hm : (ErgoWs.At p0 p1 p2 p3 s ⋆ R) m) :
    Func.wp Γ caller_mut_two_body (p0, p1, ()) m
      (fun r m' =>
        r.1 = s.a0[0]?.getD 0#64 + s.a1[0]?.getD 0#64 ∧
        (ErgoWs.At p0 p1 p2 p3
          ((s.set .a0 (s.a0.set 0 (s.a0[0]?.getD 0#64 + 1#64))).set .a1
            (s.a1.set 0 (s.a1[0]?.getD 0#64 + 2#64))) ⋆
          R) m') X := by
  sym =>
    fsteps
    fcall! hMut
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    framecalc

/-- `fcall!` discharging both a chained `Ws.AgreeOutside` side-condition AND a `List.take` slice
preservation precondition automatically via `FC.registerFcallPureCloser`
(`closeStateLensPureGoalImpl`). -/
private theorem fcall_pure_closer_hook_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 : BitVec 64) (s0 s1 s2 : ErgoWs) (k : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hRw : Γ.Has "rw_two_helper" (RwTwoSlicePreSpec p0 p1 p2 p3 s0 s2 k))
    (hA01 : Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a0] s0 s1)
    (hA12 : Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a1] s1 s2)
    (h0 : 0 < s2.a0.length) (h1 : 0 < s2.a1.length)
    (hm : (ErgoWs.At p0 p1 p2 p3 s2 ⋆ R) m) :
    Func.wp Γ caller_slice_guard_body (p0, p1, ()) m
      (fun r m' =>
        r.1 = s2.a0[0]?.getD 0#64 ∧
        (ErgoWs.At p0 p1 p2 p3
          (s2.set .a1 (s2.a1.set 0 (s2.a0[0]?.getD 0#64 + 1#64))) ⋆ R) m') X := by
  sym =>
    fsteps
    fcall! hRw
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    framecalc

/-- Multi-hop `Ws.AgreeOutside` chaining + `.set` peeling + subset monotonicity via `ws_congr`. -/
private theorem ws_congr_agree_multihop_test (p0 p1 p2 p3 : BitVec 64)
    (s0 s1 s2 : ErgoWs) (v0 : List (BitVec 64)) (v2 : List (BitVec 32))
    (h01 : Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a0] s0 s1)
    (h12 : Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a1] s1 s2) :
    Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a0, .a1, .b0]
      (s0.set .a0 v0) (s2.set .b0 v2) := by
  ws_congr

/-- Pointwise `SetLens` agreement → `Ws.Rest` congruence via `slice_congr`. -/
private theorem slice_congr_rest_from_pointwise_test (p0 p1 p2 p3 : BitVec 64)
    (s0 s1 : ErgoWs)
    (hpw : ∀ k ∈ (ErgoWs.lens p0 p1 p2 p3).tags, k ∉ ([.a0] : List ErgoWs.Tag) →
      (ErgoWs.lens p0 p1 p2 p3).get s1 k = (ErgoWs.lens p0 p1 p2 p3).get s0 k) :
    Ws.Rest (ErgoWs.lens p0 p1 p2 p3).toStateLens s0 [.a0, .a1] =
      Ws.Rest (ErgoWs.lens p0 p1 p2 p3).toStateLens s1 [.a0, .a1] := by
  slice_congr

/-- `Ws.Sub` congruence over untouched subset via `ws_congr`. -/
private theorem ws_congr_sub_untouched_test (p0 p1 p2 p3 : BitVec 64)
    (s0 s1 : ErgoWs)
    (hAgr : Ws.AgreeOutside (ErgoWs.lens p0 p1 p2 p3).toStateLens [.a0, .a1] s0 s1) :
    Ws.Sub (ErgoWs.lens p0 p1 p2 p3).toStateLens s1 [.b0, .buf] =
      Ws.Sub (ErgoWs.lens p0 p1 p2 p3).toStateLens s0 [.b0, .buf] := by
  ws_congr

/-- `slice_congr` on `List.take`/`List.drop`/slice-replace preservation + 2-way/3-way
`array64`/`bytes` reassembly + `Array.extract` preservation. -/
private theorem slice_congr_list_array_spatial_test
    (a : BitVec 64) (xs xs' ys : List (BitVec 64)) (arr : Array (BitVec 64))
    (lo len k i : Nat) (v : BitVec 64)
    (hlo : lo ≤ xs.length) (hy : ys.length = len) (hk1 : k ≤ lo) (hk2 : lo + len ≤ i)
    (hi : i < arr.size) (hpre : xs.take lo = xs'.take lo)
    (hmid : (xs.drop lo).take len = (xs'.drop lo).take len)
    (hsuf : xs.drop (lo + len) = xs'.drop (lo + len)) :
    (xs.take lo ++ ys ++ xs.drop (lo + len)).take k = xs.take k ∧
    (xs.take lo ++ ys ++ xs.drop (lo + len)).drop i = xs.drop i ∧
    (arr.set i v hi).extract lo (lo + len) = arr.extract lo (lo + len) ∧
    array64 a xs = array64 a xs' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> slice_congr

/-- `slice_congr` inside `sym =>` mode. -/
private theorem slice_congr_in_sym_test (xs ys : List (BitVec 64)) (k i : Nat) (v : BitVec 64)
    (hki : k ≤ i) (hEq : xs.take k = ys.take k) :
    (xs.set i v).take k = ys.take k := by
  sym =>
    slice_congr

/-- Spatial `array64_reassemble_slice` & `bytes_reassemble_slice` call-boundary reassembly. -/
private theorem spatial_reassemble_slice_test (a b : BitVec 64)
    (xs ys : List (BitVec 64)) (bs zs : List UInt8) (lo len : Nat)
    (R : Mem 64 → Prop) (m1 m2 : Mem 64)
    (hlo1 : lo + len ≤ xs.length) (hy1 : ys.length = len)
    (hlo2 : lo + len ≤ bs.length) (hy2 : zs.length = len) (hfit : bs.length ≤ 2 ^ 64)
    (hm1 : (array64 (a + BitVec.ofNat 64 (8 * lo)) ys ⋆
      (array64 a (xs.take lo) ⋆
        (array64 (a + BitVec.ofNat 64 (8 * lo + 8 * len)) (xs.drop (lo + len)) ⋆ R))) m1)
    (hm2 : (bytes (b + BitVec.ofNat 64 lo) zs ⋆
      (bytes b (bs.take lo) ⋆
        (bytes (b + BitVec.ofNat 64 (lo + len)) (bs.drop (lo + len)) ⋆ R))) m2) :
    (array64 a (xs.take lo ++ ys ++ xs.drop (lo + len)) ⋆ R) m1 ∧
    (bytes b (bs.take lo ++ zs ++ bs.drop (lo + len)) ⋆ R) m2 :=
  ⟨array64_reassemble_slice hlo1 hy1 hm1, bytes_reassemble_slice hlo2 hy2 hfit hm2⟩

private inductive StructTag | f0 | f1 deriving DecidableEq

private structure StructSt where
  f0 : List (BitVec 64)
  f1 : List (BitVec 64)

private def StructSt.get (s : StructSt) : (t : StructTag) → List (BitVec 64)
  | .f0 => s.f0
  | .f1 => s.f1

private def StructSt.set (s : StructSt) (t : StructTag) (v : List (BitVec 64)) : StructSt :=
  match t with
  | .f0 => { s with f0 := v }
  | .f1 => { s with f1 := v }

private def structLens (p0 p1 : BitVec 64) : SetLens StructTag StructSt where
  tags := [.f0, .f1]
  nodup := by decide
  Val := fun _ => List (BitVec 64)
  get := StructSt.get
  set := StructSt.set
  pred := fun
    | .f0, v => array64 p0 v
    | .f1, v => array64 p1 v
  get_set_self := fun _ t _ => by cases t <;> rfl
  get_set_ne := fun _ t1 t2 _ h => by
    cases t1 <;> cases t2 <;> simp_all [StructSt.get, StructSt.set]

/-- `focus_slice` on a custom `structure`-backed `SetLens` wrapped in `.set` (including `let`-bound
`.set` chains) reduces `StructSt.get` to the underlying field projection so `fsteps_nogrp`
discharges bounds checks against `s.f0.length`. -/
private theorem focus_slice_struct_set_reduce_test (Γ : Env) (X : XPost) (p0 p1 : BitVec 64)
    (s : StructSt) (v1 v1' : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : 0 < s.f0.length)
    (hm : (Ws.At (structLens p0 p1).toStateLens ((s.set .f1 v1).set .f1 v1') ⋆ R) m) :
    wp Γ (rs := [i64]) (fun r m' => r.1 = s.f0[0] ∧
      (Ws.At (structLens p0 p1).toStateLens ((s.set .f1 v1).set .f1 v1') ⋆ R) m') X
      (.load i64 (.var p0) fun v => .ret (Arg.var v, ())) m := by
  let s1 := s.set .f1 v1
  have hm' : (Ws.At (structLens p0 p1).toStateLens (s1.set .f1 v1') ⋆ R) m := hm
  clear hm
  focus_slice [.f0, .f1] at hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      unfocus_slice at hm'
      exact ⟨rfl, hm'⟩

private def UnrelatedWrap.set (_a _b : Nat) (s : StructSt) : StructSt := s

/-- Audit R97 `P1-8`: `extractSetLensSet?` must return `none` cleanly (no uncaught `mkAppOptM`
type-mismatch crash) when encountering an unrelated `*.set` term with `≥ 3` arguments. -/
private theorem focus_slice_unrelated_dot_set_no_crash_test (Γ : Env) (X : XPost)
    (p0 p1 : BitVec 64) (s : StructSt) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Ws.At (structLens p0 p1).toStateLens (UnrelatedWrap.set 1 2 s) ⋆ R) m) :
    wp Γ (rs := [i64]) (fun r m' => r.1 = 0#64 ∧
      (Ws.At (structLens p0 p1).toStateLens (UnrelatedWrap.set 1 2 s) ⋆ R) m') X
      (.ret (Arg.imm (0#64 : Val i64), ())) m := by
  focus_slice [.f0] at hm
  unfocus_slice at hm
  exact ⟨rfl, hm⟩

/-- Audit R98 `P1-20`: `normFocusedAtomExpr` must preserve non-definitional `SetLens.get_set_self`
proofs (e.g. symbolic tag `t : StructTag` whose `get_set_self` is proven by case split, not `rfl`)
rather than discarding the proof and emitting an ill-typed `@Eq.refl`. -/
private theorem focus_slice_symbolic_tag_nondef_get_set_test (p0 p1 : BitVec 64)
    (s : StructSt) (t : StructTag) (v : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (ht : t ∈ (structLens p0 p1).tags)
    (hm : (Ws.At (structLens p0 p1).toStateLens (s.set t v) ⋆ R) m) :
    ((structLens p0 p1).pred t v ⋆
      Ws.Rest (structLens p0 p1).toStateLens (s.set t v) [t] ⋆ R) m := by
  focus_slice [t] at hm
  exact hm

/-- Audit R98 `P1-22`: `evalSliceCongrMeta` must instantiate universe-polymorphic `Ws.At_congr`
and `Array.ext'` with fresh level metavariables so `Type 0` goals succeed. -/
private theorem ws_congr_at_and_array_ext_type0_test (p0 p1 p2 p3 : BitVec 64)
    (s0 s1 : ErgoWs) (a b : Array (BitVec 64))
    (hAtoms : ∀ k ∈ (ErgoWs.lens p0 p1 p2 p3).tags,
      (ErgoWs.lens p0 p1 p2 p3).toStateLens.atom k s0 =
        (ErgoWs.lens p0 p1 p2 p3).toStateLens.atom k s1)
    (hArr : a.toList = b.toList) :
    Ws.At (ErgoWs.lens p0 p1 p2 p3).toStateLens s0 =
      Ws.At (ErgoWs.lens p0 p1 p2 p3).toStateLens s1 ∧
    a = b := by
  refine ⟨?_, ?_⟩
  · ws_congr
    all_goals exact hAtoms _ (by assumption)
  · slice_congr

private structure OtherStructSt where
  val : Nat

private def OtherStructSt.get (_s : OtherStructSt) (_t : StructTag) : Nat := 0

/-- Audit R98 `P1-23`: `collectLocalAgreeEdges` must not throw an uncaught `mkAppOptM` type
mismatch when an unrelated local hypothesis quantifies over `.get` on a different state type
`σ' ≠ σ` sharing the same tag type `ι`. -/
private theorem ws_congr_unrelated_dot_get_hyp_no_crash_test (p0 p1 : BitVec 64)
    (s : StructSt) (v0 : List (BitVec 64)) (o0 o1 : OtherStructSt)
    (_hUnrel : ∀ k ∈ (structLens p0 p1).tags, k ∉ ([.f0] : List StructTag) →
      OtherStructSt.get o1 k = OtherStructSt.get o0 k) :
    Ws.Rest (structLens p0 p1).toStateLens (s.set .f0 v0) [.f0] =
      Ws.Rest (structLens p0 p1).toStateLens s [.f0] := by
  ws_congr

/-- SLRO `SetLens.updateSlice1_wpRo` combinator on `ErgoWs`. -/
private theorem setlens_updateSlice1_wpRo_test (ro : RoState) (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 : BitVec 64) (s : ErgoWs) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (ErgoWs.At p0 p1 p2 p3 s ⋆ R) m) :
    wpRo ro Γ (rs := [i64])
      (fun r m' => ∃ v', (r.1 = 0#64 ∧ v' = s.a0) ∧
        (ErgoWs.At p0 p1 p2 p3 (s.set .a0 v') ⋆ R) m')
      X (.ret (Arg.imm (0#64 : Val i64), ())) m := by
  refine SetLens.updateSlice1_wpRo (L := ErgoWs.lens p0 p1 p2 p3) (i := .a0)
    (ErgoWs.Tag.mem_all .a0) hm fun F hF => ?_
  exact ⟨s.a0, ⟨rfl, rfl⟩, hF⟩

/-! ## 3. Scoped `[grind]` `List`, `Array`, & `LeanQbe.T.Trie` Packs -/

section ScopedGrindPack
open scoped LeanQbe.T.FC.Ext

private theorem grind_list_set_getD_pack_test (xs : List (BitVec 64)) (i j : Nat)
    (v w d : BitVec 64) (hi : i < xs.length) (hne : i ≠ j) :
    ((xs.set i v).set i w)[i]?.getD d = w ∧
    ((xs.set i v).set i w)[j]?.getD d = xs[j]?.getD d ∧
    ((xs.set i v).set i w).length = xs.length := by
  grind

private theorem grind_list_take_drop_append_replicate_pack_test
    (xs ys : List Nat) (n lo len k : Nat) (a d : Nat)
    (hk : k ≤ lo) (hlo : lo ≤ xs.length) (hy : ys.length = len)
    (hn : 2 < n) :
    (xs.take lo ++ ys ++ xs.drop (lo + len)).take k = xs.take k ∧
    (xs.take lo ++ ys ++ xs.drop (lo + len)).drop (lo + len) = xs.drop (lo + len) ∧
    (List.replicate n a)[2]?.getD d = a ∧
    (List.replicate n a)[n]?.getD d = d := by
  grind

private theorem grind_list_getElem?_some_implications_test
    (xs : List Nat) (i : Nat) (v : Nat) (h : xs[i]? = some v) :
    i < xs.length ∧ xs[i]'(by grind) = v := by
  grind

private theorem grind_array_extract_toList_pack_test
    (arr : Array Nat) (i lo hi : Nat) (v : Nat) (hlt : i < arr.size) (h : hi ≤ i) :
    (arr.set i v hlt).extract lo hi = arr.extract lo hi ∧
    (arr.set i v hlt).size = arr.size ∧
    (arr.set i v hlt).toList = arr.toList.set i v := by
  grind

private theorem grind_trie_insert_erase_getD_pack_test
    (t : Trie Nat) (k1 k2 k3 : Nat) (v1 v2 d : Nat)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    (((t.insert k1 v1).insert k2 v2).erase k3).find? k1 = some v1 ∧
    (((t.insert k1 v1).insert k2 v2).erase k3).getD k2 d = v2 ∧
    (((t.insert k1 v1).insert k2 v2).erase k3).find? k3 = none ∧
    (((t.insert k1 v1).insert k2 v2).erase k3).getD k3 d = d ∧
    (Trie.empty (α := Nat)).getD k1 d = d := by
  grind

private theorem grind_trie_forward_implications_test
    (t : Trie Nat) (i j : Nat) (v w d : Nat)
    (hNone : (t.insert i v).find? j = none) :
    j ≠ i ∧ t.find? j = none ∧ t.getD j d = d ∧
    ((t.insert i w).find? j = none) := by
  grind

/-- Synergy test: `fcall!` multi-slice repack on `ErgoWs.At` + 1-line `grind` postcondition
discharge (updated slot, untouched suffix `drop 1`, untouched index `j ≠ 0`) using
`open scoped LeanQbe.T.FC.Ext`. -/
private theorem fcall_post_slice_with_scoped_grind_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 : BitVec 64) (s : ErgoWs) (j : Nat) (d : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hRw : Γ.Has "rw_two_helper" RwTwoSpec)
    (h0 : 0 < s.a0.length) (h1 : 0 < s.a1.length) (hj : j ≠ 0)
    (hm : (ErgoWs.At p0 p1 p2 p3 s ⋆ R) m) :
    Func.wp Γ caller_rw_two_body (p0, p1, ()) m
      (fun r m' => ∃ a1',
        r.1 = s.a0[0]?.getD 0#64 ∧
        a1'[0]?.getD d = s.a0[0]?.getD 0#64 + 1#64 ∧
        a1'[j]?.getD d = s.a1[j]?.getD d ∧
        a1'.drop 1 = s.a1.drop 1 ∧
        (ErgoWs.At p0 p1 p2 p3 (s.set .a1 a1') ⋆ R) m') X := by
  sym =>
    fsteps
    fcall! hRw
    fsteps
    ftactic =>
      refine ⟨s.a1.set 0 (s.a0[0]?.getD 0#64 + 1#64), rfl, by grind, by grind, by grind, ?_⟩
    framecalc

end ScopedGrindPack

/-! ## 4. `#assert_std3` Kernel Purity Gates (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbe.T.FC.Ext.wpRo_congr_expr
#assert_std3 LeanQbe.T.FC.Ext.func_wpRo_eq
#assert_std3 LeanQbe.T.FC.Ext.array64_reassemble_slice
#assert_std3 fsplit_wpRo_auto_eq_test
#assert_std3 fcall_multislice_rw_repack_test
#assert_std3 fcall_multislice_mut2_repack_test
#assert_std3 fcall_pure_closer_hook_test
#assert_std3 grind_trie_insert_erase_getD_pack_test

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  -- SubExprLemmas additions
  ``LeanQbe.T.FC.Ext.exprRoAddrK_roAddr,
  ``LeanQbe.T.FC.Ext.exprCallTableK_callTable,
  ``LeanQbe.T.FC.Ext.exprStackallocBody_stackalloc,
  ``LeanQbe.T.FC.Ext.exprStackallocK_stackalloc,
  ``LeanQbe.T.FC.Ext.wpRo_blocks_get_here,
  ``LeanQbe.T.FC.Ext.wpRo_blocks_get_there,
  ``LeanQbe.T.FC.Ext.wpRo_congr_expr,
  ``LeanQbe.T.FC.Ext.func_wpRo_eq,
  -- StateLensLemmas additions
  ``LeanQbe.T.FC.Ext.Ws.AgreeOutside.trans_append,
  ``LeanQbe.T.FC.Ext.Ws.AgreeOutside.congr_atom,
  ``LeanQbe.T.FC.Ext.Ws.Sub_congr_of_agreeOutside,
  ``LeanQbe.T.FC.Ext.Ws.At_congr_of_agreeOutside,
  ``LeanQbe.T.FC.Ext.Ws.rest_congr_of_subset,
  ``LeanQbe.T.FC.Ext.Ws.updateSlice1_wpRo,
  ``LeanQbe.T.FC.Ext.Ws.updateSlice2_wpRo,
  ``LeanQbe.T.FC.Ext.SetLens.At_congr_get,
  ``LeanQbe.T.FC.Ext.SetLens.Sub_congr_get,
  ``LeanQbe.T.FC.Ext.SetLens.get_set_of_not_mem,
  ``LeanQbe.T.FC.Ext.SetLens.agreeOutside_of_get_eq,
  ``LeanQbe.T.FC.Ext.SetLens.Rest_congr_get,
  ``LeanQbe.T.FC.Ext.SetLens.updateSlice1_wpRo,
  ``LeanQbe.T.FC.Ext.SetLens.updateSlice2_wpRo,
  ``LeanQbe.T.FC.Ext.SetLens.readWriteUpdate2_wpRo,
  ``LeanQbe.T.FC.Ext.array_congr_eq,
  ``LeanQbe.T.FC.Ext.array64_congr_eq,
  ``LeanQbe.T.FC.Ext.bytes_congr_eq,
  ``LeanQbe.T.FC.Ext.array_congr_take_drop,
  ``LeanQbe.T.FC.Ext.array64_congr_take_drop,
  ``LeanQbe.T.FC.Ext.bytes_congr_take_drop,
  ``LeanQbe.T.FC.Ext.array_congr_slice,
  ``LeanQbe.T.FC.Ext.array64_congr_slice,
  ``LeanQbe.T.FC.Ext.bytes_congr_slice,
  ``LeanQbe.T.FC.Ext.array_reassemble_slice,
  ``LeanQbe.T.FC.Ext.array64_reassemble_slice,
  ``LeanQbe.T.FC.Ext.bytes_reassemble_slice,
  ``LeanQbe.T.FC.Ext.take_slice_replace_of_le,
  ``LeanQbe.T.FC.Ext.drop_slice_replace_of_le,
  ``LeanQbe.T.FC.Ext.list_eq_of_take_drop,
  ``LeanQbe.T.FC.Ext.list_eq_of_slice_agree,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_lt,
  -- ListSimp additions
  ``LeanQbe.T.FC.Ext.length_take_eq_ite,
  ``LeanQbe.T.FC.Ext.getElem?_take_of_ge,
  ``LeanQbe.T.FC.Ext.getD_of_length_le,
  ``LeanQbe.T.FC.Ext.lt_length_of_getElem?_eq_some,
  ``LeanQbe.T.FC.Ext.getElem_eq_of_getElem?_eq_some,
  ``LeanQbe.T.FC.Ext.set_set_same,
  ``LeanQbe.T.FC.Ext.trie_getD_of_find?_eq_some,
  ``LeanQbe.T.FC.Ext.trie_getD_of_find?_eq_none,
  ``LeanQbe.T.FC.Ext.trie_find?_insert_ne_of_none,
  ``LeanQbe.T.FC.Ext.trie_find?_of_insert_eq_some_ne,
  ``LeanQbe.T.FC.Ext.trie_find?_insert_comm,
  ``LeanQbe.T.FC.Ext.trie_find?_insert_overwrite,
  -- Suite theorems
  ``combo_ro_lut_head, ``combo_stack1_body_head, ``combo_stack2_head, ``combo_tbl_b_head,
  ``combo_slice_eq_check, ``fsplit_wpRo_auto_eq_test, ``fsplit_wpRo_direct_eq_test,
  ``fsplit_func_wpRo_test, ``fsplit_wp_sym_unfolded_fallback_test,
  ``fsplit_wp_cond_eq_no_dropped_mvar_test, ``fsplit_wp_cond_auto_eq_no_dropped_mvar_test,
  ``plain_ro_after_head, ``wpRo_blocks_get_here_test,
  ``c0_ast_eq_slro_stackalloc_test, ``rw_two_helper_spec, ``mut_two_helper_spec,
  ``fcall_multislice_rw_repack_test, ``fcall_multislice_mut2_repack_test,
  ``fcall_pure_closer_hook_test, ``ws_congr_agree_multihop_test,
  ``slice_congr_rest_from_pointwise_test, ``ws_congr_sub_untouched_test,
  ``slice_congr_list_array_spatial_test, ``slice_congr_in_sym_test,
  ``spatial_reassemble_slice_test, ``focus_slice_struct_set_reduce_test,
  ``focus_slice_unrelated_dot_set_no_crash_test,
  ``focus_slice_symbolic_tag_nondef_get_set_test,
  ``ws_congr_at_and_array_ext_type0_test,
  ``ws_congr_unrelated_dot_get_hyp_no_crash_test,
  ``setlens_updateSlice1_wpRo_test, ``grind_list_set_getD_pack_test,
  ``grind_list_take_drop_append_replicate_pack_test,
  ``grind_list_getElem?_some_implications_test, ``grind_array_extract_toList_pack_test,
  ``grind_trie_insert_erase_getD_pack_test, ``grind_trie_forward_implications_test,
  ``fcall_post_slice_with_scoped_grind_test]

end LeanQbeTest.T.FrameCalcExtErgonomicsTest
