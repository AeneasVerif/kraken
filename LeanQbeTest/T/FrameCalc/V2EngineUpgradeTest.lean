/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.Index64
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit Tests for P0-1 (`FrameCalc` / `C0Stepper` / `StateLens` / `SubExpr`) V2 Engine Upgrades

Exercises all four P0-1 deliverables under `set_option framecalc.check true` and `<= std3` axioms:
1. **D1**: Reflective `O(N)` `sepPick_eq_of_perm` / `SepCtx.permute`, `sep_perm`, and `fperm`.
2. **D2**: In-`Grind` `.jnz` stepping + `FastPropBv`/zero-split `Grind` dead-branch pruning &
   `framecalc.compactSteps` frame-predicate `let`-hoisting.
3. **D3**: `StateLens` pre-call auto-focus & post-call auto-unfocus in `fcall`/`fcall!`, and
   `Ws.At` + `sep_perm` matching in `floop_inv` / `fwhile` / `fjump`.
4. **D4**: Semantic `c0_subexpr!` / `c0_subexpr_slice!` anchors (`to_bind`, `to_block`/`body`,
   `to_loop`, `after_call`, `to_jnz_on`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbeTest.T.FrameCalc.V2EngineUpgradeTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.FC.Index64
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.BytesWord

/-! ## 1. Deliverable 1: Reflective `O(N)` `sep_perm`, `fperm`, & Proof-Size Guard -/

private theorem d1_sepPick_refl_test (A B C D E : Mem 64 → Prop) :
    sepPick [A, B, C, D, E] [0, 1, 2, 3, 4] = sepPick [A, B, C, D, E] [4, 2, 0, 3, 1] :=
  sepPick_eq_of_perm [A, B, C, D, E] [0, 1, 2, 3, 4] [4, 2, 0, 3, 1] rfl

private abbrev PairWrap (X Y : Mem 64 → Prop) : Mem 64 → Prop := X ⋆ Y

private theorem d1_sep_perm_forms_test
    (P0 P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop) (m : Mem 64) :
    ((P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) =
      (P7 ⋆ (P5 ⋆ P3) ⋆ (P1 ⋆ emp ⋆ P0) ⋆ (P6 ⋆ P4 ⋆ P2))) ∧
    (((PairWrap P0 P1 ⋆ P2 ⋆ P3 ⋆ P4) m) = ((P4 ⋆ P1 ⋆ P3 ⋆ P0 ⋆ P2) m)) ∧
    (((P0 ⋆ P1 ⋆ P2 ⋆ P3) m) ↔ ((P3 ⋆ P2 ⋆ P1 ⋆ P0) m)) := by
  refine ⟨by sep_perm, by sep_perm, by sep_perm⟩

private theorem d1_fperm_ctx_and_term_test
    (P0 P1 P2 P3 P4 P5 : Mem 64 → Prop) (m : Mem 64)
    (hm : ((P0 ⋆ P1) ⋆ (P2 ⋆ P3) ⋆ P4 ⋆ P5) m) :
    (P5 ⋆ P3 ⋆ P1 ⋆ (P4 ⋆ P2 ⋆ P0)) m ∧
    (P2 ⋆ (P5 ⋆ P0) ⋆ (P4 ⋆ P1 ⋆ P3)) m ∧
    (P4 ⋆ P3 ⋆ P2 ⋆ P1 ⋆ P0 ⋆ P5) m := by
  refine ⟨by fperm, by fperm hm, ?_⟩
  sym =>
    fperm hm

meta section
open Lean Meta Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  let memTy := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let predTy ← mkArrow memTy (mkSort .zero)
  let benchPermObjs (n : Nat) : TermElabM Nat := do
    let rec mkPs (i : Nat) (acc : Array Lean.Expr) (k : Array Lean.Expr → TermElabM Nat) :
        TermElabM Nat := do
      if i ≥ n then k acc
      else withLocalDeclD (Name.mkSimple s!"A{i}") predTy fun p => mkPs (i + 1) (acc.push p) k
    mkPs 0 #[] fun ps => do
      let mkLeft (xs : Array Lean.Expr) : MetaM Lean.Expr :=
        (xs.extract 1 xs.size).foldlM (fun a b => mkAppM ``Std.ExtHashMap.sep #[a, b]) xs[0]!
      let lhs ← mkLeft ps
      let rhs ← mkLeft ps.reverse
      let eqTy ← mkEq lhs rhs
      let g ← mkFreshExprSyntheticOpaqueMVar eqTy
      FC.runSepPermGoal g.mvarId!
      let pf ← instantiateMVars g
      pf.numObjs
  let objs20 ← benchPermObjs 20
  let objs40 ← benchPermObjs 40
  unless objs20 < 900 && objs40 < 1800 && objs40 * 10 ≤ objs20 * 22 do
    throwError "D1 O(N) regression: objs(20)={objs20}, objs(40)={objs40}"
end

/-! ### 1b. Hardening: Kernel Height-Inversion Guard, Opt-In Unfold, Partial Frame & `sep_frame` -/

-- High-height recursive spatial def + SplitMix64-style `let`-bound index (reproduces the C107
-- HashMap kernel height-inversion OOM pattern if reflective proofs do not lambda-abstract atoms).
private def mixIdx64 (k : BitVec 64) (cap s : Nat) : Nat :=
  let x1 := (k ^^^ (k >>> 30)) * 0xbf58476d1ce4e5b9#64
  let x2 := (x1 ^^^ (x1 >>> 27)) * 0x94d049bb133111eb#64
  ((x2 ^^^ (x2 >>> 31)).toNat + s) % cap

private def recSlotPred (a : BitVec 64) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | v :: vs => cell64 a v ⋆ recSlotPred (a + 8#64) vs

private def OpaqueBundle (A B : Mem 64 → Prop) : Mem 64 → Prop := A ⋆ B

private abbrev AliasCell (a v : BitVec 64) : Mem 64 → Prop := cell64 a v

private theorem d1b_kernel_height_and_let_guard_test
    (a k : BitVec 64) (cap s : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((AliasCell a k ⋆ (recSlotPred a (xs.take (mixIdx64 k cap s)) ⋆
      recSlotPred (a + 8#64) (xs.drop (mixIdx64 k cap s + 1)))) ⋆ R) m) :
    let idx := mixIdx64 k cap s
    (cell64 a k ⋆ (recSlotPred a (xs.take idx) ⋆
      recSlotPred (a + 8#64) (xs.drop (idx + 1)) ⋆ R)) m := by
  intro idx
  fperm hm

private theorem d1b_let_bundle_and_explicit_unfold_test
    (P0 P1 P2 P3 P4 : Mem 64 → Prop) (m : Mem 64)
    (hm : (OpaqueBundle P0 P1 ⋆ P2 ⋆ P3 ⋆ P4) m) :
    (let tail := P3 ⋆ P4; (P2 ⋆ P1 ⋆ P0 ⋆ tail) m) ∧
    (OpaqueBundle P0 P1 ⋆ P2 ⋆ P3 ⋆ P4 = P4 ⋆ P1 ⋆ P3 ⋆ P0 ⋆ P2) := by
  refine ⟨?_, by sep_perm [OpaqueBundle]⟩
  intro tail
  fperm [OpaqueBundle] hm

private theorem d1b_partial_frame_and_contains_test
    (P0 P1 P2 P3 P4 : Mem 64 → Prop) (a v : BitVec 64) (m : Mem 64)
    (hm : (P0 ⋆ cell64 a v ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m) :
    (∃ F : Mem 64 → Prop, (P3 ⋆ P0 ⋆ F) m) ∧
    (m =*> (P4 ⋆ P1)) ∧
    (∃ (v' : BitVec 64) (F : Mem 64 → Prop), (cell64 a v' ⋆ P2 ⋆ F) m) := by
  refine ⟨by fperm hm, by fperm hm, ?_⟩
  refine ⟨_, _, by fperm hm⟩

private theorem d1b_sep_frame_mono_test
    (P0 P1 P2 P3 Q1 Q3 : Mem 64 → Prop) (m : Mem 64)
    (h1 : ∀ m', P1 m' → Q1 m') (h3 : ∀ m', P3 m' → Q3 m')
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3) m) :
    (P2 ⋆ Q3 ⋆ P0 ⋆ Q1) m ∧
    (P2 ⋆ Q1 ⋆ P0 ⋆ P3) m ∧
    (∃ F : Mem 64 → Prop, (Q1 ⋆ P2 ⋆ F) m) ∧
    (P0 ⋆ Q1 ⋆ P2 ⋆ P3) m := by
  refine ⟨by sep_frame hm using [h1, h3], ?_, ?_, ?_⟩
  · sep_frame hm
    exact h1
  · sep_frame hm using [h1]
  · sym =>
      sep_frame hm using [h1]

-- Negative transparency-guard test: opaque wrapper WITHOUT `[OpaqueBundle]` MUST fail fast with
-- a diagnostic naming `OpaqueBundle` (never unfolding at `.default` transparency).
meta section
open Lean Meta Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  let memTy := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let predTy ← mkArrow memTy (mkSort .zero)
  withLocalDeclD `A predTy fun a =>
  withLocalDeclD `B predTy fun b =>
  withLocalDeclD `C predTy fun c => do
    let lhs ← mkAppM ``Std.ExtHashMap.sep #[← mkAppM ``OpaqueBundle #[a, b], c]
    let rhs ← mkAppM ``Std.ExtHashMap.sep #[c, ← mkAppM ``Std.ExtHashMap.sep #[b, a]]
    let eqTy ← mkEq lhs rhs
    let g ← mkFreshExprSyntheticOpaqueMVar eqTy
    let failedWithHint ← try
      FC.runSepPermGoal g.mvarId!
      pure false
    catch e =>
      let msg ← e.toMessageData.toString
      pure ((msg.splitOn "OpaqueBundle").length > 1)
    unless failedWithHint do
      throwError "D1b transparency guard failed: expected crisp diagnostic naming `OpaqueBundle`"
end

/-! ## 2. Deliverable 2: In-`Grind` `.jnz` Pruning & `framecalc.compactSteps` -/

c0_decl! d2Mod "
u64 jnz_egraph_prune(u64 a, u64 b, u64 *p) {
  u64 c = a + 4ULL + 4ULL;
  if (c != b) {
    return 999ULL;
  }
  u64 v = *p;
  if (v < v) {
    return 888ULL;
  }
  return v + 1ULL;
}

void multi_store_compact(u64 *p0, u64 *p1, u64 *p2, u64 *p3, u64 *p4, u64 *p5) {
  u64 x = *p0;
  *p1 = x + 1ULL;
  u64 y = *p1;
  *p2 = y + 2ULL;
  *p3 = x + y;
}
"

set_option framecalc.jnzGrindPrune true in
private theorem d2_in_grind_jnz_prune_test (Γ : Env) (X : XPost)
    (a b v0 : BitVec 64) (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hab : b = a + 8#64) (hm : (cell64 p v0 ⋆ R) m) :
    Func.wp Γ jnz_egraph_prune_body (a, b, p, ()) m
      (fun r m' => r.1 = v0 + 1#64 ∧ (cell64 p v0 ⋆ R) m') X := by
  unfold Func.wp jnz_egraph_prune_body
  sym =>
    -- Both dead `.jnz` branches (`a + 4 + 4 != b` under `b = a + 8` and `v < v`) auto-prune
    -- inside the active Grind session, leaving a single straight-line goal!
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    fframe

set_option framecalc.compactSteps true in
private theorem d2_compact_steps_on_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 v0 v1 v2 v3 v4 v5 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 p0 v0 ⋆ cell64 p1 v1 ⋆ cell64 p2 v2 ⋆
           cell64 p3 v3 ⋆ cell64 p4 v4 ⋆ cell64 p5 v5 ⋆ R) m) :
    Func.wp Γ multi_store_compact_body (p0, p1, p2, p3, p4, p5, ()) m
      (fun _ m' => (cell64 p0 v0 ⋆ cell64 p1 (v0 + 1#64) ⋆ cell64 p2 (v0 + 1#64 + 2#64) ⋆
        cell64 p3 (v0 + (v0 + 1#64)) ⋆ cell64 p4 v4 ⋆ cell64 p5 v5 ⋆ R) m') X := by
  unfold Func.wp multi_store_compact_body
  sym =>
    fsteps
    fframe

set_option framecalc.compactSteps false in
private theorem d2_compact_steps_off_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 v0 v1 v2 v3 v4 v5 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 p0 v0 ⋆ cell64 p1 v1 ⋆ cell64 p2 v2 ⋆
           cell64 p3 v3 ⋆ cell64 p4 v4 ⋆ cell64 p5 v5 ⋆ R) m) :
    Func.wp Γ multi_store_compact_body (p0, p1, p2, p3, p4, p5, ()) m
      (fun _ m' => (cell64 p0 v0 ⋆ cell64 p1 (v0 + 1#64) ⋆ cell64 p2 (v0 + 1#64 + 2#64) ⋆
        cell64 p3 (v0 + (v0 + 1#64)) ⋆ cell64 p4 v4 ⋆ cell64 p5 v5 ⋆ R) m') X := by
  unfold Func.wp multi_store_compact_body
  sym =>
    fsteps
    fframe

/-! ## 3. Deliverable 3: `StateLens` Auto-Focus/Unfocus in `fcall` & `Ws.At` Loop Matching -/

private abbrev BoxVal := BitVec 64

private def CustomTagBox (ptr : BitVec 64) (val : BoxVal) : Mem 64 → Prop :=
  cell64 ptr val

private c0_state_lens! Ws6 (p0 p1 p2 p3 p4 p5 : BitVec 64) where
  [a0 : u64 at p0, a1 : u64 at p1, a2 : u64 at p2,
   b3 : u32 at p3, b4 : u32 at p4, box5 : slice (BoxVal) (CustomTagBox p5)]

c0_decl! d3Mod "
extern void touch_two_slices(u64 *a1, u32 *b4);
extern void touch_custom_box(u64 *box5);

void caller_auto_focus(u64 *p0, u64 *p1, u64 *p2, u32 *p3, u32 *p4, u64 *p5) {
  touch_two_slices(p1, p4);
  touch_custom_box(p5);
}

void loop_ws_test(u64 *p0, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    p0[0] = i;
    i = i + 1ULL;
  }
}
"

private def touchTwoSpec : Spec [i64, i64] [] :=
  fun (p1, p4, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (ys : List (BitVec 32)) (R : Mem 64 → Prop),
      (array64 p1 xs ⋆ array (t := i32) p4 ys ⋆ R) m ∧
      ∀ (xs' : List (BitVec 64)) (ys' : List (BitVec 32)) m',
        xs'.length = xs.length → ys'.length = ys.length →
        (array64 p1 xs' ⋆ array (t := i32) p4 ys' ⋆ R) m' →
        Q () m'

private def touchBoxSpec : Spec [i64] [] :=
  fun (p5, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (CustomTagBox p5 v ⋆ R) m ∧
      ∀ m', (CustomTagBox p5 (v + 1#64) ⋆ R) m' → Q () m'

private theorem d3_statelens_autofocus_fcall_test (Γ : Env) (X : XPost)
    (hTwo : Γ.Has "touch_two_slices" touchTwoSpec)
    (hBox : Γ.Has "touch_custom_box" touchBoxSpec)
    (p0 p1 p2 p3 p4 p5 : BitVec 64) (s : Ws6) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Ws6.At p0 p1 p2 p3 p4 p5 s ⋆ R) m) :
    Func.wp Γ caller_auto_focus_body (p0, p1, p2, p3, p4, p5, ()) m
      (fun _ m' => ∃ (a1' : List (BitVec 64)) (b4' : List (BitVec 32)),
        a1'.length = s.a1.length ∧ b4'.length = s.b4.length ∧
        (Ws6.At p0 p1 p2 p3 p4 p5
          (((s.set .a1 a1').set .b4 b4').set .box5 (s.box5 + 1#64)) ⋆ R) m') X := by
  unfold Func.wp caller_auto_focus_body
  sym =>
    -- Zero manual `focus_slice` or `unfocus_slice`: `fcall!` auto-focuses `[.a1, .b4]` on the
    -- 2-slice call, unfocuses back to `Ws.At`, then auto-focuses custom `.box5` and unfocuses!
    fcall! hTwo
    fcall! hBox
    fsteps
    ftactic => refine ⟨_, _, by assumption, by assumption, ?_⟩
    fperm

private theorem d3_loop_ws_perm_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 n : BitVec 64) (s0 : Ws6) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen0 : s0.a0.length = n.toNat) (hn : n.toNat ≤ 1024)
    (hm : (R ⋆ Ws6.At p0 p1 p2 p3 p4 p5 s0) m) :
    Func.wp Γ loop_ws_test_body (p0, n, ()) m
      (fun _ m' => ∃ s' : Ws6, s'.a0.length = n.toNat ∧
        (Ws6.At p0 p1 p2 p3 p4 p5 s' ⋆ R) m') X := by
  unfold Func.wp loop_ws_test_body
  sym =>
    fsteps_nogrp
    fwhile (proj := fun st : BitVec 64 × Ws6 => (st.1, ()))
      (μ := fun st => n.toNat - st.1.toNat)
      (inv := fun st => st.1.toNat ≤ n.toNat ∧ (st.2.fn .a0).length = n.toNat)
      (mem := fun st => Ws6.At p0 p1 p2 p3 p4 p5 st.2)
    · fsteps_nogrp
      fjump (st := (0#64, s0))
      · ftactic => exact ⟨Nat.zero_le _, hlen0⟩
      · fperm
    · ftactic =>
        rename_i _J st _ml _hws _ih _hle hlen
      fsteps_nogrp
      · ftactic =>
          rename_i _m' pk _hpk_eq hpk_len _hm'
          exact _ih (st.1 + 1#64, st.2.set .a0 pk) _ (by bv_omega)
            ⟨by bv_omega, by dsimp only [Ws6.set]; simp only [↓reduceDIte, hpk_len]; exact hlen⟩
            (by fperm)
      · ftactic => refine ⟨st.2, hlen, ?_⟩
        fperm

/-! ## 4. Deliverable 4: Named & Structural Anchors in `c0_subexpr!` / `c0_subexpr_slice!` -/

c0_decl! d4Mod "
extern u64 step_init(u64 x);
extern u64 step_mid(u64 x);

u64 d4_pipeline(u64 *ptr, u64 lim) {
  u64 seed = *ptr;
  if (seed == 0ULL) {
    return 0ULL;
  }
  u64 r1 = step_init(seed);
  if (r1 > lim) {
    return 1ULL;
  }
  u64 r2 = step_mid(r1);
  u64 i = 0ULL;
  while (i < lim) {
    if (i == r2) {
      break;
    }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < i) {
    j = j + 1ULL;
  }
  return j;
}
"

-- 1) `to_bind "ld"` (walks through the C0 load binder)
private c0_subexpr! d4AfterSeedLoad from d4_pipeline_body at [to_bind "ld"]
-- 2) `to_jnz_on "ld"` (locates the `.jnz` branching on the loaded `seed == 0` condition)
private c0_subexpr! d4SeedJnz from d4_pipeline_body at [to_jnz_on "ld"]
-- 3) `after_call "step_init"` & `after_call "step_mid"` (walks across early-return `.jnz` guards!)
private c0_subexpr! d4AfterInit from d4_pipeline_body at [after_call "step_init"]
private c0_subexpr! d4AfterMid from d4_pipeline_body at [after_call "step_mid"]
-- 4) `to_loop` (skips outer `loop_break` wrapper group and lands on Loop 1's loop `Expr.group`!)
--    and `to_loop 2` (lands directly on sequential Loop 2's loop `Expr.group`!)
private c0_subexpr! d4Loop1 from d4_pipeline_body at [to_loop]
private c0_subexpr! d4Loop2 from d4_pipeline_body at [to_loop 2]
-- 5) `to_bind "idx_val"`, `to_jnz_on "idx_val"`, `to_block "slow_path"`, & `body "slow_arg"` on
--    PHOAS destructuring lambdas & multi-block `Expr.group`
private def phoasTwoBlockFn : Func [i64] [i64] := fun _V _L (x, ()) =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var x, Arg.imm 1#64, ())⟩ fun (idx_val, ()) =>
  Expr.let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var idx_val, Arg.imm 0#64, ())⟩
    fun (is_z, ()) =>
  Expr.jnz (Arg.var is_z) (Expr.ret (Arg.imm 0#64, ())) <|
  Expr.group (sig := [[i64], [i64]])
    (fun (_fast_path, slow_path, ()) =>
      Blocks.cons (fun (a, ()) => Expr.jump slow_path (Arg.var a, ())) <|
      Blocks.cons (fun (slow_arg, ()) => Expr.ret (Arg.var slow_arg, ())) Blocks.nil)
    (fun (fast_path, _slow_path, ()) => Expr.jump fast_path (Arg.var idx_val, ()))

private c0_subexpr! d4PhoasBind from phoasTwoBlockFn at [to_bind "idx_val"]
private c0_subexpr! d4PhoasJnz from phoasTwoBlockFn at [to_jnz_on "idx_val"]
private c0_subexpr! d4PhoasSlowByLbl from phoasTwoBlockFn at [to_jnz, jnzF, to_block "slow_path"]
private c0_subexpr! d4PhoasSlowByParam from phoasTwoBlockFn at
  [to_jnz, jnzF, to_group, body "slow_arg"]
-- 6) `c0_subexpr_slice!` using `after_call` inside `cut [...]`!
private c0_subexpr_slice! d4InitSlice from d4_pipeline_body at [to_bind "ld"]
  cut [kAfterInit at [after_call "step_init"]]

private theorem d4_anchors_check (arg : BitVec 64) :
    d4PhoasSlowByLbl arg = Expr.ret (Arg.var arg, ()) ∧
    d4PhoasSlowByParam arg = Expr.ret (Arg.var arg, ()) :=
  ⟨rfl, rfl⟩

/-! ## 4b. Track 2: Struct-Backed `c0_state_lens!`, Shared-Base Auto-Focus, & `floop_inv` Frame -/

private structure T2Bufs where
  vals : List (BitVec 64)
  idx  : List (BitVec 32)
  out  : List UInt8

private c0_state_lens! T2Ws on T2Bufs (base : BitVec 64) (offIdx offOut : Nat)
    (pRo : BitVec 64) (roTab : List (BitVec 64)) where
  [vals at base,
   idx at base + BitVec.ofNat 64 offIdx,
   out at base + BitVec.ofNat 64 offOut,
   ro : const (array64 pRo roTab)]

c0_decl! t2Track2Mod "
u64 t2_shared_base_ops(u64 *vals, u32 *idx, u8 *out, u64 *ro) {
  u64 r = ro[0];
  u32 k = idx[0];
  u64 v = vals[0] + r + (u64)k;
  vals[0] = v;
  out[0] = (u8)(v & 255ULL);
  out[1] = (u8)((v >> 8ULL) & 255ULL);
  return v;
}

void t2_loop_one_of_many(u64 *a, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    a[i] = i;
    i = i + 1ULL;
  }
}

void t2_loop_ws_slice(u64 *a0, u32 *b3, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    u32 x = b3[i];
    a0[i] = (u64)x;
    i = i + 1ULL;
  }
}
"

private theorem t2_struct_lens_autofocus_test (Γ : Env) (X : XPost)
    (base pRo : BitVec 64) (offIdx offOut : Nat) (roTab : List (BitVec 64))
    (st : T2Bufs) (R : Mem 64 → Prop) (m : Mem 64)
    (hro : 0 < roTab.length) (hidx : 0 < st.idx.length)
    (hvals : 0 < st.vals.length) (hout : 2 ≤ st.out.length) (houtFit : st.out.length < 2 ^ 64)
    (hm : (T2Ws.At base offIdx offOut pRo roTab st ⋆ R) m) :
    Func.wp Γ t2_shared_base_ops_body
      (base, base + BitVec.ofNat 64 offIdx, base + BitVec.ofNat 64 offOut, pRo, ()) m
      (fun r m' => ∃ st' : T2Bufs,
        r.1 = st.vals[0] + roTab[0] + BitVec.setWidth 64 st.idx[0] ∧
        st'.vals = st.vals.set 0 r.1 ∧
        st'.idx = st.idx ∧
        st'.out.length = st.out.length ∧
        (T2Ws.At base offIdx offOut pRo roTab st' ⋆ R) m') X := by
  unfold Func.wp t2_shared_base_ops_body
  sym =>
    -- Zero `focus_slice` / `unfocus_slice`: `fsteps_nogrp` focuses `.ro`, `.idx`, `.vals`, `.out`
    -- across shared-base arena addresses (`base`, `base + offIdx`, `base + offOut`), folds the
    -- 2-byte `out` store chain, and unfocuses into `{ vals := ..., idx := st.idx, out := ... }`.
    fsteps_nogrp
    framecalc

private theorem t2_floop_inv_autoframe_multiarray_test (Γ : Env) (X : XPost)
    (a b1 b2 b3 b4 b5 n : BitVec 64)
    (xs ys1 ys2 ys3 : List (BitVec 64)) (zs4 : List (BitVec 32)) (bs5 : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = n.toNat) (hn : n.toNat ≤ 1024)
    (hm : (array64 a xs ⋆ array64 b1 ys1 ⋆ array64 b2 ys2 ⋆ array64 b3 ys3 ⋆
           array (t := i32) b4 zs4 ⋆ bytes b5 bs5 ⋆ R) m) :
    Func.wp Γ t2_loop_one_of_many_body (a, n, ()) m
      (fun _ m' => ∃ xs' : List (BitVec 64), xs'.length = n.toNat ∧
        (array64 a xs' ⋆ array64 b1 ys1 ⋆ array64 b2 ys2 ⋆ array64 b3 ys3 ⋆
         array (t := i32) b4 zs4 ⋆ bytes b5 bs5 ⋆ R) m') X := by
  unfold Func.wp t2_loop_one_of_many_body
  sym =>
    fsteps_nogrp
    -- `floop_inv` mentions ONLY `array64 a xs' ml`; all 5 untouched arrays + `R` are auto-framed.
    floop_inv
      (inv := fun (i, ()) ml => ∃ xs' : List (BitVec 64),
        xs'.length = n.toNat ∧ i.toNat ≤ n.toNat ∧ array64 a xs' ml)
      (μ := fun (i, ()) => n.toNat - i.toNat)
    · fsteps_nogrp
      ftactic => refine ⟨xs, hlen, Nat.zero_le _, by fperm hm⟩
    · fsteps_nogrp
      · tactic => bv_omega
      · framecalc
      · framecalc

private theorem t2_floop_inv_ws_slice_autofocus_frame_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 n : BitVec 64) (s0 : Ws6) (R : Mem 64 → Prop) (m : Mem 64)
    (ha0 : s0.a0.length = n.toNat) (hb3 : s0.b3.length = n.toNat) (hn : n.toNat ≤ 1024)
    (hm : (Ws6.At p0 p1 p2 p3 p4 p5 s0 ⋆ R) m) :
    Func.wp Γ t2_loop_ws_slice_body (p0, p3, n, ()) m
      (fun _ m' => ∃ a0' : List (BitVec 64), a0'.length = n.toNat ∧
        (Ws6.At p0 p1 p2 p3 p4 p5 (s0.set .a0 a0') ⋆ R) m') X := by
  unfold Func.wp t2_loop_ws_slice_body
  sym =>
    fsteps_nogrp
    -- `floop_inv` mentions ONLY `array64 p0 a0' ml`: it auto-focuses `.a0` out of `Ws6.At`,
    -- frames `Ws.Rest ... [.a0] ⋆ R`, and `fsteps_nogrp` reads `b3[i]` from `Ws.Rest`.
    floop_inv
      (inv := fun (i, ()) ml => ∃ a0' : List (BitVec 64),
        a0'.length = n.toNat ∧ i.toNat ≤ n.toNat ∧ array64 p0 a0' ml)
      (μ := fun (i, ()) => n.toNat - i.toNat)
    · fsteps_nogrp
      ftactic => refine ⟨s0.a0, ha0, Nat.zero_le _, by framecalc⟩
    · fsteps_nogrp
      · tactic => bv_omega
      · framecalc
      · framecalc

/-! ## 5. Track 3: `compactSteps` Regression Gate, `OpCode.bswap`/`rotr`, & `BytesWord` Codecs -/

meta section
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let findProofSize (base : Name) : CommandElabM Nat := do
    let pbase := if isPrivateName base then base else mkPrivateName env base
    let mut best := 0
    for (nm, ci) in env.constants.map₂.toList do
      if (toString nm).startsWith (toString pbase ++ "._proof") then
        if let some v := ci.value? (allowOpaque := true) then
          best := max best (← (ShareCommon.shareCommon v).numObjs)
    if best == 0 then
      if let some ci := env.find? pbase then
        if let some v := ci.value? (allowOpaque := true) then
          best ← (ShareCommon.shareCommon v).numObjs
    return best
  let objsOn ← findProofSize ``d2_compact_steps_on_test
  let objsOff ← findProofSize ``d2_compact_steps_off_test
  if objsOn == 0 || objsOff == 0 then
    throwError "missing compactSteps proof constants: on={objsOn} off={objsOff}"
  unless objsOn < objsOff && objsOn < 2200 do
    throwError "compactSteps regression: on={objsOn} objs vs off={objsOff} objs"
end

private def bswapRotrStoreProg : Func [i64, i64, i32] [i32] := fun _V _L (pSrc, pDst, v, ()) =>
  Expr.load i32 (Arg.var pSrc) fun x =>
  Expr.let_ (op1 (.bswap i32) (Arg.var x)) fun xSw =>
  Expr.let_ (op2 (.rotr i32) (Arg.var xSw.fst) (Arg.imm 8#32)) fun xRot =>
  Expr.let_ (op1 (.bswap i32) (Arg.var v)) fun vSw =>
  Expr.store (Arg.var (t := i32) vSw.fst) (Arg.var pDst) <|
  Expr.ret (Arg.var xRot.fst, ())

set_option framecalc.bytesWord true in
private theorem d5_bytesword_be_bswap_rotr_test (Γ : Env) (X : XPost)
    (pSrc pDst : BitVec 64) (w v : BitVec 32) (dstBs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hdst : 4 ≤ dstBs.length) (hfit : dstBs.length ≤ 2 ^ 64)
    (hm : (bytes pSrc (BytesWord.u32ToBytesBE w) ⋆ bytes pDst dstBs ⋆ R) m) :
    Func.wp Γ bswapRotrStoreProg (pSrc, pDst, v, ()) m
      (fun r m' => r.1 = w.rotateRight 8 ∧
        (bytes pSrc (BytesWord.u32ToBytesBE w) ⋆
          bytes pDst (BytesWord.writeU32BE dstBs 0 v) ⋆ R) m') X := by
  unfold Func.wp bswapRotrStoreProg
  sym =>
    fsteps
    ftactic =>
      refine ⟨?_, ?_⟩
      · rw [BytesWord.bswapBits32_eq_bswap32, BytesWord.bswap32_bswap32]
      · fperm

private def bytesWordSliceProg : Func [i64, i64] [i32] := fun _V _L (pRaw, pWords, ()) =>
  Expr.let_ (op2 (.add i64) (Arg.var pRaw) (Arg.imm 4#64)) fun pRaw4 =>
  Expr.load i32 (Arg.var pRaw4.fst) fun x =>
  Expr.let_ (op2 (.add i64) (Arg.var pWords) (Arg.imm 8#64)) fun pW2 =>
  Expr.load i32 (Arg.var pW2.fst) fun y =>
  Expr.let_ (op2 (.xor i32) (Arg.var x) (Arg.var y)) fun z =>
  Expr.store (Arg.var (t := i32) z.fst) (Arg.var pW2.fst) <|
  Expr.store (Arg.var (t := i32) z.fst) (Arg.var pRaw4.fst) <|
  Expr.ret (Arg.var z.fst, ())

set_option framecalc.bytesWord true in
private theorem d5_bytesword_slice_and_wordsToBytes_test (Γ : Env) (X : XPost)
    (pRaw pWords : BitVec 64) (rawBs : List UInt8) (ws : List (BitVec 32)) (R : Mem 64 → Prop)
    (m : Mem 64) (hraw : rawBs.length = 16) (hws : ws.length = 4)
    (hm : (bytes pRaw rawBs ⋆ bytes pWords (BytesWord.wordsToBytes32 ws) ⋆ R) m) :
    let z := BytesWord.readU32LE rawBs 4 ^^^ ws.getD 2 0#32
    Func.wp Γ bytesWordSliceProg (pRaw, pWords, ()) m
      (fun r m' => r.1 = z ∧
        (bytes pRaw (BytesWord.writeU32LE rawBs 4 z) ⋆
          bytes pWords (BytesWord.wordsToBytes32 (ws.set 2 z)) ⋆ R) m') X := by
  dsimp only
  unfold Func.wp bytesWordSliceProg
  sym =>
    fsteps
    ftactic => refine ⟨rfl, ?_⟩
    fframe

private def byteSetProg : Func [i64, i64] [i8] := fun _V _L (buf, i, ()) =>
  Expr.let_ (op2 (.add i64) (Arg.var buf) (Arg.var i)) fun p =>
  Expr.load i8 (Arg.var p.fst) fun b =>
  Expr.let_ (op2 (.xor i8) (Arg.var b) (Arg.imm 0x5A#8)) fun b' =>
  Expr.store (Arg.var (t := i8) b'.fst) (Arg.var p.fst) <|
  Expr.ret (Arg.var b'.fst, ())

set_option framecalc.bytesWord true in
private theorem d5_bytesword_u8_get_set_test (Γ : Env) (X : XPost)
    (buf i : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i.toNat < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) :
    let v := (bs.getD i.toNat 0).toBitVec ^^^ 0x5A#8
    Func.wp Γ byteSetProg (buf, i, ()) m
      (fun r m' => r.1 = v ∧ (bytes buf (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m') X := by
  dsimp only
  unfold Func.wp byteSetProg
  sym =>
    fsteps
    ftactic =>
      refine ⟨rfl, ?_⟩
      rename_i _m' pk hpk _hlen hm'
      rw [hpk] at hm'
      exact hm'

/-! ## 5b. V2.7 Regression Tests: Dead-`Cont` Pruning, `SetLens.set` Bridge, Tuple Join, `foldPk` -/

local macro "assert_no_cont_in_lctx" : tactic =>
  `(tactic| fail_if_success (have _ : Cont _ := by assumption))

c0_decl! v27Mod "
u64 v27_nested_join(u64 a, u64 b) {
  u64 x = 0ULL;
  if (a < b) {
    x = a + 1ULL;
  } else {
    x = b + 2ULL;
  }
  u64 y = 0ULL;
  if (x < 10ULL) {
    y = x + 3ULL;
  } else {
    y = x + 4ULL;
  }
  return y;
}

u64 v27_tup_join(u64 a, u64 b) {
  u64 x = a;
  u64 y = b;
  if (a < b) {
    x = a + 1ULL;
    y = b + 2ULL;
  } else {
    x = a + 3ULL;
    y = b + 4ULL;
  }
  return x + y;
}

u64 v27_mid_wp_store(u64 *p, u64 x) {
  p[0] = x;
  u64 v = p[0];
  u64 r = 0ULL;
  if (v == 0ULL) {
    r = 1ULL;
  } else {
    r = v + 1ULL;
  }
  return r;
}
"

-- 1) Dead `Cont` + guard-hyp pruning after `fsteps` (both `wp_unroll_group` and `fjoin_same`)
private theorem v27_prune_dead_cont_fsteps_test (Γ : Env) (X : XPost) (a b : BitVec 64)
    (Q : Post [i64]) (m : Mem 64) (ha : a.toNat < 2 ^ 60) (hb : b.toNat < 2 ^ 60)
    (hQ : Q ((let x := if a < b then a + 1#64 else b + 2#64
              if x < 10#64 then x + 3#64 else x + 4#64), ()) m) :
    Func.wp Γ v27_nested_join_body (a, b, ()) m Q X := by
  unfold Func.wp v27_nested_join_body
  sym =>
    fsteps
    all_goals ftactic => assert_no_cont_in_lctx
    all_goals tactic =>
      dsimp only at hQ
      split at hQ <;> simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at * <;>
        split at hQ <;> grind

-- Escape-hatch check: with `framecalc.pruneDeadConts false`, dead `Cont` remains in context.
set_option framecalc.pruneDeadConts false in
private theorem v27_prune_dead_cont_opt_off_test (Γ : Env) (X : XPost) (a b : BitVec 64)
    (Q : Post [i64]) (m : Mem 64) (ha : a.toNat < 2 ^ 60) (hb : b.toNat < 2 ^ 60)
    (hQ : Q ((let x := if a < b then a + 1#64 else b + 2#64
              if x < 10#64 then x + 3#64 else x + 4#64), ()) m) :
    Func.wp Γ v27_nested_join_body (a, b, ()) m Q X := by
  unfold Func.wp v27_nested_join_body
  sym =>
    fsteps
    all_goals ftactic =>
      have _ : Cont [i64] := by assumption
    all_goals tactic =>
      dsimp only at hQ
      split at hQ <;> simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at * <;>
        split at hQ <;> grind

private theorem v27_prune_dead_cont_fjoin_same_test (Γ : Env) (X : XPost) (a b : BitVec 64)
    (Q : Post [i64]) (m : Mem 64)
    (hQ : Q ((let x := if a < b then a + 1#64 else b + 2#64
              if x < 10#64 then x + 3#64 else x + 4#64), ()) m) :
    Func.wp Γ v27_nested_join_body (a, b, ()) m Q X := by
  unfold Func.wp v27_nested_join_body
  sym =>
    fsteps_nogrp
    fjoin_same (fun x : BitVec 64 => x = if a < b then a + 1#64 else b + 2#64)
    · fsteps
      all_goals ftactic => assert_no_cont_in_lctx
      all_goals tactic =>
        subst_vars
        simp only [BitVec.lt_def] at hQ ⊢
        split at hQ <;> grind
    · fsteps
      all_goals ftactic => assert_no_cont_in_lctx
      all_goals tactic =>
        simp only [BitVec.lt_def] at *
        grind

-- 2) `wnf_omega` skips dead `Cont` / `wp` / spatial hyps without emitting `_proof_N` bloat
private theorem v27_wnf_omega_ignores_cont_and_spatial_test
    (Γ : Env) (Q : Post [i64]) (X : XPost) (J : Cont [i64])
    (_hJ : ∀ xs m, wp Γ Q X (Expr.ret (Arg.imm 0#64, ())) m → J xs m)
    (p : BitVec 64) (xs : List (BitVec 64)) (m : Mem 64) (_hm : array64 p xs m)
    (i n : BitVec 64) (hi : i.toNat < n.toNat) (hn : n.toNat < 2 ^ 60) :
    (i + 1#64).toNat = i.toNat + 1 := by
  wnf_omega

-- 3) Non-`fn`-wrapper struct `SetLens` compatibility: `unfocus_slice` emits direct `S.set`
--    (no `SetLens.set` / `id` wrapper), and `framecalc` bridges `SetLens.set` ↔ `S.set`
private inductive MultiTag | f0 | f1 deriving DecidableEq
private structure MultiState where
  f0 : List (BitVec 64)
  f1 : List (BitVec 32)
private def MultiState.get (s : MultiState) :
    (t : MultiTag) → (match t with | .f0 => List (BitVec 64) | .f1 => List (BitVec 32))
  | .f0 => s.f0 | .f1 => s.f1
private def MultiState.set (s : MultiState) :
    (t : MultiTag) → (match t with | .f0 => List (BitVec 64) | .f1 => List (BitVec 32)) → MultiState
  | .f0, v => { s with f0 := v } | .f1, v => { s with f1 := v }
private def multiSetLens (p0 p1 : BitVec 64) : SetLens MultiTag MultiState where
  tags := [.f0, .f1]
  nodup := by decide
  Val | .f0 => List (BitVec 64) | .f1 => List (BitVec 32)
  get := MultiState.get
  set := MultiState.set
  pred | .f0, v => array64 p0 v | .f1, v => array (t := i32) p1 v
  get_set_self := fun s t v => by cases t <;> rfl
  get_set_ne := fun s t1 t2 v hne => by cases t1 <;> cases t2 <;> first | exact absurd rfl hne | rfl

private theorem v27_setlens_nonwrapper_unfocus_compat_test
    (p0 p1 : BitVec 64) (s : MultiState) (v0' : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hswap : array64 p0 s.f0 = array64 p0 v0')
    (hm : (Ws.At (multiSetLens p0 p1).toStateLens s ⋆ R) m) :
    (Ws.At (multiSetLens p0 p1).toStateLens (s.set .f0 v0') ⋆ R) m := by
  focus_slice .f0 at hm
  dsimp only [MultiState.get] at hm
  rw [hswap] at hm
  unfocus_slice at hm
  -- `unfocus_slice` emits `s.set .f0 v0'` directly (no `SetLens.set` / `id` wrapper)
  exact hm

private theorem v27_framecalc_setlens_set_bridge_test
    (p0 p1 : BitVec 64) (s : MultiState) (v0' : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Ws.At (multiSetLens p0 p1).toStateLens ((multiSetLens p0 p1).set s .f0 v0') ⋆ R) m) :
    (Ws.At (multiSetLens p0 p1).toStateLens (s.set .f0 v0') ⋆ R) m := by
  framecalc using hm

-- 4) Multi-return tuple join (`fjoin` on typed `(x', y', ())` + `fjump` on `(J, ()).fst`)
private theorem v27_multi_return_tuple_fjoin_test (Γ : Env) (X : XPost) (a b : BitVec 64)
    (Q : Post [i64]) (m : Mem 64)
    (hQ : Q ((if a < b then (a + 1#64) + (b + 2#64) else (a + 3#64) + (b + 4#64)), ()) m) :
    Func.wp Γ v27_tup_join_body (a, b, ()) m Q X := by
  unfold Func.wp v27_tup_join_body
  sym =>
    fsteps_nogrp
    fjoin (fun ((x', y', ()) : Tup Val [i64, i64]) m' =>
      m' = m ∧
      x' = (if a < b then a + 1#64 else a + 3#64) ∧
      y' = (if a < b then b + 2#64 else b + 4#64))
    · fsteps
      all_goals ftactic => assert_no_cont_in_lctx
      tactic =>
        subst_vars
        simp only [BitVec.lt_def] at hQ ⊢
        split at hQ <;> grind
    · fsteps
      all_goals ftactic => assert_no_cont_in_lctx
      all_goals tactic =>
        simp only [BitVec.lt_def] at *
        grind

private theorem v27_fjump_packed_cont_fst_test (Γ : Env) (X : XPost) (a b : BitVec 64)
    (Q : Post [i64]) (m : Mem 64)
    (hQ : Q ((if a < b then (a + 1#64) + (b + 2#64) else (a + 3#64) + (b + 4#64)), ()) m) :
    Func.wp Γ v27_tup_join_body (a, b, ()) m Q X := by
  unfold Func.wp v27_tup_join_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine LeanQbe.T.wp_join_group
        (fun ((x', y', ()) : Tup Val [i64, i64]) m' =>
          m' = m ∧
          x' = (if a < b then a + 1#64 else a + 3#64) ∧
          y' = (if a < b then b + 2#64 else b + 4#64)) ?_ ?_
      · rintro _ ⟨x', y', ⟨⟩⟩ m' ⟨rfl, rfl, rfl⟩
        rw [Blocks.get_here]
        sym =>
          fsteps
          tactic =>
            simp only [BitVec.lt_def] at hQ ⊢
            split at hQ <;> grind
      · intro J hJ
        have hJp : ∀ xs m',
            (m' = m ∧ xs.1 = (if a < b then a + 1#64 else a + 3#64) ∧
              xs.2.1 = (if a < b then b + 2#64 else b + 4#64)) → (J, ()).fst xs m' := hJ
        clear hJ
        sym =>
          fsteps_nogrp
          · fjump
            tactic =>
              simp only [BitVec.lt_def] at *
              grind
          · fjump
            tactic =>
              simp only [BitVec.lt_def] at *
              grind

-- 5) Mid-function `wp` exit `foldPk` safeguard: `pk_h` stays clearable on `fsteps_nogrp`
private theorem v27_mid_wp_foldpk_safeguard_test (Γ : Env) (X : XPost)
    (p x : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hxs : 0 < xs.length) (hm : (array64 p xs ⋆ R) m) :
    Func.wp Γ v27_mid_wp_store_body (p, x, ()) m
      (fun r m' => (r.1 = if x = 0#64 then 1#64 else x + 1#64) ∧
        (array64 p (xs.set 0 x) ⋆ R) m') X := by
  unfold Func.wp v27_mid_wp_store_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk hpk hlen hm1
      -- `fsteps_nogrp` exited at mid-function `wp ... (.group ...)`, so `hpk` was NOT folded into
      -- dependent `GetElem` proofs and can be cleanly substituted & cleared:
      have hpk' : pk = xs.set 0 x := hpk
      subst hpk'
      clear hpk
    fsteps
    all_goals ftactic =>
      refine ⟨?_, by fperm⟩
      simp only [List.getElem_set_self] at *
      grind

/-! ## 5c. V2.8 Regression Test: Single-Wrapped `OfNat.ofNat` on Immediate Shifts -/

private def v28ShiftBranchProg : Func [i64, i64] [i64] := fun _V _L (rem, d, ()) =>
  Expr.let_ (op2 (.lshr i64) (Arg.var rem) (Arg.imm 63#64)) fun hi =>
  Expr.let_ (op2 (.shl i64) (Arg.var rem) (Arg.imm 1#64)) fun sh =>
  Expr.let_ (op2 (.cmp .eq i64 .bool) (Arg.var hi.fst) (Arg.imm 0#64)) fun isZ =>
  Expr.jnz (Arg.var isZ.fst)
    (Expr.ret (Arg.var sh.fst, ()))
    (Expr.let_ (op2 (.sub i64) (Arg.var sh.fst) (Arg.var d)) fun sub =>
     Expr.ret (Arg.var sub.fst, ()))

private theorem v28_shift_imm_single_ofnat_test (Γ : Env) (X : XPost)
    (rem d : BitVec 64) (Q : Post [i64]) (m : Mem 64)
    (hQ : Q (if rem >>> 63 = 0#64 then rem <<< 1 else (rem <<< 1) - d, ()) m) :
    Func.wp Γ v28ShiftBranchProg (rem, d, ()) m Q X := by
  unfold Func.wp v28ShiftBranchProg
  sym =>
    fsteps
    all_goals ftactic =>
      run_tac Lean.Elab.Tactic.withMainContext do
        let noDoubleOfNat (e : Lean.Expr) : Bool :=
          (e.find? fun s => s.isAppOfArity ``OfNat.ofNat 3 &&
            (s.getArg! 1).consumeMData.isAppOfArity ``OfNat.ofNat 3).isNone
        let some dHc := (← Lean.MonadLCtx.getLCtx).findFromUserName? `hc
          | throwError "V2.8 regression: expected `hc` branch hypothesis"
        unless noDoubleOfNat dHc.type && noDoubleOfNat (← Lean.Elab.Tactic.getMainTarget) do
          throwError "V2.8 regression: double-wrapped `OfNat.ofNat` in shift branch"
      simp only [hc, ↓reduceIte] at hQ
      exact hQ

/-! ## 5d. V2.8 Regression Tests: Forward `lctx` Order & Branching-`Exists` Safe `wnf_omega` -/

private structure V28DummyObj where
  addr : BitVec 64
  rc : BitVec 32

private theorem v28_wnf_omega_branching_exists_forward_order_test
    (n v arr : BitVec 64) (stRem st1Rem allocB maxCap : Nat) (objs : List V28DummyObj)
    (Pclosed : Prop) (_hfree : Pclosed ∨ allocB ≤ stRem)
    (_ha0 : arr ≠ 0#64) (_ha8 : arr.toNat % 8 = 0)
    (_hrem1 : st1Rem ≤ stRem) (_hrem2 : stRem - allocB ≤ st1Rem)
    (_hcap : (n >>> (1 : Nat)).toNat ≤ maxCap)
    (h1 : ¬ (1 : BitVec 64).toNat < (n >>> (1 : BitVec 64)).toNat)
    (h2 : (n >>> (1 : BitVec 64)) ≠ 0#64)
    (_h0pre : (n >>> (1 : Nat)).toNat = 0 ∧ v ≠ 0#64 ∧ v &&& 1#64 = 0#64 →
      ∃ o : V28DummyObj, o ∈ objs ∧ o.addr = v ∧ (o.rc = 1#32 → Pclosed))
    (_hgtpre : 1 < (n >>> (1 : Nat)).toNat ∧ v ≠ 0#64 ∧ v &&& 1#64 = 0#64 →
      ∃ o : V28DummyObj, o ∈ objs ∧ o.addr = v ∧
        (o.rc ≠ 0#32 ∧ 2147483647 - o.rc.toNat < (n >>> (1 : Nat)).toNat - 1 → Pclosed)) :
    (n >>> (1 : BitVec 64)).toNat = 1 := by
  let cntBv : BitVec 64 := n >>> (1 : Nat)
  let cnt : Nat := cntBv.toNat
  have _hpos : 1 ≤ cnt := Nat.pos_of_ne_zero (fun h0 => h2 (BitVec.eq_of_toNat_eq h0))
  have _ : cnt = cnt := rfl
  wnf_omega

private theorem v28_wnf_omega_branching_exists_completeness_test
    (a : Nat) (ha : 0 < a) (heven : 0 < a → ∃ k : Nat, a = 2 * k + 1) :
    a % 2 = 1 := by
  wnf_omega

/-! ## 6. `#assert_std3` Kernel Purity Audit -/

#assert_std3 LeanQbe.T.FC.sepPick_eq_of_perm
#assert_std3 LeanQbe.T.FC.sepTreePick_eq_of_perm
#assert_std3 LeanQbe.T.FC.sepExpr_to_treePick
#assert_std3 LeanQbe.T.FC.sepExpr_eq_of_perm
#assert_std3 LeanQbe.T.FC.pred_cast

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``d1_sepPick_refl_test, ``d1_sep_perm_forms_test, ``d1_fperm_ctx_and_term_test,
  ``d1b_kernel_height_and_let_guard_test, ``d1b_let_bundle_and_explicit_unfold_test,
  ``d1b_partial_frame_and_contains_test, ``d1b_sep_frame_mono_test,
  ``d2_in_grind_jnz_prune_test, ``d2_compact_steps_on_test, ``d2_compact_steps_off_test,
  ``d3_statelens_autofocus_fcall_test, ``d3_loop_ws_perm_test, ``d4_anchors_check,
  ``t2_struct_lens_autofocus_test, ``t2_floop_inv_autoframe_multiarray_test,
  ``t2_floop_inv_ws_slice_autofocus_frame_test,
  ``d5_bytesword_be_bswap_rotr_test, ``d5_bytesword_slice_and_wordsToBytes_test,
  ``d5_bytesword_u8_get_set_test,
  ``v27_prune_dead_cont_fsteps_test, ``v27_prune_dead_cont_opt_off_test,
  ``v27_prune_dead_cont_fjoin_same_test,
  ``v27_wnf_omega_ignores_cont_and_spatial_test,
  ``v27_setlens_nonwrapper_unfocus_compat_test, ``v27_framecalc_setlens_set_bridge_test,
  ``v27_multi_return_tuple_fjoin_test, ``v27_fjump_packed_cont_fst_test,
  ``v27_mid_wp_foldpk_safeguard_test,
  ``v28_shift_imm_single_ofnat_test,
  ``v28_wnf_omega_branching_exists_forward_order_test,
  ``v28_wnf_omega_branching_exists_completeness_test
]

end LeanQbeTest.T.FrameCalc.V2EngineUpgradeTest
