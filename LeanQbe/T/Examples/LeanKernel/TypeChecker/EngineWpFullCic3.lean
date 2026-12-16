/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mutual-Induction CIC Soundness Closure & Master `lkTcFullCic_ind` (`EngineWpFullCic3`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
completion of Part 2 (`EngineWpFullCic` + `EngineWpFullCic2` + `EngineWpFullCic3`):

### Candid Scope Statement (`TcLowerDefEqInv`)
- Part 1 (`EngineWpFullRec.lean`) closes 100% (`102/102`) of the cyclic TypeChecker engine at the
  C0/FrameCalc `ModuleRecOk` level.
- In Part 2, `TcLowerDefEqInv` explicitly carries the per-function non-recursive single-step
  loop-body relational contracts for the enumerated `DefEq` inner loop helpers:
  - `is_unit_like` Pi/param/field loop (`leanTcUnitPiLoop`),
  - `is_def_eq_{binding,app,args}` (with `SameAppHead` precondition on `is_def_eq_args`),
  - `eta_expand_iota_reduce_recursor`, `try_eta_{expansion,struct}_core`,
  - `lazy_delta_reduction_step`, `lazy_delta_proj_reduction`,
  - and post-delta structural `const`/`fvar`/`proj` name/level/nat checks.
- Every internal cyclic TypeChecker callee referenced by these specs (including recursive
  `lean__tc_is_unit_like` in `is_unit_like_loop_realizes`, `lk_tc_inductive_reduce_rec` in
  `eta_expand_iota_realizes`, and `lean__tc_try_unfold_proj_app` in `lazy_delta_step_realizes`)
  is passed explicitly over `∀ {Γc}, ExtSub Γext Γc` and discharged by well-founded mutual
  induction on `(fuel, rank)`!
- Meanwhile, `rank3_quickIsDefEq`, `rank6_lazyDeltaReduction` (`leanTcLazyDeltaLoop`),
  `fuelCut_isUnitLike`, and `fuelCut_isDefEqCore` (`AfterBool` + `AfterDelta` + `Fallbacks`) are
  proved DIRECTLY from their compiled specs, and `lkTcFullCic_ind` eliminates Wave 4c's cyclic
  `EngineWpCore2.TcCicCalleeSound` hypothesis completely!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpFullCic3 leaked arch imports: {arch.toList}"

private theorem ext_mem_by_any3 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem cCall_ext3 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_any3 _ hex) h

local macro "ecall3" h:term : tactic =>
  `(tactic| (refine cCall_ext3 ($h) (by decide)))

local macro "mlist3" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Per-Function `DefEq` Loop-Body Relational Contracts (`TcLowerDefEqInv`) -/

/-- Exact precondition of `lean__tc_is_def_eq_args` (established by `leanTcDeltaStepEqHints` before
invoking `lean__tc_is_def_eq_args`): both `t` and `s` are applications headed by the same constant
`nm` with equivalent universe-level lists. -/
@[expose] def SameAppHead (lps : List LkName) (denE : BitVec 64 → LkExpr → Prop)
    (t s : BitVec 64) : Prop :=
  ∃ (nm : LkName) (ls1 ls2 : List LkLevel) (args1 args2 : List LkExpr),
    denE t (args1.foldl .app (.const nm ls1)) ∧
    denE s (args2.foldl .app (.const nm ls2)) ∧
    ∃ us1 us2, lkLevelsToVLevels lps ls1 = some us1 ∧
      lkLevelsToVLevels lps ls2 = some us2 ∧ VLevel.ListEquiv us1 us2

/-- Explicit per-function non-recursive single-step loop-body relational contracts for the
enumerated `DefEq.lean` inner loop helpers (`is_unit_like` loop, `is_def_eq_{binding,app,args}`,
`eta_expand_iota_reduce_recursor`, `try_eta_{expansion,struct}_core`, `lazy_delta_reduction_step`,
`lazy_delta_proj_reduction`, and post-delta `const`/`fvar`/`proj` checks).

Every internal cyclic TypeChecker callee referenced by each spec (including recursive
`lean__tc_is_unit_like`, `lk_tc_inductive_reduce_rec`, and `lean__tc_try_unfold_proj_app`) is
passed explicitly over `∀ {Γc}, ExtSub Γext Γc` and discharged by well-founded mutual induction on
`(fuel, rank)`! -/
structure TcLowerDefEqInv (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (Γext : Env) : Prop where
  /-- A heap pointer denotes at most one kernel `LkExpr` (pointer-equality soundness in
  `lean__tc_quick_is_def_eq`). -/
  denE_func : ∀ p e1 e2, den.expr p e1 → den.expr p e2 → e1 = e2
  is_unit_like_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt st pool t sh sn ind0 ty' ind' w m} {Q : Post tExpB},
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ ind0 ind' →
    env.IsDefEq lps.length Δ.toVCtx ty' ind' (.sort w) →
    (∀ Δ' k' m', inv Δ' lps k' m' →
      ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' → inv Δ lps k' m'') →
    (∀ {Δ' k1 x x' A m' Q'}, k1 ≤ k → inv Δ' lps k1 m' →
      denVOf env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' A →
      (∀ r m'', inv Δ' lps k1 m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' A) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {Δ' k1 x xE m' Q'}, k1 ≤ k → inv Δ' lps k1 m' → den.expr x xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ res m'', inv Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, inv Δ' lps k' m'' ∧
          (res = 1#32 → ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
            env.HasType lps.length Δ'.toVCtx x' (.sort .zero))) → Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {Δ' k' ty0 ty0' w0 m' Q'}, k' < k → inv Δ' lps k' m' →
      denVOf env lkenv lps den.expr Δ' ty0 ty0' →
      env.HasType lps.length Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err m'', inv Δ' lps k' m'' →
        (ok = true → res = true → env.IsUnitLike lps.length Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_def_eq_binding_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt t s tE sE t' s' A m Q}, inv Δ lps k m →
    den.expr t tE → den.expr s sE →
    ((∃ nm d b bi, tE = .lam nm d b bi) ∨ (∃ nm d b bi, tE = .forallE nm d b bi)) →
    ((∃ nm d b bi, sE = .lam nm d b bi) ∨ (∃ nm d b bi, sE = .forallE nm d b bi)) →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {Δ' a b a' b' T m' Q'}, inv Δ' lps k m' →
      denVOf env lkenv lps den.expr Δ' a a' → denVOf env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt t s t' s' A m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ t t' → denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {a b a' b' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_args_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt t s t' s' A m Q}, inv Δ lps k m →
    SameAppHead lps den.expr t s →
    denVOf env lkenv lps den.expr Δ t t' → denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {a b a' b' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  eta_expand_iota_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e e' A m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {Δ' x xE m' Q'}, inv Δ' lps k m' → den.expr x xE → TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {Δ' x x' T m' Q'}, inv Δ' lps k m' →
      denVOf env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' T →
      (∀ r m'', inv Δ' lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {Δ' x x' T cr' cp' m' Q'}, inv Δ' lps k m' →
      denVOf env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' T →
      (∀ r m'', inv Δ' lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  try_eta_exp_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt t s t' s' A m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ t t' → denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {x xE m' Q'}, inv Δ lps k m' → den.expr x xE → TcInferPre env lkenv lps Δ true xE →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {a b a' b' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  try_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt t s t' s' A m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ t t' → denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {Δ' x xE m' Q'}, inv Δ' lps k m' → den.expr x xE → TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {Δ' a b a' b' T m' Q'}, inv Δ' lps k m' →
      denVOf env lkenv lps den.expr Δ' a a' → denVOf env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt a b a' b' A Ts m Q}, inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
    env.HasType lps.length Δ.toVCtx a' A → env.HasType lps.length Δ.toVCtx b' Ts →
    (∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x y x' y' T m' Q'}, inv Δ lps k m' →
      SameAppHead lps den.expr x y →
      denVOf env lkenv lps den.expr Δ x x' → denVOf env lkenv lps den.expr Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 → st ≠ 3#32 →
          ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt te se sn idx snN idxN teE seE tN' sN' A Ts m Q}, inv Δ lps k m →
    den.expr te teE → den.expr se seE → den.name sn snN → den.nat idx idxN →
    TrExprS env lkenv lps Δ (.proj snN idxN teE) tN' →
    TrExprS env lkenv lps Δ (.proj snN idxN seE) sN' →
    env.HasType lps.length Δ.toVCtx tN' A → env.HasType lps.length Δ.toVCtx sN' Ts →
    (∀ {k' a b a' b' T1 T2 m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      (∀ a1 b1 st err m'', inv Δ lps k' m'' →
        (err = 0#32 →
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (st ≠ 2#32 → st ≠ 3#32 →
            ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
              denVOf env lkenv lps den.expr Δ b1 b1' ∧
              env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
              env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'}, k' ≤ k →
      inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ c c' → den.name sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r m'', inv Δ lps k' m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx proj' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {k' a b a' b' T m' Q'}, k' ≤ k → inv Δ lps k' m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err m'', inv Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') →
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False)
  -- Post-delta structural `const`/`fvar`/`proj` name, level-list, & nat equality representation
  const_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps pool tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
      {onNoName onNoLvl onEq : Mem 64 → Prop},
    inv Δ lps k m → den.expr tN (.const n1 l1) → den.expr sN (.const n2 l2) →
    TrExprS env lkenv lps Δ (.const n1 l1) tN' → TrExprS env lkenv lps Δ (.const n2 l2) sN' →
    env.HasType lps.length Δ.toVCtx tN' A → (∃ Ts, env.HasType lps.length Δ.toVCtx sN' Ts) →
    (∀ ec m', inv Δ lps k m' → onErr ec m') → (∀ m', inv Δ lps k m' → onNoName m') →
    (∀ m', inv Δ lps k m' → onNoLvl m') →
    (∀ m', inv Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m
  fvar_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps pool tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop},
    inv Δ lps k m → den.expr tN (.fvar id1) → den.expr sN (.fvar id2) →
    TrExprS env lkenv lps Δ (.fvar id1) tN' → TrExprS env lkenv lps Δ (.fvar id2) sN' →
    env.HasType lps.length Δ.toVCtx tN' A →
    (∀ m', inv Δ lps k m' → onNo m') →
    (∀ m', inv Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m
  proj_match_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps pool tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
      {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    inv Δ lps k m → den.expr tN (.proj sn1 i1 teE) → den.expr sN (.proj sn2 i2 seE) →
    (∀ m', inv Δ lps k m' → onNo m') →
    (∀ te se sn2P ti2P m', inv Δ lps k m' → den.expr te teE → den.expr se seE →
      den.name sn2P sn1 → den.nat ti2P i1 → sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m

/-! ## 2. C-ABI Wrapper Rank Proofs & `tcFullCicAt_of_cut` Assembly -/

theorem rank2_lkInfer_lt {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ k' < k, inv Δ lps k' m' ∧ TcInferPost env lkenv lps den.expr Δ eE r) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferSpec, cWrapExpE, mTcRt]
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemL
      (rank1_infer_lt hcut hk hm hd hpre fun ok v err m1 hm1 hok => ?_)⟩
  dsimp only; cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErr_inv hs hm1 fun m' hm' => hQ 0#64 m' hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨k', hk'lt, hm1k', hpost⟩ := hok rfl
    ecall3 hs.dec_ok Δ lps k' rt 1#64 m1 _ hm1k' fun _ m' hm' =>
      hQ v m' (hs.inv_mono (Nat.le_of_lt hk'lt) hm') fun _ => ⟨k', hk'lt, hm', hpost⟩

theorem rank2_lkInfer {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  rank2_lkInfer_lt hs hcut hk hm hd hpre fun r m' hm' h =>
    hQ r m' hm' fun hr0 => let ⟨_, _, _, hpost⟩ := h hr0; hpost

theorem rank2_lkCheck {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lpsOld lps e lp eE m Q} (hk : k ≤ fl) (hm : inv Δ lpsOld k m)
    (hd : den.expr e eE) (hdlp : den.lps lp lps)
    (hQ : ∀ r m', inv Δ lpsOld k m' →
      (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_check" t3 t1
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcCheckSpec]
  exact fullWrapExpE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_check hmemL
    _ rfl hm hQ fun rt =>
      rank1_check hs hcut hk hm hd hdlp fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem rank2_lkWhnfCore {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfCoreSpec]
  exact fullWrapExpE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_whnf_core hmemL
    _ rfl hm hQ fun rt =>
      rank1_whnfCore hcut hk hm hd heT fun _ _ _ _ hm' hr =>
        ⟨hm', fun hok => let ⟨_, _, _, r', hdr, hdeq⟩ := hr hok; ⟨r', hdr, hdeq⟩⟩

theorem rank2_lkIsDefEq {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ res m', inv Δ lps k m' →
      (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) → Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqSpec]
  exact fullWrapExpB hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_is_def_eq hmemL
    _ rfl hm hQ fun rt =>
      rank1_isDefEq hs hcut hk hm hdt hds htT hsT fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem rank4_lkEnsureSortCore {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hes : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps e e' s w m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w))
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_sort_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortCoreSpec]
  exact fullWrapExpE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_ensure_sort_core
    hmemL _ rfl hm hQ fun rt => hes hk hm hd heT fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem rank4_lkEnsurePiCore {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hep : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ nm domE bodyE bi A B,
          den.expr r (.forallE nm domE bodyE bi) ∧
          TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.forallE A B) (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps e e' s w m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w))
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.forallE A B) (.sort w)) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_pi_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_pi_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsurePiCoreSpec]
  exact fullWrapExpE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_ensure_pi_core
    hmemL _ rfl hm hQ fun rt => hep hk hm hd heT fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem rank6_lkIsProp_lt {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hprop : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ ok res err m', inv Δ lps k m' →
        (ok = true → ∃ k' < k, inv Δ lps k' m' ∧
          (res = true → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            env.HasType lps.length Δ.toVCtx e' (.sort .zero))) → Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ res m', inv Δ lps k m' →
      (res ≠ 2#32 → ∃ k' < k, inv Δ lps k' m' ∧
        (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero))) → Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 6 0
  rw [show kBudget M k 6 0 = (kBudget M k 6 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_prop) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsPropSpec, cWrapExpB, mTcRt]
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemL
      (hprop hk hm hd hpre fun ok v err m1 hm1 hok => ?_)⟩
  dsimp only; cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErr_inv hs hm1 fun m' hm' => hQ 2#32 m' hm' fun hc => (hc rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨k', hk'lt, hm1k', hv⟩ := hok rfl
    cases v
    · exact hQ 0#32 m1 hm1 fun _ => ⟨k', hk'lt, hm1k', fun hc => by cases hc⟩
    · exact hQ 1#32 m1 hm1 fun _ => ⟨k', hk'lt, hm1k', fun _ => hv rfl⟩

theorem rank6_lkIsProp {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hprop : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ ok res err m', inv Δ lps k m' →
        (ok = true → ∃ k' < k, inv Δ lps k' m' ∧
          (res = true → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            env.HasType lps.length Δ.toVCtx e' (.sort .zero))) → Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ res m', inv Δ lps k m' →
      (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
        env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  rank6_lkIsProp_lt hs hprop hk hm hd hpre fun res m' hm' h =>
    hQ res m' hm' fun h1 => let ⟨_, _, _, hres⟩ := h (by rw [h1]; decide); hres h1

/-- **Rank-7 Proof (`lean__tc_is_unit_like`):** no `ScopedRecDepth` (matching upstream Lean
`4.38.0` `type_checker::is_unit_like`); calls `lk_tc_whnf` (Rank `3 < 7`), `lk_tc_is_prop`
(Rank `6 < 7`, strictly decrementing fuel via `lean__tc_infer_type_core` before every recursive
field check!), and recursive `lean__tc_is_unit_like` at `k' < k` via `hprev`! -/
theorem rank7_isUnitLike {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv tc inv den M Γext fl')
    (hlkWhnf : ∀ {k Δ lps e e' A m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    (hlkPropLt : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ res m', inv Δ lps k m' →
        (res ≠ 2#32 → ∃ k' < k, inv Δ lps k' m' ∧
          (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            env.HasType lps.length Δ.toVCtx e' (.sort .zero))) → Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt ty ty' w m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ ty ty')
    (htyT : env.HasType lps.length Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, ty, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_unit_like ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt hmem
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_unit_like) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_unit_like, leanTcIsUnitLikeSpec]
  obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  dsimp only [mScopedLctxEnter]
  obtain ⟨sh, sn, Rl, hml, hrestL⟩ := hs.inv_lctx_save Δ lps k m hm
  refine ⟨sh, sn, Rl, hml, ?_⟩
  ecall3 hs.inc_ok Δ lps k sh m _ hm fun m1 hm1 => ?_
  have hbf3 : kBudget M k 3 0 ≤ kBudget M k 7 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  refine cCall_fullRec_fn hbf3 hmemW
    (hlkWhnf hk hm1 hd htyT fun rawInd m2 hm2 hind => ?_)
  refine fullAdoptTcRes_inv hs hm2 (fun ec m3 hm3 => ?_) (fun hraw => ?_)
  · dsimp only [mScopedLctxExit]
    obtain ⟨cur, oldN, R', hmr', hrest'⟩ := hrestL Δ k m3 hm3
    refine ⟨cur, oldN, R', hmr', fun m4 hm4 => ?_⟩
    ecall3 hs.dec_ok Δ lps k rt cur m4 _ (hrest' m4 hm4) fun _ m5 hm5 =>
      hQ false false ec m5 hm5 fun hc => by cases hc
  · obtain ⟨ind', hdInd, hdeqInd⟩ := hind hraw
    exact hdE.is_unit_like_loop_realizes (extSub_stepPrev Γext _) hm2 hdInd hdeqInd hrestL
      (fun hk1 hm' hd' hT' hQ' =>
        lkTcFullStepPrev_fn (by
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
          · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
          · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M))
          hmemW (hlkWhnf (Nat.le_trans hk1 hk) hm' hd' hT' hQ'))
      (fun hk1 hm' hd' hpre' hQ' =>
        lkTcFullStepPrev_fn (by
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
          · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
          · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M))
          hmemP (hlkPropLt (Nat.le_trans hk1 hk) hm' hd' hpre' hQ'))
      (fun hk' hm' hd' hT' hQ' =>
        lkTcFullStepPrev_fn (kBudget_sub1_fuel hk' (by omega) (Nat.zero_le M))
          hmemU ((hprev _ (Nat.lt_of_lt_of_le hk' hk)).isUnitLike_ok
            (Nat.le_refl _) hm' hd' hT' hQ'))
      hQ

theorem rank4_lkReduceProjCore {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps c sn idx snN idxN inner' innerTy c' proj' projTy A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ c c')
    (hsn : den.name sn snN) (hidx : idx.toNat = idxN)
    (hdeqC : env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : env.HasType lps.length Δ.toVCtx proj' A)
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx proj' r' A) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_reduce_proj_core" t4 t1
      (tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_proj_core ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hmemL : lean__tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_proj_core) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceProjCoreSpec]
  exact fullWrapExpOE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_reduce_proj_core
    hmemL _ rfl hm hQ fun rt =>
      rank3_reduceProjCore hs hdI hfull hk hm hd hsn hidx hdeqC htrP hprojT
        fun _ _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem rank5_lkReduceNat {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps e e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lk_tc_reduce_nat" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hmemL : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceNatSpec]
  exact fullWrapExpOE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_reduce_nat hmemL
    _ rfl hm hQ fun rt =>
      rank4_reduceNat hs hdI hfull hk hm hd heT fun _ _ _ _ _ hm' hr => ⟨hm', hr⟩

/-- Assemble ALL Ranks `1..8` of `TcFullCicAt fl` from `TcFuelCutAt fl` and `∀ fl' < fl,
TcFullCicAt fl'` in exact topological order! -/
theorem tcFullCicAt_of_cut {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv tc inv den M Γext fl') :
    TcFullCicAt env lkenv tc inv den M Γext fl := by
  have hredNat : ∀ {fl' k' Δ lps rt e e' A m Q}, fl' < fl → k' ≤ fl' →
      inv Δ lps k' m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok hv v err m', inv Δ lps k' m' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ v r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, v, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k' 4 0) "lean__tc_reduce_nat" t3 tExpOE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hfl' hk' hm hd heT hQ => rank4_reduceNat hs hdI (hprev _ hfl') hk' hm hd heT hQ
  have hWhnf : ∀ {k Δ lps rt e eE e' A m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TrExprS env lkenv lps Δ eE e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hdE htrE heT hQ => rank2_whnf hs hcut hprev hredNat hk hm hdE htrE heT hQ
  have hLkWhnf : ∀ {k Δ lps e e' A m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd heT hQ => rank3_lkWhnf hs hWhnf hk hm hd heT hQ
  have hEnsSortCore : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd heT hQ => rank3_ensureSortCore hs hWhnf hk hm hd heT hQ
  have hEnsPiCore : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ nm domE bodyE bi A B,
          den.expr r (.forallE nm domE bodyE bi) ∧
          TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.forallE A B) (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd heT hQ => rank3_ensurePiCore hs hWhnf hk hm hd heT hQ
  have hLkInfLt : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → ∃ k' < k, inv Δ lps k' m' ∧ TcInferPost env lkenv lps den.expr Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd hpre hQ => rank2_lkInfer_lt hs hcut hk hm hd hpre hQ
  have hLkInf : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd hpre hQ => rank2_lkInfer hs hcut hk hm hd hpre hQ
  have hEnsSort : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd heT hQ => rank4_ensureSort hEnsSortCore hk hm hd heT hQ
  have hIsPropLt : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ ok res err m', inv Δ lps k m' →
        (ok = true → ∃ k' < k, inv Δ lps k' m' ∧
          (res = true → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            env.HasType lps.length Δ.toVCtx e' (.sort .zero))) → Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd hpre hQ => rank5_isProp hs hLkInfLt hEnsSort hk hm hd hpre hQ
  have hIsProp : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ ok res err m', inv Δ lps k m' →
        (ok = true → res = true → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd hpre hQ => hIsPropLt hk hm hd hpre fun ok res err m' hm' h =>
      hQ ok res err m' hm' fun hok hres => let ⟨_, _, _, hr⟩ := h hok; hr hres
  have hLkPropLt : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ res m', inv Δ lps k m' →
        (res ≠ 2#32 → ∃ k' < k, inv Δ lps k' m' ∧
          (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            env.HasType lps.length Δ.toVCtx e' (.sort .zero))) → Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
        (tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd hpre hQ => rank6_lkIsProp_lt hs hIsPropLt hk hm hd hpre hQ
  have hLkProp : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ res m', inv Δ lps k m' →
        (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
        (tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd hpre hQ => rank6_lkIsProp hs hIsPropLt hk hm hd hpre hQ
  have hUnitLike : ∀ {k Δ lps rt ty ty' w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ ty ty' →
      env.HasType lps.length Δ.toVCtx ty' (.sort w) →
      (∀ ok res err m', inv Δ lps k m' →
        (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
        (rt, tc, ty, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hd htyT hQ => rank7_isUnitLike hs hdE hprev hLkWhnf hLkPropLt hk hm hd htyT hQ
  exact
    { cut := hcut
      whnfCore_ok := fun hk hm hd heT hQ => rank1_whnfCore hcut hk hm hd heT hQ
      infer_ok := fun hk hm hd hpre hQ => rank1_infer hcut hk hm hd hpre hQ
      check_ok := fun hk hm hd hdlp hQ => rank1_check hs hcut hk hm hd hdlp hQ
      isDefEq_ok := fun hk hm hdt hds htT hsT hQ => rank1_isDefEq hs hcut hk hm hdt hds htT hsT hQ
      isDefEqOffset_ok := fun hk hm hdt hds htT hsT hQ =>
        rank1_isDefEqOffset hmE hs hcut hk hm hdt hds htT hsT hQ
      inferLit_ok := fun hk hm hd hQ => rank1_inferLit hs hk hm hd hQ
      lkInfer_ok := hLkInf
      lkCheck_ok := fun hk hm hd hdlp hQ => rank2_lkCheck hs hcut hk hm hd hdlp hQ
      lkWhnfCore_ok := fun hk hm hd heT hQ => rank2_lkWhnfCore hs hcut hk hm hd heT hQ
      lkIsDefEq_ok := fun hk hm hdt hds htT hsT hQ =>
        rank2_lkIsDefEq hs hcut hk hm hdt hds htT hsT hQ
      whnfFvar_ok := fun hk hm hd heT hQ => rank2_whnfFvar hs hcut hk hm hd heT hQ
      whnf_ok := hWhnf
      lkWhnf_ok := hLkWhnf
      ensureSortCore_ok := hEnsSortCore
      ensurePiCore_ok := hEnsPiCore
      tryUnfoldProjApp_ok := fun hk hm hd heT hQ =>
        rank3_tryUnfoldProjApp hs (fun hk' hm' hd' heT' hQ' =>
          rank2_lkWhnfCore hs hcut hk' hm' hd' heT' hQ') hk hm hd heT hQ
      lkEnsureSortCore_ok := fun hk hm hd heT hQ =>
        rank4_lkEnsureSortCore hs hEnsSortCore hk hm hd heT hQ
      lkEnsurePiCore_ok := fun hk hm hd heT hQ =>
        rank4_lkEnsurePiCore hs hEnsPiCore hk hm hd heT hQ
      ensureSort_ok := hEnsSort
      ensureType_ok := fun hk hm hd hpre hQ =>
        rank4_ensureType hs hLkInf hEnsSortCore hk hm hd hpre hQ
      tryStrLitExp_ok := fun hk hm hdt hds htT hsT hQ =>
        rank4_tryStrLitExp hs hcut hLkWhnf hk hm hdt hds htT hsT hQ
      isProp_ok := hIsProp
      lkIsProp_ok := hLkProp
      isDefEqProofIrrel_ok := fun hk hm hdtE hdsE htrT htrS htT hsT hQ =>
        rank7_isDefEqProofIrrel hmE hs hLkInf hLkProp
          (fun hk' hm' hdt' hds' htT' hsT' hQ' =>
            rank1_isDefEq hs hcut hk' hm' hdt' hds' htT' hsT' hQ')
          hk hm hdtE hdsE htrT htrS htT hsT hQ
      isUnitLike_ok := hUnitLike
      isDefEqUnitLike_ok := fun hk hm hdtE hdsE htrT htrS htT hsT hQ =>
        rank8_isDefEqUnitLike hmE hs hcut hLkInf hLkWhnf hUnitLike
          hk hm hdtE hdsE htrT htrS htT hsT hQ }

/-! ## 3. `DefEq` Rank Proofs (`2..11`) & Fuel-Cut Step Proofs #3 & #4 -/

theorem rank2_isDefEqBinding {env lkenv tc inv den M Γext fl}
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s tE sE t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdtE : den.expr t tE) (hdsE : den.expr s sE)
    (htB : (∃ nm d b bi, tE = .lam nm d b bi) ∨ (∃ nm d b bi, tE = .forallE nm d b bi))
    (hsB : (∃ nm d b bi, sE = .lam nm d b bi) ∨ (∃ nm d b bi, sE = .forallE nm d b bi))
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_binding" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_binding ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_binding) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_binding]
  exact hdE.is_def_eq_binding_realizes (extSub_stepPrev Γext _) hm hdtE hdsE htB hsB
    htrT htrS htT hsT
    (fun hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hm' ha hb haT hbT hQ')) hQ

theorem rank2_isDefEqApp {env lkenv tc inv den M Γext fl}
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_app" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_app ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_app) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_app]
  exact hdE.is_def_eq_app_realizes (extSub_stepPrev Γext _) hm hdt hds htT hsT
    (fun hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hm' ha hb haT hbT hQ')) hQ

theorem rank2_isDefEqArgs {env lkenv tc inv den M Γext fl}
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hsame : SameAppHead lps den.expr t s)
    (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_args" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_args ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlist3
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_args) hmem ?_
  dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq_args]
  exact hdE.is_def_eq_args_realizes (extSub_stepPrev Γext _) hm hsame hdt hds htT hsT
    (fun hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hm' ha hb haT hbT hQ')) hQ

/-- Direct proof of `lean__tc_quick_is_def_eq` (Rank `3`) stepping through EVERY branch of
compiled `leanTcQuickIsDefEqSpec`: pointer equality, `lk_expr_eqv`, disjoint `st + 160#64`
`lk_expr_pset_contains`, `lam`/`forallE` (`lean__tc_is_def_eq_binding`), `Sort`
(`VEnv.IsDefEq.sortDF` via `den.level`), `mdata` (`tc_whnf_mdata_sound` + `lean__tc_is_def_eq`),
`lit` (linked `lk_lit_eq` via `den.lit`), and `UNDEF` (`2#32`)! -/
theorem rank3_quickIsDefEq {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_quick_is_def_eq" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  have hmem : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlist3
  have hmemB : lean__tc_is_def_eq_binding ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quick_is_def_eq) hmem ?_
  change leanTcQuickIsDefEqSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]; subst hts
    obtain ⟨tE, hdTE, htrT⟩ := hdt
    obtain ⟨sE, hdSE, htrS⟩ := hds
    have heqE : tE = sE := hdE.denE_func t tE sE hdTE hdSE
    exact hQ true 1#32 0#32 m hm fun _ _ => hmE.tr_defeq hwf hdTE htrT (heqE ▸ htrS) htT
  · rw [ite_eq_right hts]
    obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m hm
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecall3 hs.exprEqv_ok Δ lps k rt pool t s m _ hm fun eqv m1 hm1 heqv => ?_; dsimp only
    by_cases he2 : eqv = 2#32
    · rw [ite_eq_left he2]
      exact fullFail_inv hs hm1 fun ec m2 hm2 => hQ false 0#32 ec m2 hm2 fun hc => by cases hc
    · rw [ite_eq_right he2]; by_cases he0 : eqv ≠ 0#32
      · rw [ite_eq_left he0]
        exact hQ true 1#32 0#32 m1 hm1 fun _ _ => heqv he2 he0 t' s' A hdt hds htT
      · rw [ite_eq_right he0]; dsimp only [leanTcQuickAfterEqv]
        obtain ⟨st2, R1', h1', _, _, _, pool2, R3', h3', _, _, _, _⟩ := hs.inv_ptrs Δ lps k m1 hm1
        refine ⟨st2, R1', h1', pool2, R3', h3', ?_⟩
        ecall3 hs.psetContains_defEq_sound Δ lps k rt pool2 st2 t s t' s' A m1 _ hm1
          ⟨R1', h1'⟩ hdt hds htT fun sc m2 hm2 hsc => ?_; dsimp only
        by_cases hsc2 : sc = 2#32
        · rw [ite_eq_left hsc2]
          exact fullFail_inv hs hm2 fun ec m3 hm3 => hQ false 0#32 ec m3 hm3 fun hc => by cases hc
        · rw [ite_eq_right hsc2]; by_cases hsc0 : sc ≠ 0#32
          · rw [ite_eq_left hsc0]; exact hQ true 1#32 0#32 m2 hm2 fun _ _ => hsc hsc2 hsc0
          · rw [ite_eq_right hsc0]
            ecall3 hs.tag_ok Δ lps k t m2 _ hm2
              fun tk m3 hm3 ht3 ht10 ht6 ht7 _ _ _ _ _ ht9 _ => ?_
            ecall3 hs.tag_ok Δ lps k s m3 _ hm3
              fun sk m4 hm4 hs3 hs10 hs6 hs7 _ _ _ _ _ hs9 _ => ?_
            dsimp only
            by_cases hks : tk = sk
            · rw [ite_eq_left hks]; subst hks
              obtain ⟨tE, hdTE, htrT⟩ := hdt
              obtain ⟨sE, hdSE, htrS⟩ := hds
              by_cases hlam : tk = 6#32 ∨ tk = 7#32
              · rw [ite_eq_left hlam]
                have htB : (∃ nm d b bi, tE = .lam nm d b bi) ∨
                    (∃ nm d b bi, tE = .forallE nm d b bi) :=
                  hlam.elim (fun h6 => Or.inl (ht6 h6 tE hdTE)) (fun h7 => Or.inr (ht7 h7 tE hdTE))
                have hsB : (∃ nm d b bi, sE = .lam nm d b bi) ∨
                    (∃ nm d b bi, sE = .forallE nm d b bi) :=
                  hlam.elim (fun h6 => Or.inl (hs6 h6 sE hdSE)) (fun h7 => Or.inr (hs7 h7 sE hdSE))
                refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemB
                  (rank2_isDefEqBinding hdE hfull hk hm4 hdTE hdSE htB hsB htrT htrS htT hsT
                    fun ok r err m5 hm5 hr => ?_); dsimp only
                cases ok
                · simp only [↓reduceIte]
                  exact hQ false 0#32 err m5 hm5 fun hc => by cases hc
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  exact hQ true (if r then 1#32 else 0#32) 0#32 m5 hm5 fun _ h1' => by
                    cases r
                    · cases h1'
                    · exact hr rfl rfl
              · rw [ite_eq_right hlam]; by_cases h3' : tk = 3#32
                · rw [ite_eq_left h3']
                  obtain ⟨u1E, rfl⟩ := ht3 h3' tE hdTE
                  obtain ⟨u2E, rfl⟩ := hs3 h3' sE hdSE
                  cases htrT with
                  | sort hu1L =>
                    cases htrS with
                    | sort hu2L =>
                      have hwf1 := lkLevelToVLevel_wf hu1L
                      have hwf2 := lkLevelToVLevel_wf hu2L
                      obtain ⟨st3, Rs3, hms3, _, _, _, pool3, Rp3, hmp3, _, _, _, _⟩ :=
                        hs.inv_ptrs Δ lps k m4 hm4
                      refine ⟨st3, Rs3, hms3, pool3, Rp3, hmp3, ?_⟩
                      ecall3 hs.ctorGet_ok Δ lps k t 0#32 m4 _ hm4
                        fun u1 m5 hm5 hdu1 _ _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.ctorGet_ok Δ lps k s 0#32 m5 _ hm5
                        fun u2 m6 hm6 hdu2 _ _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.levelEquiv_ok Δ lps k rt pool3 u1 u2 m6 _ hm6 fun r m7 hm7 hle => ?_
                      dsimp only
                      by_cases hr2 : r = 2#32
                      · rw [ite_eq_left hr2]
                        exact fullFail_inv hs hm7 fun ec m8 hm8 =>
                          hQ false 0#32 ec m8 hm8 fun hc => by cases hc
                      · rw [ite_eq_right hr2]
                        refine hQ true (if r ≠ 0#32 then 1#32 else 0#32) 0#32 m7 hm7 fun _ h1' => ?_
                        by_cases hr0 : r ≠ 0#32
                        · have hdu1' : denUOf lps den.level u1 _ := ⟨u1E, hdu1 rfl u1E hdTE, hu1L⟩
                          have hdu2' : denUOf lps den.level u2 _ := ⟨u2E, hdu2 rfl u2E hdSE, hu2L⟩
                          have hdf := VEnv.IsDefEq.sortDF (env := env) (Γ := Δ.toVCtx)
                            hwf1 hwf2 (hle hr2 hr0 _ _ hdu1' hdu2')
                          exact hmE.defeq_cast hwf ⟨_, hdTE, .sort hu1L⟩ ⟨_, hdSE, .sort hu2L⟩
                            hdf htT
                        · rw [ite_eq_right hr0] at h1'; cases h1'
                · rw [ite_eq_right h3']; by_cases h10 : tk = 10#32
                  · rw [ite_eq_left h10]
                    obtain ⟨md1, ch1, rfl⟩ := ht10 h10 tE hdTE
                    obtain ⟨md2, ch2, rfl⟩ := hs10 h10 sE hdSE
                    ecall3 hs.ctorGet_ok Δ lps k t 1#32 m4 _ hm4
                      fun t1 m5 hm5 _ _ hch1 _ _ _ _ _ _ _ _ _ => ?_
                    ecall3 hs.ctorGet_ok Δ lps k s 1#32 m5 _ hm5
                      fun s1 m6 hm6 _ _ hch2 _ _ _ _ _ _ _ _ _ => ?_
                    have hdt1 : denVOf env lkenv lps den.expr Δ t1 t' :=
                      ⟨ch1, hch1 rfl md1 ch1 hdTE, tc_whnf_mdata_sound htrT⟩
                    have hds1 : denVOf env lkenv lps den.expr Δ s1 s' :=
                      ⟨ch2, hch2 rfl md2 ch2 hdSE, tc_whnf_mdata_sound htrS⟩
                    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
                      (hfull.isDefEq_ok hk hm6 hdt1 hds1 htT hsT fun ok r err m7 hm7 hr => ?_)
                    dsimp only; cases ok
                    · simp only [↓reduceIte]
                      exact hQ false 0#32 err m7 hm7 fun hc => by cases hc
                    · simp only [Bool.true_eq_false, ↓reduceIte]
                      exact hQ true (if r then 1#32 else 0#32) 0#32 m7 hm7 fun _ h1' => by
                        cases r
                        · cases h1'
                        · exact hr rfl rfl
                  · rw [ite_eq_right h10]; by_cases h9 : tk = 9#32
                    · rw [ite_eq_left h9]
                      obtain ⟨v1, rfl⟩ := ht9 h9 tE hdTE
                      obtain ⟨v2, rfl⟩ := hs9 h9 sE hdSE
                      cases htrT
                      cases htrS
                      obtain ⟨st3, Rs3, hms3, _, _, _, pool3, Rp3, hmp3, _, _, _, _⟩ :=
                        hs.inv_ptrs Δ lps k m4 hm4
                      refine ⟨st3, Rs3, hms3, pool3, Rp3, hmp3, ?_⟩
                      ecall3 hs.ctorGet_ok Δ lps k t 0#32 m4 _ hm4
                        fun l1 m5 hm5 _ hdl1 _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.ctorGet_ok Δ lps k s 0#32 m5 _ hm5
                        fun l2 m6 hm6 _ hdl2 _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.litEq_ok Δ lps k pool3 l1 l2 v1 v2 m6 _ hm6
                        (hdl1 rfl v1 hdTE) (hdl2 rfl v2 hdSE) fun leq m7 hm7 hle => ?_
                      dsimp only
                      refine hQ true (if leq ≠ 0#32 then 1#32 else 0#32) 0#32 m7 hm7 fun _ h1' => ?_
                      by_cases hl0 : leq ≠ 0#32
                      · have hveq := hle hl0; subst hveq; exact htT
                      · rw [ite_eq_right hl0] at h1'; cases h1'
                    · rw [ite_eq_right h9]; exact hQ true 2#32 0#32 m4 hm4 fun _ hc => by cases hc
            · rw [ite_eq_right hks]; exact hQ true 2#32 0#32 m4 hm4 fun _ hc => by cases hc

theorem rank10_etaExpandIota {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt e e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err m', inv Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 10 0) "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemR : lk_tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist3)
  have hpos := kBudget_pos M k 10 0
  rw [show kBudget M k 10 0 = (kBudget M k 10 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_eta_expand_iota_reduce_recursor) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_eta_expand_iota_reduce_recursor]
  exact hdE.eta_expand_iota_realizes (extSub_stepPrev Γext _) hm hd heT
    (fun hm' hd' hpre hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hm' hd' hpre hQ'))
    (fun hm' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hm' hd' hT' hQ'))
    (fun hm' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemR
        (rank8_lkInductiveReduceRec hs hdI hfull hk hm' hd' hT' hQ')) hQ

theorem rank11_tryEtaExpansion {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 11 0) "lean__tc_try_eta_expansion_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemE : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hpos := kBudget_pos M k 11 0
  rw [show kBudget M k 11 0 = (kBudget M k 11 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_try_eta_expansion_core) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_try_eta_expansion_core]
  exact hdE.try_eta_exp_realizes (extSub_stepPrev Γext _) hm hdt hds htT hsT
    (fun hm' hd' hpre hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hm' hd' hpre hQ'))
    (fun hm' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hm' hd' hT' hQ'))
    (fun hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hm' ha hb haT hbT hQ'))
    (fun hm' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemE
        (rank10_etaExpandIota hs hdI hdE hfull hk hm' hd' hT' hQ')) hQ

theorem rank5_tryEtaStruct {env lkenv tc inv den M Γext fl}
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_try_eta_struct_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_try_eta_struct_core) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_try_eta_struct_core]
  exact hdE.try_eta_struct_realizes (extSub_stepPrev Γext _) hm hdt hds htT hsT
    (fun hm' hd' hpre hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hm' hd' hpre hQ'))
    (fun hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hm' ha hb haT hbT hQ')) hQ

theorem rank4_lazyDeltaStep {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt a b a' b' A Ts m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hda : denVOf env lkenv lps den.expr Δ a a')
    (hdb : denVOf env lkenv lps den.expr Δ b b')
    (haT : env.HasType lps.length Δ.toVCtx a' A)
    (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hQ : ∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 → st ≠ 3#32 →
          ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemA : lean__tc_is_def_eq_args ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemU : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction_step) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction_step]
  exact hdE.lazy_delta_step_realizes (extSub_stepPrev Γext _) hm hda hdb haT hbT
    (fun hm' hx hy hxT hyT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemQ
        (rank3_quickIsDefEq hmE hs hdE hfull hk hm' hx hy hxT hyT hQ'))
    (fun hm' hx hxT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnfCore_ok hk hm' hx hxT hQ'))
    (fun hm' hsame hx hy hxT hyT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemA
        (rank2_isDefEqArgs hdE hfull hk hm' hsame hx hy hxT hyT hQ'))
    (fun hm' hx hxT hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
        (hfull.tryUnfoldProjApp_ok hk hm' hx hxT hQ')) hQ

theorem rank5_lazyDeltaProj {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt te se sn idx snN idxN teE seE tN' sN' A Ts m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdte : den.expr te teE) (hdse : den.expr se seE)
    (hsn : den.name sn snN) (hidx : den.nat idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_lazy_delta_proj_reduction" t6 tExpB
      (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_proj_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemP : lk_tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_proj_reduction) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_proj_reduction]
  have hltS : ∀ {k'}, k' ≤ k → kBudget M k' 4 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  have hltD : ∀ {k'}, k' ≤ k → kBudget M k' 0 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  exact hdE.lazy_delta_proj_realizes (extSub_stepPrev Γext _) hm hdte hdse hsn hidx
    htrT htrS htT hsT
    (fun hk' hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemS
        (rank4_lazyDeltaStep hmE hs hdE hfull (Nat.le_trans hk' hk) hm' ha hb haT hbT hQ'))
    (fun hk' hm' hc hsn0 hidx0 hdeqC htrP hprojT hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemP
        (rank4_lkReduceProjCore hs hdI hfull (Nat.le_trans hk' hk) hm' hc hsn0 hidx0 hdeqC htrP
          hprojT hQ'))
    (fun hk' hm' ha hb haT hbT hQ' =>
      lkTcFullStepPrev_fn (hltD hk') hmemD
        (hfull.cut.isDefEqCore_ok (Nat.le_trans hk' hk) hm' ha hb haT hbT hQ')) hQ

private theorem lazyDeltaLoop_sound_aux {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {Δ lps rt b0 a0' b0' A Ts Q} (hdb0 : denVOf env lkenv lps den.expr Δ b0 b0')
    (kOut k : Nat) (hkOut : kOut ≤ fl) (hk : k ≤ kOut)
    (hQ : ∀ a1 b1 st err m', inv Δ lps kOut m' →
      (err = 0#32 →
        (st = 1#32 → env.IsDefEq lps.length Δ.toVCtx a0' b0' A) ∧
        (st = 2#32 →
          ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a0' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b0' b1' Ts)) →
      Q (a1, b1, st, err, ()) m')
    (a b : BitVec 64) (a' b' : VExpr) (m : Mem 64) (hm : inv Δ lps k m)
    (hda : denVOf env lkenv lps den.expr Δ a a') (hdb : denVOf env lkenv lps den.expr Δ b b')
    (hdeqA : env.IsDefEq lps.length Δ.toVCtx a0' a' A)
    (hdeqB : env.IsDefEq lps.length Δ.toVCtx b0' b' Ts) :
    leanTcLazyDeltaLoop (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tc Q (k + 1) a b m := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  have haT : env.HasType lps.length Δ.toVCtx a' A := hdeqA.refl_r
  have hbT : env.HasType lps.length Δ.toVCtx b' Ts := hdeqB.refl_r
  have hmemOff : lean__tc_is_def_eq_offset ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemNat : lk_tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hmemCore : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemStep : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  dsimp only [leanTcLazyDeltaLoop]
  obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel Δ lps k m hm
  refine ⟨flV, Rfl, hmfl, ?_⟩
  by_cases hfl0 : flV = 0#64
  · rw [ite_eq_left hfl0]
    exact fullFail_inv hs hm fun ec m1 hm1 =>
      fullDec1N_inv hs 4 hm1 fun m2 hm2 =>
        hQ a b 3#32 ec m2 (hs.inv_mono hk hm2) fun _ =>
          ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hflpos : 0 < flV.toNat := by
      have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    cases k with
    | zero => omega
    | succ k' =>
      have hk'lt : k' < kOut := by omega
      have hk'le : k' ≤ kOut := Nat.le_of_lt hk'lt
      have hk'fl : k' ≤ fl := Nat.le_trans hk'le hkOut
      have hm1' : inv Δ lps k' m1 := hs.inv_mono (by omega) (hupd hfl0 m1 hm1)
      have hbf : ∀ {rk'}, rk' ≤ 11 → kBudget M k' rk' 0 ≤ kBudget M kOut 6 0 - 1 := fun {rk'} hrk =>
        kBudget_sub1_fuel hk'lt hrk (Nat.zero_le M)
      have hretErr : ∀ x y ec m', inv Δ lps k' m' →
          cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
            (fun m'' => Q (x, y, 3#32, ec, ()) m'') m' := fun x y ec m' hm' =>
        fullDec1N_inv hs 4 hm' fun m'' hm'' =>
          hQ x y 3#32 ec m'' (hs.inv_mono hk'le hm'') fun _ =>
            ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
      let Γp := lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)
      let doStepB (m' : Mem 64) : Prop :=
        cCall Γp "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ())
          (fun (a', b', st, err, ()) m2 =>
            cDec1N Γp rt 4 (fun m3 =>
              if err ≠ 0#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 3#32, err, ()) m'')) m3
              else if st = 1#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 2#32, 0#32, ()) m'')) m3
              else if st = 2#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 1#32, 0#32, ()) m'')) m3
              else if st = 3#32 then
                cDec1N Γp rt 4 (cDec1N Γp rt 2 (fun m'' => Q (a', b', 0#32, 0#32, ()) m'')) m3
              else cDec1N Γp rt 2 (leanTcLazyDeltaLoop Γp rt tc Q (k' + 1) a' b') m3) m2) m'
      have hdoStep : ∀ m', inv Δ lps k' m' → doStepB m' := fun m' hm' => by
        dsimp only [doStepB, Γp]
        refine cCall_fullRec_fn (hbf (by omega)) hmemStep
          (rank4_lazyDeltaStep hmE hs hdE hfull hk'fl hm' hda hdb haT hbT
            fun a1 b1 st err m2 hm2 hstep => ?_)
        refine fullDec1N_inv hs 4 hm2 fun m3 hm3 => ?_
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr]
          exact fullDec1N_inv hs 4 hm3 fun m4 hm4 => fullDec1N_inv hs 2 hm4 fun m5 hm5 =>
            hQ a1 b1 3#32 err m5 (hs.inv_mono hk'le hm5) fun hz => absurd hz herr
        · rw [ite_eq_right herr]
          have herr0 : err = 0#32 := Decidable.of_not_not herr
          obtain ⟨hEq2, hCont⟩ := hstep herr0
          by_cases hs1 : st = 1#32
          · rw [ite_eq_left hs1]
            obtain ⟨a1', b1', hda1, hdb1, hdaEq, hdbEq⟩ :=
              hCont (hs1 ▸ by decide) (hs1 ▸ by decide)
            exact fullDec1N_inv hs 4 hm3 fun m4 hm4 => fullDec1N_inv hs 2 hm4 fun m5 hm5 =>
              hQ a1 b1 2#32 0#32 m5 (hs.inv_mono hk'le hm5) fun _ =>
                ⟨fun hc => absurd hc (by decide), fun _ =>
                  ⟨a1', b1', hda1, hdb1, .trans hdeqA hdaEq, .trans hdeqB hdbEq⟩⟩
          · rw [ite_eq_right hs1]; by_cases hs2 : st = 2#32
            · rw [ite_eq_left hs2]
              have hEqAB : env.IsDefEq lps.length Δ.toVCtx a' b' A := hEq2 hs2
              have hB0B : env.IsDefEq lps.length Δ.toVCtx b' b0' A :=
                hmE.defeq_cast hwf hdb hdb0 (.symm hdeqB) hEqAB.refl_r
              exact fullDec1N_inv hs 4 hm3 fun m4 hm4 => fullDec1N_inv hs 2 hm4 fun m5 hm5 =>
                hQ a1 b1 1#32 0#32 m5 (hs.inv_mono hk'le hm5) fun _ =>
                  ⟨fun _ => .trans hdeqA (.trans hEqAB hB0B), fun hc => by cases hc⟩
            · rw [ite_eq_right hs2]; by_cases hs3 : st = 3#32
              · rw [ite_eq_left hs3]
                exact fullDec1N_inv hs 4 hm3 fun m4 hm4 => fullDec1N_inv hs 2 hm4 fun m5 hm5 =>
                  hQ a1 b1 0#32 0#32 m5 (hs.inv_mono hk'le hm5) fun _ =>
                    ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
              · rw [ite_eq_right hs3]
                obtain ⟨a1', b1', hda1, hdb1, hdaEq, hdbEq⟩ := hCont hs2 hs3
                exact fullDec1N_inv hs 2 hm3 fun m4 hm4 =>
                  lazyDeltaLoop_sound_aux hmE hs hdI hdE hfull hdb0 kOut k' hkOut hk'le hQ
                    a1 b1 a1' b1' m4 hm4 hda1 hdb1 (.trans hdeqA hdaEq) (.trans hdeqB hdbEq)
      let tryNatB (m' : Mem 64) : Prop :=
        cCall1 Γp "lk_tc_reduce_nat" t2 i64 (tc, a, ()) (fun tvRaw =>
          mAdoptTcOptRes Γp rt tc tvRaw
            (fun ec => cDec1N Γp rt 4 (fun m'' => Q (a, b, 3#32, ec, ()) m''))
            (cCall1 Γp "lk_tc_reduce_nat" t2 i64 (tc, b, ()) (fun svRaw =>
              mAdoptTcOptRes Γp rt tc svRaw
                (fun ec => cDec1N Γp rt 4 (fun m'' => Q (a, b, 3#32, ec, ()) m'')) doStepB
                (fun sv =>
                  cCall Γp "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, sv, ())
                    (fun (ok, eq, err, ()) m2 =>
                      if ok = false then
                        cDec1N Γp rt 4
                          (cDec Γp rt sv (fun m'' => Q (a, b, 3#32, err, ()) m'')) m2
                      else cDec1N Γp rt 4
                        (cDec Γp rt sv
                          (fun m'' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m'')) m2))))
            (fun tv =>
              cCall Γp "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b, ())
                (fun (ok, eq, err, ()) m2 =>
                  if ok = false then
                    cDec1N Γp rt 4
                      (cDec Γp rt tv (fun m'' => Q (a, b, 3#32, err, ()) m'')) m2
                  else cDec1N Γp rt 4
                    (cDec Γp rt tv
                      (fun m'' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m'')) m2))) m'
      have htryNat : ∀ m', inv Δ lps k' m' → tryNatB m' := fun m' hm' => by
        dsimp only [tryNatB, Γp]
        refine cCall_fullRec_fn (hbf (by omega)) hmemNat
          (rank5_lkReduceNat hs hdI hfull hk'fl hm' hda haT fun tvRaw m2 hm2 htv => ?_)
        refine fullAdoptTcOptRes_inv hs hm2 (fun ec m3 hm3 => hretErr a b ec m3 hm3) ?_
          (fun htv0 => ?_)
        · refine cCall_fullRec_fn (hbf (by omega)) hmemNat
            (rank5_lkReduceNat hs hdI hfull hk'fl hm2 hdb hbT fun svRaw m3 hm3 hsv => ?_)
          refine fullAdoptTcOptRes_inv hs hm3 (fun ec m4 hm4 => hretErr a b ec m4 hm4)
            (hdoStep m3 hm3) (fun hsv0 => ?_)
          obtain ⟨sv', hdsv, hdeqSv⟩ := hsv hsv0
          refine cCall_fullRec_fn (hbf (by omega)) hmemCore
            (hfull.cut.isDefEqCore_ok hk'fl hm3 hda hdsv haT ⟨_, hdeqSv.refl_r⟩
              fun ok eq err m4 hm4 heq => ?_); dsimp only
          cases ok
          · simp only [↓reduceIte]
            exact fullDec1N_inv hs 4 hm4 fun m5 hm5 => by
              ecall3 hs.dec_ok Δ lps k' rt svRaw m5 _ hm5 fun _ m6 hm6 =>
                hQ a b 3#32 err m6 (hs.inv_mono hk'le hm6) fun _ =>
                  ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            exact fullDec1N_inv hs 4 hm4 fun m5 hm5 => by
              ecall3 hs.dec_ok Δ lps k' rt svRaw m5 _ hm5 fun _ m6 hm6 =>
                hQ a b (if eq then 1#32 else 0#32) 0#32 m6 (hs.inv_mono hk'le hm6) fun _ =>
                  ⟨fun h1 => by
                    cases eq
                    · cases h1
                    · have hAsv := heq rfl rfl
                      have hB0sv := hmE.defeq_cast hwf hdsv hdb0
                        (.symm (.trans hdeqB hdeqSv)) hAsv.refl_r
                      exact .trans hdeqA (.trans hAsv hB0sv),
                   fun h2 => by cases eq <;> cases h2⟩
        · obtain ⟨tv', hdtv, hdeqTv⟩ := htv htv0
          refine cCall_fullRec_fn (hbf (by omega)) hmemCore
            (hfull.cut.isDefEqCore_ok hk'fl hm2 hdtv hdb hdeqTv.refl_r ⟨_, hbT⟩
              fun ok eq err m3 hm3 heq => ?_); dsimp only
          cases ok
          · simp only [↓reduceIte]
            exact fullDec1N_inv hs 4 hm3 fun m4 hm4 => by
              ecall3 hs.dec_ok Δ lps k' rt tvRaw m4 _ hm4 fun _ m5 hm5 =>
                hQ a b 3#32 err m5 (hs.inv_mono hk'le hm5) fun _ =>
                  ⟨fun hc => absurd hc (by decide), fun hc => absurd hc (by decide)⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            exact fullDec1N_inv hs 4 hm3 fun m4 hm4 => by
              ecall3 hs.dec_ok Δ lps k' rt tvRaw m4 _ hm4 fun _ m5 hm5 =>
                hQ a b (if eq then 1#32 else 0#32) 0#32 m5 (hs.inv_mono hk'le hm5) fun _ =>
                  ⟨fun h1 => by
                    cases eq
                    · cases h1
                    · have hTvb := heq rfl rfl
                      have hB0b := hmE.defeq_cast hwf hdb hdb0 (.symm hdeqB) hTvb.refl_r
                      exact .trans hdeqA (.trans hdeqTv (.trans hTvb hB0b)),
                   fun h2 => by cases eq <;> cases h2⟩
      refine cCall_fullRec_fn (hbf (by omega)) hmemOff
        (hfull.isDefEqOffset_ok hk'fl hm1' hda hdb haT ⟨_, hbT⟩ fun ok rOff err m2 hm2 hrOff => ?_)
      dsimp only; cases ok
      · simp only [↓reduceIte]; exact hretErr a b err m2 hm2
      · simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases hne2 : rOff ≠ 2#32
        · rw [ite_eq_left hne2]
          exact fullDec1N_inv hs 4 hm2 fun m3 hm3 =>
            hQ a b rOff 0#32 m3 (hs.inv_mono hk'le hm3) fun _ =>
              ⟨fun h1 => by
                have hEqAB := hrOff rfl h1
                exact .trans hdeqA
                  (.trans hEqAB (hmE.defeq_cast hwf hdb hdb0 (.symm hdeqB) hEqAB.refl_r)),
               fun h2 => absurd h2 hne2⟩
        · rw [ite_eq_right hne2]
          ecall3 hs.hasFvar_ok Δ lps k' a m2 _ hm2 fun (hfa, ()) m3 hm3 => ?_; dsimp only
          have hchkEager : ∀ m4, inv Δ lps k' m4 →
              mRd32 (tc + 36#64) (fun er m5 =>
                if er ≠ 0#32 then tryNatB m5 else doStepB m5) m4 := fun m4 hm4 => by
            obtain ⟨er, Rer, hmer, _⟩ := hs.inv_eager Δ lps k' m4 hm4
            refine ⟨er, Rer, hmer, ?_⟩; dsimp only
            by_cases her : er ≠ 0#32
            · rw [ite_eq_left her]; exact htryNat m4 hm4
            · rw [ite_eq_right her]; exact hdoStep m4 hm4
          by_cases hfa0 : hfa ≠ 0#32
          · rw [ite_eq_left hfa0]; exact hchkEager m3 hm3
          · rw [ite_eq_right hfa0]
            ecall3 hs.hasFvar_ok Δ lps k' b m3 _ hm3 fun (hfb, ()) m4 hm4 => ?_; dsimp only
            by_cases hfb0 : hfb ≠ 0#32
            · rw [ite_eq_left hfb0]; exact hchkEager m4 hm4
            · rw [ite_eq_right hfb0]; exact htryNat m4 hm4
termination_by k

theorem rank6_lazyDeltaReduction {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hfull : TcFullCicAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt a0 b0 a0' b0' A Ts m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hda : denVOf env lkenv lps den.expr Δ a0 a0')
    (hdb : denVOf env lkenv lps den.expr Δ b0 b0')
    (haT : env.HasType lps.length Δ.toVCtx a0' A)
    (hbT : env.HasType lps.length Δ.toVCtx b0' Ts)
    (hQ : ∀ a1 b1 st err m', inv Δ lps k m' →
      (err = 0#32 →
        (st = 1#32 → env.IsDefEq lps.length Δ.toVCtx a0' b0' A) ∧
        (st = 2#32 →
          ∃ a1' b1', denVOf env lkenv lps den.expr Δ a1 a1' ∧
            denVOf env lkenv lps den.expr Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a0' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b0' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lean__tc_lazy_delta_reduction" t4 tDeltaRes
      (rt, tc, a0, b0, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hpos := kBudget_pos M k 6 0
  rw [show kBudget M k 6 0 = (kBudget M k 6 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction, leanTcLazyDeltaReductionSpec]
  exact ⟨k + 1, lazyDeltaLoop_sound_aux hmE hs hdI hdE hfull hdb k k hk (Nat.le_refl k) hQ
    a0 b0 a0' b0' m hm hda hdb haT hbT⟩

private theorem defEqCoreClean_ok {env lkenv tc inv den M Γext f}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {Δ lps rt tN sN t' s' A Q res m} (hm : inv Δ lps f m)
    (hres : res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A)
    (hQ : ∀ ok eq err m', inv Δ lps (f + 1) m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
      rt tc tN sN Q res m := by
  rcases res with ⟨ok, eq, err, ⟨⟩⟩
  dsimp only [leanTcDefEqCoreClean]
  refine fullDec1N_inv hs 2 hm fun m1 hm1 => ?_
  ecall3 hs.dec_ok Δ lps f rt tN m1 _ hm1 fun _ m2 hm2 => ?_
  ecall3 hs.dec_ok Δ lps f rt sN m2 _ hm2 fun _ m3 hm3 => ?_
  refine fullDec1N_inv hs 2 hm3 fun m4 hm4 => ?_
  exact fullRecDepthExit_inv hs hm4 fun m5 hm5 =>
    hQ ok eq err m5 (hs.inv_mono (Nat.le_succ f) hm5) hres

private theorem defEqCoreFallbacks_ok {env lkenv tc inv den M Γext f}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hpf : TcFullCicAt env lkenv tc inv den M Γext f)
    {Δ lps rt s0 tN sN t' s' tN' sN' A Ts Q m} (hm : inv Δ lps f m)
    (hds0 : denVOf env lkenv lps den.expr Δ s0 s')
    (hdtN : denVOf env lkenv lps den.expr Δ tN tN')
    (hdsN : denVOf env lkenv lps den.expr Δ sN sN')
    (hdeqT : env.IsDefEq lps.length Δ.toVCtx t' tN' A)
    (hdeqS : env.IsDefEq lps.length Δ.toVCtx s' sN' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps (f + 1) m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
      rt tc tN sN Q m := by
  have hwf := hs.inv_ctx_wf Δ lps f m hm
  have hbf : ∀ {rk'}, rk' ≤ 11 → kBudget M f rk' 0 ≤ kBudget M (f + 1) 0 0 - 1 := fun {rk'} hrk =>
    kBudget_sub1_fuel (Nat.lt_succ_self f) hrk (Nat.zero_le M)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemDC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemApp : lean__tc_is_def_eq_app ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemEta : lean__tc_try_eta_expansion_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemES : lean__tc_try_eta_struct_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemStr : lean__tc_try_string_lit_expansion_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemUL : lean__tc_is_def_eq_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hclErr : ∀ ec m', inv Δ lps f m' →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (false, false, ec, ()) m' :=
    fun ec m' hm' => defEqCoreClean_ok hs hm' (fun hc => by cases hc) hQ
  have hclOk : ∀ m', inv Δ lps f m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (true, true, 0#32, ()) m' := fun m' hm' hNS =>
    defEqCoreClean_ok hs hm' (fun _ _ =>
      .trans hdeqT (.trans hNS (hmE.defeq_cast hwf hdsN hds0 (.symm hdeqS) hNS.refl_r))) hQ
  have hsymm : env.IsDefEq lps.length Δ.toVCtx sN' tN' Ts →
      env.IsDefEq lps.length Δ.toVCtx tN' sN' A := fun h =>
    hmE.defeq_cast hwf hdtN hdsN (.symm h) hdeqT.refl_r
  dsimp only [leanTcDefEqCoreFallbacks]
  refine cCall_fullRec_fn (hbf (by omega)) hmemWC
    (hpf.lkWhnfCore_ok (Nat.le_refl f) hm hdtN hdeqT.refl_r fun tNNRaw m1 hm1 htNN => ?_)
  refine fullAdoptTcRes_inv hs hm1 hclErr fun ht0 => ?_
  obtain ⟨tNN', hdtNN, hdeqTNN⟩ := htNN ht0
  refine cCall_fullRec_fn (hbf (by omega)) hmemWC
    (hpf.lkWhnfCore_ok (Nat.le_refl f) hm1 hdsN hdeqS.refl_r fun sNNRaw m2 hm2 hsNN => ?_)
  refine fullAdoptTcRes_inv hs hm2 (fun ec m' hm' => by
    ecall3 hs.dec_ok Δ lps f rt tNNRaw m' _ hm' fun _ m3 hm3 => hclErr ec m3 hm3) fun hs0 => ?_
  obtain ⟨sNN', hdsNN, hdeqSNN⟩ := hsNN hs0
  by_cases hchg : tNNRaw ≠ tN ∨ sNNRaw ≠ sN
  · rw [ite_eq_left hchg]
    refine cCall_fullRec_fn (hbf (by omega)) hmemDC
      (hpf.cut.isDefEqCore_ok (Nat.le_refl f) hm2 hdtNN hdsNN hdeqTNN.refl_r ⟨_, hdeqSNN.refl_r⟩
        fun ok eq err m3 hm3 heq => ?_)
    ecall3 hs.dec_ok Δ lps f rt sNNRaw m3 _ hm3 fun _ m4 hm4 => ?_
    ecall3 hs.dec_ok Δ lps f rt tNNRaw m4 _ hm4 fun _ m5 hm5 =>
      defEqCoreClean_ok hs hm5 (fun hok heqT => by
        have hEq := heq hok heqT
        have hS := hmE.defeq_cast hwf hdsNN hds0 (.symm (.trans hdeqS hdeqSNN)) hEq.refl_r
        exact .trans hdeqT (.trans hdeqTNN (.trans hEq hS))) hQ
  · rw [ite_eq_right hchg]
    ecall3 hs.dec_ok Δ lps f rt sNNRaw m2 _ hm2 fun _ m3 hm3 => ?_
    ecall3 hs.dec_ok Δ lps f rt tNNRaw m3 _ hm3 fun _ m4 hm4 => ?_
    refine cCall_fullRec_fn (hbf (by omega)) hmemApp
      (rank2_isDefEqApp hdE hpf (Nat.le_refl f) hm4 hdtN hdsN hdeqT.refl_r ⟨_, hdeqS.refl_r⟩
        fun ok1 a1 err1 m5 hm5 ha1 => ?_); dsimp only
    cases ok1
    · simp only [↓reduceIte]; exact hclErr err1 m5 hm5
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases a1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine cCall_fullRec_fn (hbf (by omega)) hmemEta
          (rank11_tryEtaExpansion hs hdI hdE hpf (Nat.le_refl f) hm5 hdtN hdsN hdeqT.refl_r
            ⟨_, hdeqS.refl_r⟩ fun ok2 e1 err2 m6 hm6 he1 => ?_); dsimp only
        cases ok2
        · simp only [↓reduceIte]; exact hclErr err2 m6 hm6
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases e1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine cCall_fullRec_fn (hbf (by omega)) hmemEta
              (rank11_tryEtaExpansion hs hdI hdE hpf (Nat.le_refl f) hm6 hdsN hdtN hdeqS.refl_r
                ⟨_, hdeqT.refl_r⟩ fun ok3 e2 err3 m7 hm7 he2 => ?_); dsimp only
            cases ok3
            · simp only [↓reduceIte]; exact hclErr err3 m7 hm7
            · simp only [Bool.true_eq_false, ↓reduceIte]; cases e2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine cCall_fullRec_fn (hbf (by omega)) hmemES
                  (rank5_tryEtaStruct hdE hpf (Nat.le_refl f) hm7 hdtN hdsN hdeqT.refl_r
                    ⟨_, hdeqS.refl_r⟩ fun ok4 es1 err4 m8 hm8 hes1 => ?_); dsimp only
                cases ok4
                · simp only [↓reduceIte]; exact hclErr err4 m8 hm8
                · simp only [Bool.true_eq_false, ↓reduceIte]; cases es1
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine cCall_fullRec_fn (hbf (by omega)) hmemES
                      (rank5_tryEtaStruct hdE hpf (Nat.le_refl f) hm8 hdsN hdtN hdeqS.refl_r
                        ⟨_, hdeqT.refl_r⟩ fun ok5 es2 err5 m9 hm9 hes2 => ?_); dsimp only
                    cases ok5
                    · simp only [↓reduceIte]; exact hclErr err5 m9 hm9
                    · simp only [Bool.true_eq_false, ↓reduceIte]; cases es2
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        refine cCall_fullRec_fn (hbf (by omega)) hmemStr
                          (hpf.tryStrLitExp_ok (Nat.le_refl f) hm9 hdtN hdsN hdeqT.refl_r
                            ⟨_, hdeqS.refl_r⟩ fun ok6 sl1 err6 m10 hm10 hsl1 => ?_); dsimp only
                        cases ok6
                        · simp only [↓reduceIte]; exact hclErr err6 m10 hm10
                        · simp only [Bool.true_eq_false, ↓reduceIte]
                          by_cases hsl1ne : sl1 ≠ 2#32
                          · rw [ite_eq_left hsl1ne]
                            exact defEqCoreClean_ok hs hm10 (fun _ hdec => by
                              have hNS := hsl1 rfl (of_decide_eq_true hdec)
                              exact .trans hdeqT (.trans hNS
                                (hmE.defeq_cast hwf hdsN hds0 (.symm hdeqS) hNS.refl_r))) hQ
                          · rw [ite_eq_right hsl1ne]
                            refine cCall_fullRec_fn (hbf (by omega)) hmemStr
                              (hpf.tryStrLitExp_ok (Nat.le_refl f) hm10 hdsN hdtN hdeqS.refl_r
                                ⟨_, hdeqT.refl_r⟩ fun ok7 sl2 err7 m11 hm11 hsl2 => ?_); dsimp only
                            cases ok7
                            · simp only [↓reduceIte]; exact hclErr err7 m11 hm11
                            · simp only [Bool.true_eq_false, ↓reduceIte]
                              by_cases hsl2ne : sl2 ≠ 2#32
                              · rw [ite_eq_left hsl2ne]
                                exact defEqCoreClean_ok hs hm11 (fun _ hdec => by
                                  have hNS := hsymm (hsl2 rfl (of_decide_eq_true hdec))
                                  exact .trans hdeqT (.trans hNS
                                    (hmE.defeq_cast hwf hdsN hds0 (.symm hdeqS) hNS.refl_r))) hQ
                              · rw [ite_eq_right hsl2ne]
                                obtain ⟨tNE, hdTNE, htrTN⟩ := hdtN
                                obtain ⟨sNE, hdSNE, htrSN⟩ := hdsN
                                refine cCall_fullRec_fn (hbf (by omega)) hmemUL
                                  (hpf.isDefEqUnitLike_ok (Nat.le_refl f) hm11 hdTNE hdSNE
                                    htrTN htrSN hdeqT.refl_r ⟨_, hdeqS.refl_r⟩
                                    fun ok8 ul err8 m12 hm12 hul => ?_)
                                exact defEqCoreClean_ok hs hm12 (fun hok hu => by
                                  have hNS := hul hok hu
                                  exact .trans hdeqT (.trans hNS
                                    (hmE.defeq_cast hwf ⟨sNE, hdSNE, htrSN⟩ hds0
                                      (.symm hdeqS) hNS.refl_r))) hQ
                      · simp only [↓reduceIte]; exact hclOk m9 hm9 (hsymm (hes2 rfl rfl))
                  · simp only [↓reduceIte]; exact hclOk m8 hm8 (hes1 rfl rfl)
              · simp only [↓reduceIte]; exact hclOk m7 hm7 (hsymm (he2 rfl rfl))
          · simp only [↓reduceIte]; exact hclOk m6 hm6 (he1 rfl rfl)
      · simp only [↓reduceIte]; exact hclOk m5 hm5 (ha1 rfl rfl)

private theorem defEqCoreAfterDelta_ok {env lkenv tc inv den M Γext f}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hpf : TcFullCicAt env lkenv tc inv den M Γext f)
    {Δ lps rt s0 tN sN t' s' tN' sN' A Ts Q m} (hm : inv Δ lps f m)
    (hds0 : denVOf env lkenv lps den.expr Δ s0 s')
    (hdtN : denVOf env lkenv lps den.expr Δ tN tN')
    (hdsN : denVOf env lkenv lps den.expr Δ sN sN')
    (hdeqT : env.IsDefEq lps.length Δ.toVCtx t' tN' A)
    (hdeqS : env.IsDefEq lps.length Δ.toVCtx s' sN' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps (f + 1) m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
      rt tc tN sN Q m := by
  have hwf := hs.inv_ctx_wf Δ lps f m hm
  obtain ⟨tNE, hdTNE, htrTN⟩ := hdtN
  obtain ⟨sNE, hdSNE, htrSN⟩ := hdsN
  have hdtN' : denVOf env lkenv lps den.expr Δ tN tN' := ⟨tNE, hdTNE, htrTN⟩
  have hdsN' : denVOf env lkenv lps den.expr Δ sN sN' := ⟨sNE, hdSNE, htrSN⟩
  have hbf5 : kBudget M f 5 0 ≤ kBudget M (f + 1) 0 0 - 1 :=
    kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
  have hmemProj : lean__tc_lazy_delta_proj_reduction ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hclErr : ∀ ec m', inv Δ lps f m' →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (false, false, ec, ()) m' :=
    fun ec m' hm' => defEqCoreClean_ok hs hm' (fun hc => by cases hc) hQ
  have hclOk : ∀ m', inv Δ lps f m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc tN sN Q
        (true, true, 0#32, ()) m' := fun m' hm' hNS =>
    defEqCoreClean_ok hs hm' (fun _ _ =>
      .trans hdeqT (.trans hNS (hmE.defeq_cast hwf hdsN' hds0 (.symm hdeqS) hNS.refl_r))) hQ
  have hfb : ∀ m', inv Δ lps f m' →
      leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
        rt tc tN sN Q m' := fun m' hm' =>
    defEqCoreFallbacks_ok hmE hs hdI hdE hpf hm' hds0 hdtN' hdsN' hdeqT hdeqS hQ
  dsimp only [leanTcDefEqCoreAfterDelta]
  obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps f m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  let Γp := lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)
  let chkProjB (m1 : Mem 64) : Prop :=
    cTag Γp tN (fun tt m2 =>
      if tt ≠ 11#32 then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m2
      else cTag Γp sN (fun ts m3 =>
        if ts ≠ 11#32 then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m3
        else cGet Γp tN 0#32 (fun tn => cGet Γp sN 0#32 (fun sn =>
          mNameEq Γp pool tn sn (fun neq m4 =>
            if neq = false then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m4
            else cGet Γp tN 1#32 (fun ti => cGet Γp sN 1#32 (fun si =>
              cCall1 Γp "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m5 =>
                if ib = 0#64 then leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m5
                else cGet Γp tN 2#32 (fun te => cGet Γp sN 2#32 (fun se =>
                  cGet Γp tN 0#32 (fun sn2 => cGet Γp tN 1#32 (fun ti2 =>
                  cCall Γp "lean__tc_lazy_delta_proj_reduction" t6 tExpB
                    (rt, tc, te, se, sn2, ti2, ()) (fun (ok, pr, err, ()) m6 =>
                      if ok = false then
                        leanTcDefEqCoreClean Γp rt tc tN sN Q (false, false, err, ()) m6
                      else if pr = true then
                        leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m6
                      else leanTcDefEqCoreFallbacks Γp rt tc tN sN Q m6))))) m5))) m4))) m3) m2) m1
  have hchkProj : ∀ m1, inv Δ lps f m1 → chkProjB m1 := fun m1 hm1 => by
    dsimp only [chkProjB, Γp]
    ecall3 hs.tag_ok Δ lps f tN m1 _ hm1 fun tt m2 hm2 _ _ _ _ _ _ ht11 _ _ _ _ => ?_; dsimp only
    by_cases htt : tt ≠ 11#32
    · rw [ite_eq_left htt]; exact hfb m2 hm2
    · rw [ite_eq_right htt]
      have httEq : tt = 11#32 := Decidable.of_not_not htt
      obtain ⟨sn1, i1, teE, htPEq⟩ := ht11 httEq tNE hdTNE
      ecall3 hs.tag_ok Δ lps f sN m2 _ hm2 fun ts m3 hm3 _ _ _ _ _ _ hs11 _ _ _ _ => ?_; dsimp only
      by_cases hts : ts ≠ 11#32
      · rw [ite_eq_left hts]; exact hfb m3 hm3
      · rw [ite_eq_right hts]
        have htsEq : ts = 11#32 := Decidable.of_not_not hts
        obtain ⟨sn2, i2, seE, hsPEq⟩ := hs11 htsEq sNE hdSNE
        refine hdE.proj_match_after_delta_ok (extSub_stepPrev Γext _) hm3
          (htPEq ▸ hdTNE) (hsPEq ▸ hdSNE) hfb
          fun te se sn2P ti2P m4 hm4 hdte hdse hsnP htiP hsn hi => ?_
        subst hsn; subst hi
        refine cCall_fullRec_fn hbf5 hmemProj
          (rank5_lazyDeltaProj hmE hs hdI hdE hpf (Nat.le_refl f) hm4 hdte hdse hsnP htiP
            (htPEq ▸ htrTN) (hsPEq ▸ htrSN) hdeqT.refl_r hdeqS.refl_r
            fun ok pr err m5 hm5 hpr => ?_); dsimp only
        cases ok
        · simp only [↓reduceIte]; exact hclErr err m5 hm5
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases pr
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfb m5 hm5
          · simp only [↓reduceIte]; exact hclOk m5 hm5 (hpr rfl rfl)
  let chkFvarB (m1 : Mem 64) : Prop :=
    cTag Γp tN (fun tt m2 =>
      if tt ≠ 1#32 then chkProjB m2
      else cTag Γp sN (fun ts m3 =>
        if ts ≠ 1#32 then chkProjB m3
        else cGet Γp tN 0#32 (fun tn => cGet Γp sN 0#32 (fun sn =>
          mNameEq Γp pool tn sn (fun neq m4 =>
            if neq = true then leanTcDefEqCoreClean Γp rt tc tN sN Q (true, true, 0#32, ()) m4
            else chkProjB m4))) m3) m2) m1
  have hchkFvar : ∀ m1, inv Δ lps f m1 → chkFvarB m1 := fun m1 hm1 => by
    dsimp only [chkFvarB, Γp]
    ecall3 hs.tag_ok Δ lps f tN m1 _ hm1 fun tt m2 hm2 _ _ _ _ _ _ _ _ ht1 _ _ => ?_; dsimp only
    by_cases htt : tt ≠ 1#32
    · rw [ite_eq_left htt]; exact hchkProj m2 hm2
    · rw [ite_eq_right htt]
      obtain ⟨id1, htFEq⟩ := ht1 (Decidable.of_not_not htt) tNE hdTNE
      ecall3 hs.tag_ok Δ lps f sN m2 _ hm2 fun ts m3 hm3 _ _ _ _ _ _ _ _ hs1 _ _ => ?_; dsimp only
      by_cases hts : ts ≠ 1#32
      · rw [ite_eq_left hts]; exact hchkProj m3 hm3
      · rw [ite_eq_right hts]
        obtain ⟨id2, hsFEq⟩ := hs1 (Decidable.of_not_not hts) sNE hdSNE
        exact hdE.fvar_after_delta_ok (extSub_stepPrev Γext _) hm3
          (htFEq ▸ hdTNE) (hsFEq ▸ hdSNE) (htFEq ▸ htrTN) (hsFEq ▸ htrSN) hdeqT.refl_r
          hchkProj hclOk
  ecall3 hs.tag_ok Δ lps f tN m _ hm fun tt m1 hm1 _ _ _ _ _ _ _ ht4 _ _ _ => ?_; dsimp only
  by_cases htt : tt ≠ 4#32
  · rw [ite_eq_left htt]; exact hchkFvar m1 hm1
  · rw [ite_eq_right htt]
    obtain ⟨n1, l1, htCEq⟩ := ht4 (Decidable.of_not_not htt) tNE hdTNE
    ecall3 hs.tag_ok Δ lps f sN m1 _ hm1 fun ts m2 hm2 _ _ _ _ _ _ _ hs4 _ _ _ => ?_; dsimp only
    by_cases hts : ts ≠ 4#32
    · rw [ite_eq_left hts]; exact hchkFvar m2 hm2
    · rw [ite_eq_right hts]
      obtain ⟨n2, l2, hsCEq⟩ := hs4 (Decidable.of_not_not hts) sNE hdSNE
      exact hdE.const_after_delta_ok (extSub_stepPrev Γext _) hm2
        (htCEq ▸ hdTNE) (hsCEq ▸ hdSNE) (htCEq ▸ htrTN) (hsCEq ▸ htrSN)
        hdeqT.refl_r ⟨_, hdeqS.refl_r⟩ hclErr hchkFvar hfb hclOk

private theorem defEqCoreAfterBool_ok {env lkenv tc inv den M Γext f}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hpf : TcFullCicAt env lkenv tc inv den M Γext f)
    {Δ lps rt t s tE sE t' s' A Ts Q m} (hm : inv Δ lps f m)
    (hdtE : den.expr t tE) (hdsE : den.expr s sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A) (hsT : env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps (f + 1) m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt tc t s Q m := by
  have hwf := hs.inv_ctx_wf Δ lps f m hm
  have hds0 : denVOf env lkenv lps den.expr Δ s s' := ⟨sE, hdsE, htrS⟩
  have hbf : ∀ {rk'}, rk' ≤ 11 → kBudget M f rk' 0 ≤ kBudget M (f + 1) 0 0 - 1 := fun {rk'} hrk =>
    kBudget_sub1_fuel (Nat.lt_succ_self f) hrk (Nat.zero_le M)
  have hmemPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemLD : lean__tc_lazy_delta_reduction ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hexit : ∀ ok eq err m', inv Δ lps f m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      scopedRecDepthExit tc (fun m'' => Q (ok, eq, err, ()) m'') m' := fun ok eq err m' hm' hr =>
    fullRecDepthExit_inv hs hm' fun m'' hm'' =>
      hQ ok eq err m'' (hs.inv_mono (Nat.le_succ f) hm'') hr
  dsimp only [leanTcDefEqCoreAfterBool]
  refine cCall_fullRec_fn (hbf (by omega)) hmemPI
    (hpf.isDefEqProofIrrel_ok (Nat.le_refl f) hm hdtE hdsE htrT htrS htT ⟨_, hsT⟩
      fun ok piR err m1 hm1 hpi => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]; exact hexit false false err m1 hm1 fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hpi2 : piR ≠ 2#32
    · rw [ite_eq_left hpi2]
      exact hexit true (decide (piR = 1#32)) 0#32 m1 hm1 fun _ hdec =>
        hpi rfl (of_decide_eq_true hdec)
    · rw [ite_eq_right hpi2]
      refine cCall_fullRec_fn (hbf (by omega)) hmemWC
        (hpf.lkWhnfCore_ok (Nat.le_refl f) hm1 ⟨tE, hdtE, htrT⟩ htT fun tN0Raw m2 hm2 htN0 => ?_)
      refine fullAdoptTcRes_inv hs hm2 (fun ec m' hm' => hexit false false ec m' hm'
        fun hc => by cases hc) fun ht0 => ?_
      obtain ⟨tN0', hdtN0, hdeqT0⟩ := htN0 ht0
      refine cCall_fullRec_fn (hbf (by omega)) hmemWC
        (hpf.lkWhnfCore_ok (Nat.le_refl f) hm2 hds0 hsT fun sN0Raw m3 hm3 hsN0 => ?_)
      refine fullAdoptTcRes_inv hs hm3 (fun ec m' hm' => by
        ecall3 hs.dec_ok Δ lps f rt tN0Raw m' _ hm' fun _ m4 hm4 =>
          hexit false false ec m4 hm4 fun hc => by cases hc) fun hs0 => ?_
      obtain ⟨sN0', hdsN0, hdeqS0⟩ := hsN0 hs0
      have hdoDelta : ∀ m4, inv Δ lps f m4 →
          cCall (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
            "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0Raw, sN0Raw, ())
            (fun (tN, sN, dSt, dErr, ()) m5 =>
              cDec1N (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 4 (fun m6 =>
                if dErr ≠ 0#32 then
                  leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                    rt tc tN sN Q (false, false, dErr, ()) m6
                else if dSt ≠ 2#32 then
                  leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                    rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m6
                else leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                  rt tc tN sN Q m6) m5) m4 := fun m4 hm4 => by
        refine cCall_fullRec_fn (hbf (by omega)) hmemLD
          (rank6_lazyDeltaReduction hmE hs hdI hdE hpf (Nat.le_refl f) hm4 hdtN0 hdsN0
            hdeqT0.refl_r hdeqS0.refl_r fun tN sN dSt dErr m5 hm5 hld => ?_)
        refine fullDec1N_inv hs 4 hm5 fun m6 hm6 => ?_
        by_cases herr : dErr ≠ 0#32
        · rw [ite_eq_left herr]
          exact defEqCoreClean_ok hs hm6 (fun hc => by cases hc) hQ
        · rw [ite_eq_right herr]
          obtain ⟨hEq1, hDef2⟩ := hld (Decidable.of_not_not herr)
          by_cases hd2 : dSt ≠ 2#32
          · rw [ite_eq_left hd2]
            exact defEqCoreClean_ok hs hm6 (fun _ hdec => by
              have hEq0 := hEq1 (of_decide_eq_true hdec)
              exact .trans hdeqT0
                (.trans hEq0 (hmE.defeq_cast hwf hdsN0 hds0 (.symm hdeqS0) hEq0.refl_r))) hQ
          · rw [ite_eq_right hd2]
            obtain ⟨tN', sN', hdtN, hdsN, hdeqTN, hdeqSN⟩ := hDef2 (Decidable.of_not_not hd2)
            exact defEqCoreAfterDelta_ok hmE hs hdI hdE hpf hm6 hds0 hdtN hdsN
              (.trans hdeqT0 hdeqTN) (.trans hdeqS0 hdeqSN) hQ
      by_cases hchg : tN0Raw ≠ t ∨ sN0Raw ≠ s
      · rw [ite_eq_left hchg]
        refine cCall_fullRec_fn (hbf (by omega)) hmemQ
          (rank3_quickIsDefEq hmE hs hdE hpf (Nat.le_refl f) hm3 hdtN0 hdsN0 hdeqT0.refl_r
            ⟨_, hdeqS0.refl_r⟩ fun okQ qr errQ m4 hm4 hqr => ?_); dsimp only
        cases okQ
        · simp only [↓reduceIte]
          ecall3 hs.dec_ok Δ lps f rt tN0Raw m4 _ hm4 fun _ m5 hm5 => ?_
          ecall3 hs.dec_ok Δ lps f rt sN0Raw m5 _ hm5 fun _ m6 hm6 =>
            fullDec1N_inv hs 2 hm6 fun m7 hm7 =>
              hexit false false errQ m7 hm7 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          by_cases hq2 : qr ≠ 2#32
          · rw [ite_eq_left hq2]
            ecall3 hs.dec_ok Δ lps f rt tN0Raw m4 _ hm4 fun _ m5 hm5 => ?_
            ecall3 hs.dec_ok Δ lps f rt sN0Raw m5 _ hm5 fun _ m6 hm6 =>
              fullDec1N_inv hs 2 hm6 fun m7 hm7 =>
                hexit true (decide (qr = 1#32)) 0#32 m7 hm7 fun _ hdec => by
                  have hEq0 := hqr rfl (of_decide_eq_true hdec)
                  exact .trans hdeqT0
                    (.trans hEq0 (hmE.defeq_cast hwf hdsN0 hds0 (.symm hdeqS0) hEq0.refl_r))
          · rw [ite_eq_right hq2]; exact hdoDelta m4 hm4
      · rw [ite_eq_right hchg]; exact hdoDelta m3 hm3

/-- **Rank-0 `fuelCut` Step Proof #4 (`lean__tc_is_def_eq_core`):**
- At `k = 0`: `scopedRecDepthEnter` rejects `flV = 0#64` immediately (`ok = false`).
- At `k = f + 1`: `scopedRecDepthEnter` strictly decrements `tc->fuel` to `≤ f`, runs
  `lk_tc_sync_env`, `lean__tc_quick_is_def_eq`, the `Bool.true` eager-reduce shortcut (via
  `lk_tc_whnf`), and `leanTcDefEqCoreAfterBool` (`proof_irrel` -> `whnf_core` -> `lazy_delta` ->
  `const`/`fvar`/`proj` -> `app`/`eta`/`eta_struct`/`string_lit`/`unit_like`) using `hprev f`! -/
theorem fuelCut_isDefEqCore {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv tc inv den M Γext fl')
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨tE, hdtE, htrT⟩ := hdt
  obtain ⟨sE, hdsE, htrS⟩ := hds
  obtain ⟨Ts, hsTs⟩ := hsT
  have hdtV : denVOf env lkenv lps den.expr Δ t t' := ⟨tE, hdtE, htrT⟩
  have hdsV : denVOf env lkenv lps den.expr Δ s s' := ⟨sE, hdsE, htrS⟩
  have hmem : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_core) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_core, leanTcIsDefEqCoreSpec,
    scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err Δ lps k m hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact fullErrCode_inv hs hm fun ec m' hm' => hQ false false ec m' hm' fun hc => by cases hc
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec Δ lps k m hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      ecall3 hs.setErr_ok Δ lps k 14#32 0#64 0#64 0#64 m _ hm fun m1 hm1 =>
        fullErrCode_inv hs hm1 fun ec m' hm' => hQ false false ec m' hm' fun hc => by cases hc
    · rw [ite_eq_right hult]
      have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecall3 hs.setErr_ok Δ lps k 17#32 0#64 0#64 0#64 m _ hm fun m1 hm1 =>
          fullErrCode_inv hs hm1 fun ec m' hm' => hQ false false ec m' hm' fun hc => by cases hc
      · rw [ite_eq_right hfl0]; intro m0 hm0
        have hflpos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        cases k with
        | zero => omega
        | succ f =>
          have hff : f < fl := by omega
          have hpf := hprev f hff
          have hm0f : inv Δ lps f m0 := hs.inv_mono (by omega) (hokR hultT hfl0 m0 hm0)
          have hbf3 : kBudget M f 3 0 ≤ kBudget M (f + 1) 0 0 - 1 :=
            kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
          have hexit : ∀ ok eq err m', inv Δ lps f m' →
              (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
              scopedRecDepthExit tc (fun m'' => Q (ok, eq, err, ()) m'') m' :=
            fun ok eq err m' hm' hr => fullRecDepthExit_inv hs hm' fun m'' hm'' =>
              hQ ok eq err m'' (hs.inv_mono (Nat.le_succ f) hm'') hr
          have hafterBool : ∀ m', inv Δ lps f m' →
              leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc t s Q m' := fun m' hm' =>
            defEqCoreAfterBool_ok hmE hs hdI hdE hpf hm' hdtE hdsE htrT htrS htT hsTs hQ
          ecall3 hs.syncEnv_ok Δ lps f m0 _ hm0f fun m1 hm1 _ => ?_
          refine cCall_fullRec_fn hbf3 hmemQ
            (rank3_quickIsDefEq hmE hs hdE hpf (Nat.le_refl f) hm1 hdtV hdsV htT ⟨_, hsTs⟩
              fun ok r err m2 hm2 hr => ?_); dsimp only
          cases ok
          · simp only [↓reduceIte]; exact hexit false false err m2 hm2 fun hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            by_cases hr2 : r ≠ 2#32
            · rw [ite_eq_left hr2]
              exact hexit true (decide (r = 1#32)) 0#32 m2 hm2 fun _ hdec =>
                hr rfl (of_decide_eq_true hdec)
            · rw [ite_eq_right hr2]
              have hchkBool : ∀ m3, inv Δ lps f m3 →
                  cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                    "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m4 =>
                      if bs = 0#32 then
                        leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                          rt tc t s Q m4
                      else cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                        "lk_tc_whnf" t2 i64 (tc, t, ()) (fun wtRaw =>
                          mAdoptTcRes (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                            rt tc wtRaw
                            (fun ec => scopedRecDepthExit tc
                              (fun m' => Q (false, false, ec, ()) m'))
                            (fun wt => cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                              "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m5 =>
                                if bwt ≠ 0#32 then
                                  cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt wt
                                    (scopedRecDepthExit tc (fun m' => Q (true, true, 0#32, ()) m'))
                                    m5
                                else cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt wt
                                  (leanTcDefEqCoreAfterBool
                                    (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                    rt tc t s Q) m5))) m4) m3 := fun m3 hm3 => by
                ecall3 hs.isBoolTrue_sound Δ lps f s m3 _ hm3 fun bs m4 hm4 hbs => ?_; dsimp only
                by_cases hbs0 : bs = 0#32
                · rw [ite_eq_left hbs0]; exact hafterBool m4 hm4
                · rw [ite_eq_right hbs0]
                  have hsTrue : s' = vBoolCtor true := hbs hbs0 s' hdsV
                  refine cCall_fullRec_fn hbf3 hmemW
                    (hpf.lkWhnf_ok (Nat.le_refl f) hm4 hdtV htT fun wtRaw m5 hm5 hwt => ?_)
                  refine fullAdoptTcRes_inv hs hm5
                    (fun ec m' hm' => hexit false false ec m' hm' fun hc => by cases hc)
                    fun hwt0 => ?_
                  obtain ⟨wt', hdwt, hdeqWt⟩ := hwt hwt0
                  ecall3 hs.isBoolTrue_sound Δ lps f wtRaw m5 _ hm5 fun bwt m6 hm6 hbwt => ?_
                  dsimp only
                  by_cases hbwt0 : bwt ≠ 0#32
                  · rw [ite_eq_left hbwt0]
                    have hwtTrue : wt' = vBoolCtor true := hbwt hbwt0 wt' hdwt
                    ecall3 hs.dec_ok Δ lps f rt wtRaw m6 _ hm6 fun _ m7 hm7 =>
                      hexit true true 0#32 m7 hm7 fun _ _ => by
                        rw [hsTrue, ← hwtTrue]; exact hdeqWt
                  · rw [ite_eq_right hbwt0]
                    ecall3 hs.dec_ok Δ lps f rt wtRaw m6 _ hm6 fun _ m7 hm7 => hafterBool m7 hm7
              ecall3 hs.hasFvar_ok Δ lps f t m2 _ hm2 fun (hfv, ()) m3 hm3 => ?_; dsimp only
              by_cases hfv0 : hfv ≠ 0#32
              · rw [ite_eq_left hfv0]
                obtain ⟨er, Rer, hmer, _⟩ := hs.inv_eager Δ lps f m3 hm3
                refine ⟨er, Rer, hmer, ?_⟩; dsimp only
                by_cases her : er ≠ 0#32
                · rw [ite_eq_left her]; exact hchkBool m3 hm3
                · rw [ite_eq_right her]; exact hafterBool m3 hm3
              · rw [ite_eq_right hfv0]; exact hchkBool m3 hm3

/-! ## 4. Master Well-Founded Mutual Induction (`lkTcFullCic_ind`, ZERO `TcCicCalleeSound`!) -/

/-- **Master Well-Founded Mutual Induction (`lkTcFullCic_ind`):**
Eliminates Wave 4c's cyclic `EngineWpCore2.TcCicCalleeSound` hypothesis across the unified
`102/102` cyclic module `lkTcFullRecMod` for EVERY fuel bound `fl : Nat` by strong induction on
`fl` (`Nat.strongRecOn`) and exact topological DAG rank `0..11`, parameterized transparently over
`TcEnvMeta`, `TcLowerCicInv`, `TcLowerDeepInv`, and `TcLowerDefEqInv`! -/
theorem lkTcFullCic_ind {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext) :
    ∀ fl : Nat, TcFullCicAt env lkenv tc inv den M Γext fl := by
  intro fl
  induction fl using Nat.strongRecOn with
  | ind fl ih =>
    have hcut : TcFuelCutAt env lkenv tc inv den M Γext fl :=
      { inferTypeCore_ok := fun hk hm hd hpre hQ =>
          fuelCut_inferTypeCore hmE hs hdI ih hk hm hd hpre hQ
        whnfCoreCached_ok := fun hk hm hd heT hQ =>
          fuelCut_whnfCoreCached hs hdI ih hk hm hd heT hQ
        isDefEqCore_ok := fun hk hm hdt hds htT hsT hQ =>
          fuelCut_isDefEqCore hmE hs hdI hdE ih hk hm hdt hds htT hsT hQ }
    exact tcFullCicAt_of_cut hmE hs hdI hdE hcut ih

end

private theorem lkTcFullCic3_std3_bundle : True := by
  let _ := @rank2_lkInfer_lt; let _ := @rank2_lkInfer; let _ := @rank2_lkCheck
  let _ := @rank2_lkWhnfCore; let _ := @rank2_lkIsDefEq; let _ := @rank4_lkEnsureSortCore
  let _ := @rank4_lkEnsurePiCore; let _ := @rank6_lkIsProp_lt; let _ := @rank6_lkIsProp
  let _ := @rank7_isUnitLike; let _ := @rank4_lkReduceProjCore; let _ := @rank5_lkReduceNat
  let _ := @tcFullCicAt_of_cut; let _ := @rank2_isDefEqBinding; let _ := @rank2_isDefEqApp
  let _ := @rank2_isDefEqArgs; let _ := @rank3_quickIsDefEq; let _ := @rank10_etaExpandIota
  let _ := @rank11_tryEtaExpansion; let _ := @rank5_tryEtaStruct; let _ := @rank4_lazyDeltaStep
  let _ := @rank5_lazyDeltaProj; let _ := @rank6_lazyDeltaReduction
  let _ := @fuelCut_isDefEqCore; let _ := @lkTcFullCic_ind
  trivial

#assert_std3 lkTcFullCic3_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
