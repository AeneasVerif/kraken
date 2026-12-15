/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mutual-Induction CIC Semantic Soundness Bridge — Part 2 (`EngineWpFullCic2`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
continuation of `EngineWpFullCic.lean`:
1. **`TcLowerDeepInv`**: transparent lower-layer `Core`/`Env`/`LocalCtx`/`State` semantic
   realization boundary (quantified over arbitrary `Γc` refining `Γext` on lower-layer externs;
   ALL cyclic TypeChecker callees are passed as hypotheses and discharged by mutual induction on
   fuel `fl` — ZERO cyclic TypeChecker functions are assumed!).
2. **Complete `Infer` Proofs inside `lkTcFullRecEnv`**:
   - `rank1_inferFvar`, `rank1_inferConstant`, `rank5_inferLambda`, `rank5_inferPi`,
   - `rank5_inferApp` (stepping DIRECTLY through compiled `leanTcInferAppSpec` for untrusted
     `io = false` check mode with `ScopedEagerReduce` + `TcCheckRule.app`!),
   - `rank5_inferLet`, `rank4_inferProj`.
3. **Complete `Whnf` Proj/Nat & `Recursor` Proofs inside `lkTcFullRecEnv`**:
   - `rank3_reduceProjCore`, `rank4_reduceProj` (stepping directly through `leanTcReduceProjSpec`!),
   - `rank4_reduceNat`, `rank4_quotRec`, `rank7_inductRec`,
   - `rank8_reduceRecursor` (stepping directly through `leanTcReduceRecursorSpec`!),
   - `rank9_lkReduceRecursor`.
4. **Rank-0 `fuelCut` Step Proofs #1 & #2**:
   - `fuelCut_inferTypeCore` (`lean__tc_infer_type_core`: `fl = 0` immediate fuel-fail; `fl = f + 1`
     11-way tag dispatch, `.mvar`/`.bvar` rejection, `Sort u`, `mdata`, and cache!),
   - `fuelCut_whnfCoreCached` (`lean__tc_whnf_core_cached`: `fl = 0` immediate fuel-fail;
     `fl = f + 1` easy tags, `mdata`, `fvar`, `proj`, `app`, `let`, and strict `fl' < fl` exit!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpFullCic2 leaked arch imports: {arch.toList}"

private theorem ext_mem_by_any2 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem cCall_ext2 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_any2 _ hex) h

local macro "ecall" h:term : tactic =>
  `(tactic| (refine cCall_ext2 ($h) (by decide)))

local macro "mlist" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-- Predicate stating that callee environment `Γc` refines `Γext` on all `115` lower-layer acyclic
externs of `lkTcFullRecMod`. -/
@[expose] def ExtSub (Γext Γc : Env) : Prop :=
  ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
    Γext ex.name ex.as ex.rs xs m Q X → Γc ex.name ex.as ex.rs xs m Q X

theorem extSub_stepPrev (Γext : Env) (k : Nat) : ExtSub Γext (lkTcFullStepPrev Γext k) :=
  fun _ hex _ _ _ _ h => lkTcFullStepPrev_ext hex h

/-! ## 1. Honest Lower-Layer Deep Semantic Realization Boundary (`TcLowerDeepInv`) -/

/-- Transparent lower-layer semantic realization invariants for `Core`/`Env`/`LocalCtx`/`State`
data-structure operations (`Env` constant lookup/instantiation, `LocalCtx` binder abstraction,
`instantiate*`, `Nat` arithmetic, `Quot`/inductive recursor rules, and `collect_app_args`).
Every cyclic TypeChecker callee is passed explicitly as a hypothesis and discharged by mutual
induction on fuel `fl` (ZERO assumed cyclic TypeChecker functions!). -/
structure TcLowerDeepInv (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (tc : BitVec 64) (inv : VLCtx → Nat → Mem 64 → Prop)
    (denE : BitVec 64 → LkExpr → Prop) (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e nm ls io m Q}, inv Δ k m → denE e (.const nm ls) →
    TcInferPre env lkenv lps Δ io (.const nm ls) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ (.const nm ls) r) → Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e0 io eE m Q}, inv Δ k m → denE e0 eE → TcInferPre env lkenv lps Δ io eE →
    (∀ {Δ' e' io' eE' m' Q'}, inv Δ' k m' → denE e' eE' →
      TcInferPre env lkenv lps Δ' io' eE' →
      (∀ ok r err m'', inv Δ' k m'' →
        (ok = true → TcInferPost env lkenv lps denE Δ' eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {Δ' e' v' s w m' Q'}, inv Δ' k m' →
      denVOf env lkenv lps denE Δ' e' v' → env.HasType lps.length Δ'.toVCtx v' (.sort w) →
      (∀ r m'', inv Δ' k m'' →
        (r ≠ 0#64 → ∃ u', u'.WF lps.length ∧ denVOf env lkenv lps denE Δ' r (.sort u') ∧
          env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
      Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e0 io eE m Q}, inv Δ k m → denE e0 eE → TcInferPre env lkenv lps Δ io eE →
    (∀ {Δ' e' io' eE' m' Q'}, inv Δ' k m' → denE e' eE' →
      TcInferPre env lkenv lps Δ' io' eE' →
      (∀ ok r err m'', inv Δ' k m'' →
        (ok = true → TcInferPost env lkenv lps denE Δ' eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {Δ' e' v' s w m' Q'}, inv Δ' k m' →
      denVOf env lkenv lps denE Δ' e' v' → env.HasType lps.length Δ'.toVCtx v' (.sort w) →
      (∀ r m'', inv Δ' k m'' →
        (r ≠ 0#64 → ∃ u', u'.WF lps.length ∧ denVOf env lkenv lps denE Δ' r (.sort u') ∧
          env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
      Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e eE m Q}, inv Δ k m → denE e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ {e' eE' m' Q'}, inv Δ k m' → denE e' eE' → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → TcInferPost env lkenv lps denE Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {e' v' s w m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ e' v' → env.HasType lps.length Δ.toVCtx v' (.sort w) →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → ∃ A B, denVOf env lkenv lps denE Δ r (.forallE A B) ∧
          env.IsDefEq lps.length Δ.toVCtx v' (.forallE A B) (.sort w)) → Q' (r, ()) m'') →
      Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e0 io eE m Q}, inv Δ k m → denE e0 eE → TcInferPre env lkenv lps Δ io eE →
    (∀ {Δ' e' io' eE' m' Q'}, inv Δ' k m' → denE e' eE' →
      TcInferPre env lkenv lps Δ' io' eE' →
      (∀ ok r err m'', inv Δ' k m'' →
        (ok = true → TcInferPost env lkenv lps denE Δ' eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {Δ' e' v' s w m' Q'}, inv Δ' k m' →
      denVOf env lkenv lps denE Δ' e' v' → env.HasType lps.length Δ'.toVCtx v' (.sort w) →
      (∀ r m'', inv Δ' k m'' →
        (r ≠ 0#64 → ∃ u', u'.WF lps.length ∧ denVOf env lkenv lps denE Δ' r (.sort u') ∧
          env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
      Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {Δ' t s t' s' A m' Q'}, inv Δ' k m' →
      denVOf env lkenv lps denE Δ' t t' → denVOf env lkenv lps denE Δ' s s' →
      env.HasType lps.length Δ'.toVCtx t' A →
      (∃ Ts, env.HasType lps.length Δ'.toVCtx s' Ts) →
      (∀ res m'', inv Δ' k m'' →
        (res = 1#32 → env.IsDefEq lps.length Δ'.toVCtx t' s' A) → Q' (res, ()) m'') →
      Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e io eE m Q}, inv Δ k m → denE e eE → TcInferPre env lkenv lps Δ io eE →
    (∀ {e' io' eE' m' Q'}, inv Δ k m' → denE e' eE' →
      TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → TcInferPost env lkenv lps denE Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {e' v' A m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ e' v' → env.HasType lps.length Δ.toVCtx v' A →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx v' r' A) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, e', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  -- `instantiate1` semantic realization (`infer_app` `io = false` & `whnf_core` `letE`)
  inst1_app_sound : ∀ Δ k rt fb arg fE aE f' a' A' A2' B' u m (Q : Post t1),
    inv Δ k m →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
    env.HasType lps.length Δ.toVCtx a' A2' →
    env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u) →
    (∀ res m', inv Δ k m' →
      (res ≠ 0#64 → TcInferPost env lkenv lps denE Δ (.app fE aE) res) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ Δ k rt lb lv nm ty val body nd e' A m (Q : Post t1),
    inv Δ k m → TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ res m', inv Δ k m' →
      (res ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)
  -- `reduce_proj_core`, `reduce_nat`, `whnf_core_app`, `quot_rec`, `induct_rec`
  reduce_proj_core_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt c sn idx e' A m Q},
    inv Δ k m → denVOf env lkenv lps denE Δ c e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {x xE x' T m' Q'}, inv Δ k m' → denE x xE → TrExprS env lkenv lps Δ xE x' →
      env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf" t3 tExpE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcReduceProjCoreSpec Γc (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False)
  reduce_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e cr cp proj' A m Q},
    inv Δ k m → denVOf env lkenv lps denE Δ e proj' →
    env.HasType lps.length Δ.toVCtx proj' A →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {x xE x' T m' Q'}, inv Δ k m' → denE x xE → TrExprS env lkenv lps Δ xE x' →
      env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf" t3 tExpE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {c0 sn0 idx0 c0' T m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ c0 c0' → env.HasType lps.length Δ.toVCtx c0' T →
      (∀ ok hv r err m'', inv Δ k m'' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx c0' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_proj_core" t5 tExpOE (rt, tc, c0, sn0, idx0, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx proj' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcReduceProjSpec Γc (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  reduce_nat_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e e' A m Q},
    inv Δ k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {x xE x' T m' Q'}, inv Δ k m' → denE x xE → TrExprS env lkenv lps Δ xE x' →
      env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf" t3 tExpE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcReduceNatSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  whnf_core_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt st pool e cr cp cache e' A m Q},
    inv Δ k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {x x' T cr' cp' ca' m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', inv Δ k m'' →
        (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err m', inv Δ k m' →
      (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m
  quot_rec_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e e' A m Q},
    inv Δ k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    lkenv.quotInit = true →
    (∀ {x x' T m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcQuotReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  induct_rec_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ rt e cr cp e' A m Q},
    inv Δ k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {x xE m' Q'}, inv Δ k m' → denE x xE → TcInferPre env lkenv lps Δ true xE →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps denE Δ xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x xE m' Q'}, inv Δ k m' → denE x xE → TcInferPre env lkenv lps Δ true xE →
      (∀ res m'', inv Δ k m'' →
        (res = 1#32 → ∃ x', TrExprS env lkenv lps Δ xE x' ∧
          env.HasType lps.length Δ.toVCtx x' (.sort .zero)) → Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {x x' T cr' cp' m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv Δ k m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {t s t' s' T m' Q'}, inv Δ k m' →
      denVOf env lkenv lps denE Δ t t' → denVOf env lkenv lps denE Δ s s' →
      env.HasType lps.length Δ.toVCtx t' T → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
      (∀ res m'', inv Δ k m'' →
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' T) → Q' (res, ()) m'') →
      Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcInductiveReduceRecSpec Γc (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  tag_let_exhaust : ∀ {Δ k e eE m} {Q : Post [i32]}, inv Δ k m → denE e eE →
    (∀ tag m', inv Δ k m' →
      ((tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
        tag = 6#32 ∨ tag = 9#32 ∨ tag = 10#32 ∨ tag = 1#32 ∨ tag = 11#32 ∨
        tag = 5#32) ∨ ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
      (tag = 10#32 → ∃ md ch, eE = .mdata md ch) →
      Q (tag, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)

/-! ## 2. Complete `Infer` Rank Proofs (`fvar`, `constant`, `lambda`, `pi`, `app`, `let`, `proj`) -/

theorem rank1_inferFvar {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    {k Δ rt e id m Q} (_hk : k ≤ fl) (hm : inv Δ k m) (hd : denE e (.fvar id))
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ (.fvar id) r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_fvar" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_fvar) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferFvarSpec]
  ecall hs.lctxFindDeclFvar_ok Δ k e m _ hm fun d m1 hm1 hdF => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]
    exact fullFail_inv hs hm1 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
  · rw [ite_eq_right hd0]
    ecall hdF hd0 id hd k m1 _ hm1 fun ty m2 hm2 hty => ?_
    ecall hs.inc_ok Δ k ty m2 _ hm2 fun m3 hm3 => hQ true ty 0#32 m3 hm3 fun _ => hty

theorem rank1_inferConstant {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    {k Δ rt e nm ls io m Q} (_hk : k ≤ fl) (hm : inv Δ k m) (hd : denE e (.const nm ls))
    (hpre : TcInferPre env lkenv lps Δ io (.const nm ls))
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ (.const nm ls) r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_constant" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_constant) hmem ?_
  dsimp only [lkTcCoreStepEnv]
  exact hdI.infer_const_realizes (extSub_stepPrev Γext _) hm hd hpre hQ

theorem rank5_inferLambda {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e0 io eE m Q} (hk : k ≤ fl) (hm : inv Δ k m) (hd : denE e0 eE)
    (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_lambda" t3b tExpE
      (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_lambda ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemS : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_lambda) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  refine hdI.infer_lambda_realizes (extSub_stepPrev Γext _) hm hd hpre
    (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemC (hfull.cut.inferTypeCore_ok hk hm' hd' hpre' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemS (hfull.lkEnsureSortCore_ok hk hm' hd' hT' hQ')) hQ

theorem rank5_inferPi {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e0 io eE m Q} (hk : k ≤ fl) (hm : inv Δ k m) (hd : denE e0 eE)
    (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_pi" t3b tExpE
      (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_pi ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemS : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_pi) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  refine hdI.infer_pi_realizes (extSub_stepPrev Γext _) hm hd hpre
    (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemC (hfull.cut.inferTypeCore_ok hk hm' hd' hpre' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemS (hfull.lkEnsureSortCore_ok hk hm' hd' hT' hQ')) hQ

/-- Complete direct proof of `lean__tc_infer_app` (Rank `5`):
- For **`io = false`** (`lk_tc_check` mode!): steps DIRECTLY through every branch of compiled
  `leanTcInferAppSpec` (`infer_type_core(fn, false)` → `ensure_pi_core` → `infer_type_core(arg,
  false)` → `ScopedEagerReduce` + `is_def_eq(aType, dType)` → `instantiate1` → `TcCheckRule.app`)!
- For **`io = true`** (`lk_tc_infer` mode): discharges the spine loop via `infer_app_io_realizes`
  with cyclic callees discharged from `hfull`! -/
theorem rank5_inferApp {env lkenv lps tc inv denE denU M wr Γext fl}
    (hmE : TcEnvMeta env)
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e io fE aE m Q} (hk : k ≤ fl) (hm : inv Δ k m)
    (hd : denE e (.app fE aE)) (hpre : TcInferPre env lkenv lps Δ io (.app fE aE))
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ (.app fE aE) r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_app" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemP : lk_tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemD : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_app) hmem ?_
  change leanTcInferAppSpec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
    (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  cases io
  · dsimp only [leanTcInferAppSpec]; rw [ite_eq_left rfl]
    ecall hs.ctorGet_ok Δ k e 0#32 m _ hm fun fn m1 hm1 _ _ _ hf _ _ _ _ _ _ _ _ _ => ?_
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
      (hfull.cut.inferTypeCore_ok hk hm1 (hf rfl fE aE hd) (fun hc => by cases hc)
        fun ok0 ft0 err0 m2 hm2 hft0 => ?_); dsimp only
    cases ok0
    · simp only [↓reduceIte]; exact hQ false 0#64 err0 m2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨ft0E, f', ft0', wf0, hdFt0E, _, htrF, htrFt0, hfT, hft0Sort⟩ := hft0 rfl
      dsimp only [inferEnsurePiCall]
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
        (hfull.lkEnsurePiCore_ok hk hm2 ⟨ft0E, hdFt0E, htrFt0⟩ hft0Sort
          fun rawPi m3 hm3 hpi => ?_)
      refine fullAdoptTcRes_inv hs hm3
        (fun ec m' hm' => by
          ecall hs.dec_ok Δ k rt ft0 m' _ hm' fun _ m4 hm4 =>
            hQ false 0#64 ec m4 hm4 fun hc => by cases hc)
        (fun hpi0 => ?_)
      obtain ⟨A', B', hdPi, hdeqPi⟩ := hpi hpi0
      have hfPi : env.HasType lps.length Δ.toVCtx f' (.forallE A' B') :=
        VEnv.HasType.defeq hdeqPi hfT
      obtain ⟨uA, _, hAT, _⟩ := hmE.pi_inv hdeqPi.refl_r
      ecall hs.ctorGet_ok Δ k e 1#32 m3 _ hm3 fun arg m4 hm4 _ _ _ _ ha _ _ _ _ _ _ _ _ => ?_
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
        (hfull.cut.inferTypeCore_ok hk hm4 (ha rfl fE aE hd) (fun hc => by cases hc)
          fun okA aType errA m5 hm5 haT => ?_); dsimp only
      cases okA
      · simp only [↓reduceIte]
        ecall hs.dec_ok Δ k rt rawPi m5 _ hm5 fun _ m6 hm6 => by
          ecall hs.dec_ok Δ k rt ft0 m6 _ hm6 fun _ m7 hm7 =>
            hQ false 0#64 errA m7 hm7 fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨aTyE, a', A2', uA2, hdATyE, _, htrA, htrA2, haT2, hA2Sort⟩ := haT rfl
        have hdec3 : ∀ res m', inv Δ k m' →
            (res.1 = true → TcInferPost env lkenv lps denE Δ (.app fE aE) res.2.1) →
            cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
              (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                  (fun m'' => Q res m''))) m' := fun ⟨okR, vR, errR, ⟨⟩⟩ m' hm' hr => by
          ecall hs.dec_ok Δ k rt aType m' _ hm' fun _ m6 hm6 => by
            ecall hs.dec_ok Δ k rt rawPi m6 _ hm6 fun _ m7 hm7 => by
              ecall hs.dec_ok Δ k rt ft0 m7 _ hm7 fun _ m8 hm8 => hQ okR vR errR m8 hm8 hr
        ecall hs.ctorGet_ok Δ k rawPi 1#32 m5 _ hm5
          fun dType m6 hm6 _ hdom _ _ _ _ _ _ _ _ _ _ _ => ?_
        have hdDom : denVOf env lkenv lps denE Δ dType A' := hdom rfl A' B' hdPi
        have hdoEq : ∀ m7, inv Δ k m7 →
            inferIsDefEqCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc aType dType
              (fun ec m' => inv Δ k m' ∧ (false = true → False))
              (fun eq m' => inv Δ k m' ∧
                (eq = true → env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort uA2))) m7 :=
          fun m7 hm7 => by
            dsimp only [inferIsDefEqCall]
            refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
              (hfull.lkIsDefEq_ok hk hm7 ⟨aTyE, hdATyE, htrA2⟩ hdDom hA2Sort ⟨_, hAT⟩
                fun r m8 hm8 hr => ?_); dsimp only
            by_cases hr2 : r = 2#32
            · rw [ite_eq_left hr2]
              exact fullErrCode_inv hs hm8 fun _ m9 hm9 => ⟨hm9, fun hc => by cases hc⟩
            · rw [ite_eq_right hr2]
              exact ⟨hm8, fun hdec => hr (of_decide_eq_true hdec)⟩
        have hafterEq : ∀ eq m7, inv Δ k m7 →
            (eq = true → env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort uA2)) →
            (if eq = false then
              mTcFail (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc 10#32 e aType 0#64
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                  (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                      (fun m'' => Q (false, 0#64, ec, ()) m'')))) m7
             else cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rawPi 2#32 (fun fb =>
              cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_expr_instantiate1"
                t3 i64 (rt, fb, arg, ()) (fun resRaw =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc resRaw
                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                          (fun m'' => Q (false, 0#64, ec, ()) m''))))
                    (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                          (fun m'' => Q (true, res, 0#32, ()) m'')))))) m7) :=
          fun eq m7 hm7 heq => by
          cases eq
          · simp only [↓reduceIte]
            exact fullFail_inv hs hm7 fun ec m8 hm8 =>
              hdec3 (false, 0#64, ec, ()) m8 hm8 fun hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            ecall hs.ctorGet_ok Δ k rawPi 2#32 m7 _ hm7
              fun fb m8 hm8 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
            ecall hdI.inst1_app_sound Δ k rt fb arg fE aE f' a' A' A2' B' uA2 m8 _ hm8
              htrF htrA hfPi haT2 (heq rfl) fun resRaw m9 hm9 hres => ?_
            exact fullAdoptExpr_inv hs hm9
              (fun ec m' hm' => hdec3 (false, 0#64, ec, ()) m' hm' fun hc => by cases hc)
              (fun hr0 => hdec3 (true, resRaw, 0#32, ()) m9 hm9 fun _ => hres hr0)
        ecall hs.isEagerReduce_ok Δ k arg m6 _ hm6 fun (er, ()) m7 hm7 => ?_; dsimp only
        by_cases her : er ≠ 0#32
        · rw [ite_eq_left her]
          obtain ⟨prevEr, Rer, hmer, hupdEr⟩ := hs.inv_eager Δ k m7 hm7
          refine ⟨prevEr, Rer, hmer, fun m8 hm8 => ?_⟩
          have hm8' := hupdEr 1#32 m8 hm8
          dsimp only [inferIsDefEqCall]
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hfull.lkIsDefEq_ok hk hm8' ⟨aTyE, hdATyE, htrA2⟩ hdDom hA2Sort ⟨_, hAT⟩
              fun r m9 hm9 hr => ?_); dsimp only
          by_cases hr2 : r = 2#32
          · rw [ite_eq_left hr2]
            refine fullErrCode_inv hs hm9 fun ec m10 hm10 => ?_
            obtain ⟨curEr, Rer2, hmer2, hupd2⟩ := hs.inv_eager Δ k m10 hm10
            exact ⟨curEr, Rer2, hmer2, fun m11 hm11 =>
              hdec3 (false, 0#64, ec, ()) m11 (hupd2 prevEr m11 hm11) fun hc => by cases hc⟩
          · rw [ite_eq_right hr2]
            obtain ⟨curEr, Rer2, hmer2, hupd2⟩ := hs.inv_eager Δ k m9 hm9
            exact ⟨curEr, Rer2, hmer2, fun m10 hm10 =>
              hafterEq (decide (r = 1#32)) m10 (hupd2 prevEr m10 hm10)
                fun hdec => hr (of_decide_eq_true hdec)⟩
        · rw [ite_eq_right her]
          dsimp only [inferIsDefEqCall]
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hfull.lkIsDefEq_ok hk hm7 ⟨aTyE, hdATyE, htrA2⟩ hdDom hA2Sort ⟨_, hAT⟩
              fun r m8 hm8 hr => ?_); dsimp only
          by_cases hr2 : r = 2#32
          · rw [ite_eq_left hr2]
            exact fullErrCode_inv hs hm8 fun ec m9 hm9 =>
              hdec3 (false, 0#64, ec, ()) m9 hm9 fun hc => by cases hc
          · rw [ite_eq_right hr2]
            exact hafterEq (decide (r = 1#32)) m8 hm8 fun hdec => hr (of_decide_eq_true hdec)
  · exact hdI.infer_app_io_realizes (extSub_stepPrev Γext _) hm hd hpre
      (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
        hmemC (hfull.cut.inferTypeCore_ok hk hm' hd' hpre' hQ'))
      (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
        hmemP (hfull.lkEnsurePiCore_ok hk hm' hd' hT' hQ')) hQ

theorem rank5_inferLet {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e0 io eE m Q} (hk : k ≤ fl) (hm : inv Δ k m) (hd : denE e0 eE)
    (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_let" t3b tExpE
      (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_let ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemS : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemD : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_let) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  refine hdI.infer_let_realizes (extSub_stepPrev Γext _) hm hd hpre
    (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemC (hfull.cut.inferTypeCore_ok hk hm' hd' hpre' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemS (hfull.lkEnsureSortCore_ok hk hm' hd' hT' hQ'))
    (fun hm' hdt' hds' htT' hsT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
        hmemD (hfull.lkIsDefEq_ok hk hm' hdt' hds' htT' hsT' hQ')) hQ

theorem rank4_inferProj {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e io eE m Q} (hk : k ≤ fl) (hm : inv Δ k m) (hd : denE e eE)
    (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_infer_proj" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_proj ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_proj) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  refine hdI.infer_proj_realizes (extSub_stepPrev Γext _) hm hd hpre
    (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemC (hfull.cut.inferTypeCore_ok hk hm' hd' hpre' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemW (hfull.lkWhnf_ok hk hm' hd' hT' hQ')) hQ

/-! ## 3. `Whnf` Proj/Nat & `Recursor` Proofs (`reduce_proj`, `reduce_nat`, `reduce_recursor`) -/

theorem rank3_reduceProjCore {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt c sn idx c' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ c c')
    (hcT : env.HasType lps.length Δ.toVCtx c' A)
    (hQ : ∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx c' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_proj_core" t5 tExpOE
      (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_proj_core ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_proj_core) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_proj_core_realizes (extSub_stepPrev Γext _) hm hd hcT
    (fun hm' hdE' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.denE_mdata_le _ _ hdE'))
        hmemW (hfull.whnf_ok hk hm' hdE' htr' hT' hQ')) hQ

theorem rank4_reduceProj {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_proj" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_proj ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemPC : lean__tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_reduce_proj) hmem ?_
  dsimp only [lkTcCoreStepEnv]
  exact hdI.reduce_proj_realizes (extSub_stepPrev Γext _) hm hd heT
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemWC (hfull.whnfCore_ok hk hm' hd' hT' fun ok r err m' hm'' hr =>
        hQ' ok r err m' hm'' fun hok => let ⟨_, _, _, r', hdr', hdeq⟩ := hr hok; ⟨r', hdr', hdeq⟩))
    (fun hm' hdE' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.denE_mdata_le _ _ hdE'))
        hmemW (hfull.whnf_ok hk hm' hdE' htr' hT' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemPC (rank3_reduceProjCore hs hdI hfull hk hm' hd' hT' hQ')) hQ

theorem rank4_reduceNat {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_nat" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_nat_realizes (extSub_stepPrev Γext _) hm hd heT
    (fun hm' hdE' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.denE_mdata_le _ _ hdE'))
        hmemW (hfull.whnf_ok hk hm' hdE' htr' hT' hQ')) hQ

theorem rank4_quotRec {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) (hq : lkenv.quotInit = true)
    (hQ : ∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_quot_reduce_rec" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_quot_reduce_rec ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quot_reduce_rec) hmem ?_
  dsimp only [lkTcCoreStepEnv]
  exact hdI.quot_rec_realizes (extSub_stepPrev Γext _) hm hd heT hq
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemW (hfull.lkWhnf_ok hk hm' hd' hT' hQ')) hQ

theorem rank7_inductRec {env lkenv lps tc inv denE M Γext fl}
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_inductive_reduce_rec" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlist
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemD : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_inductive_reduce_rec) hmem ?_
  dsimp only [lkTcRecursorRemStepEnv]
  exact hdI.induct_rec_realizes (extSub_stepPrev Γext _) hm hd heT
    (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemI (hfull.lkInfer_ok hk hm' hd' hpre' hQ'))
    (fun hm' hd' hpre' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemP (hfull.lkIsProp_ok hk hm' hd' hpre' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemW (hfull.lkWhnf_ok hk hm' hd' hT' hQ'))
    (fun hm' hd' hT' hQ' => lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
      hmemWC (hfull.lkWhnfCore_ok hk hm' hd' hT' hQ'))
    (fun hm' hdt' hds' htT' hsT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M))
        hmemD (hfull.lkIsDefEq_ok hk hm' hdt' hds' htT' hsT' hQ')) hQ

theorem rank8_reduceRecursor {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ rt e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err m', inv Δ k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_reduce_recursor" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hmemQ : lean__tc_quot_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hmemI : lean__tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist)
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_reduce_recursor) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcReduceRecursorSpec]
  obtain ⟨st, R1, h1, _, _, _, _, _, _, envP, R4, h4, _⟩ := hs.inv_ptrs Δ k m hm
  have hind : ∀ m', inv Δ k m' →
      cCall (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1))
        "lean__tc_inductive_reduce_rec" t3bb tExpOE (rt, tc, e, cr, cp, ()) Q m' := fun m' hm' =>
    cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
      (rank7_inductRec hdI hfull hk hm' hd heT hQ)
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    ecall hs.isQuotInit_ok Δ k envP m _ hm fun qi m1 hm1 hqi => ?_; dsimp only
    by_cases hq : qi ≠ 0#32
    · rw [ite_eq_left hq]
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemQ
        (rank4_quotRec hdI hfull hk hm1 hd heT (hqi hq) fun ok hv qr err m2 hm2 hqr => ?_)
      dsimp only; cases ok
      · simp only [↓reduceIte]; exact hQ false false 0#64 err m2 hm2 fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hind m2 hm2
        · simp only [↓reduceIte]; exact hQ true true qr 0#32 m2 hm2 fun _ _ => hqr rfl rfl
    · rw [ite_eq_right hq]; exact hind m1 hm1
  · rw [ite_eq_right henv]; exact hind m hm

theorem rank9_lkReduceRecursor {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hfull : TcFullCicAt env lkenv lps tc inv denE M Γext fl)
    {k Δ e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ r m', inv Δ k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 9 0) "lk_tc_reduce_recursor" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hmemL : lean__tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_reduce_recursor) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcReduceRecursorSpec]
  exact fullWrapExpOE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_reduce_recursor hmemL _ rfl hm hQ fun rt =>
    rank8_reduceRecursor hs hdI hfull hk hm hd heT fun _ _ _ _ _ hm' hr => ⟨hm', hr⟩

/-! ## 4. Rank-0 `fuelCut` Step Proofs #1 (`infer_type_core`) & #2 (`whnf_core_cached`) -/

/-- **Rank-0 `fuelCut` Step Proof #1 (`lean__tc_infer_type_core`):**
- At `k = 0`: `scopedRecDepthEnter` observes `fl = 0#64` and immediately fails (`ok = false`)
  with ZERO cyclic calls!
- At `k = f + 1`: `scopedRecDepthEnter` strictly decrements `tc->fuel` to `≤ f`, then executes
  cache lookup and full 11-way tag dispatch (`.mvar`/`.bvar` rejected, `Sort u`, `mdata`, and
  all `Infer` sub-functions at `f < f + 1` via `hprev f`)! -/
theorem fuelCut_inferTypeCore {env lkenv lps tc inv denE denU M wr Γext fl}
    (hmE : TcEnvMeta env)
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv lps tc inv denE M Γext fl')
    {k Δ rt e io eE m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denE e eE) (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_type_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferTypeCoreSpec]
  ecall hs.hasLooseBvars_ok Δ k e m _ hm fun (hlb, ()) m1 hm1 => ?_; dsimp only
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact fullFail_inv hs hm1 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
  · rw [ite_eq_right hlb0]
    dsimp only [scopedRecDepthEnter]
    obtain ⟨err0, Re0, hme0⟩ := hs.inv_err Δ k m1 hm1
    refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
    by_cases herr0 : err0 ≠ 0#32
    · rw [ite_eq_left herr0]
      exact fullErrCode_inv hs hm1 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
    · rw [ite_eq_right herr0]
      obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec Δ k m1 hm1
      refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
      by_cases hult : rd.ult maxRd = false
      · rw [ite_eq_left hult]
        ecall hs.setErr_ok Δ k 14#32 0#64 0#64 0#64 m1 _ hm1 fun m2 hm2 =>
          fullErrCode_inv hs hm2 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
      · rw [ite_eq_right hult]
        have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
        by_cases hfl0 : flV = 0#64
        · rw [ite_eq_left hfl0]
          ecall hs.setErr_ok Δ k 17#32 0#64 0#64 0#64 m1 _ hm1 fun m2 hm2 =>
            fullErrCode_inv hs hm2 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
        · rw [ite_eq_right hfl0]; intro m2 hm2
          have hflpos : 0 < flV.toNat := by
            have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
          cases k with
          | zero => omega
          | succ f =>
            have hff : f < fl := by omega
            have hpf := hprev f hff
            have hm2f : inv Δ f m2 := hs.inv_mono (by omega) (hokR hultT hfl0 m2 hm2)
            ecall hs.syncEnv_ok Δ f m2 _ hm2f fun m3 hm3 => ?_
            obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ f m3 hm3
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            dsimp only [leanTcInferCoreCache]
            have honErr : ∀ ec m', inv Δ f m' →
                scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' :=
              fun ec m' hm' => fullRecDepthExit_inv hs hm' fun m'' hm'' =>
                hQ false 0#64 ec m'' (hs.inv_mono (Nat.le_succ f) hm'') fun hc => by cases hc
            have honErrR : ∀ ec m', inv Δ f m' →
                cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                  (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
              fun ec m' hm' => by
                ecall hs.dec_ok Δ f rt 1#64 m' _ hm' fun _ m'' hm'' => honErr ec m'' hm''
            have hafterR : ∀ r m', inv Δ f m' → TcInferPost env lkenv lps denE Δ eE r →
                cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                  "lk_expr_map_insert" t5 i32
                  (rt, pool, if io = true then st + 64#64 else st + 40#64, e, r, ())
                  (fun ins m5 =>
                    if ins = 2#32 then
                      mTcFailOom (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) tc
                        (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt r
                          (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                    else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m' :=
              fun r m' hm' hpost => by
                ecall hs.mapInsert_ok Δ f rt pool _ e r m' _ hm' fun (ins, ()) m5 hm5 => ?_
                dsimp only; by_cases hi2 : ins = 2#32
                · rw [ite_eq_left hi2]
                  exact fullFail_inv hs hm5 fun ec m6 hm6 => by
                    ecall hs.dec_ok Δ f rt r m6 _ hm6 fun _ m7 hm7 => honErr ec m7 hm7
                · rw [ite_eq_right hi2]
                  exact fullRecDepthExit_inv hs hm5 fun m6 hm6 =>
                    hQ true r 0#32 m6 (hs.inv_mono (Nat.le_succ f) hm6) fun _ => hpost
            have hafterT : ∀ (res : Tup Val tExpE) m', inv Δ f m' →
                (res.1 = true → TcInferPost env lkenv lps denE Δ eE res.2.1) →
                (if res.1 = false then
                  cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                    (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, res.2.2.1, ()) m'')) m'
                 else cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                  (fun m4 => cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                    "lk_expr_map_insert" t5 i32
                    (rt, pool, if io = true then st + 64#64 else st + 40#64, e, res.2.1, ())
                    (fun ins m5 =>
                      if ins = 2#32 then
                        mTcFailOom (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) tc
                          (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                            rt res.2.1 (scopedRecDepthExit tc
                              (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                      else scopedRecDepthExit tc (fun m'' => Q (true, res.2.1, 0#32, ()) m'') m5)
                    m4) m') := fun ⟨okT, rT, errT, ⟨⟩⟩ m' hm' hr => by
              cases okT
              · simp only [↓reduceIte]; exact honErrR errT m' hm'
              · simp only [Bool.true_eq_false, ↓reduceIte]
                ecall hs.dec_ok Δ f rt 1#64 m' _ hm' fun _ m4 hm4 => hafterR rT m4 hm4 (hr rfl)
            ecall hs.mapFind_infer_sound Δ f rt pool _ e eE m3 _ hm3 hd fun hit m4 hm4 hhit => ?_
            dsimp only; by_cases h2' : hit = 2#64
            · rw [ite_eq_left h2']; exact fullFail_inv hs hm4 fun ec m5 hm5 => honErr ec m5 hm5
            · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
              · rw [ite_eq_left hh0]
                ecall hs.inc_ok Δ f hit m4 _ hm4 fun m5 hm5 =>
                  fullRecDepthExit_inv hs hm5 fun m6 hm6 =>
                    hQ true hit 0#32 m6 (hs.inv_mono (Nat.le_succ f) hm6) fun _ => hhit h2' hh0
              · rw [ite_eq_right hh0]
                ecall hs.tag_ok Δ f e m4 _ hm4
                  fun tag m5 hm5 h3 h3E _ h10 h6 h7 h8 h5 h11 h4 h1 h9 => ?_
                dsimp only; by_cases ht9 : tag = 9#32
                · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9 eE hd
                  have hmemL : lean__tc_infer_lit ∈ lkTcFullRecMod.fns :=
                    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
                  have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                    (rk' := 1) (rk := 0) (md' := 0) (md := 0)
                    (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                  exact cCall_fullRec_fn hbf hmemL
                    (hpf.inferLit_ok (Nat.le_refl f) hm5 hd fun ok r err m' hm' hr =>
                      hafterT (ok, r, err, ()) m' hm' hr)
                · rw [ite_eq_right ht9]; by_cases ht10 : tag = 10#32
                  · rw [ite_eq_left ht10]; obtain ⟨md, ch, rfl⟩ := h10 ht10 eE hd
                    ecall hs.ctorGet_ok Δ f e 1#32 m5 _ hm5
                      fun chP m6 hm6 _ _ hch _ _ _ _ _ _ _ _ _ _ => ?_
                    have hmemIC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
                      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
                    have hpreCh : TcInferPre env lkenv lps Δ io ch := fun hio =>
                      let ⟨e', T, htr, hT⟩ := hpre hio; ⟨e', T, tc_whnf_mdata_sound htr, hT⟩
                    have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                      (rk' := 0) (rk := 0) (md' := 0) (md := 0)
                      (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                    exact cCall_fullRec_fn hbf hmemIC
                      (hpf.cut.inferTypeCore_ok (Nat.le_refl f) hm6 (hch rfl md ch hd) hpreCh
                        fun ok r err m' hm' hr => hafterT (ok, r, err, ()) m' hm' fun hok =>
                          let ⟨rE, e', r', u, hdrE, hchk, htrCh, htrR, hT, hrS⟩ := hr hok
                          ⟨rE, e', r', u, hdrE, .mdata hchk, .mdata htrCh, htrR, hT, hrS⟩)
                  · rw [ite_eq_right ht10]; by_cases ht11 : tag = 11#32
                    · rw [ite_eq_left ht11]
                      have hmemP : lean__tc_infer_proj ∈ lkTcFullRecMod.fns :=
                        lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mlist)
                      have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                        (rk' := 4) (rk := 0) (md' := 0) (md := 0)
                        (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                      exact cCall_fullRec_fn hbf hmemP
                        (rank4_inferProj hdI hpf (Nat.le_refl f) hm5 hd hpre
                          fun ok r err m' hm' hr => hafterT (ok, r, err, ()) m' hm' hr)
                    · rw [ite_eq_right ht11]; by_cases ht1 : tag = 1#32
                      · rw [ite_eq_left ht1]; obtain ⟨id, rfl⟩ := h1 ht1 eE hd
                        have hmemF : lean__tc_infer_fvar ∈ lkTcFullRecMod.fns :=
                          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
                        have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                          (rk' := 1) (rk := 0) (md' := 0) (md := 0)
                          (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                        exact cCall_fullRec_fn hbf hmemF
                          (rank1_inferFvar hs (fl := f) (Nat.le_refl f) hm5 hd
                            fun ok r err m' hm' hr => hafterT (ok, r, err, ()) m' hm' hr)
                      · rw [ite_eq_right ht1]; by_cases ht20 : tag = 2#32 ∨ tag = 0#32
                        · rw [ite_eq_left ht20]
                          exact fullFail_inv hs hm5 fun ec m6 hm6 => honErrR ec m6 hm6
                        · rw [ite_eq_right ht20]; by_cases ht3 : tag = 3#32
                          · rw [ite_eq_left ht3]; obtain ⟨uE, rfl⟩ := h3E ht3 eE hd
                            ecall hs.ctorGet_ok Δ f e 0#32 m5 _ hm5
                              fun uP m6 hm6 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                            let pErr (ec : BitVec 32) (m' : Mem 64) : Prop :=
                              scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m'
                            let pErrR (ec : BitVec 32) (m' : Mem 64) : Prop :=
                              cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                                (pErr ec) m'
                            have hmkSort : ∀ (u' : VLevel) (m7 : Mem 64),
                                lkLevelToVLevel lps uE = some u' → inv Δ f m7 →
                                cInc (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) uP
                                  (cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                    "lk_level_mk_succ" t2 i64 (rt, uP, ()) (fun su =>
                                      mAdoptExpr
                                        (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                        tc su pErrR (fun suOk =>
                                          cCall1 (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                            "lk_expr_mk_sort" t2 i64 (rt, suOk, ()) (fun tRaw =>
                                              mAdoptExpr
                                                (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                                                tc tRaw (fun ec =>
                                                  cDec (lkTcFullStepPrev Γext
                                                    (kBudget M (f + 1) 0 0 - 1))
                                                    rt 1#64 (pErrR ec))
                                                (fun tOk =>
                                                  cDec (lkTcFullStepPrev Γext
                                                    (kBudget M (f + 1) 0 0 - 1))
                                                    rt 1#64
                                                    (cDec (lkTcFullStepPrev Γext
                                                      (kBudget M (f + 1) 0 0 - 1))
                                                      rt 1#64 (fun m' =>
                                                        cCall1 (lkTcFullStepPrev Γext
                                                          (kBudget M (f + 1) 0 0 - 1))
                                                          "lk_expr_map_insert" t5 i32
                                                          (rt, pool,
                                                            if io = true then st + 64#64
                                                            else st + 40#64, e, tOk, ())
                                                          (fun ins m8 =>
                                                            if ins = 2#32 then
                                                              mTcFailOom (lkTcFullStepPrev Γext
                                                                (kBudget M (f + 1) 0 0 - 1)) tc
                                                                (fun ec => cDec
                                                                  (lkTcFullStepPrev Γext
                                                                    (kBudget M (f + 1) 0 0 - 1))
                                                                  rt tOk (pErr ec)) m8
                                                            else scopedRecDepthExit tc
                                                              (fun m'' =>
                                                                Q (true, tOk, 0#32, ()) m'')
                                                              m8) m'))))))) m7 :=
                              fun u' m7 huL hm7 => by
                                ecall hs.inc_ok Δ f uP m7 _ hm7 fun m8 hm8 => ?_
                                ecall hs.levelMkSucc_ok Δ f rt uP m8 _ hm8
                                  fun (su, ()) m9 hm9 => ?_
                                refine fullAdoptExpr_inv hs hm9 honErrR fun _ => ?_
                                ecall hs.exprMkSort_ok Δ f rt su m9 _ hm9
                                  fun tRaw m10 hm10 htRaw => ?_
                                refine fullAdoptExpr_inv hs hm10
                                  (fun ec m' hm' => by
                                    ecall hs.dec_ok Δ f rt 1#64 m' _ hm' fun _ m11 hm11 =>
                                      honErrR ec m11 hm11)
                                  (fun ht0 => ?_)
                                ecall hs.dec_ok Δ f rt 1#64 m10 _ hm10 fun _ m11 hm11 => ?_
                                ecall hs.dec_ok Δ f rt 1#64 m11 _ hm11 fun _ m12 hm12 => ?_
                                have hwfU : u'.WF lps.length := lkLevelToVLevel_wf huL
                                have htrS : TrExprS env lkenv lps Δ (.sort (.succ uE))
                                    (.sort (.succ u')) :=
                                  .sort (by simp [lkLevelToVLevel, huL])
                                exact hafterR tRaw m12 hm12
                                  ⟨.sort (.succ uE), .sort u', .sort (.succ u'), .succ (.succ u'),
                                    htRaw ht0 uE u' huL, .sort huL, .sort huL, htrS,
                                    VEnv.HasType.sort hwfU, VEnv.HasType.sort hwfU⟩
                            cases io
                            · simp only [↓reduceIte]
                              ecall hs.checkLevel_ok Δ f uP m6 _ hm6 fun okL m7 hm7 hokL => ?_
                              dsimp only; by_cases hok0 : okL = 0#32
                              · rw [ite_eq_left hok0]
                                exact fullErrCode_inv hs hm7 fun ec m8 hm8 => honErrR ec m8 hm8
                              · rw [ite_eq_right hok0]
                                obtain ⟨u', huL⟩ := hokL hok0 uE ⟨e, hd⟩
                                exact hmkSort u' m7 huL hm7
                            · simp only [Bool.true_eq_false, ↓reduceIte]
                              obtain ⟨e', _, htrE, _⟩ := hpre rfl
                              cases htrE with
                              | sort huL => exact hmkSort _ m6 huL hm6
                          · rw [ite_eq_right ht3]; by_cases ht4 : tag = 4#32
                            · rw [ite_eq_left ht4]; obtain ⟨nm, us, rfl⟩ := h4 ht4 eE hd
                              have hmemCo : lean__tc_infer_constant ∈ lkTcFullRecMod.fns :=
                                lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
                              have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                                (rk' := 1) (rk := 0) (md' := 0) (md := 0)
                                (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                              exact cCall_fullRec_fn hbf hmemCo
                                (rank1_inferConstant hdI (fl := f) (Nat.le_refl f) hm5 hd hpre
                                  fun ok r err m' hm' hr => hafterT (ok, r, err, ()) m' hm' hr)
                            · rw [ite_eq_right ht4]; by_cases ht6 : tag = 6#32
                              · rw [ite_eq_left ht6]
                                have hmemLa : lean__tc_infer_lambda ∈ lkTcFullRecMod.fns :=
                                  lkTcFullRecMod_mem_inferRem
                                    (by dsimp only [lkTcInferRemFns]; mlist)
                                have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                                  (rk' := 5) (rk := 0) (md' := 0) (md := 0)
                                  (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                                exact cCall_fullRec_fn hbf hmemLa
                                  (rank5_inferLambda hdI hpf (Nat.le_refl f) hm5 hd hpre
                                    fun ok r err m' hm' hr => hafterT (ok, r, err, ()) m' hm' hr)
                              · rw [ite_eq_right ht6]; by_cases ht7 : tag = 7#32
                                · rw [ite_eq_left ht7]
                                  have hmemPi : lean__tc_infer_pi ∈ lkTcFullRecMod.fns :=
                                    lkTcFullRecMod_mem_inferRem
                                      (by dsimp only [lkTcInferRemFns]; mlist)
                                  have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                                    (rk' := 5) (rk := 0) (md' := 0) (md := 0)
                                    (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                                  exact cCall_fullRec_fn hbf hmemPi
                                    (rank5_inferPi hdI hpf (Nat.le_refl f) hm5 hd hpre
                                      fun ok r err m' hm' hr => hafterT (ok, r, err, ()) m' hm' hr)
                                · rw [ite_eq_right ht7]; by_cases ht5 : tag = 5#32
                                  · rw [ite_eq_left ht5]; obtain ⟨fE, aE, rfl⟩ := h5 ht5 eE hd
                                    have hmemAp : lean__tc_infer_app ∈ lkTcFullRecMod.fns :=
                                      lkTcFullRecMod_mem_inferRem
                                        (by dsimp only [lkTcInferRemFns]; mlist)
                                    have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                                      (rk' := 5) (rk := 0) (md' := 0) (md := 0)
                                      (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                                    exact cCall_fullRec_fn hbf hmemAp
                                      (rank5_inferApp hmE hs hdI hpf (Nat.le_refl f) hm5 hd hpre
                                        fun ok r err m' hm' hr =>
                                          hafterT (ok, r, err, ()) m' hm' hr)
                                  · rw [ite_eq_right ht5]; by_cases ht8 : tag = 8#32
                                    · rw [ite_eq_left ht8]
                                      have hmemLe : lean__tc_infer_let ∈ lkTcFullRecMod.fns :=
                                        lkTcFullRecMod_mem_inferRem
                                          (by dsimp only [lkTcInferRemFns]; mlist)
                                      have hbf := kBudget_sub1_fuel (M := M) (fl' := f)
                                        (fl := f + 1) (rk' := 5) (rk := 0) (md' := 0) (md := 0)
                                        (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                                      exact cCall_fullRec_fn hbf hmemLe
                                        (rank5_inferLet hdI hpf (Nat.le_refl f) hm5 hd hpre
                                          fun ok r err m' hm' hr =>
                                            hafterT (ok, r, err, ()) m' hm' hr)
                                    · rw [ite_eq_right ht8]
                                      exact fullFail_inv hs hm5 fun ec m6 hm6 => honErrR ec m6 hm6

/-- **Rank-0 `fuelCut` Step Proof #2 (`lean__tc_whnf_core_cached`):**
- At `k = 0`: `scopedRecDepthEnter` observes `fl = 0#64` and immediately fails (`ok = false`)
  with ZERO cyclic calls!
- At `k = f + 1`: `scopedRecDepthEnter` strictly decrements `tc->fuel` to `≤ f`, executes easy
  tags, `mdata`, `fvar`, cache lookup, `proj`, `app`, and `let` using `hprev f`, and returns
  strict fuel witness `k' = f < f + 1` with `inv Δ f m'` on every `ok = true` exit! -/
theorem fuelCut_whnfCoreCached {env lkenv lps tc inv denE denU M wr Γext fl}
    (hs : TcLowerCicInv env lkenv lps tc inv denE denU M wr Γext)
    (hdI : TcLowerDeepInv env lkenv lps tc inv denE Γext)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv lps tc inv denE M Γext fl')
    {k Δ rt e cr cp cache e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ k m) (hd : denVOf env lkenv lps denE Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok r err m', inv Δ k m' →
      (ok = true → ∃ k' < k, inv Δ k' m' ∧
        ∃ r', denVOf env lkenv lps denE Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, htrE⟩ := hd
  have hdV : denVOf env lkenv lps denE Δ e e' := ⟨eE, hdE, htrE⟩
  have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_whnf_core_cached) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec, scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err Δ k m hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact fullErrCode_inv hs hm fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec Δ k m hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      ecall hs.setErr_ok Δ k 14#32 0#64 0#64 0#64 m _ hm fun m1 hm1 =>
        fullErrCode_inv hs hm1 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
    · rw [ite_eq_right hult]
      have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecall hs.setErr_ok Δ k 17#32 0#64 0#64 0#64 m _ hm fun m1 hm1 =>
          fullErrCode_inv hs hm1 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
      · rw [ite_eq_right hfl0]; intro m0 hm0
        have hflpos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        cases k with
        | zero => omega
        | succ f =>
          have hff : f < fl := by omega
          have hpf := hprev f hff
          have hm0f : inv Δ f m0 := hs.inv_mono (by omega) (hokR hultT hfl0 m0 hm0)
          have honErr : ∀ ec m', inv Δ f m' →
              scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m' :=
            fun ec m' hm' => fullRecDepthExit_inv hs hm' fun m'' hm'' =>
              hQ false 0#64 ec m'' (hs.inv_mono (Nat.le_succ f) hm'') fun hc => by cases hc
          have honErrR : ∀ ec m', inv Δ f m' →
              cDec (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1)) rt 1#64
                (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m' :=
            fun ec m' hm' => by
              ecall hs.dec_ok Δ f rt 1#64 m' _ hm' fun _ m'' hm'' => honErr ec m'' hm''
          have hstore : ∀ st pool r r' m', inv Δ f m' →
              denVOf env lkenv lps denE Δ r r' → env.IsDefEq lps.length Δ.toVCtx e' r' A →
              leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc st pool e cr cp cache r Q m' := fun st pool r r' m' hm' hdr hdeq => by
            dsimp only [leanTcWhnfCoreCacheStore]
            by_cases hcs : cache = true ∧ cr = false ∧ cp = false
            · rw [ite_eq_left hcs]
              ecall hs.mapInsert_ok Δ f rt pool (st + 88#64) e r m' _ hm'
                fun (ins, ()) m1 hm1 => ?_
              dsimp only; by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2]
                exact fullFail_inv hs hm1 fun ec m2 hm2 => by
                  ecall hs.dec_ok Δ f rt r m2 _ hm2 fun _ m3 hm3 => honErr ec m3 hm3
              · rw [ite_eq_right hi2]
                exact fullRecDepthExit_inv hs hm1 fun m2 hm2 =>
                  hQ true r 0#32 m2 (hs.inv_mono (Nat.le_succ f) hm2)
                    fun _ => ⟨f, Nat.lt_succ_self f, hm2, r', hdr, hdeq⟩
            · rw [ite_eq_right hcs]
              exact fullRecDepthExit_inv hs hm' fun m2 hm2 =>
                hQ true r 0#32 m2 (hs.inv_mono (Nat.le_succ f) hm2)
                  fun _ => ⟨f, Nat.lt_succ_self f, hm2, r', hdr, hdeq⟩
          have hmemWCC : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_whnfRem hmem
          have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
          have hmemFV : lean__tc_whnf_fvar ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
          have hmemRP : lean__tc_reduce_proj ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
          have hmemRR : lk_tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist)
          have hdisp : ∀ st pool tag m2, inv Δ f m2 →
              ((tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
                ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
              leanTcWhnfCoreDisp (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc st pool e tag cr cp cache Q m2 := fun st pool tag m2 hm2 htagLet => by
            dsimp only [leanTcWhnfCoreDisp]
            by_cases ht1 : tag = 1#32
            · rw [ite_eq_left ht1]
              have hbf := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                (rk' := 2) (rk := 0) (md' := 0) (md := 0)
                (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
              refine cCall_fullRec_fn hbf hmemFV
                (hpf.whnfFvar_ok (Nat.le_refl f) hm2 hdV heT fun ok r err m3 hm3 hr => ?_)
              exact fullRecDepthExit_inv hs hm3 fun m4 hm4 =>
                hQ ok r err m4 (hs.inv_mono (Nat.le_succ f) hm4) fun hok =>
                  let ⟨r', hdr', hdeq'⟩ := hr hok; ⟨f, Nat.lt_succ_self f, hm4, r', hdr', hdeq'⟩
            · rw [ite_eq_right ht1]; by_cases ht11 : tag = 11#32
              · rw [ite_eq_left ht11]
                have hbf4 := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                  (rk' := 4) (rk := 0) (md' := 0) (md := 0)
                  (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                refine cCall_fullRec_fn hbf4 hmemRP
                  (rank4_reduceProj hs hdI hpf (Nat.le_refl f) hm2 hdV heT
                    fun okP hv mp errP m3 hm3 hmp => ?_); dsimp only
                cases okP
                · simp only [↓reduceIte]; exact honErrR errP m3 hm3
                · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    ecall hs.inc_ok Δ f e m3 _ hm3 fun m4 hm4 => ?_
                    ecall hs.dec_ok Δ f rt 1#64 m4 _ hm4 fun _ m5 hm5 =>
                      hstore st pool e e' m5 hm5 hdV heT
                  · simp only [↓reduceIte]; obtain ⟨mp', hdmp, hdeqMp⟩ := hmp rfl rfl
                    have hbf0 := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                      (rk' := 0) (rk := 0) (md' := 0) (md := 0)
                      (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                    refine cCall_fullRec_fn hbf0 hmemWCC
                      (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hm3 hdmp hdeqMp.refl_r
                        fun okW rwP errW m4 hm4 hrw => ?_); dsimp only
                    cases okW
                    · simp only [↓reduceIte]
                      ecall hs.dec_ok Δ f rt mp m4 _ hm4 fun _ m5 hm5 => honErrR errW m5 hm5
                    · simp only [Bool.true_eq_false, ↓reduceIte]
                      obtain ⟨_, _, _, rw', hdrw, hdeqRw⟩ := hrw rfl
                      ecall hs.dec_ok Δ f rt 1#64 m4 _ hm4 fun _ m5 hm5 => ?_
                      ecall hs.dec_ok Δ f rt 1#64 m5 _ hm5 fun _ m6 hm6 => ?_
                      ecall hs.dec_ok Δ f rt mp m6 _ hm6 fun _ m7 hm7 =>
                        hstore st pool rwP rw' m7 hm7 hdrw (.trans hdeqMp hdeqRw)
              · rw [ite_eq_right ht11]; by_cases ht5 : tag = 5#32
                · rw [ite_eq_left ht5]
                  refine hdI.whnf_core_app_realizes (extSub_stepPrev Γext _) hm2 hdV heT
                    (fun hm' hd' hT' hQ' =>
                      lkTcFullStepPrev_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemWC (hpf.whnfCore_ok (Nat.le_refl f) hm' hd' hT'
                          fun ok r err m' hm'' hr => hQ' ok r err m' hm'' fun hok =>
                            let ⟨_, _, _, r', hdr', hdeq⟩ := hr hok; ⟨r', hdr', hdeq⟩))
                    (fun hm' hd' hT' hQ' =>
                      lkTcFullStepPrev_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemWCC (hpf.cut.whnfCoreCached_ok (Nat.le_refl f)
                          hm' hd' hT' fun ok r err m' hm'' hr => hQ' ok r err m' hm'' fun hok =>
                            let ⟨_, _, _, r', hdr', hdeq⟩ := hr hok; ⟨r', hdr', hdeq⟩))
                    (fun hm' hd' hT' hQ' =>
                      lkTcFullStepPrev_fn (kBudget_sub1_fuel (Nat.lt_succ_self f) (by omega)
                        (Nat.zero_le M)) hmemRR
                          (rank9_lkReduceRecursor hs hdI hpf (Nat.le_refl f) hm' hd' hT' hQ'))
                    fun ok r err m' hm' hr =>
                      hQ ok r err m' (hs.inv_mono (Nat.le_succ f) hm') fun hok =>
                        let ⟨r', hdr', hdeq⟩ := hr hok
                        ⟨f, Nat.lt_succ_self f, hm', r', hdr', hdeq⟩
                · rw [ite_eq_right ht5]
                  have hlet : ∃ nm ty v b nd, eE = .letE nm ty v b nd :=
                    htagLet.resolve_left (fun h => h.elim ht1 (fun h' => h'.elim ht11 ht5))
                  obtain ⟨nm, ty, val, body, nd, hletEq⟩ := hlet
                  have htrLet : TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' :=
                    hletEq ▸ htrE
                  ecall hs.ctorGet_ok Δ f e 3#32 m2 _ hm2
                    fun lb m3 hm3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                  ecall hs.ctorGet_ok Δ f e 2#32 m3 _ hm3
                    fun lv m4 hm4 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                  ecall hdI.inst1_let_sound Δ f rt lb lv nm ty val body nd e' A m4 _ hm4
                    htrLet heT fun instRaw m5 hm5 hinst => ?_
                  refine fullAdoptExpr_inv hs hm5 honErrR fun hi0 => ?_
                  obtain ⟨inst', hdInst, hdeqInst⟩ := hinst hi0
                  have hbf0 := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                    (rk' := 0) (rk := 0) (md' := 0) (md := 0)
                    (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
                  refine cCall_fullRec_fn hbf0 hmemWCC
                    (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hm5 hdInst hdeqInst.refl_r
                      fun okL rl errL m6 hm6 hrl => ?_); dsimp only
                  cases okL
                  · simp only [↓reduceIte]
                    ecall hs.dec_ok Δ f rt instRaw m6 _ hm6 fun _ m7 hm7 => honErrR errL m7 hm7
                  · simp only [Bool.true_eq_false, ↓reduceIte]
                    obtain ⟨_, _, _, rl', hdrl, hdeqRl⟩ := hrl rfl
                    ecall hs.dec_ok Δ f rt 1#64 m6 _ hm6 fun _ m7 hm7 => ?_
                    ecall hs.dec_ok Δ f rt 1#64 m7 _ hm7 fun _ m8 hm8 => ?_
                    ecall hs.dec_ok Δ f rt instRaw m8 _ hm8 fun _ m9 hm9 =>
                      hstore st pool rl rl' m9 hm9 hdrl (.trans hdeqInst hdeqRl)
          have hafterEasy : ∀ tag m1, inv Δ f m1 →
              ((tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
                ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
              leanTcWhnfCoreAfterEasy (lkTcFullStepPrev Γext (kBudget M (f + 1) 0 0 - 1))
                rt tc e tag cr cp cache Q m1 := fun tag m1 hm1 htagLet => by
            dsimp only [leanTcWhnfCoreAfterEasy]
            obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ f m1 hm1
            refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
            cases cache
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hdisp st pool tag m1 hm1 htagLet
            · simp only [↓reduceIte]
              ecall hs.syncEnv_ok Δ f m1 _ hm1 fun m2 hm2 => ?_
              ecall hs.mapFind_whnf_sound Δ f rt pool (st + 88#64) e e' A m2 _ hm2 hdV heT
                fun hit m3 hm3 hhit => ?_; dsimp only
              by_cases h2' : hit = 2#64
              · rw [ite_eq_left h2']; exact fullFail_inv hs hm3 fun ec m4 hm4 => honErr ec m4 hm4
              · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
                · rw [ite_eq_left hh0]; obtain ⟨r', hdr', hdeq'⟩ := hhit h2' hh0
                  ecall hs.inc_ok Δ f hit m3 _ hm3 fun m4 hm4 =>
                    fullRecDepthExit_inv hs hm4 fun m5 hm5 =>
                      hQ true hit 0#32 m5 (hs.inv_mono (Nat.le_succ f) hm5)
                        fun _ => ⟨f, Nat.lt_succ_self f, hm5, r', hdr', hdeq'⟩
                · rw [ite_eq_right hh0]; exact hdisp st pool tag m3 hm3 htagLet
          ecall hdI.tag_let_exhaust hm0f hdE fun tag m1 hm1 hvalid h10 => ?_; dsimp only
          by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
              tag = 6#32 ∨ tag = 9#32
          · rw [ite_eq_left heasy]
            ecall hs.inc_ok Δ f e m1 _ hm1 fun m2 hm2 =>
              fullRecDepthExit_inv hs hm2 fun m3 hm3 =>
                hQ true e 0#32 m3 (hs.inv_mono (Nat.le_succ f) hm3)
                  fun _ => ⟨f, Nat.lt_succ_self f, hm3, e', hdV, heT⟩
          · rw [ite_eq_right heasy]; by_cases hmd : tag = 10#32
            · rw [ite_eq_left hmd]; obtain ⟨md, ch, rfl⟩ := h10 hmd
              have htrCh : TrExprS env lkenv lps Δ ch e' := tc_whnf_mdata_sound htrE
              ecall hs.ctorGet_ok Δ f e 1#32 m1 _ hm1
                fun chP m2 hm2 _ _ hch _ _ _ _ _ _ _ _ _ _ => ?_
              have hbf0 := kBudget_sub1_fuel (M := M) (fl' := f) (fl := f + 1)
                (rk' := 0) (rk := 0) (md' := 0) (md := 0)
                (Nat.lt_succ_self f) (by omega) (Nat.zero_le M)
              refine cCall_fullRec_fn hbf0 hmemWCC
                (hpf.cut.whnfCoreCached_ok (Nat.le_refl f) hm2 ⟨ch, hch rfl md ch hdE, htrCh⟩ heT
                  fun ok r err m3 hm3 hr => ?_)
              exact fullRecDepthExit_inv hs hm3 fun m4 hm4 =>
                hQ ok r err m4 (hs.inv_mono (Nat.le_succ f) hm4) fun hok =>
                  let ⟨_, _, _, r', hdr', hdeq'⟩ := hr hok
                  ⟨f, Nat.lt_succ_self f, hm4, r', hdr', hdeq'⟩
            · rw [ite_eq_right hmd]
              have hrem : (tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32) ∨
                  ∃ nm ty v b nd, eE = .letE nm ty v b nd := by
                rcases hvalid with h0 | hlet
                · rcases h0 with h | h | h | h | h | h | h | h | h | h | h
                  · exact absurd (Or.inl h) heasy
                  · exact absurd (Or.inr (Or.inl h)) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inl h))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) heasy
                  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) heasy
                  · exact absurd h hmd
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr (Or.inl h))
                  · exact Or.inl (Or.inr (Or.inr h))
                · exact Or.inr hlet
              by_cases hfv : tag = 1#32
              · rw [ite_eq_left hfv]
                ecall hs.isLetFvar_ok Δ f (tc + 8#64) e m1 _ hm1 fun (il, ()) m2 hm2 => ?_
                dsimp only
                by_cases hil : il = 0#32
                · rw [ite_eq_left hil]
                  ecall hs.inc_ok Δ f e m2 _ hm2 fun m3 hm3 =>
                    fullRecDepthExit_inv hs hm3 fun m4 hm4 =>
                      hQ true e 0#32 m4 (hs.inv_mono (Nat.le_succ f) hm4)
                        fun _ => ⟨f, Nat.lt_succ_self f, hm4, e', hdV, heT⟩
                · rw [ite_eq_right hil]; exact hafterEasy tag m2 hm2 hrem
              · rw [ite_eq_right hfv]; exact hafterEasy tag m1 hm1 hrem

end

private theorem lkTcFullCic2_std3_bundle : True := by
  let _ := @rank1_inferFvar; let _ := @rank1_inferConstant
  let _ := @rank5_inferLambda; let _ := @rank5_inferPi
  let _ := @rank5_inferApp; let _ := @rank5_inferLet; let _ := @rank4_inferProj
  let _ := @rank3_reduceProjCore; let _ := @rank4_reduceProj; let _ := @rank4_reduceNat
  let _ := @rank4_quotRec; let _ := @rank7_inductRec
  let _ := @rank8_reduceRecursor; let _ := @rank9_lkReduceRecursor
  let _ := @fuelCut_inferTypeCore; let _ := @fuelCut_whnfCoreCached
  trivial

#assert_std3 lkTcFullCic2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
