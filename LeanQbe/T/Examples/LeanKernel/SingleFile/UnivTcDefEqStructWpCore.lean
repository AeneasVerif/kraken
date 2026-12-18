/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# First Half of `TcLowerDefEqInv` — Core Contracts & Fields 3, 4, 5, 7 (`UnivTcDefEqStructWpCore`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B Worker `SF-2c` core module
defining `TcLowerDefEqStructPart`, `TcDefEqStructLower`, reusable framed CPS combinators, and
discharging Fields 3 (`is_def_eq_binding`), 4 (`is_def_eq_app`), 5 (`is_def_eq_args`, both framed
and verbatim unframed), and 7 (`try_eta_exp`). Fields 1, 2, 6, 8 and master assembly live in
`SingleFile/UnivTcDefEqStructWp.lean`.

### Exact 100% Partition of `EngineWpFullCic3.TcLowerDefEqInv` (`8 + 5 = 13/13` Fields, Zero Gap)
- **Owned by `SF-2c` (`TcLowerDefEqStructPart`, `8` fields — lines 139-293, before `lazy_delta*`):**
  1. `denE_func` (direct from `UnivHeapDen.liveExprIn_func` / `D.toTcDenUnion_expr_func`),
  2. `is_unit_like_loop_realizes` (`leanTcUnitPiLoop` / `AfterPi` / `AfterCtors` / `ParamLoop` /
     `FieldLoop` / `FieldStep` / `Clean`),
  3. `is_def_eq_binding_realizes` (`leanTcIsDefEqBindingSpec` / `BindLoop` / `BindBody` /
     `BindFinish` / `BindClean`, both `.lam` and `.forallE`, both `sameD` and `dont_care` paths),
  4. `is_def_eq_app_realizes` (`leanTcIsDefEqAppSpec` / `collectAppArgsSpec` / `AppLoop`),
  5. `is_def_eq_args_realizes` (`leanTcIsDefEqArgsSpec` / `ArgsLoop` — ALSO exported verbatim
     unframed matching `EngineWpFullCic3.TcLowerDefEqInv.is_def_eq_args_realizes` bit-for-bit!),
  6. `eta_expand_iota_realizes` (`leanTcEtaExpandIotaReduceRecSpec` / `EtaRecBody` / `EtaRecLoop`),
  7. `try_eta_exp_realizes` (`leanTcTryEtaExpansionCoreSpec` / `TryEtaExpFallback`),
  8. `try_eta_struct_realizes` (`leanTcTryEtaStructCoreSpec` / `PiLoop` / `Post` / `FieldLoop`).
- **Owned by `SF-2d` (`5` fields — lines 294-416, from `lazy_delta_step_realizes` to end):**
  9. `lazy_delta_step_realizes`,
  10. `lazy_delta_proj_realizes`,
  11. `const_after_delta_ok`,
  12. `fvar_after_delta_ok`,
  13. `proj_match_after_delta_ok`.
- Note: `is_def_eq_offset`, `try_string_lit_expansion_core`, `is_def_eq_proof_irrel`,
  `is_def_eq_unit_like`, and `quick_is_def_eq` are ALREADY proved directly in `EngineWpFullCic` /
  `EngineWpFullCic3` from `TcLowerCicInv` + `denE_func` + `is_def_eq_binding_realizes`.

### Sound Framing & Locally-Nameless Fixes (Proved Necessary in `UnivTcDefEqStructWpBase`)
`TcLowerDefEqStructPart` incorporates the three minimal sound fixes proved necessary by
`obstruct_binding_lam_vs_pi_returns_true`, `obstruct_tryEtaExp_loose_bvar`, and
`obstruct_unframed_scratch_vec`:
1. `TcFrame`-polymorphic invariant `inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop`
   so caller-owned `MultiHeap` scratch vectors (`u64VecMem` in `fr.mem`) survive cyclic calls and
   discharge `mRd64`/`mWr64` directly via `u64VecMem_mRd64` and `u64VecMem_push_mWr64`.
2. Locally-closed expressions (`lkExprLC` / `denVOfLc`) matching Lean 4's locally-nameless kernel.
3. Same-binder-kind `(lam ∧ lam) ∨ (forallE ∧ forallE)` on `is_def_eq_binding_realizes` (already
   established by its sole caller `rank3_quickIsDefEq` at `EngineWpFullCic3.lean:1091-1102`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructWpCore leaked arch imports: {arch.toList}"

private theorem ext_mem_any (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

public section

theorem cExt {Γext Γc : Env} (hext : ExtSub Γext Γc) {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  cCall_intro (hext (Extern.mk nm as bs) (ext_mem_any _ hex) xs m cont _ h)

local macro "ecallS" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

/-! ## 1. `TcLowerDefEqStructPart` (Fields 1..8) & Concrete Lower-Layer Contract -/

/-- Exact field list of `EngineWpFullCic3.TcLowerDefEqInv` owned by `SF-2c` (`8` fields) vs
`SF-2d` (`5` fields), documenting the exact `8 + 5 = 13/13` zero-gap boundary. -/
@[expose] def tcLowerDefEqSf2cFields : List String :=
  [ "denE_func", "is_unit_like_loop_realizes", "is_def_eq_binding_realizes"
  , "is_def_eq_app_realizes", "is_def_eq_args_realizes", "eta_expand_iota_realizes"
  , "try_eta_exp_realizes", "try_eta_struct_realizes" ]

@[expose] def tcLowerDefEqSf2dFields : List String :=
  [ "lazy_delta_step_realizes", "lazy_delta_proj_realizes", "const_after_delta_ok"
  , "fvar_after_delta_ok", "proj_match_after_delta_ok" ]

theorem tcLowerDefEq_partition_complete :
    tcLowerDefEqSf2cFields.length = 8 ∧ tcLowerDefEqSf2dFields.length = 5 ∧
    (tcLowerDefEqSf2cFields ++ tcLowerDefEqSf2dFields).length = 13 ∧
    (tcLowerDefEqSf2cFields ++ tcLowerDefEqSf2dFields).Nodup := by
  decide

/-- Valid field index for `lk_ctor_get` on `.app`/`.lam`/`.forallE`/`.const`. -/
@[expose] def CtorGetValid : LkExpr → BitVec 32 → Prop
  | .app _ _, idx => idx = 0#32 ∨ idx = 1#32
  | .lam _ _ _ _, idx => idx = 0#32 ∨ idx = 1#32 ∨ idx = 2#32
  | .forallE _ _ _ _, idx => idx = 0#32 ∨ idx = 1#32 ∨ idx = 2#32
  | .const _ _, idx => idx = 0#32 ∨ idx = 1#32
  | _, _ => False

/-- Predicate selecting binder expressions (`.lam`/`.forallE`) valid for `lk_expr_binder_info`. -/
@[expose] def IsBinderExpr : LkExpr → Prop
  | .lam _ _ _ _ | .forallE _ _ _ _ => True
  | _ => False

/-- **First Half of `TcLowerDefEqInv` (`TcLowerDefEqStructPart`, `8/13` fields — `SF-2c`):**
Holds ALL 8 structural/unit-like/binding/app/args/eta fields occurring BEFORE `lazy_delta*` in
`EngineWpFullCic3.TcLowerDefEqInv`, with fixed live state pointers `(tc, rt, st, pool)` and
obstruction-backed framing/locally-nameless/WHNF-Pi guards (ZERO `r = x ∨ k' < k1` fuel
strengthening on `is_unit_like`'s `hWhnf`!). -/
structure TcLowerDefEqStructPart (env : SpecVEnv) (lkenv : LkEnv)
    (tc rt st pool : BitVec 64)
    (inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (sden : TcStructDen) (Γext : Env) : Prop where
  denE_func : ∀ p e1 e2, den.expr p e1 → den.expr p e2 → e1 = e2
  is_unit_like_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB},
    inv fr Δ lps k m → denVOfLc env lkenv lps den.expr Δ ind0 ind' →
    env.IsDefEq lps.length Δ.toVCtx ty' ind' (.sort w) →
    (∀ fr' Δ' k' m', inv fr' Δ' lps k' m' →
      ∃ cur oldN R', sden.liveObj cur ∧
        (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          inv fr' Δ lps k' m'') →
    (∀ {fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → inv fr' Δ' lps k1 m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' A →
      (∀ r m'', inv fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → ∃ rE r', den.expr r rE ∧ lkExprLC rE ∧ TrExprS env lkenv lps Δ' rE r' ∧
          WhnfPiExposed env lps.length Δ'.toVCtx rE r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' A) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' Δ' k1 x xE m' Q'}, k1 ≤ k → inv fr' Δ' lps k1 m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ res m'', inv fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, inv fr' Δ' lps k' m'' ∧
          (res = 1#32 → ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
            env.HasType lps.length Δ'.toVCtx x' (.sort .zero))) → Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → inv fr' Δ' lps k' m' →
      denVOfLc env lkenv lps den.expr Δ' ty0 ty0' →
      env.HasType lps.length Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err m'', inv fr' Δ' lps k' m'' →
        (ok = true → res = true → env.IsUnitLike lps.length Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok res err m', inv fr Δ lps k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_def_eq_binding_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps t s tE sE t' s' A m Q}, inv fr Δ lps k m →
    den.expr t tE → den.expr s sE → lkExprLC tE → lkExprLC sE →
    (((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
     ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi))) →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps t s t' s' A m Q}, inv fr Δ lps k m →
    denVOfLc env lkenv lps den.expr Δ t t' → denVOfLc env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {fr' a b a' b' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ a a' → denVOfLc env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_args_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps t s t' s' A m Q}, inv fr Δ lps k m →
    SameAppHead lps den.expr t s →
    denVOfLc env lkenv lps den.expr Δ t t' → denVOfLc env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {fr' a b a' b' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ a a' → denVOfLc env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  eta_expand_iota_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps e e' A m Q}, inv fr Δ lps k m →
    denVOfLc env lkenv lps den.expr Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {fr' Δ' x xE m' Q'}, inv fr' Δ' lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r ∧
          ∀ rE, den.expr r rE → lkExprLC rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' Δ' x x' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' T →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOfLc env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' Δ' x x' T cr' cp' m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' x x' → env.HasType lps.length Δ'.toVCtx x' T →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOfLc env lkenv lps den.expr Δ' r r' ∧
          env.IsDefEq lps.length Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err m', inv fr Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOfLc env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  try_eta_exp_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps t s t' s' A m Q}, inv fr Δ lps k m →
    denVOfLc env lkenv lps den.expr Δ t t' → denVOfLc env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {fr' x xE m' Q'}, inv fr' Δ lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ true xE →
      (∀ r m'', inv fr' Δ lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ xE r ∧
          ∀ rE, den.expr r rE → lkExprLC rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' x x' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv fr' Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOfLc env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' a b a' b' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ a a' → denVOfLc env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' x x' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv fr' Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOfLc env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  try_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {fr k Δ lps t s t' s' A m Q}, inv fr Δ lps k m →
    denVOfLc env lkenv lps den.expr Δ t t' → denVOfLc env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ {fr' Δ' x xE m' Q'}, inv fr' Δ' lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ' true xE →
      (∀ r m'', inv fr' Δ' lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ' xE r ∧
          (∀ rE, den.expr r rE → lkExprLC rE) ∧
          -- Obstruction-backed (`obstruct_tryEtaStruct_non_pi_infer`): only needed for
          -- under-applied structure constructors; saturated case needs ZERO extra clause
          -- (see `tryEtaStruct_saturated_realizes`).
          (∀ ctorNm cv ls (args : List LkExpr), xE = args.foldl .app (.const ctorNm ls) →
            lkenv.find? ctorNm = some (.ctorInfo cv) →
            (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
            args.length < cv.numParams + cv.numFields →
            ∀ rE, den.expr r rE → args.length + lkPiArity rE = cv.numParams + cv.numFields)) →
        Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

/-- Parametric framed lower-layer `Core`/`Env`/`LocalCtx`/`State` extern contract paired with
`TcLowerDefEqStructPart`: EVERY pointer argument is guarded by `den.*`, `sden.*`, `sden.liveObj`,
and fixed `(tc, rt, st, pool, envP)`, with ZERO cyclic TypeChecker callees and ZERO `DefEq`
conclusions. For the heap-indexed `LkLiveHeapInvCoreFramed` realization advancing across
`LkHeapLe` / `LkHeapLeOn S` on fresh `rc = 1` allocations, see
`UnivTcDefEqStructWpInst.TcDefEqStructLowerH`! -/
structure TcDefEqStructLower (env : SpecVEnv) (lkenv : LkEnv)
    (tc rt st pool envP : BitVec 64)
    (inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (sden : TcStructDen) (Γext : Env) : Prop where
  -- Heap / frame / representation structural facts (backed by `UnivHeapDen`)
  denE_func : ∀ p e1 e2, den.expr p e1 → den.expr p e2 → e1 = e2
  denE_ne_zero : ∀ p e, den.expr p e → p ≠ 0#64
  denE_app_inv : ∀ p f a, den.expr p (.app f a) → (∃ pf, den.expr pf f) ∧ (∃ pa, den.expr pa a)
  liveObj_one : sden.liveObj 1#64
  liveObj_of_expr : ∀ p e, den.expr p e → sden.liveObj p
  liveObj_of_name : ∀ p nm, den.name p nm → sden.liveObj p
  inv_mono : ∀ {fr Δ lps k1 k2 m}, k1 ≤ k2 → inv fr Δ lps k1 m → inv fr Δ lps k2 m
  inv_ctx_wf : ∀ fr Δ lps k m, inv fr Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_frame_sep : ∀ {fr Δ lps k m}, inv fr Δ lps k m →
    ∃ Core, (Core ⋆ fr.mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', (Core ⋆ F') m' → inv ⟨fr.allocs, F'⟩ Δ lps k m'
  inv_ptrs : ∀ fr Δ lps k m, inv fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧ (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m)
  inv_err : ∀ fr Δ lps k m, inv fr Δ lps k m → ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_lctx_save : ∀ fr Δ lps k m, inv fr Δ lps k m →
    ∃ sh sn R, sden.liveObj sh ∧ (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ fr' Δ' k' m', inv fr' Δ' lps k' m' →
        ∃ cur oldN R', sden.liveObj cur ∧
          (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            inv fr' Δ lps k' m''
  -- Runtime & Core read-only/RC externs (every pointer guarded by `sden.liveObj` / `den.*`)
  inc_ok : ∀ fr Δ lps k o m (Q : Post []), inv fr Δ lps k m → sden.liveObj o →
    (∀ m', inv fr Δ lps k m' → Q () m') → Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ fr Δ lps k o m (Q : Post [i32]), inv fr Δ lps k m → sden.liveObj o →
    (∀ r m', inv fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ fr Δ lps k c e1 e2 nm m (Q : Post []), inv fr Δ lps k m →
    (∀ m', inv fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  tag_expr_ok : ∀ fr Δ lps k e eE m (Q : Post [i32]), inv fr Δ lps k m → den.expr e eE →
    (∀ m', inv fr Δ lps k m' → Q (lkExprCtorTag eE, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ fr Δ lps k o eE idx m (Q : Post t1), inv fr Δ lps k m →
    den.expr o eE → CtorGetValid eE idx →
    (∀ v m', inv fr Δ lps k m' →
      (idx = 0#32 → ∀ f a, eE = .app f a → den.expr v f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → den.expr v a) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → den.name v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → den.expr v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → den.expr v b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → den.name v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → den.expr v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → den.expr v b) →
      (idx = 0#32 → ∀ nm us, eE = .const nm us → den.name v nm) →
      (idx = 1#32 → ∀ nm us, eE = .const nm us → sden.levelList v us) →
      Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ fr Δ lps k e eE m (Q : Post [i32]), inv fr Δ lps k m →
    den.expr e eE → IsBinderExpr eE →
    (∀ bi m', inv fr Δ lps k m' →
      (∀ nm d b biE, eE = .forallE nm d b biE → bi = biE.toU8.setWidth 32) →
      (∀ nm d b biE, eE = .lam nm d b biE → bi = biE.toU8.setWidth 32) →
      Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ fr Δ lps k e eE m (Q : Post [i32]), inv fr Δ lps k m → den.expr e eE →
    (∀ r m', inv fr Δ lps k m' → (r = 0#32 → lkExprLC eE) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ fr Δ lps k a b aE bE m (Q : Post [i32]), inv fr Δ lps k m →
    den.expr a aE → den.expr b bE →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  -- Core expression constructors & boxed nat
  box_ok : ∀ fr Δ lps k n m (Q : Post t1), inv fr Δ lps k m → n.toNat < 2 ^ 63 →
    (∀ bx m', inv fr Δ lps k m' → den.nat bx n.toNat → Q (bx, ()) m') →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  mkBvar_ok : ∀ fr Δ lps k bx n m (Q : Post t1), inv fr Δ lps k m → den.nat bx n →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#64 → den.expr r (.bvar n)) → Q (r, ()) m') →
    Γext "lk_expr_mk_bvar" t2 t1 (rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ fr Δ lps k f a fE aE m (Q : Post t1), inv fr Δ lps k m →
    den.expr f fE → den.expr a aE →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#64 → den.expr r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  mkLam_ok : ∀ fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1), inv fr Δ lps k m →
    den.name bn nm → den.expr bd dE → den.expr body bE → bi = biE.toU8.setWidth 32 →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#64 → den.expr r (.lam nm dE bE biE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 (rt, bn, bd, body, bi, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ fr Δ lps k sn bx e snN idx eE m (Q : Post t1), inv fr Δ lps k m →
    den.name sn snN → den.nat bx idx → den.expr e eE →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#64 → den.expr r (.proj snN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, sn, bx, e, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ fr Δ lps k m (Q : Post t1), inv fr Δ lps k m →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#64 → ∃ dcE, den.expr r dcE ∧ lkExprLC dcE) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_dont_care" t1 t1 (rt, ()) m Q (fun _ _ _ _ => False)
  -- Spine & scratch-vector externs backed by `LkLiveHeapInvCoreFramed` + `u64VecMem`
  getAppFn_ok : ∀ fr Δ lps k e eE m (Q : Post t1), inv fr Δ lps k m → den.expr e eE →
    (∀ sf m', inv fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ den.expr sf fnE) →
      Q (sf, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ fr Δ lps k e eE m (Q : Post t1), inv fr Δ lps k m → den.expr e eE →
    (∀ n m', inv fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ n.toNat = args.length ∧ 8 * args.length < 2 ^ 64) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  vecNextCap_ok : ∀ fr Δ lps k cap want m (Q : Post t1), inv fr Δ lps k m →
    (∀ ncap m', inv fr Δ lps k m' →
      (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ 8 * ncap.toNat < 2 ^ 64) → Q (ncap, ()) m') →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ fr Δ lps k n m (Q : Post t1), inv fr Δ lps k m →
    8 * n.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ inv fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ fr.allocs raw = none ∧ ∃ capB old, 8 * n.toNat ≤ capB ∧ capB < 2 ^ 64 ∧
         old.length = n.toNat ∧
         inv (fr.pushAlloc raw capB (u64VecMem raw capB old)) Δ lps k m')) →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ frBase fr Δ lps k data cap ncap xs m (Q : Post t1),
    objVecFrame frBase data cap xs fr → inv fr Δ lps k m →
    ncap ≠ 0#64 → xs.length ≤ ncap.toNat → 8 * ncap.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ inv fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ fr', objVecFrame frBase raw ncap xs fr' ∧ inv fr' Δ lps k m')) →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ (frBase : TcFrame) Δ lps k e eE fnE (args : List LkExpr) raw capB
      (old : List (BitVec 64)) n m (Q : Post t1),
    frBase.allocs raw = none →
    inv (frBase.pushAlloc raw capB (u64VecMem raw capB old)) Δ lps k m →
    den.expr e eE → eE = args.foldl .app fnE → (∀ f a, fnE ≠ .app f a) →
    n.toNat = args.length → old.length = n.toNat → 8 * n.toNat ≤ capB → capB < 2 ^ 64 →
    raw ≠ 0#64 →
    (∀ hd (argPtrs : List (BitVec 64)) m',
      hd ≠ 0#64 → den.expr hd fnE → ∀ (hlen : argPtrs.length = args.length),
      (∀ (i : Nat) (hi : i < args.length), den.expr (argPtrs[i]'(by omega)) args[i]) →
      inv (frBase.pushAlloc raw capB (u64VecMem raw capB argPtrs)) Δ lps k m' →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ frBase fr Δ lps k data xs m (Q : Post []),
    u64VecFrame frBase data xs fr → inv fr Δ lps k m →
    (∀ m', inv frBase Δ lps k m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ frBase fr Δ lps k data cap sz xs m (Q : Post []),
    objVecFrame frBase data cap xs fr → sz.toNat = xs.length → (∀ p ∈ xs, sden.liveObj p) →
    inv fr Δ lps k m →
    (∀ m', inv frBase Δ lps k m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  -- LocalCtx, instantiation, & app-slice externs
  mkCdeclFresh_ok : ∀ fr Δ lps k bn nmN bd bi dE d' u m (Q : Post t1), inv fr Δ lps k m →
    den.name bn nmN → den.expr bd dE → lkExprLC dE → TrExprS env lkenv lps Δ dE d' →
    env.HasType lps.length Δ.toVCtx d' (.sort u) →
    (∀ fv m',
      ((fv = 0#64 ∧ inv fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ ∃ fid, vLCtxFreshFVar Δ fid ∧ den.expr fv (.fvar fid) ∧
         inv fr (Δ.pushLam (some fid) d') lps k m')) →
      Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ fr Δ lps k e a eE aE m (Q : Post t1), inv fr Δ lps k m →
    den.expr e eE → den.expr a aE →
    (∀ r m', inv fr Δ lps k m' →
      (r ≠ 0#64 → den.expr r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, e, a, ()) m Q (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ frBase fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    objVecFrame frBase data cap ptrs fr → inv fr Δ lps k m →
    den.expr e eE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), den.expr ptrs[i] (substEs[i]'(by omega))) →
    (∀ r m', inv fr Δ lps k m' →
      (r ≠ 0#64 → den.expr r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ frBase fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    u64VecFrame frBase data ptrs fr → inv fr Δ lps k m →
    den.expr e eE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), den.expr ptrs[i] (substEs[i]'(by omega))) →
    (∀ r m', inv fr Δ lps k m' →
      (r ≠ 0#64 → den.expr r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ frBase fr Δ lps k fn fnE data cap sz (ptrs : List (BitVec 64))
      (argEs : List LkExpr) m (Q : Post t1),
    objVecFrame frBase data cap ptrs fr → inv fr Δ lps k m →
    den.expr fn fnE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = argEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), den.expr ptrs[i] (argEs[i]'(by omega))) →
    (∀ r m', inv fr Δ lps k m' →
      (r ≠ 0#64 → den.expr r (argEs.foldl .app fnE)) → Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ frBase fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post t1),
    objVecFrame frBase fvars cap ptrs fr → inv fr Δn lps k m →
    num.toNat = ptrs.length → ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), den.expr ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn →
    den.expr r rE → lkExprLC rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam m', inv fr Δn lps k m' →
      (lam ≠ 0#64 → denVOfLc env lkenv lps den.expr Δ lam (VExpr.lams doms r')) →
      Q (lam, ()) m') →
    Γext "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ frBase fr Δ lps k num fvars cap (ptrs : List (BitVec 64)) m
      (Q : Post [i32]),
    objVecFrame frBase fvars cap ptrs fr → num.toNat = ptrs.length → inv fr Δ lps k m →
    (∀ ok m', inv fr Δ lps k m' → Q (ok, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  -- Environment / ConstInfo / InductVal / CtorVal / RecVal externs (100% linked via `sden`!)
  envFind_ok : ∀ fr Δ lps k nm nmN m (Q : Post t1), inv fr Δ lps k m →
    den.name nm nmN →
    (∀ ci m', inv fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ sden.cinfo ci cval) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ fr Δ lps k ci cval m (Q : Post [i32]), inv fr Δ lps k m →
    sden.cinfo ci cval →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ iv, cval = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ fr Δ lps k ci cval m (Q : Post [i32]), inv fr Δ lps k m →
    sden.cinfo ci cval →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ cv, cval = .ctorInfo cv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ fr Δ lps k ci cval m (Q : Post [i32]), inv fr Δ lps k m →
    sden.cinfo ci cval →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ rv, cval = .recInfo rv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ fr Δ lps k ci cval m (Q : Post t1), inv fr Δ lps k m → sden.cinfo ci cval →
    (∀ v m', inv fr Δ lps k m' →
      (∀ iv, cval = .inductInfo iv → sden.inductVal v iv) →
      (∀ cv, cval = .ctorInfo cv → sden.ctorVal v cv) →
      (∀ rv, cval = .recInfo rv → sden.recVal v rv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ fr Δ lps k ci cval m (Q : Post t1), inv fr Δ lps k m → sden.cinfo ci cval →
    (∀ ty m', inv fr Δ lps k m' → den.expr ty cval.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ fr Δ lps k ci cval m (Q : Post t1), inv fr Δ lps k m → sden.cinfo ci cval →
    (∀ lp m', inv fr Δ lps k m' → den.lps lp cval.toConstantVal.levelParams → Q (lp, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  inductHasEta_ok : ∀ fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post [i32]), inv fr Δ lps k m →
    sden.inductVal iv ivV →
    (∀ r m', inv fr Δ lps k m' → (r ≠ 0#32 ↔ ivV.hasEta = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_eta" t1 [i32] (iv, ()) m Q (fun _ _ _ _ => False)
  inductCtors_ok : ∀ fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post t1), inv fr Δ lps k m →
    sden.inductVal iv ivV →
    (∀ ctors m', inv fr Δ lps k m' → den.lps ctors ivV.ctors →
      (ctors ≠ 0#64 → (ctors &&& 1#64) = 0#64 → ivV.ctors ≠ []) → Q (ctors, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (iv, ()) m Q (fun _ _ _ _ => False)
  listHead_ctor_ok : ∀ fr Δ lps k ctors (nms : List LkName) m (Q : Post t1), inv fr Δ lps k m →
    den.lps ctors nms → nms ≠ [] →
    (∀ nm m', inv fr Δ lps k m' →
      (∃ c0, nms = c0 :: nms.tail ∧ den.name nm c0) → Q (nm, ()) m') →
    Γext "lk_list_head" t1 t1 (ctors, ()) m Q (fun _ _ _ _ => False)
  ctorInduct_ok : ∀ fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), inv fr Δ lps k m →
    sden.ctorVal cv cvV →
    (∀ indNm m', inv fr Δ lps k m' → den.name indNm cvV.induct → Q (indNm, ()) m') →
    Γext "lk_ctor_val_induct" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNparams_ok : ∀ fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), inv fr Δ lps k m →
    sden.ctorVal cv cvV →
    (∀ npRaw m', inv fr Δ lps k m' → den.nat npRaw cvV.numParams → Q (npRaw, ()) m') →
    Γext "lk_ctor_val_nparams" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNfields_ok : ∀ fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), inv fr Δ lps k m →
    sden.ctorVal cv cvV →
    (∀ nfRaw m', inv fr Δ lps k m' → den.nat nfRaw cvV.numFields → Q (nfRaw, ()) m') →
    Γext "lk_ctor_val_nfields" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ fr Δ lps k nRaw n m (Q : Post t1), inv fr Δ lps k m → den.nat nRaw n →
    (∀ v m', inv fr Δ lps k m' → v.toNat = min n (2 ^ 64 - 1) → Q (v, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (nRaw, ()) m Q (fun _ _ _ _ => False)
  recMajIdx_ok : ∀ fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), inv fr Δ lps k m →
    sden.recVal rv rvV → (∀ v m', inv fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  recIsK_ok : ∀ fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post [i32]), inv fr Δ lps k m →
    sden.recVal rv rvV → (∀ v m', inv fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_k" t1 [i32] (rv, ()) m Q (fun _ _ _ _ => False)
  recMajInd_ok : ∀ fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), inv fr Δ lps k m →
    sden.recVal rv rvV →
    (∀ indNm m', inv fr Δ lps k m' → (∃ nmN, den.name indNm nmN) → Q (indNm, ()) m') →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  /-- Exact `lk_expr_instantiate_lparams` spec (zero ad-hoc `R`, 100% linked to `den`/`sden`!). -/
  instLparams_ok : ∀ fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post t1), inv fr Δ lps k m →
    den.expr cTy0 cTyE → den.lps cLps lpsN → sden.levelList hLvls ls →
    (∀ ct m', inv fr Δ lps k m' →
      (ct ≠ 0#64 → den.expr ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cTy0, cLps, hLvls, ()) m Q
      (fun _ _ _ _ => False)

/-! ## 2. Reusable Framed CPS Combinators -/

theorem fFail {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k c e1 e2 nm m cont} (hm : inv fr Δ lps k m)
    (hcont : ∀ ec m', inv fr Δ lps k m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallS hext hl.setErr_ok fr Δ lps k c e1 e2 nm m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hl.inv_err fr Δ lps k m1 hm1
    ⟨err, R, hme, hcont _ m1 hm1⟩

theorem fErrCode {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k fb m cont} (hm : inv fr Δ lps k m)
    (hcont : ∀ ec m', inv fr Δ lps k m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hl.inv_err fr Δ lps k m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err m hm
  · rw [ite_eq_right he]; exact fFail hext hl hm hcont

theorem fAdoptExpr {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k raw m onErr onOk} (hm : inv fr Δ lps k m)
    (herr : ∀ ec m', inv fr Δ lps k m' → onErr ec m') (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]; by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; exact fFail hext hl hm herr
  · rw [ite_eq_right hr]; exact hok hr

theorem fAdoptTcRes {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k raw m onErr onOk} (hm : inv fr Δ lps k m)
    (hrawLive : raw ≠ 0#64 → sden.liveObj raw)
    (herr : ∀ ec m', inv fr Δ lps k m' → onErr ec m') (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hl.inv_err fr Δ lps k m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]; by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallS hext hl.dec_ok fr Δ lps k raw m _ hm (hrawLive hr) fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hl.inv_err fr Δ lps k m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]; by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact fFail hext hl hm herr
    · rw [ite_eq_right hr0]; exact hok hr0

theorem fAdoptTcOptRes {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k raw m onErr onNone onSome} (hm : inv fr Δ lps k m)
    (hrawLive : raw ≠ 0#64 → sden.liveObj raw)
    (herr : ∀ ec m', inv fr Δ lps k m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hl.inv_err fr Δ lps k m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]; by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallS hext hl.dec_ok fr Δ lps k raw m _ hm (hrawLive hr) fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hl.inv_err fr Δ lps k m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]; by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

theorem fDec1N {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext) {fr Δ lps k cont} :
    ∀ (n : Nat) {m : Mem 64}, inv fr Δ lps k m → (∀ m', inv fr Δ lps k m' → cont m') →
      cDec1N Γc rt n cont m
  | 0, _, hm, hc => hc _ hm
  | n + 1, _, hm, hc => by
    dsimp only [cDec1N]
    ecallS hext hl.dec_ok fr Δ lps k 1#64 _ _ hm hl.liveObj_one fun _ m1 hm1 =>
      fDec1N hext hl n hm1 hc

theorem fScopedLctxExit {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ Δ' lps k sh sn m cont}
    (hrest : ∀ fr' Δ0 k' m', inv fr' Δ0 lps k' m' →
      ∃ cur oldN R', sden.liveObj cur ∧
        (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' → inv fr' Δ lps k' m'')
    (hm : inv fr Δ' lps k m) (hcont : ∀ m', inv fr Δ lps k m' → cont m') :
    mScopedLctxExit Γc rt tc sh sn cont m := by
  obtain ⟨cur, oldN, R', hcurLive, hmr, hmk⟩ := hrest fr Δ' k m hm
  refine ⟨cur, oldN, R', hmr, fun m1 hm1 => ?_⟩
  ecallS hext hl.dec_ok fr Δ lps k cur m1 _ (hmk m1 hm1) hcurLive fun _ m2 hm2 => hcont m2 hm2

theorem fTcFindCinfo {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k nm nmN m cont} (hm : inv fr Δ lps k m) (hnm : den.name nm nmN)
    (hcont : ∀ ci m', inv fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ sden.cinfo ci cval) → cont ci m') :
    mTcFindCinfo Γc tc nm cont m := by
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := hl.inv_ptrs fr Δ lps k m hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases he : envP = 0#64
  · rw [ite_eq_left he]; exact hcont 0#64 m hm fun h0 => (h0 rfl).elim
  · rw [ite_eq_right he]; refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
    ecallS hext hl.envFind_ok fr Δ lps k nm nmN m _ hm hnm fun ci m1 hm1 hci =>
      hcont ci m1 hm1 hci

theorem fTcGetCinfo {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k nm nmN m onErr onOk} (hm : inv fr Δ lps k m) (hnm : den.name nm nmN)
    (herr : ∀ ec m', inv fr Δ lps k m' → onErr ec m')
    (hok : ∀ ci cval m', inv fr Δ lps k m' →
      lkenv.find? nmN = some cval → sden.cinfo ci cval → onOk ci m') :
    mTcGetCinfo Γc tc nm onErr onOk m := by
  refine fTcFindCinfo hext hl hm hnm fun ci m1 hm1 hci => ?_
  by_cases h0 : ci = 0#64
  · rw [ite_eq_left h0]; exact fFail hext hl hm1 herr
  · rw [ite_eq_right h0]; obtain ⟨cval, hfv, hsd⟩ := hci h0; exact hok ci cval m1 hm1 hfv hsd

theorem fTcHasEta {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {fr Δ lps k nm nmN m onErr onOk} (hm : inv fr Δ lps k m) (hnm : den.name nm nmN)
    (herr : ∀ ec m', inv fr Δ lps k m' → onErr ec m')
    (hok : ∀ b m', inv fr Δ lps k m' →
      (b = true → ∃ iv, lkenv.find? nmN = some (.inductInfo iv) ∧ iv.hasEta = true) → onOk b m') :
    mTcHasEta Γc tc nm onErr onOk m := by
  refine fTcGetCinfo hext hl hm hnm herr fun ci cval m1 hm1 hfind hci => ?_
  ecallS hext hl.cinfoIsInduct_ok fr Δ lps k ci cval m1 _ hm1 hci fun isI m2 hm2 hisI => ?_
  dsimp only; by_cases hi : isI ≠ 0#32
  · rw [ite_eq_left hi]
    obtain ⟨ivV, rfl⟩ := hisI.mp hi
    ecallS hext hl.cinfoVal_ok fr Δ lps k ci (.inductInfo ivV) m2 _ hm2 hci
      fun iv m3 hm3 hiv _ _ => ?_
    ecallS hext hl.inductHasEta_ok fr Δ lps k iv ivV m3 _ hm3 (hiv ivV rfl) fun he m4 hm4 hhe => ?_
    exact hok (decide (he ≠ 0#32)) m4 hm4 fun hb => ⟨ivV, hfind, hhe.mp (of_decide_eq_true hb)⟩
  · rw [ite_eq_right hi]; exact hok false m2 hm2 fun hc => by cases hc

theorem fCollectAppArgs {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {frBase Δ lps k e eE m cont} (hm : inv frBase Δ lps k m) (he : den.expr e eE)
    (hOom : ∀ m', inv frBase Δ lps k m' → cont 0#64 0#64 0#64 m')
    (hOk : ∀ data sz hd fnE (argEs : List LkExpr) (argPtrs : List (BitVec 64)) fr' m',
      hd ≠ 0#64 → eE = argEs.foldl .app fnE → (∀ f a, fnE ≠ .app f a) →
      den.expr hd fnE → sz.toNat = argEs.length → ∀ (hptrs : argPtrs.length = argEs.length),
      8 * argEs.length < 2 ^ 64 →
      (∀ (i : Nat) (hi : i < argEs.length), den.expr (argPtrs[i]'(by omega)) argEs[i]) →
      u64VecFrame frBase data argPtrs fr' → inv fr' Δ lps k m' →
      cont data sz hd m') :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  ecallS hext hl.getAppNumArgs_ok frBase Δ lps k e eE m _ hm he fun n m1 hm1 hn => ?_; dsimp only
  obtain ⟨fnE, argEs, heEq, hnoApp, hnLen, hnFit⟩ := hn
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : argEs = [] := List.eq_nil_of_length_eq_zero (by rw [← hnLen, hn0]; rfl)
    subst hnil; simp only [List.foldl_nil] at heEq
    have hne : e ≠ 0#64 := hl.denE_ne_zero e eE he
    exact hOk 0#64 0#64 e fnE [] [] frBase m1 hne heEq hnoApp (heEq ▸ he) rfl rfl (by decide)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm1
  · rw [ite_eq_right hn0]
    ecallS hext hl.u64VecAlloc_fresh_ok frBase Δ lps k n m1 _ hm1 (by omega) fun raw m2 h2 => ?_
    dsimp only
    rcases h2 with ⟨rfl, hm2⟩ | ⟨hraw0, hfreshR, capB, old, hcapLe, hcapLt, holdLen, hm2⟩
    · rw [ite_eq_left rfl]; exact hOom m2 hm2
    · rw [ite_eq_right hraw0]
      ecallS hext hl.u64VecFillFwd_ok frBase Δ lps k e eE fnE argEs raw capB old n m2 _ hfreshR hm2
        he heEq hnoApp hnLen holdLen hcapLe hcapLt hraw0
        fun hd argPtrs m3 hhd hfnE hptrsLen hptrsDen hm3 => ?_
      have huf : u64VecFrame frBase raw argPtrs
          (frBase.pushAlloc raw capB (u64VecMem raw capB argPtrs)) := by
        dsimp only [u64VecFrame]; rw [ite_eq_right hraw0]
        exact ⟨hfreshR, capB, by omega, hcapLt, rfl⟩
      exact hOk raw n hd fnE argEs argPtrs _ m3 hhd heEq hnoApp hfnE hnLen hptrsLen hnFit
        hptrsDen huf hm3

theorem fRd64FromU64Vec {env lkenv tc rt st pool envP inv den sden Γext}
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {frBase fr Δ lps k data xs i m cont}
    (huf : u64VecFrame frBase data xs fr) (hm : inv fr Δ lps k m)
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hcont : cont xs[i.toNat] m) :
    mRd64 (data + i * 8#64) cont m := by
  dsimp only [u64VecFrame] at huf
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at huf; rcases huf with ⟨rfl, _⟩; cases hi
  · rw [ite_eq_right hd0] at huf
    rcases huf with ⟨_, capB, _, _, rfl⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    have hsep : (u64VecMem data capB xs ⋆ (frBase.mem ⋆ Core)) m := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    exact u64VecMem_mRd64 hi hfit hsep hcont

theorem fRd64FromObjVec {env lkenv tc rt st pool envP inv den sden Γext}
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {frBase fr Δ lps k data cap xs i m cont}
    (hof : objVecFrame frBase data cap xs fr) (hm : inv fr Δ lps k m)
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hcont : cont xs[i.toNat] m) :
    mRd64 (data + i * 8#64) cont m := by
  dsimp only [objVecFrame] at hof
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at hof; rcases hof with ⟨rfl, _, _⟩; cases hi
  · rw [ite_eq_right hd0] at hof
    rcases hof with ⟨_, capB, _, _, _, rfl⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    have hsep : (u64VecMem data capB xs ⋆ (frBase.mem ⋆ Core)) m := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    exact u64VecMem_mRd64 hi hfit hsep hcont

theorem fObjVecPush {env lkenv tc rt st pool envP inv den sden Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {frBase fr Δ lps k data sz cap xs o m cont}
    (hof : objVecFrame frBase data cap xs fr) (hsz : sz.toNat = xs.length)
    (hoLive : sden.liveObj o) (hm : inv fr Δ lps k m)
    (hFail : ∀ d' s' c' fr' m', objVecFrame frBase d' c' xs fr' → s'.toNat = xs.length →
      inv fr' Δ lps k m' → cont d' s' c' 0#32 m')
    (hOk : ∀ d' s' c' fr' m', objVecFrame frBase d' c' (xs ++ [o]) fr' →
      s'.toNat = xs.length + 1 → inv fr' Δ lps k m' → cont d' s' c' 1#32 m') :
    mObjVecPushExpr Γc rt data sz cap o cont m := by
  have hdoFail : ∀ d' c' fr' m', objVecFrame frBase d' c' xs fr' → inv fr' Δ lps k m' →
      cDec Γc rt o (cDec Γc rt 1#64 (cont d' sz c' 0#32)) m' := fun d' c' fr' m' hof' hm' => by
    ecallS hext hl.dec_ok fr' Δ lps k o m' _ hm' hoLive fun _ m1 hm1 => ?_
    ecallS hext hl.dec_ok fr' Δ lps k 1#64 m1 _ hm1 hl.liveObj_one fun _ m2 hm2 =>
      hFail d' sz c' fr' m2 hof' hsz hm2
  have hdoStore : ∀ d' c' fr' m', objVecFrame frBase d' c' xs fr' → d' ≠ 0#64 →
      xs.length + 1 ≤ c'.toNat → inv fr' Δ lps k m' →
      mWr64 (d' + sz * 8#64) o (cDec Γc rt 1#64 (cont d' (sz + 1#64) c' 1#32)) m' := by
    intro d' c' fr' m' hof' hd0 hltC hm'
    dsimp only [objVecFrame] at hof'; rw [ite_eq_right hd0] at hof'
    rcases hof' with ⟨hfreshD, capB, hcapLe, hcapLt, _, rfl⟩
    obtain ⟨Core, hCore, hRe⟩ := hl.inv_frame_sep hm'
    have hsep : (u64VecMem d' capB xs ⋆ (frBase.mem ⋆ Core)) m' := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    have hszEq : sz = BitVec.ofNat 64 xs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hszEq]
    refine u64VecMem_push_mWr64 (by omega) hcapLt hsep fun m1 hm1 => ?_
    have hm1' : inv (frBase.pushAlloc d' capB (u64VecMem d' capB (xs ++ [o]))) Δ lps k m1 :=
      hRe _ m1 (by fperm hm1)
    have hof2 : objVecFrame frBase d' c' (xs ++ [o])
        (frBase.pushAlloc d' capB (u64VecMem d' capB (xs ++ [o]))) := by
      dsimp only [objVecFrame]; rw [ite_eq_right hd0]
      exact ⟨hfreshD, capB, hcapLe, hcapLt, by simp [hltC], rfl⟩
    have hsz1 : (sz + 1#64).toNat = xs.length + 1 := by
      rw [BitVec.toNat_add, hsz, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    ecallS hext hl.dec_ok _ Δ lps k 1#64 m1 _ hm1' hl.liveObj_one fun _ m2 hm2 => by
      rw [← hszEq]; exact hOk d' (sz + 1#64) c' _ m2 hof2 hsz1 hm2
  dsimp only [mObjVecPushExpr]
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc]
    have hcapBound : 8 * cap.toNat < 2 ^ 64 := by
      dsimp only [objVecFrame] at hof
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at hof; rcases hof with ⟨_, rfl, _⟩; decide
      · rw [ite_eq_right hd0] at hof; rcases hof with ⟨_, capB, h1, h2, _, _⟩; omega
    have hwantNat : (sz + 1#64).toNat = cap.toNat + 1 := by
      rw [hsc, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hult : cap.ult (sz + 1#64) = true := by
      simp only [BitVec.ult, hwantNat, decide_eq_true_eq]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    ecallS hext hl.vecNextCap_ok fr Δ lps k cap (sz + 1#64) m _ hm fun ncap m1 hm1 hnc => ?_
    dsimp only
    by_cases hn0 : ncap = 0#64
    · rw [ite_eq_left hn0]; exact hdoFail data cap fr m1 hof hm1
    · rw [ite_eq_right hn0]
      obtain ⟨hncLe, hncFit⟩ := hnc hn0
      have hxsCap : xs.length = cap.toNat := by rw [← hsz, hsc]
      have hxsNcap : xs.length + 1 ≤ ncap.toNat := by omega
      ecallS hext hl.u64VecAlloc_grow_ok frBase fr Δ lps k data cap ncap xs m1 _ hof hm1
        hn0 (by omega) hncFit fun raw m2 h2 => ?_; dsimp only
      rcases h2 with ⟨rfl, hm2⟩ | ⟨hraw0, fr2, hof2, hm2⟩
      · rw [ite_eq_left rfl]; exact hdoFail data cap fr m2 hof hm2
      · rw [ite_eq_right hraw0]; exact hdoStore raw ncap fr2 m2 hof2 hraw0 hxsNcap hm2
  · rw [ite_eq_right hsc]
    have hd0 : data ≠ 0#64 := by
      intro h0; dsimp only [objVecFrame] at hof; rw [ite_eq_left h0] at hof
      rcases hof with ⟨rfl, rfl, _⟩
      exact hsc (BitVec.eq_of_toNat_eq (by simpa using hsz))
    have hltC : xs.length + 1 ≤ cap.toNat := by
      dsimp only [objVecFrame] at hof; rw [ite_eq_right hd0] at hof
      rcases hof with ⟨_, _, _, _, hle, _⟩
      have hne : sz.toNat ≠ cap.toNat := fun heq => hsc (BitVec.eq_of_toNat_eq heq)
      omega
    exact hdoStore data cap fr m hof hd0 hltC hm

theorem fRd64FromU64Vec_inner {env lkenv tc rt st pool envP inv den sden Γext}
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    {frBase fr1 fr2 Δ lps k d1 xs1 d2 xs2 i m cont}
    (huf1 : u64VecFrame frBase d1 xs1 fr1) (huf2 : u64VecFrame fr1 d2 xs2 fr2)
    (hm : inv fr2 Δ lps k m) (hi : i.toNat < xs1.length) (hfit : 8 * xs1.length < 2 ^ 64)
    (hcont : cont xs1[i.toNat] m) :
    mRd64 (d1 + i * 8#64) cont m := by
  dsimp only [u64VecFrame] at huf1 huf2
  by_cases hd1 : d1 = 0#64
  · rw [ite_eq_left hd1] at huf1; rcases huf1 with ⟨rfl, _⟩; cases hi
  · rw [ite_eq_right hd1] at huf1; rcases huf1 with ⟨_, cap1, _, _, rfl⟩
    by_cases hd2 : d2 = 0#64
    · rw [ite_eq_left hd2] at huf2; rcases huf2 with ⟨_, rfl⟩
      obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
      have hsep : (u64VecMem d1 cap1 xs1 ⋆ (frBase.mem ⋆ Core)) m := by
        dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
      exact u64VecMem_mRd64 hi hfit hsep hcont
    · rw [ite_eq_right hd2] at huf2; rcases huf2 with ⟨_, cap2, _, _, rfl⟩
      obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
      have hsep : (u64VecMem d1 cap1 xs1 ⋆ (u64VecMem d2 cap2 xs2 ⋆ frBase.mem ⋆ Core)) m := by
        dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
      exact u64VecMem_mRd64 hi hfit hsep hcont

/-! ## 3. Complete Proofs of Fields 3, 4, 5, 7 of `TcLowerDefEqStructPart` -/

/-! ### Field 5 (`is_def_eq_args_realizes`) — Both Framed AND Verbatim Unframed! -/

/-- **Field 5 (`isDefEqArgs_framed_realizes`):** walks `leanTcIsDefEqArgsSpec` /
`leanTcDefEqArgsLoop` (`EngineWpCore.lean:2173-2197`) by induction on the argument spines! -/
theorem isDefEqArgs_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t s t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hsame : SameAppHead lps den.expr t s)
    (hdt : denVOfLc env lkenv lps den.expr Δ t t')
    (hds : denVOfLc env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hDefEq : ∀ {fr' a b a' b' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ a a' → denVOfLc env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hsame with ⟨nm, ls1, ls2, args1, args2, hd1, hd2, us1, us2, hl1, hl2, heqv⟩
  rcases hdt with ⟨tE, hdT, hlcT, htrT⟩
  rcases hds with ⟨sE, hdS, hlcS, htrS⟩
  have htEq : tE = args1.foldl .app (.const nm ls1) := hl.denE_func t tE _ hdT hd1
  have hsEq : sE = args2.foldl .app (.const nm ls2) := hl.denE_func s sE _ hdS hd2
  subst htEq; subst hsEq
  have hloop : ∀ (len : Nat) (a1 a2 : List LkExpr) (tp sp : BitVec 64) (tv sv T : VExpr)
      (m0 : Mem 64), a1.length = len → inv fr Δ lps k m0 →
      den.expr tp (a1.foldl .app (.const nm ls1)) →
      den.expr sp (a2.foldl .app (.const nm ls2)) →
      lkExprLC (a1.foldl .app (.const nm ls1)) → lkExprLC (a2.foldl .app (.const nm ls2)) →
      TrExprS env lkenv lps Δ (a1.foldl .app (.const nm ls1)) tv →
      TrExprS env lkenv lps Δ (a2.foldl .app (.const nm ls2)) sv →
      env.HasType lps.length Δ.toVCtx tv T → (∃ Ts, env.HasType lps.length Δ.toVCtx sv Ts) →
      (∀ ok eq err m', inv fr Δ lps k m' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tv sv T) →
        Q (ok, eq, err, ()) m') →
      leanTcDefEqArgsLoop Γc rt tc Q (len + 1) tp sp m0 := by
    intro len; induction len with
    | zero =>
      intro a1 a2 tp sp tv sv T m0 hlen hm0 hdt0 hds0 _ _ htr1 htr2 hT1 _ hQ0
      cases a1 with
      | cons _ _ => cases hlen
      | nil =>
        simp only [List.foldl_nil] at hdt0 htr1
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext hl.tag_expr_ok fr Δ lps k tp (.const nm ls1) m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallS hext hl.tag_expr_ok fr Δ lps k tp (.const nm ls1) m1 _ hm1 hdt0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 5#32)]
        ecallS hext hl.tag_expr_ok fr Δ lps k sp _ m2 _ hm2 hds0 fun m3 hm3 => ?_
        rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
        · simp only [List.foldl_nil] at htr2 ⊢
          dsimp only [lkExprCtorTag]
          refine hQ0 true true 0#32 m3 hm3 fun _ _ => ?_
          cases htr1 with
          | const hl1' =>
            cases htr2 with
            | const hl2' =>
              rw [hl1] at hl1'; injection hl1' with hu1; subst hu1
              rw [hl2] at hl2'; injection hl2' with hu2; subst hu2
              have hwf := hl.inv_ctx_wf fr Δ lps k m0 hm0
              obtain ⟨ci, hci, hlu1, hwf1⟩ := hm.const_inv hwf hT1
              have hlu2 : us2.length = ci.uvars := (VLevel.listEquiv_length heqv).symm.trans hlu1
              have hwf2 := (lkLevelsToVLevels_wf hl2).2
              exact hm.defeq_cast_v hwf (.constDF hci hlu1 hlu2 hwf1 hwf2 heqv) hT1
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkExprCtorTag]
          exact hQ0 true false 0#32 m3 hm3 fun _ hc => by cases hc
    | succ len' ih =>
      intro a1 a2 tp sp tv sv T m0 hlen hm0 hdt0 hds0 hlc1 hlc2 htr1 htr2 hT1 hS1 hQ0
      rcases list_snoc_cases a1 with rfl | ⟨init1, x1, rfl, hlen1⟩
      · cases hlen
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hdt0 hlc1 htr1
      rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
      · simp only [List.foldl_nil] at hds0
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext hl.tag_expr_ok fr Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hl.tag_expr_ok fr Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallS hext hl.tag_expr_ok fr Δ lps k tp _ m2 _ hm2 hdt0 fun m3 hm3 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
        exact hQ0 true false 0#32 m3 hm3 fun _ hc => by cases hc
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hds0 hlc2 htr2
        cases htr1 with
        | @app _ _ _ f1' x1' htrF1 htrX1 =>
        cases htr2 with
        | @app _ _ _ f2' x2' htrF2 htrX2 =>
        have hwf := hl.inv_ctx_wf fr Δ lps k m0 hm0
        obtain ⟨A1, B1, hf1T, hx1T⟩ := hm.app_inv hwf hT1
        obtain ⟨Ts, hsTs⟩ := hS1
        obtain ⟨A2, B2, hf2T, hx2T⟩ := hm.app_inv hwf hsTs
        obtain ⟨hlcF1, hlcX1⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlc1; exact hlc1)
        obtain ⟨hlcF2, hlcX2⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlc2; exact hlc2)
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext hl.tag_expr_ok fr Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hl.tag_expr_ok fr Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hl.ctorGet_ok fr Δ lps k tp _ 1#32 m2 _ hm2 hdt0 (Or.inr rfl)
          fun ta m3 hm3 _ hta _ _ _ _ _ _ _ _ => ?_
        ecallS hext hl.ctorGet_ok fr Δ lps k sp _ 1#32 m3 _ hm3 hds0 (Or.inr rfl)
          fun sa m4 hm4 _ hsa _ _ _ _ _ _ _ _ => ?_
        refine cCall_intro (hDefEq hm4 ⟨x1, hta rfl _ _ rfl, hlcX1, htrX1⟩
          ⟨x2, hsa rfl _ _ rfl, hlcX2, htrX2⟩ hx1T ⟨_, hx2T⟩ fun ok eq err m5 hm5 heqX => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hQ0 false false err m5 hm5 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
          · simp only [↓reduceIte]; exact hQ0 true false 0#32 m5 hm5 fun _ hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hxEq : env.IsDefEq lps.length Δ.toVCtx x1' x2' A1 := heqX rfl rfl
            ecallS hext hl.ctorGet_ok fr Δ lps k tp _ 0#32 m5 _ hm5 hdt0 (Or.inl rfl)
              fun tf m6 hm6 htf _ _ _ _ _ _ _ _ _ => ?_
            ecallS hext hl.ctorGet_ok fr Δ lps k sp _ 0#32 m6 _ hm6 hds0 (Or.inl rfl)
              fun sf m7 hm7 hsf _ _ _ _ _ _ _ _ _ => ?_
            exact ih init1 init2 tf sf f1' f2' (.forallE A1 B1) m7 (by omega) hm7
              (htf rfl _ _ rfl) (hsf rfl _ _ rfl) hlcF1 hlcF2 htrF1 htrF2 hf1T ⟨_, hf2T⟩
              fun ok2 eq2 err2 m8 hm8 hfEq =>
                hQ0 ok2 eq2 err2 m8 hm8 fun hok2 heq2 =>
                  hm.defeq_cast_v hwf (.appDF (hfEq hok2 heq2) hxEq) hT1
  exact ⟨args1.length + 1,
    hloop args1.length args1 args2 t s t' s' A m rfl hinv hd1 hd2 hlcT hlcS htrT htrS htT hsT hQ⟩

/-- **Verbatim Unframed Corollary (`isDefEqArgs_verbatim_realizes`):** matches unmodified
`EngineWpFullCic3.TcLowerDefEqInv.is_def_eq_args_realizes` (lines 204-219) bit-for-bit without
needing `TcFrame` or `lkExprLC` (zero scratch vectors, zero binders)! -/
theorem isDefEqArgs_verbatim_realizes {env : SpecVEnv} {lkenv : LkEnv} {tc : BitVec 64}
    {inv : VLCtx → List LkName → Nat → Mem 64 → Prop} {den : TcDen} {Γext Γc : Env}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hfunc : ∀ p e1 e2, den.expr p e1 → den.expr p e2 → e1 = e2)
    (hctx : ∀ Δ lps k m, inv Δ lps k m → env.CtxWF lps.length Δ.toVCtx)
    (htag : ∀ Δ lps k e eE m (Q : Post [i32]), inv Δ lps k m → den.expr e eE →
      (∀ m', inv Δ lps k m' → Q (lkExprCtorTag eE, ()) m') →
      Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False))
    (hget : ∀ Δ lps k o f a idx m (Q : Post t1), inv Δ lps k m →
      den.expr o (.app f a) → (idx = 0#32 ∨ idx = 1#32) →
      (∀ v m', inv Δ lps k m' →
        (idx = 0#32 → den.expr v f) → (idx = 1#32 → den.expr v a) → Q (v, ()) m') →
      Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False))
    (hext : ExtSub Γext Γc)
    {k Δ lps rt t s t' s' A m Q} (hinv : inv Δ lps k m)
    (hsame : SameAppHead lps den.expr t s)
    (hdt : denVOf env lkenv lps den.expr Δ t t') (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hDefEq : ∀ {a b a' b' T m' Q'}, inv Δ lps k m' →
      denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hsame with ⟨nm, ls1, ls2, args1, args2, hd1, hd2, us1, us2, hl1, hl2, heqv⟩
  rcases hdt with ⟨tE, hdT, htrT⟩; rcases hds with ⟨sE, hdS, htrS⟩
  have htEq : tE = args1.foldl .app (.const nm ls1) := hfunc t tE _ hdT hd1
  have hsEq : sE = args2.foldl .app (.const nm ls2) := hfunc s sE _ hdS hd2
  subst htEq; subst hsEq
  have hloop : ∀ (len : Nat) (a1 a2 : List LkExpr) (tp sp : BitVec 64) (tv sv T : VExpr)
      (m0 : Mem 64), a1.length = len → inv Δ lps k m0 →
      den.expr tp (a1.foldl .app (.const nm ls1)) →
      den.expr sp (a2.foldl .app (.const nm ls2)) →
      TrExprS env lkenv lps Δ (a1.foldl .app (.const nm ls1)) tv →
      TrExprS env lkenv lps Δ (a2.foldl .app (.const nm ls2)) sv →
      env.HasType lps.length Δ.toVCtx tv T → (∃ Ts, env.HasType lps.length Δ.toVCtx sv Ts) →
      (∀ ok eq err m', inv Δ lps k m' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tv sv T) →
        Q (ok, eq, err, ()) m') →
      leanTcDefEqArgsLoop Γc rt tc Q (len + 1) tp sp m0 := by
    intro len; induction len with
    | zero =>
      intro a1 a2 tp sp tv sv T m0 hlen hm0 hdt0 hds0 htr1 htr2 hT1 _ hQ0
      cases a1 with
      | cons _ _ => cases hlen
      | nil =>
        simp only [List.foldl_nil] at hdt0 htr1; dsimp only [leanTcDefEqArgsLoop]
        ecallS hext htag Δ lps k tp (.const nm ls1) m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallS hext htag Δ lps k tp (.const nm ls1) m1 _ hm1 hdt0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 5#32)]
        ecallS hext htag Δ lps k sp _ m2 _ hm2 hds0 fun m3 hm3 => ?_
        rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
        · simp only [List.foldl_nil] at htr2 ⊢; dsimp only [lkExprCtorTag]
          refine hQ0 true true 0#32 m3 hm3 fun _ _ => ?_
          cases htr1 with | const hl1' => cases htr2 with | const hl2' =>
          rw [hl1] at hl1'; injection hl1' with hu1; subst hu1
          rw [hl2] at hl2'; injection hl2' with hu2; subst hu2
          have hwf := hctx Δ lps k m0 hm0
          obtain ⟨ci, hci, hlu1, hwf1⟩ := hm.const_inv hwf hT1
          exact hm.defeq_cast_v hwf (.constDF hci hlu1
            ((VLevel.listEquiv_length heqv).symm.trans hlu1) hwf1 (lkLevelsToVLevels_wf hl2).2 heqv)
            hT1
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkExprCtorTag]
          exact hQ0 true false 0#32 m3 hm3 fun _ hc => by cases hc
    | succ len' ih =>
      intro a1 a2 tp sp tv sv T m0 hlen hm0 hdt0 hds0 htr1 htr2 hT1 hS1 hQ0
      rcases list_snoc_cases a1 with rfl | ⟨init1, x1, rfl, hlen1⟩
      · cases hlen
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hdt0 htr1
      rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
      · simp only [List.foldl_nil] at hds0; dsimp only [leanTcDefEqArgsLoop]
        ecallS hext htag Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext htag Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallS hext htag Δ lps k tp _ m2 _ hm2 hdt0 fun m3 hm3 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
        exact hQ0 true false 0#32 m3 hm3 fun _ hc => by cases hc
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hds0 htr2
        cases htr1 with | @app _ _ _ f1' x1' htrF1 htrX1 =>
        cases htr2 with | @app _ _ _ f2' x2' htrF2 htrX2 =>
        have hwf := hctx Δ lps k m0 hm0
        obtain ⟨A1, B1, hf1T, hx1T⟩ := hm.app_inv hwf hT1
        obtain ⟨Ts, hsTs⟩ := hS1
        obtain ⟨A2, B2, hf2T, hx2T⟩ := hm.app_inv hwf hsTs
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext htag Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext htag Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hget Δ lps k tp _ x1 1#32 m2 _ hm2 hdt0 (Or.inr rfl) fun ta m3 hm3 _ hta => ?_
        ecallS hext hget Δ lps k sp _ x2 1#32 m3 _ hm3 hds0 (Or.inr rfl) fun sa m4 hm4 _ hsa => ?_
        refine cCall_intro (hDefEq hm4 ⟨x1, hta rfl, htrX1⟩
          ⟨x2, hsa rfl, htrX2⟩ hx1T ⟨_, hx2T⟩ fun ok eq err m5 hm5 heqX => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hQ0 false false err m5 hm5 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
          · simp only [↓reduceIte]; exact hQ0 true false 0#32 m5 hm5 fun _ hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            ecallS hext hget Δ lps k tp _ x1 0#32 m5 _ hm5 hdt0 (Or.inl rfl)
              fun tf m6 hm6 htf _ => ?_
            ecallS hext hget Δ lps k sp _ x2 0#32 m6 _ hm6 hds0 (Or.inl rfl)
              fun sf m7 hm7 hsf _ => ?_
            exact ih init1 init2 tf sf f1' f2' (.forallE A1 B1) m7 (by omega) hm7
              (htf rfl) (hsf rfl) htrF1 htrF2 hf1T ⟨_, hf2T⟩
              fun ok2 eq2 err2 m8 hm8 hfEq =>
                hQ0 ok2 eq2 err2 m8 hm8 fun hok2 heq2 =>
                  hm.defeq_cast_v hwf (.appDF (hfEq hok2 heq2) (heqX rfl rfl)) hT1
  exact ⟨args1.length + 1,
    hloop args1.length args1 args2 t s t' s' A m rfl hinv hd1 hd2 htrT htrS htT hsT hQ⟩

/-! ### Field 4 (`is_def_eq_app_realizes`) -/

/-- **Field 4 (`isDefEqApp_framed_realizes`):** walks `leanTcIsDefEqAppSpec` + `collectAppArgsSpec`
+ `leanTcDefEqAppLoop` (`EngineWpDefEq.lean:733-768`) reading BOTH `tData` and `sData` directly
from `u64VecMem` in `TcFrame`! -/
theorem isDefEqApp_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t s t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hdt : denVOfLc env lkenv lps den.expr Δ t t')
    (hds : denVOfLc env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hDefEq : ∀ {fr' a b a' b' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ a a' → denVOfLc env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hdt with ⟨tE, hdT, hlcT, htrT⟩
  rcases hds with ⟨sE, hdS, hlcS, htrS⟩
  dsimp only [leanTcIsDefEqAppSpec]
  ecallS hext hl.tag_expr_ok fr Δ lps k t tE m _ hinv hdT fun m1 hm1 => ?_; dsimp only
  by_cases htt : lkExprCtorTag tE ≠ 5#32
  · rw [ite_eq_left htt]; exact hQ true false 0#32 m1 hm1 fun _ hc => by cases hc
  rw [ite_eq_right htt]
  ecallS hext hl.tag_expr_ok fr Δ lps k s sE m1 _ hm1 hdS fun m2 hm2 => ?_; dsimp only
  by_cases hts : lkExprCtorTag sE ≠ 5#32
  · rw [ite_eq_left hts]; exact hQ true false 0#32 m2 hm2 fun _ hc => by cases hc
  rw [ite_eq_right hts]
  refine fCollectAppArgs hext hl hm2 hdT
    (fun m3 hm3 => by
      rw [ite_eq_left rfl]
      refine fFail hext hl hm3 fun ec m4 hm4 => ?_
      ecallS hext hl.u64VecFree_ok fr fr Δ lps k 0#64 [] m4 _
        (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm4 fun m5 hm5 => ?_
      ecallS hext hl.u64VecFree_ok fr fr Δ lps k 0#64 [] m5 _
        (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm5 fun m6 hm6 =>
          hQ false false ec m6 hm6 fun hc => by cases hc)
    fun tData tSz tFn tFnE tArgEs tPtrs fr1 m3 htFn0 htEq _ hdTFn htSzLen htPtrsLen htFit
      htPtrsDen hufT hm3 => ?_
  rw [ite_eq_right htFn0]
  have hfreeBoth : ∀ sData sPtrs fr2 res m',
      u64VecFrame fr1 sData sPtrs fr2 → inv fr2 Δ lps k m' →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m' := by
    intro sData sPtrs fr2 ⟨ok, eq, err, ⟨⟩⟩ m' hufS hm' hres
    ecallS hext hl.u64VecFree_ok fr1 fr2 Δ lps k sData sPtrs m' _ hufS hm' fun m1' hm1' => ?_
    ecallS hext hl.u64VecFree_ok fr fr1 Δ lps k tData tPtrs m1' _ hufT hm1' fun m2' hm2' =>
      hQ ok eq err m2' hm2' hres
  refine fCollectAppArgs hext hl hm3 hdS
    (fun m4 hm4 => by
      rw [ite_eq_left rfl]
      refine fFail hext hl hm4 fun ec m5 hm5 =>
        hfreeBoth 0#64 [] fr1 (false, false, ec, ()) m5
          (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm5 fun hc => by cases hc)
    fun sData sSz sFn sFnE sArgEs sPtrs fr2 m4 hsFn0 hsEq _ hdSFn hsSzLen hsPtrsLen hsFit
      hsPtrsDen hufS hm4 => ?_
  rw [ite_eq_right hsFn0]
  subst htEq; subst hsEq
  obtain ⟨hlcTFn, hlcTArgs⟩ := lkExprLC_foldl_app hlcT
  obtain ⟨hlcSFn, hlcSArgs⟩ := lkExprLC_foldl_app hlcS
  obtain ⟨tFn', tArgVs, htVLen, htApps, htrTFn, htrTArgs⟩ := trExprS_foldl_app_inv htrT
  obtain ⟨sFn', sArgVs, hsVLen, hsApps, htrSFn, htrSArgs⟩ := trExprS_foldl_app_inv htrS
  have hwf := hl.inv_ctx_wf fr2 Δ lps k m4 hm4
  obtain ⟨⟨Tfn, hTFnT⟩, hTArgsInv⟩ := apps_hasType_inv hm hwf (htApps ▸ htT)
  obtain ⟨Ts, hsTs⟩ := hsT
  obtain ⟨⟨Sfn, hSFnT⟩, hSArgsInv⟩ := apps_hasType_inv hm hwf (hsApps ▸ hsTs)
  refine cCall_intro (hDefEq hm4 ⟨tFnE, hdTFn, hlcTFn, htrTFn⟩ ⟨sFnE, hdSFn, hlcSFn, htrSFn⟩
    hTFnT ⟨Sfn, hSFnT⟩ fun okF feq errF m5 hm5 hFnEq => ?_)
  dsimp only; cases okF
  · simp only [↓reduceIte]; exact hfreeBoth sData sPtrs fr2 _ m5 hufS hm5 fun hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]; cases feq
  · simp only [↓reduceIte]; exact hfreeBoth sData sPtrs fr2 _ m5 hufS hm5 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hszNe : tSz ≠ sSz
  · rw [ite_eq_left hszNe]; exact hfreeBoth sData sPtrs fr2 _ m5 hufS hm5 fun _ hc => by cases hc
  rw [ite_eq_right hszNe]
  have hszEq : tSz = sSz := Decidable.of_not_not hszNe
  have hlenEq : tArgEs.length = sArgEs.length := by rw [← htSzLen, ← hsSzLen, hszEq]
  have hloop : ∀ (rem : Nat) (i : BitVec 64) (mCur : Mem 64) (Ti : VExpr),
      i.toNat + rem = tArgEs.length → inv fr2 Δ lps k mCur →
      env.IsDefEq lps.length Δ.toVCtx (VExpr.apps tFn' (tArgVs.take i.toNat))
        (VExpr.apps sFn' (sArgVs.take i.toNat)) Ti →
      leanTcDefEqAppLoop Γc rt tc tData tSz sData
        (fun res m' => cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m')
        (rem + 1) i mCur := by
    intro rem; induction rem with
    | zero =>
      intro i mCur Ti hi hmC hPref
      dsimp only [leanTcDefEqAppLoop]
      have hge : i.ult tSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hge]; decide)]
      refine hfreeBoth sData sPtrs fr2 (true, true, 0#32, ()) mCur hufS hmC fun _ _ => ?_
      have hiT : tArgVs.take i.toNat = tArgVs := List.take_of_length_le (by omega)
      have hiS : sArgVs.take i.toNat = sArgVs := List.take_of_length_le (by omega)
      rw [hiT, hiS, ← htApps, ← hsApps] at hPref
      exact hm.defeq_cast_v hwf hPref htT
    | succ rem' ih =>
      intro i mCur Ti hi hmC hPref
      dsimp only [leanTcDefEqAppLoop]
      have hlt : i.toNat < tArgEs.length := by omega
      have hult : i.ult tSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
      rw [ite_eq_left hult]
      refine fRd64FromU64Vec_inner hl hufT hufS hmC (by omega) (by omega) ?_
      refine fRd64FromU64Vec hl hufS hmC (by omega) (by omega) ?_
      obtain ⟨Ai, Bi, hPrefT, hArgT⟩ := hTArgsInv i.toNat (by omega)
      obtain ⟨_, _, _, hArgS⟩ := hSArgsInv i.toNat (by omega)
      obtain ⟨tvi, htvi, htrTAi⟩ := htrTArgs i.toNat hlt
      obtain ⟨svi, hsvi, htrSAi⟩ := htrSArgs i.toNat (by omega)
      have htviEq : tvi = tArgVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at htvi; exact (Option.some.inj htvi).symm
      have hsviEq : svi = sArgVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hsvi; exact (Option.some.inj hsvi).symm
      subst htviEq; subst hsviEq
      have hPrefCast : env.IsDefEq lps.length Δ.toVCtx (VExpr.apps tFn' (tArgVs.take i.toNat))
          (VExpr.apps sFn' (sArgVs.take i.toNat)) (.forallE Ai Bi) :=
        hm.defeq_cast_v hwf hPref hPrefT
      refine cCall_intro (hDefEq hmC
        ⟨tArgEs[i.toNat], htPtrsDen i.toNat hlt, hlcTArgs _ (List.getElem_mem hlt), htrTAi⟩
        ⟨sArgEs[i.toNat]'(by omega), hsPtrsDen i.toNat (by omega),
          hlcSArgs _ (List.getElem_mem (by omega)), htrSAi⟩
        hArgT ⟨_, hArgS⟩ fun okA aeq errA mNext hmNext hArgEq => ?_)
      dsimp only; cases okA
      · simp only [↓reduceIte]
        exact hfreeBoth sData sPtrs fr2 _ mNext hufS hmNext fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases aeq
      · simp only [↓reduceIte]
        exact hfreeBoth sData sPtrs fr2 _ mNext hufS hmNext fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hTakeT : tArgVs.take (i + 1#64).toNat =
          tArgVs.take i.toNat ++ [tArgVs[i.toNat]'(by omega)] := by
        rw [hi1]; exact List.take_succ_eq_append_getElem (by omega)
      have hTakeS : sArgVs.take (i + 1#64).toNat =
          sArgVs.take i.toNat ++ [sArgVs[i.toNat]'(by omega)] := by
        rw [hi1]; exact List.take_succ_eq_append_getElem (by omega)
      have hStep : env.IsDefEq lps.length Δ.toVCtx
          (VExpr.apps tFn' (tArgVs.take (i + 1#64).toNat))
          (VExpr.apps sFn' (sArgVs.take (i + 1#64).toNat))
          (Bi.inst (tArgVs[i.toNat]'(by omega)) 0) := by
        rw [hTakeT, hTakeS, VExpr.apps_append, VExpr.apps_append]
        exact .appDF hPrefCast (hArgEq rfl rfl)
      exact ih (i + 1#64) mNext _ (by omega) hmNext hStep
  exact ⟨tArgEs.length + 1, hloop tArgEs.length 0#64 m5 Tfn (by simp) hm5 (hFnEq rfl rfl)⟩

/-! ### Field 7 (`try_eta_exp_realizes`) -/

/-- **Field 7 (`tryEtaExp_framed_realizes`):** walks `leanTcTryEtaExpansionCoreSpec` +
`leanTcTryEtaExpFallback` (`EngineWpDefEq.lean:775-827`), proving $\eta$-expansion soundness via
`trExprS_pushLam_of_lc` + `VEnv.IsDefEq.eta`! -/
theorem tryEtaExp_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t s t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hdt : denVOfLc env lkenv lps den.expr Δ t t')
    (hds : denVOfLc env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hInfer : ∀ {fr' x xE m' Q'}, inv fr' Δ lps k m' → den.expr x xE → lkExprLC xE →
      TcInferPre env lkenv lps Δ true xE →
      (∀ r m'', inv fr' Δ lps k m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ xE r ∧
          ∀ rE, den.expr r rE → lkExprLC rE) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnf : ∀ {fr' x x' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', inv fr' Δ lps k m'' →
        (r ≠ 0#64 → ∃ r', denVOfLc env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEq : ∀ {fr' a b a' b' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ a a' → denVOfLc env lkenv lps den.expr Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hEta : ∀ {fr' x x' T m' Q'}, inv fr' Δ lps k m' →
      denVOfLc env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err m'', inv fr' Δ lps k m'' →
        (ok = true → hv = true → ∃ r', denVOfLc env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf fr Δ lps k m hinv
  obtain ⟨Ts, hsTs⟩ := hsT
  have hFallback : ∀ m0, inv fr Δ lps k m0 → leanTcTryEtaExpFallback Γc rt tc t s Q m0 := by
    intro m0 hm0; dsimp only [leanTcTryEtaExpFallback]
    refine cCall_intro (hEta hm0 hds hsTs fun ok hv ns err m1 hm1 hns => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false false err m1 hm1 fun hc => by cases hc
    simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQ true false 0#32 m1 hm1 fun _ hc => by cases hc
    simp only [↓reduceIte]
    obtain ⟨r', hdr', hdeqR⟩ := hns rfl rfl
    have hnsLive : sden.liveObj ns := let ⟨_, hd, _, _⟩ := hdr'; hl.liveObj_of_expr ns _ hd
    refine cCall_intro (hDefEq hm1 hdt hdr' htT ⟨Ts, hdeqR.refl_r⟩
      fun ok2 eq2 err2 m2 hm2 htr => ?_)
    ecallS hext hl.dec_ok fr Δ lps k ns m2 _ hm2 hnsLive fun _ m3 hm3 =>
      hQ ok2 eq2 err2 m3 hm3 fun hok2 heq2 =>
        let htr' := htr hok2 heq2
        .trans htr' (hm.defeq_cast_v hwf hdeqR.symm htr'.refl_r)
  rcases hdt with ⟨tE, hdT, hlcT, htrT⟩
  rcases hds with ⟨sE, hdS, hlcS, htrS⟩
  dsimp only [leanTcTryEtaExpansionCoreSpec]
  ecallS hext hl.tag_expr_ok fr Δ lps k t tE m _ hinv hdT fun m1 hm1 => ?_; dsimp only
  by_cases htt : lkExprCtorTag tE = 6#32
  · rw [ite_eq_left htt]
    ecallS hext hl.tag_expr_ok fr Δ lps k s sE m1 _ hm1 hdS fun m2 hm2 => ?_; dsimp only
    by_cases hts : lkExprCtorTag sE = 6#32
    · rw [ite_eq_left hts]; exact hFallback m2 hm2
    rw [ite_eq_right hts]
    refine cCall_intro (hInfer hm2 hdS hlcS (fun _ => ⟨s', Ts, htrS, hsTs⟩)
      fun rawSt0 m3 hm3 hinf => ?_)
    have hst0Live : rawSt0 ≠ 0#64 → sden.liveObj rawSt0 := fun h0 =>
      let ⟨⟨st0E, _, _, _, hd, _⟩, _⟩ := hinf h0; hl.liveObj_of_expr rawSt0 st0E hd
    refine fAdoptTcRes hext hl hm3 hst0Live
      (fun ec m4 hm4 => hQ false false ec m4 hm4 fun hc => by cases hc) fun hst0 => ?_
    obtain ⟨⟨st0E, s0', st0', u0, hdSt0, _, htrS0, htrSt0, hs0T, hst0Sort⟩, hlcSt0⟩ := hinf hst0
    have hsEq0 : env.IsDefEq lps.length Δ.toVCtx s0' s' st0' :=
      hm.tr_defeq hwf hdS htrS0 htrS hs0T
    have hsSt0 : env.HasType lps.length Δ.toVCtx s' st0' := hsEq0.refl_r
    refine cCall_intro (hWhnf hm3 ⟨st0E, hdSt0, hlcSt0 st0E hdSt0, htrSt0⟩ hst0Sort
      fun rawSty m4 hm4 hwh => ?_)
    have hstyLive : rawSty ≠ 0#64 → sden.liveObj rawSty := fun h0 =>
      let ⟨_, ⟨e, hd, _, _⟩, _⟩ := hwh h0; hl.liveObj_of_expr rawSty e hd
    refine fAdoptTcRes hext hl hm4 hstyLive
      (fun ec m5 hm5 => by
        ecallS hext hl.dec_ok fr Δ lps k rawSt0 m5 _ hm5 (hl.liveObj_of_expr rawSt0 st0E hdSt0)
          fun _ m6 hm6 => hQ false false ec m6 hm6 fun hc => by cases hc)
      fun hsty0 => ?_
    obtain ⟨sTy', ⟨sTyE, hdSTy, hlcSTy, htrSTy⟩, hwhEq⟩ := hwh hsty0
    have hsSTy : env.HasType lps.length Δ.toVCtx s' sTy' := .defeq hwhEq hsSt0
    ecallS hext hl.tag_expr_ok fr Δ lps k rawSty sTyE m4 _ hm4 hdSTy fun m5 hm5 => ?_; dsimp only
    by_cases hpi : lkExprCtorTag sTyE ≠ 7#32
    · rw [ite_eq_left hpi]
      ecallS hext hl.dec_ok fr Δ lps k rawSty m5 _ hm5 (hl.liveObj_of_expr rawSty sTyE hdSTy)
        fun _ m6 hm6 => ?_
      ecallS hext hl.dec_ok fr Δ lps k rawSt0 m6 _ hm6 (hl.liveObj_of_expr rawSt0 st0E hdSt0)
        fun _ m7 hm7 => hQ true false 0#32 m7 hm7 fun _ hc => by cases hc
    rw [ite_eq_right hpi]
    have hsPiE : ∃ bnE bdE bbE biE, sTyE = .forallE bnE bdE bbE biE := by
      cases sTyE <;> simp [lkExprCtorTag] at hpi; exact ⟨_, _, _, _, rfl⟩
    obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hsPiE
    cases htrSTy with | @forallE _ _ _ _ _ A_s B_s htrBd htrBb =>
    obtain ⟨hlcBd, _⟩ := nat_max_eq_zero (by
      dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcSTy; exact hlcSTy)
    obtain ⟨uA, hAsSort⟩ := hm.pi_inv hwf ⟨.forallE bnE bdE bbE biE, hdSTy, .forallE htrBd htrBb⟩
      hwhEq.refl_r
    ecallS hext hl.box_ok fr Δ lps k 0#64 m5 _ hm5 (by decide) fun bx m6 hm6 hbx => ?_
    ecallS hext hl.mkBvar_ok fr Δ lps k bx 0 m6 _ hm6 hbx fun b0Raw m7 hm7 hb0 => ?_
    refine fAdoptExpr hext hl hm7
      (fun ec m8 hm8 => by
        ecallS hext hl.dec_ok fr Δ lps k rawSty m8 _ hm8 (hl.liveObj_of_expr rawSty _ hdSTy)
          fun _ m9 hm9 => ?_
        ecallS hext hl.dec_ok fr Δ lps k rawSt0 m9 _ hm9 (hl.liveObj_of_expr rawSt0 st0E hdSt0)
          fun _ m10 hm10 => hQ false false ec m10 hm10 fun hc => by cases hc)
      fun hb00 => ?_
    ecallS hext hl.inc_ok fr Δ lps k s m7 _ hm7 (hl.liveObj_of_expr s sE hdS) fun m8 hm8 => ?_
    ecallS hext hl.mkApp_ok fr Δ lps k s b0Raw sE (.bvar 0) m8 _ hm8 hdS (hb0 hb00)
      fun appRaw m9 hm9 happ => ?_
    refine fAdoptExpr hext hl hm9
      (fun ec m10 hm10 => by
        ecallS hext hl.dec_ok fr Δ lps k 1#64 m10 _ hm10 hl.liveObj_one fun _ m11 hm11 => ?_
        ecallS hext hl.dec_ok fr Δ lps k rawSty m11 _ hm11 (hl.liveObj_of_expr rawSty _ hdSTy)
          fun _ m12 hm12 => ?_
        ecallS hext hl.dec_ok fr Δ lps k rawSt0 m12 _ hm12 (hl.liveObj_of_expr rawSt0 st0E hdSt0)
          fun _ m13 hm13 => hQ false false ec m13 hm13 fun hc => by cases hc)
      fun happ0 => ?_
    ecallS hext hl.ctorGet_ok fr Δ lps k rawSty _ 0#32 m9 _ hm9 hdSTy (Or.inl rfl)
      fun bn m10 hm10 _ _ _ _ _ hbn _ _ _ _ => ?_
    ecallS hext hl.inc_ok fr Δ lps k bn m10 _ hm10 (hl.liveObj_of_name bn bnE (hbn rfl _ _ _ _ rfl))
      fun m11 hm11 => ?_
    ecallS hext hl.ctorGet_ok fr Δ lps k rawSty _ 1#32 m11 _ hm11 hdSTy (Or.inr (Or.inl rfl))
      fun bd m12 hm12 _ _ _ _ _ _ hbd _ _ _ => ?_
    ecallS hext hl.inc_ok fr Δ lps k bd m12 _ hm12 (hl.liveObj_of_expr bd bdE (hbd rfl _ _ _ _ rfl))
      fun m13 hm13 => ?_
    ecallS hext hl.binderInfo_ok fr Δ lps k rawSty _ m13 _ hm13 hdSTy trivial
      fun bi m14 hm14 hbi _ => ?_
    ecallS hext hl.mkLam_ok fr Δ lps k bn bd appRaw bi bnE bdE (.app sE (.bvar 0)) biE m14 _ hm14
      (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) (happ happ0) (hbi _ _ _ _ rfl)
      fun lamRaw m15 hm15 hlam => ?_
    refine fAdoptExpr hext hl hm15
      (fun ec m16 hm16 => fDec1N hext hl 2 hm16 fun m17 hm17 => by
        ecallS hext hl.dec_ok fr Δ lps k rawSty m17 _ hm17 (hl.liveObj_of_expr rawSty _ hdSTy)
          fun _ m18 hm18 => ?_
        ecallS hext hl.dec_ok fr Δ lps k rawSt0 m18 _ hm18 (hl.liveObj_of_expr rawSt0 st0E hdSt0)
          fun _ m19 hm19 => hQ false false ec m19 hm19 fun hc => by cases hc)
      fun hlam0 => ?_
    have hlcNewS : lkExprLC (.lam bnE bdE (.app sE (.bvar 0)) biE) := by
      dsimp only [lkExprLC, LkExpr.structLooseBVarRange] at hlcBd hlcS ⊢
      rw [hlcBd, hlcS]; rfl
    have htrNewS : TrExprS env lkenv lps Δ (.lam bnE bdE (.app sE (.bvar 0)) biE)
        (.lam A_s (.app (s'.liftN 1 0) (.bvar 0))) :=
      .lam htrBd (.app
        (trExprS_pushLam_of_lc hm.closed hlcS (fun _ h => nomatch h) htrS) (.bvar rfl))
    have hetaS : env.IsDefEq lps.length Δ.toVCtx (.lam A_s (.app (s'.liftN 1 0) (.bvar 0))) s'
        (.forallE A_s B_s) := .eta hsSTy hAsSort
    refine cCall_intro (hDefEq hm15 ⟨tE, hdT, hlcT, htrT⟩
      ⟨_, hlam hlam0, hlcNewS, htrNewS⟩ htT ⟨_, hetaS.refl_l⟩ fun okE eqE errE m16 hm16 htNew => ?_)
    ecallS hext hl.dec_ok fr Δ lps k lamRaw m16 _ hm16 (hl.liveObj_of_expr lamRaw _ (hlam hlam0))
      fun _ m17 hm17 =>
        fDec1N hext hl 2 hm17 fun m18 hm18 => by
          ecallS hext hl.dec_ok fr Δ lps k rawSty m18 _ hm18 (hl.liveObj_of_expr rawSty _ hdSTy)
            fun _ m19 hm19 => ?_
          ecallS hext hl.dec_ok fr Δ lps k rawSt0 m19 _ hm19 (hl.liveObj_of_expr rawSt0 st0E hdSt0)
            fun _ m20 hm20 =>
              hQ okE eqE errE m20 hm20 fun hokE heqE =>
                let htN := htNew hokE heqE
                .trans htN (hm.defeq_cast_v hwf hetaS htN.refl_r)
  · rw [ite_eq_right htt]; exact hFallback m1 hm1

/-! ### Field 3 (`is_def_eq_binding_realizes`) -/

private theorem lkExpr_instRev_lam (nm : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (subst : List LkExpr) :
    (LkExpr.lam nm d b bi).instantiatePure 0 subst true =
      .lam nm (d.instantiatePure 0 subst true) (b.instantiatePure 1 subst true) bi := by
  cases subst with
  | nil =>
    rw [LkExpr.instantiatePure]; simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1 <;> (unfold LkExpr.instantiatePure; rfl)
  | cons _ _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

private theorem lkExpr_instRev_forallE (nm : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (subst : List LkExpr) :
    (LkExpr.forallE nm d b bi).instantiatePure 0 subst true =
      .forallE nm (d.instantiatePure 0 subst true) (b.instantiatePure 1 subst true) bi := by
  cases subst with
  | nil =>
    rw [LkExpr.instantiatePure]; simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1 <;> (unfold LkExpr.instantiatePure; rfl)
  | cons _ _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

theorem den_snoc_helper {denE : BitVec 64 → LkExpr → Prop}
    {ptrs : List (BitVec 64)} {es es' : List LkExpr} {p : BitVec 64} {e : LkExpr}
    (hlen : ptrs.length = es.length) (hsub : es' = es ++ [e])
    (hden : ∀ (i : Nat) (hi : i < ptrs.length), denE ptrs[i] (es[i]'(by omega)))
    (hp : denE p e) :
    ∃ (hlen' : (ptrs ++ [p]).length = es'.length),
      ∀ (i : Nat) (hi : i < (ptrs ++ [p]).length), denE (ptrs ++ [p])[i] (es'[i]'(by omega)) := by
  have hlen' : (ptrs ++ [p]).length = es'.length := by
    rw [hsub]; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨hlen', fun i hi => ?_⟩
  have hle : i < ptrs.length ∨ i = ptrs.length := by
    simp only [List.length_append, List.length_singleton] at hi; omega
  rcases hle with hlt | rfl
  · have h1 : (ptrs ++ [p])[i] = ptrs[i] := List.getElem_append_left hlt
    have hiS : i < (es ++ [e]).length := by simp only [List.length_append]; omega
    have h2 : es'[i]'(by omega) = es[i]'(by omega) := by
      have h' : (es ++ [e])[i]'hiS = es[i]'(by omega) := List.getElem_append_left (by omega)
      simpa only [hsub] using h'
    rw [h1, h2]; exact hden i hlt
  · have h1 : (ptrs ++ [p])[ptrs.length]'(by omega) = p := by simp
    have h2 : es'[ptrs.length]'(by omega) = e := by
      simp only [hsub, hlen, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_cons_zero]
    rw [h1, h2]; exact hp

private theorem bindStep_framed {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr : TcFrame} {k : Nat} {Δ : VLCtx} {lps : List LkName} {sh sn : BitVec 64}
    {t' s' A : VExpr} {Q : Post tExpB}
    (hClean : ∀ data sz cap (ptrs : List (BitVec 64)) frC ΔC (res : Tup Val tExpB) m',
      objVecFrame fr data cap ptrs frC → sz.toNat = ptrs.length →
      (∀ p ∈ ptrs, sden.liveObj p) → inv frC ΔC lps k m' →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcBindClean Γc rt tc sh sn data sz Q res m')
    (hDefEq : ∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    {data sz cap tC sC : BitVec 64} {ptrs : List (BitVec 64)}
    {pref : List LkExpr} {fids : List LkName} {frC : TcFrame} {ΔC : VLCtx}
    {tCE sCE : LkExpr} {tC' sC' TC : VExpr} {mB : Mem 64}
    {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hof : objVecFrame fr data cap ptrs frC) (hsz : sz.toNat = ptrs.length)
    (hmB : inv frC ΔC lps k mB) (hdtC : den.expr tC tCE) (hdsC : den.expr sC sCE)
    (hlen : ptrs.length = (pref ++ fids.map LkExpr.fvar).length)
    (hdenS : ∀ (i : Nat) (hi : i < ptrs.length),
      den.expr ptrs[i] ((pref ++ fids.map LkExpr.fvar)[i]'(by omega)))
    (hlcS : ∀ x ∈ pref ++ fids.map LkExpr.fvar, lkExprLC x)
    (hbvT : tCE.structLooseBVarRange ≤ fids.length)
    (hbvS : sCE.structLooseBVarRange ≤ fids.length)
    (hKindC : ((∃ tnm td tb tbi, tCE = .lam tnm td tb tbi) ∧
        (∃ snm sd sb sbi, sCE = .lam snm sd sb sbi)) ∨
      ((∃ tnm td tb tbi, tCE = .forallE tnm td tb tbi) ∧
        (∃ snm sd sb sbi, sCE = .forallE snm sd sb sbi)))
    (htrTC : TrExprS env lkenv lps ΔC
      (tCE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true) tC')
    (htrSC : TrExprS env lkenv lps ΔC
      (sCE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true) sC')
    (hTTC : env.HasType lps.length ΔC.toVCtx tC' TC)
    (hSTC : ∃ Ts, env.HasType lps.length ΔC.toVCtx sC' Ts)
    (kBack : env.IsDefEq lps.length ΔC.toVCtx tC' sC' TC → env.IsDefEq lps.length Δ.toVCtx t' s' A)
    (hNext : ∀ (d' sz' c' tb sb : BitVec 64) (ptrs' : List (BitVec 64)) (pref' : List LkExpr)
      (fids' : List LkName) (fr' : TcFrame) (Δ' : VLCtx) (tbE sbE : LkExpr) (tb' sb' TB' : VExpr)
      (m' : Mem 64),
      let sub' := pref' ++ fids'.map LkExpr.fvar
      lkExprSize tbE < lkExprSize tCE →
      objVecFrame fr d' c' ptrs' fr' → sz'.toNat = ptrs'.length → inv fr' Δ' lps k m' →
      den.expr tb tbE → den.expr sb sbE → ∀ (hl' : ptrs'.length = sub'.length),
      (∀ (i : Nat) (hi : i < ptrs'.length), den.expr ptrs'[i] (sub'[i]'(by omega))) →
      (∀ x ∈ sub', lkExprLC x) →
      tbE.structLooseBVarRange ≤ fids'.length → sbE.structLooseBVarRange ≤ fids'.length →
      TrExprS env lkenv lps Δ' (tbE.instantiatePure 0 sub' true) tb' →
      TrExprS env lkenv lps Δ' (sbE.instantiatePure 0 sub' true) sb' →
      env.HasType lps.length Δ'.toVCtx tb' TB' → (∃ Ts, env.HasType lps.length Δ'.toVCtx sb' Ts) →
      (env.IsDefEq lps.length Δ'.toVCtx tb' sb' TB' → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      kNext d' sz' c' tb sb m') :
    leanTcBindBody Γc rt tc st sh sn data sz cap tC sC kNext Q mB := by
  let substEs := pref ++ fids.map LkExpr.fvar
  have hLivePtrs : ∀ p ∈ ptrs, sden.liveObj p := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact hl.liveObj_of_expr _ _ (hdenS i hi)
  have hwfC := hl.inv_ctx_wf frC ΔC lps k mB hmB
  obtain ⟨TsC, hSC⟩ := hSTC
  have hDecomp : ∃ (tnm snm : LkName) (tdE tbE sdE sbE : LkExpr) (tbi sbi : LkBinderInfo)
      (At As bt bs Bt Bs : VExpr) (uAt uAs : VLevel),
      ((tCE = .lam tnm tdE tbE tbi ∧ sCE = .lam snm sdE sbE sbi) ∨
       (tCE = .forallE tnm tdE tbE tbi ∧ sCE = .forallE snm sdE sbE sbi)) ∧
      TrExprS env lkenv lps ΔC (tdE.instantiatePure 0 substEs true) At ∧
      TrExprS env lkenv lps (ΔC.pushLam none At) (tbE.instantiatePure 1 substEs true) bt ∧
      TrExprS env lkenv lps ΔC (sdE.instantiatePure 0 substEs true) As ∧
      TrExprS env lkenv lps (ΔC.pushLam none As) (sbE.instantiatePure 1 substEs true) bs ∧
      env.HasType lps.length ΔC.toVCtx At (.sort uAt) ∧
      env.HasType lps.length (At :: ΔC.toVCtx) bt Bt ∧
      env.HasType lps.length ΔC.toVCtx As (.sort uAs) ∧
      env.HasType lps.length (As :: ΔC.toVCtx) bs Bs ∧
      (env.IsDefEq lps.length ΔC.toVCtx At As (.sort uAt) →
       env.IsDefEq lps.length (At :: ΔC.toVCtx) bt bs Bt →
       env.IsDefEq lps.length ΔC.toVCtx tC' sC' TC) := by
    rcases hKindC with ⟨⟨tnm, tdE, tbE, tbi, rfl⟩, ⟨snm, sdE, sbE, sbi, rfl⟩⟩ |
      ⟨⟨tnm, tdE, tbE, tbi, rfl⟩, ⟨snm, sdE, sbE, sbi, rfl⟩⟩
    · rw [lkExpr_instRev_lam] at htrTC htrSC
      cases htrTC with | @lam _ _ _ _ _ At bt htrAt htrBt =>
      cases htrSC with | @lam _ _ _ _ _ As bs htrAs htrBs =>
      obtain ⟨uAt, Bt, hAtT, hbtT⟩ := hm.lam_inv hwfC hTTC
      obtain ⟨uAs, Bs, hAsT, hbsT⟩ := hm.lam_inv hwfC hSC
      exact ⟨tnm, snm, tdE, tbE, sdE, sbE, tbi, sbi, At, As, bt, bs, Bt, Bs, uAt, uAs,
        Or.inl ⟨rfl, rfl⟩, htrAt, htrBt, htrAs, htrBs, hAtT, hbtT, hAsT, hbsT,
        fun hdom hb => hm.defeq_cast_v hwfC (.lamDF hdom hb) hTTC⟩
    · rw [lkExpr_instRev_forallE] at htrTC htrSC
      cases htrTC with | @forallE _ _ _ _ _ At bt htrAt htrBt =>
      cases htrSC with | @forallE _ _ _ _ _ As bs htrAs htrBs =>
      obtain ⟨uAt, vAt, hAtT, hbtT⟩ := hm.forallE_inv hwfC hTTC
      obtain ⟨uAs, vAs, hAsT, hbsT⟩ := hm.forallE_inv hwfC hSC
      exact ⟨tnm, snm, tdE, tbE, sdE, sbE, tbi, sbi, At, As, bt, bs, .sort vAt, .sort vAs,
        uAt, uAs, Or.inr ⟨rfl, rfl⟩, htrAt, htrBt, htrAs, htrBs, hAtT, hbtT, hAsT, hbsT,
        fun hdom hb => hm.defeq_cast_v hwfC (.forallEDF hdom hb) hTTC⟩
  obtain ⟨tnm, snm, tdE, tbE, sdE, sbE, tbi, sbi, At, As, bt, bs, Bt, Bs, uAt, uAs,
    hK, htrAt, htrBt, htrAs, htrBs, hAtT, hbtT, hAsT, hbsT, hComb⟩ := hDecomp
  have hbvTd : tdE.structLooseBVarRange ≤ fids.length := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvT
       have : max tdE.structLooseBVarRange (tbE.structLooseBVarRange - 1) ≤ fids.length := hbvT
       omega)
  have hbvTb : tbE.structLooseBVarRange ≤ fids.length + 1 := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvT
       have : max tdE.structLooseBVarRange (tbE.structLooseBVarRange - 1) ≤ fids.length := hbvT
       omega)
  have hbvSd : sdE.structLooseBVarRange ≤ fids.length := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvS
       have : max sdE.structLooseBVarRange (sbE.structLooseBVarRange - 1) ≤ fids.length := hbvS
       omega)
  have hbvSb : sbE.structLooseBVarRange ≤ fids.length + 1 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvS
       have : max sdE.structLooseBVarRange (sbE.structLooseBVarRange - 1) ≤ fids.length := hbvS
       omega)
  have hszTb : lkExprSize tbE < lkExprSize tCE := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp only [lkExprSize]; omega)
  have hlenS : fids.length ≤ substEs.length := by
    simp only [substEs, List.length_append, List.length_map]; omega
  have hlcTdI : lkExprLC (tdE.instantiatePure 0 substEs true) := lkExpr_instRev_lc hlcS (by omega)
  have hlcSdI : lkExprLC (sdE.instantiatePure 0 substEs true) := lkExpr_instRev_lc hlcS (by omega)
  have hvt1 : CtorGetValid tCE 1#32 := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr (Or.inl rfl)
  have hvs1 : CtorGetValid sCE 1#32 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr (Or.inl rfl)
  have hvt2 : CtorGetValid tCE 2#32 := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr (Or.inr rfl)
  have hvs2 : CtorGetValid sCE 2#32 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr (Or.inr rfl)
  have hvs0 : CtorGetValid sCE 0#32 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inl rfl
  have hbiS : IsBinderExpr sCE := by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  dsimp only [leanTcBindBody]
  ecallS hext hl.ctorGet_ok frC ΔC lps k tC tCE 1#32 mB _ hmB hdtC hvt1
    fun td m2 hm2 _ _ _ htdL _ _ htdP _ _ _ => ?_
  have htdE : den.expr td tdE := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact htdL rfl _ _ _ _ rfl
    · exact htdP rfl _ _ _ _ rfl
  ecallS hext hl.ctorGet_ok frC ΔC lps k sC sCE 1#32 m2 _ hm2 hdsC hvs1
    fun sd m3 hm3 _ _ _ hsdL _ _ hsdP _ _ _ => ?_
  have hsdE : den.expr sd sdE := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hsdL rfl _ _ _ _ rfl
    · exact hsdP rfl _ _ _ _ rfl
  let mkFresh (tb sb vstF : BitVec 64) (m4' : Mem 64) : Prop :=
    cGet Γc sC 0#32 (fun sNm =>
    cCall1 Γc "lk_expr_binder_info" t1 i32 (sC, ()) (fun sBi =>
    cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
      (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
        mAdoptExpr Γc tc fvRaw
          (fun ec => cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn data sz Q
            (false, false, ec, ())))
          (fun fv =>
            mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m5' =>
              if okP = 0#32 then
                mTcFailOom Γc tc (fun ec =>
                  cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn d' s' Q
                    (false, false, ec, ()))) m5'
              else cDec Γc rt vstF (kNext d' s' c' tb sb) m5'))))) m4'
  let doLoose (vst : BitVec 64) (hasVst : Bool) (tb sb : BitVec 64) (m3' : Mem 64) : Prop :=
    if hasVst = true then mkFresh tb sb vst m3'
    else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
      mAdoptExpr Γc tc rawV
        (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q (false, false, ec, ())))
        (fun vNew => cDec Γc rt vst (mkFresh tb sb vNew))) m3'
  let afterDom (vst : BitVec 64) (hasVst : Bool) (m4 : Mem 64) : Prop :=
    cGet Γc tC 2#32 (fun tb => cGet Γc sC 2#32 (fun sb =>
    cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (tb, ()) (fun htb m3' =>
      if htb ≠ 0#32 then doLoose vst hasVst tb sb m3'
      else cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (sb, ()) (fun hsb m4' =>
        if hsb ≠ 0#32 then doLoose vst hasVst tb sb m4'
        else cCall1 Γc "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
          mAdoptExpr Γc tc dcRaw
            (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q
              (false, false, ec, ())))
            (fun dc =>
              mObjVecPushExpr Γc rt data sz cap dc (fun d' s' c' okP m5' =>
                if okP = 0#32 then
                  mTcFailOom Γc tc (fun ec =>
                    cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn d' s' Q
                      (false, false, ec, ()))) m5'
                else cDec Γc rt vst (kNext d' s' c' tb sb) m5'))) m4') m3'))) m4
  have hAfterDom : ∀ vst hasVst m4, inv frC ΔC lps k m4 → sden.liveObj vst →
      env.IsDefEq lps.length ΔC.toVCtx At As (.sort uAt) →
      (hasVst = true → den.expr vst (sdE.instantiatePure 0 substEs true)) →
      afterDom vst hasVst m4 := by
    intro vst hasVst m4 hm4 hvstLive hdomEq hvstDen
    dsimp only [afterDom]
    ecallS hext hl.ctorGet_ok frC ΔC lps k tC tCE 2#32 m4 _ hm4 hdtC hvt2
      fun tb m5 hm5 _ _ _ _ htbL _ _ htbP _ _ => ?_
    have htbE : den.expr tb tbE := by
      rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact htbL rfl _ _ _ _ rfl
      · exact htbP rfl _ _ _ _ rfl
    ecallS hext hl.ctorGet_ok frC ΔC lps k sC sCE 2#32 m5 _ hm5 hdsC hvs2
      fun sb m6 hm6 _ _ _ _ hsbL _ _ hsbP _ _ => ?_
    have hsbE : den.expr sb sbE := by
      rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hsbL rfl _ _ _ _ rfl
      · exact hsbP rfl _ _ _ _ rfl
    have hDoLoose : ∀ mL, inv frC ΔC lps k mL → doLoose vst hasVst tb sb mL := by
      intro mL hmL; dsimp only [doLoose]
      have hMkFresh : ∀ vstF mF, inv frC ΔC lps k mF →
          den.expr vstF (sdE.instantiatePure 0 substEs true) → mkFresh tb sb vstF mF := by
        intro vstF mF hmF hvstF; dsimp only [mkFresh]
        have hvstFLive := hl.liveObj_of_expr vstF _ hvstF
        ecallS hext hl.ctorGet_ok frC ΔC lps k sC sCE 0#32 mF _ hmF hdsC hvs0
          fun sNm mF1 hmF1 _ _ hsNmL _ _ hsNmP _ _ _ _ => ?_
        have hsNmE : den.name sNm snm := by
          rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hsNmL rfl _ _ _ _ rfl
          · exact hsNmP rfl _ _ _ _ rfl
        ecallS hext hl.binderInfo_ok frC ΔC lps k sC sCE mF1 _ hmF1 hdsC hbiS
          fun sBi mF2 hmF2 _ _ => ?_
        ecallS hext hl.mkCdeclFresh_ok frC ΔC lps k sNm snm vstF sBi
          (sdE.instantiatePure 0 substEs true) As uAs mF2 _ hmF2 hsNmE hvstF hlcSdI htrAs hAsT
          fun fvRaw mF3 hfv => ?_
        rcases hfv with ⟨rfl, hmF3⟩ | ⟨hfv0, fid, hfresh, hdenFv, hmF3⟩
        · refine fAdoptExpr hext hl hmF3
            (fun ec mE hmE => by
              ecallS hext hl.dec_ok frC ΔC lps k vstF mE _ hmE hvstFLive fun _ mE1 hmE1 =>
                hClean data sz cap ptrs frC ΔC _ mE1 hof hsz hLivePtrs hmE1 fun hc => by cases hc)
            fun hc => absurd rfl hc
        · refine fAdoptExpr hext hl hmF3
            (fun ec mE hmE => by
              ecallS hext hl.dec_ok frC (ΔC.pushLam (some fid) As) lps k vstF mE _ hmE hvstFLive
                fun _ mE1 hmE1 =>
                  hClean data sz cap ptrs frC (ΔC.pushLam (some fid) As) _ mE1 hof hsz hLivePtrs
                    hmE1 fun hc => by cases hc)
            fun _ => ?_
          refine fObjVecPush hext hl hof hsz (hl.liveObj_of_expr fvRaw _ hdenFv) hmF3
            (fun d' s' c' fr' mP hof' hs' hmP => by
              rw [ite_eq_left rfl]
              refine fFail hext hl hmP fun ec mP1 hmP1 => ?_
              ecallS hext hl.dec_ok fr' (ΔC.pushLam (some fid) As) lps k vstF mP1 _ hmP1 hvstFLive
                fun _ mP2 hmP2 =>
                  hClean d' s' c' ptrs fr' (ΔC.pushLam (some fid) As) _ mP2 hof' hs' hLivePtrs hmP2
                    fun hc => by cases hc)
            fun d' s' c' fr' mP hof' hs' hmP => ?_
          rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          ecallS hext hl.dec_ok fr' (ΔC.pushLam (some fid) As) lps k vstF mP _ hmP hvstFLive
            fun _ mP1 hmP1 => ?_
          let subst' := pref ++ (fids ++ [fid]).map LkExpr.fvar
          have hSubEq : subst' = substEs ++ [.fvar fid] := by
            simp only [subst', substEs, List.map_append, List.map_singleton, List.append_assoc]
          obtain ⟨hlen', hdenS'⟩ := den_snoc_helper hlen hSubEq hdenS hdenFv
          have hlcS' : ∀ x ∈ subst', lkExprLC x := fun x hx => by
            rw [hSubEq] at hx; rcases List.mem_append.mp hx with h1 | h2
            · exact hlcS x h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl
          have htbInst : tbE.instantiatePure 0 subst' true =
              (tbE.instantiatePure 1 substEs true).instantiatePure 0 [.fvar fid] false := by
            rw [hSubEq]; exact lkExpr_instRev_snoc_fvar_under (off := 0) (by simpa using hbvTb)
          have hsbInst : sbE.instantiatePure 0 subst' true =
              (sbE.instantiatePure 1 substEs true).instantiatePure 0 [.fvar fid] false := by
            rw [hSubEq]; exact lkExpr_instRev_snoc_fvar_under (off := 0) (by simpa using hbvSb)
          have hbvTbI : (tbE.instantiatePure 1 substEs true).structLooseBVarRange ≤ 1 :=
            lkExpr_instRev_range_le hlcS tbE 1
              (by simp only [List.length_append, List.length_map]; omega)
          have hbvSbI : (sbE.instantiatePure 1 substEs true).structLooseBVarRange ≤ 1 :=
            lkExpr_instRev_range_le hlcS sbE 1
              (by simp only [List.length_append, List.length_map]; omega)
          exact hNext d' s' c' tb sb (ptrs ++ [fvRaw]) pref (fids ++ [fid]) fr'
            (ΔC.pushLam (some fid) As) tbE sbE bt bs Bt mP1 hszTb hof' (by simp [hs']) hmP1
            htbE hsbE hlen' hdenS' hlcS' (by simp; omega) (by simp; omega)
            (by
              rw [htbInst]
              exact trExprS_ctxConv_head_vlam hm hwfC hdomEq
                (trExprS_open_fvar hfresh hbvTbI htrBt) hbtT)
            (by rw [hsbInst]; exact trExprS_open_fvar hfresh hbvSbI htrBs)
            (hbtT.ctxConv hm.closed (.cons (ctxConv_refl hwfC) hdomEq)) ⟨Bs, hbsT⟩ fun hbodyAs =>
              kBack (hComb hdomEq
                (hbodyAs.ctxConv hm.closed (.cons (ctxConv_refl hwfC) hdomEq.symm)))
      cases hasVst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ecallS hext hl.instRev_objVec_ok fr frC ΔC lps k sd sdE sz data cap ptrs substEs
          mL _ hof hmL hsdE hsz hlen hdenS fun rawV mL1 hmL1 hv => ?_
        refine fAdoptExpr hext hl hmL1
          (fun ec mL2 hmL2 => by
            ecallS hext hl.dec_ok frC ΔC lps k vst mL2 _ hmL2 hvstLive fun _ mL3 hmL3 =>
              hClean data sz cap ptrs frC ΔC _ mL3 hof hsz hLivePtrs hmL3 fun hc => by cases hc)
          fun hv0 => ?_
        ecallS hext hl.dec_ok frC ΔC lps k vst mL1 _ hmL1 hvstLive fun _ mL2 hmL2 =>
          hMkFresh rawV mL2 hmL2 (hv hv0)
      · simp only [↓reduceIte]; exact hMkFresh vst mL hmL (hvstDen rfl)
    ecallS hext hl.hasLooseBvars_ok frC ΔC lps k tb tbE m6 _ hm6 htbE
      fun htb m7 hm7 htbLc => ?_; dsimp only
    by_cases h1 : htb ≠ 0#32
    · rw [ite_eq_left h1]; exact hDoLoose m7 hm7
    rw [ite_eq_right h1]
    ecallS hext hl.hasLooseBvars_ok frC ΔC lps k sb sbE m7 _ hm7 hsbE
      fun hsb m8 hm8 hsbLc => ?_; dsimp only
    by_cases h2 : hsb ≠ 0#32
    · rw [ite_eq_left h2]; exact hDoLoose m8 hm8
    rw [ite_eq_right h2]
    have hlcTb : lkExprLC tbE := htbLc (Decidable.of_not_not h1)
    have hlcSb : lkExprLC sbE := hsbLc (Decidable.of_not_not h2)
    ecallS hext hl.mkDontCare_ok frC ΔC lps k m8 _ hm8 fun dcRaw m9 hm9 hdc => ?_
    refine fAdoptExpr hext hl hm9
      (fun ec m10 hm10 => by
        ecallS hext hl.dec_ok frC ΔC lps k vst m10 _ hm10 hvstLive fun _ m11 hm11 =>
          hClean data sz cap ptrs frC ΔC _ m11 hof hsz hLivePtrs hm11 fun hc => by cases hc)
      fun hdc0 => ?_
    obtain ⟨dcE, hdenDc, hlcDc⟩ := hdc hdc0
    refine fObjVecPush hext hl hof hsz (hl.liveObj_of_expr dcRaw dcE hdenDc) hm9
      (fun d' s' c' fr' mP hof' hs' hmP => by
        rw [ite_eq_left rfl]
        refine fFail hext hl hmP fun ec mP1 hmP1 => ?_
        ecallS hext hl.dec_ok fr' ΔC lps k vst mP1 _ hmP1 hvstLive fun _ mP2 hmP2 =>
          hClean d' s' c' ptrs fr' ΔC _ mP2 hof' hs' hLivePtrs hmP2 fun hc => by cases hc)
      fun d' s' c' fr' mP hof' hs' hmP => ?_
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    ecallS hext hl.dec_ok fr' ΔC lps k vst mP _ hmP hvstLive fun _ mP1 hmP1 => ?_
    let pref' := substEs ++ [dcE]
    have hSubEq : pref' ++ ([] : List LkName).map LkExpr.fvar = substEs ++ [dcE] := by simp [pref']
    obtain ⟨hlen', hdenS'⟩ := den_snoc_helper hlen hSubEq hdenS hdenDc
    have hlcS' : ∀ x ∈ pref' ++ ([] : List LkName).map LkExpr.fvar, lkExprLC x := fun x hx => by
      rw [hSubEq] at hx; rcases List.mem_append.mp hx with h1' | h2'
      · exact hlcS x h1'
      · simp only [List.mem_singleton] at h2'; subst h2'; exact hlcDc
    have htb1 : tbE.instantiatePure 1 substEs true = tbE :=
      lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcTb; omega)
    have hsb1 : sbE.instantiatePure 1 substEs true = sbE :=
      lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcSb; omega)
    rw [htb1] at htrBt; rw [hsb1] at htrBs
    obtain ⟨bt0, Bt0, htrBt0, hbt0T, hbtEq⟩ :=
      hm.strengthen_lc (.cons hwfC hAtT) hlcTb htrBt hbtT
    obtain ⟨bs0, Bs0, htrBs0, hbs0T, hbsEq⟩ :=
      hm.strengthen_lc (.cons hwfC hAsT) hlcSb htrBs hbsT
    exact hNext d' s' c' tb sb (ptrs ++ [dcRaw]) pref' [] fr' ΔC tbE sbE bt0 bs0 Bt0 mP1 hszTb
      hof' (by simp [hs']) hmP1 htbE hsbE hlen' hdenS' hlcS'
      (by dsimp [lkExprLC] at hlcTb; omega) (by dsimp [lkExprLC] at hlcSb; omega)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcTb; omega)]; exact htrBt0)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcSb; omega)]; exact htrBs0)
      hbt0T ⟨Bs0, hbs0T⟩ fun hbody0 => by
        have hwfAt : env.CtxWF lps.length (At :: ΔC.toVCtx) := .cons hwfC hAtT
        have hw := VEnv.IsDefEq.weaken (B := At) hm.closed hbody0
        have hwCast := hm.defeq_cast_v hwfAt hw hbtEq.refl_r
        have h1 : env.IsDefEq lps.length (At :: ΔC.toVCtx) bt (bs0.liftN 1 0) Bt :=
          .trans hbtEq hwCast
        have hbsAt := hbsEq.ctxConv hm.closed (.cons (ctxConv_refl hwfC) hdomEq.symm)
        have h2 := hm.defeq_cast_v hwfAt hbsAt.symm h1.refl_r
        exact kBack (hComb hdomEq (.trans h1 h2))
  have hSameD : tdE.eqv sdE = true → env.IsDefEq lps.length ΔC.toVCtx At As (.sort uAt) :=
    fun heqvD => hm.tr_defeq_v hwfC (trExprS_of_eqv (lkExpr_eqv_instPure heqvD) htrAt) htrAs hAtT
  dsimp only [mTcExprEqv]
  by_cases hptr : td = sd
  · rw [ite_eq_left hptr]; simp only [↓reduceIte]
    have heqD : tdE = sdE := hl.denE_func td tdE sdE htdE (hptr ▸ hsdE)
    exact hAfterDom 1#64 false m3 hm3 hl.liveObj_one
      (hSameD (heqD ▸ lkExpr_eqWith_refl false sdE)) (fun hc => by cases hc)
  · rw [ite_eq_right hptr]
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hl.inv_ptrs frC ΔC lps k m3 hm3
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecallS hext hl.exprEqv_ok frC ΔC lps k td sd tdE sdE m3 _ hm3 htdE hsdE
      fun eqv m4 hm4 heqv => ?_; dsimp only
    by_cases heqv2 : eqv = 2#32
    · rw [ite_eq_left heqv2]
      refine fFail hext hl hm4 fun ec m5 hm5 => ?_
      ecallS hext hl.dec_ok frC ΔC lps k 1#64 m5 _ hm5 hl.liveObj_one fun _ m6 hm6 =>
        hClean data sz cap ptrs frC ΔC _ m6 hof hsz hLivePtrs hm6 fun hc => by cases hc
    · rw [ite_eq_right heqv2]
      by_cases heqv0 : eqv ≠ 0#32
      · rw [decide_eq_true heqv0]; simp only [↓reduceIte]
        exact hAfterDom 1#64 false m4 hm4 hl.liveObj_one (hSameD (heqv heqv2 heqv0))
          (fun hc => by cases hc)
      · rw [decide_eq_false heqv0]; simp only [Bool.false_eq_true, ↓reduceIte]
        ecallS hext hl.instRev_objVec_ok fr frC ΔC lps k sd sdE sz data cap ptrs substEs m4 _
          hof hm4 hsdE hsz hlen hdenS fun rawV m5 hm5 hvst => ?_
        refine fAdoptExpr hext hl hm5
          (fun ec m6 hm6 => by
            ecallS hext hl.dec_ok frC ΔC lps k 1#64 m6 _ hm6 hl.liveObj_one fun _ m7 hm7 =>
              hClean data sz cap ptrs frC ΔC _ m7 hof hsz hLivePtrs hm7 fun hc => by cases hc)
          fun hvst0 => ?_
        have hvstLive := hl.liveObj_of_expr rawV _ (hvst hvst0)
        ecallS hext hl.dec_ok frC ΔC lps k 1#64 m5 _ hm5 hl.liveObj_one fun _ m6 hm6 => ?_
        ecallS hext hl.instRev_objVec_ok fr frC ΔC lps k td tdE sz data cap ptrs substEs m6 _
          hof hm6 htdE hsz hlen hdenS fun rawT m7 hm7 hvtt => ?_
        refine fAdoptExpr hext hl hm7
          (fun ec m8 hm8 => by
            ecallS hext hl.dec_ok frC ΔC lps k rawV m8 _ hm8 hvstLive fun _ m9 hm9 =>
              hClean data sz cap ptrs frC ΔC _ m9 hof hsz hLivePtrs hm9 fun hc => by cases hc)
          fun hvtt0 => ?_
        have hvttLive := hl.liveObj_of_expr rawT _ (hvtt hvtt0)
        refine cCall_intro (hDefEq hm7 ⟨_, hvtt hvtt0, hlcTdI, htrAt⟩
          ⟨_, hvst hvst0, hlcSdI, htrAs⟩ hAtT ⟨.sort uAs, hAsT⟩ fun ok eq err m8 hm8 hdom => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]
          ecallS hext hl.dec_ok frC ΔC lps k rawT m8 _ hm8 hvttLive fun _ m9 hm9 => ?_
          ecallS hext hl.dec_ok frC ΔC lps k rawV m9 _ hm9 hvstLive fun _ m10 hm10 =>
            hClean data sz cap ptrs frC ΔC _ m10 hof hsz hLivePtrs hm10 fun hc => by cases hc
        simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
        · simp only [↓reduceIte]
          ecallS hext hl.dec_ok frC ΔC lps k rawT m8 _ hm8 hvttLive fun _ m9 hm9 => ?_
          ecallS hext hl.dec_ok frC ΔC lps k rawV m9 _ hm9 hvstLive fun _ m10 hm10 =>
            hClean data sz cap ptrs frC ΔC _ m10 hof hsz hLivePtrs hm10 fun _ hc => by cases hc
        simp only [Bool.true_eq_false, ↓reduceIte]
        ecallS hext hl.dec_ok frC ΔC lps k rawT m8 _ hm8 hvttLive fun _ m9 hm9 =>
          hAfterDom rawV true m9 hm9 hvstLive (hdom rfl rfl) (fun _ => hvst hvst0)

/-- **Field 3 (`isDefEqBinding_framed_realizes`):** walks `leanTcIsDefEqBindingSpec` /
`leanTcDefEqBindLoop` / `leanTcBindBody` / `leanTcBindFinish` / `leanTcBindClean`
(`EngineWpDefEq.lean:984-1082`), handling BOTH `.lam` and `.forallE`, BOTH `sameD = true` and
`sameD = false`, and BOTH fresh-`fvar` and `dont_care` binder-peeling paths! -/
theorem isDefEqBinding_framed_realizes {env lkenv tc rt st pool envP inv den sden Γext Γc}
    (hm : TcDefEqMeta env lkenv den.expr)
    (hl : TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext)
    (hext : ExtSub Γext Γc)
    {fr k Δ lps t s tE sE t' s' A m Q} (hinv : inv fr Δ lps k m)
    (hdT : den.expr t tE) (hdS : den.expr s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hsameKind : ((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
      ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi)))
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hDefEq : ∀ {fr' Δ' a b a' b' T m' Q'}, inv fr' Δ' lps k m' →
      denVOfLc env lkenv lps den.expr Δ' a a' → denVOfLc env lkenv lps den.expr Δ' b b' →
      env.HasType lps.length Δ'.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ'.toVCtx b' Ts) →
      (∀ ok eq err m'', inv fr' Δ' lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ'.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err m', inv fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcIsDefEqBindingSpec]
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs fr Δ lps k m hinv
  obtain ⟨sh, sn, Rl, hshLive, hml, hrest⟩ := hl.inv_lctx_save fr Δ lps k m hinv
  refine ⟨st, Rst, hst, sh, sn, Rl, hml, ?_⟩
  ecallS hext hl.inc_ok fr Δ lps k sh m _ hinv hshLive fun m0 hm0 => ?_
  ecallS hext hl.tag_expr_ok fr Δ lps k t tE m0 _ hm0 hdT fun m1 hm1 => ?_
  let tagK : BitVec 32 := lkExprCtorTag tE
  have hClean : ∀ data sz cap ptrs frC ΔC res m',
      objVecFrame fr data cap ptrs frC → sz.toNat = ptrs.length →
      (∀ p ∈ ptrs, sden.liveObj p) → inv frC ΔC lps k m' →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcBindClean Γc rt tc sh sn data sz Q res m' := by
    intro data sz cap ptrs frC ΔC ⟨ok, eq, err, ⟨⟩⟩ m' hof hsz hlp hm' hres
    dsimp only [leanTcBindClean]
    ecallS hext hl.objVecFree_ok fr frC ΔC lps k data cap sz ptrs m' _ hof hsz hlp hm'
      fun m1' hm1' => fScopedLctxExit hext hl hrest hm1' fun m2' hm2' => hQ ok eq err m2' hm2' hres
  have hFinish : ∀ data sz cap (ptrs : List (BitVec 64)) (pref : List LkExpr) (fids : List LkName)
      frC ΔC tC sC tCE sCE tC' sC' TC m',
      let substEs := pref ++ fids.map LkExpr.fvar
      objVecFrame fr data cap ptrs frC → sz.toNat = ptrs.length → inv frC ΔC lps k m' →
      den.expr tC tCE → den.expr sC sCE → ∀ (hlen : ptrs.length = substEs.length),
      (∀ (i : Nat) (hi : i < ptrs.length), den.expr ptrs[i] (substEs[i]'(by omega))) →
      (∀ x ∈ substEs, lkExprLC x) →
      tCE.structLooseBVarRange ≤ fids.length → sCE.structLooseBVarRange ≤ fids.length →
      TrExprS env lkenv lps ΔC (tCE.instantiatePure 0 substEs true) tC' →
      TrExprS env lkenv lps ΔC (sCE.instantiatePure 0 substEs true) sC' →
      env.HasType lps.length ΔC.toVCtx tC' TC → (∃ Ts, env.HasType lps.length ΔC.toVCtx sC' Ts) →
      (env.IsDefEq lps.length ΔC.toVCtx tC' sC' TC → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcBindFinish Γc rt tc sh sn data sz tC sC Q m' := by
    intro data sz cap ptrs pref fids frC ΔC tC sC tCE sCE tC' sC' TC m' substEs hof hsz hm'
      hdtC hdsC hlen hdenS hlcS hbvT hbvS htrTC htrSC hTTC hSTC kBack
    dsimp only [leanTcBindFinish]
    have hlp : ∀ p ∈ ptrs, sden.liveObj p := fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact hl.liveObj_of_expr _ _ (hdenS i hi)
    have hlenS : fids.length ≤ substEs.length := by
      simp only [substEs, List.length_append, List.length_map]; omega
    ecallS hext hl.instRev_objVec_ok fr frC ΔC lps k tC tCE sz data cap ptrs substEs m' _
      hof hm' hdtC hsz hlen hdenS fun tiRaw m2 hm2 hti => ?_
    refine fAdoptExpr hext hl hm2
      (fun ec m3 hm3 => hClean data sz cap ptrs frC ΔC _ m3 hof hsz hlp hm3 fun hc => by cases hc)
      fun hti0 => ?_
    have htiLive := hl.liveObj_of_expr tiRaw _ (hti hti0)
    ecallS hext hl.instRev_objVec_ok fr frC ΔC lps k sC sCE sz data cap ptrs substEs m2 _
      hof hm2 hdsC hsz hlen hdenS fun siRaw m3 hm3 hsi => ?_
    refine fAdoptExpr hext hl hm3
      (fun ec m4 hm4 => by
        ecallS hext hl.dec_ok frC ΔC lps k tiRaw m4 _ hm4 htiLive fun _ m5 hm5 =>
          hClean data sz cap ptrs frC ΔC _ m5 hof hsz hlp hm5 fun hc => by cases hc)
      fun hsi0 => ?_
    have hsiLive := hl.liveObj_of_expr siRaw _ (hsi hsi0)
    refine cCall_intro (hDefEq hm3 ⟨_, hti hti0, lkExpr_instRev_lc hlcS (by omega), htrTC⟩
      ⟨_, hsi hsi0, lkExpr_instRev_lc hlcS (by omega), htrSC⟩ hTTC hSTC
      fun ok eq err m4 hm4 heq => ?_)
    ecallS hext hl.dec_ok frC ΔC lps k siRaw m4 _ hm4 hsiLive fun _ m5 hm5 => ?_
    ecallS hext hl.dec_ok frC ΔC lps k tiRaw m5 _ hm5 htiLive fun _ m6 hm6 =>
      hClean data sz cap ptrs frC ΔC (ok, eq, err, ()) m6 hof hsz hlp hm6 fun hok heq' =>
        kBack (heq hok heq')
  have hKkind : tagK = 6#32 ∨ tagK = 7#32 := by
    rcases hsameKind with ⟨⟨_, _, _, _, rfl⟩, _⟩ | ⟨⟨_, _, _, _, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hKindOfTags : ∀ {a b : LkExpr}, lkExprCtorTag a = tagK → lkExprCtorTag b = tagK →
      ((∃ nm d bd bi, a = .lam nm d bd bi) ∧ (∃ nm d bd bi, b = .lam nm d bd bi)) ∨
      ((∃ nm d bd bi, a = .forallE nm d bd bi) ∧ (∃ nm d bd bi, b = .forallE nm d bd bi)) := by
    intro a b ha hb; rcases hKkind with h6 | h7
    · rw [h6] at ha hb; left
      exact ⟨by cases a <;> simp [lkExprCtorTag] at ha; exact ⟨_, _, _, _, rfl⟩,
             by cases b <;> simp [lkExprCtorTag] at hb; exact ⟨_, _, _, _, rfl⟩⟩
    · rw [h7] at ha hb; right
      exact ⟨by cases a <;> simp [lkExprCtorTag] at ha; exact ⟨_, _, _, _, rfl⟩,
             by cases b <;> simp [lkExprCtorTag] at hb; exact ⟨_, _, _, _, rfl⟩⟩
  have hloop : ∀ (fuel : Nat) (data sz cap tC sC : BitVec 64) (first : Bool)
      (ptrs : List (BitVec 64)) (pref : List LkExpr) (fids : List LkName)
      (frC : TcFrame) (ΔC : VLCtx) (tCE sCE : LkExpr) (tC' sC' TC : VExpr) (mC : Mem 64),
      let substEs := pref ++ fids.map LkExpr.fvar
      lkExprSize tCE ≤ fuel →
      objVecFrame fr data cap ptrs frC → sz.toNat = ptrs.length → inv frC ΔC lps k mC →
      den.expr tC tCE → den.expr sC sCE → ∀ (hlen : ptrs.length = substEs.length),
      (∀ (i : Nat) (hi : i < ptrs.length), den.expr ptrs[i] (substEs[i]'(by omega))) →
      (∀ x ∈ substEs, lkExprLC x) →
      tCE.structLooseBVarRange ≤ fids.length → sCE.structLooseBVarRange ≤ fids.length →
      (first = true → lkExprCtorTag tCE = tagK ∧ lkExprCtorTag sCE = tagK) →
      TrExprS env lkenv lps ΔC (tCE.instantiatePure 0 substEs true) tC' →
      TrExprS env lkenv lps ΔC (sCE.instantiatePure 0 substEs true) sC' →
      env.HasType lps.length ΔC.toVCtx tC' TC → (∃ Ts, env.HasType lps.length ΔC.toVCtx sC' Ts) →
      (env.IsDefEq lps.length ΔC.toVCtx tC' sC' TC → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      leanTcDefEqBindLoop Γc rt tc st sh sn tagK Q (fuel + 1) data sz cap tC sC first mC := by
    intro fuel; induction fuel with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ tCE _ _ _ _ _ _ hsz0
      cases tCE <;> exact absurd hsz0 (by dsimp [lkExprSize]; omega)
    | succ fuel' ih =>
      intro data sz cap tC sC first ptrs pref fids frC ΔC tCE sCE tC' sC' TC mC substEs
        hszLe hof hsz hmC hdtC hdsC hlen hdenS hlcS hbvT hbvS hfirst htrTC htrSC hTTC hSTC kBack
      have hStep : ∀ (mB : Mem 64), inv frC ΔC lps k mB →
          lkExprCtorTag tCE = tagK → lkExprCtorTag sCE = tagK →
          leanTcBindBody Γc rt tc st sh sn data sz cap tC sC
            (fun d' s' c' tb sb =>
              leanTcDefEqBindLoop Γc rt tc st sh sn tagK Q (fuel' + 1) d' s' c' tb sb false)
            Q mB := fun mB hmB htK hsK =>
        bindStep_framed hm hl hext hClean hDefEq hof hsz hmB hdtC hdsC hlen hdenS hlcS hbvT hbvS
          (hKindOfTags htK hsK) htrTC htrSC hTTC hSTC kBack
          fun d' s' c' tb sb ptrs' pref' fids' fr' Δ' tbE sbE tb' sb' TB' m' hlt hof' hs' hm'
              htbE hsbE hl' hden' hlc' hbvT' hbvS' htrT' htrS' hTT' hST' kB' =>
            ih d' s' c' tb sb false ptrs' pref' fids' fr' Δ' tbE sbE tb' sb' TB' m' (by omega)
              hof' hs' hm' htbE hsbE hl' hden' hlc' hbvT' hbvS' (fun hc => by cases hc)
              htrT' htrS' hTT' hST' kB'
      dsimp only [leanTcDefEqBindLoop]
      cases first
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ecallS hext hl.tag_expr_ok frC ΔC lps k tC tCE mC _ hmC hdtC fun m2 hm2 => ?_; dsimp only
        by_cases htK : lkExprCtorTag tCE = tagK
        · rw [ite_eq_left htK]
          ecallS hext hl.tag_expr_ok frC ΔC lps k sC sCE m2 _ hm2 hdsC fun m3 hm3 => ?_; dsimp only
          by_cases hsK : lkExprCtorTag sCE = tagK
          · rw [ite_eq_left hsK]; exact hStep m3 hm3 htK hsK
          · rw [ite_eq_right hsK]
            exact hFinish data sz cap ptrs pref fids frC ΔC tC sC tCE sCE tC' sC' TC m3 hof hsz hm3
              hdtC hdsC hlen hdenS hlcS hbvT hbvS htrTC htrSC hTTC hSTC kBack
        · rw [ite_eq_right htK]
          exact hFinish data sz cap ptrs pref fids frC ΔC tC sC tCE sCE tC' sC' TC m2 hof hsz hm2
            hdtC hdsC hlen hdenS hlcS hbvT hbvS htrTC htrSC hTTC hSTC kBack
      · simp only [↓reduceIte]
        obtain ⟨htK, hsK⟩ := hfirst rfl
        exact hStep mC hmC htK hsK
  have hsTag0 : lkExprCtorTag sE = tagK := by
    rcases hsameKind with ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩ |
      ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩ <;> rfl
  exact ⟨lkExprSize tE + 1,
    hloop (lkExprSize tE) 0#64 0#64 0#64 t s true [] [] [] fr Δ tE sE t' s' A m1 (Nat.le_refl _)
      (by dsimp [objVecFrame]; exact ⟨rfl, rfl, rfl⟩) rfl hm1 hdT hdS rfl
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hm => nomatch hm)
      (by dsimp [lkExprLC] at hlcT; omega) (by dsimp [lkExprLC] at hlcS; omega)
      (fun _ => ⟨rfl, hsTag0⟩)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcT; omega)]; exact htrT)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcS; omega)]; exact htrS) htT hsT id⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 cExt
#assert_std3 tcLowerDefEqSf2cFields
#assert_std3 tcLowerDefEqSf2dFields
#assert_std3 tcLowerDefEq_partition_complete
#assert_std3 CtorGetValid
#assert_std3 IsBinderExpr
#assert_std3 TcLowerDefEqStructPart
#assert_std3 TcDefEqStructLower
#assert_std3 fFail
#assert_std3 fErrCode
#assert_std3 fAdoptExpr
#assert_std3 fAdoptTcRes
#assert_std3 fAdoptTcOptRes
#assert_std3 fDec1N
#assert_std3 fScopedLctxExit
#assert_std3 fTcFindCinfo
#assert_std3 fTcGetCinfo
#assert_std3 fTcHasEta
#assert_std3 fCollectAppArgs
#assert_std3 fRd64FromU64Vec
#assert_std3 fRd64FromObjVec
#assert_std3 fObjVecPush
#assert_std3 fRd64FromU64Vec_inner
#assert_std3 isDefEqArgs_framed_realizes
#assert_std3 isDefEqArgs_verbatim_realizes
#assert_std3 isDefEqApp_framed_realizes
#assert_std3 tryEtaExp_framed_realizes
#assert_std3 den_snoc_helper
#assert_std3 isDefEqBinding_framed_realizes

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
