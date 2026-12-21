/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stage-2 `check_inductive_types` Heap-Denotation Semantics
(`SingleFile/UnivIndLoopsSemEarlyStage2`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
shard discharging the `ok = true` heap-denotation semantic invariant of Stage 2
(`lkAddIndCheckTypesSpec` on `lkIndPreK 28`) using `MR 108`'s `sfIndStage2_checkTypes_lvls_update`
and compiled `TcOps` (`tc_check`, `whnf`, `ensure_sort`, `is_def_eq`):

1. **Stage-2 `TcOps` Callback Bridges on `lkIndPreK 28`**:
   - `SfIndStage2TcOps`: exact semantic callback bundle over `Ψ ro` for `tc_check` (`off=16`),
     `whnf` (`off=0`), `ensure_sort` (`off=24`), and `is_def_eq` (`off=40`).
   - `sfIndStage2_cTcCheck_sem`, `sfIndStage2_cWhnf_sem`, `sfIndStage2_cEnsureSort_sem`,
     `sfIndStage2_cIsDefEq_sem`: unwrap/strengthen combinators directly on `lkIndPreK 28` via
     `lkIndPreK_unwrap_tc_check` / `whnf` / `ensure_sort` / `is_def_eq`!
2. **Stage-2 Pi-Telescope & Sort/Level/Flag Walkers**:
   - `sfIndStage2_piLoop_sem`: walks compiled `lkCheckIndPiLoop (lkIndPreK 28)` by induction on
     fuel, pinning `st + 80#64` (`np`), accumulating `nindices[dIdx]` increments on index Pis,
     and threading `whnf` + `is_def_eq` into `Kafter ty i`.
   - `sfIndStage2_afterPi_sem`: walks compiled `lkCheckIndAfterPi` / `lkCheckIndAfterImp` /
     `lkCheckIndAfterLe` / `lkCheckIndAfterSortFlags`, pinning `i = np`, unwrapping `ensure_sort`,
     updating `m_result_level`/`is_never_zero`/`is_impred`/`has_large_elim` on `dIdx = 0` and
     checking level/flag agreement on `dIdx > 0`!
3. **Stage-2 `LkIndLoopOkSpec` & `LkIndLoopStageSpec` Dischargers**:
   - `SfIndStage2LoopSem`: structured per-iteration heap-denotation obligations for
     `lkCheckIndTypesLoop` (freshness via `lk_env_contains`, `tc_check`, `whnf`, Pi-telescope,
     `ensure_sort`, level/flag checks, `ind_cnsts` push).
   - `sfIndStage2_checkTypes_ok_sem`: composes `MR 108`'s `sfIndStage2_checkTypes_lvls_update`
     with `lkCheckIndTypesLoop` induction to discharge `LkIndLoopOkSpec` into `SfIndEarlySt2`!
   - `sfIndStage2_checkTypes_sem_compiled`: composes with `MR 108`'s
     `sfIndStage2_checkTypes_compiled` to discharge full `LkIndLoopStageSpec` (both `ok = false →
     err ≠ 0#32` and `ok = true → SfIndEarlySt2`)!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkIncSpec_mono lkDecCoreSpec_mono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyStage2 leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

/-! ## Private `lkIndPreK 28` Non-Membership Guards & Error-Exit Mono -/

private theorem hni_whnf_28_s2 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 17).any
      fun g => g.name == "lean__add_inductive_fn__whnf") = false := by t_kernel_rfl

private theorem hni_tcCheck_28_s2 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 19).any
      fun g => g.name == "lean__add_inductive_fn__tc_check") = false := by t_kernel_rfl

private theorem hni_ensureSort_28_s2 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 20).any
      fun g => g.name == "lean__add_inductive_fn__ensure_sort") = false := by t_kernel_rfl

private theorem hni_isDefEq_28_s2 :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 28).drop 22).any
      fun g => g.name == "lean__add_inductive_fn__is_def_eq") = false := by t_kernel_rfl

private theorem cChkErr3_lift_s2 {Γc : Env} {rt ty chk recNm : BitVec 64} {err : BitVec 32}
    {Q Q' : Post tyExpV} {m : Mem 64}
    (hErr : ∀ m', Q (false, err, ()) m' → Q' (false, err, ()) m')
    (h : cChkErr3 Γc rt ty chk recNm err Q m) :
    cChkErr3 Γc rt ty chk recNm err Q' m :=
  wp5_cDec_mono h fun _ h1 => wp5_cDec_mono h1 fun _ h2 =>
    wp5_cDec_mono h2 fun _ h3 => wp5_cDec_mono h3 fun _ hq => hErr _ hq

public section

/-! ## 1. Stage-2 `TcOps` Callback Bridges on `lkIndPreK 28` -/

/-- Semantic `TcOps` callback strengthening bundle for Stage 2 (`check_inductive_types` over
`Ψ ro` at `st + 24#64 = opsPtr`), matching `lkIndTcCheckSpec` (`off=16`), `lkIndTcExpr5Spec`
(`whnf` at `off=0`, `ensure_sort` at `off=24`), and `lkIndTcIsDefEqSpec` (`off=40`).
Retained fields: `psi_mono`, `tcCheck_sem`, `whnf_sem`, `ensureSort_sem`, `isDefEq_sem`. -/
structure SfIndStage2TcOps (Ψ : CodeSpecEnv) (st : BitVec 64)
    (PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop)
    (PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  psi_mono : CodeSpecMono Ψ
  tcCheck_sem :
    ∀ {ops fnPtr tcCtx env t lps : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post ty1},
      PreCheck t m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 16#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, lps, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, lps, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r ≠ 0#64 → PostCheck t r m1))
        (fun _ _ _ _ => False)
  whnf_sem :
    ∀ {ops fnPtr tcCtx env t : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post ty1},
      PreWhnf t m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 0#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r ≠ 0#64 → PostWhnf t r m1))
        (fun _ _ _ _ => False)
  ensureSort_sem :
    ∀ {ops fnPtr tcCtx env t : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post ty1},
      PreSort t m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 24#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64] ty1
        (tcCtx, env, st + 48#64, safety, t, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r ≠ 0#64 → PostSort t r m1))
        (fun _ _ _ _ => False)
  isDefEq_sem :
    ∀ {ops fnPtr tcCtx env a b : BitVec 64} {safety : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      PreDefEq a b m →
      (∃ R, (cell64 (st + 24#64) ops ⋆ cell64 (ops + 40#64) fnPtr ⋆ cell64 (ops + 48#64) tcCtx ⋆
        cell64 (st + 16#64) env ⋆ cell (t := i32) (st + 92#64) safety ⋆ R) m) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] [i32]
        (tcCtx, env, st + 48#64, safety, a, b, ()) m Q (fun _ _ _ _ => False) →
      Ψ fnPtr [i64, i64, i64, i32, i64, i64] [i32]
        (tcCtx, env, st + 48#64, safety, a, b, ()) m
        (fun (r, ()) m1 => Q (r, ()) m1 ∧ (r = 1#32 → PostDefEq a b m1))
        (fun _ _ _ _ => False)

/-- Unwrap & semantically strengthen `lean__add_inductive_fn__tc_check` on `lkIndPreK 28`. -/
theorem sfIndStage2_cTcCheck_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t lps : BitVec 64} {m : Mem 64}
    {PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {k : Tup Val tyExpE → Mem 64 → Prop}
    (hOps : SfIndStage2TcOps (Ψ ro) st PostCheck PostWhnf PostSort PostDefEq
      PreCheck PreWhnf PreSort PreDefEq)
    (hPre : PreCheck t m)
    (hc : Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__tc_check"
      ty4 tyExpE (rt, st, t, lps, ()) k m) :
    Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__tc_check"
      ty4 tyExpE (rt, st, t, lps, ())
      (fun (ok, r, err, ()) m1 => k (ok, r, err, ()) m1 ∧ (ok = true → PostCheck t r m1)) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_tc_check (k := 28) (by omega) hni_tcCheck_28_s2 h0
  have hS := hOps.tcCheck_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, r, err, ()) m1 => Q1 (ok, r, err, ()) m1 ∧ (ok = true → PostCheck t r m1),
    lkIndPreK_enter_tc_check (k := 28) (by omega) hni_tcCheck_28_s2
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, r, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ⟨hQ0 _ m1 (hQ1 _ m1 hq), hp⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun _ => hpost hr⟩

/-- Unwrap & semantically strengthen `lean__add_inductive_fn__whnf` on `lkIndPreK 28`. -/
theorem sfIndStage2_cWhnf_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64}
    {PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {k : Tup Val tyExpE → Mem 64 → Prop}
    (hOps : SfIndStage2TcOps (Ψ ro) st PostCheck PostWhnf PostSort PostDefEq
      PreCheck PreWhnf PreSort PreDefEq)
    (hPre : PreWhnf t m)
    (hc : Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__whnf"
      ty3 tyExpE (rt, st, t, ()) k m) :
    Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__whnf"
      ty3 tyExpE (rt, st, t, ())
      (fun (ok, r, err, ()) m1 => k (ok, r, err, ()) m1 ∧ (ok = true → PostWhnf t r m1)) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_whnf (k := 28) (by omega) hni_whnf_28_s2 h0
  have hS := hOps.whnf_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, r, err, ()) m1 => Q1 (ok, r, err, ()) m1 ∧ (ok = true → PostWhnf t r m1),
    lkIndPreK_enter_whnf (k := 28) (by omega) hni_whnf_28_s2
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, r, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ⟨hQ0 _ m1 (hQ1 _ m1 hq), hp⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun _ => hpost hr⟩

/-- Unwrap & semantically strengthen `lean__add_inductive_fn__ensure_sort` on `lkIndPreK 28`. -/
theorem sfIndStage2_cEnsureSort_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st t : BitVec 64} {m : Mem 64}
    {PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {k : Tup Val tyExpE → Mem 64 → Prop}
    (hOps : SfIndStage2TcOps (Ψ ro) st PostCheck PostWhnf PostSort PostDefEq
      PreCheck PreWhnf PreSort PreDefEq)
    (hPre : PreSort t m)
    (hc : Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__ensure_sort"
      ty3 tyExpE (rt, st, t, ()) k m) :
    Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__ensure_sort"
      ty3 tyExpE (rt, st, t, ())
      (fun (ok, r, err, ()) m1 => k (ok, r, err, ()) m1 ∧ (ok = true → PostSort t r m1)) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_ensure_sort (k := 28) (by omega) hni_ensureSort_28_s2 h0
  have hS := hOps.ensureSort_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, r, err, ()) m1 => Q1 (ok, r, err, ()) m1 ∧ (ok = true → PostSort t r m1),
    lkIndPreK_enter_ensure_sort (k := 28) (by omega) hni_ensureSort_28_s2
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, r, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ⟨hQ0 _ m1 (hQ1 _ m1 hq), hp⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢; exact ⟨hq, fun _ => hpost hr⟩

/-- Unwrap & semantically strengthen `lean__add_inductive_fn__is_def_eq` on `lkIndPreK 28`. -/
theorem sfIndStage2_cIsDefEq_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st a b : BitVec 64} {m : Mem 64}
    {PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {k : Tup Val tyExpB → Mem 64 → Prop}
    (hOps : SfIndStage2TcOps (Ψ ro) st PostCheck PostWhnf PostSort PostDefEq
      PreCheck PreWhnf PreSort PreDefEq)
    (hPre : PreDefEq a b m)
    (hc : Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__is_def_eq"
      ty4 tyExpB (rt, st, a, b, ()) k m) :
    Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__is_def_eq"
      ty4 tyExpB (rt, st, a, b, ())
      (fun (ok, deq, err, ()) m1 =>
        k (ok, deq, err, ()) m1 ∧ (ok = true → deq = true → PostDefEq a b m1)) m := by
  rcases hc with ⟨Q0, h0, hQ0⟩
  obtain ⟨Q1, ⟨ops, fnPtr, tcCtx, env, safety, R, hm, hCall⟩, hQ1⟩ :=
    lkIndPreK_unwrap_is_def_eq (k := 28) (by omega) hni_isDefEq_28_s2 h0
  have hS := hOps.isDefEq_sem hPre ⟨R, hm⟩ hCall
  refine ⟨fun (ok, deq, err, ()) m1 =>
      Q1 (ok, deq, err, ()) m1 ∧ (ok = true → deq = true → PostDefEq a b m1),
    lkIndPreK_enter_is_def_eq (k := 28) (by omega) hni_isDefEq_28_s2
      ⟨ops, fnPtr, tcCtx, env, safety, R, hm, ?_⟩,
    fun ⟨ok, deq, err, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ⟨hQ0 _ m1 (hQ1 _ m1 hq), hp⟩⟩
  exact hOps.psi_mono fnPtr _ _ _ m _ _ hS fun ⟨r, ⟨⟩⟩ m1 ⟨hq, hpost⟩ => by
    dsimp only at hq ⊢
    by_cases hr : r = 2#32
    · rw [ite_eq_left hr] at hq ⊢; exact ⟨hq, fun ht _ => by cases ht⟩
    · rw [ite_eq_right hr] at hq ⊢
      exact ⟨hq, fun _ hdeq => hpost (by simpa using hdeq)⟩

/-! ## 2. Stage-2 Pi-Telescope & Sort/Level/Flag Compiled Walkers -/

/-- **Compiled Stage-2 Pi-Telescope Walker (`sfIndStage2_piLoop_sem`)**:
walks real compiled `lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro)` by induction on `fuel`, pinning
`st + 80#64 = np`, unwrapping `whnf` (`sfIndStage2_cWhnf_sem`) on `dIdx = 0` parameter steps,
threading `hParamDn` / `hIdxStep`, and propagating `PiInv i ni ty m` into `Kafter' ty i`! -/
theorem sfIndStage2_piLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st dIdx chk recNm np : BitVec 64}
    {PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PiInv : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {Q Q' : Post tyExpV} {Kafter Kafter' : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hOps : SfIndStage2TcOps (Ψ ro) st PostCheck PostWhnf PostSort PostDefEq
      PreCheck PreWhnf PreSort PreDefEq)
    (hNpPin : ∀ i ni ty m, PiInv i ni ty m → ∃ R, (cell64 (st + 80#64) np ⋆ R) m)
    (hParamD0 : ∀ i ni ty m1 (K : BitVec 64 → Mem 64 → Prop),
      PiInv i ni ty m1 → i.ult np = true → dIdx = 0#64 →
      Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 i64
        (st, ty, ()) (fun param m3 =>
          if param = 0#64 then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q m3
          else
            Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_ind_objvec_push_owned" ty3 i32
              (rt, st + 192#64, param, ()) (fun okP m4 =>
                if okP = 0#32 then
                  Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                    (cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q) m4
                else
                  Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 2#32 (fun body =>
                  Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_instantiate1" ty3 i64
                    (rt, body, param, ()) fun inst m5 =>
                      if inst = 0#64 then
                        Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                          (cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q) m5
                      else
                        Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt ty
                          (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                            (lkCheckIndPiStepTail (lkIndPreK 28 Γext Ψ ro) rt st chk recNm
                              inst (i + 1#64) Q (fun nw _ => K nw))) m5) m4) m3) m1 →
      Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 i64
        (st, ty, ()) (fun param m3 =>
          if param = 0#64 then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q' m3
          else
            Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_ind_objvec_push_owned" ty3 i32
              (rt, st + 192#64, param, ()) (fun okP m4 =>
                if okP = 0#32 then
                  Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                    (cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q') m4
                else
                  Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 2#32 (fun body =>
                  Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_instantiate1" ty3 i64
                    (rt, body, param, ()) fun inst m5 =>
                      if inst = 0#64 then
                        Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                          (cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q') m5
                      else
                        Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt ty
                          (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                            (fun m6 => PreWhnf inst m6 ∧
                              lkCheckIndPiStepTail (lkIndPreK 28 Γext Ψ ro) rt st chk recNm
                                inst (i + 1#64) Q'
                                (fun nw _ m7 => K nw m7 ∧
                                  (PostWhnf inst nw m7 → PiInv (i + 1#64) ni nw m7)) m6))
                            m5) m4) m3) m1)
    (hParamDn : ∀ i ni ty m1 (K : BitVec 64 → Mem 64 → Prop),
      PiInv i ni ty m1 → i.ult np = true → dIdx ≠ 0#64 →
      (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 1#32 fun dom =>
       Env.InductiveWp5.mRd64 (st + 192#64) fun pData =>
       Env.InductiveWp5.mRd64 (pData + i * 8#64) fun pi =>
       Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) pi 0#32 fun pFv =>
       Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_lctx_get_type" ty2 i64
         (st + 48#64, pFv, ()) fun pTy m2 => PreDefEq dom pTy m2 ∧
         Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__is_def_eq"
           ty4 tyExpB (rt, st, dom, pTy, ())
           (fun (okD, deq, errD, ()) m3 =>
             if okD = false then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm errD Q m3
             else if deq = false then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 8#32 Q m3
             else
               (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 2#32 fun body =>
                Env.InductiveWp5.mRd64 (st + 192#64) fun pData2 =>
                Env.InductiveWp5.mRd64 (pData2 + i * 8#64) fun pi2 =>
                Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_instantiate1" ty3 i64
                  (rt, body, pi2, ()) fun inst m4 =>
                    if inst = 0#64 then
                      cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q m4
                    else
                      Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt ty
                        (lkCheckIndPiStepTail (lkIndPreK 28 Γext Ψ ro) rt st chk recNm
                          inst (i + 1#64) Q (fun nw _ => K nw)) m4) m3) m2) m1 →
      (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 1#32 fun dom =>
       Env.InductiveWp5.mRd64 (st + 192#64) fun pData =>
       Env.InductiveWp5.mRd64 (pData + i * 8#64) fun pi =>
       Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) pi 0#32 fun pFv =>
       Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_lctx_get_type" ty2 i64
         (st + 48#64, pFv, ()) fun pTy m2 =>
         Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro) "lean__add_inductive_fn__is_def_eq"
           ty4 tyExpB (rt, st, dom, pTy, ())
           (fun (okD, deq, errD, ()) m3 =>
             if okD = false then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm errD Q' m3
             else if deq = false then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 8#32 Q' m3
             else
               (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 2#32 fun body =>
                Env.InductiveWp5.mRd64 (st + 192#64) fun pData2 =>
                Env.InductiveWp5.mRd64 (pData2 + i * 8#64) fun pi2 =>
                Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_instantiate1" ty3 i64
                  (rt, body, pi2, ()) fun inst m4 =>
                    if inst = 0#64 then
                      cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q' m4
                    else
                      Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt ty
                        (lkCheckIndPiStepTail (lkIndPreK 28 Γext Ψ ro) rt st chk recNm
                          inst (i + 1#64) Q'
                          (fun nw _ m5 => K nw m5 ∧ PiInv (i + 1#64) ni nw m5)) m4) m3) m2) m1)
    (hParamDnPre : ∀ i ni ty m1, PiInv i ni ty m1 → i.ult np = true → dIdx ≠ 0#64 →
      ∀ (k : BitVec 64 → BitVec 64 → Mem 64 → Prop),
        (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 1#32 fun dom =>
         Env.InductiveWp5.mRd64 (st + 192#64) fun pData =>
         Env.InductiveWp5.mRd64 (pData + i * 8#64) fun pi =>
         Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) pi 0#32 fun pFv =>
         Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_lctx_get_type" ty2 i64
           (st + 48#64, pFv, ()) fun pTy m2 => k dom pTy m2) m1 →
        (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 1#32 fun dom =>
         Env.InductiveWp5.mRd64 (st + 192#64) fun pData =>
         Env.InductiveWp5.mRd64 (pData + i * 8#64) fun pi =>
         Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) pi 0#32 fun pFv =>
         Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_lctx_get_type" ty2 i64
           (st + 48#64, pFv, ()) fun pTy m2 => PreDefEq dom pTy m2 ∧ k dom pTy m2) m1)
    (hIdxStep : ∀ i ni ty m1 (K : BitVec 64 → Mem 64 → Prop),
      PiInv i ni ty m1 → i.ult np = false →
      Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 i64
        (st, ty, ()) (fun loc m3 =>
          if loc = 0#64 then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q m3
          else
            Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 2#32 (fun body =>
            Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_instantiate1" ty3 i64
              (rt, body, loc, ()) fun inst m4 =>
                if inst = 0#64 then
                  Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt loc
                    (cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q) m4
                else
                  Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt ty
                    (Env.InductiveWp5.mRd64 (st + 144#64) fun niP =>
                     Env.InductiveWp5.mRd64 (st + 144#64) fun niP2 =>
                     Env.InductiveWp5.mRd64 (niP2 + dIdx * 8#64) fun curNi =>
                     Env.InductiveWp5.mWr64 (niP + dIdx * 8#64) (curNi + 1#64)
                       (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt loc
                         (lkCheckIndPiStepTail (lkIndPreK 28 Γext Ψ ro) rt st chk recNm
                           inst i Q (fun nw _ => K nw)))) m4) m3) m1 →
      Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 i64
        (st, ty, ()) (fun loc m3 =>
          if loc = 0#64 then cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q' m3
          else
            Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) ty 2#32 (fun body =>
            Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_instantiate1" ty3 i64
              (rt, body, loc, ()) fun inst m4 =>
                if inst = 0#64 then
                  Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt loc
                    (cChkErr3 (lkIndPreK 28 Γext Ψ ro) rt ty chk recNm 1#32 Q') m4
                else
                  Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt ty
                    (Env.InductiveWp5.mRd64 (st + 144#64) fun niP =>
                     Env.InductiveWp5.mRd64 (st + 144#64) fun niP2 =>
                     Env.InductiveWp5.mRd64 (niP2 + dIdx * 8#64) fun curNi =>
                     Env.InductiveWp5.mWr64 (niP + dIdx * 8#64) (curNi + 1#64)
                       (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt loc
                         (lkCheckIndPiStepTail (lkIndPreK 28 Γext Ψ ro) rt st chk recNm
                           inst i Q' (fun nw _ m5 =>
                             K nw m5 ∧ PiInv i (ni + 1#64) nw m5)))) m4) m3) m1)
    (hTagPres : ∀ i ni ty m (k : BitVec 32 → Mem 64 → Prop),
      PiInv i ni ty m →
      Env.InductiveWp5.cTag (lkIndPreK 28 Γext Ψ ro) ty k m →
      Env.InductiveWp5.cTag (lkIndPreK 28 Γext Ψ ro) ty (fun tg m1 => k tg m1 ∧ PiInv i ni ty m1) m)
    (hWhnfDec : ∀ inst nw m9 (K : Mem 64 → Prop),
      PostWhnf inst nw m9 →
      Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt inst K m9 →
      Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt inst
        (fun m10 => K m10 ∧ PostWhnf inst nw m10) m9)
    (hAfter : ∀ i ni ty m, PiInv i ni ty m → Kafter ty i m → Kafter' ty i m) :
    ∀ (fuel : Nat) (ty i ni : BitVec 64) (m : Mem 64),
      PiInv i ni ty m →
      lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx chk recNm Q Kafter fuel ty i m →
      lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx chk recNm Q' Kafter' fuel ty i m
  | 0, ty, i, ni, m, hInv, hL => by
    dsimp only [lkCheckIndPiLoop] at hL ⊢
    exact wp5_cTag_mono (hTagPres i ni ty m _ hInv hL)
      fun tg m1 ⟨⟨hne, hka⟩, hInv1⟩ => ⟨hne, hAfter i ni ty m1 hInv1 hka⟩
  | fuel + 1, ty, i, ni, m, hInv, hL => by
    dsimp only [lkCheckIndPiLoop] at hL ⊢
    refine wp5_cTag_mono (hTagPres i ni ty m _ hInv hL) fun tg m1 ⟨⟨htg, hRd⟩, hInv1⟩ =>
      ⟨htg, ?_⟩
    obtain ⟨Rn, hmNp⟩ := hNpPin i ni ty m1 hInv1
    refine wp5_mRd64_pin hmNp hRd fun hBr => ?_
    by_cases hlt : i.ult np = true
    · rw [ite_eq_left hlt] at hBr ⊢
      by_cases hd0 : dIdx = 0#64
      · rw [ite_eq_left hd0] at hBr ⊢
        have hP0 := hParamD0 i ni ty m1
          (fun nw m7 => lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx chk recNm
            Q Kafter fuel nw (i + 1#64) m7) hInv1 hlt hd0 hBr
        refine wp5_cCall1_mono (b := i64) hP0 fun param m3 h3 => ?_
        by_cases hp0 : param = 0#64
        · rw [ite_eq_left hp0] at h3 ⊢; exact h3
        · rw [ite_eq_right hp0] at h3 ⊢
          refine wp5_cCall1_mono (b := i32) h3 fun okP m4 h4 => ?_
          by_cases ho0 : okP = 0#32
          · rw [ite_eq_left ho0] at h4 ⊢; exact h4
          · rw [ite_eq_right ho0] at h4 ⊢
            refine wp5_cGet_mono h4 fun body m5 h5 =>
              wp5_cCall1_mono (b := i64) h5 fun inst m6 h6 => ?_
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at h6 ⊢; exact h6
            · rw [ite_eq_right hi0] at h6 ⊢
              refine wp5_cDec_mono h6 fun m7 h7 => wp5_cDec_mono h7 fun m8 ⟨hPreW, hTail⟩ => ?_
              dsimp only [lkCheckIndPiStepTail] at hTail ⊢
              refine wp5_cCall_mono (sfIndStage2_cWhnf_sem hOps hPreW hTail)
                fun ⟨okW, nw, errW, ⟨⟩⟩ m9 ⟨h9, hPostW⟩ => ?_
              cases okW
              · simp only [↓reduceIte] at h9 ⊢; exact h9
              · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢
                refine wp5_cDec_mono (hWhnfDec inst nw m9 _ (hPostW rfl) h9)
                  fun m10 ⟨⟨hRec, hInvNext⟩, hPostW10⟩ => ?_
                exact sfIndStage2_piLoop_sem hOps hNpPin hParamD0 hParamDn hParamDnPre
                  hIdxStep hTagPres hWhnfDec hAfter fuel nw (i + 1#64) ni m10
                  (hInvNext hPostW10) hRec
      · rw [ite_eq_right hd0] at hBr ⊢
        have hPreD := hParamDnPre i ni ty m1 hInv1 hlt hd0 _ hBr
        have hDn := hParamDn i ni ty m1
          (fun nw m5 => lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx chk recNm
            Q Kafter fuel nw (i + 1#64) m5) hInv1 hlt hd0 hPreD
        refine wp5_cGet_mono hDn fun dom _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
          wp5_mRd_lift h2 fun _ _ h3 => wp5_cGet_mono h3 fun _ _ h4 =>
          wp5_cCall1_mono (b := i64) h4 fun _ _ h5 =>
          wp5_cCall_mono h5 fun ⟨okD, deq, _, ⟨⟩⟩ _ h6 => ?_
        cases okD
        · simp only [↓reduceIte] at h6 ⊢; exact h6
        · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
          cases deq
          · simp only [↓reduceIte] at h6 ⊢; exact h6
          · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
            refine wp5_cGet_mono h6 fun _ _ h7 => wp5_mRd_lift h7 fun _ _ h8 =>
              wp5_mRd_lift h8 fun _ _ h9 => wp5_cCall1_mono (b := i64) h9 fun inst _ h10 => ?_
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at h10 ⊢; exact h10
            · rw [ite_eq_right hi0] at h10 ⊢
              refine wp5_cDec_mono h10 fun _ h11 => ?_
              dsimp only [lkCheckIndPiStepTail] at h11 ⊢
              refine wp5_cCall_mono h11 fun ⟨okW, nw, _, ⟨⟩⟩ _ h12 => ?_
              cases okW
              · simp only [↓reduceIte] at h12 ⊢; exact h12
              · simp only [Bool.true_eq_false, ↓reduceIte] at h12 ⊢
                exact wp5_cDec_mono h12 fun m13 ⟨hRec, hInvNext⟩ =>
                  sfIndStage2_piLoop_sem hOps hNpPin hParamD0 hParamDn hParamDnPre
                    hIdxStep hTagPres hWhnfDec hAfter fuel nw (i + 1#64) ni m13 hInvNext hRec
    · rw [ite_eq_right hlt] at hBr ⊢
      have hIdx := hIdxStep i ni ty m1
        (fun nw m5 => lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx chk recNm
          Q Kafter fuel nw i m5) hInv1 (Bool.eq_false_iff.mpr hlt) hBr
      refine wp5_cCall1_mono (b := i64) hIdx fun loc _ h3 => ?_
      by_cases hl0 : loc = 0#64
      · rw [ite_eq_left hl0] at h3 ⊢; exact h3
      · rw [ite_eq_right hl0] at h3 ⊢
        refine wp5_cGet_mono h3 fun _ _ h4 => wp5_cCall1_mono (b := i64) h4 fun inst _ h5 => ?_
        by_cases hi0 : inst = 0#64
        · rw [ite_eq_left hi0] at h5 ⊢; exact h5
        · rw [ite_eq_right hi0] at h5 ⊢
          refine wp5_cDec_mono h5 fun _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
            wp5_mRd_lift h7 fun _ _ h8 => wp5_mRd_lift h8 fun _ _ h9 =>
            wp5_mWr_lift h9 fun _ h10 => wp5_cDec_mono h10 fun _ h11 => ?_
          dsimp only [lkCheckIndPiStepTail] at h11 ⊢
          refine wp5_cCall_mono h11 fun ⟨okW, nw, _, ⟨⟩⟩ _ h12 => ?_
          cases okW
          · simp only [↓reduceIte] at h12 ⊢; exact h12
          · simp only [Bool.true_eq_false, ↓reduceIte] at h12 ⊢
            exact wp5_cDec_mono h12 fun m13 ⟨hRec, hInvNext⟩ =>
              sfIndStage2_piLoop_sem hOps hNpPin hParamD0 hParamDn hParamDnPre
                hIdxStep hTagPres hWhnfDec hAfter fuel nw i (ni + 1#64) m13 hInvNext hRec

/-- **Compiled Stage-2 Post-Pi Sort/Level/Flag Walker (`sfIndStage2_afterPi_sem`)**:
walks real compiled `lkCheckIndAfterPi` on `lkIndPreK 28`, pinning `i = np` (`i ≠ np` fails with
error `8#32`), unwrapping `ensure_sort` (`sfIndStage2_cEnsureSort_sem`), reading `sortE` level,
`is_impredicative`, and `has_large_elim`, and delegating `lkCheckIndAfterLe` via `hDone`! -/
theorem sfIndStage2_afterPi_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st indType nm dIdx chk recNm ty i np : BitVec 64}
    {PostCheck PostWhnf PostSort : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PostDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {PreCheck PreWhnf PreSort : BitVec 64 → Mem 64 → Prop}
    {PreDefEq : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {Pafter : BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {Q Q' : Post tyExpV} {Knext Knext' : Mem 64 → Prop} {m : Mem 64}
    (hOps : SfIndStage2TcOps (Ψ ro) st PostCheck PostWhnf PostSort PostDefEq
      PreCheck PreWhnf PreSort PreDefEq)
    (hErr : ∀ e m', Q (false, e, ()) m' → Q' (false, e, ()) m')
    (hNp : ∃ R, (cell64 (st + 80#64) np ⋆ R) m)
    (hPreSort : i = np → PreSort ty m)
    (hSortFlags : ∀ (sortE : BitVec 64) (m2 : Mem 64) (K : BitVec 64 → BitVec 32 → BitVec 32 →
        Mem 64 → Prop),
      i = np → PostSort ty sortE m2 →
      (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) sortE 0#32 fun lvl =>
       Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_is_impredicative" ty1 i32
         (indType, ()) fun rawImp =>
       Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_has_large_elim" ty1 i32
         (indType, ()) fun rawLe =>
           K lvl (if rawImp ≠ 0#32 then 1#32 else 0#32) (if rawLe ≠ 0#32 then 1#32 else 0#32)) m2 →
      (Env.InductiveWp5.cGet (lkIndPreK 28 Γext Ψ ro) sortE 0#32 fun lvl =>
       Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_is_impredicative" ty1 i32
         (indType, ()) fun rawImp =>
       Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_has_large_elim" ty1 i32
         (indType, ()) fun rawLe m3 =>
           let itImp := if rawImp ≠ 0#32 then 1#32 else 0#32
           let itLe := if rawLe ≠ 0#32 then 1#32 else 0#32
           K lvl itImp itLe m3 ∧ Pafter lvl itImp itLe m3) m2)
    (hDone : ∀ (sortE lvl : BitVec 64) (itImp itLe : BitVec 32) (m3 : Mem 64),
      i = np → Pafter lvl itImp itLe m3 →
      lkCheckIndAfterLe (lkIndPreK 28 Γext Ψ ro) rt st nm dIdx sortE lvl ty chk recNm
        itImp itLe Q Knext m3 →
      lkCheckIndAfterLe (lkIndPreK 28 Γext Ψ ro) rt st nm dIdx sortE lvl ty chk recNm
        itImp itLe Q' Knext' m3)
    (hSpec : lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt st indType nm dIdx chk recNm ty i
      Q Knext m) :
    lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt st indType nm dIdx chk recNm ty i
      Q' Knext' m := by
  dsimp only [lkCheckIndAfterPi] at hSpec ⊢
  rcases hNp with ⟨Rn, hmNp⟩
  refine wp5_mRd64_pin hmNp hSpec fun hBr => ?_
  by_cases hi : i ≠ np
  · rw [ite_eq_left hi] at hBr ⊢; exact cChkErr3_lift_s2 (hErr 8#32) hBr
  · rw [ite_eq_right hi] at hBr ⊢
    have hiEq : i = np := Decidable.of_not_not hi
    refine wp5_cCall_mono (sfIndStage2_cEnsureSort_sem hOps (hPreSort hiEq) hBr)
      fun ⟨okS, sortE, errS, ⟨⟩⟩ m2 ⟨h2, hPostS⟩ => ?_
    cases okS
    · simp only [↓reduceIte] at h2 ⊢; exact cChkErr3_lift_s2 (hErr errS) h2
    · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
      dsimp only [lkCheckIndAfterImp] at h2 ⊢
      have hSF := hSortFlags sortE m2
        (fun lvl itImp itLe => lkCheckIndAfterLe (lkIndPreK 28 Γext Ψ ro) rt st nm dIdx
          sortE lvl ty chk recNm itImp itLe Q Knext) hiEq (hPostS rfl) h2
      refine wp5_cGet_mono hSF fun lvl _ h3 =>
        wp5_cCall1_mono (b := i32) h3 fun rawImp _ h4 =>
        wp5_cCall1_mono (b := i32) h4 fun rawLe m3 ⟨hLe, hPa⟩ =>
          hDone sortE lvl _ _ m3 hiEq hPa hLe

/-! ## 3. Stage-2 `LkIndLoopOkSpec` & `LkIndLoopStageSpec` Dischargers -/

/-- Structured semantic soundness bundle for Stage 2 (`check_inductive_types` on `lkIndPreK 28`):
pairs `MR 108`'s `sfIndStage2_checkTypes_lvls_update` prelude with the per-iteration inductive
check invariant (`LoopI dIdx m`) transitioning `SfIndEarlyStage0Inv` + `lps.Nodup` →
`SfIndEarlySt2`.
Retained fields: `pre_lps`, `lvls_call`, `dec_oldLvls`, `loop_init`, `loop_exit`, `loop_sz_pin`,
`loop_step`. -/
structure SfIndStage2LoopSem (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr opsPtr st : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (Inv1 : Mem 64 → Prop) (lpsP oldLvls indSz : BitVec 64)
    (Pframe : Mem 64 → Prop) (LoopI : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  pre_lps : ∀ m, Inv1 m → ∃ R, (cell64 (st + 72#64) lpsP ⋆ R) m
  lvls_call : ∀ {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
    Inv1 m →
    Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_level_lparams_to_levels" ty2 i64
      (rt, lpsP, ()) K m →
    Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_level_lparams_to_levels" ty2 i64
      (rt, lpsP, ())
      (fun lvls m1 => K lvls m1 ∧ (lvls ≠ 0#64 → (cell64 (st + 104#64) oldLvls ⋆ Pframe) m1)) m
  dec_oldLvls : ∀ {lvls : BitVec 64} {m1 : Mem 64} {K : Mem 64 → Prop},
    lvls ≠ 0#64 → (cell64 (st + 104#64) oldLvls ⋆ Pframe) m1 →
    Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt oldLvls K m1 →
    Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt oldLvls
      (fun m2 => K m2 ∧ (cell64 (st + 104#64) oldLvls ⋆ Pframe) m2) m1
  loop_init : ∀ {lvls : BitVec 64} {m2 : Mem 64},
    lvls ≠ 0#64 → (cell64 (st + 104#64) lvls ⋆ Pframe) m2 → LoopI lvls 0#64 m2
  loop_exit : ∀ {lvls dIdx : BitVec 64} {m : Mem 64} {K : Mem 64 → Prop},
    LoopI lvls dIdx m →
    (∃ R, (cell64 (st + 176#64) indSz ⋆ R) m) ∧ dIdx.ult indSz = false →
    Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64 K m →
    Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
      (fun m1 => K m1 ∧ SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd m1) m
  loop_sz_pin : ∀ {lvls dIdx : BitVec 64} {m : Mem 64},
    LoopI lvls dIdx m → ∃ R, (cell64 (st + 176#64) indSz ⋆ R) m
  loop_step : ∀ {lvls dIdx : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {n : Nat},
    LoopI lvls dIdx m → dIdx.ult indSz = true →
    (Env.InductiveWp5.mRd64 (st + 168#64) fun itData =>
     Env.InductiveWp5.mRd64 (itData + dIdx * 8#64) fun indType =>
     Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_name" ty1 i64 (indType, ())
       fun nm =>
     Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_type" ty1 i64 (indType, ())
       fun origTy =>
     Env.InductiveWp5.mRd64 (st + 8#64) fun pool1 =>
     Env.InductiveWp5.mRd64 (st + 16#64) fun envP =>
     Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_env_contains" ty3 i32
       (pool1, envP, nm, ()) fun cont1 m1 =>
       if cont1 ≠ 0#32 then
         Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
           (fun m2 => Q (false, 4#32, ()) m2) m1
       else
         Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_mk_rec_name" ty2 i64 (rt, nm, ())
           (fun recNm m2 =>
             if recNm = 0#64 then
               Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                 (fun m3 => Q (false, 1#32, ()) m3) m2
             else
               (Env.InductiveWp5.mRd64 (st + 8#64) fun pool2 =>
                Env.InductiveWp5.mRd64 (st + 16#64) fun env2 =>
                Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_env_contains" ty3 i32
                  (pool2, env2, recNm, ()) fun cont2 m3 =>
                  if cont2 ≠ 0#32 then
                    Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                      (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                        fun m4 => Q (false, 4#32, ()) m4) m3
                  else
                    Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_check_structural"
                      ty2 i32 (rt, origTy, ()) (fun rs m4 =>
                      if rs ≠ 0#32 then
                        Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                          (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                            fun m5 => Q (false, lkIndMapStructRc rs, ()) m5) m4
                      else
                        Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro)
                          "lk_ind_check_no_mvar_fvar" ty1 i32 (origTy, ()) (fun mv m5 =>
                          if mv ≠ 0#32 then
                            Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                              (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                                fun m6 => Q (false, mv, ()) m6) m5
                          else
                            (Env.InductiveWp5.mRd64 (st + 72#64) fun lpsCur =>
                             Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro)
                               "lean__add_inductive_fn__tc_check" ty4 tyExpE
                               (rt, st, origTy, lpsCur, ()) fun (okC, chk, errC, ()) m6 =>
                               if okC = false then
                                 Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                                   (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                                     fun m7 => Q (false, errC, ()) m7) m6
                               else
                                 (Env.InductiveWp5.mRd64 (st + 144#64) fun niP =>
                                  Env.InductiveWp5.mWr64 (niP + dIdx * 8#64) 0#64 <|
                                  Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro)
                                    "lean__add_inductive_fn__whnf" ty3 tyExpE
                                    (rt, st, origTy, ()) fun (okW, ty0, errW, ()) m7 =>
                                    if okW = false then
                                      Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt chk
                                        (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                                          (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                                            fun m8 => Q (false, errW, ()) m8)) m7
                                    else
                                      Env.InductiveWp5.mFuel (fun npF =>
                                        lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx
                                          chk recNm Q
                                          (fun ty i =>
                                            lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt st
                                              indType nm dIdx chk recNm ty i Q
                                              (lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt
                                                st Q n (dIdx + 1#64)))
                                          npF ty0 0#64) m7) m6) m5) m4) m3) m2) m1) m →
    (Env.InductiveWp5.mRd64 (st + 168#64) fun itData =>
     Env.InductiveWp5.mRd64 (itData + dIdx * 8#64) fun indType =>
     Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_name" ty1 i64 (indType, ())
       fun nm =>
     Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_indtype_type" ty1 i64 (indType, ())
       fun origTy =>
     Env.InductiveWp5.mRd64 (st + 8#64) fun pool1 =>
     Env.InductiveWp5.mRd64 (st + 16#64) fun envP =>
     Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_env_contains" ty3 i32
       (pool1, envP, nm, ()) fun cont1 m1 =>
       if cont1 ≠ 0#32 then
         Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
           (fun m2 => Q (false, 4#32, ()) m2 ∧ (false = true →
             SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd m2)) m1
       else
         Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_mk_rec_name" ty2 i64 (rt, nm, ())
           (fun recNm m2 =>
             if recNm = 0#64 then
               Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                 (fun m3 => Q (false, 1#32, ()) m3 ∧ (false = true →
                   SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd m3)) m2
             else
               (Env.InductiveWp5.mRd64 (st + 8#64) fun pool2 =>
                Env.InductiveWp5.mRd64 (st + 16#64) fun env2 =>
                Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_env_contains" ty3 i32
                  (pool2, env2, recNm, ()) fun cont2 m3 =>
                  if cont2 ≠ 0#32 then
                    Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                      (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                        fun m4 => Q (false, 4#32, ()) m4 ∧ (false = true →
                          SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd m4))
                      m3
                  else
                    Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro) "lk_expr_check_structural"
                      ty2 i32 (rt, origTy, ()) (fun rs m4 =>
                      if rs ≠ 0#32 then
                        Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                          (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                            fun m5 => Q (false, lkIndMapStructRc rs, ()) m5 ∧ (false = true →
                              SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys
                                vd m5)) m4
                      else
                        Env.InductiveWp5.cCall1 (lkIndPreK 28 Γext Ψ ro)
                          "lk_ind_check_no_mvar_fvar" ty1 i32 (origTy, ()) (fun mv m5 =>
                          if mv ≠ 0#32 then
                            Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                              (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                                fun m6 => Q (false, mv, ()) m6 ∧ (false = true →
                                  SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np
                                    tys vd m6)) m5
                          else
                            (Env.InductiveWp5.mRd64 (st + 72#64) fun lpsCur =>
                             Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro)
                               "lean__add_inductive_fn__tc_check" ty4 tyExpE
                               (rt, st, origTy, lpsCur, ()) fun (okC, chk, errC, ()) m6 =>
                               if okC = false then
                                 Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                                   (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                                     fun m7 => Q (false, errC, ()) m7 ∧ (false = true →
                                       SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps
                                         np tys vd m7)) m6
                               else
                                 (Env.InductiveWp5.mRd64 (st + 144#64) fun niP =>
                                  Env.InductiveWp5.mWr64 (niP + dIdx * 8#64) 0#64 <|
                                  Env.InductiveWp5.cCall (lkIndPreK 28 Γext Ψ ro)
                                    "lean__add_inductive_fn__whnf" ty3 tyExpE
                                    (rt, st, origTy, ()) fun (okW, ty0, errW, ()) m7 =>
                                    if okW = false then
                                      Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt chk
                                        (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt recNm
                                          (Env.InductiveWp5.cDec (lkIndPreK 28 Γext Ψ ro) rt 1#64
                                            fun m8 => Q (false, errW, ()) m8 ∧ (false = true →
                                              SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr
                                                st lps np tys vd m8))) m7
                                    else
                                      Env.InductiveWp5.mFuel (fun npF =>
                                        lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt st dIdx
                                          chk recNm
                                          (fun (ok, err, ()) mx => Q (ok, err, ()) mx ∧
                                            (ok = true → SfIndEarlySt2 den env lkenv rt pool envPtr
                                              opsPtr st lps np tys vd mx))
                                          (fun ty i =>
                                            lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt st
                                              indType nm dIdx chk recNm ty i
                                              (fun (ok, err, ()) mx => Q (ok, err, ()) mx ∧
                                                (ok = true → SfIndEarlySt2 den env lkenv rt pool
                                                  envPtr opsPtr st lps np tys vd mx))
                                              (fun mx => LoopI lvls (dIdx + 1#64) mx ∧
                                                lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt
                                                  st Q n (dIdx + 1#64) mx))
                                          npF ty0 0#64) m7) m6) m5) m4) m3) m2) m1) m

/-- **Stage-2 Pure `ok = true` Invariant Discharger (`sfIndStage2_checkTypes_ok_sem`)**:
composes `MR 108`'s `sfIndStage2_checkTypes_lvls_update` with `lkCheckIndTypesLoop` induction to
discharge `LkIndLoopOkSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))` into
`SfIndEarlySt2`! -/
theorem sfIndStage2_checkTypes_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr self : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {Inv1 : Mem 64 → Prop} {lpsP oldLvls indSz : BitVec 64}
    {Pframe : Mem 64 → Prop} {LoopI : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hSem : SfIndStage2LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr self
      lps np tys vd Inv1 lpsP oldLvls indSz Pframe LoopI) :
    LkIndLoopOkSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt self Inv1 (SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr self lps np tys vd) := by
  intro m Q hPre hSpec
  let Q' : Post tyExpV := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧
    (ok = true → SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr self lps np tys vd m')
  have hLoopWalk : ∀ (lvls : BitVec 64) (n : Nat) (dIdx : BitVec 64) (mx : Mem 64),
      LoopI lvls dIdx mx →
      lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q n dIdx mx →
      lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q' n dIdx mx := by
    intro lvls n; induction n with
    | zero =>
      intro dIdx mx hI hL
      dsimp only [lkCheckIndTypesLoop] at hL ⊢
      rcases hL with ⟨szG, RG, hmG, hult, hDec⟩
      obtain ⟨Rs, hmS⟩ := hSem.loop_sz_pin hI
      have hEq : szG = indSz := sfLoopCell64_agree hmG hmS
      subst szG
      exact ⟨indSz, RG, hmG, hult,
        wp5_cDec_mono (hSem.loop_exit hI ⟨⟨Rs, hmS⟩, hult⟩ hDec) fun m1 ⟨hq, hst2⟩ =>
          ⟨hq, fun _ => hst2⟩⟩
    | succ n ih =>
      intro dIdx mx hI hL
      dsimp only [lkCheckIndTypesLoop] at hL ⊢
      rcases hL with ⟨szG, RG, hmG, hult, hBody⟩
      obtain ⟨Rs, hmS⟩ := hSem.loop_sz_pin hI
      have hEq : szG = indSz := sfLoopCell64_agree hmG hmS
      subst szG
      refine ⟨indSz, RG, hmG, hult, ?_⟩
      have hStep := hSem.loop_step hI hult hBody
      -- Thread `ih` through the recursive `Knext` of `lkCheckIndPiLoop`/`lkCheckIndAfterPi`!
      have hMonoAfter : ∀ (indType nm chk recNm ty i : BitVec 64) (m0 : Mem 64),
          lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt self indType nm dIdx chk recNm ty i Q'
            (fun my => LoopI lvls (dIdx + 1#64) my ∧
              lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q n (dIdx + 1#64) my) m0 →
          lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt self indType nm dIdx chk recNm ty i Q'
            (lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q' n (dIdx + 1#64)) m0 := by
        intro indType nm chk recNm ty i m0 hA
        have hMonoSF : ∀ (sortE : BitVec 64) (m1 : Mem 64),
            lkCheckIndAfterSortFlags (lkIndPreK 28 Γext Ψ ro) rt self nm sortE ty chk recNm Q'
              (fun my => LoopI lvls (dIdx + 1#64) my ∧
                lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q n (dIdx + 1#64) my) m1 →
            lkCheckIndAfterSortFlags (lkIndPreK 28 Γext Ψ ro) rt self nm sortE ty chk recNm Q'
              (lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q' n (dIdx + 1#64)) m1 := by
          intro sortE m1 hSF
          dsimp only [lkCheckIndAfterSortFlags] at hSF ⊢
          refine wp5_mRd_lift hSF fun _ _ h1 => wp5_cInc_mono h1 fun _ h2 =>
            wp5_cInc_mono h2 fun _ h3 => wp5_mRd_lift h3 fun _ _ h4 =>
            wp5_cCall1_mono (b := i64) h4 fun ic _ h5 => ?_
          by_cases hic : ic = 0#64
          · rw [ite_eq_left hic] at h5 ⊢; exact h5
          · rw [ite_eq_right hic] at h5 ⊢
            refine wp5_cCall1_mono (b := i32) h5 fun okP _ h6 => ?_
            by_cases ho : okP = 0#32
            · rw [ite_eq_left ho] at h6 ⊢; exact h6
            · rw [ite_eq_right ho] at h6 ⊢
              exact wp5_cDec_mono h6 fun _ h7 => wp5_cDec_mono h7 fun _ h8 =>
                wp5_cDec_mono h8 fun _ h9 => wp5_cDec_mono h9 fun _ h10 =>
                wp5_cDec_mono h10 fun my ⟨hIn, hRec⟩ => ih (dIdx + 1#64) my hIn hRec
        dsimp only [lkCheckIndAfterPi] at hA ⊢
        refine wp5_mRd_lift hA fun npV _ h1 => ?_
        by_cases hi : i ≠ npV
        · rw [ite_eq_left hi] at h1 ⊢; exact h1
        · rw [ite_eq_right hi] at h1 ⊢
          refine wp5_cCall_mono h1 fun ⟨okS, sortE, _, ⟨⟩⟩ _ h2 => ?_
          cases okS
          · simp only [↓reduceIte] at h2 ⊢; exact h2
          · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
            refine wp5_cGet_mono h2 fun lvl _ h3 =>
              wp5_cCall1_mono (b := i32) h3 fun rawImp _ h4 => ?_
            dsimp only [lkCheckIndAfterImp] at h4 ⊢
            refine wp5_cCall1_mono (b := i32) h4 fun rawLe _ h5 => ?_
            dsimp only [lkCheckIndAfterLe] at h5 ⊢
            by_cases hd0 : dIdx = 0#64
            · rw [ite_eq_left hd0] at h5 ⊢
              refine wp5_cInc_mono h5 fun _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
                wp5_cDec_mono h7 fun _ h8 => wp5_mWr_lift h8 fun _ h9 =>
                wp5_mRd_lift h9 fun _ _ h10 => wp5_cCall1_mono (b := i32) h10 fun nz _ h11 => ?_
              by_cases hnz : nz = 2#32
              · rw [ite_eq_left hnz] at h11 ⊢; exact h11
              · rw [ite_eq_right hnz] at h11 ⊢
                refine wp5_mWr_lift h11 fun _ h12 => wp5_mWr_lift h12 fun _ h13 =>
                  wp5_mWr_lift h13 fun _ h14 => wp5_mRd_lift h14 fun imp2 _ h15 => ?_
                by_cases himp : imp2 ≠ 0#32
                · rw [ite_eq_left himp] at h15 ⊢
                  refine wp5_mRd_lift h15 fun _ _ h16 =>
                    wp5_cCall1_mono (b := i32) h16 fun z _ h17 => ?_
                  by_cases hz2 : z = 2#32
                  · rw [ite_eq_left hz2] at h17 ⊢; exact h17
                  · rw [ite_eq_right hz2] at h17 ⊢
                    by_cases hz0 : z = 0#32
                    · rw [ite_eq_left hz0] at h17 ⊢; exact h17
                    · rw [ite_eq_right hz0] at h17 ⊢; exact hMonoSF sortE _ h17
                · rw [ite_eq_right himp] at h15 ⊢; exact hMonoSF sortE _ h15
            · rw [ite_eq_right hd0] at h5 ⊢
              refine wp5_mRd_lift h5 fun _ _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
                wp5_cCall1_mono (b := i32) h7 fun eq _ h8 => ?_
              by_cases heq2 : eq = 2#32
              · rw [ite_eq_left heq2] at h8 ⊢; exact h8
              · rw [ite_eq_right heq2] at h8 ⊢
                by_cases heq0 : eq = 0#32
                · rw [ite_eq_left heq0] at h8 ⊢; exact h8
                · rw [ite_eq_right heq0] at h8 ⊢
                  refine wp5_mRd_lift h8 fun sImp _ h9 => ?_
                  by_cases hci : (if rawImp ≠ 0#32 then 1#32 else 0#32) ≠ sImp
                  · rw [ite_eq_left hci] at h9 ⊢; exact h9
                  · rw [ite_eq_right hci] at h9 ⊢
                    refine wp5_mRd_lift h9 fun sLe _ h10 => ?_
                    by_cases hcl : (if rawLe ≠ 0#32 then 1#32 else 0#32) ≠ sLe
                    · rw [ite_eq_left hcl] at h10 ⊢; exact h10
                    · rw [ite_eq_right hcl] at h10 ⊢; exact hMonoSF sortE _ h10
      have hMonoPi : ∀ (indType nm chk recNm : BitVec 64) (npF : Nat) (ty i : BitVec 64)
          (m0 : Mem 64),
          lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt self dIdx chk recNm Q'
            (fun ty' i' => lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt self indType nm dIdx
              chk recNm ty' i' Q' (fun my => LoopI lvls (dIdx + 1#64) my ∧
                lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q n (dIdx + 1#64) my))
            npF ty i m0 →
          lkCheckIndPiLoop (lkIndPreK 28 Γext Ψ ro) rt self dIdx chk recNm Q'
            (fun ty' i' => lkCheckIndAfterPi (lkIndPreK 28 Γext Ψ ro) rt self indType nm dIdx
              chk recNm ty' i' Q' (lkCheckIndTypesLoop (lkIndPreK 28 Γext Ψ ro) rt self Q' n
                (dIdx + 1#64)))
            npF ty i m0 := by
        intro indType nm chk recNm npF; induction npF with
        | zero =>
          intro ty i m0 hP; dsimp only [lkCheckIndPiLoop] at hP ⊢
          exact wp5_cTag_mono hP fun _ _ ⟨hne, hA⟩ =>
            ⟨hne, hMonoAfter indType nm chk recNm _ _ _ hA⟩
        | succ npF ihP =>
          intro ty i m0 hP; dsimp only [lkCheckIndPiLoop] at hP ⊢
          refine wp5_cTag_mono hP fun _ _ ⟨htg, h1⟩ => ⟨htg, wp5_mRd_lift h1 fun npV _ h2 => ?_⟩
          by_cases hlt : i.ult npV = true
          · rw [ite_eq_left hlt] at h2 ⊢
            by_cases hd0 : dIdx = 0#64
            · rw [ite_eq_left hd0] at h2 ⊢
              refine wp5_cCall1_mono (b := i64) h2 fun p _ h3 => ?_
              by_cases hp0 : p = 0#64
              · rw [ite_eq_left hp0] at h3 ⊢; exact h3
              · rw [ite_eq_right hp0] at h3 ⊢
                refine wp5_cCall1_mono (b := i32) h3 fun okP _ h4 => ?_
                by_cases ho : okP = 0#32
                · rw [ite_eq_left ho] at h4 ⊢; exact h4
                · rw [ite_eq_right ho] at h4 ⊢
                  refine wp5_cGet_mono h4 fun _ _ h5 =>
                    wp5_cCall1_mono (b := i64) h5 fun inst _ h6 => ?_
                  by_cases hi : inst = 0#64
                  · rw [ite_eq_left hi] at h6 ⊢; exact h6
                  · rw [ite_eq_right hi] at h6 ⊢
                    refine wp5_cDec_mono h6 fun _ h7 => wp5_cDec_mono h7 fun _ h8 => ?_
                    dsimp only [lkCheckIndPiStepTail] at h8 ⊢
                    refine wp5_cCall_mono h8 fun ⟨okW, nw, _, ⟨⟩⟩ _ h9 => ?_
                    cases okW
                    · simp only [↓reduceIte] at h9 ⊢; exact h9
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢
                      exact wp5_cDec_mono h9 fun m10 h10 => ihP nw (i + 1#64) m10 h10
            · rw [ite_eq_right hd0] at h2 ⊢
              refine wp5_cGet_mono h2 fun _ _ h3 => wp5_mRd_lift h3 fun _ _ h4 =>
                wp5_mRd_lift h4 fun _ _ h5 => wp5_cGet_mono h5 fun _ _ h6 =>
                wp5_cCall1_mono (b := i64) h6 fun _ _ h7 =>
                wp5_cCall_mono h7 fun ⟨okD, deq, _, ⟨⟩⟩ _ h8 => ?_
              cases okD
              · simp only [↓reduceIte] at h8 ⊢; exact h8
              · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
                cases deq
                · simp only [↓reduceIte] at h8 ⊢; exact h8
                · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
                  refine wp5_cGet_mono h8 fun _ _ h9 => wp5_mRd_lift h9 fun _ _ h10 =>
                    wp5_mRd_lift h10 fun _ _ h11 =>
                    wp5_cCall1_mono (b := i64) h11 fun inst _ h12 => ?_
                  by_cases hi : inst = 0#64
                  · rw [ite_eq_left hi] at h12 ⊢; exact h12
                  · rw [ite_eq_right hi] at h12 ⊢
                    refine wp5_cDec_mono h12 fun _ h13 => ?_
                    dsimp only [lkCheckIndPiStepTail] at h13 ⊢
                    refine wp5_cCall_mono h13 fun ⟨okW, nw, _, ⟨⟩⟩ _ h14 => ?_
                    cases okW
                    · simp only [↓reduceIte] at h14 ⊢; exact h14
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h14 ⊢
                      exact wp5_cDec_mono h14 fun m15 h15 => ihP nw (i + 1#64) m15 h15
          · rw [ite_eq_right hlt] at h2 ⊢
            refine wp5_cCall1_mono (b := i64) h2 fun loc _ h3 => ?_
            by_cases hl : loc = 0#64
            · rw [ite_eq_left hl] at h3 ⊢; exact h3
            · rw [ite_eq_right hl] at h3 ⊢
              refine wp5_cGet_mono h3 fun _ _ h4 =>
                wp5_cCall1_mono (b := i64) h4 fun inst _ h5 => ?_
              by_cases hi : inst = 0#64
              · rw [ite_eq_left hi] at h5 ⊢; exact h5
              · rw [ite_eq_right hi] at h5 ⊢
                refine wp5_cDec_mono h5 fun _ h6 => wp5_mRd_lift h6 fun _ _ h7 =>
                  wp5_mRd_lift h7 fun _ _ h8 => wp5_mRd_lift h8 fun _ _ h9 =>
                  wp5_mWr_lift h9 fun _ h10 => wp5_cDec_mono h10 fun _ h11 => ?_
                dsimp only [lkCheckIndPiStepTail] at h11 ⊢
                refine wp5_cCall_mono h11 fun ⟨okW, nw, _, ⟨⟩⟩ _ h12 => ?_
                cases okW
                · simp only [↓reduceIte] at h12 ⊢; exact h12
                · simp only [Bool.true_eq_false, ↓reduceIte] at h12 ⊢
                  exact wp5_cDec_mono h12 fun m13 h13 => ihP nw i m13 h13
      refine wp5_mRd_lift hStep fun _ _ h1 => wp5_mRd_lift h1 fun indType _ h2 =>
        wp5_cCall1_mono (b := i64) h2 fun nm _ h3 =>
        wp5_cCall1_mono (b := i64) h3 fun origTy _ h4 =>
        wp5_mRd_lift h4 fun _ _ h5 => wp5_mRd_lift h5 fun _ _ h6 =>
        wp5_cCall1_mono (b := i32) h6 fun cont1 _ h7 => ?_
      by_cases hc1 : cont1 ≠ 0#32
      · rw [ite_eq_left hc1] at h7 ⊢; exact h7
      · rw [ite_eq_right hc1] at h7 ⊢
        refine wp5_cCall1_mono (b := i64) h7 fun recNm _ h8 => ?_
        by_cases hrn : recNm = 0#64
        · rw [ite_eq_left hrn] at h8 ⊢; exact h8
        · rw [ite_eq_right hrn] at h8 ⊢
          refine wp5_mRd_lift h8 fun _ _ h9 => wp5_mRd_lift h9 fun _ _ h10 =>
            wp5_cCall1_mono (b := i32) h10 fun cont2 _ h11 => ?_
          by_cases hc2 : cont2 ≠ 0#32
          · rw [ite_eq_left hc2] at h11 ⊢; exact h11
          · rw [ite_eq_right hc2] at h11 ⊢
            refine wp5_cCall1_mono (b := i32) h11 fun rs _ h12 => ?_
            by_cases hrs : rs ≠ 0#32
            · rw [ite_eq_left hrs] at h12 ⊢; exact h12
            · rw [ite_eq_right hrs] at h12 ⊢
              refine wp5_cCall1_mono (b := i32) h12 fun mv _ h13 => ?_
              by_cases hmv : mv ≠ 0#32
              · rw [ite_eq_left hmv] at h13 ⊢; exact h13
              · rw [ite_eq_right hmv] at h13 ⊢
                refine wp5_mRd_lift h13 fun _ _ h14 =>
                  wp5_cCall_mono h14 fun ⟨okC, chk, _, ⟨⟩⟩ _ h15 => ?_
                cases okC
                · simp only [↓reduceIte] at h15 ⊢; exact h15
                · simp only [Bool.true_eq_false, ↓reduceIte] at h15 ⊢
                  refine wp5_mRd_lift h15 fun _ _ h16 => wp5_mWr_lift h16 fun _ h17 =>
                    wp5_cCall_mono h17 fun ⟨okW, ty0, _, ⟨⟩⟩ _ h18 => ?_
                  cases okW
                  · simp only [↓reduceIte] at h18 ⊢; exact h18
                  · simp only [Bool.true_eq_false, ↓reduceIte] at h18 ⊢
                    exact wp5_mFuel_lift h18 fun npF hP =>
                      hMonoPi indType nm chk recNm npF ty0 0#64 _ hP
  exact sfIndStage2_checkTypes_lvls_update (P := Pframe) (hSem.pre_lps m hPre)
    (fun K hC => hSem.lvls_call hPre hC)
    (fun _ _ _ hne hm1 hDec => hSem.dec_oldLvls hne hm1 hDec)
    (fun lvls m2 n hne hm2 hL => hLoopWalk lvls n 0#64 m2 (hSem.loop_init hne hm2) hL)
    (fun _ hq => ⟨hq, fun hf => by cases hf⟩) hSpec

/-- **Stage-2 Full Compiled Semantic Discharger (`sfIndStage2_checkTypes_sem_compiled`)**:
composes `sfIndStage2_checkTypes_ok_sem` with `MR 108`'s `sfIndStage2_checkTypes_compiled` to
discharge `LkIndLoopStageSpec` on `lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro)`! -/
theorem sfIndStage2_checkTypes_sem_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro)) {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr self : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {Inv1 : Mem 64 → Prop} {lpsP oldLvls indSz : BitVec 64}
    {Pframe : Mem 64 → Prop} {LoopI : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hSem : SfIndStage2LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr self
      lps np tys vd Inv1 lpsP oldLvls indSz Pframe LoopI) :
    LkIndLoopStageSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt self Inv1 (SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr self lps np tys vd) :=
  sfIndStage2_checkTypes_compiled hΨm (sfIndStage2_checkTypes_ok_sem hSem)

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 SfIndStage2TcOps
#assert_std3 sfIndStage2_cTcCheck_sem
#assert_std3 sfIndStage2_cWhnf_sem
#assert_std3 sfIndStage2_cEnsureSort_sem
#assert_std3 sfIndStage2_cIsDefEq_sem
#assert_std3 sfIndStage2_piLoop_sem
#assert_std3 sfIndStage2_afterPi_sem
#assert_std3 SfIndStage2LoopSem
#assert_std3 sfIndStage2_checkTypes_ok_sem
#assert_std3 sfIndStage2_checkTypes_sem_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage2
