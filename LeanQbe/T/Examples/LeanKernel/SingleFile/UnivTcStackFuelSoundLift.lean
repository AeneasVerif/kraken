/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundInfer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundDefEq1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundDefEq2
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Master Stack-Depth Re-Indexing Theorem (`SingleFile/UnivTcStackFuelSoundLift`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) master stack-only lifting theorem
`lkTcFullRecEnv_stack_le_semAt`:

For **ANY** dynamic derivation depth `N : Nat` (e.g. `kBudget 0 65536 6 0 = 1,703,949`,
`kBudget 0 65536 6 0 + 1 = 1,703,950`, or `kBudget 0 (2^64 - 1) 6 0`), **ANY** reachable function
`fn ∈ lkTcFullRecMod.fns` (`64` functions, including all `7` top-level `lk_tc_*` entries), and
**ANY** `SfL2BudgetApi`, lifts `lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N` directly into
`semAt Γ₀ (B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
  (sfTcStackRank fn.name) md * stepCost)`
under the `sfTcStackExt` preconditions (`sfTcGuardMem` framing of `tc + {48, 56, 76}`, `.mdata`
bound `M`, vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`) and runtime
`ScopedRecDepth` / `ScopedNatDepth` bounds (`maxRd.toNat - rd.toNat`, `sfTcNatDepthRem nd`),
with **ZERO dependence on `N` or `fl` in the `SfL2BudgetApi` budget bound**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundLift

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.Recursor TypeChecker.DefEq
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpInfer
open TypeChecker.EngineWpWhnf TypeChecker.EngineWpRecursor TypeChecker.EngineWpDefEq
open TypeChecker.EngineWpDefEq2 TypeChecker.EngineWpDefEq3 TypeChecker.EngineWpFullRec
open SingleFile.Kernel SingleFile.FullWpL2Api SingleFile.UnivTcBudgetStepSoundBase
open SingleFile.UnivTcStackFuelSoundBase SingleFile.UnivTcStackFuelSoundWhnf
open SingleFile.UnivTcStackFuelSoundRec SingleFile.UnivTcStackFuelSoundInfer
open SingleFile.UnivTcStackFuelSoundDefEq1 SingleFile.UnivTcStackFuelSoundDefEq2

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundLift leaked arch imports: {arch.toList}"

local macro "mlistS" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-- Reachability predicate for the `64` functions
(`51` `lean__tc_*` + `13` `lk_tc_*`) reachable from
the `7` top-level TypeChecker entry points (`lk_tc_{whnf,infer,is_def_eq,check,ensure_sort_core,
ensure_sort,is_prop}`). -/
@[expose] def sfTcStackReach (nm : Sym) : Bool :=
  sfTcIsLeanFn nm || sfTcIsLkFn nm

/-- Per-function `.mdata` depth index: `mdOf e` on `lean__tc_whnf`, `0` on all other functions. -/
@[expose] def sfTcFnArgMd (mdOf : BitVec 64 → Nat) (f : Sym) : (as : List Ty) → Tup Val as → Nat
  | [.bits 64, .bits 64, .bits 64], (_, _, e, ()) => if f == "lean__tc_whnf" then mdOf e else 0
  | _, _ => 0

theorem sfTcFnArgMd_le {M : Nat} {mdOf : BitVec 64 → Nat} (hmd : ∀ e, mdOf e ≤ M)
    (f : Sym) (as : List Ty) (xs : Tup Val as) : sfTcFnArgMd mdOf f as xs ≤ M := by
  unfold sfTcFnArgMd; split
  · split
    · exact hmd _
    · exact Nat.zero_le M
  · exact Nat.zero_le M

end

private theorem mCore_s {f : Fn} (h : f ∈ lkTcCoreRecFns) : f ∈ lkTcFullRecMod.fns :=
  lkTcFullRecMod_mem_core h
private theorem mInf_s {f : Fn} (h : f ∈ lkTcInferRemFns) : f ∈ lkTcFullRecMod.fns :=
  lkTcFullRecMod_mem_inferRem h
private theorem mWhnf_s {f : Fn} (h : f ∈ lkTcWhnfRemFns) : f ∈ lkTcFullRecMod.fns :=
  lkTcFullRecMod_mem_whnfRem h
private theorem mRec_s {f : Fn} (h : f ∈ lkTcRecursorRemFns) : f ∈ lkTcFullRecMod.fns :=
  lkTcFullRecMod_mem_recRem h
private theorem mDeq_s {f : Fn} (h : f ∈ lkTcDefEqExtFns) : f ∈ lkTcFullRecMod.fns :=
  lkTcFullRecMod_mem_defEqExt h

private theorem stackStep_core_whnf {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ1 Γ2 : Env} {fn : Fn}
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2)
    (hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name < sfTcStackRank fn.name →
      sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hWhnfMd : ∀ rt e inner, fn = lean__tc_whnf →
      sfTcFnArgMd mdOf fn.name fn.as xs = mdOf e → mdOf inner < mdOf e →
      ∀ m0 P0, sfTcGuardMem tc rd maxRd nd m0 →
        Γ1 "lean__tc_whnf" t3 tExpE (rt, tc, inner, ()) m0 P0 (fun _ _ _ _ => False) →
        ∃ P', Γ2 "lean__tc_whnf" t3 tExpE (rt, tc, inner, ()) m0 P' (fun _ _ _ _ => False) ∧
          ∀ r m', P' r m' → sfTcGuardMem tc rd maxRd nd m' ∧ P0 r m')
    (hfn : fn ∈ [lean__tc_ensure_sort_core, lean__tc_ensure_pi_core, lean__tc_ensure_sort,
      lean__tc_ensure_pi, lean__tc_ensure_type, lean__tc_is_prop, lean__tc_whnf_fvar,
      lean__tc_reduce_proj, lean__tc_whnf_core, lean__tc_whnf, lk_tc_ensure_sort_core,
      lk_tc_ensure_pi_core, lk_tc_ensure_sort, lk_tc_ensure_pi, lk_tc_ensure_type,
      lk_tc_is_prop, lk_tc_whnf_fvar, lk_tc_reduce_proj, lk_tc_whnf_core, lk_tc_whnf])
    (hreach : sfTcStackReach fn.name = true)
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hstep : lkTcCoreStepEnv Γ1 fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    lkTcCoreStepEnv Γ2 fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases xs with ⟨rt, tc', e, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_ensure_sort_core] at hstep ⊢
    exact leanTcEnsureSortCoreSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_ensure_pi_core] at hstep ⊢
    exact leanTcEnsurePiCoreSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_ensure_sort] at hstep ⊢
    exact leanTcEnsureSortSpec_g
      (hRank lean__tc_ensure_sort_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_is_prop] at hstep ⊢
    exact leanTcIsPropSpec_g (hExtOk rd nd)
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_ensure_sort (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_whnf_fvar] at hstep ⊢
    exact leanTcWhnfFvarSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_reduce_proj] at hstep ⊢
    exact leanTcReduceProjSpec_g (hExtOk rd nd)
      (hRank lean__tc_reduce_proj_core (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_whnf_core] at hstep ⊢
    exact leanTcWhnfCoreSpec_g
      (hRank lean__tc_whnf_core_cached (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_whnf] at hstep ⊢
    exact leanTcWhnfSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_reduce_nat (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS)) rfl (by decide))
      (fun inner hlt => hWhnfMd rt e inner rfl rfl hlt) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_ensure_sort_core,
      lkTcEnsureSortCoreSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_ensure_sort_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_ensure_pi_core,
      lkTcEnsurePiCoreSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_ensure_pi_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_ensure_sort,
      lkTcEnsureSortSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_ensure_sort (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_is_prop, lkTcIsPropSpec] at hstep ⊢
    exact cWrapExpB_g (hExtOk rd nd)
      (hRank lean__tc_is_prop (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_whnf_core, lkTcWhnfCoreSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_whnf, lkTcWhnfSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩

private theorem stackStep_core_rest {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ1 Γ2 : Env} {fn : Fn}
    (hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2)
    (hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name < sfTcStackRank fn.name →
      sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hRecCal : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name ≤ 11 → rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hfn : fn ∈ [lean__tc_infer_fvar, lean__tc_infer_lit, lean__tc_infer_constant,
      lean__tc_infer_type_core, lean__tc_infer, lean__tc_check, lk_tc_infer_fvar, lk_tc_infer_lit,
      lk_tc_infer_constant, lk_tc_infer_type_core, lk_tc_infer, lk_tc_check,
      lean__tc_reduce_recursor, lean__tc_quot_reduce_rec, lean__tc_mk_nullary_cnstr,
      lk_tc_reduce_recursor, lk_tc_quot_reduce_rec, lk_tc_mk_nullary_cnstr,
      lean__tc_is_def_eq_args, lean__tc_is_def_eq_proof_irrel, lean__tc_is_def_eq_offset,
      lean__tc_is_def_eq_unit_like, lean__tc_try_unfold_proj_app,
      lean__tc_try_string_lit_expansion_core, lean__tc_quick_is_def_eq, lean__tc_is_def_eq,
      lk_tc_is_def_eq_args, lk_tc_is_def_eq_proof_irrel, lk_tc_is_def_eq_offset,
      lk_tc_is_def_eq_unit_like, lk_tc_try_unfold_proj_app, lk_tc_try_string_lit_expansion_core,
      lk_tc_quick_is_def_eq, lk_tc_is_def_eq])
    (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hstep : lkTcCoreStepEnv Γ1 fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    lkTcCoreStepEnv Γ2 fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_infer_fvar] at hstep ⊢
    exact leanTcInferFvarSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_infer_lit] at hstep ⊢
    exact leanTcInferLitSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_infer_constant] at hstep ⊢
    exact leanTcInferConstantSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_infer_type_core] at hstep ⊢
    exact leanTcInferTypeCoreSpec_g (hExtOk rd nd) (fun _ => hExtOk (rd + 1#64) nd)
      (hRecCal lean__tc_infer_lit (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_proj (mInf_s (by dsimp only [lkTcInferRemFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_fvar (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_constant (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_lambda (mInf_s (by dsimp only [lkTcInferRemFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_pi (mInf_s (by dsimp only [lkTcInferRemFns]; mlistS)) rfl (by decide))
      (hRecCal lean__tc_infer_app (mInf_s (by dsimp only [lkTcInferRemFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_infer_let (mInf_s (by dsimp only [lkTcInferRemFns]; mlistS))
        rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_infer] at hstep ⊢
    exact leanTcInferSpec_g
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, lp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_check] at hstep ⊢
    exact leanTcCheckSpec_g
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_infer, lkTcInferSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, lp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_check, lkTcCheckSpec] at hstep ⊢
    exact cWrapExpE_g (hExtOk rd nd)
      (hRank lean__tc_check (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_reduce_recursor] at hstep ⊢
    exact leanTcReduceRecursorSpec_g (hExtOk rd nd)
      (hRank lean__tc_quot_reduce_rec (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_inductive_reduce_rec (mRec_s (by dsimp only [lkTcRecursorRemFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_quot_reduce_rec] at hstep ⊢
    exact leanTcQuotReduceRecSpec_g (hExtOk rd nd)
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', iv, ty, np, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_mk_nullary_cnstr] at hstep ⊢
    exact leanTcMkNullaryCnstrSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_reduce_recursor,
      lkTcReduceRecursorSpec] at hstep ⊢
    exact cWrapExpOE_g (hExtOk rd nd)
      (hRank lean__tc_reduce_recursor (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq_args] at hstep ⊢
    exact leanTcIsDefEqArgsSpec_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq_proof_irrel] at hstep ⊢
    exact leanTcIsDefEqProofIrrelSpec_g (hExtOk rd nd)
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_is_prop (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq_offset] at hstep ⊢
    exact leanTcIsDefEqOffsetSpec_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq_unit_like] at hstep ⊢
    exact leanTcIsDefEqUnitLikeSpec_g (hExtOk rd nd)
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_is_unit_like (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_try_unfold_proj_app] at hstep ⊢
    exact leanTcTryUnfoldProjAppSpec_g (hExtOk rd nd)
      (hRank lk_tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv,
      lean__tc_try_string_lit_expansion_core] at hstep ⊢
    exact leanTcTryStrLitExpSpec_g (hExtOk rd nd)
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_quick_is_def_eq] at hstep ⊢
    exact leanTcQuickIsDefEqSpec_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq_binding (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq] at hstep ⊢
    exact leanTcIsDefEqSpec_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcCoreStepEnv, lk_tc_is_def_eq, lkTcIsDefEqSpec] at hstep ⊢
    exact cWrapExpB_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩

private theorem stackStep_inferRem {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ1 Γ2 : Env} {fn : Fn}
    (hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2)
    (hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name < sfTcStackRank fn.name →
      sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hseg : fn ∈ lkTcInferRemFns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hstep : lkTcInferRemStepEnv Γ1 fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    lkTcInferRemStepEnv Γ2 fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  dsimp only [lkTcInferRemFns] at hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcInferRemStepEnv, lean__tc_infer_lambda] at hstep ⊢
    exact leanTcInferLambdaSpec_g (hExtOk rd nd)
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_ensure_sort_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcInferRemStepEnv, lean__tc_infer_pi] at hstep ⊢
    exact leanTcInferPiSpec_g (hExtOk rd nd)
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_ensure_sort_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcInferRemStepEnv, lean__tc_infer_app] at hstep ⊢
    exact leanTcInferAppSpec_g (hExtOk rd nd)
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_ensure_pi_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcInferRemStepEnv, lean__tc_infer_let] at hstep ⊢
    exact leanTcInferLetSpec_g (hExtOk rd nd)
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_ensure_sort_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, io, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcInferRemStepEnv, lean__tc_infer_proj] at hstep ⊢
    exact leanTcInferProjSpec_g (hExtOk rd nd)
      (hRank lean__tc_infer_type_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide

private theorem stackStep_whnfRem {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ1 Γ2 : Env} {fn : Fn}
    (hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2)
    (hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name < sfTcStackRank fn.name →
      sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hRecCal : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name ≤ 11 → rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hNatCal : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name ≤ 3 → 0 < sfTcNatDepthRem nd →
      sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardCallOk tc rd maxRd (nd + 1#32) Γ1 Γ2 g.name g.as g.rs)
    (hseg : fn ∈ lkTcWhnfRemFns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hstep : lkTcWhnfRemStepEnv Γ1 fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    lkTcWhnfRemStepEnv Γ2 fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  dsimp only [lkTcWhnfRemFns] at hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases xs with ⟨rt, tc', c, sn, idx, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_reduce_proj_core] at hstep ⊢
    exact leanTcReduceProjCoreSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', c, sn, idx, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lk_tc_reduce_proj_core,
      lkTcReduceProjCoreSpec] at hstep ⊢
    exact cWrapExpOE_g (hExtOk rd nd)
      (hRank lean__tc_reduce_proj_core (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, cr, cp, cache, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_whnf_core_cached] at hstep ⊢
    exact leanTcWhnfCoreCachedSpec_g (hExtOk rd nd) (fun _ => hExtOk (rd + 1#64) nd)
      (hRecCal lean__tc_whnf_core_cached (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_whnf_fvar (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_reduce_proj (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lk_tc_reduce_recursor (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · rcases xs with ⟨rt, tc', op, e, cs, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_reduce_bin_nat_op] at hstep ⊢
    exact leanTcReduceBinNatOpSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_reduce_pow] at hstep ⊢
    exact leanTcReducePowSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_reduce_shiftLeft] at hstep ⊢
    exact leanTcReduceShiftLeftSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', op, e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_reduce_bin_nat_pred] at hstep ⊢
    exact leanTcReduceBinNatPredSpec_g (hExtOk rd nd)
      (hRank lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lean__tc_reduce_nat] at hstep ⊢
    exact leanTcReduceNatSpec_g (hExtOk rd nd) (fun _ _ => hExtOk rd (nd + 1#32))
      (hNatCal lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hNatCal lean__tc_reduce_bin_nat_op (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide))
      (hNatCal lean__tc_reduce_pow (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide))
      (hNatCal lean__tc_reduce_bin_nat_pred (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide))
      (hNatCal lean__tc_reduce_shiftLeft (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨tc', e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcWhnfRemStepEnv, lk_tc_reduce_nat,
      lkTcReduceNatSpec] at hstep ⊢
    exact cWrapExpOE_g (hExtOk rd nd)
      (hRank lean__tc_reduce_nat (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS)) rfl (by decide))
      hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩

private theorem stackStep_recRem {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ1 Γ2 : Env} {fn : Fn}
    (hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2)
    (hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name < sfTcStackRank fn.name →
      sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hseg : fn ∈ lkTcRecursorRemFns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hstep : lkTcRecursorRemStepEnv Γ1 fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    lkTcRecursorRemStepEnv Γ2 fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  dsimp only [lkTcRecursorRemFns] at hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases xs with ⟨rt, tc', iv, np, e, fl, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcRecursorRemStepEnv, lean__tc_to_cnstr_when_K] at hstep ⊢
    exact leanTcToCnstrWhenKSpec_g (hExtOk rd nd)
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_mk_nullary_cnstr (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', iv, eTy, e, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcRecursorRemStepEnv, lean__tc_expand_eta_struct] at hstep ⊢
    exact leanTcExpandEtaStructSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', iv, e, fl, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcRecursorRemStepEnv,
      lean__tc_to_cnstr_when_structure] at hstep ⊢
    exact leanTcToCnstrWhenStructureSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcRecursorRemStepEnv,
      lean__tc_inductive_reduce_rec] at hstep ⊢
    exact leanTcInductiveReduceRecSpec_g (hExtOk rd nd)
      (hRank lean__tc_to_cnstr_when_K (mRec_s (by dsimp only [lkTcRecursorRemFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_to_cnstr_when_structure (mRec_s (by dsimp only [lkTcRecursorRemFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_is_prop (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · rcases xs with ⟨tc', e, cr, cp, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg
    rcases harg with rfl; dsimp only [lkTcRecursorRemStepEnv, lk_tc_inductive_reduce_rec,
      lkTcInductiveReduceRecSpec] at hstep ⊢
    exact cWrapExpOE_g (hExtOk rd nd)
      (hRank lean__tc_inductive_reduce_rec (mRec_s (by dsimp only [lkTcRecursorRemFns]; mlistS))
        rfl (by decide)) hg hstep (fun _ => rfl) fun _ _ hg' hq => ⟨hg', hq⟩

private theorem stackStep_defEqExt {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ1 Γ2 : Env} {fn : Fn}
    (hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2)
    (hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name < sfTcStackRank fn.name →
      sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hRecCal : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
      sfTcStackRank g.name ≤ 11 → rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ1 Γ2 g.name g.as g.rs)
    (hseg : fn ∈ lkTcDefEqExtFns) (hreach : sfTcStackReach fn.name = true)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hg : sfTcGuardMem tc rd maxRd nd m) (harg : sfTcArgOk tc fn.name fn.as xs)
    (hstep : lkTcDefEqExtStepEnv Γ1 fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    lkTcDefEqExtStepEnv Γ2 fn.name fn.as fn.rs xs m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  dsimp only [lkTcDefEqExtFns] at hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_app] at hstep ⊢
    exact leanTcIsDefEqAppSpec_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl
    dsimp only [lkTcDefEqExtStepEnv, lean__tc_try_eta_expansion_core] at hstep ⊢
    exact leanTcTryEtaExpansionCoreSpec_g (hExtOk rd nd)
      (hRank lean__tc_eta_expand_iota_reduce_recursor
        (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_binding] at hstep ⊢
    exact leanTcIsDefEqBindingSpec_g (hExtOk rd nd)
      (hRank lean__tc_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl
    dsimp only [lkTcDefEqExtStepEnv, lean__tc_eta_expand_iota_reduce_recursor] at hstep ⊢
    exact leanTcEtaExpandIotaReduceRecSpec_g (hExtOk rd nd)
      (hRank lk_tc_infer (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lk_tc_inductive_reduce_rec (mRec_s (by dsimp only [lkTcRecursorRemFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcDefEqExtStepEnv, lean__tc_try_eta_struct_core] at hstep ⊢
    exact leanTcTryEtaStructCoreSpec_g (hExtOk rd nd) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', p0, p1, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl
    dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction_step] at hstep ⊢
    exact leanTcLazyDeltaReductionStepSpec_g (hExtOk rd nd)
      (hRank lean__tc_quick_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_try_unfold_proj_app (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_is_def_eq_args (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', a0, b0, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl
    dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction] at hstep ⊢
    exact leanTcLazyDeltaReductionSpec_g (hExtOk rd nd)
      (hRank lean__tc_lazy_delta_reduction_step (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_reduce_nat (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS)) rfl (by decide))
      (hRank lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_is_def_eq_offset (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', tc0, sc0, sn, idx, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl
    dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_proj_reduction] at hstep ⊢
    exact leanTcLazyDeltaProjReductionSpec_g (hExtOk rd nd)
      (hRank lean__tc_lazy_delta_reduction_step (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRank lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRank lk_tc_reduce_proj_core (mWhnf_s (by dsimp only [lkTcWhnfRemFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_unit_like] at hstep ⊢
    exact leanTcIsUnitLikeSpec_g (hExtOk rd nd)
      (hRank lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · rcases xs with ⟨rt, tc', t, s, ⟨⟩⟩; dsimp only [sfTcArgOk, sfTcIsLeanFn] at harg
    rcases harg with rfl; dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_core] at hstep ⊢
    exact leanTcIsDefEqCoreSpec_g (hExtOk rd nd) (fun _ => hExtOk (rd + 1#64) nd)
      (hRecCal lean__tc_quick_is_def_eq (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lk_tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRecCal lean__tc_is_def_eq_proof_irrel (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide))
      (hRecCal lk_tc_whnf_core (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRecCal lean__tc_lazy_delta_reduction (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_lazy_delta_proj_reduction (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_is_def_eq_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_is_def_eq_app (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_try_eta_expansion_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_try_eta_struct_core (mDeq_s (by dsimp only [lkTcDefEqExtFns]; mlistS))
        rfl (by decide))
      (hRecCal lean__tc_try_string_lit_expansion_core
        (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)) rfl (by decide))
      (hRecCal lean__tc_is_def_eq_unit_like (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
        rfl (by decide)) hg hstep fun _ _ hg' hq => ⟨hg', hq⟩
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide
  · exfalso; revert hreach; decide

public section

/-- **Master Stack-Only Re-Indexing Theorem (`lkTcFullRecEnv_stack_le_semAt`):**
outer strong induction on **ARBITRARY** dynamic derivation depth `N : Nat`, lifting every reachable
function `fn ∈ lkTcFullRecMod.fns` (`64` functions, including all `7` `lk_tc_*` entries) from
`lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N` (under `sfTcStackExt`: `sfTcGuardMem` framing,
`.mdata` bound `M`, vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`, plus
runtime `maxRd.toNat - rd.toNat` and `sfTcNatDepthRem nd`) into
`semAt Γ₀ (B_ext + kStackBudget ... * stepCost)` with **ZERO dependence on `N` or `fl` in the
`SfL2BudgetApi` stack budget**! -/
theorem lkTcFullRecEnv_stack_le_semAt
    {semL2 : Env → Env} {extSigs : List SigEntry} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
    {Γ₀ Γext : Env} {B_ext M : Nat} {tc : BitVec 64} {mdOf : BitVec 64 → Nat}
    (hFloor : minFloor ≤ B_ext) (hmd : ∀ e, mdOf e ≤ M)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      Γext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt Γ₀ B_ext ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False)) :
    ∀ (N : Nat) (fn : Fn), fn ∈ lkTcFullRecMod.fns → sfTcStackReach fn.name = true →
      ∀ (rd maxRd : BitVec 64) (nd : BitVec 32) (xs : Tup Val fn.as) (m : Mem 64)
        (Q : Post fn.rs),
        sfTcGuardMem tc rd maxRd nd m → sfTcArgOk tc fn.name fn.as xs →
        B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
          (sfTcStackRank fn.name) (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost ≤ maxB →
        lkTcFullRecEnv (sfTcStackExt tc M mdOf Γext) N fn.name fn.as fn.rs xs m Q
          (fun _ _ _ _ => False) →
        semAt Γ₀ (B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
          (sfTcStackRank fn.name) (sfTcFnArgMd mdOf fn.name fn.as xs) * stepCost)
          fn.name fn.as fn.rs xs m
          (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ Q r m') (fun _ _ _ _ => False) := by
  intro N; induction N using Nat.strongRecOn with | ind N ih =>
    intro fn hfn hreach rd maxRd nd xs m Q hg harg hB hrec
    cases N with
    | zero => exact hrec.elim
    | succ j =>
      let K := kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
        (sfTcStackRank fn.name) (sfTcFnArgMd mdOf fn.name fn.as xs)
      have hB' : B_ext + K * stepCost ≤ maxB := hB
      have hKpos : 0 < K := kStackBudget_pos _ _ _ _ _
      have hSc : stepCost ≤ B_ext + K * stepCost := by
        have := Nat.mul_le_mul_right stepCost hKpos; omega
      have hSub : B_ext + K * stepCost - stepCost = B_ext + (K - 1) * stepCost := by
        have h1 : K * stepCost = (K - 1) * stepCost + stepCost := by
          have hEq : K = (K - 1) + 1 := by omega
          exact (congrArg (· * stepCost) hEq).trans (Nat.succ_mul _ _)
        omega
      refine api.step (lkTcFullRecMod_fns_sub_l2 fn hfn) (by omega) hSc hB' ?_
      rw [hSub]
      let Γ2 := semAt Γ₀ (B_ext + (K - 1) * stepCost)
      let Γ1 := lkTcFullStepPrev (sfTcStackExt tc M mdOf Γext) j
      refine lkTcFullRecMod_step_wp Γ2 Γ2 (fun _ _ _ _ _ _ _ h => h) fn hfn xs m _ _ ?_
      have hExtOk : ∀ rd' nd', sfGuardExtOk tc rd' maxRd nd' M mdOf Γ1 Γ2 := fun rd' nd' =>
        sfGuardExtOk_of_stackExt hmd fun ex hex ys m0 P0 he =>
          api.hbmono Γ₀ B_ext (B_ext + (K - 1) * stepCost) (Nat.le_add_right _ _)
            _ _ _ ys m0 P0 _ (hExt ex hex ys m0 P0 he)
      have hCal : ∀ (g : Fn) (hgM : g ∈ lkTcFullRecMod.fns) (hgr : sfTcStackReach g.name = true)
          (rd' : BitVec 64) (nd' : BitVec 32),
          (∀ ys, kStackBudget M (maxRd.toNat - rd'.toNat) (sfTcNatDepthRem nd')
            (sfTcStackRank g.name) (sfTcFnArgMd mdOf g.name g.as ys) ≤ K - 1) →
          sfGuardCallOk tc rd' maxRd nd' Γ1 Γ2 g.name g.as g.rs := by
        intro g hgM hgr rd' nd' hKlt ys m0 P0 harg' hg' hprev
        rcases hprev with ⟨_, hbelow⟩ | ⟨hsig, _⟩
        · obtain ⟨i, hiLt, hiRec⟩ := (lkTcFullRecBelow_iff _ (j + 1) _ _ _ _ _ _ _).mp hbelow
          have hKg := hKlt ys
          have hMul1 := Nat.mul_le_mul_right stepCost hKg
          have hMul2 := Nat.mul_le_mul_right stepCost (Nat.sub_le K 1)
          have hBg : B_ext + kStackBudget M (maxRd.toNat - rd'.toNat) (sfTcNatDepthRem nd')
              (sfTcStackRank g.name) (sfTcFnArgMd mdOf g.name g.as ys) * stepCost ≤ maxB := by omega
          refine ⟨fun r m' => sfTcGuardMem tc rd' maxRd nd' m' ∧ P0 r m',
            api.hbmono Γ₀ _ _ (by omega) _ _ _ ys m0 _ _
              (ih i hiLt g hgM hgr rd' maxRd nd' ys m0 P0 hg' harg' hBg hiRec),
            fun _ _ h => h⟩
        · obtain ⟨ex, hex, hE⟩ := List.mem_map.mp hsig
          have hnm : ex.name = g.name := congrArg Prod.fst hE
          exact (lkTcFullRecExterns_no_internal ex hex (hnm ▸ List.mem_map_of_mem hgM)).elim
      have hRank : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
          sfTcStackRank g.name < sfTcStackRank fn.name →
          sfGuardCallOk tc rd maxRd nd Γ1 Γ2 g.name g.as g.rs := fun g hgM hgr hrk =>
        hCal g hgM hgr rd nd fun ys =>
          Nat.le_sub_one_of_lt (kStackBudget_rank_lt hrk (sfTcFnArgMd_le hmd _ _ ys))
      have hRecCal : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
          sfTcStackRank g.name ≤ 11 → rd.toNat < maxRd.toNat →
          sfGuardCallOk tc (rd + 1#64) maxRd nd Γ1 Γ2 g.name g.as g.rs := fun g hgM hgr hrk hlt =>
        hCal g hgM hgr (rd + 1#64) nd fun ys => by
          have h1 : (rd + 1#64).toNat = rd.toNat + 1 := by
            have := maxRd.isLt; rw [BitVec.toNat_add]; simp; omega
          have hdec : maxRd.toNat - (rd + 1#64).toNat < maxRd.toNat - rd.toNat := by omega
          exact Nat.le_sub_one_of_lt (kStackBudget_rec_lt hdec hrk (sfTcFnArgMd_le hmd _ _ ys))
      have hNatCal : ∀ (g : Fn), g ∈ lkTcFullRecMod.fns → sfTcStackReach g.name = true →
          sfTcStackRank g.name ≤ 3 → 0 < sfTcNatDepthRem nd →
          sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
          sfGuardCallOk tc rd maxRd (nd + 1#32) Γ1 Γ2 g.name g.as g.rs :=
        fun g hgM hgr hrk hpos hdec => hCal g hgM hgr rd (nd + 1#32) fun ys => by
          have hlt : sfTcNatDepthRem (nd + 1#32) < sfTcNatDepthRem nd := by omega
          exact Nat.le_sub_one_of_lt (kStackBudget_nat_lt hlt hrk (sfTcFnArgMd_le hmd _ _ ys))
      dsimp only [lkTcFullRecMod, lkTcFullRecFns] at hfn
      simp only [List.mem_append] at hfn
      rcases hfn with (((hseg | hseg) | hseg) | hseg) | hseg
      · have hstep := (lkTcFullStepEnv_core hseg).mp hrec
        refine (lkTcFullStepEnv_core hseg).mpr ?_
        have hSplit : fn ∈ [lean__tc_ensure_sort_core, lean__tc_ensure_pi_core,
          lean__tc_ensure_sort,
            lean__tc_ensure_pi, lean__tc_ensure_type, lean__tc_is_prop, lean__tc_whnf_fvar,
            lean__tc_reduce_proj, lean__tc_whnf_core, lean__tc_whnf, lk_tc_ensure_sort_core,
            lk_tc_ensure_pi_core, lk_tc_ensure_sort, lk_tc_ensure_pi, lk_tc_ensure_type,
            lk_tc_is_prop, lk_tc_whnf_fvar, lk_tc_reduce_proj, lk_tc_whnf_core, lk_tc_whnf] ∨
          fn ∈ [lean__tc_infer_fvar, lean__tc_infer_lit, lean__tc_infer_constant,
            lean__tc_infer_type_core, lean__tc_infer, lean__tc_check, lk_tc_infer_fvar,
            lk_tc_infer_lit, lk_tc_infer_constant, lk_tc_infer_type_core, lk_tc_infer, lk_tc_check,
            lean__tc_reduce_recursor, lean__tc_quot_reduce_rec, lean__tc_mk_nullary_cnstr,
            lk_tc_reduce_recursor, lk_tc_quot_reduce_rec, lk_tc_mk_nullary_cnstr,
            lean__tc_is_def_eq_args, lean__tc_is_def_eq_proof_irrel, lean__tc_is_def_eq_offset,
            lean__tc_is_def_eq_unit_like, lean__tc_try_unfold_proj_app,
            lean__tc_try_string_lit_expansion_core, lean__tc_quick_is_def_eq, lean__tc_is_def_eq,
            lk_tc_is_def_eq_args, lk_tc_is_def_eq_proof_irrel, lk_tc_is_def_eq_offset,
            lk_tc_is_def_eq_unit_like, lk_tc_try_unfold_proj_app,
            lk_tc_try_string_lit_expansion_core, lk_tc_quick_is_def_eq, lk_tc_is_def_eq] := by
          rw [← List.mem_append]; exact hseg
        rcases hSplit with hW | hR
        · refine stackStep_core_whnf hExtOk hRank (fun rt e inner hEq hxs hltMd m0 P0 hg0 hprev =>
          ?_)
            hW hreach hg harg hstep
          rcases hprev with ⟨_, hbelow⟩ | ⟨hsig, _⟩
          · obtain ⟨i, hiLt, hiRec⟩ := (lkTcFullRecBelow_iff _ (j + 1) _ _ _ _ _ _ _).mp hbelow
            have hMdLt : kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank lean__tc_whnf.name)
                (sfTcFnArgMd mdOf lean__tc_whnf.name lean__tc_whnf.as (rt, tc, inner, ())) ≤
                K - 1 := by
              have hmd1 : sfTcFnArgMd mdOf lean__tc_whnf.name lean__tc_whnf.as (rt, tc, inner, ()) =
                  mdOf inner := rfl
              have hKeq : K = kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                  (sfTcStackRank lean__tc_whnf.name) (mdOf e) := by
                dsimp only [K]; rw [hxs, hEq]
              rw [hmd1, hKeq]
              exact Nat.le_sub_one_of_lt (kStackBudget_md_lt hltMd)
            have hMul1 := Nat.mul_le_mul_right stepCost hMdLt
            have hMul2 := Nat.mul_le_mul_right stepCost (Nat.sub_le K 1)
            have hBg : B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank lean__tc_whnf.name)
                (sfTcFnArgMd mdOf lean__tc_whnf.name lean__tc_whnf.as (rt, tc, inner, ())) *
                  stepCost ≤ maxB := by omega
            have hRes := api.hbmono Γ₀
              (B_ext + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank lean__tc_whnf.name)
                (sfTcFnArgMd mdOf lean__tc_whnf.name lean__tc_whnf.as (rt, tc, inner, ())) *
                  stepCost)
              (B_ext + (K - 1) * stepCost) (by omega)
              lean__tc_whnf.name lean__tc_whnf.as lean__tc_whnf.rs (rt, tc, inner, ()) m0
              (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ P0 r m') (fun _ _ _ _ => False)
              (ih i hiLt lean__tc_whnf (mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS))
                rfl rd maxRd nd (rt, tc, inner, ()) m0 P0 hg0 rfl hBg hiRec)
            exact ⟨fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ P0 r m', hRes, fun _ _ h => h⟩
          · obtain ⟨ex, hex, hE⟩ := List.mem_map.mp hsig
            have hnm : ex.name = "lean__tc_whnf" := congrArg Prod.fst hE
            have hmw : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
              mCore_s (by dsimp only [lkTcCoreRecFns]; mlistS)
            exact (lkTcFullRecExterns_no_internal ex hex
              (hnm ▸ List.mem_map_of_mem (f := Fn.name) hmw)).elim
        · exact stackStep_core_rest hExtOk hRank hRecCal hR hreach hg harg hstep
      · exact (lkTcFullStepEnv_inferRem hseg).mpr
          (stackStep_inferRem hExtOk hRank hseg hreach hg harg
            ((lkTcFullStepEnv_inferRem hseg).mp hrec))
      · exact (lkTcFullStepEnv_whnfRem hseg).mpr
          (stackStep_whnfRem hExtOk hRank hRecCal hNatCal hseg hreach hg harg
            ((lkTcFullStepEnv_whnfRem hseg).mp hrec))
      · exact (lkTcFullStepEnv_recRem hseg).mpr
          (stackStep_recRem hExtOk hRank hseg hreach hg harg
            ((lkTcFullStepEnv_recRem hseg).mp hrec))
      · exact (lkTcFullStepEnv_defEqExt hseg).mpr
          (stackStep_defEqExt hExtOk hRank hRecCal hseg hreach hg harg
            ((lkTcFullStepEnv_defEqExt hseg).mp hrec))

end

#assert_std3 sfTcStackReach
#assert_std3 sfTcFnArgMd
#assert_std3 sfTcFnArgMd_le
#assert_std3 lkTcFullRecEnv_stack_le_semAt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundLift
