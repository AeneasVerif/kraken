/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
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
# Wave-E6 Nested Inner-7 Run: Non-Nested Fast-Path Walkers & `3/3` `SfNestedInner7` Assembly
(`SingleFile/UnivIndNestedInner7Run`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
standalone compiled non-nested/err-nz sub-walkers for Field 3 and `3/3` assembly of `MR 99`'s
`SfNestedInner7` from `SfNestedInner7TailBundle`:

1. **Exact Prefix Unwrap/Enter Lemmas on `lkIndNestedPreK 11..8`**:
   - `"lean__elim_nested_inductive_fn__get_params"`, `"replace_all_nested"`, `"replace_if_nested"`,
     and `"is_nested_inductive_app"`.
2. **Standalone Compiled Non-Nested Fast-Path & Error-Nonzero Sub-Walkers**:
   - `lkIsNestedInductiveAppSpec_nonNested_false`: walks real compiled `lkIsNestedInductiveAppSpec`,
     showing that whenever parameter-scan `mFindNestedInArg` never hits (`fnd = 0 ∨ fnd = 2`,
     intended for Phase-1 non-nested inductives `lkInductPhase1NonNested tys = true`), `hasI =
     false` on every exit and `okI = false → errI ≠ 0#32`.
   - `lkReplaceIfNestedSpec_nonNested`: walks real compiled `lkReplaceIfNestedSpec` on
     `lkIndNestedPreK 8`, proving the auxiliary nested-inductive creation branch (`st + 184`) is
     dead code when `is_nested_inductive_app` never returns `hasI = true`.
   - `lkNestedGetParamsSpec_err_nz`: proves `okG = false → errG ≠ 0#32` unconditionally across ALL
     exits of real compiled `lkNestedGetParamsSpec`.
3. **`3/3` `SfNestedInner7` Assembly (`sfNestedInner7_compiled`,
   `lkIndPhase1NestedWrapFaithful_compiled_inner7`)**:
   - Field 1 walks `lk_expr_check_structural` (`lkIndPre8_struct_pres`) and
     `lk_ind_check_no_nested_aux` (`lkIndPre8_noNested_pres`) and unwraps/enters
     `lean__check_uniform_ind_occs` (`lkIndPre8_unwrap/enter_checkUnif`), retaining `struct_ext`,
     `noNest_base`, and `checkUnif_pres` in `SfNestedInner7TailBundle`.
   - Field 2 walks `lk_nested_state_new` through clean `320`-B initialization
     (`lkNestedStateNewSpec_walk_clean320`), retaining `stateNew_postPfx`.
   - Field 3 provides the standalone non-nested/err-nz sub-walkers above while passing
     `elim_run_body` through `SfNestedInner7TailBundle` (composed with `MR 99`'s
     `lkIndPhase1NestedWrapFaithful_compiled`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
  (lkNestedStateNewLoop lkNestedGetParamsSpec lkNestedGetParamsLoop
   lkIsNestedInductiveAppSpec lkIsNestedAppLoop lkReplaceIfNestedSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
  (lkReplaceAllNestedSpec lkNestedRunSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7State
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7New
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedInner7Run leaked arch imports: {arch.toList}"

private theorem list_not_mem_r {fs : List Fn} {nm : Sym}
    (h : (fs.any fun f => f.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at h; cases h

public section

/-! ## 1. Public Return Aliases & Exact Unwrap/Enter Lemmas on `lkIndNestedPreK 11..8` -/

abbrev tyExpE : List Ty := [.bool, i64, i32]
abbrev tyExpOE : List Ty := [.bool, .bool, i64, i32]

/-- Unwrap `"lean__elim_nested_inductive_fn__get_params"` in `lkIndNestedPreK 11 Γext Ψ ro` to
`lkNestedGetParamsSpec (lkIndNestedPreK 10 Γext Ψ ro)`. -/
theorem lkIndNestedPre11_unwrap_getParams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty5} {m : Mem 64} {Q : Post tyExpE}
    (h : lkIndNestedPreK 11 Γext Ψ ro "lean__elim_nested_inductive_fn__get_params" ty5 tyExpE
      xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpE,
      lkNestedGetParamsSpec (lkIndNestedPreK 10 Γext Ψ ro) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 11 =
      (lkIndNestedAllSteps (Ψ ro)).take 10 ++
      ⟨lean__elim_nested_inductive_fn__get_params, lkNestedGetParamsSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 11).drop 11 := rfl
  dsimp only [lkIndNestedPreK] at h; rw [hsp] at h
  exact envFold_extract_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Enter `"lean__elim_nested_inductive_fn__get_params"` in `lkIndNestedPreK 11 Γext Ψ ro` from
`lkNestedGetParamsSpec (lkIndNestedPreK 10 Γext Ψ ro)`. -/
theorem lkIndNestedPre11_enter_getParams {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty5} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkNestedGetParamsSpec (lkIndNestedPreK 10 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 11 Γext Ψ ro "lean__elim_nested_inductive_fn__get_params" ty5 tyExpE
      xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 11 =
      (lkIndNestedAllSteps (Ψ ro)).take 10 ++
      ⟨lean__elim_nested_inductive_fn__get_params, lkNestedGetParamsSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 11).drop 11 := rfl
  dsimp only [lkIndNestedPreK]; rw [hsp]
  exact envFold_enter_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Unwrap `"lean__elim_nested_inductive_fn__replace_all_nested"` in `lkIndNestedPreK 11 Γext Ψ ro`
to `lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro)`. -/
theorem lkIndNestedPre11_unwrap_replaceAll {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty5} {m : Mem 64} {Q : Post tyExpE}
    (h : lkIndNestedPreK 11 Γext Ψ ro "lean__elim_nested_inductive_fn__replace_all_nested"
      ty5 tyExpE xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpE,
      lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 11 =
      (lkIndNestedAllSteps (Ψ ro)).take 9 ++
      ⟨lean__elim_nested_inductive_fn__replace_all_nested, lkReplaceAllNestedSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 11).drop 10 := rfl
  dsimp only [lkIndNestedPreK] at h; rw [hsp] at h
  exact envFold_extract_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Enter `"lean__elim_nested_inductive_fn__replace_all_nested"` in `lkIndNestedPreK 11 Γext Ψ ro`
from `lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro)`. -/
theorem lkIndNestedPre11_enter_replaceAll {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty5} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkReplaceAllNestedSpec (lkIndNestedPreK 9 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 11 Γext Ψ ro "lean__elim_nested_inductive_fn__replace_all_nested"
      ty5 tyExpE xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 11 =
      (lkIndNestedAllSteps (Ψ ro)).take 9 ++
      ⟨lean__elim_nested_inductive_fn__replace_all_nested, lkReplaceAllNestedSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 11).drop 10 := rfl
  dsimp only [lkIndNestedPreK]; rw [hsp]
  exact envFold_enter_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Unwrap `"lean__elim_nested_inductive_fn__replace_if_nested"` in `lkIndNestedPreK 9 Γext Ψ ro`
to `lkReplaceIfNestedSpec (lkIndNestedPreK 8 Γext Ψ ro)`. -/
theorem lkIndNestedPre9_unwrap_replaceIf {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty5} {m : Mem 64} {Q : Post tyExpOE}
    (h : lkIndNestedPreK 9 Γext Ψ ro "lean__elim_nested_inductive_fn__replace_if_nested"
      ty5 tyExpOE xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpOE,
      lkReplaceIfNestedSpec (lkIndNestedPreK 8 Γext Ψ ro) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 9 =
      (lkIndNestedAllSteps (Ψ ro)).take 8 ++
      ⟨lean__elim_nested_inductive_fn__replace_if_nested, lkReplaceIfNestedSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 9).drop 9 := rfl
  dsimp only [lkIndNestedPreK] at h; rw [hsp] at h
  exact envFold_extract_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Enter `"lean__elim_nested_inductive_fn__replace_if_nested"` in `lkIndNestedPreK 9 Γext Ψ ro`
from `lkReplaceIfNestedSpec (lkIndNestedPreK 8 Γext Ψ ro)`. -/
theorem lkIndNestedPre9_enter_replaceIf {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty5} {m : Mem 64} {Q : Post tyExpOE} {X : XPost}
    (h : lkReplaceIfNestedSpec (lkIndNestedPreK 8 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 9 Γext Ψ ro "lean__elim_nested_inductive_fn__replace_if_nested"
      ty5 tyExpOE xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 9 =
      (lkIndNestedAllSteps (Ψ ro)).take 8 ++
      ⟨lean__elim_nested_inductive_fn__replace_if_nested, lkReplaceIfNestedSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 9).drop 9 := rfl
  dsimp only [lkIndNestedPreK]; rw [hsp]
  exact envFold_enter_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Unwrap `"lean__elim_nested_inductive_fn__is_nested_inductive_app"` in
`lkIndNestedPreK 8 Γext Ψ ro` to `lkIsNestedInductiveAppSpec (lkIndNestedPreK 6 Γext Ψ ro)`. -/
theorem lkIndNestedPre8_unwrap_isNestedApp {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty3} {m : Mem 64} {Q : Post tyExpOE}
    (h : lkIndNestedPreK 8 Γext Ψ ro "lean__elim_nested_inductive_fn__is_nested_inductive_app"
      ty3 tyExpOE xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post tyExpOE,
      lkIsNestedInductiveAppSpec (lkIndNestedPreK 6 Γext Ψ ro) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 8 =
      (lkIndNestedAllSteps (Ψ ro)).take 6 ++
      ⟨lean__elim_nested_inductive_fn__is_nested_inductive_app, lkIsNestedInductiveAppSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 8).drop 7 := rfl
  dsimp only [lkIndNestedPreK] at h; rw [hsp] at h
  exact envFold_extract_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-- Enter `"lean__elim_nested_inductive_fn__is_nested_inductive_app"` in
`lkIndNestedPreK 8 Γext Ψ ro` from `lkIsNestedInductiveAppSpec (lkIndNestedPreK 6 Γext Ψ ro)`. -/
theorem lkIndNestedPre8_enter_isNestedApp {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs : Tup Val ty3} {m : Mem 64} {Q : Post tyExpOE} {X : XPost}
    (h : lkIsNestedInductiveAppSpec (lkIndNestedPreK 6 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPreK 8 Γext Ψ ro "lean__elim_nested_inductive_fn__is_nested_inductive_app"
      ty3 tyExpOE xs m Q X := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 8 =
      (lkIndNestedAllSteps (Ψ ro)).take 6 ++
      ⟨lean__elim_nested_inductive_fn__is_nested_inductive_app, lkIsNestedInductiveAppSpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 8).drop 7 := rfl
  dsimp only [lkIndNestedPreK]; rw [hsp]
  exact envFold_enter_n_i7 (by
    rw [lkIndNestedAllSteps_drop_take_names_i7]; exact list_not_mem_r (by t_kernel_rfl)) h

/-! ## 2. Direct Compiled Non-Nested Fast-Path & Error-Nonzero Walkers -/

/-- **Direct Compiled `lkIsNestedInductiveAppSpec` Non-Nested Fast-Path Theorem**:
walks ALL of real compiled `lkIsNestedInductiveAppSpec Γc`: whenever every parameter-scan search
`mFindNestedInArg` on `args[0..iNparams-1]` returns either `0#64` (not found, intended for
`lkInductPhase1NonNested tys = true`) or `2#64` (OOM), `is_nested_inductive_app` NEVER returns
`hasI = true` (only `(true, false, 0#64, 0#32)` or `(false, false, 0#64, 1#32)`)! -/
theorem lkIsNestedInductiveAppSpec_nonNested_false {Γc : Env} {rt st e : BitVec 64}
    {m : Mem 64} {Q : Post tyExpOE}
    (hNoHit : ∀ {arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg Γc rt st arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg Γc rt st arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx)
    (hSpec : lkIsNestedInductiveAppSpec Γc (rt, st, e, ()) m Q (fun _ _ _ _ => False)) :
    lkIsNestedInductiveAppSpec Γc (rt, st, e, ()) m
      (fun (okI, hasI, ival, errI, ()) m' =>
        Q (okI, hasI, ival, errI, ()) m' ∧ hasI = false ∧ (okI = false → errI ≠ 0#32))
      (fun _ _ _ _ => False) := by
  have hLoop : ∀ {ival iNp args : BitVec 64} {fuel : Nat} {i : BitVec 64} {lb32 : BitVec 32}
      {mx : Mem 64},
      lkIsNestedAppLoop Γc rt st ival iNp args Q fuel 0#32 lb32 i mx →
      lkIsNestedAppLoop Γc rt st ival iNp args
        (fun (okI, hasI, iv, errI, ()) m' =>
          Q (okI, hasI, iv, errI, ()) m' ∧ hasI = false ∧ (okI = false → errI ≠ 0#32))
        fuel 0#32 lb32 i mx := by
    intro ival iNp args fuel
    induction fuel with
    | zero =>
      intro i lb32 mx hL
      dsimp only [lkIsNestedAppLoop] at hL ⊢
      rcases hL with ⟨hF, hBr⟩; refine ⟨hF, ?_⟩
      rw [ite_eq_left rfl] at hBr ⊢
      rcases hBr with ⟨Q0, hc, hQ0⟩
      exact ⟨Q0, hc, fun () m' hq => ⟨hQ0 () m' hq, rfl, fun hf => absurd hf (by decide)⟩⟩
    | succ n' ih =>
      intro i lb32 mx hL
      dsimp only [lkIsNestedAppLoop] at hL ⊢
      rcases hL with ⟨hT, aData, R1, hm1, arg, R2, hm2, Qhlb, hchl, hQhlb⟩
      refine ⟨hT, aData, R1, hm1, arg, R2, hm2, Qhlb, hchl, fun ⟨hlb, ⟨⟩⟩ m0 hq => ?_⟩
      have hFnd := hNoHit (hQhlb (hlb, ()) m0 hq)
      have hMapFnd : ∀ {K1 K2 : BitVec 64 → Mem 64 → Prop} {my : Mem 64},
          Env.InductiveNestedWp2.mFindNestedInArg Γc rt st arg K1 my →
          (∀ f mz, K1 f mz → K2 f mz) →
          Env.InductiveNestedWp2.mFindNestedInArg Γc rt st arg K2 my := by
        intro K1 K2 my hf hi
        have hLoopM : ∀ {ps : BitVec 64} {fl : Nat} {cap stk top : BitVec 64} {mz : Mem 64},
            Env.InductiveNestedWp2.mFindNestedLoop Γc rt st ps K1 fl cap stk top mz →
            Env.InductiveNestedWp2.mFindNestedLoop Γc rt st ps K2 fl cap stk top mz := by
          intro ps fl; induction fl with
          | zero =>
            intro cap stk top mz hl; dsimp only [Env.InductiveNestedWp2.mFindNestedLoop] at hl ⊢
            by_cases ht : top = 0#64
            · rw [ite_eq_left ht] at hl ⊢
              rcases hl with ⟨Qa, ha, hQa⟩; refine ⟨Qa, ha, fun () m1 h1 => ?_⟩
              rcases hQa () m1 h1 with ⟨Qb, hb, hQb⟩; refine ⟨Qb, hb, fun () m2 h2 => ?_⟩
              rcases hQb () m2 h2 with ⟨Qc, hc, hQc⟩
              exact ⟨Qc, hc, fun () m3 h3 => hi _ _ (hQc () m3 h3)⟩
            · rw [ite_eq_right ht] at hl ⊢; exact hl
          | succ f' ihf =>
            intro cap stk top mz hl; dsimp only [Env.InductiveNestedWp2.mFindNestedLoop] at hl ⊢
            by_cases ht : top = 0#64
            · rw [ite_eq_left ht] at hl ⊢
              rcases hl with ⟨Qa, ha, hQa⟩; refine ⟨Qa, ha, fun () m1 h1 => ?_⟩
              rcases hQa () m1 h1 with ⟨Qb, hb, hQb⟩; refine ⟨Qb, hb, fun () m2 h2 => ?_⟩
              rcases hQb () m2 h2 with ⟨Qc, hc, hQc⟩
              exact ⟨Qc, hc, fun () m3 h3 => hi _ _ (hQc () m3 h3)⟩
            · rw [ite_eq_right ht] at hl ⊢
              rcases hl with ⟨c0, Rc0, hmc0, o0, Ro0, hmo0, Qt, ht', hQt⟩
              refine ⟨c0, Rc0, hmc0, o0, Ro0, hmo0, Qt, ht', fun ⟨tag, ⟨⟩⟩ m1 h1 => ?_⟩
              have hbr := hQt (tag, ()) m1 h1; dsimp only at hbr ⊢
              have hEx : ∀ {s fnd : BitVec 64} {oom : BitVec 32} {mw : Mem 64},
                  Env.InductiveNestedWp2.cFree Γc rt s
                    (Env.InductiveNestedWp2.cCall0 Γc "lk_pset_destroy" ty2 (rt, ps, ())
                      (Env.InductiveNestedWp2.cFree Γc rt ps
                        (K1 (if oom ≠ 0#32 then 2#64 else fnd)))) mw →
                  Env.InductiveNestedWp2.cFree Γc rt s
                    (Env.InductiveNestedWp2.cCall0 Γc "lk_pset_destroy" ty2 (rt, ps, ())
                      (Env.InductiveNestedWp2.cFree Γc rt ps
                        (K2 (if oom ≠ 0#32 then 2#64 else fnd)))) mw := by
                intro s fnd oom mw hex
                rcases hex with ⟨Qa, ha, hQa⟩; refine ⟨Qa, ha, fun () m1 h1 => ?_⟩
                rcases hQa () m1 h1 with ⟨Qb, hb, hQb⟩; refine ⟨Qb, hb, fun () m2 h2 => ?_⟩
                rcases hQb () m2 h2 with ⟨Qc, hc, hQc⟩
                exact ⟨Qc, hc, fun () m3 h3 => hi _ _ (hQc () m3 h3)⟩
              have hPredM : ∀ {P1 P2 : Bool → Mem 64 → Prop} {mw : Mem 64},
                  Env.InductiveNestedWp2.mIsNestedPred Γc st c0 P1 mw →
                  (∀ b m', P1 b m' → P2 b m') →
                  Env.InductiveNestedWp2.mIsNestedPred Γc st c0 P2 mw := by
                intro P1 P2 mw hp hpi; dsimp only [Env.InductiveNestedWp2.mIsNestedPred] at hp ⊢
                rcases hp with ⟨Qt', hct, hQt'⟩; refine ⟨Qt', hct, fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_⟩
                have h2' := hQt' (tg, ()) m2 h2; dsimp only at h2' ⊢
                by_cases htg : tg ≠ 4#32
                · rw [ite_eq_left htg] at h2' ⊢; exact hpi _ _ h2'
                · rw [ite_eq_right htg] at h2' ⊢
                  rcases h2' with ⟨Qg, hcg, hQg⟩; refine ⟨Qg, hcg, fun ⟨nm, ⟨⟩⟩ m3 h3 => ?_⟩
                  obtain ⟨flp, hlp⟩ := hQg (nm, ()) m3 h3
                  refine ⟨flp, ?_⟩
                  have hlpM : ∀ {fl0 : Nat} {idx0 : BitVec 64} {m0' : Mem 64},
                      Env.InductiveNestedWp2.mIsNestedPredLoop Γc st nm P1 fl0 idx0 m0' →
                      Env.InductiveNestedWp2.mIsNestedPredLoop Γc st nm P2 fl0 idx0 m0' := by
                    intro fl0; induction fl0 with
                    | zero =>
                      intro idx0 m0' ⟨nsz, Rn, hmn, hf, hp0⟩; exact ⟨nsz, Rn, hmn, hf, hpi _ _ hp0⟩
                    | succ f0 ihp =>
                      intro idx0 m0' ⟨nsz, Rn, hmn, ht0, pl, Rpl, hmpl, d0, Rd, hmd, it0, Rit,
                        hmit, Qn, hcn, hQn⟩
                      refine ⟨nsz, Rn, hmn, ht0, pl, Rpl, hmpl, d0, Rd, hmd, it0, Rit, hmit,
                        Qn, hcn, fun ⟨inm, ⟨⟩⟩ m4 h4 => ?_⟩
                      rcases hQn (inm, ()) m4 h4 with ⟨Qe, hce, hQe⟩
                      refine ⟨Qe, hce, fun ⟨eq, ⟨⟩⟩ m5 h5 => ?_⟩
                      have h5' := hQe (eq, ()) m5 h5; dsimp only at h5' ⊢
                      by_cases heq : eq ≠ 0#32
                      · rw [ite_eq_left heq] at h5' ⊢; exact hpi _ _ h5'
                      · rw [ite_eq_right heq] at h5' ⊢; exact ihp h5'
                  exact hlpM hlp
              by_cases hLf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
              · rw [ite_eq_left hLf] at hbr ⊢
                refine hPredM hbr fun hit m2 h2 => ?_
                by_cases hh : hit = true
                · rw [ite_eq_left hh] at h2 ⊢; exact hEx h2
                · rw [ite_eq_right hh] at h2 ⊢; exact ihf h2
              · rw [ite_eq_right hLf] at hbr ⊢
                have hAcM : ∀ {mw : Mem 64},
                    Env.InductiveNestedWp2.mFindAfterCache Γc rt st c0 o0 tag cap stk (top - 1#64)
                      (fun s fnd oom m' => Env.InductiveNestedWp2.cFree Γc rt s
                        (Env.InductiveNestedWp2.cCall0 Γc "lk_pset_destroy" ty2 (rt, ps, ())
                          (Env.InductiveNestedWp2.cFree Γc rt ps
                            (K1 (if oom ≠ 0#32 then 2#64 else fnd)))) m')
                      (Env.InductiveNestedWp2.mFindNestedLoop Γc rt st ps K1 f') mw →
                    Env.InductiveNestedWp2.mFindAfterCache Γc rt st c0 o0 tag cap stk (top - 1#64)
                      (fun s fnd oom m' => Env.InductiveNestedWp2.cFree Γc rt s
                        (Env.InductiveNestedWp2.cCall0 Γc "lk_pset_destroy" ty2 (rt, ps, ())
                          (Env.InductiveNestedWp2.cFree Γc rt ps
                            (K2 (if oom ≠ 0#32 then 2#64 else fnd)))) m')
                      (Env.InductiveNestedWp2.mFindNestedLoop Γc rt st ps K2 f') mw := by
                  intro mw ha; dsimp only [Env.InductiveNestedWp2.mFindAfterCache] at ha ⊢
                  refine hPredM ha fun hit m2 h2 => ?_
                  by_cases hh : hit = true
                  · rw [ite_eq_left hh] at h2 ⊢; exact hEx h2
                  · rw [ite_eq_right hh] at h2 ⊢
                    by_cases hsk : tag.ule 4#32 = true ∨ tag = 9#32
                    · rw [ite_eq_left hsk] at h2 ⊢; exact ihf h2
                    · rw [ite_eq_right hsk] at h2 ⊢
                      have hPushM : ∀ {s0 : BitVec 64} {P1 P2 : BitVec 64 → Mem 64 → Prop}
                          {mz' : Mem 64},
                          Env.InductiveNestedWp2.mFindPushChildren Γc c0 o0 tag s0 (top - 1#64)
                            P1 mz' →
                          (∀ t m', P1 t m' → P2 t m') →
                          Env.InductiveNestedWp2.mFindPushChildren Γc c0 o0 tag s0 (top - 1#64)
                            P2 mz' := by
                        intro s0 P1 P2 mz' hp hpi
                        dsimp only [Env.InductiveNestedWp2.mFindPushChildren] at hp ⊢
                        have hWrM : ∀ {a v : BitVec 64} {k1 k2 : Mem 64 → Prop} {m0 : Mem 64},
                            Env.InductiveNestedWp2.mWr64 a v k1 m0 → (∀ m', k1 m' → k2 m') →
                            Env.InductiveNestedWp2.mWr64 a v k2 m0 :=
                          fun ⟨o, R, hm, hk⟩ hi => ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
                        by_cases t10 : tag = 10#32
                        · rw [ite_eq_left t10] at hp ⊢
                          rcases hp with ⟨Q0, hc, hQ0⟩
                          exact ⟨Q0, hc, fun ⟨c1, ⟨⟩⟩ m' h => hWrM (hQ0 _ _ h) fun _ h2 =>
                            hWrM h2 fun _ h3 => hpi _ _ h3⟩
                        · rw [ite_eq_right t10] at hp ⊢
                          by_cases t11 : tag = 11#32
                          · rw [ite_eq_left t11] at hp ⊢
                            rcases hp with ⟨Q0, hc, hQ0⟩
                            exact ⟨Q0, hc, fun ⟨c2, ⟨⟩⟩ m' h => hWrM (hQ0 _ _ h) fun _ h2 =>
                              hWrM h2 fun _ h3 => hpi _ _ h3⟩
                          · rw [ite_eq_right t11] at hp ⊢
                            by_cases t5 : tag = 5#32
                            · rw [ite_eq_left t5] at hp ⊢
                              rcases hp with ⟨Q0, hc, hQ0⟩
                              exact ⟨Q0, hc, fun ⟨c1, ⟨⟩⟩ m' h => hWrM (hQ0 _ _ h) fun _ h2 =>
                                hWrM h2 fun _ ⟨Q1, hc1, hQ1⟩ => ⟨Q1, hc1, fun ⟨c0', ⟨⟩⟩ m'' h3 =>
                                  hWrM (hQ1 _ _ h3) fun _ h4 => hWrM h4 fun _ h5 => hpi _ _ h5⟩⟩
                            · rw [ite_eq_right t5] at hp ⊢
                              by_cases t67 : tag = 6#32 ∨ tag = 7#32
                              · rw [ite_eq_left t67] at hp ⊢
                                rcases hp with ⟨Q0, hc, hQ0⟩
                                exact ⟨Q0, hc, fun ⟨c2, ⟨⟩⟩ m' h => hWrM (hQ0 _ _ h) fun _ h2 =>
                                  hWrM h2 fun _ ⟨Q1, hc1, hQ1⟩ => ⟨Q1, hc1, fun ⟨c1, ⟨⟩⟩ m'' h3 =>
                                    hWrM (hQ1 _ _ h3) fun _ h4 => hWrM h4 fun _ h5 => hpi _ _ h5⟩⟩
                              · rw [ite_eq_right t67] at hp ⊢
                                by_cases t8 : tag = 8#32
                                · rw [ite_eq_left t8] at hp ⊢
                                  rcases hp with ⟨Q0, hc, hQ0⟩
                                  exact ⟨Q0, hc, fun ⟨c3, ⟨⟩⟩ m' h => hWrM (hQ0 _ _ h) fun _ h2 =>
                                    hWrM h2 fun _ ⟨Q1, hc1, hQ1⟩ => ⟨Q1, hc1, fun ⟨c2, ⟨⟩⟩ m'' h3 =>
                                      hWrM (hQ1 _ _ h3) fun _ h4 => hWrM h4 fun _ ⟨Q2, hc2, hQ2⟩ =>
                                        ⟨Q2, hc2, fun ⟨c1, ⟨⟩⟩ m3 h5 =>
                                          hWrM (hQ2 _ _ h5) fun _ h6 =>
                                          hWrM h6 fun _ h7 => hpi _ _ h7⟩⟩⟩
                                · rw [ite_eq_right t8] at hp ⊢; exact hpi _ _ hp
                      by_cases hGr : cap.ult (top - 1#64 + 3#64) = true
                      · rw [ite_eq_left hGr] at h2 ⊢
                        let ncap := (cap <<< (1 : Nat)) + 3#64
                        by_cases hOv :
                            ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
                        · rw [ite_eq_left hOv] at h2 ⊢; exact hEx h2
                        · rw [ite_eq_right hOv] at h2 ⊢
                          rcases h2 with ⟨Qr, hcr, hQr⟩
                          refine ⟨Qr, hcr, fun ⟨np, ⟨⟩⟩ m3 h3 => ?_⟩
                          have h3' := hQr (np, ()) m3 h3; dsimp only at h3' ⊢
                          by_cases hnp : np = 0#64
                          · rw [ite_eq_left hnp] at h3' ⊢; exact hEx h3'
                          · rw [ite_eq_right hnp] at h3' ⊢; exact hPushM h3' fun _ _ => ihf
                      · rw [ite_eq_right hGr] at h2 ⊢; exact hPushM h2 fun _ _ => ihf
                rcases hbr with ⟨Qu, hcu, hQu⟩; refine ⟨Qu, hcu, fun ⟨unsh, ⟨⟩⟩ m2 h2 => ?_⟩
                have h2' := hQu (unsh, ()) m2 h2; dsimp only at h2' ⊢
                by_cases hu : unsh = 0#32
                · rw [ite_eq_left hu] at h2' ⊢
                  rcases h2' with ⟨Qi, hci, hQi⟩; refine ⟨Qi, hci, fun ⟨ins, ⟨⟩⟩ m3 h3 => ?_⟩
                  have h3' := hQi (ins, ()) m3 h3; dsimp only at h3' ⊢
                  by_cases hi2 : ins = 2#32
                  · rw [ite_eq_left hi2] at h3' ⊢; exact hEx h3'
                  · rw [ite_eq_right hi2] at h3' ⊢
                    by_cases hi0 : ins = 0#32
                    · rw [ite_eq_left hi0] at h3' ⊢; exact ihf h3'
                    · rw [ite_eq_right hi0] at h3' ⊢; exact hAcM h3'
                · rw [ite_eq_right hu] at h2' ⊢; exact hAcM h2'
        dsimp only [Env.InductiveNestedWp2.mFindNestedInArg] at hf ⊢
        rcases hf with ⟨Qm1, hm1, hQm1⟩; refine ⟨Qm1, hm1, fun ⟨ps, ⟨⟩⟩ m1 h1 => ?_⟩
        have h1' := hQm1 (ps, ()) m1 h1; dsimp only at h1' ⊢
        by_cases hps0 : ps = 0#64
        · rw [ite_eq_left hps0] at h1' ⊢; exact hi _ _ h1'
        · rw [ite_eq_right hps0] at h1' ⊢
          rcases h1' with ⟨Qp, hcp, hQp⟩; refine ⟨Qp, hcp, fun () m2 h2 => ?_⟩
          rcases hQp () m2 h2 with ⟨Qm2, hm2, hQm2⟩; refine ⟨Qm2, hm2, fun ⟨stk, ⟨⟩⟩ m3 h3 => ?_⟩
          have h3' := hQm2 (stk, ()) m3 h3; dsimp only at h3' ⊢
          by_cases hstk0 : stk = 0#64
          · rw [ite_eq_left hstk0] at h3' ⊢
            rcases h3' with ⟨Qd, hcd, hQd⟩; refine ⟨Qd, hcd, fun () m4 h4 => ?_⟩
            rcases hQd () m4 h4 with ⟨Qf, hcf, hQf⟩
            exact ⟨Qf, hcf, fun () m5 h5 => hi _ _ (hQf () m5 h5)⟩
          · rw [ite_eq_right hstk0] at h3' ⊢
            rcases h3' with ⟨o1, R1, hm1', hk1'⟩
            refine ⟨o1, R1, hm1', fun m4 hm4 => ?_⟩
            rcases hk1' m4 hm4 with ⟨o2, R2, hm2', hk2'⟩
            exact ⟨o2, R2, hm2', fun m5 hm5 =>
              let ⟨fl, hL⟩ := hk2' m5 hm5; ⟨fl, hLoopM hL⟩⟩
      refine hMapFnd hFnd fun fnd m1 ⟨h1, hfnd⟩ => ?_
      by_cases hf2 : fnd = 2#64
      · rw [ite_eq_left hf2] at h1 ⊢
        rcases h1 with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun () m2 h2 => ⟨hQd () m2 h2, rfl, fun _ => by decide⟩⟩
      · rw [ite_eq_right hf2] at h1 ⊢
        have hf0 : fnd = 0#64 := hfnd.resolve_right hf2
        subst hf0
        have hNz : (if (0#64 : BitVec 64) ≠ 0#64 then (1#32 : BitVec 32) else 0#32) = 0#32 := rfl
        rw [hNz] at h1 ⊢
        exact ih h1
  dsimp only [lkIsNestedInductiveAppSpec] at hSpec ⊢
  rcases hSpec with ⟨Qt0, hct0, hQt0⟩; refine ⟨Qt0, hct0, fun ⟨t0, ⟨⟩⟩ m1 h1 => ?_⟩
  have h1' := hQt0 (t0, ()) m1 h1; dsimp only at h1' ⊢
  by_cases ht5 : t0 ≠ 5#32
  · rw [ite_eq_left ht5] at h1' ⊢; exact ⟨h1', rfl, fun hf => absurd hf (by decide)⟩
  · rw [ite_eq_right ht5] at h1' ⊢
    rcases h1' with ⟨Qf, hcf, hQf⟩; refine ⟨Qf, hcf, fun ⟨fn, ⟨⟩⟩ m2 h2 => ?_⟩
    rcases hQf (fn, ()) m2 h2 with ⟨Qtf, hctf, hQtf⟩
    refine ⟨Qtf, hctf, fun ⟨tf, ⟨⟩⟩ m3 h3 => ?_⟩
    have h3' := hQtf (tf, ()) m3 h3; dsimp only at h3' ⊢
    by_cases htf4 : tf ≠ 4#32
    · rw [ite_eq_left htf4] at h3' ⊢; exact ⟨h3', rfl, fun hf => absurd hf (by decide)⟩
    · rw [ite_eq_right htf4] at h3' ⊢
      rcases h3' with ⟨pl, Rpl, hmpl, ev, Rev, hmev, Qn, hcn, hQn⟩
      refine ⟨pl, Rpl, hmpl, ev, Rev, hmev, Qn, hcn, fun ⟨fnNm, ⟨⟩⟩ m4 h4 => ?_⟩
      rcases hQn (fnNm, ()) m4 h4 with ⟨Qfi, hcfi, hQfi⟩
      refine ⟨Qfi, hcfi, fun ⟨info, ⟨⟩⟩ m5 h5 => ?_⟩
      have h5' := hQfi (info, ()) m5 h5; dsimp only at h5' ⊢
      by_cases hi0 : info = 0#64
      · rw [ite_eq_left hi0] at h5' ⊢; exact ⟨h5', rfl, fun hf => absurd hf (by decide)⟩
      · rw [ite_eq_right hi0] at h5' ⊢
        rcases h5' with ⟨Qis, hcis, hQis⟩; refine ⟨Qis, hcis, fun ⟨isI, ⟨⟩⟩ m6 h6 => ?_⟩
        have h6' := hQis (isI, ()) m6 h6; dsimp only at h6' ⊢
        by_cases his0 : isI = 0#32
        · rw [ite_eq_left his0] at h6' ⊢; exact ⟨h6', rfl, fun hf => absurd hf (by decide)⟩
        · rw [ite_eq_right his0] at h6' ⊢
          rcases h6' with ⟨Qiv, hciv, hQiv⟩; refine ⟨Qiv, hciv, fun ⟨ival, ⟨⟩⟩ m7 h7 => ?_⟩
          rcases hQiv (ival, ()) m7 h7 with ⟨Qnp, hcnp, hQnp⟩
          refine ⟨Qnp, hcnp, fun ⟨npObj, ⟨⟩⟩ m8 h8 => ?_⟩
          rcases hQnp (npObj, ()) m8 h8 with ⟨Qsat, hcsat, hQsat⟩
          refine ⟨Qsat, hcsat, fun ⟨iNp, ⟨⟩⟩ m9 h9 => ?_⟩
          rcases hQsat (iNp, ()) m9 h9 with ⟨Qan, hcan, hQan⟩
          refine ⟨Qan, hcan, fun ⟨args, ⟨⟩⟩ m10 h10 => ?_⟩
          have h10' := hQan (args, ()) m10 h10; dsimp only at h10' ⊢
          by_cases ha0 : args = 0#64
          · rw [ite_eq_left ha0] at h10' ⊢; exact ⟨h10', rfl, fun _ => by decide⟩
          · rw [ite_eq_right ha0] at h10' ⊢
            rcases h10' with ⟨Qga, hcga, hQga⟩; refine ⟨Qga, hcga, fun ⟨ga, ⟨⟩⟩ m11 h11 => ?_⟩
            have h11' := hQga (ga, ()) m11 h11; dsimp only at h11' ⊢
            by_cases hga0 : ga = 0#64
            · rw [ite_eq_left hga0] at h11' ⊢
              rcases h11' with ⟨Qd, hcd, hQd⟩
              exact ⟨Qd, hcd, fun () m12 h12 => ⟨hQd () m12 h12, rfl, fun _ => by decide⟩⟩
            · rw [ite_eq_right hga0] at h11' ⊢
              rcases h11' with ⟨aSz, Ra, hma, hbr⟩; refine ⟨aSz, Ra, hma, ?_⟩
              by_cases hlt : aSz.ult iNp = true
              · rw [ite_eq_left hlt] at hbr ⊢
                rcases hbr with ⟨Qd, hcd, hQd⟩
                exact ⟨Qd, hcd, fun () m12 h12 =>
                  ⟨hQd () m12 h12, rfl, fun hf => absurd hf (by decide)⟩⟩
              · rw [ite_eq_right hlt] at hbr ⊢
                rcases hbr with ⟨fuel, hL⟩; exact ⟨fuel, hLoop hL⟩

/-- **Direct Compiled `lkReplaceIfNestedSpec` Non-Nested Fast-Path Theorem**:
when `lean__elim_nested_inductive_fn__is_nested_inductive_app` never returns `hasI = true` (proved
above by `lkIsNestedInductiveAppSpec_nonNested_false`), `lkReplaceIfNestedSpec` NEVER enters the
auxiliary nested-inductive creation branch (`st + 184` is dead code!) and returns ONLY
`(true, false, 0#64, 0#32)` or `(false, false, 0#64, errI)` with `errI ≠ 0#32`! -/
theorem lkReplaceIfNestedSpec_nonNested {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st lctx asVec e : BitVec 64} {m : Mem 64} {Q : Post tyExpOE}
    (hNoHit : ∀ {arg : BitVec 64} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st arg K mx →
      Env.InductiveNestedWp2.mFindNestedInArg (lkIndNestedPreK 6 Γext Ψ ro) rt st arg
        (fun fnd my => K fnd my ∧ (fnd = 0#64 ∨ fnd = 2#64)) mx)
    (hSpec : lkReplaceIfNestedSpec (lkIndNestedPreK 8 Γext Ψ ro) (rt, st, lctx, asVec, e, ()) m Q
      (fun _ _ _ _ => False)) :
    lkReplaceIfNestedSpec (lkIndNestedPreK 8 Γext Ψ ro) (rt, st, lctx, asVec, e, ()) m
      (fun (okR, hasR, vR, errR, ()) m' =>
        Q (okR, hasR, vR, errR, ()) m' ∧ hasR = false ∧ (okR = false → errR ≠ 0#32))
      (fun _ _ _ _ => False) := by
  dsimp only [lkReplaceIfNestedSpec] at hSpec ⊢
  rcases hSpec with ⟨Q0, hc, hQ0⟩
  obtain ⟨Q1, hIs, hQ1⟩ := lkIndNestedPre8_unwrap_isNestedApp hc
  have hIs' := lkIsNestedInductiveAppSpec_nonNested_false hNoHit hIs
  refine ⟨_, lkIndNestedPre8_enter_isNestedApp hIs', ?_⟩
  rintro ⟨okI, hasI, ival, errI, ⟨⟩⟩ m1 ⟨hq1, rfl, herrI⟩
  have h1 := hQ0 (okI, false, ival, errI, ()) m1 (hQ1 _ m1 hq1)
  dsimp only at h1 ⊢
  cases okI
  · simp only [↓reduceIte] at h1 ⊢; exact ⟨h1, trivial, fun _ => herrI rfl⟩
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    exact ⟨h1, trivial, fun hf => absurd hf (by decide)⟩

/-- Unconditional `ok = false → err ≠ 0#32` across ALL exits of real compiled
`lkNestedGetParamsSpec`. -/
theorem lkNestedGetParamsSpec_err_nz {Γc : Env} {rt st ty lctx outP : BitVec 64}
    {m : Mem 64} {Q : Post tyExpE}
    (hSpec : lkNestedGetParamsSpec Γc (rt, st, ty, lctx, outP, ()) m Q (fun _ _ _ _ => False)) :
    lkNestedGetParamsSpec Γc (rt, st, ty, lctx, outP, ()) m
      (fun (okG, t0, errG, ()) m' => Q (okG, t0, errG, ()) m' ∧ (okG = false → errG ≠ 0#32))
      (fun _ _ _ _ => False) := by
  have hLoop : ∀ {fuel : Nat} {cur i : BitVec 64} {mx : Mem 64},
      lkNestedGetParamsLoop Γc rt st lctx outP Q fuel cur i mx →
      lkNestedGetParamsLoop Γc rt st lctx outP
        (fun (okG, t0, errG, ()) m' => Q (okG, t0, errG, ()) m' ∧ (okG = false → errG ≠ 0#32))
        fuel cur i mx := by
    intro fuel; induction fuel with
    | zero =>
      intro cur i mx ⟨np, R, hm, hf, hq⟩
      exact ⟨np, R, hm, hf, hq, fun h => absurd h (by decide)⟩
    | succ n' ih =>
      intro cur i mx ⟨np, R, hm, ht, Qt, hct, hQt⟩
      refine ⟨np, R, hm, ht, Qt, hct, fun ⟨tag, ⟨⟩⟩ m1 h1 => ?_⟩
      have h1' := hQt (tag, ()) m1 h1; dsimp only at h1' ⊢
      by_cases ht7 : tag ≠ 7#32
      · rw [ite_eq_left ht7] at h1' ⊢
        rcases h1' with ⟨Qd, hcd, hQd⟩
        exact ⟨Qd, hcd, fun r m2 h2 => ⟨hQd r m2 h2, fun _ => by decide⟩⟩
      · rw [ite_eq_right ht7] at h1' ⊢
        rcases h1' with ⟨Q1, hc1, hQ1⟩; refine ⟨Q1, hc1, fun ⟨nm, ⟨⟩⟩ m2 h2 => ?_⟩
        rcases hQ1 (nm, ()) m2 h2 with ⟨Q2, hc2, hQ2⟩; refine ⟨Q2, hc2, fun ⟨dom, ⟨⟩⟩ m3 h3 => ?_⟩
        rcases hQ2 (dom, ()) m3 h3 with ⟨Q3, hc3, hQ3⟩; refine ⟨Q3, hc3, fun ⟨bi, ⟨⟩⟩ m4 h4 => ?_⟩
        rcases hQ3 (bi, ()) m4 h4 with ⟨Q4, hc4, hQ4⟩; refine ⟨Q4, hc4, fun ⟨fv, ⟨⟩⟩ m5 h5 => ?_⟩
        have h5' := hQ4 (fv, ()) m5 h5; dsimp only at h5' ⊢
        by_cases hfv : fv = 0#64
        · rw [ite_eq_left hfv] at h5' ⊢
          rcases h5' with ⟨Qd, hcd, hQd⟩
          exact ⟨Qd, hcd, fun r m6 h6 => ⟨hQd r m6 h6, fun _ => by decide⟩⟩
        · rw [ite_eq_right hfv] at h5' ⊢
          rcases h5' with ⟨Q5, hc5, hQ5⟩; refine ⟨Q5, hc5, fun ⟨okP, ⟨⟩⟩ m6 h6 => ?_⟩
          have h6' := hQ5 (okP, ()) m6 h6; dsimp only at h6' ⊢
          by_cases hok : okP = 0#32
          · rw [ite_eq_left hok] at h6' ⊢
            rcases h6' with ⟨Qa, ha, hQa⟩; refine ⟨Qa, ha, fun r m7 h7 => ?_⟩
            rcases hQa r m7 h7 with ⟨Qb, hb, hQb⟩
            exact ⟨Qb, hb, fun r2 m8 h8 => ⟨hQb r2 m8 h8, fun _ => by decide⟩⟩
          · rw [ite_eq_right hok] at h6' ⊢
            rcases h6' with ⟨Q6, hc6, hQ6⟩; refine ⟨Q6, hc6, fun ⟨bd, ⟨⟩⟩ m7 h7 => ?_⟩
            rcases hQ6 (bd, ()) m7 h7 with ⟨Q7, hc7, hQ7⟩
            refine ⟨Q7, hc7, fun ⟨nxt, ⟨⟩⟩ m8 h8 => ?_⟩
            have h8' := hQ7 (nxt, ()) m8 h8; dsimp only at h8' ⊢
            by_cases hnx : nxt = 0#64
            · rw [ite_eq_left hnx] at h8' ⊢
              rcases h8' with ⟨Qa, ha, hQa⟩; refine ⟨Qa, ha, fun r m9 h9 => ?_⟩
              rcases hQa r m9 h9 with ⟨Qb, hb, hQb⟩
              exact ⟨Qb, hb, fun r2 m10 h10 => ⟨hQb r2 m10 h10, fun _ => by decide⟩⟩
            · rw [ite_eq_right hnx] at h8' ⊢
              rcases h8' with ⟨Qa, ha, hQa⟩; refine ⟨Qa, ha, fun r m9 h9 => ?_⟩
              rcases hQa r m9 h9 with ⟨Qb, hb, hQb⟩
              exact ⟨Qb, hb, fun r2 m10 h10 => ih (hQb r2 m10 h10)⟩
  rcases hSpec with ⟨Qi, hci, hQi⟩
  exact ⟨Qi, hci, fun () m1 h1 => let ⟨fl, hL⟩ := hQi () m1 h1; ⟨fl, hLoop hL⟩⟩

/-! ## 3. `3/3` `SfNestedInner7` Assembly (`sfNestedInner7_compiled`) -/

/-- Residual leaf/tail contract for `sfNestedInner7_compiled`:
- Field 1 (`precheck_leaves`): `lkIndPre8_struct_pres` walks `lk_expr_check_structural` (retaining
  `struct_ext`), `lkIndPre8_noNested_pres` walks `lk_ind_check_no_nested_aux` (retaining
  `noNest_base`), and `lkIndPre8_unwrap/enter_checkUnif` unwraps/enters
  `lean__check_uniform_ind_occs` (retaining `checkUnif_pres`).
- Field 2 (`state_new_body`): `lkNestedStateNewSpec_walk_clean320` walks `lk_nested_state_new`
  through clean `320`-B struct initialization (retaining `den_eq`, `keep_pres`, `stateNew_postPfx`).
- Field 3 (`elim_run_nonempty`): `elim_run_body` is passed through directly (with standalone
  non-nested/err-nz sub-walkers `lkIsNestedInductiveAppSpec_nonNested_false`,
  `lkReplaceIfNestedSpec_nonNested`, and `lkNestedGetParamsSpec_err_nz` proved above). -/
structure SfNestedInner7TailBundle (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (addrs : LkTcCallbackAddrs) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (ExtFrameH : LkHeapMap → Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64))
    (KeepExtra : LkHeapMap → Mem 64 → Prop)
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lkenv : LkEnv) (tys : List LkInductiveType) : Prop where
  den_eq : den.denEnv = sfOpsDenEnvFramedH (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
    ExtFrameH (fun H mx => KeepExtra H mx ∧ SfScratchOwned (sfScratchOwn rt) kept mx)
  keep_pres : ∀ H m1 m2, KeepExtra H m1 →
    (∃ R1, (LkLiveHeapExtCore rt H ⋆ R1) m1) → (∃ R2, (LkLiveHeapExtCore rt H ⋆ R2) m2) →
    KeepExtra H m2
  struct_ext :
    ∀ {e : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m Q (fun _ _ _ _ => False) →
      Γext "lk_expr_check_structural" ty2 [i32] (rt, e, ()) m
        (fun r m' => Q r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
        (fun _ _ _ _ => False)
  noNest_base :
    ∀ {m : Mem 64}, den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      ∃ regs0 live0 rm0 mFix0,
        (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ Eq mFix0) m ∧
        (∀ regs' rm' m1, SameRegionsGeom regs0 regs' →
          (MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm' ⋆ Eq mFix0) m1 →
          den.denEnv m1 envPtr lkenv ∧ DenIndDecl m1 declPtr) ∧
        (∀ s cap1 regs1 rm1 m1 Q0,
          SameRegionsGeom regs0 regs1 → s ≠ 0#64 → isTaggedScalar s = false → live0 s = none →
          (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆ lkRtMetaMem rt rm1 ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
           bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
             (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m1 →
          lkDecCoreSpec (rt, s, ()) m1 Q0 (fun _ _ _ _ => False) →
          lkDecCoreSpec (rt, s, ()) m1
            (fun r m' => Q0 r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
            (fun _ _ _ _ => False)) ∧
        (∀ s cap1 pfx cap2 preH bs regs2 rm2 m2 Q0,
          SameRegionsGeom regs0 regs2 →
          s ≠ 0#64 → pfx ≠ 0#64 → live0 s = none → (live0.insert s cap1) pfx = none →
          (MultiHeapInv rt regs2 ((live0.insert s cap1).insert pfx cap2) ⋆ lkRtMetaMem rt rm2 ⋆
           LeanObjHdr.bytesRep.atPtr pfx (lkMkCtorHdr 1 2 8) ⋆
           cell64 (pfx + 8#64) 1#64 ⋆ cell64 (pfx + 16#64) s ⋆
           cell64 (pfx + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
           region (pfx + 32#64) (cap2 - 32) ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 16#64) (BitVec.ofNat 64 (lkNestedBytes.length + 1)) ⋆
           cell64 (s + 24#64) (BitVec.ofNat 64 lkNestedBytes.length) ⋆
           bytes (s + 32#64) (lkNestedBytes ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + (lkNestedBytes.length + 1)))
             (cap1 - (32 + (lkNestedBytes.length + 1))) ⋆ Eq mFix0) m2 →
          lkDecCoreSpec (rt, pfx, ()) m2 Q0 (fun _ _ _ _ => False) →
          lkDecCoreSpec (rt, pfx, ()) m2
            (fun r m' => Q0 r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
            (fun _ _ _ _ => False))
  checkUnif_pres :
    ∀ {m : Mem 64} {Q : Post tyExpV},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro) (rt, pool, declPtr, ()) m Q
        (fun _ _ _ _ => False) →
      lkCheckUniformIndOccsSpec (lkIndPreK 7 Γext Ψ ro) (rt, pool, declPtr, ()) m
        (fun (ok, err, ()) m' =>
          Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
          den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr)
        (fun _ _ _ _ => False)
  stateNew_postPfx :
    ∀ {st lps np : BitVec 64} {isU saf : BitVec 32} {m1 : Mem 64} {Q0 : Post ty1},
      den.denEnv m1 envPtr lkenv →
      SfClean320StateAt (rt := rt) addrs H0 Roots ExtFrameH kept KeepExtra pool envPtr opsPtr
        st lps np isU saf lkenv m1 →
      Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_fresh_name"
        ty1 i64 (rt, ())
        (fun pfx m2 =>
          if pfx = 0#64 then
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_nested_state_destroy"
              [i64, i32] (st, 0#32, ()) (fun m3 => Q0 (0#64, ()) m3) m2
          else
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ngen_init" ty2
              (st + 32#64, pfx, ())
              (Env.InductiveNestedWp2.cDec (lkIndNestedPreK 1 Γext Ψ ro) rt pfx
              (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_name"
                ty1 i64 (rt, ()) (fun gn m3 =>
                  if gn = 0#64 then
                    Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                      (fun m4 => Q0 (0#64, ()) m4) m3
                  else
                    Env.InductiveNestedWp2.mWr64 (st + 104#64) gn
                    (Env.InductiveNestedWp2.mRd64 (st + 72#64) (fun lps1 =>
                    Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_level_lparams_to_levels" ty2 i64 (rt, lps1, ()) (fun lvls m4 =>
                        if lvls = 0#64 then
                          Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                            (fun m5 => Q0 (0#64, ()) m5) m4
                        else
                          Env.InductiveNestedWp2.mWr64 (st + 96#64) lvls
                          (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_decl_induct_types" ty1 i64 (declPtr, ()) (fun ts0 m5 =>
                              ∃ fuel : Nat, lkNestedStateNewLoop (lkIndNestedPreK 1 Γext Ψ ro)
                                rt st Q0 fuel ts0 m5)) m4))) m3))) m2) m1 →
      Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_fresh_name"
        ty1 i64 (rt, ())
        (fun pfx m2 =>
          if pfx = 0#64 then
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_nested_state_destroy"
              [i64, i32] (st, 0#32, ())
              (fun m3 => Q0 (0#64, ()) m3 ∧
                (0#64 ≠ 0#64 → den.denEnv m3 envPtr lkenv ∧
                  SfNestedStateOwned den rt envPtr 0#64 m3)) m2
          else
            Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ngen_init" ty2
              (st + 32#64, pfx, ())
              (Env.InductiveNestedWp2.cDec (lkIndNestedPreK 1 Γext Ψ ro) rt pfx
              (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro) "lk_ind_mk_nested_name"
                ty1 i64 (rt, ()) (fun gn m3 =>
                  if gn = 0#64 then
                    Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                      (fun m4 => Q0 (0#64, ()) m4 ∧
                        (0#64 ≠ 0#64 → den.denEnv m4 envPtr lkenv ∧
                          SfNestedStateOwned den rt envPtr 0#64 m4)) m3
                  else
                    Env.InductiveNestedWp2.mWr64 (st + 104#64) gn
                    (Env.InductiveNestedWp2.mRd64 (st + 72#64) (fun lps1 =>
                    Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                      "lk_level_lparams_to_levels" ty2 i64 (rt, lps1, ()) (fun lvls m4 =>
                        if lvls = 0#64 then
                          Env.InductiveNestedWp2.cCall0 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                            (fun m5 => Q0 (0#64, ()) m5 ∧
                              (0#64 ≠ 0#64 → den.denEnv m5 envPtr lkenv ∧
                                SfNestedStateOwned den rt envPtr 0#64 m5)) m4
                        else
                          Env.InductiveNestedWp2.mWr64 (st + 96#64) lvls
                          (Env.InductiveNestedWp2.cCall1 (lkIndNestedPreK 1 Γext Ψ ro)
                            "lk_decl_induct_types" ty1 i64 (declPtr, ()) (fun ts0 m5 =>
                              ∃ fuel : Nat, lkNestedStateNewLoop (lkIndNestedPreK 1 Γext Ψ ro)
                                rt st
                                (fun (r, ()) mr => Q0 (r, ()) mr ∧
                                  (r ≠ 0#64 → den.denEnv mr envPtr lkenv ∧
                                    SfNestedStateOwned den rt envPtr r mr))
                                fuel ts0 m5)) m4))) m3))) m2) m1
  elim_run_body :
    ∀ {st ntSz : BitVec 64} {Rsz : Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpE},
      den.denEnv m envPtr lkenv → SfNestedStateOwned den rt envPtr st m →
      lkInductPhase1NonNested tys = true → ntSz ≠ 0#64 →
      (cell64 (st + 208#64) ntSz ⋆ Rsz) m →
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m Q (fun _ _ _ _ => False) →
      lkNestedRunSpec (lkIndNestedPreK 11 Γext Ψ ro) (rt, st, ()) m
        (fun (okR, decl', errR, ()) m' =>
          Q (okR, decl', errR, ()) m' ∧ (okR = false → errR ≠ 0#32) ∧
          (okR = true → den.denEnv m' envPtr lkenv ∧ DenIndDecl m' decl' ∧
            SfOwnedIndDecl den rt envPtr st decl' m' ∧
            ∀ nn R, (cell64 (st + 184#64) nn ⋆ R) m' → nn = 0#64))
        (fun _ _ _ _ => False)

/-- **`3/3` `SfNestedInner7` Assembly (`sfNestedInner7_compiled`)**:
assembles all `3/3` fields of `MR 99`'s `SfNestedInner7` from `SfNestedInner7TailBundle`:
- Field 1 (`precheck_leaves`): walks `lk_expr_check_structural` (`lkIndPre8_struct_pres`) and
  `lk_ind_check_no_nested_aux` (`lkIndPre8_noNested_pres`) and unwraps/enters
  `lean__check_uniform_ind_occs` (`lkIndPre8_unwrap/enter_checkUnif`), retaining `struct_ext`,
  `noNest_base`, and `checkUnif_pres`;
- Field 2 (`state_new_body`): walks `lk_nested_state_new` through clean `320`-B initialization
  (`lkNestedStateNewSpec_walk_clean320`), retaining `stateNew_postPfx`;
- Field 3 (`elim_run_nonempty`): passes `hB.elim_run_body` through directly (with standalone
  non-nested/err-nz sub-walkers proved above). -/
theorem sfNestedInner7_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lkenv : LkEnv} {tys : List LkInductiveType}
    (hB : SfNestedInner7TailBundle Γext Ψ ro den DenIndDecl addrs H0 Roots ExtFrameH kept
      KeepExtra rt pool envPtr declPtr opsPtr lkenv tys) :
    SfNestedInner7 Γext Ψ ro den DenIndDecl rt pool envPtr declPtr opsPtr lkenv tys where
  precheck_leaves := fun _ _ _ =>
    { struct_pres := fun ⟨hDen, hDecl⟩ hCall =>
        lkIndPre8_struct_pres (fun hE => hB.struct_ext hDen hDecl hE) hCall
      noNest_pres := fun ⟨hDen, hDecl⟩ hCall =>
        lkIndPre8_noNested_pres (hB.noNest_base hDen hDecl) hCall
      unif_pres := fun ⟨hDen, hDecl⟩ ⟨Q0, hc, hQ0⟩ => by
        obtain ⟨Q1, hU, hQ1⟩ := lkIndPre8_unwrap_checkUnif hc
        exact ⟨_, lkIndPre8_enter_checkUnif (hB.checkUnif_pres hDen hDecl hU),
          fun ⟨ok, err, ⟨⟩⟩ m' ⟨hq1, herr, hd, hdc⟩ =>
            ⟨hQ0 _ _ (hQ1 _ _ hq1), herr, hd, hdc⟩⟩ }
  state_new_body := fun hDen _ hNew =>
    lkNestedStateNewSpec_walk_clean320 hB.den_eq hB.keep_pres hB.stateNew_postPfx hDen hNew
  elim_run_nonempty := fun hDen hSt hNN h0 hSz hRun =>
    hB.elim_run_body hDen hSt hNN h0 hSz hRun

/-- **Headline `LkIndPhase1NestedWrapFaithful` Assembly
(`lkIndPhase1NestedWrapFaithful_compiled_inner7`)**:
composes `sfNestedInner7_compiled` directly with `MR 99`'s
`lkIndPhase1NestedWrapFaithful_compiled`! -/
theorem lkIndPhase1NestedWrapFaithful_compiled_inner7 {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : Env.InductiveCicBridge.LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrameH : LkHeapMap → Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {KeepExtra : LkHeapMap → Mem 64 → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lkenv : LkEnv} {tys : List LkInductiveType}
    (hB : SfNestedInner7TailBundle Γext Ψ ro den DenIndDecl addrs H0 Roots ExtFrameH kept
      KeepExtra rt pool envPtr declPtr opsPtr lkenv tys) :
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 Γext Ψ ro) den DenIndDecl
      (SfNestedStateOwned den rt envPtr) (SfOwnedIndDecl den rt envPtr)
      rt pool envPtr declPtr opsPtr lkenv tys :=
  lkIndPhase1NestedWrapFaithful_compiled (sfNestedInner7_compiled hB)

end

#assert_std3 tyExpE
#assert_std3 tyExpOE
#assert_std3 lkIndNestedPre11_unwrap_getParams
#assert_std3 lkIndNestedPre11_enter_getParams
#assert_std3 lkIndNestedPre11_unwrap_replaceAll
#assert_std3 lkIndNestedPre11_enter_replaceAll
#assert_std3 lkIndNestedPre9_unwrap_replaceIf
#assert_std3 lkIndNestedPre9_enter_replaceIf
#assert_std3 lkIndNestedPre8_unwrap_isNestedApp
#assert_std3 lkIndNestedPre8_enter_isNestedApp
#assert_std3 lkIsNestedInductiveAppSpec_nonNested_false
#assert_std3 lkReplaceIfNestedSpec_nonNested
#assert_std3 lkNestedGetParamsSpec_err_nz
#assert_std3 SfNestedInner7TailBundle
#assert_std3 sfNestedInner7_compiled
#assert_std3 lkIndPhase1NestedWrapFaithful_compiled_inner7

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Run
