/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Concrete Non-Vacuity Witnesses for Leaf 1
(`SingleFile/UnivAddDeclLeafTotalSafeStructWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) constructive
non-vacuity witnesses for `lk_expr_check_structural` & `lk_level_check_with_vis`:

1. **Direct `SfAddDeclLeafTotalSafe.hStSafe` Discharge (`lkExprCheckStructuralSafeSpec_hStSafe`):**
   Proves `lkExprCheckStructuralSafeSpec` directly satisfies the `SfAddDeclLeafTotalSafe.hStSafe`
   contract obligation via `LkDecodePreservesReach.refl` and `bagEmpty`.
2. **Closed `13`-Function Real-C0 Chain (`witLeafStructRealC0Γ`):**
   Layers all `13` real compiled C0 functions (`lk_obj_tag` .. `lk_level_check_with_vis`,
   `lk_expr_check_structural`) over `witMheapBaseΓ` (`c0MultiHeapMod_moduleOk`, `0` mocks, `0`
   `Env.override`) with `0`-hyp proofs `witLeafStructRealC0Γ_has_level_check_with_vis` and
   `witLeafStructRealC0Γ_has_expr_check_structural`.
3. **Concrete Finite-`Mem 64` `0`-Hypothesis (`isForall = false`) Execution Witnesses:**
   - `wit_expr_check_structural_safe_zero_hyp`: runs **REAL COMPILED
     `lk_expr_check_structural.body`** on concrete finite `Mem 64` (`rm.delCap = 16`, live
     `axiom anon : Sort 0` in `st.1`), preserving `lkDecodeModel.inv witRt st rest ⋆ F`!
   - `wit_level_check_with_vis_safe_zero_hyp`: runs **REAL COMPILED
     `lk_level_check_with_vis.body`** on concrete finite `Mem 64` (`vis = witStRaw + 40#64`,
     `LiveLevelIn st.1 1#64 .zero`), preserving `MultiHeapInv`, `LkLeafHmap`, & `lkHeapObjsMem`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Abstract Core.Expr Core.Spec Core.ProofsNameLevel Core.ProofsExpr
open Env.Spec Env.Environment Env.ProofsEnv TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open Kernel FullWpCanon
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivTcCicEnvWpLvlChk
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeAddDeclHelpers
open UnivDeclStepTotalSafeWitnessBase UnivDeclStepTotalSafeWitness
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclLeafTotalSafeStructWitness leaked arch imports: {arch.toList}"

private theorem bagAdd_empty_left_w (b : Bag) : bagAdd bagEmpty b = b := by
  funext q; simp [bagAdd, bagEmpty]

private theorem liveExpr_of_liveCVal_w {H : LkHeapMap} {p : BitVec 64} {cv : LkConstantVal}
    (h : cv.Realizes H LkPersistMap.empty p) :
    ∃ (e : BitVec 64) (eV : LkExpr), LiveExprIn H e eV := by
  rcases cv with ⟨nm, lps, ty⟩
  obtain ⟨_, _, tp, _, _, _, hty⟩ := h
  exact ⟨tp, ty, hty⟩

private theorem liveExpr_of_liveCInfo_w {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) :
    ∃ (e : BitVec 64) (eV : LkExpr), LiveExprIn H e eV := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, isu⟩; obtain ⟨_, _, _, _, hcv⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | defnInfo v =>
    rcases v with ⟨cv, val, hints, safety, all⟩
    obtain ⟨_, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | thmInfo v =>
    rcases v with ⟨cv, val, all⟩
    obtain ⟨_, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | opaqueInfo v =>
    rcases v with ⟨cv, val, isu, all⟩
    obtain ⟨_, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | quotInfo v =>
    rcases v with ⟨cv, kind⟩; obtain ⟨_, _, _, _, hcv⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | inductInfo v =>
    rcases v with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | ctorInfo v =>
    rcases v with ⟨cv, ind, cidx, np, nf, iu⟩
    obtain ⟨_, _, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_w hcv
  | recInfo v =>
    rcases v with ⟨cv, all, np, ni, nm, nmin, rules, k, iu⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcv, _⟩ := h; exact liveExpr_of_liveCVal_w hcv

private theorem ext_self_wp_s {Γ : Env} {f : Fn} {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv witStepSafeRo sfBotCodeSpec Γ f).Has f.name S := fun xs m Q _ hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, func_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q _ (fun _ _ _ _ => False) hs))⟩

private theorem ext_prev_s {Γ : Env} {f : Fn} {g : Sym} {as rs : List Ty} {S : Spec as rs}
    (hx : EnvXFree Γ) (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv witStepSafeRo sfBotCodeSpec Γ f).Has g S := fun xs m Q X hs =>
  (extendFnEnv_eq_of_ne hne).mpr (hx g as rs xs m Q X _ (h xs m Q X hs))

private theorem fold_prev_s {Γ : Env} {fs : List Fn} {g : Sym} {as rs : List Ty} {S : Spec as rs}
    (hx : EnvXFree Γ) (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (foldFnEnv witStepSafeRo sfBotCodeSpec Γ fs).Has g S := fun xs m Q X hs =>
  (foldFnEnv_eq_of_not_mem (fun hm => by
    have ht := List.contains_iff_mem.mpr hm; rw [ht] at hnot; cases hnot)).mpr
    (hx g as rs xs m Q X _ (h xs m Q X hs))

public section

/-! ## 1. Direct `SfAddDeclLeafTotalSafe.hStSafe` Contract Discharge -/

/-- `lkExprCheckStructuralSafeSpec` directly discharges the exact `SfAddDeclLeafTotalSafe.hStSafe`
contract field using `LkDecodePreservesReach.refl` and `bagEmpty`! -/
theorem lkExprCheckStructuralSafeSpec_hStSafe {rt e : BitVec 64} {eV : LkExpr}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (he : LiveExprIn st.1 e eV) (hm : (lkDecodeModel.inv rt st rest ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ F) m' → Q (rc, ()) m') :
    lkExprCheckStructuralSafeSpec (rt, e, ()) m Q (fun _ _ _ _ => False) :=
  ⟨st, rest, eV, F, he, hm, fun rc m' hm' =>
    hQ rc st bagEmpty m' (LkDecodePreservesReach.refl _ _ _) (by rwa [bagAdd_empty_left_w])⟩

/-! ## 2. Closed `13`-Function Real-C0 Chain (`witLeafStructRealC0Γ`) -/

/-- Exact list of `13` real compiled C0 functions layered over `witMheapBaseΓ`
(`c0MultiHeapMod_moduleOk`) realizing `lk_level_check_with_vis` and `lk_expr_check_structural`
end-to-end with `0` mocks and `0` `Env.override`! -/
@[expose] def witLeafStructTopFns : List Fn :=
  [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar, lk_expr_has_fvar,
   lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash,
   lk_hmap_insert, lk_level_check_with_vis, lk_expr_check_structural]

/-- Closed `100%` real compiled C0 environment executing `lk_expr_check_structural` +
`lk_level_check_with_vis` + `lk_hmap_*` + `c0_mheap_{malloc,realloc,free}` (`0` mocks!). -/
@[expose] def witLeafStructRealC0Γ : Env :=
  foldFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ witLeafStructTopFns

private theorem witLeafStructRealC0Γ_has_both :
    witLeafStructRealC0Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec ∧
    witLeafStructRealC0Γ.Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec := by
  unfold witLeafStructRealC0Γ witLeafStructTopFns
  have hSat := c0MultiHeapEnv_sat.right
  have hx0 : EnvXFree witMheapBaseΓ := fun _ _ _ _ _ _ _ _ h => h
  have hMal0 : witMheapBaseΓ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    fun xs m Q _ hs => has_c0_mheap_malloc hSat xs m Q _ hs
  have hRea0 : witMheapBaseΓ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    fun xs m Q _ hs => has_c0_mheap_realloc hSat xs m Q _ hs
  have hFre0 : witMheapBaseΓ.Has "c0_mheap_free" c0MheapFreeSpec :=
    fun xs m Q _ hs => has_c0_mheap_free hSat xs m Q _ hs
  let G1 := extendFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ lk_obj_tag
  have hTag1 : G1.Has "lk_obj_tag" lkObjTagSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_obj_tag_wp _ xs m Q _ hs
  let G2 := extendFnEnv witStepSafeRo sfBotCodeSpec G1 lk_ctor_get
  have hGet2 : G2.Has "lk_ctor_get" lkCtorGetSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_ctor_get_wp _ xs m Q _ hs
  let G3 := extendFnEnv witStepSafeRo sfBotCodeSpec G2 lk_expr_data
  have hData3 : G3.Has "lk_expr_data" lkExprDataSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_expr_data_wp _ xs m Q _ hs
  let G4 := extendFnEnv witStepSafeRo sfBotCodeSpec G3 lk_expr_has_mvar
  have hHasM4 : G4.Has "lk_expr_has_mvar" lkExprHasMVarSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_expr_has_mvar_wp _ hData3 xs m Q _ hs
  let G5 := extendFnEnv witStepSafeRo sfBotCodeSpec G4 lk_expr_has_fvar
  have hHasF5 : G5.Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_expr_has_fvar_wp _ (ext_prev_s (extendFnEnv_xFree _ _ _ _) hData3 (by decide)) xs m Q _ hs
  let G6 := extendFnEnv witStepSafeRo sfBotCodeSpec G5 lk_hash_u64
  have hHash6 : G6.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_hash_u64_wp _ xs m Q _ hs
  let G7 := extendFnEnv witStepSafeRo sfBotCodeSpec G6 lk_hmap_init
  have hInit7 : G7.Has "lk_hmap_init" lkHmapInitSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_hmap_init_wp _ xs m Q _ hs
  let G8 := extendFnEnv witStepSafeRo sfBotCodeSpec G7 lk_hmap_destroy
  have hDes8 : G8.Has "lk_hmap_destroy" lkHmapDestroySpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_hmap_destroy_wp _ (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data,
        lk_expr_has_mvar, lk_expr_has_fvar, lk_hash_u64, lk_hmap_init]) hx0 hFre0 (by decide))
        xs m Q _ hs
  let G9 := extendFnEnv witStepSafeRo sfBotCodeSpec G8 lk_hmap_get_or
  have hGetOr9 : G9.Has "lk_hmap_get_or" lkHmapGetOrSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_hmap_get_or_wp _ (fold_prev_s (fs := [lk_hmap_init, lk_hmap_destroy])
        (extendFnEnv_xFree _ _ _ _) hHash6 (by decide)) xs m Q _ hs
  let G10 := extendFnEnv witStepSafeRo sfBotCodeSpec G9 lk_hmap_rehash
  have hReh10 : G10.Has "lk_hmap_rehash" lkHmapRehashSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_hmap_rehash_wp _
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or])
          hx0 hMal0 (by decide))
        (fold_prev_s (fs := [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or])
          (extendFnEnv_xFree _ _ _ _) hHash6 (by decide))
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or])
          hx0 hFre0 (by decide))
        xs m Q _ hs
  let G11 := extendFnEnv witStepSafeRo sfBotCodeSpec G10 lk_hmap_insert
  have hIns11 : G11.Has "lk_hmap_insert" lkHmapInsertSemSpec :=
    ext_self_wp_s (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_hmap_insert_sem_wp _
        (fold_prev_s (fs := [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash])
          (extendFnEnv_xFree _ _ _ _) hHash6 (by decide))
        hReh10 xs m Q _ hs
  let G12 := extendFnEnv witStepSafeRo sfBotCodeSpec G11 lk_level_check_with_vis
  have hLvl12 : G12.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec :=
    ext_self_wp_s lkLevelCheckWithVisSafeSpec_xfree fun xs m Q hs =>
      lk_level_check_with_vis_safe_wp _
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert]) hx0 hMal0 (by decide))
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert]) hx0 hRea0 (by decide))
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert]) hx0 hFre0 (by decide))
        (fold_prev_s (fs := [lk_hmap_rehash, lk_hmap_insert])
          (extendFnEnv_xFree _ _ _ _) hGetOr9 (by decide))
        hIns11
        (fold_prev_s (fs := [lk_ctor_get, lk_expr_data, lk_expr_has_mvar, lk_expr_has_fvar,
          lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash,
          lk_hmap_insert]) (extendFnEnv_xFree _ _ _ _) hTag1 (by decide))
        (fold_prev_s (fs := [lk_expr_data, lk_expr_has_mvar, lk_expr_has_fvar, lk_hash_u64,
          lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert])
          (extendFnEnv_xFree _ _ _ _) hGet2 (by decide))
        (fold_prev_s (fs := [lk_expr_has_mvar, lk_expr_has_fvar, lk_hash_u64, lk_hmap_init,
          lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert])
          (extendFnEnv_xFree _ _ _ _) hData3 (by decide))
        xs m Q hs
  have hSt13 : (extendFnEnv witStepSafeRo sfBotCodeSpec G12 lk_expr_check_structural).Has
      "lk_expr_check_structural" lkExprCheckStructuralSafeSpec :=
    ext_self_wp_s lkExprCheckStructuralSafeSpec_xfree fun xs m Q hs =>
      lk_expr_check_structural_safe_wp _
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert, lk_level_check_with_vis]) hx0 hMal0 (by decide))
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert, lk_level_check_with_vis]) hx0 hRea0 (by decide))
        (fold_prev_s (fs := [lk_obj_tag, lk_ctor_get, lk_expr_data, lk_expr_has_mvar,
          lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert, lk_level_check_with_vis]) hx0 hFre0 (by decide))
        (fold_prev_s (fs := [lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert,
          lk_level_check_with_vis]) (extendFnEnv_xFree _ _ _ _) hInit7 (by decide))
        (fold_prev_s (fs := [lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert,
          lk_level_check_with_vis]) (extendFnEnv_xFree _ _ _ _) hDes8 (by decide))
        (fold_prev_s (fs := [lk_hmap_rehash, lk_hmap_insert, lk_level_check_with_vis])
          (extendFnEnv_xFree _ _ _ _) hGetOr9 (by decide))
        (ext_prev_s (extendFnEnv_xFree _ _ _ _) hIns11 (by decide))
        (fold_prev_s (fs := [lk_ctor_get, lk_expr_data, lk_expr_has_mvar, lk_expr_has_fvar,
          lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash,
          lk_hmap_insert, lk_level_check_with_vis]) (extendFnEnv_xFree _ _ _ _) hTag1 (by decide))
        (fold_prev_s (fs := [lk_expr_data, lk_expr_has_mvar, lk_expr_has_fvar, lk_hash_u64,
          lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert,
          lk_level_check_with_vis]) (extendFnEnv_xFree _ _ _ _) hGet2 (by decide))
        (fold_prev_s (fs := [lk_expr_has_mvar, lk_expr_has_fvar, lk_hash_u64, lk_hmap_init,
          lk_hmap_destroy, lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert,
          lk_level_check_with_vis]) (extendFnEnv_xFree _ _ _ _) hData3 (by decide))
        (fold_prev_s (fs := [lk_expr_has_fvar, lk_hash_u64, lk_hmap_init, lk_hmap_destroy,
          lk_hmap_get_or, lk_hmap_rehash, lk_hmap_insert, lk_level_check_with_vis])
          (extendFnEnv_xFree _ _ _ _) hHasM4 (by decide))
        (fold_prev_s (fs := [lk_hash_u64, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or,
          lk_hmap_rehash, lk_hmap_insert, lk_level_check_with_vis])
          (extendFnEnv_xFree _ _ _ _) hHasF5 (by decide))
        hLvl12 xs m Q hs
  exact ⟨ext_prev_s (extendFnEnv_xFree _ _ _ _) hLvl12 (by decide), hSt13⟩

/-- `0`-Hypothesis Real-C0 Chain (`witLeafStructRealC0Γ_has_level_check_with_vis`). -/
theorem witLeafStructRealC0Γ_has_level_check_with_vis :
    witLeafStructRealC0Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec :=
  witLeafStructRealC0Γ_has_both.1

/-- `0`-Hypothesis Real-C0 Chain (`witLeafStructRealC0Γ_has_expr_check_structural`). -/
theorem witLeafStructRealC0Γ_has_expr_check_structural :
    witLeafStructRealC0Γ.Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec :=
  witLeafStructRealC0Γ_has_both.2

/-! ## 3. Concrete Finite-`Mem 64` `0`-Hypothesis (`isForall = false`) Execution Witnesses -/

/-- **Master `0`-Hypothesis Witness 1 (`wit_expr_check_structural_safe_zero_hyp`,
`isForall = false`!):** concrete finite `Mem 64` inhabiting `lkDecodeModel.inv` (`rm.delCap = 16`,
live `axiom anon : Sort 0` in `st.1`) and `LiveExprIn st.1 e eV`, executing **REAL COMPILED
`lk_expr_check_structural.body`** inside `witLeafStructRealC0Γ` (`0` mocks, `XPost := False`)
and preserving `lkDecodeModel.inv witRt st rest ⋆ F`! -/
theorem wit_expr_check_structural_safe_zero_hyp :
    ∃ (e : BitVec 64) (eV : LkExpr) (st : DecodeSt) (rest : Bag)
      (F : Mem 64 → Prop) (m : Mem 64),
      LiveExprIn st.1 e eV ∧
      (lkDecodeModel.inv witRt st rest ⋆ F) m ∧
      witLeafStructRealC0Γ "lk_expr_check_structural" [i64, i64] [i32] (witRt, e, ()) m
        (fun (_, ()) m' => (lkDecodeModel.inv witRt st rest ⋆ F) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pMut, pAxDecl, pSlots, st, m, _, _, _, _, _, hEnv, _, _, hm⟩ :=
    wit_stepSafe_delCap16_quotInitFalse_zero_hyp
  let ed := witEnvData pSlots pAxDecl 0#32
  let td := LkDecodeTcStateData.init 1#64
    (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let rest := bagAdd ed.bag (bagAdd td.bag (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))
  have hpSlotsNe : pSlots ≠ 0#64 := fun h0 => by
    have := hEnv.2.1 h0; simp [witEnvData] at this
  have hOccMem : (⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ : LkEnvSlot) ∈ ed.slots := by
    change _ ∈ (List.replicate 16 LkEnvSlot.empty).set witEnvSlotIdx _
    have hlt : witEnvSlotIdx < (List.replicate 16 LkEnvSlot.empty).length := by decide
    have hget : ((List.replicate 16 LkEnvSlot.empty).set witEnvSlotIdx
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩)[witEnvSlotIdx]'(by simpa using hlt) =
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ := List.getElem_set_self hlt
    rw [← hget]; exact List.getElem_mem _
  obtain ⟨_, ci, _, _, hci, _⟩ :=
    (hEnv.2.2 hpSlotsNe).2.2.2.2.2.2.2.2.2.2.1 _ hOccMem (by decide : (1#64 &&& 3#64) = 1#64)
  obtain ⟨e, eV, he⟩ := liveExpr_of_liveCInfo_w hci
  refine ⟨e, eV, st, rest, ed.mem st witEnvRaw ⋆ td.mem st witStRaw witRt 0#64 witEnvRaw, m,
    he, by framecalc using hm, ?_⟩
  exact witLeafStructRealC0Γ_has_expr_check_structural _ _ _ _
    ⟨st, rest, eV, ed.mem st witEnvRaw ⋆ td.mem st witStRaw witRt 0#64 witEnvRaw,
     he, by framecalc using hm, fun _ _ hm' => hm'⟩

/-- **Master `0`-Hypothesis Witness 2 (`wit_level_check_with_vis_safe_zero_hyp`,
`isForall = false`!):** concrete finite `Mem 64` inhabiting `MultiHeapInv`, an empty `LkLeafHmap`
at `vis = witStRaw + 40#64`, `lkHeapObjsMem`, and `LiveLevelIn st.1 1#64 .zero`, executing
**REAL COMPILED `lk_level_check_with_vis.body`** inside `witLeafStructRealC0Γ` (`0` mocks,
`XPost := False`)! -/
theorem wit_level_check_with_vis_safe_zero_hyp :
    ∃ (H : LkHeapMap) (addrs : List (BitVec 64)) (regs : List RegionEntry)
      (liveBase : AllocMap) (sVis : LkLeafHmap liveBase) (R : Mem 64 → Prop) (m : Mem 64),
      LiveLevelIn H 1#64 .zero ∧
      (MultiHeapInv witRt regs sVis.live ⋆ sVis.mem (witStRaw + 40#64) ⋆
       lkHeapObjsMem H addrs ⋆ R) m ∧
      witLeafStructRealC0Γ "lk_level_check_with_vis" [i64, i64, i64, i64, i64] [i64]
        (witRt, 0#64, witStRaw + 40#64, 1#64, 0#64, ()) m
        (fun (_, ()) m' =>
          ∃ (regs' : List RegionEntry) (sVis' : LkLeafHmap liveBase),
            (MultiHeapInv witRt regs' sVis'.live ⋆ sVis'.mem (witStRaw + 40#64) ⋆
             lkHeapObjsMem H addrs ⋆ R) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pMut, pAxDecl, pSlots, st, m, _, _, _, _, _, _, _, _, hm⟩ :=
    wit_stepSafe_delCap16_quotInitFalse_zero_hyp
  have hm0 : (lkDecodeModel.inv witRt st
        (bagAdd (witEnvData pSlots pAxDecl 0#32).bag
          (bagAdd (LkDecodeTcStateData.init 1#64
            (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
            (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
      ((witEnvData pSlots pAxDecl 0#32).mem st witEnvRaw ⋆
       (LkDecodeTcStateData.init 1#64
         (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st witStRaw witRt 0#64
         witEnvRaw)) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hm2⟩ := sep_iff.mp hm0
  have hmAll : (w.mem ⋆ ((witEnvData pSlots pAxDecl 0#32).mem st witEnvRaw ⋆
      (LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st witStRaw witRt 0#64
        witEnvRaw)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hm2⟩
  let sVis : LkLeafHmap w.live := LkLeafHmap.empty w.live
  have hVisPair : ∀ mX,
      (LkDecodeExprMapData.empty.mem st (witStRaw + 40#64) ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 64#64)) mX →
      (sVis.mem (witStRaw + 40#64) ⋆
       (cell64 (witStRaw + 72#64) 0#64 ⋆ cell64 (witStRaw + 80#64) 0#64)) mX := by
    intro mX hmX
    obtain ⟨mA, mB, huX, hdX, hA, hB⟩ := sep_iff.mp hmX
    dsimp only [LkDecodeExprMapData.mem, LkDecodeExprMapData.empty] at hA hB
    simp only [↓reduceIte] at hA hB
    have hmAB : (lkExprMapMem (witStRaw + 40#64) 0#64 0#64 0#64 ⋆
        lkExprMapMem (witStRaw + 64#64) 0#64 0#64 0#64) mX :=
      sep_iff.mpr ⟨mA, mB, huX, hdX, hA.2.2, hB.2.2⟩
    dsimp only [lkExprMapMem, sVis, LkLeafHmap.mem, LkLeafHmap.empty, lkHmapHdrMem,
      lkSlot24BufFoot] at hmAB ⊢
    simp only [↓reduceIte, sep_emp]
    have h40 : witStRaw + 40#64 + 8#64 = witStRaw + 48#64 := by decide
    have h48 : witStRaw + 40#64 + 16#64 = witStRaw + 56#64 := by decide
    have h56 : witStRaw + 40#64 + 24#64 = witStRaw + 64#64 := by decide
    have h64 : witStRaw + 64#64 + 8#64 = witStRaw + 72#64 := by decide
    have h72 : witStRaw + 64#64 + 16#64 = witStRaw + 80#64 := by decide
    rw [h40, h48, h64, h72] at hmAB
    rw [h40, h48, h56]
    framecalc using hmAB
  have hmSplit : ((LkDecodeExprMapData.empty.mem st (witStRaw + 40#64) ⋆
      LkDecodeExprMapData.empty.mem st (witStRaw + 64#64)) ⋆
      (MultiHeapInv witRt w.regs w.live ⋆ lkHeapObjsMem st.1 w.addrs ⋆
       lkRtMetaMem witRt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆
       (witEnvData pSlots pAxDecl 0#32).mem st witEnvRaw ⋆
       cell64 witStRaw witRt ⋆ cell64 (witStRaw + 8#64) 0#64 ⋆
       cell64 (witStRaw + 16#64) witEnvRaw ⋆
       lkNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 88#64) ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 112#64) ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 136#64) ⋆
       LkDecodeExprPsetData.empty.mem st (witStRaw + 160#64) ⋆
       LkDecodeExprPsetData.empty.mem st (witStRaw + 184#64) ⋆
       cell64 (witStRaw + 208#64) (lkTcEnvVerTag witEnvRaw 0#64))) m := by
    dsimp only [LkDecodeZoneData.mem, LkDecodeTcStateData.mem, LkDecodeTcStateData.init] at hmAll
    framecalc using hmAll
  have hmVis0 := sep_mono hVisPair hmSplit
  have hvisMem : (MultiHeapInv witRt w.regs sVis.live ⋆ sVis.mem (witStRaw + 40#64) ⋆
      lkHeapObjsMem st.1 w.addrs ⋆
      (cell64 (witStRaw + 72#64) 0#64 ⋆ cell64 (witStRaw + 80#64) 0#64 ⋆
       lkRtMetaMem witRt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆
       (witEnvData pSlots pAxDecl 0#32).mem st witEnvRaw ⋆
       cell64 witStRaw witRt ⋆ cell64 (witStRaw + 8#64) 0#64 ⋆
       cell64 (witStRaw + 16#64) witEnvRaw ⋆
       lkNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 88#64) ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 112#64) ⋆
       LkDecodeExprMapData.empty.mem st (witStRaw + 136#64) ⋆
       LkDecodeExprPsetData.empty.mem st (witStRaw + 160#64) ⋆
       LkDecodeExprPsetData.empty.mem st (witStRaw + 184#64) ⋆
       cell64 (witStRaw + 208#64) (lkTcEnvVerTag witEnvRaw 0#64))) m := by
    have hsl : sVis.live = w.live := by
      simp [sVis, LkLeafHmap.live, LkLeafHmap.empty]
    rw [hsl]
    framecalc using hmVis0
  refine ⟨st.1, w.addrs, w.regs, w.live, sVis, _, m, rfl, hvisMem, ?_⟩
  exact witLeafStructRealC0Γ_has_level_check_with_vis _ _ _ _
    ⟨by decide, by decide, rfl, st.1, w.addrs, .zero, w.regs, w.live, sVis, _,
     fun p o ho => (w.domH p).mp ⟨o, ho⟩,
     fun p o ho => (w.objWf p o (Or.inl ho)).2.2.2.2.2.2.1,
     rfl, hvisMem, fun _ regs' sVis' _ hm' => ⟨regs', sVis', hm'⟩⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``witLeafStructRealC0Γ_has_level_check_with_vis,
             ``witLeafStructRealC0Γ_has_expr_check_structural,
             ``wit_expr_check_structural_safe_zero_hyp,
             ``wit_level_check_with_vis_safe_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 lkExprCheckStructuralSafeSpec_hStSafe
#assert_std3 witLeafStructTopFns
#assert_std3 witLeafStructRealC0Γ
#assert_std3 witLeafStructRealC0Γ_has_level_check_with_vis
#assert_std3 witLeafStructRealC0Γ_has_expr_check_structural
#assert_std3 wit_expr_check_structural_safe_zero_hyp
#assert_std3 wit_level_check_with_vis_safe_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructWitness
