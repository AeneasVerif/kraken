/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Layer 1 `Std3CleanCache` WPs (`SingleFile/FullWpL1Clean`)

Architecture-free (`0` ISA imports, `0` `Core.Cert`/`Env.Cert` imports,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

Proves the canonical Layer 1 WP for `lk_env_update_clean_single` (called by
`lean__env_store_const` when `check != 0u` after `WT43`'s `[STD3-CLEAN-CACHE]` addition) on a
safe non-`Quot` `Defn` whose type and value are `Sort` expressions over `Level.zero` /
`Level.succ Level.zero` stored in a 16-slot local `LkEnv`:
- `sfCanonΓL1_has_cinfo_lparams`, `sfCanonΓL1_has_cinfo_type`,
- `sfCanonΓL1_has_env_clean_valid`, `sfCanonΓL1_has_env_set_entry_clean`,
- `sfCanonΓL1_has_sc_str_eq_packed_neSz`, `sfCanonΓL1_has_sc_std_quot_tag_nonQuot`,
- `sfCanonΓL1_has_sc_cinfo_is_safe_defn`, `sfCanonΓL1_has_sc_env_find_local_self16`,
- `sfCanonΓL1_has_sc_name_list_ok_nil`, `sfCanonΓL1_has_sc_cinfo_names_ok_defnNil`,
- `sfCanonΓL1_has_sc_level_closed_01`, `sfCanonΓL1_has_sc_expr_deps_clean_sort01`,
- `sfCanonΓL1_has_env_update_clean_single_defnSort01`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check hiding
  sfCanonΓL1_has_obj_tag sfCanonΓL1_has_ctor_get
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Clean leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem sf_sc_erase_insert_eq {A : AllocMap} {p : BitVec 64} {c : Nat}
    (h : A p = none) : AllocMap.erase (AllocMap.insert A p c) p = A := by
  funext q; unfold AllocMap.erase AllocMap.insert; split <;> simp_all

/-! ## 1. Sublist & Memory Helpers -/

private theorem lkStd3Clean_sub_rtCoreEnv {core decl sc : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hDecl : List.Sublist decl lkDecl_fns)
    (hSc : List.Sublist sc lkStd3CleanCache_fns) :
    List.Sublist ((core ++ decl) ++ sc) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hPre : List.Sublist (core ++ decl)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    (hCore.append hDecl).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem sfClean_has_of_sub (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtCoreEnv_fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hNoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split hSub
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
    simpa only [List.map_nil, List.nil_append, List.append_nil] using hc
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hfWf hcalls hNoInd hxf hWp

private theorem sf_sc_flags_sub {fs : List Fn} (h : List.Sublist fs lkStd3CleanFlags_fns) :
    List.Sublist fs lkStd3CleanCache_fns := by
  dsimp only [lkStd3CleanCache_fns]
  exact h.trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem sf_sc_parts_sub {f1 f2 f3 : List Fn}
    (h1 : List.Sublist f1 lkStd3CleanFlags_fns)
    (h2 : List.Sublist f2 lkStd3CleanAxiom_fns)
    (h3 : List.Sublist f3 lkStd3CleanCheck_fns) :
    List.Sublist ((f1 ++ f2) ++ f3) lkStd3CleanCache_fns := by
  dsimp only [lkStd3CleanCache_fns]; exact (h1.append h2).append h3

private theorem sf_sc_region8_to_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  obtain ⟨vs, hlen, hvs⟩ := sf_region_split_u64s (base := a) (n := 1) (by decide) hm
  rcases vs with _ | ⟨v0, _ | _⟩ <;> simp at hlen
  simp only [array64] at hvs; exact ⟨v0, by framecalc using hvs⟩

private theorem sf_sc_region32_to_4cells {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 32 ⋆ R) m) :
    ∃ v0 v1 v2 v3 : BitVec 64,
      (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆
       cell64 (a + 24#64) v3 ⋆ R) m := by
  obtain ⟨vs, hlen, hvs⟩ := sf_region_split_u64s (base := a) (n := 4) (by decide) hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [array64, BitVec.add_assoc] at hvs
  exact ⟨v0, v1, v2, v3, by framecalc using hvs⟩

private theorem sf_sc_hmapHdr_to_region {vis : BitVec 64} {vCap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hv : 32 ≤ vCap) (hfit : vCap ≤ 2 ^ 64)
    (hm : (lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆ R) m) :
    (region vis vCap ⋆ R) m := by
  have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
      (region (vis + 32#64) (vCap - 32) ⋆ R)) m := by
    unfold lkHmapHdrMem at hm; simp only [array64, BitVec.add_assoc]; framecalc using hm
  have hr32 := sf_array64_to_region (by simp) h4
  have hmrg := sf_region_merge (a := vis) (n₁ := 32) (n₂ := vCap - 32)
    (by omega) (m := m) (by framecalc using hr32)
  rw [show 32 + (vCap - 32) = vCap by omega] at hmrg; framecalc using hmrg

private theorem sf_sc_cell64_to_region {p v : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hc : 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 p v ⋆ region (p + 8#64) (cap - 8) ⋆ R) m) :
    (region p cap ⋆ R) m := by
  have h1 : (array64 p [v] ⋆ (region (p + 8#64) (cap - 8) ⋆ R)) m := by
    simp only [array64]; framecalc using hm
  have hr8 := sf_array64_to_region (by simp) h1
  have hmrg := sf_region_merge (a := p) (n₁ := 8) (n₂ := cap - 8)
    (by omega) (m := m) (by framecalc using hr8)
  rw [show 8 + (cap - 8) = cap by omega] at hmrg; framecalc using hmrg

private theorem sf_sc_pair64_to_region {p v0 v1 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hc : 16 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ region (p + 16#64) (cap - 16) ⋆ R) m) :
    (region p cap ⋆ R) m := by
  have h2 : (array64 p [v0, v1] ⋆ (region (p + 16#64) (cap - 16) ⋆ R)) m := by
    simp only [array64]; framecalc using hm
  have hr16 := sf_array64_to_region (by simp) h2
  have hmrg := sf_region_merge (a := p) (n₁ := 16) (n₂ := cap - 16)
    (by omega) (m := m) (by framecalc using hr16)
  rw [show 16 + (cap - 16) = cap by omega] at hmrg; framecalc using hmrg

/-! ## 2. `lk_cinfo_lparams` & `lk_cinfo_type` in `sfCanonΓL1` -/

theorem sfCanonΓL1_has_cinfo_lparams (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) := by
  have hCv := sfCanonΓL1_has_cinfo_to_cval ro hnd
  have hLp := sfCanonΓL1_has_cval_lparams ro hnd
  have hD : List.Sublist ([lk_cval_lparams, lk_cinfo_to_cval] ++ [lk_cinfo_lparams]) lkDecl_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_cval_lparams", "lk_cinfo_to_cval", "lk_cinfo_lparams"] : List Sym).contains f.name) rfl
  exact sfClean_has_of_sub ro hnd (callees := [lk_cval_lparams, lk_cinfo_to_cval])
    (f := lk_cinfo_lparams)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv (List.nil_sublist _) hD (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil] using h)
    (by t_kernel_rfl) lk_cinfo_lparams_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_lparams_wp _ hCv hLp xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2) := by
  have hCv := sfCanonΓL1_has_cinfo_to_cval ro hnd
  have hTy := sfCanonΓL1_has_cval_type ro hnd
  have hD : List.Sublist ([lk_cval_type, lk_cinfo_to_cval] ++ [lk_cinfo_type]) lkDecl_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_cval_type", "lk_cinfo_to_cval", "lk_cinfo_type"] : List Sym).contains f.name) rfl
  exact sfClean_has_of_sub ro hnd (callees := [lk_cval_type, lk_cinfo_to_cval])
    (f := lk_cinfo_type)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv (List.nil_sublist _) hD (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil] using h)
    (by t_kernel_rfl) lk_cinfo_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_cinfo_type_wp _ hCv hTy xs m Q _ hs)

/-! ## 3. O(1) Flag & 16-Slot Clean-Bit WPs (`lk_env_clean_valid`, `lk_env_set_entry_clean`) -/

@[expose] def sfEnvCleanValidSpec : Spec [i64] [i32] :=
  fun (env, ()) m Q _ =>
    env ≠ 0#64 ∧
    ∃ (qi : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) qi ⋆ cell64 (env + 48#64) 0#64 ⋆ R) m ∧
      Q (if (qi &&& 256#32) ≠ 0#32 then 1#32 else 0#32, ()) m

theorem sfCanonΓL1_has_env_clean_valid (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_clean_valid" sfEnvCleanValidSpec := by
  have hSc : List.Sublist [lk_env_clean_valid] lkStd3CleanCache_fns :=
    sf_sc_flags_sub (list_sublist_of_filter_eq (fun f => f.name == "lk_env_clean_valid") rfl)
  refine sfClean_has_of_sub ro hnd (callees := []) (f := lk_env_clean_valid)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv (List.nil_sublist _) (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil] using h)
    (by t_kernel_rfl) lk_env_clean_valid_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨env, ⟨⟩⟩ m Q ⟨henv, qi, R, hm, hQ⟩
  dsimp [lk_env_clean_valid]; unfold Func.wp lk_env_clean_valid_body
  by_cases hq : (qi &&& 256#32) = 0#32
  · simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte] at hQ
    sym => fsteps
  · simp only [hq, ne_eq, not_false_eq_true, ↓reduceIte] at hQ
    sym => fsteps

/-- 1-probe `lk_env_set_entry_clean` spec on a 16-slot local `LkEnv` hitting `es[h & 15]` directly
by pointer equality (`es[idx].name = nm`). -/
@[expose] def sfEnvSetEntryCleanSelf16Spec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, env, nm, ()) m Q _ =>
    env ≠ 0#64 ∧ nm ≠ 0#64 ∧ isTaggedScalar nm = false ∧
    ∃ (es : BitVec 64) (slots : List LkEnvSlot) (len tombs ver upGen nmHash st0 ci : BitVec 64)
      (qi tl : BitVec 32) (R : Mem 64 → Prop),
      es ≠ 0#64 ∧ (qi &&& 256#32) ≠ 0#32 ∧ slots.length = 16 ∧
      (st0 &&& 3#64) = 1#64 ∧
      (slots.getD (nmHash &&& 15#64).toNat LkEnvSlot.empty) = ⟨nm, nmHash, ci, st0⟩ ∧
      (lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
       lkEnvSlots es slots ⋆ cell64 (nm + 24#64) nmHash ⋆ R) m ∧
      ∀ m',
        (lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
         lkEnvSlots es (slots.set (nmHash &&& 15#64).toNat
           ⟨nm, nmHash, ci, st0 ||| 0x100000000#64⟩) ⋆ cell64 (nm + 24#64) nmHash ⋆ R) m' →
        Q (1#32, ()) m'

theorem sfCanonΓL1_has_env_set_entry_clean (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_set_entry_clean" sfEnvSetEntryCleanSelf16Spec := by
  have hCv := sfCanonΓL1_has_env_clean_valid ro hnd
  have hHash := sfCanonΓL1_has_name_hash ro hnd
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanCache_fns :=
    sf_sc_flags_sub (list_sublist_of_filter_eq (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean") rfl)
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_name_hash, lk_name_eq, lk_env_clean_valid]) (f := lk_env_set_entry_clean)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_env_set_entry_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨henv, hnm, hnsNm, es, slots, len, tombs, ver, upGen, nmHash,
    st0, ci, qi, tl, R, hes, hqi, hslen, hst1, hget, hm, hK⟩
  dsimp [lk_env_set_entry_clean]; unfold Func.wp lk_env_set_entry_clean_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCv; dsimp only [vals, Arg.val, sfEnvCleanValidSpec]
    refine ⟨henv, qi, _, by unfold lkEnvFullMem lkEnvStructMem at hm; framecalc using hm, ?_⟩
    rw [ite_eq_left hqi]
    have hmUnf : (cell64 env es ⋆ cell64 (env + 8#64) 16#64 ⋆
        cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
        cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
        cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) 0#64 ⋆
        cell64 (env + 56#64) upGen ⋆ lkEnvSlots es slots ⋆ cell64 (nm + 24#64) nmHash ⋆ R) m := by
      unfold lkEnvFullMem lkEnvStructMem at hm; framecalc using hm
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkNameHashSpec]
      rw [ite_eq_right (by simp [hnsNm])]
      refine ⟨nmHash, _, by framecalc using hm, ?_⟩
      let idx := nmHash &&& 15#64
      have hidxLt : idx.toNat < slots.length := by
        dsimp only [idx]; rw [sf_bv64_and15_toNat, hslen]; omega
      have hmul : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
        have : idx.toNat * 32 < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat]
      have hslotEq : slots[idx.toNat]'hidxLt = ⟨nm, nmHash, ci, st0⟩ := by
        have := hget; rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt,
          Option.getD_some] at this
      have hsp := lkEnvSlots_split es slots idx.toNat hidxLt
      have hmSp : (LkEnvSlot.atPtr (es + idx * 32#64) ⟨nm, nmHash, ci, st0⟩ ⋆
          (lkEnvSlots es (slots.take idx.toNat) ⋆
           lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
             (slots.drop (idx.toNat + 1)) ⋆
           lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
           cell64 (nm + 24#64) nmHash ⋆ R)) m := by
        rw [hsp, hslotEq, ← hmul] at hm; framecalc using hm
      unfold LkEnvSlot.atPtr at hmSp
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64, i64]) (α := Unit)
          (fun _ => (idx, 0#64, ())) (fun _ => 0)
          (fun _ => True) (fun _ => Eq m) emp
          (fun _L hL => by
            dsimp only [wp, vals, Arg.val]
            exact hL () m trivial (by rw [sep_emp]))
          fun _L _ m2 _ hm2 _ => ?_
        rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get]
        sym => fsteps; tactic =>
          rw [lkEnvSlots_set es slots idx.toNat hidxLt, ← hmul]
          unfold LkEnvSlot.atPtr
          have hstOr : st0 ||| 4294967296#64 = st0 ||| 0x100000000#64 := rfl
          rw [hstOr]; framecalc

/-! ## 4. Axiom/Quot-Name & Safe-Decl Check WPs (`lk_sc_str_eq_packed`, `lk_sc_std_quot_tag`,
`lk_sc_cinfo_is_safe_decl`) -/

@[expose] def sfScStrEqPackedNeSzSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (s, sz, _w0, _w1, ()) m Q _ =>
    s ≠ 0#64 ∧ isTaggedScalar s = false ∧ sz ≠ 0#64 ∧ sz.ule 16#64 = true ∧
    ∃ (hStr : LeanObjHdr) (strSz : BitVec 64) (R : Mem 64 → Prop),
      hStr.tag = 249#8 ∧ strSz ≠ sz ∧
      (LeanObjHdr.bytesRep.atPtr s hStr ⋆ cell64 (s + 8#64) strSz ⋆ R) m ∧
      Q (0#32, ()) m

theorem sfCanonΓL1_has_sc_str_eq_packed_neSz (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_str_eq_packed" sfScStrEqPackedNeSzSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hSz := sfCanonΓL1_has_string_size ro hnd
  have hObj : List.Sublist [lk_obj_tag, lk_string_size, lk_string_byte_at] lkObj_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_obj_tag", "lk_string_size", "lk_string_byte_at"] : List Sym).contains f.name) rfl
  have hCore : List.Sublist [lk_obj_tag, lk_string_size, lk_string_byte_at] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hAx : List.Sublist [lk_sc_str_eq_packed] lkStd3CleanAxiom_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_sc_str_eq_packed") rfl
  have hSc : List.Sublist [lk_sc_str_eq_packed] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) hAx (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_obj_tag, lk_string_size, lk_string_byte_at]) (f := lk_sc_str_eq_packed)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_str_eq_packed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨s, sz, w0, w1, ⟨⟩⟩ m Q ⟨hs0, hns, hsz0, hszLe, hStr, strSz, R, htStr, hne, hm, hQ⟩
  dsimp [lk_sc_str_eq_packed]; unfold Func.wp lk_sc_str_eq_packed_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq s).mp hns
  have hgt16 : (16#64 : BitVec 64).ult sz = false := by
    simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at hszLe ⊢
    omega
  have htag32 : hStr.tag.setWidth 32 = 249#32 := by rw [htStr]; rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hStr, _, by framecalc using hm, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
      refine ⟨strSz, _, by framecalc using hm, ?_⟩
      sym => fsteps

@[expose] def sfScStdQuotTagNonQuotSpec : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    nm ≠ 0#64 ∧ isTaggedScalar nm = false ∧
    ∃ (hdr hStr : LeanObjHdr) (seg strSz : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hStr.tag = 249#8 ∧ seg ≠ 0#64 ∧ isTaggedScalar seg = false ∧ strSz ≠ 5#64 ∧
      (LeanObjHdr.bytesRep.atPtr nm hdr ⋆ cell64 (nm + 8#64) 1#64 ⋆
       cell64 (nm + 16#64) seg ⋆
       LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆ R) m ∧
      Q (0#32, ()) m

theorem sfCanonΓL1_has_sc_std_quot_tag_nonQuot (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_std_quot_tag" sfScStdQuotTagNonQuotSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hStr := sfCanonΓL1_has_sc_str_eq_packed_neSz ro hnd
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hAx : List.Sublist [lk_sc_str_eq_packed, lk_sc_name_is_str1, lk_sc_std_quot_tag]
      lkStd3CleanAxiom_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_sc_str_eq_packed", "lk_sc_name_is_str1", "lk_sc_std_quot_tag"] : List Sym).contains
        f.name) rfl
  have hSc : List.Sublist [lk_sc_str_eq_packed, lk_sc_name_is_str1, lk_sc_std_quot_tag]
      lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) hAx (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_str_eq_packed, lk_sc_name_is_str1])
    (f := lk_sc_std_quot_tag)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨nm, ⟨⟩⟩ m Q ⟨hnm0, hnsNm, hdr, hStrH, seg, strSz, R, htag, htStr, hseg0, hnsSeg, hne5,
    hm, hQ⟩
  dsimp [lk_sc_std_quot_tag]; unfold Func.wp lk_sc_std_quot_tag_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq nm).mp hnsNm
  have htag32 : hdr.tag.setWidth 32 = 1#32 := by rw [htag]; rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hnsNm])]
    refine ⟨hdr, _, by framecalc using hm, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨1#64, _, by
        rw [show nm + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = nm + 8#64 by simp]
        framecalc using hm, ?_⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨seg, _, by
        rw [show nm + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = nm + 16#64 by
          rw [BitVec.add_assoc]; rfl]
        framecalc using hm, ?_⟩
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, sfScStrEqPackedNeSzSpec]
        refine ⟨hseg0, hnsSeg, by decide, by decide, hStrH, strSz, _, htStr, hne5,
          by framecalc using hm, ?_⟩
        sym => fsteps

@[expose] def sfScCinfoIsSafeDefnSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, nm, ci, ()) m Q _ =>
    ci ≠ 0#64 ∧ isTaggedScalar ci = false ∧ nm ≠ 0#64 ∧ isTaggedScalar nm = false ∧
    ∃ (hCi hNm hStr : LeanObjHdr) (dv cval seg strSz : BitVec 64) (R : Mem 64 → Prop),
      hCi.tag = 1#8 ∧ dv ≠ 0#64 ∧ isTaggedScalar dv = false ∧
      cval ≠ 0#64 ∧ isTaggedScalar cval = false ∧
      hNm.tag = 1#8 ∧ hStr.tag = 249#8 ∧ seg ≠ 0#64 ∧ isTaggedScalar seg = false ∧ strSz ≠ 5#64 ∧
      (LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
       cell64 (dv + 8#64) cval ⋆ cell (t := i8) (dv + 40#64) 1#8 ⋆
       cell64 (cval + 8#64) nm ⋆
       LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
       cell64 (nm + 16#64) seg ⋆
       LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆ R) m ∧
      Q (1#32, ()) m

theorem sfCanonΓL1_has_sc_cinfo_is_safe_defn (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_is_safe_decl" sfScCinfoIsSafeDefnSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hU8 := sfCanonΓL1_has_ctor_get_u8 ro hnd
  have hQt := sfCanonΓL1_has_sc_std_quot_tag_nonQuot ro hnd
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8] lkObj_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_obj_tag", "lk_ctor_get", "lk_ctor_get_uint8"] : List Sym).contains f.name) rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_name_eq]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hObj hNm
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  have hAx : List.Sublist [lk_sc_std_quot_tag, lk_sc_check_canon_std3_axiom,
      lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_sc_std_quot_tag", "lk_sc_check_canon_std3_axiom",
        "lk_sc_cinfo_is_safe_decl"] : List Sym).contains f.name) rfl
  have hSc : List.Sublist [lk_sc_std_quot_tag, lk_sc_check_canon_std3_axiom,
      lk_sc_cinfo_is_safe_decl] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) hAx (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_name_eq,
      lk_sc_std_quot_tag, lk_sc_check_canon_std3_axiom])
    (f := lk_sc_cinfo_is_safe_decl)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_cinfo_is_safe_decl_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, nm, ci, ⟨⟩⟩ m Q ⟨hci0, hnsCi, hnm0, hnsNm, hCi, hNm, hStr, dv, cval, seg, strSz, R,
    htCi, hdv0, hnsDv, hcv0, hnsCv, htNm, htStr, hseg0, hnsSeg, hne5, hm, hQ⟩
  dsimp [lk_sc_cinfo_is_safe_decl]; unfold Func.wp lk_sc_cinfo_is_safe_decl_body
  have handCi := (isTaggedScalar_false_iff_and1_eq ci).mp hnsCi
  have handDv := (isTaggedScalar_false_iff_and1_eq dv).mp hnsDv
  have handCv := (isTaggedScalar_false_iff_and1_eq cval).mp hnsCv
  have htag32 : hCi.tag.setWidth 32 = 1#32 := by rw [htCi]; rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hnsCi])]
    refine ⟨hCi, _, by framecalc using hm, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨dv, _, by
        rw [show ci + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = ci + 8#64 by simp]
        framecalc using hm, ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨cval, _, by
          rw [show dv + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = dv + 8#64 by simp]
          framecalc using hm, ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨nm, _, by
            rw [show cval + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = cval + 8#64 by simp]
            framecalc using hm, ?_⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hQt; dsimp only [vals, Arg.val, sfScStdQuotTagNonQuotSpec]
            refine ⟨hnm0, hnsNm, hNm, hStr, seg, strSz, _, htNm, htStr, hseg0, hnsSeg, hne5,
              by framecalc using hm, ?_⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
              refine ⟨1#8, _, by
                rw [show dv + 8#64 + (32 : BitVec 32).setWidth 64 = dv + 40#64 by
                  rw [BitVec.add_assoc]; rfl]
                framecalc using hm, ?_⟩
              sym => fsteps

/-! ## 5. Local Env Lookup & Empty-Name-List WPs (`lk_sc_env_find_local`, `lk_sc_name_list_ok`,
`lk_sc_cinfo_names_ok`) -/

@[expose] def sfScEnvFindLocalSelf16Spec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, nm, ()) m Q _ =>
    env ≠ 0#64 ∧ nm ≠ 0#64 ∧ isTaggedScalar nm = false ∧
    ∃ (es : BitVec 64) (slots : List LkEnvSlot) (len tombs ver upGen nmHash st0 ci : BitVec 64)
      (qi tl : BitVec 32) (R : Mem 64 → Prop),
      es ≠ 0#64 ∧ slots.length = 16 ∧ (st0 &&& 3#64) = 1#64 ∧
      (slots.getD (nmHash &&& 15#64).toNat LkEnvSlot.empty) = ⟨nm, nmHash, ci, st0⟩ ∧
      (lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
       lkEnvSlots es slots ⋆ cell64 (nm + 24#64) nmHash ⋆ R) m ∧
      Q (ci, ()) m

theorem sfCanonΓL1_has_sc_env_find_local_self16 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_env_find_local" sfScEnvFindLocalSelf16Spec := by
  have hHash := sfCanonΓL1_has_name_hash ro hnd
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hChk : List.Sublist [lk_sc_env_find_local] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_sc_env_find_local") rfl
  have hSc : List.Sublist [lk_sc_env_find_local] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) (List.nil_sublist _) hChk
    simpa only [List.nil_append, List.append_nil] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_name_hash, lk_name_eq]) (f := lk_sc_env_find_local)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨henv, hnm, hnsNm, es, slots, len, tombs, ver, upGen, nmHash,
    st0, ci, qi, tl, R, hes, hslen, hst1, hget, hm, hQ⟩
  dsimp [lk_sc_env_find_local]; unfold Func.wp lk_sc_env_find_local_body
  have hmUnf : (cell64 env es ⋆ cell64 (env + 8#64) 16#64 ⋆
      cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tombs ⋆
      cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
      cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) 0#64 ⋆
      cell64 (env + 56#64) upGen ⋆ lkEnvSlots es slots ⋆ cell64 (nm + 24#64) nmHash ⋆ R) m := by
    unfold lkEnvFullMem lkEnvStructMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkNameHashSpec]
    rw [ite_eq_right (by simp [hnsNm])]
    refine ⟨nmHash, _, by framecalc using hm, ?_⟩
    let idx := nmHash &&& 15#64
    have hidxLt : idx.toNat < slots.length := by
      dsimp only [idx]; rw [sf_bv64_and15_toNat, hslen]; omega
    have hmul : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
      have : idx.toNat * 32 < 2 ^ 64 := by omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat]
    have hslotEq : slots[idx.toNat]'hidxLt = ⟨nm, nmHash, ci, st0⟩ := by
      have := hget; rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt,
        Option.getD_some] at this
    have hsp := lkEnvSlots_split es slots idx.toNat hidxLt
    have hmSp : (LkEnvSlot.atPtr (es + idx * 32#64) ⟨nm, nmHash, ci, st0⟩ ⋆
        (lkEnvSlots es (slots.take idx.toNat) ⋆
         lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
           (slots.drop (idx.toNat + 1)) ⋆
         lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
         cell64 (nm + 24#64) nmHash ⋆ R)) m := by
      rw [hsp, hslotEq, ← hmul] at hm; framecalc using hm
    unfold LkEnvSlot.atPtr at hmSp
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := Unit)
        (fun _ => (idx, 0#64, ())) (fun _ => 0)
        (fun _ => True) (fun _ => Eq m) emp
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL () m trivial (by rw [sep_emp]))
        fun _L _ m2 _ hm2 _ => ?_
      rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get]
      sym => fsteps

@[expose] def sfScNameListOkNilSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, _env, _blk, _selfNm, nms, ()) m Q _ =>
    nms = 1#64 ∧ Q (1#32, ()) m

theorem sfCanonΓL1_has_sc_name_list_ok_nil (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_list_ok" sfScNameListOkNilSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hObj hNm
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  have hChk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_sc_name_ok" || f.name == "lk_sc_name_list_ok") rfl
  have hSc : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) (List.nil_sublist _) hChk
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_sc_name_ok])
    (f := lk_sc_name_list_ok)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_name_list_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, selfNm, nms, ⟨⟩⟩ m Q ⟨rfl, hQ⟩
  dsimp [lk_sc_name_list_ok]; unfold Func.wp lk_sc_name_list_ok_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i32]) (α := Unit)
      (fun _ => (1#64, 0#32, ())) (fun _ => 0)
      (fun _ => True) (fun _ => Eq m) emp
      (fun _L hL => by
        dsimp only [wp, vals, Arg.val]
        exact hL () m trivial (by rw [sep_emp]))
      fun _L _ m1 _ hm1 _ => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get]
    sym => fsteps

@[expose] def sfScCinfoNamesOkDefnNilSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (_pool, _env, _blk, _nm, ci, ()) m Q _ =>
    isTaggedScalar ci = false ∧
    ∃ (hCi : LeanObjHdr) (dv : BitVec 64) (R : Mem 64 → Prop),
      hCi.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
       cell64 (dv + 32#64) 1#64 ⋆ R) m ∧
      Q (1#32, ()) m

theorem sfCanonΓL1_has_sc_cinfo_names_ok_defnNil (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_names_ok" sfScCinfoNamesOkDefnNilSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hNl := sfCanonΓL1_has_sc_name_list_ok_nil ro hnd
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hChk : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok, lk_sc_cinfo_names_ok]
      lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_sc_name_ok", "lk_sc_name_list_ok", "lk_sc_cinfo_names_ok"] : List Sym).contains
        f.name) rfl
  have hSc : List.Sublist [lk_sc_name_ok, lk_sc_name_list_ok, lk_sc_cinfo_names_ok]
      lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) (List.nil_sublist _) hChk
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_ok, lk_sc_name_list_ok])
    (f := lk_sc_cinfo_names_ok)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_cinfo_names_ok_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, blk, nm, ci, ⟨⟩⟩ m Q ⟨hnsCi, hCi, dv, R, htCi, hm, hQ⟩
  dsimp [lk_sc_cinfo_names_ok]; unfold Func.wp lk_sc_cinfo_names_ok_body
  have htag32 : hCi.tag.setWidth 32 = 1#32 := by rw [htCi]; rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hnsCi])]
    refine ⟨hCi, _, by framecalc using hm, ?_⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨dv, _, by
      rw [show ci + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = ci + 8#64 by simp]
      framecalc using hm, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨1#64, _, by
        rw [show dv + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = dv + 32#64 by
          rw [BitVec.add_assoc]; rfl]
        framecalc using hm, ?_⟩
      apply wp_call_of_spec; apply hNl; dsimp only [vals, Arg.val, sfScNameListOkNilSpec]
      exact ⟨rfl, by sym => fsteps⟩

/-! ## 6. Closed-Level & Sort-Expr WPs (`lk_sc_level_closed`, `lk_sc_expr_deps_clean`) -/

@[expose] def sfScLevelClosed01Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, lv, _lps, ()) m Q _ =>
    if lv = 1#64 then
      Q (1#32, ()) m
    else
      lv ≠ 0#64 ∧ isTaggedScalar lv = false ∧
      ∃ (regs : List RegionEntry) (live : AllocMap) (hLv : LeanObjHdr) (R : Mem 64 → Prop),
        hLv.tag = 1#8 ∧ ¬ MultiMayOom regs 256 ∧
        (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr lv hLv ⋆
         cell64 (lv + 8#64) 1#64 ⋆ R) m ∧
        ∀ regs' m', SameRegionsGeom regs regs' →
          (MultiHeapInv rt regs' live ⋆ LeanObjHdr.bytesRep.atPtr lv hLv ⋆
           cell64 (lv + 8#64) 1#64 ⋆ R) m' →
          Q (1#32, ()) m'

theorem sfCanonΓL1_has_sc_level_closed_01 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_level_closed" sfScLevelClosed01Spec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f =>
      (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc,
      lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hMh hObj (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  have hChk : List.Sublist [lk_sc_name_in_list, lk_sc_level_closed] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_sc_name_in_list" || f.name == "lk_sc_level_closed") rfl
  have hSc : List.Sublist [lk_sc_name_in_list, lk_sc_level_closed] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) (List.nil_sublist _) hChk
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_sc_name_in_list])
    (f := lk_sc_level_closed)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_level_closed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, lv, lps, ⟨⟩⟩ m Q hs
  change Post [i32] at Q
  dsimp [lk_sc_level_closed]; unfold Func.wp lk_sc_level_closed_body
  dsimp only [sfScLevelClosed01Spec] at hs
  by_cases hlv1 : lv = 1#64
  · rw [ite_eq_left hlv1] at hs; subst hlv1; sym => fsteps
  · rw [ite_eq_right hlv1] at hs
    rcases hs with ⟨hlv0, hnsLv, regs, live, hLv, R, htLv, hno256, hm, hK⟩
    have handLv := (isTaggedScalar_false_iff_and1_eq lv).mp hnsLv
    have htag32 : hLv.tag.setWidth 32 = 1#32 := by rw [htLv]; rfl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs, live, LeanObjHdr.bytesRep.atPtr lv hLv ⋆ cell64 (lv + 8#64) 1#64 ⋆ R,
        by framecalc using hm, fun sraw m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, _⟩ | ⟨regs1, sCap, hg1, hsNe, _, hsGe, hsCapEq, _, _, _,
        hnoneS, hm1⟩
      · exact absurd hoom hno256
      have hsGe8 : 8 ≤ sCap := by change 256 ≤ sCap at hsGe; omega
      have hsLe2048 : sCap ≤ 2048 := by rw [hsCapEq]; exact sfAllocCap_le_2048 (by decide)
      have hsFit : sCap ≤ 2 ^ 64 := by omega
      have hsSp := sf_region_split (a := sraw) (n₁ := 8) (n₂ := sCap - 8)
        (by omega) (m := m1) (by rw [show 8 + (sCap - 8) = sCap by omega]; framecalc using hm1)
      obtain ⟨v0, hm1c⟩ := sf_sc_region8_to_cell64 (a := sraw) (m := m1) (by framecalc using hsSp)
      sym => fsteps_nogrp; ftactic =>
        rename_i hm2
        rintro ⟨_Jexit, ⟨⟩⟩ ⟨hJexit, _⟩
        sym => fsteps_nogrp; ftactic =>
          let F2 : Mem 64 → Prop :=
            region (sraw + 8#64) (sCap - 8) ⋆
            MultiHeapInv rt regs1 (AllocMap.insert live sraw sCap) ⋆
            LeanObjHdr.bytesRep.atPtr lv hLv ⋆ cell64 (lv + 8#64) 1#64 ⋆ R
          refine wp_while_record (ts := [i64, i64, i64, i64, i32]) (α := Nat)
            (fun n => if n = 2 then (32#64, sraw, 1#64, 0#64, 1#32, ())
                      else if n = 1 then (32#64, sraw, 1#64, 1#64, 1#32, ())
                      else (32#64, sraw, 0#64, 2#64, 1#32, ()))
            (fun n => n)
            (fun n => n ≤ 2)
            (fun n => if n = 2 then cell64 sraw lv ⋆ F2
                      else cell64 sraw 1#64 ⋆ F2) emp
            (fun _L hL => by
              dsimp only [wp, vals, Arg.val]
              exact hL 2 _ (by decide)
                (by simp only [↓reduceIte]; dsimp only [F2]; rw [sep_emp]; framecalc using hm2))
            fun _L n ml hn hml ih => ?_
          rw [sep_emp] at hml; dsimp only [Blocks.get]
          rcases (show n = 2 ∨ n = 1 ∨ n = 0 by omega) with rfl | rfl | rfl
          · simp only [↓reduceIte] at hml ⊢
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by simp [hnsLv])]
              refine ⟨hLv, _, by dsimp only [F2] at hml; framecalc using hml, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨1#64, _, by
                  rw [show lv + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = lv + 8#64 by simp]
                  dsimp only [F2] at hml; framecalc using hml, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rename_i hm3
                  exact ih 1 _ (by decide) (by decide)
                    (by simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
                        rw [sep_emp]; framecalc using hm3)
          · simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte] at hml ⊢
            sym => fsteps_nogrp; ftactic =>
              exact ih 0 ml (by decide) (by decide)
                (by simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
                    rw [sep_emp]; framecalc using hml)
          · simp only [show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide,
              ↓reduceIte] at hml ⊢
            clear ih
            have hRegS : (region sraw sCap ⋆
                (MultiHeapInv rt regs1 (AllocMap.insert live sraw sCap) ⋆
                 LeanObjHdr.bytesRep.atPtr lv hLv ⋆ cell64 (lv + 8#64) 1#64 ⋆ R)) ml :=
              sf_sc_cell64_to_region hsGe8 hsFit (by dsimp only [F2] at hml; framecalc using hml)
            sym => fsteps_nogrp; ftactic =>
              apply hJexit; clear hJexit
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
                refine ⟨regs1, AllocMap.insert live sraw sCap,
                  LeanObjHdr.bytesRep.atPtr lv hLv ⋆ cell64 (lv + 8#64) 1#64 ⋆ R, ?_⟩
                rw [ite_eq_right hsNe]
                refine ⟨sCap, by simp [AllocMap.insert], by framecalc using hRegS,
                  fun regs2 m4 hg2 hm4 => ?_⟩
                rw [sf_sc_erase_insert_eq hnoneS] at hm4
                sym => fsteps; tactic =>
                  exact hK regs2 m4 (sf_geom_trans hg1 hg2) (by framecalc using hm4)

@[expose] def sfScLv01Mem (lv : BitVec 64) (hLv : LeanObjHdr) : Mem 64 → Prop :=
  if lv = 1#64 then emp else LeanObjHdr.bytesRep.atPtr lv hLv ⋆ cell64 (lv + 8#64) 1#64

@[expose] def sfScExprDepsCleanSort01Spec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, e, _lps, _blk, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (hE hLv : LeanObjHdr) (lv : BitVec 64)
      (R : Mem 64 → Prop),
      hE.tag = 3#8 ∧ SfHeapBudget1 regs live 3 ∧
      (lv ≠ 1#64 → lv ≠ 0#64 ∧ isTaggedScalar lv = false ∧ hLv.tag = 1#8) ∧
      (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
       cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLv ⋆ R) m ∧
      ∀ regs' m', SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
         cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLv ⋆ R) m' →
        Q (1#32, ()) m'

theorem sfCanonΓL1_has_sc_expr_deps_clean_sort01 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_deps_clean" sfScExprDepsCleanSort01Spec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hHi := sfCanonΓL1_has_hmap_init ro hnd
  have hHd := sfCanonΓL1_has_hmap_destroy ro hnd
  have hHg := sfCanonΓL1_has_hmap_get_or ro hnd
  have hLv := sfCanonΓL1_has_sc_level_closed_01 ro hnd
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f =>
      (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      Runtime.HashMap.lkHashMap_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_hmap_init", "lk_hmap_destroy", "lk_hmap_get_or", "lk_hmap_insert"] : List Sym).contains
        f.name) rfl
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc,
      lk_obj_tag, lk_ctor_get, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hMh hObj (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hHm (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  have hChk : List.Sublist [lk_sc_name_ok, lk_sc_level_closed, lk_sc_level_list_closed,
      lk_sc_expr_deps_clean] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_sc_name_ok", "lk_sc_level_closed", "lk_sc_level_list_closed",
        "lk_sc_expr_deps_clean"] : List Sym).contains f.name) rfl
  have hSc : List.Sublist [lk_sc_name_ok, lk_sc_level_closed, lk_sc_level_list_closed,
      lk_sc_expr_deps_clean] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub (List.nil_sublist _) (List.nil_sublist _) hChk
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
      lk_sc_name_ok, lk_sc_level_closed, lk_sc_level_list_closed])
    (f := lk_sc_expr_deps_clean)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore (List.nil_sublist _) hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_sc_expr_deps_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, env, e, lps, blk, ⟨⟩⟩ m Q
    ⟨hrt, henv, he0, hnsE, regs, live, hE, hLvH, lv, R, htE, hbud, hlvProp, hm, hK⟩
  change Post [i32] at Q
  dsimp [lk_sc_expr_deps_clean]; unfold Func.wp lk_sc_expr_deps_clean_body
  have handE := (isTaggedScalar_false_iff_and1_eq e).mp hnsE
  have htag32 : hE.tag.setWidth 32 = 3#32 := by rw [htE]; rfl
  have hno32 : ¬ MultiMayOom regs 32 :=
    sfHeapBudget1_not_multiMayOom (m := m)
      (R := LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLvH ⋆ R)
      (by framecalc using hm) hbud (by decide)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs, live,
      LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLvH ⋆ R,
      by framecalc using hm, fun vis m1 hres1 => ?_⟩
    rcases hres1 with ⟨rfl, hoom, _⟩ | ⟨regs1, vCap, hg1, hvNe, _, hvGe, hvCapEq, _, _, _,
      hnoneV, hm1⟩
    · exact absurd hoom hno32
    have hvGe32 : 32 ≤ vCap := hvGe
    have hvLe2048 : vCap ≤ 2048 := by rw [hvCapEq]; exact sfAllocCap_le_2048 (by decide)
    have hvFit : vCap ≤ 2 ^ 64 := by omega
    have hbud1 : SfHeapBudget1 regs1 (AllocMap.insert live vis vCap) 2 :=
      sfHeapBudget1_alloc_small hbud hg1 hvLe2048
    have hspV := sf_region_split (a := vis) (n₁ := 32) (n₂ := vCap - 32)
      (by omega) (m := m1) (by rw [show 32 + (vCap - 32) = vCap by omega]; framecalc using hm1)
    obtain ⟨v0, v1, v2, v3, hm1v⟩ :=
      sf_sc_region32_to_4cells (a := vis) (m := m1) (by framecalc using hspV)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHi; dsimp only [vals, Arg.val, lkHmapInitSpec]
      refine ⟨v0, v1, v2, v3,
        region (vis + 32#64) (vCap - 32) ⋆ MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
        LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLvH ⋆ R,
        by unfold lkHmapHdrMem; framecalc using hm1v, fun m2 hm2 => ?_⟩
      have hno1024 : ¬ MultiMayOom regs1 1024 :=
        sfHeapBudget1_not_multiMayOom (m := m2)
          (R := lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
            LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLvH ⋆ R)
          (by framecalc using hm2) hbud1 (by decide)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
        refine ⟨regs1, AllocMap.insert live vis vCap,
          lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
          LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLvH ⋆ R,
          by framecalc using hm2, fun stk m3 hres2 => ?_⟩
        rcases hres2 with ⟨rfl, hoom, _⟩ | ⟨regs2, sCap, hg2, hsNe, _, hsGe, hsCapEq, _, _, _,
          hnoneS, hm3⟩
        · exact absurd hoom hno1024
        have hsGe16 : 16 ≤ sCap := by change 1024 ≤ sCap at hsGe; omega
        have hsLe2048 : sCap ≤ 2048 := by rw [hsCapEq]; exact sfAllocCap_le_2048 (by decide)
        have hsFit : sCap ≤ 2 ^ 64 := by omega
        have hbud2 : SfHeapBudget1 regs2 (AllocMap.insert (AllocMap.insert live vis vCap) stk sCap)
            1 :=
          sfHeapBudget1_alloc_small hbud1 hg2 hsLe2048
        have hspS := sf_region_split (a := stk) (n₁ := 16) (n₂ := sCap - 16)
          (by omega) (m := m3) (by rw [show 16 + (sCap - 16) = sCap by omega]; framecalc using hm3)
        have hsp8 := sf_region_split (a := stk) (n₁ := 8) (n₂ := 8) (by decide) (m := m3)
          (by framecalc using hspS)
        obtain ⟨s0, hm3a⟩ := sf_sc_region8_to_cell64 (a := stk) (m := m3) (by framecalc using hsp8)
        obtain ⟨s1, hm3b⟩ :=
          sf_sc_region8_to_cell64 (a := stk + 8#64) (m := m3) (by framecalc using hm3a)
        sym => fsteps_nogrp; ftactic =>
          rename_i hm4
          rintro ⟨_Jexit, ⟨⟩⟩ ⟨hJexit, _⟩
          sym => fsteps_nogrp; ftactic =>
            let L2 := AllocMap.insert (AllocMap.insert live vis vCap) stk sCap
            let F4 : Mem 64 → Prop :=
              region (stk + 16#64) (sCap - 16) ⋆
              lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
              LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ sfScLv01Mem lv hLvH ⋆ R
            refine wp_while_record (ts := [i64, i64, i64]) (α := Nat × List RegionEntry)
              (fun p => if p.1 = 1 then (64#64, stk, 1#64, ())
                        else (64#64, stk, 0#64, ()))
              (fun p => p.1)
              (fun p => p.1 ≤ 1 ∧ SameRegionsGeom regs2 p.2)
              (fun p => MultiHeapInv rt p.2 L2 ⋆ cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆ F4) emp
              (fun _L hL => by
                dsimp only [wp, vals, Arg.val]
                exact hL (1, regs2) _ ⟨by dsimp only; decide, sf_geom_refl _⟩
                  (by dsimp only [F4, L2]; rw [sep_emp]; framecalc using hm4))
              fun _L ⟨n, regsW⟩ ml ⟨hn, hgw⟩ hml ih => ?_
            rw [sep_emp] at hml; dsimp only [Blocks.get]
            rcases (show n = 1 ∨ n = 0 by omega) with rfl | rfl
            · simp only [↓reduceIte] at hml ⊢
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hHg; dsimp only [vals, Arg.val, lkHmapGetOrSpec]
                refine ⟨0#64, 0#64, 0#64, 0#64, [], _,
                  fun h => absurd rfl h,
                  by simp only [or_self, ↓reduceIte, sep_emp]; dsimp only [F4] at hml
                     framecalc using hml, ?_⟩
                simp only [or_self, ↓reduceIte, Option.map_none, Option.getD_none]
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by simp [hnsE])]
                  refine ⟨hE, _, by dsimp only [F4] at hml; framecalc using hml, ?_⟩
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨lv, _, by
                      rw [show e + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = e + 8#64 by simp]
                      dsimp only [F4] at hml; framecalc using hml, ?_⟩
                    apply wp_call_of_spec; apply hLv
                    dsimp only [vals, Arg.val, sfScLevelClosed01Spec]
                    by_cases hlv1 : lv = 1#64
                    · rw [ite_eq_left hlv1]
                      sym => fsteps_nogrp; ftactic =>
                        exact ih (0, regsW) ml (by dsimp only; decide) ⟨by dsimp only; decide, hgw⟩
                          (by rw [sep_emp]; exact hml)
                    · rw [ite_eq_right hlv1]
                      obtain ⟨hlv0, hnsLv, htLv⟩ := hlvProp hlv1
                      have hbudW : SfHeapBudget1 regsW L2 1 :=
                        sfHeapBudget1_same hbud2 hgw
                      have hno256W : ¬ MultiMayOom regsW 256 :=
                        sfHeapBudget1_not_multiMayOom (m := ml)
                          (R := cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆ F4)
                          (by framecalc using hml) hbudW (by decide)
                      refine ⟨hlv0, hnsLv, regsW, L2, hLvH,
                        cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                        region (stk + 16#64) (sCap - 16) ⋆
                        lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
                        LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆ R,
                        htLv, hno256W,
                        by dsimp only [F4, sfScLv01Mem] at hml; rw [ite_eq_right hlv1] at hml
                           framecalc using hml,
                        fun regsW' ml' hgw' hml' => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        exact ih (0, regsW') ml' (by dsimp only; decide)
                          ⟨by dsimp only; decide, sf_geom_trans hgw hgw'⟩
                          (by rw [sep_emp]; dsimp only [F4, sfScLv01Mem]; rw [ite_eq_right hlv1]
                              framecalc using hml')
            · simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hml ⊢
              clear ih
              have hRegS : (region stk sCap ⋆
                  (MultiHeapInv rt regsW L2 ⋆
                   lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
                   LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆
                   sfScLv01Mem lv hLvH ⋆ R)) ml :=
                sf_sc_pair64_to_region hsGe16 hsFit (by dsimp only [F4] at hml; framecalc using hml)
              sym => fsteps_nogrp; ftactic =>
                apply hJexit; clear hJexit
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
                  refine ⟨regsW, L2,
                    lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
                    LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆
                    sfScLv01Mem lv hLvH ⋆ R, ?_⟩
                  rw [ite_eq_right hsNe]
                  refine ⟨sCap, by simp [L2], by framecalc using hRegS,
                    fun regs3 m5 hg3 hm5 => ?_⟩
                  rw [show AllocMap.erase L2 stk = AllocMap.insert live vis vCap from
                    sf_sc_erase_insert_eq hnoneS] at hm5
                  apply wp_call_of_spec; apply hHd; dsimp only [vals, Arg.val, lkHmapDestroySpec]
                  refine ⟨regs3, AllocMap.insert live vis vCap, 0#64, 0#64, 0#64, 0#64,
                    region (vis + 32#64) (vCap - 32) ⋆
                    LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆
                    sfScLv01Mem lv hLvH ⋆ R, ?_⟩
                  rw [ite_eq_left rfl]
                  refine ⟨by framecalc using hm5, fun m6 hm6 => ?_⟩
                  have hRegV : (region vis vCap ⋆
                      (MultiHeapInv rt regs3 (AllocMap.insert live vis vCap) ⋆
                       LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆
                       sfScLv01Mem lv hLvH ⋆ R)) m6 :=
                    sf_sc_hmapHdr_to_region hvGe32 hvFit (by framecalc using hm6)
                  apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val, c0MheapFreeSpec]
                  refine ⟨regs3, AllocMap.insert live vis vCap,
                    LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) lv ⋆
                    sfScLv01Mem lv hLvH ⋆ R, ?_⟩
                  rw [ite_eq_right hvNe]
                  refine ⟨vCap, by simp [AllocMap.insert], by framecalc using hRegV,
                    fun regs4 m7 hg4 hm7 => ?_⟩
                  rw [sf_sc_erase_insert_eq hnoneV] at hm7
                  sym => fsteps; tactic =>
                    exact hK regs4 m7
                      (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hgw
                        (sf_geom_trans hg3 hg4))))
                      (by framecalc using hm7)

/-! ## 7. Complete `lk_env_update_clean_single` WP for `def P0 : Sort 1 := Sort 0` -/

@[expose] def sfEnvUpdateCleanSingleDefnSort01Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, ci, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ ci ≠ 0#64 ∧ isTaggedScalar ci = false ∧
    ∃ (regs : List RegionEntry) (live : AllocMap)
      (es : BitVec 64) (slots : List LkEnvSlot) (len tombs ver upGen : BitVec 64)
      (qi tl : BitVec 32)
      (hCi hNm hStr hTy hVal hLvTy : LeanObjHdr)
      (dv cval nm seg strSz nmHash st0 ty val lvTy : BitVec 64)
      (R : Mem 64 → Prop),
      es ≠ 0#64 ∧ (qi &&& 256#32) ≠ 0#32 ∧ slots.length = 16 ∧
      (st0 &&& 3#64) = 1#64 ∧
      (slots.getD (nmHash &&& 15#64).toNat LkEnvSlot.empty) = ⟨nm, nmHash, ci, st0⟩ ∧
      hCi.tag = 1#8 ∧ dv ≠ 0#64 ∧ isTaggedScalar dv = false ∧
      cval ≠ 0#64 ∧ isTaggedScalar cval = false ∧
      nm ≠ 0#64 ∧ isTaggedScalar nm = false ∧ hNm.tag = 1#8 ∧
      hStr.tag = 249#8 ∧ seg ≠ 0#64 ∧ isTaggedScalar seg = false ∧ strSz ≠ 5#64 ∧
      ty ≠ 0#64 ∧ isTaggedScalar ty = false ∧ hTy.tag = 3#8 ∧
      (lvTy ≠ 1#64 → lvTy ≠ 0#64 ∧ isTaggedScalar lvTy = false ∧ hLvTy.tag = 1#8) ∧
      val ≠ 0#64 ∧ isTaggedScalar val = false ∧ hVal.tag = 3#8 ∧
      SfHeapBudget1 regs live 3 ∧
      (MultiHeapInv rt regs live ⋆
       lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
       lkEnvSlots es slots ⋆
       LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
       cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
       cell (t := i8) (dv + 40#64) 1#8 ⋆
       cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) ty ⋆
       LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
       cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
       LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
       LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆
       sfScLv01Mem lvTy hLvTy ⋆
       LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64 ⋆ R) m ∧
      ∀ regs' m', SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆
         lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
         lkEnvSlots es (slots.set (nmHash &&& 15#64).toNat
           ⟨nm, nmHash, ci, st0 ||| 0x100000000#64⟩) ⋆
         LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
         cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
         cell (t := i8) (dv + 40#64) 1#8 ⋆
         cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) ty ⋆
         LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
         cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
         LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
         LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆
         sfScLv01Mem lvTy hLvTy ⋆
         LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64 ⋆ R) m' →
        Q (1#32, ()) m'

theorem sfCanonΓL1_has_env_update_clean_single_defnSort01 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single"
      sfEnvUpdateCleanSingleDefnSort01Spec := by
  have hCv := sfCanonΓL1_has_env_clean_valid ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hCNm := sfCanonΓL1_has_cinfo_name ro hnd
  have hCLp := sfCanonΓL1_has_cinfo_lparams ro hnd
  have hCTy := sfCanonΓL1_has_cinfo_type ro hnd
  have hFind := sfCanonΓL1_has_sc_env_find_local_self16 ro hnd
  have hSafe := sfCanonΓL1_has_sc_cinfo_is_safe_defn ro hnd
  have hNms := sfCanonΓL1_has_sc_cinfo_names_ok_defnNil ro hnd
  have hDeps := sfCanonΓL1_has_sc_expr_deps_clean_sort01 ro hnd
  have hSet := sfCanonΓL1_has_env_set_entry_clean ro hnd
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hCore : List.Sublist [lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hDecl : List.Sublist [lk_cinfo_name, lk_cinfo_lparams, lk_cinfo_type] lkDecl_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_cinfo_name", "lk_cinfo_lparams", "lk_cinfo_type"] : List Sym).contains f.name) rfl
  have hFl : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanFlags_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean") rfl
  have hAx : List.Sublist [lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_sc_cinfo_is_safe_decl") rfl
  have hChk : List.Sublist [lk_sc_env_find_local, lk_sc_cinfo_names_ok,
      lk_sc_expr_deps_clean, lk_env_update_clean_single] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_sc_env_find_local", "lk_sc_cinfo_names_ok",
        "lk_sc_expr_deps_clean", "lk_env_update_clean_single"] : List Sym).contains f.name) rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean,
      lk_sc_cinfo_is_safe_decl, lk_sc_env_find_local, lk_sc_cinfo_names_ok,
      lk_sc_expr_deps_clean, lk_env_update_clean_single] lkStd3CleanCache_fns := by
    have h := sf_sc_parts_sub hFl hAx hChk
    simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h
  refine sfClean_has_of_sub ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_cinfo_name, lk_cinfo_lparams, lk_cinfo_type,
      lk_env_clean_valid, lk_env_set_entry_clean, lk_sc_cinfo_is_safe_decl,
      lk_sc_env_find_local, lk_sc_cinfo_names_ok, lk_sc_expr_deps_clean])
    (f := lk_env_update_clean_single)
    (by
      have h := lkStd3Clean_sub_rtCoreEnv hCore hDecl hSc
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using h)
    (by t_kernel_rfl) lk_env_update_clean_single_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q
    ⟨hrt, henv, hci0, hnsCi, regs, live, es, slots, len, tombs, ver, upGen, qi, tl,
      hCi, hNm, hStr, hTy, hVal, hLvTy, dv, cval, nm, seg, strSz, nmHash, st0, ty, val, lvTy, R,
      hes, hqi, hslen, hst1, hget, htCi, hdv0, hnsDv, hcv0, hnsCv, hnm0, hnsNm, htNm,
      htStr, hseg0, hnsSeg, hne5, hty0, hnsTy, htTy, hlvTyP, hval0, hnsVal, htVal, hbud, hm, hK⟩
  dsimp [lk_env_update_clean_single]; unfold Func.wp lk_env_update_clean_single_body
  have handCi := (isTaggedScalar_false_iff_and1_eq ci).mp hnsCi
  have htag32 : hCi.tag.setWidth 32 = 1#32 := by rw [htCi]; rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCv; dsimp only [vals, Arg.val, sfEnvCleanValidSpec]
    refine ⟨henv, qi, _, by unfold lkEnvFullMem lkEnvStructMem at hm; framecalc using hm, ?_⟩
    rw [ite_eq_left hqi]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by simp [hnsCi])]
      refine ⟨hCi, _, by framecalc using hm, ?_⟩
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hCNm; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
        refine ⟨dv, cval, nm, _, _, _,
          by framecalc using hm, by framecalc using hm, by framecalc using hm, ?_⟩
        apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val, sfScEnvFindLocalSelf16Spec]
        refine ⟨henv, hnm0, hnsNm, es, slots, len, tombs, ver, upGen, nmHash, st0, ci, qi, tl, _,
          hes, hslen, hst1, hget, by framecalc using hm, ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSafe; dsimp only [vals, Arg.val, sfScCinfoIsSafeDefnSpec]
          refine ⟨hci0, hnsCi, hnm0, hnsNm, hCi, hNm, hStr, dv, cval, seg, strSz, _,
            htCi, hdv0, hnsDv, hcv0, hnsCv, htNm, htStr, hseg0, hnsSeg, hne5,
            by framecalc using hm, ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hNms
            dsimp only [vals, Arg.val, sfScCinfoNamesOkDefnNilSpec]
            refine ⟨hnsCi, hCi, dv, _, htCi, by framecalc using hm, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hCLp
              dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
              refine ⟨dv, cval, 1#64, _, _, _,
                by framecalc using hm, by framecalc using hm, by framecalc using hm, ?_⟩
              apply wp_call_of_spec; apply hCTy
              dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
              refine ⟨dv, cval, ty, _, _, _,
                by framecalc using hm, by framecalc using hm, by framecalc using hm, ?_⟩
              apply wp_call_of_spec; apply hDeps
              dsimp only [vals, Arg.val, sfScExprDepsCleanSort01Spec]
              let Fty : Mem 64 → Prop :=
                lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
                lkEnvSlots es slots ⋆
                LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
                cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
                cell (t := i8) (dv + 40#64) 1#8 ⋆
                cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) ty ⋆
                LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
                cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
                LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
                LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64 ⋆ R
              refine ⟨hrt, henv, hty0, hnsTy, regs, live, hTy, hLvTy, lvTy, Fty,
                htTy, hbud, hlvTyP, by dsimp only [Fty]; framecalc using hm,
                fun regs1 m1 hg1 hm1 => ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨dv, _, by
                  rw [show ci + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = ci + 8#64 by simp]
                  dsimp only [Fty] at hm1; framecalc using hm1, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨val, _, by
                  rw [show dv + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = dv + 16#64 by
                    rw [BitVec.add_assoc]; rfl]
                  dsimp only [Fty] at hm1; framecalc using hm1, ?_⟩
                apply wp_call_of_spec; apply hDeps
                dsimp only [vals, Arg.val, sfScExprDepsCleanSort01Spec]
                let Fval : Mem 64 → Prop :=
                  lkEnvFullMem env es 16#64 len tombs qi tl ver 0#64 upGen ⋆
                  lkEnvSlots es slots ⋆
                  LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
                  cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
                  cell (t := i8) (dv + 40#64) 1#8 ⋆
                  cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) ty ⋆
                  LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
                  cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
                  LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
                  LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆
                  sfScLv01Mem lvTy hLvTy ⋆ R
                refine ⟨hrt, henv, hval0, hnsVal, regs1, live, hVal, hVal, 1#64, Fval,
                  htVal, sfHeapBudget1_same hbud hg1, fun h => absurd rfl h,
                  by dsimp only [Fval, Fty] at hm1 ⊢
                     rw [show sfScLv01Mem 1#64 hVal = emp from by simp [sfScLv01Mem]]
                     framecalc using hm1,
                  fun regs2 m2 hg2 hm2 => ?_⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hSet
                  dsimp only [vals, Arg.val, sfEnvSetEntryCleanSelf16Spec]
                  refine ⟨henv, hnm0, hnsNm, es, slots, len, tombs, ver, upGen, nmHash, st0, ci,
                    qi, tl,
                    MultiHeapInv rt regs2 live ⋆
                    LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
                    cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
                    cell (t := i8) (dv + 40#64) 1#8 ⋆
                    cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆
                    cell64 (cval + 24#64) ty ⋆
                    LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
                    cell64 (nm + 16#64) seg ⋆
                    LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
                    LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆
                    sfScLv01Mem lvTy hLvTy ⋆
                    LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64 ⋆ R,
                    hes, hqi, hslen, hst1, hget,
                    by dsimp only [Fval] at hm2
                       rw [show sfScLv01Mem 1#64 hVal = emp from by simp [sfScLv01Mem]] at hm2
                       framecalc using hm2,
                    fun m3 hm3 => by
                      sym => fsteps; tactic =>
                        exact hK regs2 m3 (sf_geom_trans hg1 hg2) (by framecalc using hm3)⟩

end

private theorem lkSfFullWpL1Clean_std3_bundle : True := by
  let _ := @sfCanonΓL1_has_cinfo_lparams
  let _ := @sfCanonΓL1_has_cinfo_type
  let _ := @sfCanonΓL1_has_env_clean_valid
  let _ := @sfCanonΓL1_has_env_set_entry_clean
  let _ := @sfCanonΓL1_has_sc_str_eq_packed_neSz
  let _ := @sfCanonΓL1_has_sc_std_quot_tag_nonQuot
  let _ := @sfCanonΓL1_has_sc_cinfo_is_safe_defn
  let _ := @sfCanonΓL1_has_sc_env_find_local_self16
  let _ := @sfCanonΓL1_has_sc_name_list_ok_nil
  let _ := @sfCanonΓL1_has_sc_cinfo_names_ok_defnNil
  let _ := @sfCanonΓL1_has_sc_level_closed_01
  let _ := @sfCanonΓL1_has_sc_expr_deps_clean_sort01
  let _ := @sfCanonΓL1_has_env_update_clean_single_defnSort01
  trivial

#assert_std3 lkSfFullWpL1Clean_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
