/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete `0`-Hypothesis Witness for `UnivTcEnvBridge` (`KissatPol` + Live Mode-V
`sfMasterTcCbClosedEnv → sf3bAdCode / sfModeVAdCodeWithNb`)
(`SingleFile/UnivTcEnvBridgeWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `100%` `#assert_std3`, `0` `sorry`)
compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`)** witness exercising BOTH
`UnivTcEnvBridgeKissatPol` (`sfUnivStepStreamPolicyOk_kissat_uncond`, obstruction diagnosis,
all-6-stream headroom-7 level bounds) AND the live Mode-V
`sfMasterTcCbClosedEnv → sf3bAdCode / sf3bAdCodeWithNb / sfModeVAdCodeWithNb / sfCanonΓWithNb`
bridge on real mapped `Mem 64`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
  LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
  LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
  (bvSolveVerifiedBin bvSolve_nonvacuous_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
  (bvSolve_universal_alignedSlabIndep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase (SfIndOpsRoMatch)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
  (SfAdOpsRoMatch SfDeclPolicyOn SfStreamPolicyOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp (sfUnivStreamPolicyOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt (sf3bAdCode)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain (sfCanonΓWithNb)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
  (sfUnivModeVArenaDomChecked sfCheckStreamPolicyBool sfUnivStepStreamPolicyOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
  (bs_cec_cic_decls bs_arisca_cic_decls)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg SfUnifiedCicMeta SfUnifiedHooksMem rcUnit sfRcReach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (denVOfHC trExprCohSub_of_noProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase (SfAssemblyFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop (sfAssemblyFullEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness (sfaWitFvars sfaWit_base_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase (sfFullTcEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
  (sfMasterBotRemEnv sfMasterTcCbClosedEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
  (SfStrictTcInvHAt SfStrictTcLctxInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
  (SfStrictModeVAccelSound sfStrictModeVAccelSound_miss_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
  (SfStrictModeVAllClosedBundle sfStrict_modeV_allClosed_masterCbClosed_certified)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
  LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeKissatPol
  LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcEnvBridgeWitness leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)

/-! ## 1. Structural `sccOrder` `Nodup` & Concrete Real 5-Stage `Sf5StageCanonDeps` -/

private structure TarjanNodupInv (st : TarjanState) : Prop where
  stkNd : st.stack.Nodup
  sccsNd : st.sccs.flatten.Nodup
  stkIdx : ∀ u ∈ st.stack, st.idx.find? u ≠ none
  sccsIdx : ∀ u ∈ st.sccs.flatten, st.idx.find? u ≠ none
  disj : ∀ u ∈ st.stack, u ∉ st.sccs.flatten

private theorem popUntil_inv (root : Nat) :
    ∀ (stk acc : List Nat) (onSt : Trie Bool),
      acc.Nodup → stk.Nodup → (∀ x ∈ acc, x ∉ stk) →
      let r := popUntil root acc onSt stk
      r.1.Nodup ∧ r.2.1.Nodup ∧ (∀ x ∈ r.1, x ∉ r.2.1) ∧
      (∀ x ∈ r.1, x ∈ acc ∨ x ∈ stk) ∧ (∀ x ∈ r.2.1, x ∈ stk)
  | [], acc, _, hacc, _, _ =>
    ⟨hacc, List.nodup_nil, fun _ _ h => (by cases h), fun _ hx => Or.inl hx,
      fun _ h => (by cases h)⟩
  | v :: vs, acc, onSt, hacc, hstk, hdisj => by
    obtain ⟨hvVs, hvsNd⟩ := List.nodup_cons.mp hstk
    have hacc' := List.nodup_cons.mpr ⟨fun h => hdisj v h List.mem_cons_self, hacc⟩
    have hdisj' : ∀ x ∈ v :: acc, x ∉ vs := fun x hx hxv =>
      (List.mem_cons.mp hx).elim (fun h => hvVs (h ▸ hxv))
        (fun h => hdisj x h (List.mem_cons_of_mem _ hxv))
    dsimp only [popUntil]
    by_cases hvr : (v == root) = true
    · rw [ite_eq_left hvr]
      exact ⟨hacc', hvsNd, hdisj',
        fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inr (h ▸ List.mem_cons_self)) Or.inl,
        fun _ hx => List.mem_cons_of_mem _ hx⟩
    · rw [ite_eq_right hvr]
      have ih := popUntil_inv root vs (v :: acc) (onSt.insert v false) hacc' hvsNd hdisj'
      exact ⟨ih.1, ih.2.1, ih.2.2.1, fun x hx =>
        (ih.2.2.2.1 x hx).elim
          (fun h => (List.mem_cons.mp h).elim (fun he => Or.inr (he ▸ List.mem_cons_self)) Or.inl)
          (fun h => Or.inr (List.mem_cons_of_mem _ h)),
        fun _ hx => List.mem_cons_of_mem _ (ih.2.2.2.2 _ hx)⟩

private theorem tarjanRun_inv (adj : Trie (List Nat)) :
    ∀ (fuel : Nat) (frames : List DfsFrame) (st : TarjanState),
      TarjanNodupInv st → TarjanNodupInv (tarjanRun adj fuel frames st)
  | 0, _, _, h | _ + 1, [], _, h => h
  | fuel + 1, .enter u :: frames, st, h => by
    dsimp only [tarjanRun]
    cases hf : st.idx.find? u with
    | some _ => exact tarjanRun_inv adj fuel frames st h
    | none =>
      refine tarjanRun_inv adj fuel _ _ ⟨List.nodup_cons.mpr ⟨fun hm => h.stkIdx u hm hf, h.stkNd⟩,
        h.sccsNd, ?_, ?_, fun v hv => (List.mem_cons.mp hv).elim
          (fun he hm => h.sccsIdx u (he ▸ hm) hf) (h.disj v)⟩
      · intro v hv; rw [Trie.find?_insert]
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp
        · by_cases hvu : v = u <;> simp [hvu, h.stkIdx v hv']
      · intro v hv; rw [Trie.find?_insert]
        by_cases hvu : v = u <;> simp [hvu, h.sccsIdx v hv]
  | fuel + 1, .edge _ [] :: frames, st, h => tarjanRun_inv adj fuel frames st h
  | fuel + 1, .edge _ (v :: _) :: frames, st, h => by
    dsimp only [tarjanRun]
    cases st.idx.find? v with
    | none => exact tarjanRun_inv adj fuel _ st h
    | some _ =>
      refine tarjanRun_inv adj fuel _ _ ?_
      split
      · split <;> exact ⟨h.stkNd, h.sccsNd, h.stkIdx, h.sccsIdx, h.disj⟩
      · exact h
  | fuel + 1, .finishEdge _ _ _ :: frames, st, h => by
    dsimp only [tarjanRun]; refine tarjanRun_inv adj fuel _ _ ?_
    split <;> exact ⟨h.stkNd, h.sccsNd, h.stkIdx, h.sccsIdx, h.disj⟩
  | fuel + 1, .exit u :: frames, st, h => by
    dsimp only [tarjanRun]
    split
    · have hp := popUntil_inv u st.stack [] st.onStack List.nodup_nil h.stkNd
        (fun _ hm => (by cases hm))
      refine tarjanRun_inv adj fuel frames _ ⟨hp.2.1, ?_, fun v hv => h.stkIdx v (hp.2.2.2.2 v hv),
        fun v hv => (List.mem_append.mp (List.flatten_cons ▸ hv)).elim
          (fun h1 => h.stkIdx v ((hp.2.2.2.1 v h1).resolve_left (by simp))) (h.sccsIdx v),
        fun v hv hm => (List.mem_append.mp (List.flatten_cons ▸ hm)).elim
          (fun h1 => hp.2.2.1 v h1 hv) (h.disj v (hp.2.2.2.2 v hv))⟩
      rw [List.flatten_cons, List.nodup_append]
      exact ⟨hp.1, h.sccsNd, fun a ha b hb hab =>
        h.disj a ((hp.2.2.2.1 a ha).resolve_left (by simp)) (hab ▸ hb)⟩
    · exact tarjanRun_inv adj fuel frames st h

private theorem tarjanOuter_inv (adj : Trie (List Nat)) (fuel : Nat) :
    ∀ (us : List Nat) (st : TarjanState),
      TarjanNodupInv st → TarjanNodupInv (tarjanOuter adj fuel us st)
  | [], _, h => h
  | u :: us, st, h => by
    dsimp only [tarjanOuter]; cases st.idx.find? u
    · exact tarjanOuter_inv adj fuel us _ (tarjanRun_inv adj fuel [.enter u] st h)
    · exact tarjanOuter_inv adj fuel us st h

private theorem flatten_reverse_nodup {α : Type _} :
    ∀ (ss : List (List α)), ss.flatten.Nodup → ss.reverse.flatten.Nodup
  | [], _ => List.nodup_nil
  | s :: ss, h => by
    rw [List.flatten_cons, List.nodup_append] at h
    rw [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.nodup_append]
    exact ⟨flatten_reverse_nodup ss h.2.1, h.1, fun a ha b hb hab => h.2.2 b hb a
      (let ⟨t, ht, hat⟩ := List.mem_flatten.mp ha;
        List.mem_flatten.mpr ⟨t, List.mem_reverse.mp ht, hat⟩) hab.symm⟩

private theorem nthOpt_mem_of_some {α : Type 1} :
    ∀ {xs : List α} {i : Nat} {x : α}, nthOpt xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nthOpt_mem_of_some h)

private theorem nthOpt_inj_of_map_nodup {fns : List Fn} :
    (fns.map Fn.name).Nodup → ∀ {i j : Nat} {f₁ f₂ : Fn},
      nthOpt fns i = some f₁ → nthOpt fns j = some f₂ → f₁.name = f₂.name → i = j := by
  induction fns with
  | nil => intro _ i _ _ _ hi; cases hi
  | cons x xs ih =>
    intro hnd i j f₁ f₂ hi hj hnm; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    cases i <;> cases j
    · rfl
    · cases hi; exact absurd (hnm ▸ List.mem_map_of_mem (nthOpt_mem_of_some hj)) hx
    · cases hj; exact absurd (hnm.symm ▸ List.mem_map_of_mem (nthOpt_mem_of_some hi)) hx
    · exact congrArg Nat.succ (ih hxs hi hj hnm)

private theorem filterMap_nthOpt_map_name_nodup {fns : List Fn} (hnd : (fns.map Fn.name).Nodup) :
    ∀ {is : List Nat}, is.Nodup → ((is.filterMap (nthOpt fns)).map Fn.name).Nodup
  | [], _ => List.nodup_nil
  | i :: is, his => by
    obtain ⟨hi, hrest⟩ := List.nodup_cons.mp his; dsimp only [List.filterMap]
    cases hf : nthOpt fns i with
    | none => exact filterMap_nthOpt_map_name_nodup hnd hrest
    | some f =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, filterMap_nthOpt_map_name_nodup hnd hrest⟩
      obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hm; obtain ⟨j, hj, hgj⟩ := List.mem_filterMap.mp hg
      exact hi (nthOpt_inj_of_map_nodup hnd hf hgj hgn.symm ▸ hj)

private theorem sccFilterMap_flatten_eq (fns : List Fn) :
    ∀ (ss : List (List Nat)), (ss.filterMap fun is =>
      let scc := is.filterMap (nthOpt fns); if scc.isEmpty then none else some scc).flatten =
      ss.flatten.filterMap (nthOpt fns)
  | [] => rfl
  | is :: ss => by
    dsimp only [List.filterMap, List.flatten_cons]; rw [List.filterMap_append]
    cases he : (is.filterMap (nthOpt fns)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
      rw [sccFilterMap_flatten_eq fns ss]
    · simp only [↓reduceIte]
      rw [List.isEmpty_iff.mp he, List.nil_append]; exact sccFilterMap_flatten_eq fns ss

private theorem sccOrder_flatten_map_name_nodup {fns : List Fn} (hnd : (fns.map Fn.name).Nodup) :
    ((sccOrder fns).flatten.map Fn.name).Nodup := by
  dsimp only [sccOrder]; rw [sccFilterMap_flatten_eq]
  have hinv := tarjanOuter_inv (buildAdjTrie fns).1
    (3 * fns.length + 2 * (buildAdjTrie fns).2 + 4) ((enumList fns 0).map Prod.fst) {}
    ⟨List.nodup_nil, List.nodup_nil, fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h)⟩
  exact filterMap_nthOpt_map_name_nodup hnd (flatten_reverse_nodup _ hinv.sccsNd)

private theorem mem_of_mem_sccOrder_flatten_w {fns : List Fn} {f : Fn}
    (hf : f ∈ (sccOrder fns).flatten) : f ∈ fns := by
  dsimp only [sccOrder] at hf; rw [sccFilterMap_flatten_eq] at hf
  obtain ⟨_, _, hi⟩ := List.mem_filterMap.mp hf; exact nthOpt_mem_of_some hi

public section

/-- Concrete Layer-1 module containing real compiled `lk_sf_corevm_exec_cb`. -/
@[expose] def witBridgeL1Mod : LeanQbe.T.Module :=
  { fns := [lk_sf_corevm_exec_cb], externs := [], exits := [] }

/-- Real Tarjan-SCC-ordered Layer-2 module (`(sccOrder lkSfTcEngine_fns).flatten`). -/
@[expose] def witBridgeL2Mod : LeanQbe.T.Module :=
  { fns := (sccOrder lkSfTcEngine_fns).flatten, externs := lkSfTcEngineExterns, exits := [] }

/-- Concrete `RoState` binding all `14` SingleFile callback symbols to distinct non-zero ptrs. -/
@[expose] def witBridgeRo : RoState :=
  { addr := fun _ => none, mem := ∅, codeAddr := fun
    | "lk_sf_ad_check" => some 0x80000100#64 | "lk_sf_ad_ensure_sort" => some 0x80000110#64
    | "lk_sf_ad_is_prop" => some 0x80000120#64 | "lk_sf_ad_is_def_eq" => some 0x80000130#64
    | "lk_sf_ad_add_inductive" => some 0x80000140#64 | "lk_sf_ind_whnf" => some 0x80000150#64
    | "lk_sf_ind_infer" => some 0x80000160#64 | "lk_sf_ind_check" => some 0x80000170#64
    | "lk_sf_ind_ensure_sort" => some 0x80000180#64 | "lk_sf_ind_ensure_type" => some 0x80000190#64
    | "lk_sf_ind_is_def_eq" => some 0x800001A0#64 | "lk_sf_corevm_exec_cb" => some 0x800001B0#64
    | "lk_sf_mode_v_cb" => some 0x800001C0#64 | "lk_sf_native_bin_cb" => some 0x800001D0#64
    | _ => none }

/-- Concrete `LkTcCallbackAddrs` aligned with `witBridgeRo`. -/
@[expose] def witBridgeAddrs : LkTcCallbackAddrs :=
  sfCallbackAddrsOfRo 0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64 0x80000140#64
    0x10700#64 0x80000150#64 0x80000160#64 0x80000170#64 0x80000180#64 0x80000190#64
    0x800001A0#64 0x10700#64

end

private theorem witBridgeL2Mod_fns_eq :
    witBridgeL2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witBridgeL2Mod]

private theorem disj_names_of_bool {fs gs : List Fn}
    (hb : (fs.all fun f => !(gs.any fun g => g.name == f.name)) = true) :
    ∀ a ∈ fs.map Fn.name, ∀ b ∈ gs.map Fn.name, a ≠ b := by
  intro a ha b hbM heq; subst heq
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha; obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hbM
  have h1 := List.all_eq_true.mp hb f hf
  have h2 : (gs.any fun g0 => g0.name == f.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [h2] at h1; cases h1

private theorem disj_names_split70_l {fs gs : List Fn}
    (h1 : ((fs.take 70).all fun f => !(gs.any fun g => g.name == f.name)) = true)
    (h2 : ((fs.drop 70).all fun f => !(gs.any fun g => g.name == f.name)) = true) :
    ∀ a ∈ fs.map Fn.name, ∀ b ∈ gs.map Fn.name, a ≠ b := by
  rw [← List.take_append_drop 70 fs, List.map_append]
  exact fun a ha b hb => (List.mem_append.mp ha).elim
    (fun hm => disj_names_of_bool h1 a hm b hb) (fun hm => disj_names_of_bool h2 a hm b hb)

private theorem witBridge_tcEngine_nodup : (lkSfTcEngine_fns.map Fn.name).Nodup := by
  rw [← List.take_append_drop 70 lkSfTcEngine_fns, List.map_append]
  exact List.nodup_append.mpr ⟨listNodup_nodup (by t_kernel_rfl), listNodup_nodup (by t_kernel_rfl),
    disj_names_of_bool (by t_kernel_rfl)⟩

private theorem witBridge_allNames_nodup :
    (witBridgeL1Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
      (sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
      lkSfAdLayerMod.fns.map Fn.name).Nodup := by
  let f1 := witBridgeL1Mod.fns; let f1b := lkSfAccHookMod.fns; let f2 := lkSfTcEngine_fns
  let f3a := lkSfIndLayerMod.fns; let f3b := lkSfAdLayerMod.fns
  have h1 : (f1.map Fn.name).Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  have h1b : (f1b.map Fn.name).Nodup := listNodup_nodup (by t_kernel_rfl)
  have h2 := sccOrder_flatten_map_name_nodup witBridge_tcEngine_nodup
  have h3b : (f3b.map Fn.name).Nodup := listNodup_nodup (by t_kernel_rfl)
  have hSub2 : ∀ s ∈ (sccOrder f2).flatten.map Fn.name, s ∈ f2.map Fn.name := fun s hs =>
    let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
    hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten_w hf)
  have hd_1_1b := disj_names_of_bool (fs := f1) (gs := f1b) (by t_kernel_rfl)
  have hd_1_2 := disj_names_of_bool (fs := f1) (gs := f2) (by t_kernel_rfl)
  have hd_1b_2 := disj_names_of_bool (fs := f1b) (gs := f2) (by t_kernel_rfl)
  have hd_1_3a := disj_names_of_bool (fs := f1) (gs := f3a) (by t_kernel_rfl)
  have hd_1b_3a := disj_names_of_bool (fs := f1b) (gs := f3a) (by t_kernel_rfl)
  have hd_2_3a := disj_names_split70_l (fs := f2) (gs := f3a) (by t_kernel_rfl) (by t_kernel_rfl)
  have hd_1_3b := disj_names_of_bool (fs := f1) (gs := f3b) (by t_kernel_rfl)
  have hd_1b_3b := disj_names_of_bool (fs := f1b) (gs := f3b) (by t_kernel_rfl)
  have hd_2_3b := disj_names_split70_l (fs := f2) (gs := f3b) (by t_kernel_rfl) (by t_kernel_rfl)
  have hd_3a_3b := disj_names_of_bool (fs := f3a) (gs := f3b) (by t_kernel_rfl)
  have h12 := List.nodup_append.mpr ⟨h1, h1b, hd_1_1b⟩
  have h123 := List.nodup_append.mpr ⟨h12, h2, fun a ha b hb =>
    (List.mem_append.mp ha).elim (fun h => hd_1_2 a h b (hSub2 b hb))
      (fun h => hd_1b_2 a h b (hSub2 b hb))⟩
  have h1234 := List.nodup_append.mpr ⟨h123, sfAddIndLayer3a_nodup, fun a ha b hb =>
    (List.mem_append.mp ha).elim (fun h => (List.mem_append.mp h).elim
      (fun h' => hd_1_3a a h' b hb) (fun h' => hd_1b_3a a h' b hb))
      (fun h => hd_2_3a a (hSub2 a h) b hb)⟩
  exact List.nodup_append.mpr ⟨h1234, h3b, fun a ha b hb =>
    (List.mem_append.mp ha).elim (fun h => (List.mem_append.mp h).elim
      (fun h' => (List.mem_append.mp h').elim
        (fun h'' => hd_1_3b a h'' b hb) (fun h'' => hd_1b_3b a h'' b hb))
      (fun h' => hd_2_3b a (hSub2 a h') b hb)) (fun h => hd_3a_3b a h b hb)⟩

private theorem witBridge_corevm_mem : "lk_sf_corevm_exec_cb" ∈ witBridgeL1Mod.fns.map Fn.name :=
  List.mem_cons_self

public section

/-- Concrete `0`-hyp `Sf5StageCanonDeps` over REAL compiled `witBridgeL1Mod` + `witBridgeL2Mod` +
`lkSfAccHookMod` + `lkSfIndLayerMod` + `lkSfAdLayerMod` (`0` kernel `sccOrder` reduction!). -/
theorem witBridgeDeps :
    Sf5StageCanonDeps witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id where
  hL1Wf := fun f hf => by
    simp only [witBridgeL1Mod, List.mem_singleton] at hf; subst hf; exact lk_sf_corevm_exec_cb_wf
  hL2PlainNames := congrArg (List.map Fn.name) witBridgeL2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witBridgeL2Mod_fns_eq
  hAllNodup := by rw [witBridgeL2Mod_fns_eq]; exact witBridge_allNames_nodup
  hSemPlainMono := fun _ _ h => h; hSemPlainXMono := fun _ h => h
  hSemMono := fun _ _ h => h; hSemXMono := fun _ h => h

end

private theorem witBridge_adRo :
    SfAdOpsRoMatch witBridgeRo 0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64
      0x80000140#64 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem witBridge_indRo :
    SfIndOpsRoMatch witBridgeRo 0x80000150#64 0x80000160#64 0x80000170#64 0x80000180#64
      0x80000190#64 0x800001A0#64 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wit_disj_at_of_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hlt : a.toNat + xs.length ≤ b.toNat) (hfit : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k hk; rw [inter_eq, mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs a k).mp hk.1
  obtain ⟨j, hj, heq⟩ := (mem_At_iff ys b _).mp hk.2
  have h1 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- Concrete `0`-hyp execution of REAL compiled `lk_sf_mode_v_cb.body` on mapped `mUpEnv : Mem 64`
directly inside PURE `sf3bAdCode ... true witBridgeRo` (`0` mocks, `0` `sfMissCodeSpecEnv`!). -/
private theorem witBridge_pure_sf3bAdCode_exec_modeV_cb :
    let mUpEnv : Mem 64 :=
      ((Int.toBytes 8 (0x210000#64 : BitVec 64).toInt).At 0x200000#64).union
        ((Int.toBytes 8 (0x1234#64 : BitVec 64).toInt).At (0x210000#64 + 48#64))
    let Ψ3b := sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id true witBridgeRo
    let Ψ3bNb := sf3bAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
      [bvSolveVerifiedBin] witBridgeRo
    let ΨmvNb := sfModeVAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
      [bvSolveVerifiedBin] witBridgeRo
    let Q := fun (r : Tup Val [i64]) (m' : Mem 64) => r = (0#64, ()) ∧ m' = mUpEnv
    let args := (0x100000#64, 0x200000#64, 1#64, 0x300000#64, ())
    Ψ3b 0x800001C0#64 [i64, i64, i64, i64] [i64] args mUpEnv Q (fun _ _ _ _ => False) ∧
    Ψ3bNb 0x800001C0#64 [i64, i64, i64, i64] [i64] args mUpEnv Q (fun _ _ _ _ => False) ∧
    ΨmvNb 0x800001C0#64 [i64, i64, i64, i64] [i64] args mUpEnv Q (fun _ _ _ _ => False) := by
  let mUpEnv : Mem 64 :=
    ((Int.toBytes 8 (0x210000#64 : BitVec 64).toInt).At 0x200000#64).union
      ((Int.toBytes 8 (0x1234#64 : BitVec 64).toInt).At (0x210000#64 + 48#64))
  let pre6 : List Fn :=
    [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof,
     lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates]
  have hMvEq : lkSfModeVSrc_fns = pre6 ++ [lk_sf_mode_v_cb] := rfl
  let Ψcv := sfCoreVmCodeSpec (sfCanonΓL1 witBridgeL1Mod) witBridgeRo
  have hxfSync : EnvXFree (sfCanonΓSyncPlain witBridgeL1Mod witBridgeL2Mod id witBridgeRo) :=
    foldFnEnv_xFree _ _ _ _
  have hPlainCb : sfCanonΓplain witBridgeL1Mod witBridgeL2Mod id witBridgeRo "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] (0x100000#64, 0x200000#64, 1#64, 0x300000#64, ()) mUpEnv
      (fun r m' => r = (0#64, ()) ∧ m' = mUpEnv) (fun _ _ _ _ => False) := by
    unfold sfCanonΓplain; rw [hMvEq, foldFnEnv_append _ _ hxfSync]
    dsimp only [foldFnEnv, extendFnEnv]
    have hnm : "lk_sf_mode_v_cb" = lk_sf_mode_v_cb.name := rfl
    rw [ite_eq_left hnm]; refine ⟨rfl, rfl, ?_⟩
    apply lk_sf_mode_v_cb_wp witBridgeRo _ Ψcv
      (fun _ _ _ _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
    dsimp only [lkSfModeVCbSpec]; rw [ite_eq_right (by decide)]
    refine ⟨0x210000#64, 0x1234#64, emp, ?_, ?_⟩
    · rw [ite_eq_right (by decide), sep_emp]
      have hd := wit_disj_at_of_lt (a := 0x200000#64) (b := 0x210000#64 + 48#64)
        (xs := Int.toBytes 8 (0x210000#64 : BitVec 64).toInt)
        (ys := Int.toBytes 8 (0x1234#64 : BitVec 64).toInt) (by decide) (by decide)
      exact sep_iff.mpr ⟨_, _, rfl, hd, rfl, rfl⟩
    · rw [ite_eq_left (Or.inr (by decide))]; exact ⟨rfl, rfl⟩
  have h3b := sfModeVCodeSpec_le_sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
    true witBridgeRo _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, hPlainCb⟩
  exact ⟨h3b,
    sf3bAdCode_le_sf3bAdCodeWithNb witBridgeDeps [bvSolveVerifiedBin] witBridgeRo _ _ _ _ _ _ _ h3b,
    sf3bAdCode_le_sfModeVAdCodeWithNb witBridgeDeps [bvSolveVerifiedBin] witBridgeRo _ _ _ _ _ _ _
      h3b⟩

private theorem wit_plain_accelSound_bot {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (h0 : cfg.base.hooks = 0#64) :
    SfStrictModeVAccelSound cfg sfBotCodeSpec := by
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q _ _ _ _ _ _ _ _ _ hfl0 hCore hQ
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_left h0]
  exact hQ 0#64 H cb cbCtx inHook wpMode hits misses rej 0#32 0#32 1#32 1#32 cfg.base.envP
    0#64 0#64 0#64 0#64 0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m2 (LkHeapLeOn.refl _ H) hfl0
    (fun _ => rfl) (fun _ h => absurd rfl h)
    (by rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]; exact hCore)

private theorem wit_hooksMem_codeSpec_lift {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂) : ∀ m, SfUnifiedHooksMem cfg Ψ₁ m → SfUnifiedHooksMem cfg Ψ₂ m := by
  intro m hm
  rcases hm with h0 | ⟨hne, cb, cbCtx, ih, wm, hi, mi, rj, hacc, hsnd⟩
  · exact Or.inl h0
  · refine Or.inr ⟨hne, cb, cbCtx, ih, wm, hi, mi, rj, hacc, ?_⟩
    intro fvSt H R A Δ lps k raw e e' Aty cb' cbCtx' ih' wm' hi' mi' rj' fuel0 capRaw Fcall m2 Q
      hv hFr he heT hcb hwp hin hraw h96 hfl hCore hQ
    exact lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe
      (hsnd fvSt H R A Δ lps k raw e e' Aty cb' cbCtx' ih' wm' hi' mi' rj' fuel0 capRaw Fcall m2 Q
        hv hFr he heT hcb hwp hin hraw h96 hfl hCore hQ)

private theorem wit_strictAt_codeSpec_lift {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂) {fvSt H R Fr Δ lps k m}
    (hAt : SfStrictTcInvHAt cfg Ψ₁ fvSt H R Fr Δ lps k m) :
    SfStrictTcInvHAt cfg Ψ₂ fvSt H R Fr Δ lps k m := by
  rcases hAt with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hpin⟩
  obtain ⟨m1, m2, rfl, hd1, h1, hF⟩ := sep_iff.mp hmem
  obtain ⟨mA, mH, rfl, hd2, hA, hH⟩ := sep_iff.mp h1
  exact ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
    hrlp, hng, sep_iff.mpr ⟨_, _, rfl, hd1,
      sep_iff.mpr ⟨_, _, rfl, hd2, hA, wit_hooksMem_codeSpec_lift hLe _ hH⟩, hF⟩⟩, hpin⟩

private theorem wit_extract_ng_pin {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k m}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) {h0 : BitVec 64}
    (hpin : Fr.headPin = some h0) :
    (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H ngPfx pfxNm ∧
      (lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ Rng) m) ∧
    (∃ Rh, (cell64 (cfg.base.tc + 8#64) h0 ⋆ Rh) m) := by
  refine ⟨?_, hm.2 h0 hpin⟩
  rcases hm with ⟨⟨_, _, _, _, ngPfx, ngIdx, pfxNm, _, _, _, _, _, _, _, _, _, hng, hmem⟩, _⟩
  exact ⟨ngPfx, ngIdx, pfxNm, _, hng, by fperm hmem⟩

private theorem wit_envLe_apply {Γ₁ Γ₂ : Env} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {P : Post bs} {E : XPost}
    (hx : Γ₁ f as bs xs m P E) (hle : Env.le Γ₁ Γ₂) : Γ₂ f as bs xs m P E :=
  hle f as bs xs m P E hx

private theorem wit_env_tc_cast {Γ : Env} {f : Sym} {p : BitVec 64} {m : Mem 64} {P : Post t1}
    {E : XPost} {tc₁ tc₂ : BitVec 64}
    (h : Γ f t2 t1 (tc₁, p, ()) m P E) (hEq : tc₁ = tc₂) : Γ f t2 t1 (tc₂, p, ()) m P E :=
  hEq ▸ h

private theorem witBridge_live_transfer {L1M L2M : LeanQbe.T.Module} {semP semM : Env → Env}
    {Ψ : CodeSpecEnv} {Γ₁ Γ₂ : Env} {Q : Post t1} {pSort0 : BitVec 64} {m0 : Mem 64}
    (depsM : Sf5StageCanonDeps L1M L2M L2M semP semM)
    (hL2 : Env.le (sfFullTcEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1M L2M L2M semP semM true witBridgeRo))
    (hL2A : Env.le (sfAssemblyFullEnv Ψ sfMasterBotRemEnv)
      (sfCanonΓ2 L1M L2M L2M semP semM true witBridgeRo))
    (hAcc : Γ₁ "lk_tc_accel_dispatch" t2 t1 (sfuWitTc, pSort0, ()) m0 Q
      (fun _ _ _ _ => False))
    (hUnf : Γ₂ "lk_sf_tc_unfold_definition" t2 t1 (sfuWitTc, pSort0, ()) m0 Q
      (fun _ _ _ _ => False))
    (hΓ₁ : Env.le Γ₁ (sfMasterTcIndCbClosedEnv witBridgeRo Ψ))
    (hΓ₂ : Env.le Γ₂ (sfMasterTcIndCbClosedEnv witBridgeRo Ψ)) :
    let ro := witBridgeRo; let nb := [bvSolveVerifiedBin]
    sfCanonΓ L1M L2M L2M semP semM true ro "lk_tc_accel_dispatch" t2 t1
      (sfuWitTc, pSort0, ()) m0 Q (fun _ _ _ _ => False) ∧
    sfCanonΓWithNb L1M L2M L2M semP semM nb ro "lk_tc_accel_dispatch" t2 t1
      (sfuWitTc, pSort0, ()) m0 Q (fun _ _ _ _ => False) ∧
    sfCanonΓWithNb L1M L2M L2M semP semM nb ro "lk_sf_tc_unfold_definition" t2 t1
      (sfuWitTc, pSort0, ()) m0 Q (fun _ _ _ _ => False) ∧
    (∀ xs m Q0 X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] xs m Q0 X →
      sf3bAdCode L1M L2M L2M semP semM true ro witBridgeAddrs.checkFn
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q0 X ∧
      sf3bAdCodeWithNb L1M L2M L2M semP semM nb ro witBridgeAddrs.checkFn
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q0 X) ∧
    (∀ xs m Q0 X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] xs m Q0 X →
      sf3bAdCode L1M L2M L2M semP semM true ro witBridgeAddrs.ensureSortFn
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q0 X) ∧
    (∀ xs m Q0 X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] xs m Q0 X →
      sf3bAdCode L1M L2M L2M semP semM true ro witBridgeAddrs.isPropFn
        [i64, i64, i32, i64, i64] [i32] xs m Q0 X) ∧
    (∀ xs m Q0 X, sfMasterTcCbClosedEnv ro Ψ "lk_sf_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] xs m Q0 X →
      sf3bAdCode L1M L2M L2M semP semM true ro witBridgeAddrs.isDefEqFn
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q0 X) := by
  have h4 := sf3bAdCode_has_all4_ad_of_master depsM true witBridgeRo Ψ hL2 hL2A
    (ctxRaw := 0x10700#64) (pW := 0x80000150#64) (pI := 0x80000160#64) (pC := 0x80000170#64)
    (pS := 0x80000180#64) (pT := 0x80000190#64) (pD := 0x800001A0#64) (indCtxRaw := 0x10700#64)
    witBridge_adRo
  have h4nb := sf3bAdCodeWithNb_has_all4_ad_of_master depsM [bvSolveVerifiedBin] witBridgeRo Ψ
    hL2 hL2A (ctxRaw := 0x10700#64) (pW := 0x80000150#64) (pI := 0x80000160#64)
    (pC := 0x80000170#64) (pS := 0x80000180#64) (pT := 0x80000190#64) (pD := 0x800001A0#64)
    (indCtxRaw := 0x10700#64) witBridge_adRo
  have hLeΓ := sfMasterTcIndCbClosedEnv_le_sfCanonΓ depsM true witBridgeRo Ψ hL2 hL2A
  have hLeNb :=
    sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb depsM [bvSolveVerifiedBin] witBridgeRo Ψ hL2 hL2A
  have a1 := wit_envLe_apply hAcc (Env.le_trans hΓ₁ hLeΓ)
  have a2 := wit_envLe_apply hAcc (Env.le_trans hΓ₁ hLeNb)
  have a3 := wit_envLe_apply hUnf (Env.le_trans hΓ₂ hLeNb)
  refine ⟨?_, ?_, ?_, fun xs m Q0 X h => ⟨h4.1 xs m Q0 X h, h4nb.1 xs m Q0 X h⟩,
    h4.2.1, h4.2.2.1, h4.2.2.2⟩
  · with_reducible_and_instances exact a1
  · with_reducible_and_instances exact a2
  · with_reducible_and_instances exact a3

/-! ## 2. Master `0`-Hypothesis (`isForall = false`) Wave-E6 `UnivTcEnvBridge` Witness -/

public section

/-- **Master `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!) Wave-E6
`UnivTcEnvBridge` Concrete Witness (`sfTcEnvBridge_kissat_and_modeV_sf3bAdCode_zero_hyp`):**
jointly certifies with `0` hypotheses, `0` mocks, and `0` ISA imports:
1. **Kissat & All-6-Stream Policy + Headroom-7 Level Bounds (`UnivTcEnvBridgeKissatPol`):**
   `sfUnivStepStreamPolicyOk_kissat_uncond`, `sfStreamPolicyOn_kissat_uncond`,
   `sfKissat_streamPolicy_diagnosis` (including `¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3
   bs_kissat`!), `sfKissat_nonHook8_stateless_policy`,
   `sfUnivStepStreamPolicyOk_all6_streams_uncond`, `sfKissat10_maxLevel_le7`, and
   `sfAll6Streams_maxLevel_le7`.
2. **Real 5-Stage `Sf5StageCanonDeps` + Direct Mapped `Mem 64` Execution in PURE `sf3bAdCode` /
   `sf3bAdCodeWithNb` / `sfModeVAdCodeWithNb` + Closed `732`-Fn Soundness + `bvSolveVerifiedBin`.**
3. **Live Mode-V (`hooks = sfuWitHooks ≠ 0#64`, `Fr0.headPin = some 1#64`, live `lkNameGenMem`)
   on Real Mapped `m0 : Mem 64` in `732`-Fn `sfMasterTcIndCbClosedEnv` + `sf3bAdCode` /
   `sfModeVAdCodeWithNb` + `sfMasterTcCbClosedEnv → sf3bAdCode / sfCanonΓWithNb` Transfer!** -/
theorem sfTcEnvBridge_kissat_and_modeV_sf3bAdCode_zero_hyp :
    let Ψ3b := sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id true witBridgeRo
    let Ψ3bPlain := sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id false witBridgeRo
    let Ψ3bNb := sf3bAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
      [bvSolveVerifiedBin] witBridgeRo
    let ΨmvNb := sfModeVAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
      [bvSolveVerifiedBin] witBridgeRo
    let Ψlive := sfUnionCodeSpec sfMissCodeSpecEnv Ψ3b
    let ΨliveNb := sfUnionCodeSpec sfMissCodeSpecEnv ΨmvNb
    let ΓindLive := sfMasterTcIndCbClosedEnv witBridgeRo Ψlive
    let ΓindLiveNb := sfMasterTcIndCbClosedEnv witBridgeRo ΨliveNb
    -- 1. Unconditional Kissat & all-6-stream policy + obstruction diagnosis + headroom-7 levels:
    (sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty bs_kissat_decls ∧
      sfCheckStreamPolicyBool bs_kissat = true ∧
      sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
      ¬ sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
      (∀ d ∈ bs_kissat_decls, sfIsCanonHookInductDecl d = false →
        ∀ env1 lkenv1, SfDeclPolicyOn LkAxiomIsCanonStd3 env1 lkenv1 d) ∧
      (sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat_cic ∧
        sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_cec ∧
        sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_cec_cic ∧
        sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca ∧
        sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_arisca_cic) ∧
      (∀ d ∈ bs_kissat_decls, sfCheckDeclLevelsLeBool 5 5 d = true) ∧
      (bs_kissat_decls.all (sfCheckDeclLevelsLeBool 5 5) = true ∧
        bs_kissat_cic_decls.all (sfCheckDeclLevelsLeBool 5 5) = true ∧
        bs_cec_decls.all (sfCheckDeclLevelsLeBool 5 5) = true ∧
        bs_cec_cic_decls.all (sfCheckDeclLevelsLeBool 5 5) = true ∧
        bs_arisca_decls.all (sfCheckDeclLevelsLeBool 5 5) = true ∧
        bs_arisca_cic_decls.all (sfCheckDeclLevelsLeBool 5 5) = true)) ∧
    -- 2. Real 5-stage deps, PURE `sf3bAdCode`/`sfModeVAdCodeWithNb` exec, & `bvSolveVerifiedBin`:
    (Sf5StageCanonDeps witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id ∧
      "lk_sf_corevm_exec_cb" ∈ witBridgeL1Mod.fns.map Fn.name ∧
      SfAdOpsRoMatch witBridgeRo 0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64
        0x80000140#64 ∧
      SfIndOpsRoMatch witBridgeRo 0x80000150#64 0x80000160#64 0x80000170#64 0x80000180#64
        0x80000190#64 0x800001A0#64 ∧
      (∃ mUpEnv : Mem 64,
        let Q := fun (r : Tup Val [i64]) (m' : Mem 64) => r = (0#64, ()) ∧ m' = mUpEnv
        let a := (0x100000#64, 0x200000#64, 1#64, 0x300000#64, ())
        Ψ3b 0x800001C0#64 [i64, i64, i64, i64] [i64] a mUpEnv Q (fun _ _ _ _ => False) ∧
        Ψ3bNb 0x800001C0#64 [i64, i64, i64, i64] [i64] a mUpEnv Q (fun _ _ _ _ => False) ∧
        ΨmvNb 0x800001C0#64 [i64, i64, i64, i64] [i64] a mUpEnv Q (fun _ _ _ _ => False)) ∧
      (∀ nm as bs xs m Q X, sfMasterTcIndCbClosedEnv witBridgeRo Ψ3b nm as bs xs m Q X →
        ∃ f ∈ sfMasterTcIndCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd witBridgeRo (sfMasterTcIndCbClosedEnv witBridgeRo Ψ3b) Ψ3b f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
      (∀ nm as bs xs m Q X, sfMasterTcIndCbClosedEnv witBridgeRo ΨmvNb nm as bs xs m Q X →
        ∃ f ∈ sfMasterTcIndCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd witBridgeRo (sfMasterTcIndCbClosedEnv witBridgeRo ΨmvNb) ΨmvNb f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
      (∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
         (cfgP : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) (fun _ => 0)
           (fun _ => True)),
        cfgP.base.hooks = 0#64 ∧
        SfStrictModeVAllClosedBundle witBridgeRo cfgP Ψ3b ∧
        SfStrictModeVAllClosedBundle witBridgeRo cfgP Ψ3bPlain ∧
        SfStrictModeVAllClosedBundle witBridgeRo cfgP ΨmvNb ∧
        (∀ (body : Func qbe3Sig [i64]),
          (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
          ∃ Γb : Env, ModuleOk Γb bvSolveVerifiedBin.unit.mod ∧
            ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
              Func.wp Γb body xs m Q X) ∧
        (∃ rc : UInt64, rc = 0 ∧
          NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc))) ∧
    -- 3. Live Mode-V (`hooks ≠ 0`, `headPin = some 1`, live `lkNameGenMem`) on mapped `m0`:
    (CodeSpecLe Ψ3b Ψlive ∧ CodeSpecLe ΨmvNb ΨliveNb ∧
      ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
        let cfg := sfuWitCfgModeV budC oc
        let R0 := rcAdd1 (rcUnit pSort0) pSort1
        let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
        let Qacc (Ψ : CodeSpecEnv) : Post t1 := fun (ar, ()) m1 => ∃ H1,
          LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
          SfStrictTcInvHAt cfg Ψ SfFVarStore.empty H1
            (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 .empty [] 100 m1 ∧
          (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H1 ngPfx pfxNm ∧
            (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆ Rng) m1) ∧
          (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m1)
        cfg.base.hooks ≠ 0#64 ∧ Fr0.headPin = some 1#64 ∧
        SfStrictTcInvHAt cfg Ψlive SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 ∧
        SfStrictTcInvHAt cfg ΨliveNb SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 ∧
        SfStrictModeVAllClosedBundle witBridgeRo cfg Ψlive ∧
        SfStrictModeVAllClosedBundle witBridgeRo cfg ΨliveNb ∧
        ΓindLive "lk_tc_accel_dispatch" t2 t1 (sfuWitTc, pSort0, ()) m0 (Qacc Ψlive)
          (fun _ _ _ _ => False) ∧
        ΓindLiveNb "lk_tc_accel_dispatch" t2 t1 (sfuWitTc, pSort0, ()) m0 (Qacc ΨliveNb)
          (fun _ _ _ _ => False) ∧
        ΓindLive "lk_sf_tc_unfold_definition" t2 t1 (sfuWitTc, pSort0, ()) m0 (Qacc Ψlive)
          (fun _ _ _ _ => False) ∧
        (∀ (L1M : LeanQbe.T.Module) (semP semM : Env → Env),
          let L2 := witBridgeL2Mod; let ro := witBridgeRo; let nb := [bvSolveVerifiedBin]
          Sf5StageCanonDeps L1M L2 L2 semP semM →
          Env.le (sfFullTcEnv Ψlive sfMasterBotRemEnv) (sfCanonΓ2 L1M L2 L2 semP semM true ro) →
          Env.le (sfAssemblyFullEnv Ψlive sfMasterBotRemEnv)
            (sfCanonΓ2 L1M L2 L2 semP semM true ro) →
          sfCanonΓ L1M L2 L2 semP semM true ro "lk_tc_accel_dispatch" t2 t1
            (sfuWitTc, pSort0, ()) m0 (Qacc Ψlive) (fun _ _ _ _ => False) ∧
          sfCanonΓWithNb L1M L2 L2 semP semM nb ro "lk_tc_accel_dispatch" t2 t1
            (sfuWitTc, pSort0, ()) m0 (Qacc Ψlive) (fun _ _ _ _ => False) ∧
          sfCanonΓWithNb L1M L2 L2 semP semM nb ro "lk_sf_tc_unfold_definition" t2 t1
            (sfuWitTc, pSort0, ()) m0 (Qacc Ψlive) (fun _ _ _ _ => False) ∧
          (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψlive "lk_sf_ad_check"
            [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
            sf3bAdCode L1M L2 L2 semP semM true ro witBridgeAddrs.checkFn
              [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
            sf3bAdCodeWithNb L1M L2 L2 semP semM nb ro witBridgeAddrs.checkFn
              [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
          (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψlive "lk_sf_ad_ensure_sort"
            [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
            sf3bAdCode L1M L2 L2 semP semM true ro witBridgeAddrs.ensureSortFn
              [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
          (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψlive "lk_sf_ad_is_prop"
            [i64, i64, i32, i64, i64] [i32] xs m Q X →
            sf3bAdCode L1M L2 L2 semP semM true ro witBridgeAddrs.isPropFn
              [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
          (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψlive "lk_sf_ad_is_def_eq"
            [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
            sf3bAdCode L1M L2 L2 semP semM true ro witBridgeAddrs.isDefEqFn
              [i64, i64, i32, i64, i64, i64] [i32] xs m Q X))) := by
  let Ψ3b := sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id true witBridgeRo
  let ΨmvNb := sfModeVAdCodeWithNb witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id
    [bvSolveVerifiedBin] witBridgeRo
  let Ψlive := sfUnionCodeSpec sfMissCodeSpecEnv Ψ3b
  let ΨliveNb := sfUnionCodeSpec sfMissCodeSpecEnv ΨmvNb
  have hMono3b := sf3bAdCode_specMono witBridgeDeps true witBridgeRo witBridge_corevm_mem
  have hMonoMvNb :=
    sfModeVAdCodeWithNb_specMono witBridgeDeps [bvSolveVerifiedBin] witBridgeRo witBridge_corevm_mem
  have hMonoLive := specMono_of_union sfMissCodeSpecEnv_mono hMono3b
  have hMonoLiveNb := specMono_of_union sfMissCodeSpecEnv_mono hMonoMvNb
  have hDiag := sfKissat_streamPolicy_diagnosis
  have hAll6 := sfUnivStepStreamPolicyOk_all6_streams_uncond
  have hLvl6 := sfAll6Streams_maxLevel_le7
  obtain ⟨budC, oc, pSort0, pSort1, H0, m0, hMeta, hInv0, _, hS0, _, _⟩ := sfaWit_base_inv
  let cfg := sfuWitCfgModeV budC oc
  let cfgP : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) (fun _ => 0)
      (fun _ => True) :=
    { base := { cfg.base with hooks := 0#64 }, R_env := cfg.R_env, envPNe := cfg.envPNe }
  have hAccP := wit_plain_accelSound_bot cfgP rfl
  have hBvP := sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb witBridgeDeps witBridgeRo
    witBridge_corevm_mem cfgP hMeta
    ((sfBotCodeSpec_le_sf3bAdCode witBridgeL1Mod witBridgeL2Mod witBridgeL2Mod id id true
        witBridgeRo).trans
      (sf3bAdCode_le_sfModeVAdCodeWithNb witBridgeDeps [bvSolveVerifiedBin] witBridgeRo)) hAccP
  obtain ⟨hsiEmpty, hwpEmpty⟩ := bvSolve_nonvacuous_empty
  obtain ⟨rcU, hsiU⟩ :=
    bvSolve_universal_alignedSlabIndep ByteArray.empty ByteArray.empty 0 hwpEmpty
  have hrcEq : rcU = 0 := (evalNativeBinRc_eq_of_alignedSlabIndep hsiU hwpEmpty).symm.trans
    (evalNativeBinRc_eq_of_alignedSlabIndep hsiEmpty hwpEmpty)
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 from by decide
  have hAt0None := SfStrictTcLctxInvH.to_strictAt (cfg := cfg) (Ψ := sfMissCodeSpecEnv)
    (fvSt := SfFVarStore.empty) (ng := ⟨.anonymous, 0⟩) (H := H0) (R := R0)
    (Fr := ⟨Fr0.tcFr, none⟩) (Δ := .empty) (lps := []) (k := 100) ⟨hInv0, fun _ h => by cases h⟩
  have hHead1 : ∃ Rcur, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rcur) m0 := by
    obtain ⟨⟨_, dyn, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, hmem⟩, _⟩ := hAt0None
    have hdyn1 : dyn.head = 1#64 := hch
    rw [hdyn1] at hmem; unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  have hAt0Miss : SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty []
      100 m0 := ⟨hAt0None.1, fun h hh => by injection hh with hEq; subst hEq; exact hHead1⟩
  have hAt0Live := wit_strictAt_codeSpec_lift (CodeSpecLe.union_left sfMissCodeSpecEnv Ψ3b) hAt0Miss
  have hAt0LiveNb :=
    wit_strictAt_codeSpec_lift (CodeSpecLe.union_left sfMissCodeSpecEnv ΨmvNb) hAt0Miss
  have hModeVMiss := sfStrictModeVAccelSound_miss_witness cfg hHooksNe
  have hBdlLive := sfStrict_modeV_allClosed_masterCbClosed_certified witBridgeRo cfg Ψlive
    hMonoLive hMeta (sfStrictModeVAccelSound_codeSpec_lift (CodeSpecLe.union_left _ _) hModeVMiss)
  have hBdlLiveNb := sfStrict_modeV_allClosed_masterCbClosed_certified witBridgeRo cfg ΨliveNb
    hMonoLiveNb hMeta (sfStrictModeVAccelSound_codeSpec_lift (CodeSpecLe.union_left _ _) hModeVMiss)
  have hS0Den : denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) [] (fun _ => 0) H0 .empty
      pSort0 (.sort .zero) := ⟨.sort .zero, hS0, rfl, trExprCohSub_of_noProj trivial, .sort rfl⟩
  have hS0Ty : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hS0Reach : sfRcReach cfg H0 R0 pSort0 :=
    TwoZoneReach.root (by unfold rcSupp rcFull R0 rcAdd1 rcUnit; rw [ite_eq_left rfl]; omega)
  have hS0Spine : ∀ fn revA, hS0Den.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64) := by
    intro fn revA hsp
    rw [liveExprIn_func hAt0Live.to_invH.to_heapWf hS0Den.choose_spec.1 hS0] at hsp
    have hNil : revA = [] := by
      cases hr : revA.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hr
      | cons _ _ =>
        rw [← List.reverse_reverse revA, hr] at hsp
        simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at hsp; cases hsp
    subst hNil
    have hFn : fn = .sort .zero := by simpa [lkMkAppSpine] using hsp.symm
    exact ⟨by decide, fun _ _ hc => by rw [hFn] at hc; cases hc⟩
  let Qacc (Ψ : CodeSpecEnv) : Post t1 := fun (ar, ()) m1 => ∃ H1,
    LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
    SfStrictTcInvHAt cfg Ψ SfFVarStore.empty H1
      (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 .empty [] 100 m1 ∧
    (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H1 ngPfx pfxNm ∧
      (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆ Rng) m1) ∧
    (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m1)
  have hAccLive := sfMasterTcCbClosedEnv_sub_indCbClosed witBridgeRo Ψlive _ _ _ _ _ _ _
    (hBdlLive.accel_modeV_at SfFVarStore.empty H0 R0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      (.sort (.succ .zero)) m0 (Qacc Ψlive) trivial hAt0Live hS0Den hS0Ty fun ar H1 m1 hle hat _ =>
        let ⟨h1, h2⟩ := wit_extract_ng_pin hat rfl; ⟨H1, hle, hat, h1, h2⟩)
  have hAccLiveNb := sfMasterTcCbClosedEnv_sub_indCbClosed witBridgeRo ΨliveNb _ _ _ _ _ _ _
    (hBdlLiveNb.accel_modeV_at SfFVarStore.empty H0 R0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      (.sort (.succ .zero)) m0 (Qacc ΨliveNb) trivial hAt0LiveNb hS0Den hS0Ty
      fun ar H1 m1 hle hat _ => let ⟨h1, h2⟩ := wit_extract_ng_pin hat rfl; ⟨H1, hle, hat, h1, h2⟩)
  have hUnfLive := sfMasterTcCbClosedEnv_sub_indCbClosed witBridgeRo Ψlive _ _ _ _ _ _ _
    (hBdlLive.unfoldDef_modeV_at SfFVarStore.empty H0 R0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      (.sort (.succ .zero)) m0 (Qacc Ψlive) trivial hAt0Live hS0Reach hS0Den hS0Ty
      (fun _ _ h => by simp [UnivTcCicUnifiedWp.lkEnvEmpty, LkEnv.find?] at h) hS0Spine
      (fun _ _ h => by simp [UnivTcCicUnifiedWp.lkEnvEmpty, LkEnv.find?] at h)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, hf, _⟩ => by
        simp [UnivTcCicUnifiedWp.lkEnvEmpty, LkEnv.find?] at hf)
      fun nxt H1 m1 hle hat _ => let ⟨h1, h2⟩ := wit_extract_ng_pin hat rfl; ⟨H1, hle, hat, h1, h2⟩)
  have hAccLive2 := wit_env_tc_cast hAccLive (rfl : cfg.base.tc = sfuWitTc)
  have hUnfLive2 := wit_env_tc_cast hUnfLive (rfl : cfg.base.tc = sfuWitTc)
  refine ⟨⟨sfUnivStepStreamPolicyOk_kissat_uncond, sfStreamPolicyOn_kissat_uncond,
      hDiag.2.2.2.2.1, hDiag.2.2.2.2.2.1, hDiag.2.2.2.2.2.2,
      sfKissat_nonHook8_stateless_policy.2,
      ⟨hAll6.2.1, hAll6.2.2.1, hAll6.2.2.2.1, hAll6.2.2.2.2.1, hAll6.2.2.2.2.2.1⟩,
      fun d hd => (sfKissat10_maxLevel_le7.2.2 d hd).1,
      ⟨hLvl6.1.2, hLvl6.2.1.2, hLvl6.2.2.1.2, hLvl6.2.2.2.1.2, hLvl6.2.2.2.2.1.2,
        hLvl6.2.2.2.2.2.2⟩⟩,
    ⟨witBridgeDeps, witBridge_corevm_mem, witBridge_adRo, witBridge_indRo,
     ⟨_, witBridge_pure_sf3bAdCode_exec_modeV_cb⟩,
     sfMasterTcIndCbClosedEnv_sound witBridgeRo Ψ3b hMono3b,
     sfMasterTcIndCbClosedEnv_sound witBridgeRo ΨmvNb hMonoMvNb,
     ⟨budC, oc, cfgP, rfl,
      sfStrict_modeV_allClosed_sf3bAdCode_certified witBridgeDeps true witBridgeRo
        witBridge_corevm_mem cfgP (sfBotCodeSpec_le_sf3bAdCode _ _ _ _ _ true _) hMeta hAccP,
      sfStrict_modeV_allClosed_sf3bAdCode_certified witBridgeDeps false witBridgeRo
        witBridge_corevm_mem cfgP (sfBotCodeSpec_le_sf3bAdCode _ _ _ _ _ false _) hMeta hAccP,
      hBvP.1, hBvP.2, ⟨rcU, hrcEq, hsiU⟩⟩⟩,
    CodeSpecLe.union_right sfMissCodeSpecEnv Ψ3b,
    CodeSpecLe.union_right sfMissCodeSpecEnv ΨmvNb,
    ⟨budC, oc, pSort0, pSort1, H0, m0, hHooksNe, rfl, hAt0Live, hAt0LiveNb, hBdlLive, hBdlLiveNb,
     hAccLive, hAccLiveNb, hUnfLive, ?_⟩⟩
  intro _ _ _; dsimp only; intro depsM hL2 hL2A
  with_reducible_and_instances
    have res :=
      witBridge_live_transfer (Ψ := Ψlive) depsM hL2 hL2A hAccLive2 hUnfLive2
        (Env.le_refl _) (Env.le_refl _)
  refine ⟨?_, ?_, ?_, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1, res.2.2.2.2.2.2⟩
  · with_reducible_and_instances exact res.1
  · with_reducible_and_instances exact res.2.1
  · with_reducible_and_instances exact res.2.2.1

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``witBridgeDeps, ``sfTcEnvBridge_kissat_and_modeV_sf3bAdCode_zero_hyp] do
    let some ci := env.find? nm | throwError "missing decl {nm}"
    if ci.type.isForall then
      throwError "expected 0-hypothesis theorem (isForall = false) for {nm}, got {ci.type}"

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 witBridgeL1Mod
#assert_std3 witBridgeL2Mod
#assert_std3 witBridgeRo
#assert_std3 witBridgeAddrs
#assert_std3 witBridgeDeps
#assert_std3 sfTcEnvBridge_kissat_and_modeV_sf3bAdCode_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeWitness
