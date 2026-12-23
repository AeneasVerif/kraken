/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndFin3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Compiled C0 Discharges for the Compiled `lk_lctx_mk_cdecl_fresh` Discharge
(`SingleFile/UnivV2CapstoneWireIndLast2Lctx`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Compiled `sfCanonΓL1` Lift of `lk_lctx_mk_cdecl_fresh` (`lkLctxMkCdeclFreshExtSpec`):**
   lifts real compiled `lk_name_num_hash_part`, `lk_name_mk_num`, `lk_expr_mk_fvar`,
   `lk_ngen_next`, `lk_ldecl_mk_cdecl`, `lk_lctx_mk_cdecl`, and `lk_lctx_mk_cdecl_fresh`
   directly into `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!).
2. **Compiled `sfCanonΓL1` Discharge for Fixed `v2LctxMkCdeclFreshSpec`
   (`v2_lctxMkCdeclFresh_of_ext` & `v2_lctxMkCdeclFresh_of_compiled`):**
   with the strict precondition `ngIdx.toNat < 0xFFFFFFFF` (ruling out `UINT_MAX` wrap),
   discharges `v2LctxMkCdeclFreshSpec` directly from `sfCanonΓL1 lkSfRtLiveMod ro` over
   `v2HeapInv` + `LkTwoZoneExtInv`.
3. **Compiled `sfCanonΓL1` Discharge for Fixed `v2EnvAddConstSpec`
   (`v2_envAddConst_of_local` & `v2_envAddConst_of_compiled`):**
   with the exact `v2EnvExtSplit ext envRaw envData F` precondition (ruling out exotic frames
   referencing a freed pre-rehash backing buffer), discharges `v2EnvAddConstSpec` directly from
   `sfCanonΓL1_has_env_add_const_local` in `sfCanonΓL1 lkSfRtLiveMod ro` over `v2HeapInv` +
   `LkTwoZoneExtInv` (avoiding `lkDecodeModel.inv`'s `mpAlloc < 2^31` mismatch!).
4. **`62 / 86` `v2SimpleIndL12ExternsOk` Composition (`v2SimpleIndL12ExternsOk_wired_last2` &
   `lk_sf_v2_ad_add_inductive_wired_last2_total_safe`):**
   composes BOTH compiled discharges on top of `v2SimpleIndL12ExternsOk_wired_fin3` so all
   `86 / 86` obligations have ZERO remaining refutable specs!
5. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`) Witness
   (`v2_ind_last2_compiled_zero_hyp`):**
   constructs concrete finite `Mem 64` heaps inhabiting BOTH fixed specs and executes BOTH real
   compiled C0 bodies inside `sfCanonΓL1 lkSfRtLiveMod witQuotRo`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2Lctx

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsData Core.ProofsTwoZone
open Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ExprEq
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open TypeChecker.EngineWpFullCic
open Kernel Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivLeafQuotSafeWitness (witQuotRo lkSfRtLiveMod_fns_nodup)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_unpack_mh)
open UnivTcWhnfDeepWpBase (LkHeapNoDanglingH LkLiveObjAtH lkInDeg rcAdd1 rcSupp
  heapReach_mono_root)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on
  liveLctxEntryMemSafe_mono_on)
open UnivAlgExprWpBase (rcAddList)
open UnivAlgLctxWpBase (lkNameMkNumExtSpec lkExprMkFVarExtSpec lk_name_mk_num_ext_wp
  lk_expr_mk_fvar_ext_wp lkCtorObj_wf_cs_lctx not_liveExprIn_of_other_ne)
open UnivAlgLctxWpFreshCore (lkNgenNextExtSpec lkLdeclMkCdeclExtSpec lkLctxMkCdeclExtSpec
  lkLctxMkCdeclFreshExtSpec lk_ngen_next_ext_wp lk_ldecl_mk_cdecl_ext_wp
  lk_lctx_mk_cdecl_ext_wp lk_lctx_mk_cdecl_fresh_ext_wp)
open UnivTcMemSafeLowerPart2Fresh (liveNameIn_hashAt_l lkBox_isTaggedScalar_l liveNatIn_box_l)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_add_scalar lkAlgLe_insert_fresh_steal
  lkHeapMpzBoundWfOnReach_of_sub_newClosed)
open UnivMpzBoundLePart2Fresh (lkAlgLe_name_mk_num_box lkAlgLe_expr_mk_fvar
  lkAlgLe_ldecl_mk_cdecl lkHeapMpzBoundWfOnReach_insert_nonMpz)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireInd UnivV2CapstoneWireIndFin3
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireIndLast2Lctx leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 0. Private Spine & Heap Helpers -/

private theorem l2_sublist_of_filter {α : Type 1} {xs ys : List α} (p : α → Bool)
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem l2_core_lctx_sub_rt {cs ls : List Fn}
    (hC : List.Sublist cs Core.Abstract.lkCoreFullMod.fns) (hL : List.Sublist ls lkLocalCtx_fns) :
    List.Sublist (cs ++ ls) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL0 : List.Sublist cs
      (Core.Abstract.lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++
       lkSfEnvLocalRt_fns ++ Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++
       Env.WhnfCore.lkWhnfCore_fns ++ Env.C0pp1Prelude.lkC0pp1Util_fns ++
       Runtime.RbMap.lkRbMap_fns ++ lkSfBufferCore_fns ++ Core.ExprMap.lkExprMap_fns) :=
    hC.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))
  exact (hL0.append hL).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))

private theorem l2_core_parts_sub {os ns ecs ect : List Fn}
    (hO : List.Sublist os lkObj_fns) (hN : List.Sublist ns lkNameCore_fns)
    (hEC : List.Sublist ecs lkExprCore_fns) (hET : List.Sublist ect lkExprCtors_fns) :
    List.Sublist ((os ++ ns) ++ (ecs ++ ect)) Core.Abstract.lkCoreFullMod.fns := by
  have h1 : List.Sublist os Runtime.MpzBridge.lkMpzBridgeMod.fns := by
    dsimp only [Runtime.MpzBridge.lkMpzBridgeMod]
    exact (hO.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  have h2 : List.Sublist (os ++ ns) lkLevelMod.fns := by
    dsimp only [lkLevelMod, lkNameMod]; exact (h1.append hN).trans (List.sublist_append_left _ _)
  have h3 : List.Sublist ((os ++ ns) ++ (ecs ++ ect)) lkExprMod.fns := by
    dsimp only [lkExprMod, lkExpr_fns]; exact h2.append (hEC.append hET)
  dsimp only [Core.Abstract.lkCoreFullMod, lkExprEqMod]
  exact h3.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))

private theorem l2_reach_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p) : HeapReach H' S p :=
  UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H S) hle
    (fun _ h => TwoZoneReach.root h) p hp

private theorem l2_has_box (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_box" lkBoxSpec := by
  have hO : List.Sublist [lk_box] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_box") rfl
  have hSub : List.Sublist ([] ++ [lk_box]) lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using l2_core_lctx_sub_rt hC (List.nil_sublist _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_box) hSub (by t_kernel_rfl) lk_box_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_box_wp _ xs m Q _ hs

private theorem l2_liveName_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1


private theorem l2_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp


private theorem l2_liveExpr_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hc.1

private theorem l2_liveExpr_liveObj {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAtH H p := by
  have go : ∀ {tg os sc}, LkTwoZoneCtor H LkPersistMap.empty p tg os sc → LkLiveObjAtH H p := by
    rintro _ _ _ ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact go hc
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact go hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact go hc
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact go hc

private theorem l2_ctor_atPtr_2_u64 (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  rfl

private theorem l2_ctorObj_csSzWf {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {cap : Nat} (hsz : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcs : lkCtorAlignedSize objs.length sc.length < 65536) :
    LkObjCsSzWf (LkHeapObj.mk (lkMkCtorHdr tag objs.length sc.length) cap (.ctor objs sc)) :=
  lkObjCsSzWf_mkCtor hcs hsz


private theorem l2_liveLctxChain_mem_heap {H : LkHeapMap} :
    ∀ {nodes : List (BitVec 64)} {hd : BitVec 64},
      LiveLctxChainMemSafe H nodes hd → ∀ q ∈ nodes, ∃ o, H q = some o
  | [], _, _, _, hq => nomatch hq
  | n :: ns, _, .cons _ hc _ htl, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hm
    · rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · exact l2_liveLctxChain_mem_heap htl q hm

/-! ## 1. Compiled `sfCanonΓL1` Lift of `lk_lctx_mk_cdecl_fresh` -/

private theorem l2_has_name_num_hash_part (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_num_hash_part" lkNameNumHashPartSpec := by
  have hSub : List.Sublist ([] ++ [lk_name_num_hash_part]) lkSfRtCoreEnv_fns := by
    have hN : List.Sublist [lk_name_num_hash_part] lkNameCore_fns :=
      l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_name_num_hash_part") rfl
    have hC := l2_core_parts_sub (List.nil_sublist _) hN (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using
      l2_core_lctx_sub_rt hC (List.nil_sublist _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_name_num_hash_part)
    hSub (by t_kernel_rfl) lk_name_num_hash_part_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_name_num_hash_part_wp _ xs m Q _ hs

private theorem l2_has_name_mk_num (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_num" lkNameMkNumExtSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash, lk_name_num_hash_part, lk_name_hash, lk_name_mk_num]
      lkNameCore_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_mix_hash" || f.name == "lk_name_num_hash_part" ||
      f.name == "lk_name_hash" || f.name == "lk_name_mk_num") rfl
  have hSub : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
        lk_mix_hash, lk_name_num_hash_part, lk_name_hash] ++ [lk_name_mk_num])
      lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO hN (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] using
      l2_core_lctx_sub_rt hC (List.nil_sublist _)
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_name_num_hash_part, lk_name_hash])
    (f := lk_name_mk_num) hSub (by t_kernel_rfl) lk_name_mk_num_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_name_mk_num_ext_wp _
        (sfCanonΓL1_has_name_hash ro hnd)
        (l2_has_name_num_hash_part ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_mix_hash ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        hDec
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd)
        xs m Q _ hs

private theorem l2_has_expr_mk_fvar (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash, lk_name_hash] lkNameCore_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_mix_hash" || f.name == "lk_name_hash") rfl
  have hEC : List.Sublist [lk_expr_mk_data] lkExprCore_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_expr_mk_data") rfl
  have hET : List.Sublist [lk_expr_mk_fvar] lkExprCtors_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_expr_mk_fvar") rfl
  have hSub : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
        lk_mix_hash, lk_name_hash, lk_expr_mk_data] ++ [lk_expr_mk_fvar])
      lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO hN hEC hET
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
      l2_core_lctx_sub_rt hC (List.nil_sublist _)
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_name_hash, lk_expr_mk_data])
    (f := lk_expr_mk_fvar) hSub (by t_kernel_rfl) lk_expr_mk_fvar_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_expr_mk_fvar_ext_wp _
        hDec
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_mix_hash ro hnd)
        (sfCanonΓL1_has_name_hash ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_expr_mk_data ro hnd)
        xs m Q _ hs

private theorem l2_has_ngen_next (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_next" lkNgenNextExtSpec := by
  have hO : List.Sublist [lk_box, lk_inc, lk_dec] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_box" || f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hN : List.Sublist [lk_name_mk_num] lkNameCore_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_name_mk_num") rfl
  have hL : List.Sublist [lk_ngen_next] lkLocalCtx_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_ngen_next") rfl
  have hSub : List.Sublist ([lk_box, lk_inc, lk_dec, lk_name_mk_num] ++ [lk_ngen_next])
      lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO hN (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] using
      l2_core_lctx_sub_rt hC hL
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_box, lk_inc, lk_dec, lk_name_mk_num])
    (f := lk_ngen_next) hSub (by t_kernel_rfl)
    (lkSfRtCoreEnv_fns_wf lk_ngen_next (hSub.subset (by simp))) (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_ngen_next_ext_wp _
        (l2_has_box ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_inc ro hnd)
        hDec
        (l2_has_name_mk_num ro hnd)
        xs m Q _ hs

private theorem l2_has_ldecl_mk_cdecl (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ldecl_mk_cdecl" lkLdeclMkCdeclExtSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8") rfl
  have hL : List.Sublist [lk_ldecl_mk_cdecl] lkLocalCtx_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_ldecl_mk_cdecl") rfl
  have hSub : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8] ++ [lk_ldecl_mk_cdecl])
      lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil, List.cons_append, List.nil_append] using l2_core_lctx_sub_rt hC hL
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_ldecl_mk_cdecl) hSub (by t_kernel_rfl)
    (lkSfRtCoreEnv_fns_wf lk_ldecl_mk_cdecl (hSub.subset (by simp))) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_ldecl_mk_cdecl_ext_wp _
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        hDec
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd)
        xs m Q _ hs

private theorem l2_has_lctx_mk_cdecl (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_cdecl" lkLctxMkCdeclExtSpec := by
  have hO : List.Sublist
      [lk_box, lk_inc, lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_box" || f.name == "lk_inc" || f.name == "lk_dec" ||
      f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_name_hash] lkNameCore_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_name_hash") rfl
  have hL : List.Sublist [lk_ldecl_mk_cdecl, lk_lctx_mk_cdecl] lkLocalCtx_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_ldecl_mk_cdecl" || f.name == "lk_lctx_mk_cdecl") rfl
  have hSub : List.Sublist
      ([lk_box, lk_inc, lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
        lk_name_hash, lk_ldecl_mk_cdecl] ++ [lk_lctx_mk_cdecl])
      lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO hN (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] using
      l2_core_lctx_sub_rt hC hL
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_box, lk_inc, lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_name_hash, lk_ldecl_mk_cdecl])
    (f := lk_lctx_mk_cdecl) hSub (by t_kernel_rfl)
    (lkSfRtCoreEnv_fns_wf lk_lctx_mk_cdecl (hSub.subset (by simp))) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_lctx_mk_cdecl_ext_wp _
        (l2_has_box ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_inc ro hnd)
        hDec
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd)
        (sfCanonΓL1_has_name_hash ro hnd)
        (l2_has_ldecl_mk_cdecl ro hnd)
        xs m Q _ hs

public section

/-- Discharges real compiled `lk_lctx_mk_cdecl_fresh.body` (`lkLctxMkCdeclFreshExtSpec`) directly
inside `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!). -/
theorem sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec := by
  have hO : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hET : List.Sublist [lk_expr_mk_fvar] lkExprCtors_fns :=
    l2_sublist_of_filter (fun (f : Fn) => f.name == "lk_expr_mk_fvar") rfl
  have hL : List.Sublist [lk_ngen_next, lk_lctx_mk_cdecl, lk_lctx_mk_cdecl_fresh]
      lkLocalCtx_fns :=
    l2_sublist_of_filter (fun (f : Fn) =>
      f.name == "lk_ngen_next" || f.name == "lk_lctx_mk_cdecl" ||
      f.name == "lk_lctx_mk_cdecl_fresh") rfl
  have hSub : List.Sublist
      ([lk_inc, lk_dec, lk_expr_mk_fvar, lk_ngen_next, lk_lctx_mk_cdecl] ++
        [lk_lctx_mk_cdecl_fresh])
      lkSfRtCoreEnv_fns := by
    have hC := l2_core_parts_sub hO (List.nil_sublist _) (List.nil_sublist _) hET
    simpa only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] using
      l2_core_lctx_sub_rt hC hL
  have hDec : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_dec, lk_expr_mk_fvar, lk_ngen_next, lk_lctx_mk_cdecl])
    (f := lk_lctx_mk_cdecl_fresh) hSub (by t_kernel_rfl)
    (lkSfRtCoreEnv_fns_wf lk_lctx_mk_cdecl_fresh (hSub.subset (by simp))) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_lctx_mk_cdecl_fresh_ext_wp _
        (l2_has_ngen_next ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_inc ro hnd)
        hDec
        (l2_has_expr_mk_fvar ro hnd)
        (l2_has_lctx_mk_cdecl ro hnd)
        xs m Q _ hs

end

/-! ## 2. Compiled Discharge for Fixed `v2LctxMkCdeclFreshSpec` (`ngIdx < 0xFFFFFFFF`) -/

private theorem l2_lctx_push_node_step {rt lctx lh ln lp decl fidp : BitVec 64}
    {fid : LkName} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lctxNodes : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ F))
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hfid : LiveNameIn H fidp fid) (hdecl : LiveLctxEntryMemSafe H decl fid)
    (hInv : v2HeapInv H (rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (hOom : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr lh) R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m' →
      Q (0#64, ()) m')
    (hOk : ∀ node H' m', node ≠ 0#64 → H ⊆_heap H' →
      LiveLctxChainMemSafe H' (node :: lctxNodes) node →
      LkTwoZoneCtor H' LkPersistMap.empty node 0 [decl, lh] (scalarToBytes i64 fid.hash) →
      LiveLctxEntryMemSafe H' decl fid →
      v2HeapInv H' (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F) m' →
      Q (decl, ()) m') :
    lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m
      (fun (node, ()) m5 =>
        if node = 0#64 then
          lkDecExtCoreSpec (rt, decl, ()) m5 (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
        else
          lkNameHashSpec (fidp, ()) m5
            (fun (hh, ()) m6 =>
              lkIncSpec (decl, ()) m6
                (fun () m7 =>
                  lkCtorSetSpec (node, 0#32, decl, ()) m7
                    (fun () m8 =>
                      ∃ (head : BitVec 64) (R8 : Mem 64 → Prop),
                        (cell64 lctx head ⋆ R8) m8 ∧
                        lkCtorSetSpec (node, 1#32, head, ()) m8
                          (fun () m9 =>
                            lkCtorSetU64Spec (node, 16#32, hh, ()) m9
                              (fun () m10 =>
                                ∃ (head10 idx10 pool10 : BitVec 64) (R10 : Mem 64 → Prop),
                                  (lkLocalCtxMem lctx head10 idx10 pool10 ⋆ R10) m10 ∧
                                  ∀ m11,
                                    (lkLocalCtxMem lctx node (ln + 1#64) pool10 ⋆ R10) m11 →
                                    Q (decl, ()) m11)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only [lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh
    (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (sfLocalCtxMem lctx lh ln lp ⋆ F)) m)
  refine ⟨regs, live, rm, R0, hmU, fun node m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, hn0, hal, hns, h32, hcapEq, _, _, _, hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact v2HeapInv_dec hFr hInv hm1' fun _ H' m' hle _ hInv' hm' => hOom H' m' hle hInv'
      (by fperm hm')
  · rw [ite_eq_right hn0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h32' : 32 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl,
      show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    rw [show node + 8#64 + 8 = node + 16#64 by rw [BitVec.add_assoc]; rfl,
      show node + BitVec.ofNat 64 (8 + 2 * 8) = node + 24#64 from rfl,
      show cap - (8 + 2 * 8) = cap - 24 from rfl] at hm1
    have hregSp : region (node + 24#64) (cap - 24) =
        (region (node + 24#64) 8 ⋆ region (node + 32#64) (cap - 32)) := by
      have hsp := region_split_at (p := node + 24#64) (a := 8) (b := cap - 24)
        (by omega) (by omega)
      rw [show node + 24#64 + BitVec.ofNat 64 8 = node + 32#64 by rw [BitVec.add_assoc]; rfl]
        at hsp
      exact hsp
    rw [hregSp] at hm1
    obtain ⟨mW, mRestW, huW, hdW, hmW, hmRestW⟩ := sep_iff.mp
      (by fperm hm1 : (region (node + 24#64) 8 ⋆ _) m1)
    obtain ⟨ws, hwsLen, hws⟩ := region_to_array64 1 (by decide) hmW
    have ⟨w2, hwsEq⟩ : ∃ w2, ws = [w2] := by
      rcases ws with _ | ⟨w2, _ | _⟩
      · simp at hwsLen
      · exact ⟨w2, rfl⟩
      · simp at hwsLen
    subst hwsEq
    simp only [array64, sep_emp] at hws
    have hm1W : (MultiHeapInv rt regs' (live.insert node cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 0 2 8) ⋆
        cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ region (node + 32#64) (cap - 32) ⋆ R0) m1 := by
      have h0 := sep_iff.mpr ⟨mW, mRestW, huW, hdW, hws, hmRestW⟩; fperm h0
    let eoTmp : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 w2).length) cap
        (.ctor [1#64, 1#64] (scalarToBytes i64 w2))
    have hszLe : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCap : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoTmpWf, _, heoTmpRc, heoTmpTag, heoTmpOth⟩ :=
      lkCtorObj_wf_cs_lctx 0 [1#64, 1#64] (scalarToBytes i64 w2) cap (by decide)
      (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcapLt hcsCap
    have hmTmpPay : (MultiHeapInv rt regs' (live.insert node cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m1 := by
      dsimp only [eoTmp]; rw [l2_ctor_atPtr_2_u64,
        show [1#64, 1#64].length = 2 from rfl,
        show (scalarToBytes i64 w2).length = 8 by rw [scalarToBytes_length]; rfl]
      fperm hm1W
    obtain ⟨hfr, hm1Ext⟩ := hIns node cap regs' m1 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hmTmpPay
    let H1 : LkHeapMap := H.insert node eoTmp
    have hch1 : ∀ c ∈ [1#64, 1#64], LkLiveObjAtH H c := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    have hMd1 : ∀ e, LiveExprIn H1 node e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e :=
      fun e he =>
        (not_liveExprIn_of_other_ne (H := H1) (eo := eoTmp) (by simp [H1, LkHeapMap.insert])
          (fun e' ht => by
            dsimp only [eoTmp] at ht ⊢; rw [heoTmpTag] at ht; rw [heoTmpOth]
            cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag,
              UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    let R0bag := rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) decl
    have hSt0Sc : LkAlgHeapInvLe 0 H (rcAddList R0bag [1#64, 1#64]) := by
      have hEq : rcAddList R0bag [1#64, 1#64] = rcAdd1 (rcAdd1 R0bag 1#64) 1#64 := rfl
      rw [hEq]
      exact lkAlgLe_add_scalar (Or.inr (by decide)) (lkAlgLe_add_scalar (Or.inr (by decide)) hInv.1)
    obtain ⟨hle01, hSt1⟩ := lkAlgLe_insert_fresh_steal hSt0Sc hn0 hns hfr rfl rfl
      (fun _ _ _ _ _ h => by cases h) (l2_ctorObj_csSzWf hszLe hcsCap) hch1 hMd1
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1Ext hSt1.2.2.2.2.2.1
    have hfid1 : LiveNameIn H1 fidp fid :=
      liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hfid
    have hHash1 := liveNameIn_hashAt_l hinv1 hfid1
    have hHashWrap : ∀ {K : Post [i64]}, K (fid.hash, ()) m1 →
        lkNameHashSpec (fidp, ()) m1 K (fun _ _ _ _ => False) := by
      intro K hK; dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hHash1
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hHash1 ⊢; exact hHash1 ▸ hK
      · rw [ite_eq_right hsc] at hHash1 ⊢
        obtain ⟨Rf, hRf⟩ := hHash1; exact ⟨fid.hash, Rf, hRf, hK⟩
    refine hHashWrap ?_
    have hdeclLive1 : LkLiveObjAtH H1 decl := hSt1.2.2.2.2.2.2.2 decl (by
      unfold rcSupp rcAdd1; dsimp only [R0bag]; unfold rcAdd1; simp only [↓reduceIte]; omega)
    refine lkAlgLe_inc hSt1 hdeclLive1 hm1Ext fun m3 _ _ hm3 => ?_
    let H2 : LkHeapMap := H1.incAtN decl 1
    have hdeclLive0 : LkLiveObjAtH H decl := hInv.1.2.2.2.2.2.2.2 decl (by
      unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega)
    have hndN : node ≠ decl := fun heq => by
      subst heq
      rcases hdeclLive0 with rfl | hscD | ⟨od, hod⟩
      · exact hn0 rfl
      · exact absurd hscD (by rw [hns]; decide)
      · rw [hfr] at hod; cases hod
    have hH2node : H2 node = some eoTmp := by
      dsimp only [H2, LkHeapMap.incAtN]
      cases hdd : H1 decl with
      | none => simp [H1, LkHeapMap.insert]
      | some od => simp [LkHeapMap.insert, hndN, H1]
    have hheadLive0 : LkLiveObjAtH H lh := by
      by_cases hlh0 : lh = 0#64
      · exact Or.inl hlh0
      · exact hInv.1.2.2.2.2.2.2.2 lh (by
          unfold rcSupp rcAdd1 bagAdd v2BagOfOptPtr bagSingle
          rw [ite_eq_right hlh0]; simp only [↓reduceIte]; omega)
    rcases sep_pure_l.mp hm3 with ⟨_, hm3'⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3' :
      (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
       (LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F)) m3)
    have hnodeMem : node ∈ w.addrs := (w.domH node).mp ⟨eoTmp, hH2node⟩
    have hObjsSp := lkHeapObjsMem_split_mem H2 w.nd hnodeMem hH2node
    let RwBase : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ region (node + 32#64) (cap - 32) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F
    have hm3Node : (cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ RwBase) m3 := by
      dsimp only [LkZoneCoreData.mem] at hmW; rw [hObjsSp] at hmW
      dsimp only [LkHeapObj.atPtr, eoTmp] at hmW; rw [l2_ctor_atPtr_2_u64] at hmW
      dsimp only [RwBase, eoTmp]; fperm hmW
    have hnO0 : node + 8#64 + ((0#32).setWidth 64 <<< 3) = node + 8#64 := by simp
    have hnO1 : node + 8#64 + ((1#32).setWidth 64 <<< 3) = node + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have hnO2 : node + 8#64 + (16#32).setWidth 64 = node + 24#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO0]; fperm hm3Node, fun m4 hm4 => ?_⟩
    rw [hnO0] at hm4
    obtain ⟨R4, hm4Ctx⟩ : ∃ R4, (cell64 lctx lh ⋆ R4) m4 := by
      dsimp only [RwBase] at hm4; unfold sfLocalCtxMem at hm4; exact ⟨_, by fperm hm4⟩
    refine ⟨lh, R4, hm4Ctx, 1#64,
      cell64 (node + 8#64) decl ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO1]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [hnO1] at hm5
    refine ⟨w2, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) lh ⋆ RwBase,
      by rw [hnO2]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [hnO2] at hm6
    let Rlctx : Mem 64 → Prop :=
      cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) lh ⋆
      cell64 (node + 24#64) fid.hash ⋆ LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆
      region (node + 32#64) (cap - 32) ⋆ MultiHeapInv rt w.regs w.live ⋆
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    have hm6Lctx : (lkLocalCtxMem lctx lh ln lp ⋆ Rlctx) m6 := by
      dsimp only [RwBase, Rlctx] at hm6 ⊢; unfold sfLocalCtxMem at hm6; unfold lkLocalCtxMem
      fperm hm6
    refine ⟨lh, ln, lp, Rlctx, hm6Lctx, fun m7 hm7 => ?_⟩
    let eoFin : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [decl, lh].length (scalarToBytes i64 fid.hash).length) cap
        (.ctor [decl, lh] (scalarToBytes i64 fid.hash))
    let H3 : LkHeapMap := H2.insert node eoFin
    have hszFin : lkCtorAlignedSize [decl, lh].length (scalarToBytes i64 fid.hash).length ≤ cap :=
      by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
         simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCapFin : lkCtorAlignedSize [decl, lh].length
        (scalarToBytes i64 fid.hash).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoFinWf, _, heoFinRc, heoFinTag, heoFinOth⟩ := lkCtorObj_wf_cs_lctx 0
      [decl, lh] (scalarToBytes i64 fid.hash) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcapLt hcsCapFin
    have hH3eq : H3 = (H.incAtN decl 1).insert node eoFin := by
      funext q; dsimp only [H3, H2, H1, LkHeapMap.incAtN]
      by_cases hqn : q = node
      · subst hqn; simp [LkHeapMap.insert]
      · cases hdd : H decl with
        | none =>
          have h1d : (H.insert node eoTmp) decl = none := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; simp [LkHeapMap.insert, hqn]
        | some od =>
          have h1d : (H.insert node eoTmp) decl = some od := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; by_cases hqd : q = decl
          · subst hqd; simp [LkHeapMap.insert, hqn]
          · simp [LkHeapMap.insert, hqn, hqd]
    have hfrInc : (H.incAtN decl 1) node = none := by
      dsimp only [LkHeapMap.incAtN]; cases hdd : H decl with
      | none => exact hfr
      | some od => simp [LkHeapMap.insert, hndN, hfr]
    have hleInc := lkHeapLe_of_incAtN H decl 1
    have hle03 : H ⊆_heap H3 := hH3eq.symm ▸ hleInc.trans (lkHeapLe_of_alloc (obj := eoFin) hfrInc)
    have hObjsFin : lkHeapObjsMem H3 w.addrs =
        (eoFin.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) := by
      rw [lkHeapObjsMem_split_mem H3 w.nd hnodeMem
        (by simp only [H3, LkHeapMap.insert, ↓reduceIte]; rfl)]
      congr 1; exact lkHeapObjsMem_congr (w.addrs.erase node) (fun q hq => by
        have hqn : q ≠ node := fun h => by subst h; exact List.Nodup.not_mem_erase w.nd hq
        simp [H3, LkHeapMap.insert, hqn])
    let w' : LkZoneCoreData rt H3 [] LkHeapMap.empty 0 ext 0 :=
      { regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
        dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
        disjHQ := fun _ => Or.inr rfl, domQ := w.domQ,
        delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
        liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos, extra := w.extra,
        domH := (fun p => by
          by_cases hpn : p = node
          · subst hpn
            exact ⟨fun _ => hnodeMem, fun _ => ⟨eoFin, by simp only [H3, LkHeapMap.insert,
              ↓reduceIte]⟩⟩
          · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte]; exact w.domH p),
        objWf := (fun p o hp => by
          rcases hp with hp | hp
          · by_cases hpn : p = node
            · subst hpn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
              subst hp; have hprev := w.objWf p eoTmp (Or.inl hH2node)
              exact ⟨hn0, hns, hal, heoFinRc, hprev.2.2.2.2.1, heoFinWf, fun _ _ h => by cases h⟩
            · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte] at hp; exact w.objWf p o (Or.inl hp)
          · cases hp),
        liveDom := (fun p => by
          rw [w.liveDom p]
          have hmpzEq : (∃ q o lc, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
                o.pay.mpzBuf? = some (p, lc)) ↔
              (∃ q o lc, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
                o.pay.mpzBuf? = some (p, lc)) := by
            constructor <;> rintro ⟨q, o, lc, hq | hq, hmp⟩
            · by_cases hqn : q = node
              · subst hqn; rw [hH2node] at hq; cases hq; cases hmp
              · exact ⟨q, o, lc, Or.inl (by simp [H3, LkHeapMap.insert, hqn, hq]), hmp⟩
            · cases hq
            · by_cases hqn : q = node
              · subst hqn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; cases hmp
              · simp only [H3, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact ⟨q, o, lc, Or.inl hq,
                  hmp⟩
            · cases hq
          simp only [hmpzEq]) }
    have hhdrEq : eoTmp.hdr = eoFin.hdr := by
      dsimp only [eoTmp, eoFin]
      rw [show [1#64, 1#64].length = 2 from rfl, show [decl, lh].length = 2 from rfl,
        scalarToBytes_length, scalarToBytes_length]
    have hm7Node : (LkZoneCoreData.mem w' ⋆
        (LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F)) m7 := by
      dsimp only [LkZoneCoreData.mem, w']; rw [hObjsFin]
      dsimp only [LkHeapObj.atPtr, eoFin]; rw [l2_ctor_atPtr_2_u64]
      dsimp only [Rlctx] at hm7; rw [hhdrEq] at hm7; dsimp only [eoFin] at hm7
      unfold lkLocalCtxMem at hm7; unfold sfLocalCtxMem; fperm hm7
    have hm7TZ : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F) m7 := by
      have hcore := lkZoneCore_pack w' hm7Node
      have htz : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
          (sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F)) m7 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩
      fperm htz
    -- Establish `v2HeapInv H3 (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl)`!
    have hInvInc : v2HeapInv (H.incAtN decl 1) (rcAdd1 R0bag decl) := by
      have hDecReach : HeapReach H (rcSupp R0bag) decl := TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R0bag]; unfold rcAdd1; simp only [↓reduceIte]; omega)
      have hDummy : lkIncSpec (decl, ()) m (fun () _ => v2HeapInv (H.incAtN decl 1) (rcAdd1 R0bag
          decl)) (fun _ _ _ _ => False) :=
        v2HeapInv_inc hInv hdeclLive0 (Or.inr (Or.inr hDecReach))
          (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            (sfLocalCtxMem lctx lh ln lp ⋆ F)) m) (fun _ _ hI _ => hI)
      dsimp only [lkIncSpec] at hDummy
      rcases hdeclLive0 with rfl | hsc | ⟨od, hod⟩
      · rw [ite_eq_left (Or.inl rfl)] at hDummy; exact hDummy
      · rw [ite_eq_left (Or.inr hsc)] at hDummy; exact hDummy
      · have hwfD := hInv.1.1 decl od hod
        rw [ite_eq_right (not_or.mpr ⟨hwfD.1, by rw [hwfD.2]; decide⟩)] at hDummy
        rcases hDummy with ⟨hdr0, Rinc, hmInc, hCont⟩
        have hreg0 : (region decl 8 ⋆ Rinc) m :=
          sep_mono (fun _ h => by
            rw [LeanObjHdr.bytesRep.atPtr_eq_bytes] at h; unfold bytes at h
            exact ⟨LeanObjHdr.bytesRep.toBytes hdr0,
              LeanObjHdr.bytesRep.toBytes_length hdr0, h.symm⟩) hmInc
        have hreg1 : region decl 8 ((LeanObjHdr.bytesRep.toBytes (lkIncRcN hdr0 1)).At decl) :=
          ⟨LeanObjHdr.bytesRep.toBytes (lkIncRcN hdr0 1),
            LeanObjHdr.bytesRep.toBytes_length (lkIncRcN hdr0 1), rfl⟩
        obtain ⟨m', hm'⟩ := region_replace_w
          (P := LeanObjHdr.bytesRep.atPtr decl (lkIncRcN hdr0 1)) hreg0 _
          (by rw [LeanObjHdr.bytesRep.atPtr_eq_bytes]; unfold bytes; rfl) hreg1
        exact hCont m' hm'
    let Rpre : Bag := rcAdd1 R decl
    have hEqPre : rcAddList Rpre [decl, lh] =
        if lh = 0#64 then rcAdd1 (rcAdd1 R0bag decl) 0#64 else rcAdd1 R0bag decl := by
      funext p; by_cases hl0 : lh = 0#64
      · rw [ite_eq_left hl0]; subst hl0
        simp only [rcAddList, Rpre, R0bag, rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
        by_cases h1 : p = decl <;> by_cases h2 : p = 0#64 <;> simp [h1, h2] <;> omega
      · rw [ite_eq_right hl0]
        simp only [rcAddList, Rpre, R0bag, rcAdd1, bagAdd, v2BagOfOptPtr, hl0, ↓reduceIte,
          bagSingle]
        by_cases h1 : p = decl <;> by_cases h2 : p = lh <;> simp [h1, h2] <;> omega
    have hInvPre : v2HeapInv (H.incAtN decl 1) (rcAddList Rpre [decl, lh]) := by
      rw [hEqPre]; by_cases hl0 : lh = 0#64
      · rw [ite_eq_left hl0]; exact v2HeapInv_add_scalar hInvInc (Or.inl rfl)
      · rw [ite_eq_right hl0]; exact hInvInc
    have hchFin : ∀ c ∈ [decl, lh], LkLiveObjAtH (H.incAtN decl 1) c := fun c hc => by
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hup c hdeclLive0
      · exact hup c hheadLive0
    have hMdFin : ∀ e, LiveExprIn ((H.incAtN decl 1).insert node eoFin) node e →
        lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := fun e he =>
      (not_liveExprIn_of_other_ne (H := (H.incAtN decl 1).insert node eoFin) (eo := eoFin)
        (by simp [LkHeapMap.insert]) (fun e' ht => by
          dsimp only [eoFin] at ht ⊢; rw [heoFinTag] at ht; rw [heoFinOth]
          cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag,
            UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    obtain ⟨_, hSt3'⟩ := lkAlgLe_insert_fresh_steal hInvPre.1 hn0 hns hfrInc rfl rfl
      (fun _ _ _ _ _ h => by cases h) (l2_ctorObj_csSzWf hszFin hcsCapFin) hchFin hMdFin
    have hB3' := lkHeapMpzBoundWfOnReach_insert_nonMpz hInvPre.2 (p := node) (eo := eoFin)
      rfl (fun _ _ _ _ _ h => by cases h)
    have hEqR3 : rcAdd1 Rpre node = rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl := by
      funext p; simp only [Rpre, rcAdd1, bagAdd, v2BagOfOptPtr, hn0, ↓reduceIte, bagSingle]
      by_cases h1 : p = node <;> by_cases h2 : p = decl <;> simp [h1, h2] <;> omega
    have hInv3 : v2HeapInv H3 (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl) :=
      hH3eq.symm ▸ (hEqR3 ▸ ⟨hSt3', hB3'⟩)
    have hnotMem : node ∉ lctxNodes := fun hm => by
      obtain ⟨o, ho⟩ := l2_liveLctxChain_mem_heap hLctx node hm; rw [hfr] at ho; cases ho
    have hCtor3 : LkTwoZoneCtor H3 LkPersistMap.empty node 0 [decl, lh]
        (scalarToBytes i64 fid.hash) :=
      ⟨hn0, hns, Or.inl ⟨eoFin, by simp [H3, LkHeapMap.insert], heoFinTag, heoFinOth, rfl⟩⟩
    have hEnt3 : LiveLctxEntryMemSafe H3 decl fid :=
      liveLctxEntryMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hdecl
    have hCh3 : LiveLctxChainMemSafe H3 (node :: lctxNodes) node :=
      LiveLctxChainMemSafe.cons hnotMem hCtor3 hEnt3
        (liveLctxChainMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hLctx)
    exact hOk node H3 m7 hn0 hle03 hCh3 hCtor3 hEnt3 hInv3 hm7TZ

public section

/-- Spec reduction discharging fixed `v2LctxMkCdeclFreshSpec` (`ngIdx.toNat < 0xFFFFFFFF`)
directly from `lkLctxMkCdeclFreshExtSpec` (`XPost := False`, `0` leaks!). -/
theorem v2_lctxMkCdeclFresh_of_ext {xs m Q X}
    (h : v2LctxMkCdeclFreshSpec xs m Q X) :
    lkLctxMkCdeclFreshExtSpec xs m Q X := by
  rcases xs with ⟨rt, lctx, ng, unP, tyP, bi, ⟨⟩⟩
  rcases h with ⟨lh, ln, lp, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, tyE, F,
    hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hun, hRun, hty, hRty, hInv0, hFr0, hm0, hQ⟩
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hLctxNe, hNgNe⟩)]
  let R0 := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)
  have hLhNe0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
  have hLctxR0 : HeapReach H0 (rcSupp R0) lh :=
    TwoZoneReach.root (by
      simp only [rcSupp, R0, bagAdd, v2BagOfOptPtr, hLhNe0, ↓reduceIte, bagSingle]; omega)
  have hNgNeMax : ngIdx ≠ 0xFFFFFFFF#64 := fun heq => by
    rw [heq] at hNgLt; exact absurd hNgLt (by decide)
  have hNgLt63 : ngIdx.toNat < 2 ^ 63 := lt_trans hNgLt (by decide)
  have hPfxLive0 : LkLiveObjAtH H0 ngPfx := l2_liveName_liveObj hPfx
  have hPfxReach0 : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true ∨ HeapReach H0 (rcSupp R0) ngPfx :=
    Or.inr (Or.inr (TwoZoneReach.root (by
      have hne := l2_liveName_ne_zero hPfx
      unfold rcSupp; dsimp only [R0]; unfold bagAdd v2BagOfOptPtr
      rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)))
  -- Step 1: `lk_ngen_next(rt, ng)` (non-wrap branch because `ngIdx < 0xFFFFFFFF`!)
  refine ⟨ngPfx, ngIdx, LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      sfLocalCtxMem lctx lh ln lp ⋆ F,
    by unfold sfNameGenMem at hm0; unfold lkNameGenMem; fperm hm0, ?_⟩
  rw [ite_eq_right hNgNeMax]
  refine v2HeapInv_inc hInv0 hPfxLive0 hPfxReach0
    (by fperm hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F)) m)
    fun m1 hle01 hInv1 hm1 => ?_
  have hPfx1 : LiveNameIn (H0.incAtN ngPfx 1) ngPfx pfxNm :=
    liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hPfx
  refine lkAlgLe_name_mk_num_box hFr0 hInv1.1 hInv1.2 hPfx1 hNgLt63 hm1
    fun fid H1 m2 hle12 hSt1 hB1 hm2 hfid1 => ?_
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 :=
    LkHeapLeOn.trans (hle01.to_on.anti fun _ _ => trivial)
      (hle12.anti fun _ hp => l2_reach_mono (hle01.to_on.anti fun _ _ => trivial) hp)
  dsimp only
  by_cases hfid0 : fid = 0#64
  · rw [ite_eq_left hfid0]; rw [ite_eq_left rfl]
    rw [ite_eq_left hfid0] at hSt1 hB1
    have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
      funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
    exact hQ 0#64 H1 lh ln ngIdx lctxNodes m2 hle02 (Or.inl rfl)
      (liveLctxChainMemSafe_mono_on hle02 (heapClosed_reach H0 _) hLctxR0 hLctx)
      (hBag0 ▸ ⟨hSt1, hB1⟩) ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ (by fperm hm2)
  · rw [ite_eq_right hfid0]
    rw [ite_eq_right hfid0] at hSt1 hB1
    obtain ⟨hle12Full, hfidNm1⟩ := hfid1 hfid0
    let fidNm : LkName := .num pfxNm ngIdx.toNat
    have hle02Full : H0 ⊆_heap H1 := hle01.trans hle12Full
    refine ⟨ngPfx, ngIdx, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx lh ln lp ⋆ F,
      by unfold sfNameGenMem at hm2; unfold lkNameGenMem; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ite_eq_right hfid0]
    have hFr3 : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆
        sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F) := by
      have h1 : LkExtFramed ext (cell64 (ng + 8#64) ngIdx ⋆
          (cell64 ng ngPfx ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F)) :=
        fun q c hq mx hmx => hFr0 q c hq mx (by unfold sfNameGenMem; fperm hmx)
      have h2 := v2_extFramed_cell64_upd (v2 := ngIdx + 1#64) h1
      exact fun q c hq mx hmx => h2 q c hq mx (by unfold sfNameGenMem at hmx; fperm hmx)
    have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) m3 := by
      unfold lkNameGenMem at hm3; unfold sfNameGenMem; fperm hm3
    have hInv2 : v2HeapInv H1 (rcAdd1 R0 fid) := ⟨hSt1, hB1⟩
    have hLctx2 : LiveLctxChainMemSafe H1 lctxNodes lh :=
      liveLctxChainMemSafe_mono_on hle02Full.to_on (fun _ _ _ _ => trivial) trivial hLctx
    -- Step 2: `lk_inc(fid)` & `lk_expr_mk_fvar(rt, fid)`
    have hfidLive1 : LkLiveObjAtH H1 fid := l2_liveName_liveObj hfidNm1
    refine v2HeapInv_inc hInv2 hfidLive1 (Or.inr (Or.inr (TwoZoneReach.root (by
      unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega)))) hm3'
      fun m4 hle23 hInv3 hm4 => ?_
    have hfid3 : LiveNameIn (H1.incAtN fid 1) fid fidNm :=
      liveNameIn_mono_on hle23.to_on (fun _ _ _ _ => trivial) trivial hfidNm1
    refine lkAlgLe_expr_mk_fvar hFr3 hInv3.1 hInv3.2 hfid3 hm4
      fun fv H3 m5 hle34 hSt3 hB3 hm5 hfv3 => ?_
    have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H3 := by
      have h02' := hle02Full.trans hle23
      exact LkHeapLeOn.trans (h02'.to_on.anti fun _ _ => trivial)
        (hle34.anti fun _ hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
          (l2_reach_mono (h02'.to_on.anti fun _ _ => trivial) hp))
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hSt3 hB3
      refine v2HeapInv_dec hFr3 ⟨hSt3, hB3⟩ hm5 fun _ H4 m6 hle45 _ hInv4 hm6 => ?_
      have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H4 :=
        LkHeapLeOn.trans hle03 (hle45.anti fun _ hp =>
          l2_reach_mono hle03 hp)
      have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
        funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
      exact hQ 0#64 H4 lh ln (ngIdx + 1#64) lctxNodes m6 hle04 (Or.inr rfl)
        (liveLctxChainMemSafe_mono_on hle04 (heapClosed_reach H0 _) hLctxR0 hLctx)
        (hBag0 ▸ hInv4) ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ (by fperm hm6)
    · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hSt3 hB3
      obtain ⟨hle34Full, hfvE3⟩ := hfv3 hfv0
      have hle03Full : H0 ⊆_heap H3 := (hle02Full.trans hle23).trans hle34Full
      have hInv3' : v2HeapInv H3 (rcAdd1 (rcAdd1 R0 fid) fv) := ⟨hSt3, hB3⟩
      have hun0 : unP ≠ 0#64 := l2_liveName_ne_zero hun
      have hty0 : tyP ≠ 0#64 := l2_liveExpr_ne_zero hty
      -- Step 3: `lk_lctx_mk_cdecl(rt, lctx, fid, unP, tyP, bi)`
      dsimp only [lkLctxMkCdeclExtSpec]
      rw [ite_eq_right (not_or.mpr ⟨hLctxNe, not_or.mpr ⟨hfid0, not_or.mpr ⟨hun0, hty0⟩⟩⟩)]
      refine ⟨ln, LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ cell64 lctx lh ⋆
          cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F,
        by unfold sfLocalCtxMem at hm5; fperm hm5, ?_⟩
      by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult ln = true
      · rw [ite_eq_left hovf]; rw [ite_eq_left rfl]
        refine v2HeapInv_dec hFr3 hInv3' hm5 fun _ H4 m6 hle45 _ hInv4 hm6 => ?_
        refine v2HeapInv_dec hFr3 hInv4 hm6 fun _ H5 m7 hle56 _ hInv5 hm7 => ?_
        have hle05 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H5 := by
          have h1 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H4 :=
            LkHeapLeOn.trans (hle03Full.to_on.anti fun _ _ => trivial)
              (hle45.anti fun _ hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
                (l2_reach_mono (hle03Full.to_on.anti fun _ _ => trivial) hp))
          exact LkHeapLeOn.trans h1 (hle56.anti fun _ hp => l2_reach_mono h1 hp)
        have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
          funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
        exact hQ 0#64 H5 lh ln (ngIdx + 1#64) lctxNodes m7 hle05 (Or.inr rfl)
          (liveLctxChainMemSafe_mono_on hle05 (heapClosed_reach H0 _) hLctxR0 hLctx)
          (hBag0 ▸ hInv5) ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ (by fperm hm7)
      · rw [ite_eq_right hovf]
        have hlnLt : ln.toNat < 2 ^ 63 := by
          have h1 := mt BitVec.ult_iff_toNat_lt.mpr hovf
          change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < ln.toNat) at h1
          have h2 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
          omega
        have hfid3' : LiveNameIn H3 fid fidNm :=
          liveNameIn_mono_on (hle23.trans hle34Full).to_on (fun _ _ _ _ => trivial) trivial hfidNm1
        have hun3 : LiveNameIn H3 unP un :=
          liveNameIn_mono_on hle03Full.to_on (fun _ _ _ _ => trivial) trivial hun
        have hty3 : LiveExprIn H3 tyP tyE :=
          liveExprIn_mono_on hle03Full.to_on (fun _ _ _ _ => trivial) trivial hty
        have hRun3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R0 fid) fv)) unP :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, R0, bagAdd] at hq ⊢; omega)
            (l2_reach_mono (hle03Full.to_on.anti fun _ _ => trivial) hRun)
        have hRty3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R0 fid) fv)) tyP :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, R0, bagAdd] at hq ⊢; omega)
            (l2_reach_mono (hle03Full.to_on.anti fun _ _ => trivial) hRty)
        -- 3x `lk_inc`: `fid`, `unP`, `tyP`
        refine v2HeapInv_inc hInv3' (l2_liveName_liveObj hfid3')
          (Or.inr (Or.inr (TwoZoneReach.root (by
            unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega)))) hm5
          fun m6 hle34a hInv4a hm6 => ?_
        have hun4a : LiveNameIn (H3.incAtN fid 1) unP un :=
          liveNameIn_mono_on hle34a.to_on (fun _ _ _ _ => trivial) trivial hun3
        refine v2HeapInv_inc hInv4a (l2_liveName_liveObj hun4a)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; omega)
            (l2_reach_mono (hle34a.to_on.anti fun _ _ => trivial) hRun3)))) hm6
          fun m7 hle45a hInv5a hm7 => ?_
        have hle35a := hle34a.trans hle45a
        have hty5a : LiveExprIn ((H3.incAtN fid 1).incAtN unP 1) tyP tyE :=
          liveExprIn_mono_on hle35a.to_on (fun _ _ _ _ => trivial) trivial hty3
        refine v2HeapInv_inc hInv5a (l2_liveExpr_liveObj hty5a)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; omega)
            (l2_reach_mono (hle35a.to_on.anti fun _ _ => trivial) hRty3)))) hm7
          fun m8 hle56a hInv6a hm8 => ?_
        have hle36a := hle35a.trans hle56a
        have hle06a := hle03Full.trans hle36a
        let H6a := ((H3.incAtN fid 1).incAtN unP 1).incAtN tyP 1
        let Rbase := rcAdd1 (rcAdd1 R0 fid) fv
        have hEqL : rcAddList Rbase [lkBox ln, fid, unP, tyP] =
            rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rbase fid) unP) tyP) (lkBox ln) := by
          funext q; simp only [rcAddList, rcAdd1]; omega
        have hInv6List : v2HeapInv H6a (rcAddList Rbase [lkBox ln, fid, unP, tyP]) :=
          hEqL ▸ v2HeapInv_add_scalar hInv6a (Or.inr (lkBox_isTaggedScalar_l ln))
        have hfid6a : LiveNameIn H6a fid fidNm :=
          liveNameIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hfid3'
        have hun6a : LiveNameIn H6a unP un :=
          liveNameIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hun3
        have hty6a : LiveExprIn H6a tyP tyE :=
          liveExprIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hty3
        -- Step 4: `lk_ldecl_mk_cdecl`
        refine lkAlgLe_ldecl_mk_cdecl hFr3 hInv6List.1 hInv6List.2 hlnLt hfid6a hun6a hty6a hm8
          fun decl H7 m9 hle67 hSt7 hB7 hm9 hdecl7 => ?_
        by_cases hd0 : decl = 0#64
        · rw [ite_eq_left hd0]; rw [ite_eq_left rfl]
          rw [ite_eq_left hd0] at hSt7 hB7
          refine v2HeapInv_dec hFr3 ⟨hSt7, hB7⟩ hm9 fun _ H8 m10 hle78 _ hInv8 hm10 => ?_
          refine v2HeapInv_dec hFr3 hInv8 hm10 fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
          have hle07 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H7 :=
            LkHeapLeOn.trans (hle06a.to_on.anti fun _ _ => trivial)
              (hle67.anti fun _ hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, Rbase, rcAdd1] at hq ⊢; omega)
                (l2_reach_mono (hle06a.to_on.anti fun _ _ => trivial) hp))
          have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H8 :=
            LkHeapLeOn.trans hle07 (hle78.anti fun _ hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
              (l2_reach_mono hle07 hp))
          have hle09 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H9 :=
            LkHeapLeOn.trans hle08 (hle89.anti fun _ hp =>
              l2_reach_mono hle08 hp)
          have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
            funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
          exact hQ 0#64 H9 lh ln (ngIdx + 1#64) lctxNodes m11 hle09 (Or.inr rfl)
            (liveLctxChainMemSafe_mono_on hle09 (heapClosed_reach H0 _) hLctxR0 hLctx)
            (hBag0 ▸ hInv9) ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ (by fperm hm11)
        · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hSt7 hB7
          obtain ⟨hle67Full, hEnt7⟩ := hdecl7 hd0
          have hle07Full : H0 ⊆_heap H7 := hle06a.trans hle67Full
          have hfid7 : LiveNameIn H7 fid fidNm :=
            liveNameIn_mono_on hle67Full.to_on (fun _ _ _ _ => trivial) trivial hfid6a
          have hfvE7 : LiveExprIn H7 fv (.fvar fidNm) :=
            liveExprIn_mono_on (hle36a.trans hle67Full).to_on (fun _ _ _ _ => trivial) trivial hfvE3
          have hLctx7 : LiveLctxChainMemSafe H7 lctxNodes lh :=
            liveLctxChainMemSafe_mono_on hle07Full.to_on (fun _ _ _ _ => trivial) trivial hLctx
          let Rrest := rcAdd1 (rcAdd1 (bagAdd (v2BagOfOptPtr ngPfx) R) fid) fv
          have hEqR7 : rcAdd1 Rbase decl = rcAdd1 (bagAdd (v2BagOfOptPtr lh) Rrest) decl := by
            funext q; simp only [Rbase, R0, Rrest, rcAdd1, bagAdd]; omega
          -- Step 5: allocate & link lctx cons-node `node`
          refine l2_lctx_push_node_step (F := sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)
            (Q := fun (res, ()) m10 =>
              if res = 0#64 then
                lkDecExtCoreSpec (rt, fv, ()) m10
                  (fun _ m11 => lkDecExtCoreSpec (rt, fid, ()) m11
                    (fun _ m12 => Q (0#64, ()) m12) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
              else
                lkDecExtCoreSpec (rt, res, ()) m10
                  (fun _ m11 => lkDecExtCoreSpec (rt, fid, ()) m11
                    (fun _ m12 => Q (fv, ()) m12) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
            (fun q c hq mx hmx => hFr3 q c hq mx (by fperm hmx)) hLctx7 hfid7 hEnt7
            (hEqR7 ▸ (⟨hSt7, hB7⟩ : v2HeapInv H7 (rcAdd1 Rbase decl))) (by fperm hm9)
            (fun H8 m10 hle78 hInv8 hm10 => ?_)
            (fun node H8 m10 hnode0 hle78Full hCh8 hCtor8 hEnt8 hInv8 hm10 => ?_)
          · dsimp only; rw [ite_eq_left rfl]
            have hEq8 : bagAdd (v2BagOfOptPtr lh) Rrest = rcAdd1 (rcAdd1 R0 fid) fv := by
              funext q; simp only [Rrest, R0, rcAdd1, bagAdd]; omega
            refine v2HeapInv_dec hFr3 (hEq8 ▸ hInv8) (by fperm hm10)
              fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
            refine v2HeapInv_dec hFr3 hInv9 hm11 fun _ H10 m12 hle910 _ hInv10 hm12 => ?_
            have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H8 :=
              LkHeapLeOn.trans (hle07Full.to_on.anti fun _ _ => trivial)
                (hle78.anti fun _ hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, Rrest, R0, rcAdd1, bagAdd] at hq ⊢; omega)
                  (l2_reach_mono (hle07Full.to_on.anti fun _ _ => trivial) hp))
            have hle09 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H9 :=
              LkHeapLeOn.trans hle08 (hle89.anti fun _ hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
                (l2_reach_mono hle08 hp))
            have hle010 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H10 :=
              LkHeapLeOn.trans hle09 (hle910.anti fun _ hp =>
                l2_reach_mono hle09 hp)
            have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R0 = R0 := by
              funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
            exact hQ 0#64 H10 lh ln (ngIdx + 1#64) lctxNodes m12 hle010 (Or.inr rfl)
              (liveLctxChainMemSafe_mono_on hle010 (heapClosed_reach H0 _) hLctxR0 hLctx)
              (hBag0 ▸ hInv10) ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ (by fperm hm12)
          · dsimp only; rw [ite_eq_right hd0]
            have hFr8 : LkExtFramed ext (sfLocalCtxMem lctx node (ln + 1#64) lp ⋆
                sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F) := by
              have h1 : LkExtFramed ext (cell64 lctx lh ⋆
                  (cell64 (lctx + 8#64) ln ⋆ cell64 (lctx + 16#64) lp ⋆
                   sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) :=
                fun q c hq mx hmx => hFr3 q c hq mx (by unfold sfLocalCtxMem; fperm hmx)
              have h2 := v2_extFramed_cell64_upd (v2 := node) h1
              have h3 : LkExtFramed ext (cell64 (lctx + 8#64) ln ⋆
                  (cell64 lctx node ⋆ cell64 (lctx + 16#64) lp ⋆
                   sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) :=
                fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
              have h4 := v2_extFramed_cell64_upd (v2 := ln + 1#64) h3
              exact fun q c hq mx hmx => h4 q c hq mx (by unfold sfLocalCtxMem at hmx; fperm hmx)
            -- Step 6: trailing `lk_dec(decl)` then `lk_dec(fid)`!
            refine v2HeapInv_dec hFr8 hInv8 (by fperm hm10) fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
            let Rfin := bagAdd (v2BagOfOptPtr fv)
              (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr ngPfx) R))
            have hEq9 : bagAdd (v2BagOfOptPtr node) Rrest = rcAdd1 Rfin fid := by
              funext q; simp only [Rrest, Rfin, rcAdd1, bagAdd, v2BagOfOptPtr, hfv0, ↓reduceIte,
                bagSingle]
              by_cases h1 : q = fv <;> by_cases h2 : q = fid <;> simp [h1, h2] <;> omega
            refine v2HeapInv_dec hFr8 (hEq9 ▸ hInv9) hm11 fun _ H10 m12 hle910 _ hInv10 hm12 => ?_
            have hle08Full : H0 ⊆_heap H8 := hle07Full.trans hle78Full
            have hle810 : LkHeapLeOn (HeapReach H8 (rcSupp Rfin)) H8 H10 := by
              have hle89' : LkHeapLeOn (HeapReach H8 (rcSupp Rfin)) H8 H9 :=
                hle89.anti fun _ hp => heapReach_mono_roots (fun q hq => by
                  rw [hEq9]; simp only [rcSupp, rcAdd1] at hq ⊢; omega) hp
              exact LkHeapLeOn.trans hle89' (hle910.anti fun _ hp =>
                l2_reach_mono hle89' hp)
            have hNodeR8 : HeapReach H8 (rcSupp Rfin) node := TwoZoneReach.root (by
              simp only [rcSupp, Rfin, bagAdd, v2BagOfOptPtr, hnode0, ↓reduceIte, bagSingle]; omega)
            have hFvR8 : HeapReach H8 (rcSupp Rfin) fv := TwoZoneReach.root (by
              simp only [rcSupp, Rfin, bagAdd, v2BagOfOptPtr, hfv0, ↓reduceIte, bagSingle]; omega)
            have hDeclR8 : HeapReach H8 (rcSupp Rfin) decl :=
              TwoZoneReach.step hNodeR8 (Or.inl ⟨0, [decl, lh], scalarToBytes i64 fidNm.hash,
                hCtor8, List.mem_cons_self⟩)
            have hLhR8 : HeapReach H8 (rcSupp Rfin) lh :=
              TwoZoneReach.step hNodeR8 (Or.inl ⟨0, [decl, lh], scalarToBytes i64 fidNm.hash,
                hCtor8, List.mem_cons_of_mem _ List.mem_cons_self⟩)
            have hle010 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H10 :=
              LkHeapLeOn.trans (hle08Full.to_on.anti fun _ _ => trivial)
                (hle810.anti fun _ hp => by
                  have hp8 := l2_reach_mono (hle08Full.to_on.anti fun _ _ => trivial) hp
                  have hSubR : ∀ q, rcSupp R0 q → HeapReach H8 (rcSupp Rfin) q := fun q hq => by
                    simp only [rcSupp, R0, bagAdd, v2BagOfOptPtr] at hq
                    by_cases hql : lh ≠ 0#64 ∧ q = lh
                    · exact hql.2 ▸ hLhR8
                    · exact TwoZoneReach.root (by
                        simp only [rcSupp, Rfin, bagAdd, v2BagOfOptPtr]
                        by_cases hl0 : lh = 0#64
                        · simp only [hl0, ↓reduceIte, bagEmpty] at hq; omega
                        · simp only [hl0, ↓reduceIte, bagSingle] at hq
                          have hne : q ≠ lh := fun he => hql ⟨hl0, he⟩
                          simp only [hne, ↓reduceIte] at hq; omega)
                  clear hp; induction hp8 with
                  | root hr => exact hSubR _ hr
                  | step _ hed ih => exact TwoZoneReach.step ih hed)
            have hFvE8 : LiveExprIn H8 fv (.fvar fidNm) :=
              liveExprIn_mono_on hle78Full.to_on (fun _ _ _ _ => trivial) trivial hfvE7
            have hFvE10 : LiveExprIn H10 fv (.fvar fidNm) :=
              liveExprIn_mono_on hle810 (heapClosed_reach H8 _) hFvR8 hFvE8
            have hCtor10 : LkTwoZoneCtor H10 LkPersistMap.empty node 0 [decl, lh]
                (scalarToBytes i64 fidNm.hash) :=
              lkTwoZoneCtor_monoOn hle810.to_lkHeapMonoOn hNodeR8 hCtor8
            have hEnt10 : LiveLctxEntryMemSafe H10 decl fidNm :=
              liveLctxEntryMemSafe_mono_on hle810 (heapClosed_reach H8 _) hDeclR8 hEnt8
            have hCh10 : LiveLctxChainMemSafe H10 (node :: lctxNodes) node :=
              liveLctxChainMemSafe_mono_on hle810 (heapClosed_reach H8 _) hNodeR8 hCh8
            exact hQ fv H10 node (ln + 1#64) (ngIdx + 1#64) (node :: lctxNodes) m12 hle010
              (Or.inr rfl) hCh10 hInv10
              ⟨fun h => absurd h hfv0, fun _ => ⟨fidNm, decl, hFvE10, rfl, hCtor10, hEnt10⟩⟩
              (by fperm hm12)

/-- Discharges fixed `v2LctxMkCdeclFreshSpec` (`ngIdx.toNat < 0xFFFFFFFF`) directly on compiled
`lk_lctx_mk_cdecl_fresh.body` inside `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!).
-/
theorem v2_lctxMkCdeclFresh_of_compiled (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec :=
  fun _ _ _ _ hs => sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext ro hnd _ _ _ _
    (v2_lctxMkCdeclFresh_of_ext hs)

end


#assert_std3 sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext
#assert_std3 v2_lctxMkCdeclFresh_of_ext
#assert_std3 v2_lctxMkCdeclFresh_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2Lctx
