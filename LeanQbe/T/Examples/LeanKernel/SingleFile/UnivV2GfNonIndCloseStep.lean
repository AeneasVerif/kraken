/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Shard 2b: All-4 Non-Inductive `lk_env_add_decl` Soundness
(`SingleFile/UnivV2GfNonIndCloseStep`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Exports **`gfNi_addDecl_nonInd_sound`**: proves `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
"lk_env_add_decl"` soundness + full declaration containment across ALL `4` non-inductive supported
declaration kinds (`quotDecl` BOTH `quotInit = false` AND `true`, `axDecl`, `defnDecl`, `thmDecl`)
directly on real-driver LIVE Mode-V `v2AdAlignRunMem` (`hooks = blk + 400#64 ≠ 0#64`, arbitrary
stale `td.envVer`, arbitrary `cCap ≥ 40` / `oCap ≥ 56`, **ZERO `SfScratchOwned`**, **ZERO `hmE`**
— discharged unconditionally via `tcCastMeta_of_wfStd3CastB`!, **ZERO `v2NonIndTcBridge`**,
**ZERO `hDet`**, **ZERO `hQuotInitFalse`**)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveWp5 Env.DeclCicBridge
open Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps
  lkEnvAddQuotPure lkQuotCheckEqTypePure)
open TypeChecker.Spec TypeChecker.EngineProofs
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open FullWpL3Plain
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWpBase (SfLiveEnvCore)
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivArenaSnapWpBase (sfEnvStoreConstLocalSpec)
open UnivArenaSnapWpZoneOps (sfLeanAddAxiomGenRealSpec sfLeanAddDefnGenRealSpec
  sfLeanAddThmGenRealSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase
open UnivCanonAxiomsWpBase (LkExprIsQuotSoundType)
open UnivV2Std3GateWpSc (LkExprIsQuotSoundTypeAny)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkEnvHasCanonEq_to_vEnv
  lkEnvHasCanonQuotTypes_to_vEnv)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsCodeSpecAll)
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift v2Drv_foldFnEnv_post_mono)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_ax_policy_of_gate_and_type)
open UnivV2SoundStepLeafCloseAddDeclBase (v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundDeclContains
  (LkEnvContainsDecl VEnvContainsDecl vEnvContainsDecl_to_lkEnv vEnvContainsDecl_quot_of_quotInit
   lkEnvAddQuotPure_quotInit_true)
open UnivV2KissatMvNonIndQuotInitCore (sfV2Align_envAddQuot_sound_uncond)
open UnivV2GrandFusionAlignBase (gfa_sfEnvLiveCore_to_loopInv)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeStore (v2NonInd_storeConst0_walk_wf)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_objTag v2NonInd_liveCtor_fieldGet
  v2NonInd_liveCtor_ctorGet0 v2NonInd_liveCtor_scalarU8)
open UnivV2GfNonIndCloseAd4
open UnivV2GfNonIndCloseWalk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain
  UnivArenaSnapWpBase.sfL1WpEnv sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndCloseStep leaked arch imports: {arch.toList}"

private theorem sp_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem sp_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem sp_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem sp_kmf_nil (rt : BitVec 64) :
    KeepMetaOnFrame rt emp
      (UnivAddDeclIndWpBase.SfScratchOwned (UnivArenaDriverWpBase.sfScratchOwn rt) []) :=
  fun _ _ _ _ _ _ h => nomatch h

private theorem sp_preDeclHooks_wf : ∀ f ∈ lkSfV2AdPostPreDeclHooks, f.Wf := by
  have hSub : lkSfV2AdLayer_fns =
      (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) ++
      lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPostPreDeclHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  intro f hf
  exact lkSfV2AdLayer_fns_wf f
    (hSub ▸ List.mem_append_left _ (List.mem_append_right _ hf))

private theorem sp_preDeclHooks_roDisj_lift (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {g : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hd : m.inter ro.mem = ∅)
    (h : foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks g as bs xs m Q (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks g as bs xs m Q (fun _ _ _ _ => False) :=
  v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostPreDeclHooks Γ0
    (fun g a b x mx P Q0 E hp hi => hM0 g a b x mx P Q0 E hi hp)
    g as bs xs m _ Q (fun _ _ _ _ => False)
    (v2Drv_foldFnEnv_roDisj_lift hPresΓ0
      (fun p a b x mx P E hdm hx => hPresΨad p a b x mx P E hdm (hx hdm))
      lkSfV2AdPostPreDeclHooks sp_preDeclHooks_wf g as bs xs m Q (fun _ _ _ _ => False) hd h)
    fun _ _ hq => hq.2

private theorem sp_wf_km_map {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame K1 K2 : Mem 64 → Prop}
    {pinOn : Bool} {m : Mem 64} {lkenv : LkEnv}
    (hImp : ∀ mx, K1 mx → K2 mx)
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K1 pinOn m envPtr lkenv) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K2 pinOn m envPtr lkenv := by
  rcases h with ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hK, hm, hp⟩
  exact ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hImp m hK, hm, hp⟩

private theorem sp_preDeclHooks_has_addDecl_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {S_quot : Spec [i64, i64, i64] [i32]} (hQM : SpecMono S_quot)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_quot) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hBotM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hObjTagM : SpecMono lkObjTagSpec := fun _ _ _ _ _ _ h hi => lkCinfoKindSpec_mono h hi
  have hIndM : SpecMono (lkTcAddInductiveSpec Ψ) := by
    rintro ⟨rt, ops, env, decl, safety, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkTcAddInductiveSpec] at h ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hops] at h ⊢; rcases h with ⟨pA, RA, hmA, h2⟩; refine ⟨pA, RA, hmA, ?_⟩
    by_cases hp0 : pA = 0#64; · rw [ite_eq_left hp0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hp0] at h2 ⊢; rcases h2 with ⟨ctx, oe, RC, hmC, hkC⟩
    refine ⟨ctx, oe, RC, hmC, fun mw hmw => hΨm _ _ _ _ _ _ _ (hkC mw hmw) fun ⟨rc, ⟨⟩⟩ m2 h3 => ?_⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hrc] at h3 ⊢; rcases h3 with ⟨eb, Re, hme, h4'⟩; refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h4' ⊢; exact hi _ _ h4'
    rw [ite_eq_right heb] at h4' ⊢; exact hi _ _ h4'
  have hLDM : SpecMono (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono hObjTagM h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases h4 : k = 4#32
    · rw [ite_eq_left h4] at h1 ⊢
      by_cases h9 : decl ≠ 9#64
      · rw [ite_eq_left h9] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right h9] at h1 ⊢
      exact lkCps_mono hQM h1 fun ⟨rc, ⟨⟩⟩ m2 h2 =>
        lkCps_mono (fun ⟨_, rc0, ⟨⟩⟩ _ _ _ _ _ hx hxi => by
          dsimp only [lkExpectOkRcSpec] at hx ⊢
          by_cases hrc : rc0 ≠ 0#32
          · rw [ite_eq_left hrc] at hx ⊢; exact hxi _ _ hx
          · rw [ite_eq_right hrc] at hx ⊢; exact hxi _ _ hx) h2 hi
    rw [ite_eq_right h4] at h1 ⊢
    by_cases hsc : isTaggedScalar decl = true
    · repeat (split at h1 ⊢; · (rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1))
      rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
    · by_cases h0k : k = 0#32; · rw [ite_eq_left h0k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h0k] at h1 ⊢
      by_cases h1k : k = 1#32; · rw [ite_eq_left h1k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h1k] at h1 ⊢
      by_cases h2k : k = 2#32; · rw [ite_eq_left h2k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h2k] at h1 ⊢
      by_cases h3k : k = 3#32; · rw [ite_eq_left h3k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h3k] at h1 ⊢
      by_cases h5k : k = 5#32; · rw [ite_eq_left h5k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h5k] at h1 ⊢
      by_cases h6k : k = 6#32
      · rw [ite_eq_left h6k, ite_eq_right hsc] at h1 ⊢; exact hIndM _ _ _ _ _ _ h1 hi
      rw [ite_eq_right h6k, ite_eq_right hsc] at h1 ⊢; exact hi _ _ h1
  let pre10 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq]
  let mid8 : List Fn :=
    [lean__env_store_const, lean__check_constant_val, lean__check_val_has_type, lean__add_axiom,
     lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns =
      pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8 ++
      [lean__add_decl] ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let Γ10 := foldFnEnv ro Ψ Γ0 pre10
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  let Γ20 := foldFnEnv ro Ψ Γ12 mid8
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h; dsimp only [Γ11, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _
      (hIndM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ12, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ h⟩
  have hNotMemOf (s : Sym) (fs : List Fn)
      (h : (fs.map Fn.name).contains s = false) : s ∉ fs.map Fn.name := fun hm => by
    have ht : (fs.map Fn.name).contains s = true := List.contains_iff_mem.mpr hm
    rw [h] at ht; cases ht
  have hInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h
    have hEq : Γ20 = foldFnEnv ro Ψ Γ11 (lean__expect_ok_rc :: mid8) := rfl
    rw [hEq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ10 lean__add_decl_tc_add_inductive _ _ _ _ _ _ _ _
      (hInd11 xs m Q X h)
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ20]
    rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ11 lean__expect_ok_rc _ _ _ _ _ _ _ _ (hOk12 xs m Q X h)
  have hPre20Eq : Γ20 = foldFnEnv ro Ψ Γ0
      (pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8) := by
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]; rfl
  have hKind20 : Γ20.Has "lk_decl_kind" lkObjTagSpec := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has (sfCanonΓL1_has_decl_kind RoState.empty hndRt) xs m Q X h)
  have hQuot20 : Γ20.Has "lk_env_add_quot" S_quot := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has hQuot xs m Q X h)
  have hLd21 : Γ21.Has "lean__add_decl" (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    intro xs m Q X h; dsimp only [Γ21, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl,
      lean__add_decl_wp ro Γ20 Ψ hΨm S_quot _ _ _ _ _ hQM hBotM hBotM hBotM hBotM hBotM
      hKind20 hOk20 hQuot20 (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) hInd20 xs m Q _ (hLDM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_append ro Ψ hxb, ← hPre20Eq]
    have hEq21 : foldFnEnv ro Ψ Γ20 [lean__add_decl] = Γ21 := rfl
    rw [hEq21]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl"
        (lkLeanAddDeclSpec Ψ S_quot
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
      intro xs m Q X h
      rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
      exact extendFnEnv_xFree ro Ψ Γ20 lean__add_decl _ _ _ _ _ _ _ _ (hLd21 xs m Q X h)
    intro xs m Q X h
    dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLDM hLdSkip xs m Q _ h⟩
  have hPostSplit : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hPostSplit, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _ (hAdIn xs m Q X h)

private theorem sp_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

/-- **Aligned Two-Zone to `SfEnvLiveCore` Promotion (`gfNi_twoZone_to_sfEnvLiveCore`):**
promotes aligned `LkTwoZoneExtInv + ed.mem + v2AlignEnvInv + v2HeapInv` together with slot-to-env
correspondence (`hQi`, `hTl`, `hSnd`, `hCmp`) directly to
`(SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m`. -/
public theorem gfNi_twoZone_to_sfEnvLiveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R_bag : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F) m) :
    ∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m := by
  obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (ed.mem (H, ext) envRaw ⋆ F)) m)
  rw [sp_persistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, hdelLen,
    _, _, _, hcap0, hcapPos, hrawInLive, hobjWf, _, hmZ⟩
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnv.1.2.1 hes).2.1⟩
    · have hpos := (hEnv.1.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧
      live ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne
    have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnv.1.2.1 h0).1
    have hE := hEnv.1.2.2 hes; have hTok := hE.2.2.2.2.2.1
    have hExtEs : ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
      obtain ⟨mE, _, _, _, hED, _⟩ := sep_iff.mp hRest
      unfold LkDecodeEnvData.mem at hED; rw [ite_eq_right hes, hTok] at hED; exact hED.2.1.1
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hrawInLive ed.es _ hExtEs⟩
  have hCntU : lkEnvCountUsed ed.slots = ed.len.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).2.1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.1
  have hPwf : LkEnvProbeWf ed.slots := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).2.2.2.1]; exact fun _ h => by simp at h
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.1
  have hUnu : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.1 ent hent hu
  have hEnvPart : ∀ mE, ed.mem (H, ext) envRaw mE →
      (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
       (if ed.cap = 0#64 then emp
        else lkEnvSlots ed.es ed.slots ⋆
             region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
               (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32))) mE := by
    intro mE hmE; unfold LkDecodeEnvData.mem at hmE
    by_cases hc0 : ed.cap = 0#64
    · have hes : ed.es = 0#64 := (hCapEq0 hc0).1
      rw [ite_eq_left hes] at hmE; rw [ite_eq_left hc0, sep_emp, hes]; exact hmE.2.2
    · have hes : ed.es ≠ 0#64 := (hCapNe0 hc0).1
      have hTok := (hEnv.1.2.2 hes).2.2.2.2.2.1
      rw [ite_eq_right hes, hTok] at hmE; rw [ite_eq_right hc0]
      dsimp only [lkDecodeModel] at hmE
      unfold UnivDecodeBridgeWpBase.lkDecodeRawSlack at hmE; fperm hmE.2.2
  have hDelIdle :
      ∀ mx, lkDelStackMem rm [] dsRest dsCapBytes mx → LkDelStackIdleMem rm live mx := by
    intro mx hmx
    refine ⟨hdelLen, fun hc0 => ⟨(hcap0 hc0).1, by
      unfold lkDelStackMem at hmx; rwa [ite_eq_left hc0] at hmx⟩, fun hcp => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hcp
    refine ⟨dsRest, dsCapBytes, h1, h2, h3, h4, by simpa using h5, ?_⟩
    unfold lkDelStackMem at hmx; rw [ite_eq_right (by omega)] at hmx
    simpa only [List.nil_append] using hmx
  have hFull0 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      ed.mem (H, ext) envRaw ⋆ F) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩; fperm t
  have hFull2 := sep_mono (P := ed.mem (H, ext) envRaw) hEnvPart (by fperm hFull0)
  refine ⟨lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
  exact sep_mono
    (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
    (P' := SfEnvLiveCore rt H envRaw lkenv)
    (fun _ hx => ⟨ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, ed.slots,
      regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hInv.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩,
      hEnv.1.1, hQi, hTl, hSlLen, hCapEq0, hCapNe0, hCntU, hPwf, hSnd, hCmp, hUnu, by
        have h1 := sep_mono (P := lkDelStackMem rm [] dsRest dsCapBytes) hDelIdle (by fperm hx)
        fperm h1⟩)
    (by fperm hFull2)

private theorem sp_run_to_loopInv
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {ext : AllocMap}
    {ex hBag rest : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64}
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hLeEmp : Spec.VEnv.empty.LE env)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    SfDeclLoopInvCastB rt envRaw budSubC budC oc lkenv env H m := by
  rcases hRun with ⟨_, _, _, _, hEnv, _, hInv, _, _, _, hm⟩
  obtain ⟨_, hCore⟩ := gfNi_twoZone_to_sfEnvLiveCore
    (R_bag := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))) hEnv
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv) hQi hTl hSnd hCmp
    (by fperm hm)
  exact gfa_sfEnvLiveCore_to_loopInv htrC.wf_cast htrC hal hLeEmp hCore

private theorem sp_twoZone_liveCore_to_sfEnvLiveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R_bag : Bag}
    {F F_sl : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hCore : (SfLiveEnvCore (lkConcreteHeapDen rt) H envRaw lkenv ⋆ F_sl) m)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F) m) :
    ∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m := by
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by
    fperm [SfLiveEnvCore, lkConcreteHeapDen] hCore :
    (lkEnvLiveMem H envRaw lkenv ⋆ (LkLiveHeapInvCore rt H ⋆ F_sl)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, hsnd', hcmp', hmEL0⟩
  have hmEL : (lkEnvStructMem envRaw es' cap' len' tm' qi' tl' ⋆
      cell64 (envRaw + 40#64) ver' ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mREL) m :=
    by have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp (by fperm hm :
      (ed.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    have hSlLen : ed.slots.length = ed.cap.toNat := by
      by_cases hes : ed.es = 0#64
      · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
      · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', ← hCap, hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hRF; rw [← hCap, ite_eq_right hc0, ← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
          {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
          (lkEnvSlots base s1 ⋆ R1) m → (lkEnvEntriesMem base s2 ⋆ R2) m →
          s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h2) (by fperm h1)
            have e1 := eq64 (a := base + 8#64) (by fperm h2) (by fperm h1)
            have e2 := eq64 (a := base + 16#64) (by fperm h2) (by fperm h1)
            have e3 := eq64 (a := base + 24#64) (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  exact gfNi_twoZone_to_sfEnvLiveCore hEnv hInv (hQi ▸ hqi') (hTl ▸ htl')
    (fun ent hent hu => hsnd' ⟨ent.name, ent.hash, ent.cinfo, ent.state⟩
      (hSlEq ▸ List.mem_map_of_mem hent) hu)
    (fun nm ci hf => by
      obtain ⟨s', hs', hu, hnm, hh, hci⟩ := hcmp' nm ci hf
      rw [hSlEq] at hs'; obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs'
      exact ⟨ent, hent, hu, hnm, hh, hci⟩) hm

/-- **Unconditional Aligned LIVE Mode-V `.quotDecl` Soundness (`gfNi_addDecl_quot_sound`):**
proves `lk_env_add_decl` soundness + declaration containment for `.quotDecl` (BOTH
`quotInit = false` AND `quotInit = true`) directly on `v2AdAlignRunMem` with ZERO TC hypotheses. -/
public theorem gfNi_addDecl_quot_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H1 : LkHeapMap} {ext : AllocMap}
    {ex hBag rest : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hLeEmp : Spec.VEnv.empty.LE env)
    (hGate : LkDeclStd3GateOk H1 ed .quotDecl)
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr .quotDecl)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' .quotDecl ∧ VEnvContainsDecl env' .quotDecl ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hqPtr : declPtr = 9#64 := hDecl; subst hqPtr
  have hPol : Std3DeclPolicy env lkenv .quotDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  rcases hRun with ⟨hrtNe, _, _, _, hEnv, hTc, hInv, mH, _, hSp, hm⟩
  let F_ctx : Mem 64 → Prop :=
    td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out
  have hSpQ : v2EnvExtSplit ext envRaw ed F_ctx := gfNi_run_envExtSplit hTc.1 hSp
  have hV2Full : v2HeapInv H1 (bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv
  obtain ⟨F_c1, hCore1⟩ := gfNi_twoZone_to_sfEnvLiveCore (F := F_ctx) hEnv hV2Full hQi hTl hSnd0
    hCmp0 (by dsimp only [F_ctx]; fperm hm)
  have hLoopH1 : SfDeclLoopInvCastB rt envRaw budSubC budC oc lkenv env H1 m3 :=
    gfa_sfEnvLiveCore_to_loopInv hwfC htrC hal hLeEmp hCore1
  let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
    xs = (rt, 0#64, envRaw, ()) ∧ mx = m3 ∧
    ∀ (rc : BitVec 32) m'',
      (rc = 0#32 → ∃ (lkenv' : LkEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        lkEnvAddQuotPure lkenv = .ok lkenv' ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m'') →
      Px (rc, ()) m''
  have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
    ⟨h1, h2, fun rc m'' hr => hi _ _ (hk rc m'' hr)⟩
  have hSqL1 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_q := by
    rintro _ _ Px Xx ⟨rfl, rfl, hk⟩
    have hCall := sfV2Align_envAddQuot_sound_uncond RoState.empty hnd hrtNe hEnv hRef hV2Full
      hSpQ hLoopH1 (by dsimp only [F_ctx]; fperm hm)
      fun rc H4 _ _ m4 _ _ _ _ hEnv4 hInv4 hOk hm4' => hk rc m4 fun hrc0 =>
        let ⟨lkenv', F_sl, hPure, hCore⟩ := hOk hrc0
        let ⟨F4, hCore4⟩ := sp_twoZone_liveCore_to_sfEnvLiveCore (F_sl := F_ctx ⋆ F_sl) hEnv4 hInv4
          (by fperm hCore) hm4'
        ⟨lkenv', H4, F4, hPure, hCore4⟩
    have hXFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) := by
      unfold sfCanonΓL1
      exact foldFnEnv_xFree RoState.empty sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) _
    exact hXFree _ _ _ _ _ _ _ Xx hCall
  refine sp_preDeclHooks_has_addDecl_quot ro Ψ_ad hxb hΨm hL1 hSqM hSqL1 _ m3 _
    (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, by decide⟩⟩)]
  dsimp only [lkObjTagSpec]
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide]
  refine ⟨rfl, rfl, fun rc m4 hRes => ?_⟩
  dsimp only [lkExpectOkRcSpec, lkCps]
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; intro h; exact absurd h hrc
  rw [ite_eq_right hrc]; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  intro _
  obtain ⟨lkenv', H4, F4, hqOk, hCore4⟩ := hRes rfl
  cases hqi : lkenv.quotInit with
  | true =>
    have hEq : lkenv' = lkenv := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
      exact hqOk.symm
    rw [hEq] at hCore4
    have hVCont : VEnvContainsDecl env .quotDecl := vEnvContainsDecl_quot_of_quotInit htrC hqi
    have hLkCont : LkEnvContainsDecl lkenv .quotDecl := vEnvContainsDecl_to_lkEnv hal hVCont
    exact ⟨budSubC, budC, oc, lkenv, env, H4, F4, hwfC, htrC, hal,
      Spec.VEnv.le_refl _, hLkCont, hVCont, hCore4⟩
  | false =>
    have hFr : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
        env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
      cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
      simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
      by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
          lkenv.contains (lkStrName2 "Quot" "mk") ||
          lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
      · simp [hdup] at hqOk
      have hdupF := Bool.eq_false_iff.mpr hdup
      simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hdupF
      exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
             by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
             by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
             by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
    obtain ⟨_, hAddQ, _, htr', hle⟩ :=
      lkEnvAddQuotPure_sound_trEnvCastB htrC hqi hPol hFr hqOk
    have hVCont : VEnvContainsDecl env.addQuot .quotDecl :=
      vEnvContainsDecl_quot_of_quotInit htr' (lkEnvAddQuotPure_quotInit_true hqOk)
    have hLkCont : LkEnvContainsDecl lkenv' .quotDecl :=
      vEnvContainsDecl_to_lkEnv (envFreshAligned_addQuot hal hAddQ) hVCont
    exact ⟨_, _, _, lkenv', env.addQuot, H4, F4, htr'.wf_cast, htr',
      envFreshAligned_addQuot hal hAddQ, hle, hLkCont, hVCont, hCore4⟩

private theorem sp_addDecl_ax
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {av : LkAxiomVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv)
    (hUses : EnvUsesOnlyDeclared env) (hal : EnvFreshAligned lkenv env)
    (hLeEmp : Spec.VEnv.empty.LE env)
    (hGate : LkDeclStd3GateOk H1 ed (.axDecl av))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr (.axDecl av)) (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTcTriad : ∀ (okVal : List Nat → Prop),
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) →
      ∃ (Frame : Type)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop),
        (∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
          TcLowerCicInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc)) ∧
        (∀ {tc H0 extA ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
            {le0 err0 : BitVec 32} {us : List Nat},
          let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          v2AlignEnvInv (H0, extA) envRaw ed0 → LkEnvDataReflectsLkEnv H0 ed0 lkenv →
          ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
          (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
            ∃ (nm : LkName) (ci : LkConstInfo),
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
              LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
          (∀ nm ci, lkenv.find? nm = some ci →
            ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
          (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
            ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
            ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
            ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
            SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
            (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
            v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
              mOut (H0, extA) hBag0 mH0) →
          m1.inter ro.mem = ∅ →
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 extA R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) err0 ⋆
             (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0))
            m1 →
          ∃ (H_post : LkHeapMap) (Fr : Frame),
            LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H_post ∧
            invH (fun i => us.getD i 0) tc H_post Fr .empty lps0 128 m1 ∧
            LiveFootprint H_post (HeapReach H_post (rcSupp R_keep))) ∧
        (∀ {tc H_tc Fr lps0 m2} {us : List Nat},
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
          v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2))
    (hChkTr : ∀ {H0 : LkHeapMap} {extA : AllocMap} {exA hBA restA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData}
        {ePtr lpPtr : BitVec 64} {eE : LkExpr} {lps0 : List LkName} {m0 : Mem 64},
      LiveExprIn H0 ePtr eE → HeapReach H0 (fun q => 0 < restA q) ePtr →
      LiveLpsIn H0 lpPtr lps0 → HeapReach H0 (fun q => 0 < restA q) lpPtr →
      lps0.Nodup → lkExprLC eE → m0.inter ro.mem = ∅ →
      LkEnvDataReflectsLkEnv H0 edA lkenv →
      SfDeclLoopInvCastB rt envRaw budSubC budC oc lkenv env H0 m0 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out H0 extA exA hBA edA tdA 0#32 0#32 m0 →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, ePtr, lpPtr, opsRaw + 48#64, ()) m0
        (fun (r, ()) _ => r ≠ 0#64 →
          (∃ e', TrExprS env lkenv lps0 .empty eE e' ∧ e'.WF lps0.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
          (∀ u, lps0 = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
            env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u eE →
            LkExprIsQuotSoundType u eE))
        (fun _ _ _ _ => False)) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.axDecl av) ∧ VEnvContainsDecl env' (.axDecl av) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hKmF : KeepMetaOnFrame rt emp
      (UnivAddDeclIndWpBase.SfScratchOwned (UnivArenaDriverWpBase.sfScratchOwn rt) []) :=
    sp_kmf_nil rt
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, hc1, hcv⟩
  dsimp only [lkCWrapVoidSpec]; refine sp_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine sp_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
  rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
    (TwoZoneReach.root rfl) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
    (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
  have hFinish : ∀ (H5 : LkHeapMap) (ext5 : AllocMap) (ex5 hBag5 : Bag) (ed5 : LkDecodeEnvData)
      (td5 : LkDecodeTcStateData) (err5 : BitVec 32) (m5 : Mem 64) (ty' : VExpr),
      (ed5.bag = ed.bag ∧ ed5.es = ed.es ∧ ed5.slots = ed.slots ∧ ed5.tl = ed.tl ∧
       ed5.ver = ed.ver ∧ (ed5.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H5 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H5 ext5 ex5 hBag5 ed5 td5 0#32 err5 m5 →
      lkenv.find? av.toConstantVal.name = none → av.toConstantVal.levelParams.Nodup →
      TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      Std3DeclPolicy env lkenv (.axDecl av) →
      lkCps sfEnvStoreConstLocalSpec (rt, 0#64, envRaw, declPtr, 1#32, ())
        (fun (ok, e, ()) m4 =>
          (if ok = false then e else 0#32) = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' (.axDecl av) ∧ VEnvContainsDecl env' (.axDecl av) ∧
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) m5 := by
    intro H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy hTyUses hPolAx
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 declPtr (.axInfo av) := ⟨vp, hc0, cvp, hc1, hcv⟩
    have hci5 : LiveCInfoIn H5 declPtr (.axInfo av) :=
      liveCInfoIn_mono_on hleR5 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
    have hD5 : HeapReach H5 (fun q => 0 < rest q) declPtr := TwoZoneReach.root hRootD
    have hQi5 : ((ed5.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd5.2.2.2.2.2]; exact hQi
    have hTl5 : ed5.tl.toNat = lkenv.trustLevel := by rw [hEd5.2.2.2.1]; exact hTl
    refine sp_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .axInfo av) (Roots := Roots)
      hKmF hci0 rfl
      (sp_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle5 hEd5.2.2.1 hQi5 hTl5 hSnd0 hCmp0 hRun5))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ _ =>
        gfNi_addConst_cic_step (ci := .axInfo av) (okVal := fun _ => False) htrC hal hGate hRef
          hFresh hAdd (sp_wf_km_map (fun _ _ => trivial) hDen')
          (Or.inl ⟨av, ty', rfl, rfl, hNd, htrTy, hTyUses, hPolAx⟩))
      (gfNi_storeConst0_true (fun _ h => by cases h) hci5 hD5 hRun5))
  by_cases hIn8 : ∃ okVal : List Nat → Prop,
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) ∧
      okVal (List.replicate av.toConstantVal.levelParams.length 0) ∧
      LkDeclLevelsBound (fun k => k ≤ 8) budC env okVal (.axDecl av) ∧
      ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) budC env oc lkenv av.toConstantVal.levelParams
          (fun i => us.getD i 0) .empty av.toConstantVal.type
  · obtain ⟨okVal, hNonEmpty, hAxOk, hLvlB, hCohDecl⟩ := hIn8
    obtain ⟨Frame, invH, hTriad, hEnterInv, hExitInv⟩ := hTcTriad okVal hNonEmpty
    refine sp_expVoid_enter (gfNi_checkConstantVal_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hΨm
      hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB hΨAd hHkMv hHkM hSafeChk hSafeES hRun.2.2.1 hOpsAl
      hAddrs hRootsSub hRef hQi hTl hSnd0 hCmp0 hUses hmE hNonEmpty
      (fun us hlen hok => ⟨hCohDecl us hlen hok, hLvlB us hlen hok⟩)
      hTriad hEnterInv hExitInv hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hFresh hNd _ htrTy _
        hTyUses hHasTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hTy0 : HasTypeCastB (fun k => k ≤ 8) budC env oc av.toConstantVal.levelParams.length
        (fun _ => 0) [] ty' (.sort u) := by
      have h := (hHasTy (List.replicate av.toConstantVal.levelParams.length 0) (by simp) hAxOk).2
      have hEqFn : (fun i => (List.replicate av.toConstantVal.levelParams.length 0).getD i 0) =
          fun _ => 0 := by funext i; simp [List.getD, List.getElem?_replicate]; split <;> rfl
      rwa [hEqFn] at h
    exact hFinish H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy
      hTyUses (sfV2Capstone_ax_policy_of_gate_and_type htrC hGate hRef htrTy hTy0)
  · refine sp_expVoid_enter (gfNi_checkConstantVal_fallback ro Ψ_ad hnd hΨm hΨA hHkM hSafeChk
      hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0
      (fun h1 h2 h3 h4 h5 h6 h7 h8 => hChkTr h1 h2 h3 h4 h5 h6 h7 hRef
        (sp_run_to_loopInv htrC hal hLeEmp hQi hTl hSnd0 hCmp0 h8) h8)
      hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy _ hTyUses
        hQs438 => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hPolAx : Std3DeclPolicy env lkenv (.axDecl av) := by
      refine lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef ?_
      intro av0 u hEq hNm hLps hAny; injection hEq with hAvEq; subst hAvEq
      rcases hGate with ⟨_, ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, hEqEnv, hQuotEnv⟩⟩
      · exfalso
        have hv := congrArg lkNameToVName (hBad.symm.trans hNm)
        simp [lkNameToVName_lkStrName1, lkNameToVName_lkStrName2, VName.mkStr1, VName.mkStr2] at hv
      · exfalso
        have hv := congrArg lkNameToVName (hBad.symm.trans hNm)
        simp only [lkNameToVName_lkStrName2, VName.mkStr2, VName.mkStr1, VName.str.injEq] at hv
        have hne : "Classical".toUTF8.toList ≠ "Quot".toUTF8.toList := by
          rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList,
            LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
        exact hne hv.1.2
      · exact hQs438 u hLps (lkEnvHasCanonEq_to_vEnv hEqEnv hRef htrC).1
          (lkEnvHasCanonQuotTypes_to_vEnv hQuotEnv hRef htrC).1 hAny
    exact hFinish H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy
      hTyUses hPolAx

private theorem sp_addDecl_defn
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {dv : LkDefinitionVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv)
    (hUses : EnvUsesOnlyDeclared env) (hal : EnvFreshAligned lkenv env)
    (hLeEmp : Spec.VEnv.empty.LE env)
    (hGate : LkDeclStd3GateOk H1 ed (.defnDecl dv))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr (.defnDecl dv)) (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTcTriad : ∀ (okVal : List Nat → Prop),
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) →
      ∃ (Frame : Type)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop),
        (∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
          TcLowerCicInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc)) ∧
        (∀ {tc H0 extA ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
            {le0 err0 : BitVec 32} {us : List Nat},
          let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          v2AlignEnvInv (H0, extA) envRaw ed0 → LkEnvDataReflectsLkEnv H0 ed0 lkenv →
          ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
          (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
            ∃ (nm : LkName) (ci : LkConstInfo),
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
              LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
          (∀ nm ci, lkenv.find? nm = some ci →
            ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
          (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
            ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
            ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
            ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
            SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
            (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
            v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
              mOut (H0, extA) hBag0 mH0) →
          m1.inter ro.mem = ∅ →
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 extA R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) err0 ⋆
             (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0))
            m1 →
          ∃ (H_post : LkHeapMap) (Fr : Frame),
            LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H_post ∧
            invH (fun i => us.getD i 0) tc H_post Fr .empty lps0 128 m1 ∧
            LiveFootprint H_post (HeapReach H_post (rcSupp R_keep))) ∧
        (∀ {tc H_tc Fr lps0 m2} {us : List Nat},
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
          v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2))
    (hChkTr : ∀ {H0 : LkHeapMap} {extA : AllocMap} {exA hBA restA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData}
        {ePtr lpPtr : BitVec 64} {eE : LkExpr} {lps0 : List LkName} {m0 : Mem 64},
      LiveExprIn H0 ePtr eE → HeapReach H0 (fun q => 0 < restA q) ePtr →
      LiveLpsIn H0 lpPtr lps0 → HeapReach H0 (fun q => 0 < restA q) lpPtr →
      lps0.Nodup → lkExprLC eE → m0.inter ro.mem = ∅ →
      LkEnvDataReflectsLkEnv H0 edA lkenv →
      SfDeclLoopInvCastB rt envRaw budSubC budC oc lkenv env H0 m0 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out H0 extA exA hBA edA tdA 0#32 0#32 m0 →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, ePtr, lpPtr, opsRaw + 48#64, ()) m0
        (fun (r, ()) _ => r ≠ 0#64 →
          (∃ e', TrExprS env lkenv lps0 .empty eE e' ∧ e'.WF lps0.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
          (∀ u, lps0 = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
            env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u eE →
            LkExprIsQuotSoundType u eE))
        (fun _ _ _ _ => False)) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.defnDecl dv) ∧ VEnvContainsDecl env' (.defnDecl dv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hKmF : KeepMetaOnFrame rt emp
      (UnivAddDeclIndWpBase.SfScratchOwned (UnivArenaDriverWpBase.sfScratchOwn rt) []) :=
    sp_kmf_nil rt
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
  dsimp only [lkCWrapVoidSpec]; refine sp_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte,
    show (1#32 : BitVec 32) ≠ 0#32 by decide]
  refine sp_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
  rw [hGate.1, show (LkDefSafety.safeDef.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
    ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
    (TwoZoneReach.root rfl) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
    (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  have hFinish : ∀ (okVal : List Nat → Prop) (H6 : LkHeapMap) (ext6 : AllocMap)
      (ex6 hBag6 : Bag) (ed6 : LkDecodeEnvData) (td6 : LkDecodeTcStateData)
      (err6 : BitVec 32) (m6 : Mem 64) (ty' val' : VExpr),
      (ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
       ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H6 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H6 ext6 ex6 hBag6 ed6 td6 0#32 err6 m6 →
      lkenv.find? dv.toConstantVal.name = none → dv.toConstantVal.levelParams.Nodup →
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' →
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' →
      ty'.WF dv.toConstantVal.levelParams.length 0 →
      val'.WF dv.toConstantVal.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) budC env oc dv.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] val' ty') →
      lkCps sfEnvStoreConstLocalSpec (rt, 0#64, envRaw, declPtr, 1#32, ())
        (fun (ok, e, ()) m4 =>
          (if ok = false then e else 0#32) = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' (.defnDecl dv) ∧ VEnvContainsDecl env' (.defnDecl dv) ∧
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) m6 := by
    intro okVal H6 ext6 ex6 hBag6 ed6 td6 err6 m6 ty' val' hEd6 hle6 hRun6 hFresh hNd htrTy
      htrVal hwfTy hwfVal huseTy huseVal hHasVal
    have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
      hle6.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 declPtr (.defnInfo dv) :=
      ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
    have hci6 : LiveCInfoIn H6 declPtr (.defnInfo dv) :=
      liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
    have hD6 : HeapReach H6 (fun q => 0 < rest q) declPtr := TwoZoneReach.root hRootD
    have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd6.2.2.2.2.2]; exact hQi
    have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd6.2.2.2.1]; exact hTl
    refine sp_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) (Roots := Roots)
      hKmF hci0 rfl
      (sp_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle6 hEd6.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ _ =>
        gfNi_addConst_cic_step (ci := .defnInfo dv) (okVal := okVal) htrC hal hGate hRef hFresh
          hAdd (sp_wf_km_map (fun _ _ => trivial) hDen')
          (Or.inr (Or.inl ⟨dv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hwfTy, hwfVal,
            huseTy, huseVal, hHasVal⟩)))
      (gfNi_storeConst0_true (fun _ h => by cases h) hci6 hD6 hRun6))
  by_cases hIn8 : ∃ okVal : List Nat → Prop,
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) ∧
      LkDeclLevelsBound (fun k => k ≤ 8) budC env okVal (.defnDecl dv) ∧
      ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) budC env oc lkenv dv.toConstantVal.levelParams
          (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
        TrExprCohSub (fun k => k ≤ 8) budC env oc lkenv dv.toConstantVal.levelParams
          (fun i => us.getD i 0) .empty dv.value
  · obtain ⟨okVal, hNonEmpty, hLvlB, hCohDecl⟩ := hIn8
    obtain ⟨Frame, invH, hTriad, hEnterInv, hExitInv⟩ := hTcTriad okVal hNonEmpty
    refine sp_expVoid_enter (gfNi_checkConstantVal_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hΨm
      hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk
      hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hRef hQi hTl hSnd0 hCmp0 hUses hmE hNonEmpty
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hLvlB us hlen hok).1⟩)
      hTriad hEnterInv hExitInv hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hFresh hNd hLcTy htrTy
        hwfTy huseTy hHasTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv5 := liveCValIn_mono_on hleR5 (heapClosed_reach _ _) hRcv hcv
    have hval5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRval hval
    have hRcv5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5.2.2.2.2.2.2.1.1.1 hEd5
      hle5 hRef hQi hTl hSnd0 hCmp0
    refine sp_expVoid_enter (gfNi_checkValHasType_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hΨm
      hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB (fun h => hΨAd (h.imp id Or.inr)) hHkMv hHkM hSafeChk
      hSafeDE hRun.2.2.1 hUses hmE hNonEmpty hRef5 hQi5 hTl5 hSnd5 hCmp5 hLcTy htrTy
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hHasTy us hlen hok).1,
        (hHasTy us hlen hok).2⟩)
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).2, (hLvlB us hlen hok).2⟩)
      hTriad hEnterInv hExitInv hcv5 hRcv5 hval5 hRval5 hRun5 (fun e _ he h0 => absurd h0 he)
      fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal
        hHasVal => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hEd56 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
        ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd6.1.trans hEd5.1, hEd6.2.1.trans hEd5.2.1, hEd6.2.2.1.trans hEd5.2.2.1,
       hEd6.2.2.2.1.trans hEd5.2.2.2.1, hEd6.2.2.2.2.1.trans hEd5.2.2.2.2.1,
       hEd6.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
    exact hFinish okVal H6 ext6 ex6 hBag6 ed6 td6 err6 m6 ty' val' hEd56
      (gfNi_le_trans hle5 (hEd5.1 ▸ hle6)) hRun6 hFresh hNd htrTy htrVal hwfTy hwfVal huseTy
      huseVal hHasVal
  · refine sp_expVoid_enter (gfNi_checkConstantVal_fallback ro Ψ_ad hnd hΨm hΨA hHkM hSafeChk
      hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0
      (fun h1 h2 h3 h4 h5 h6 h7 h8 => hChkTr h1 h2 h3 h4 h5 h6 h7 hRef
        (sp_run_to_loopInv htrC hal hLeEmp hQi hTl hSnd0 hCmp0 h8) h8)
      hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy hwfTy
        huseTy _ => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv5 := liveCValIn_mono_on hleR5 (heapClosed_reach _ _) hRcv hcv
    have hval5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRval hval
    have hRcv5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5.2.2.2.2.2.2.1.1.1 hEd5
      hle5 hRef hQi hTl hSnd0 hCmp0
    refine sp_expVoid_enter (gfNi_checkValHasType_fallback ro Ψ_ad hnd hΨm hΨA hHkM hSafeChk hSafeDE
      hRun.2.2.1 hNd
      (fun h1 h2 h3 h4 h5 h6 h7 h8 => hChkTr h1 h2 h3 h4 h5 h6 h7 hRef5
        (sp_run_to_loopInv htrC hal hLeEmp hQi5 hTl5 hSnd5 hCmp5 h8) h8)
      hcv5 hRcv5 hval5 hRval5 hRun5 (fun e _ he h0 => absurd h0 he)
      fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hEd56 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
        ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd6.1.trans hEd5.1, hEd6.2.1.trans hEd5.2.1, hEd6.2.2.1.trans hEd5.2.2.1,
       hEd6.2.2.2.1.trans hEd5.2.2.2.1, hEd6.2.2.2.2.1.trans hEd5.2.2.2.2.1,
       hEd6.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
    exact hFinish (fun _ => False) H6 ext6 ex6 hBag6 ed6 td6 err6 m6 ty' val' hEd56
      (gfNi_le_trans hle5 (hEd5.1 ▸ hle6)) hRun6 hFresh hNd htrTy htrVal hwfTy hwfVal huseTy
      huseVal (fun _ _ hf => False.elim hf)

private theorem sp_thm_finish
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr vp cvp valp ap : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {budSubC budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {tv : LkTheoremVal} {H1 H6 : LkHeapMap} {ext6 : AllocMap} {ex6 hBag6 rest : Bag}
    {ed ed6 : LkDecodeEnvData} {td6 : LkDecodeTcStateData} {err6 : BitVec 32} {m6 : Mem 64}
    {okVal : List Nat → Prop} {ty' val' : VExpr}
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hGate : LkDeclStd3GateOk H1 ed (.thmDecl tv)) (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hRootD : 0 < rest declPtr) (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit)
    (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hc0 : LkTwoZoneCtor H1 LkPersistMap.empty declPtr 2 [vp] [])
    (hc1 : LkTwoZoneCtor H1 LkPersistMap.empty vp 0 [cvp, valp, ap] [])
    (hcv : tv.toConstantVal.Realizes H1 LkPersistMap.empty cvp)
    (hval : LiveExprIn H1 valp tv.value)
    (hall : LiveLpsIn H1 ap tv.all)
    (hEd6 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
      ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32))
    (hle6 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H6)
    (hRun6 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H6 ext6 ex6 hBag6 ed6 td6 0#32 err6 m6)
    (hFresh : lkenv.find? tv.toConstantVal.name = none) (hNd : tv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val')
    (hwfTy : ty'.WF tv.toConstantVal.levelParams.length 0)
    (hwfVal : val'.WF tv.toConstantVal.levelParams.length 0)
    (huseTy : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (huseVal : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hHasVal : ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB (fun k => k ≤ 8) budC env oc tv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') :
    lkCps sfEnvStoreConstLocalSpec (rt, 0#64, envRaw, declPtr, 1#32, ())
      (fun (ok, e, ()) m4 =>
        (if ok = false then e else 0#32) = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.thmDecl tv) ∧ VEnvContainsDecl env' (.thmDecl tv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) m6 := by
  have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
    hle6.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci0 : LiveCInfoIn H1 declPtr (.thmInfo tv) :=
    ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  have hci6 : LiveCInfoIn H6 declPtr (.thmInfo tv) :=
    liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
  have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd6.2.2.2.2.2]; exact hQi
  have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd6.2.2.2.1]; exact hTl
  refine sp_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .thmInfo tv) (Roots := Eq declPtr)
    (sp_kmf_nil rt) hci0 rfl
    (sp_wf_km_map (fun _ _ _ h => nomatch h)
      (gfNi_run_to_wf hAddrs (fun _ hq => hq ▸ hRootD) hle6 hEd6.2.2.1 hQi6 hTl6 hSnd0 hCmp0
        hRun6))
    hFresh (fun e _ he _ h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ _ =>
      gfNi_addConst_cic_step (ci := .thmInfo tv) (okVal := okVal) htrC hal hGate hRef hFresh hAdd
        (sp_wf_km_map (fun _ _ => trivial) hDen')
        (Or.inr (Or.inr ⟨tv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hwfTy, hwfVal,
          huseTy, huseVal, hHasVal⟩)))
    (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hRootD) hRun6))

private theorem sp_addDecl_thm
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {tv : LkTheoremVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeIP : ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv)
    (hUses : EnvUsesOnlyDeclared env) (hal : EnvFreshAligned lkenv env)
    (hLeEmp : Spec.VEnv.empty.LE env)
    (hGate : LkDeclStd3GateOk H1 ed (.thmDecl tv))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr (.thmDecl tv)) (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTcTriad : ∀ (okVal : List Nat → Prop),
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) →
      ∃ (Frame : Type)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop),
        (∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
          TcLowerCicInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budC env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc)) ∧
        (∀ {tc H0 extA ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
            {le0 err0 : BitVec 32} {us : List Nat},
          let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          v2AlignEnvInv (H0, extA) envRaw ed0 → LkEnvDataReflectsLkEnv H0 ed0 lkenv →
          ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
          (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
            ∃ (nm : LkName) (ci : LkConstInfo),
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
              LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
          (∀ nm ci, lkenv.find? nm = some ci →
            ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
          (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
            ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
            ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
            ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
            SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
            (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
            v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
              mOut (H0, extA) hBag0 mH0) →
          m1.inter ro.mem = ∅ →
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 extA R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) err0 ⋆
             (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0))
            m1 →
          ∃ (H_post : LkHeapMap) (Fr : Frame),
            LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H_post ∧
            invH (fun i => us.getD i 0) tc H_post Fr .empty lps0 128 m1 ∧
            LiveFootprint H_post (HeapReach H_post (rcSupp R_keep))) ∧
        (∀ {tc H_tc Fr lps0 m2} {us : List Nat},
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
          v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2))
    (hChkTr : ∀ {H0 : LkHeapMap} {extA : AllocMap} {exA hBA restA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData}
        {ePtr lpPtr : BitVec 64} {eE : LkExpr} {lps0 : List LkName} {m0 : Mem 64},
      LiveExprIn H0 ePtr eE → HeapReach H0 (fun q => 0 < restA q) ePtr →
      LiveLpsIn H0 lpPtr lps0 → HeapReach H0 (fun q => 0 < restA q) lpPtr →
      lps0.Nodup → lkExprLC eE → m0.inter ro.mem = ∅ →
      LkEnvDataReflectsLkEnv H0 edA lkenv →
      SfDeclLoopInvCastB rt envRaw budSubC budC oc lkenv env H0 m0 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out H0 extA exA hBA edA tdA 0#32 0#32 m0 →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, ePtr, lpPtr, opsRaw + 48#64, ()) m0
        (fun (r, ()) _ => r ≠ 0#64 →
          (∃ e', TrExprS env lkenv lps0 .empty eE e' ∧ e'.WF lps0.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
          (∀ u, lps0 = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
            env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u eE →
            LkExprIsQuotSoundType u eE))
        (fun _ _ _ _ => False)) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.thmDecl tv) ∧ VEnvContainsDecl env' (.thmDecl tv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 = 26 := by decide
    rwa [hEq] at hB
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  dsimp only [lkCWrapVoidSpec]; refine sp_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte,
    show (2#32 : BitVec 32) ≠ 0#32 by decide, show (2#32 : BitVec 32) ≠ 1#32 by decide]
  refine sp_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hRun.2.2.1]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hip0 : pIP = 0#64
  · rw [ite_eq_left hip0]; intro h0; exact absurd h0 (by decide)
  rw [ite_eq_right hip0]
  have ⟨np0, lp0, tp0, hcvC0, _, _, hty0⟩ := hcv
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hcvC0 2 (by simp) ?_)
  refine sp_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], _, hc1, List.mem_cons_self⟩)
  have hRtp0 : HeapReach H1 (fun q => 0 < rest q) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
    (TwoZoneReach.root rfl) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
    (Or.inl ⟨0, [cvp, valp, ap], _, hc1, List.mem_cons_self⟩)
  by_cases hIn8 : ∃ okVal : List Nat → Prop,
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) ∧
      LkDeclLevelsBound (fun k => k ≤ 8) budC env okVal (.thmDecl tv) ∧
      ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) budC env oc lkenv tv.toConstantVal.levelParams
          (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
        TrExprCohSub (fun k => k ≤ 8) budC env oc lkenv tv.toConstantVal.levelParams
          (fun i => us.getD i 0) .empty tv.value
  · obtain ⟨okVal, hNonEmpty, hLvlB, hCohDecl⟩ := hIn8
    obtain ⟨Frame, invH, hTriad, hEnterInv, hExitInv⟩ := hTcTriad okVal hNonEmpty
    refine sp_expVoid_enter (gfNi_checkConstantVal_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hΨm
      hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk
      hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hRef hQi hTl hSnd0 hCmp0 hUses hmE hNonEmpty
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hLvlB us hlen hok).1⟩)
      hTriad hEnterInv hExitInv hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hFresh hNd hLcTy htrTy
        hwfTy huseTy hHasTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hty5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp0 hty0
    have hRtp5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) tp0 hRtp0
    obtain ⟨Rops5, hmOps5, hSet5⟩ := gfNi_run_ops_cells hRun5
    refine sp_expBool_enter ⟨pIP, ctxRaw, err5, _,
      by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5, fun mw5 hmw5 => ?_⟩
    have hRun5w := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
    have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5w.2.2.2.2.2.2.1.1.1 hEd5
      hle5 hRef hQi hTl hSnd0 hCmp0
    intro hDisj5
    refine gfNi_adIsProp_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hPresL2
      hMonoL2 hB26 (fun h => hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h) hHkMv
      (fun hCont => hSafeIP hty5 hRtp5 hRun5w hCont)
      hmE hRef5 hQi5 hTl5 hSnd5 hCmp5 hTriad hEnterInv hExitInv hty5 hRtp5 hLcTy htrTy
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hHasTy us hlen hok).2⟩) hDisj5 hRun5w
      fun ipRes H5b ext5b ex5b hBag5b ed5b td5b err5b m5b hEd5b hle5b hRun5b _ => ?_
    obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
    refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
    by_cases herr5b : err5b ≠ 0#32
    · rw [ite_eq_left herr5b]; simp only [↓reduceIte]; intro h0; exact absurd h0 herr5b
    rw [ite_eq_right herr5b]; simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hip : ipRes ≠ 0#32
    · rw [decide_eq_true hip]; simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd05b : ed5b.bag = ed.bag ∧ ed5b.es = ed.es ∧ ed5b.slots = ed.slots ∧
          ed5b.tl = ed.tl ∧ ed5b.ver = ed.ver ∧ (ed5b.qi &&& 1#32) = (ed.qi &&& 1#32) :=
        ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
         hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
         hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
      have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H5b :=
        gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
      have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5b :=
        hle05b.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv
      have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
      have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) cvp hRcv
      have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) valp hRval
      have ⟨hRef5b, hQi5b, hTl5b, hSnd5b, hCmp5b⟩ := gfNi_ed_reflect_mono
        hRun5b.2.2.2.2.2.2.1.1.1 hEd05b hle05b hRef hQi hTl hSnd0 hCmp0
      refine sp_expVoid_enter (gfNi_checkValHasType_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hΨm
        hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB
        (fun h => hΨAd (h.imp id (fun h2 => Or.inr (Or.inr h2))))
        hHkMv hHkM hSafeChk hSafeDE hRun.2.2.1 hUses hmE hNonEmpty hRef5b hQi5b hTl5b hSnd5b hCmp5b
        hLcTy htrTy (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hHasTy us hlen hok).1,
          (hHasTy us hlen hok).2⟩)
        (fun us hlen hok => ⟨(hCohDecl us hlen hok).2, (hLvlB us hlen hok).2⟩)
        hTriad hEnterInv hExitInv hcv5b hRcv5b hval5b hRval5b hRun5b
        (fun e _ he h0 => absurd h0 he)
        fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal
          hHasVal => ?_)
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd06 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
          ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
        ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
         hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
         hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
      exact sp_thm_finish hAddrs htrC hal hGate hRef hRootD hQi hTl hSnd0 hCmp0 hc0 hc1 hcv hval
        hall hEd06 (gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)) hRun6 hFresh hNd htrTy htrVal hwfTy
        hwfVal huseTy huseVal hHasVal
    · rw [decide_eq_false hip]; simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)
  · refine sp_expVoid_enter (gfNi_checkConstantVal_fallback ro Ψ_ad hnd hΨm hΨA hHkM hSafeChk
      hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0
      (fun h1 h2 h3 h4 h5 h6 h7 h8 => hChkTr h1 h2 h3 h4 h5 h6 h7 hRef
        (sp_run_to_loopInv htrC hal hLeEmp hQi hTl hSnd0 hCmp0 h8) h8)
      hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy hwfTy
        huseTy _ => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hty5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp0 hty0
    have hRtp5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) tp0 hRtp0
    obtain ⟨Rops5, hmOps5, hSet5⟩ := gfNi_run_ops_cells hRun5
    refine sp_expBool_enter ⟨pIP, ctxRaw, err5, _,
      by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5, fun mw5 hmw5 => ?_⟩
    have hRun5w := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
    intro _
    refine hSafeIP hty5 hRtp5 hRun5w
      fun ipRes H5b ext5b ex5b hBag5b ed5b td5b err5b m5b hEd5b hle5b hRun5b => ?_
    obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
    refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
    by_cases herr5b : err5b ≠ 0#32
    · rw [ite_eq_left herr5b]; simp only [↓reduceIte]; intro h0; exact absurd h0 herr5b
    rw [ite_eq_right herr5b]; simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hip : ipRes ≠ 0#32
    · rw [decide_eq_true hip]; simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd05b : ed5b.bag = ed.bag ∧ ed5b.es = ed.es ∧ ed5b.slots = ed.slots ∧
          ed5b.tl = ed.tl ∧ ed5b.ver = ed.ver ∧ (ed5b.qi &&& 1#32) = (ed.qi &&& 1#32) :=
        ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
         hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
         hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
      have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H5b :=
        gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
      have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5b :=
        hle05b.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv
      have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
      have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) cvp hRcv
      have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) valp hRval
      have ⟨hRef5b, hQi5b, hTl5b, hSnd5b, hCmp5b⟩ := gfNi_ed_reflect_mono
        hRun5b.2.2.2.2.2.2.1.1.1 hEd05b hle05b hRef hQi hTl hSnd0 hCmp0
      refine sp_expVoid_enter (gfNi_checkValHasType_fallback ro Ψ_ad hnd hΨm hΨA hHkM hSafeChk
        hSafeDE hRun.2.2.1 hNd
        (fun h1 h2 h3 h4 h5 h6 h7 h8 => hChkTr h1 h2 h3 h4 h5 h6 h7 hRef5b
          (sp_run_to_loopInv htrC hal hLeEmp hQi5b hTl5b hSnd5b hCmp5b h8) h8)
        hcv5b hRcv5b hval5b hRval5b hRun5b (fun e _ he h0 => absurd h0 he)
        fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal => ?_)
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd06 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
          ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
        ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
         hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
         hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
      exact sp_thm_finish (okVal := fun _ => False) hAddrs htrC hal hGate hRef hRootD hQi hTl hSnd0
        hCmp0 hc0 hc1 hcv hval hall hEd06 (gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)) hRun6 hFresh hNd
        htrTy htrVal hwfTy hwfVal huseTy huseVal (fun _ _ hf => False.elim hf)
    · rw [decide_eq_false hip]; simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)

public section

/-- **All-4 Non-Inductive Aligned LIVE Mode-V `lk_env_add_decl` Soundness + Decl Containment
(`gfNi_addDecl_nonInd_sound`):**
discharges `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` soundness across
ALL `4` non-inductive supported declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl`
for BOTH `quotInit = false` AND `true`!) directly on real-driver LIVE Mode-V `v2AdAlignRunMem`
(`hooks = blk + 400#64 ≠ 0#64`), unconditionally discharging `TcCastMeta` via
`tcCastMeta_of_wfStd3CastB`! -/
theorem gfNi_addDecl_nonInd_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {d : LkDecl}
    {H1 H_s : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeIP : ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hNotInd : ∀ lps np0 tys isU, d ≠ .inductDecl lps np0 tys isU)
    (hSup : SfSupportedDecl d) (hGate : LkDeclStd3GateOk H1 ed d)
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr d) (hRootD : 0 < rest declPtr)
    (hDisj3 : m3.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m3)
    (hTcTriad : ∀ (budSub0 bud0 : VBudget) (okVal : List Nat → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub0 bud0 env oc →
      TrEnvCastB (fun k => k ≤ 8) budSub0 bud0 env oc lkenv →
      TcCastMeta (fun k => k ≤ 8) bud0 env oc lkenv →
      (∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us) →
      ∃ (Frame : Type)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop),
        (∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
          TcLowerCicInvH Frame (fun k => k ≤ 8) bud0 env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) bud0 env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud0 env oc lkenv v
            (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
            rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc)) ∧
        (∀ {tc H0 extA ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
            {le0 err0 : BitVec 32} {us : List Nat},
          let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          v2AlignEnvInv (H0, extA) envRaw ed0 → LkEnvDataReflectsLkEnv H0 ed0 lkenv →
          ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
          (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
            ∃ (nm : LkName) (ci : LkConstInfo),
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
              LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
          (∀ nm ci, lkenv.find? nm = some ci →
            ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
              LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
          (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
            ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
            ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
            ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
            SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
            (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
            v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
              mOut (H0, extA) hBag0 mH0) →
          m1.inter ro.mem = ∅ →
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 extA R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) err0 ⋆
             (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0))
            m1 →
          ∃ (H_post : LkHeapMap) (Fr : Frame),
            LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H_post ∧
            invH (fun i => us.getD i 0) tc H_post Fr .empty lps0 128 m1 ∧
            LiveFootprint H_post (HeapReach H_post (rcSupp R_keep))) ∧
        (∀ {tc H_tc Fr lps0 m2} {us : List Nat},
          tc ≠ 0#64 → us.length = lps0.length → okVal us →
          invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
          v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2))
    (hChkTr : ∀ {budSub0 bud0 : VBudget} {H0 : LkHeapMap} {extA : AllocMap}
        {exA hBA restA : Bag} {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData}
        {ePtr lpPtr : BitVec 64} {eE : LkExpr} {lps0 : List LkName} {m0 : Mem 64},
      LiveExprIn H0 ePtr eE → HeapReach H0 (fun q => 0 < restA q) ePtr →
      LiveLpsIn H0 lpPtr lps0 → HeapReach H0 (fun q => 0 < restA q) lpPtr →
      lps0.Nodup → lkExprLC eE → m0.inter ro.mem = ∅ →
      LkEnvDataReflectsLkEnv H0 edA lkenv →
      SfDeclLoopInvCastB rt envRaw budSub0 bud0 oc lkenv env H0 m0 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out H0 extA exA hBA edA tdA 0#32 0#32 m0 →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, ePtr, lpPtr, opsRaw + 48#64, ()) m0
        (fun (r, ()) _ => r ≠ 0#64 →
          (∃ e', TrExprS env lkenv lps0 .empty eE e' ∧ e'.WF lps0.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
          (∀ u, lps0 = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
            env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u eE →
            LkExprIsQuotSoundType u eE))
        (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hIB8 : InBoundWf (fun k => k ≤ 8) := inBoundWf_le8
  obtain ⟨budSubC, budC, _, _, _, hwfC, hmE⟩ :=
    tcCastMeta_of_wfStd3CastB (lkenv := lkenv) hIB8 hLoop.1
  have htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv :=
    ⟨hwfC, hLoop.2.1.consts_tr, hLoop.2.1.quot_tr, hLoop.2.1.defns_tr⟩
  have hUses : EnvUsesOnlyDeclared env := (wfStd3CastB_model_exists_cast boundedHierarchy8 hwfC).2.1
  have hInv1 := gfNi_run_liveHeapInv hRun
  obtain ⟨R_ed, hmEd3⟩ := gfNi_run_edMem hRun
  have ⟨hQi, hTl, hSnd0, hCmp0⟩ := gfNi_init_slots_of_loopInv hRun.2.2.2.2.1 hInv1 hRef hLoop hmEd3
  cases hD : d with
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | inductDecl lps np0 tys isU => exact absurd hD (hNotInd lps np0 tys isU)
  | quotDecl =>
    subst hD
    exact gfNi_addDecl_quot_sound ro Ψ_ad hnd hxb hΨm hL1 hwfC htrC hLoop.2.2.1 hLoop.2.2.2.1 hGate
      hRef hDecl hQi hTl hSnd0 hCmp0 hRun
  | axDecl av =>
    subst hD
    exact sp_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj3
      (sp_addDecl_ax deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 hΨtcM hΨ1bLe hPresL2
        hMonoL2 hB hOpsAl (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk hSafeES htrC hmE
        hUses hLoop.2.2.1 hLoop.2.2.2.1 hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hRun
        (fun okVal hNE => hTcTriad budSubC budC okVal hwfC htrC hmE hNE)
        (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => hChkTr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))
  | defnDecl dv =>
    subst hD
    exact sp_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj3
      (sp_addDecl_defn deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 hΨtcM hΨ1bLe hPresL2
        hMonoL2 hB hOpsAl (fun h => hΨAd (h.imp id (fun h2 => h2.imp id Or.inr))) hHkMv hHkM
        hSafeChk hSafeES hSafeDE htrC hmE hUses hLoop.2.2.1 hLoop.2.2.2.1 hGate hRef hDecl hRootD
        hQi hTl hSnd0 hCmp0 hRun (fun okVal hNE => hTcTriad budSubC budC okVal hwfC htrC hmE hNE)
        (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => hChkTr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))
  | thmDecl tv =>
    subst hD
    exact sp_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj3
      (sp_addDecl_thm deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 hΨtcM hΨ1bLe hPresL2
        hMonoL2 hB hOpsAl hΨAd hHkMv hHkM hSafeChk hSafeES hSafeIP hSafeDE htrC hmE hUses
        hLoop.2.2.1 hLoop.2.2.2.1 hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hRun
        (fun okVal hNE => hTcTriad budSubC budC okVal hwfC htrC hmE hNE)
        (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => hChkTr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))

end

#assert_std3 gfNi_twoZone_to_sfEnvLiveCore
#assert_std3 gfNi_addDecl_quot_sound
#assert_std3 gfNi_addDecl_nonInd_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
