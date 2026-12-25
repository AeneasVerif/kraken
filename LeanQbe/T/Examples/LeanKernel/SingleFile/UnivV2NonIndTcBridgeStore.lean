/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Non-Inductive 4-Adapter Bridge — Shared `storeConst` & `ax`/`defn`/`thm` Soundness Walker
(`SingleFile/UnivV2NonIndTcBridgeStore`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2NonInd_storeConst0_walk_wf`:**
   walks `sfEnvStoreConst0Spec` directly from `sfOpsDenEnvFramedWf ... false` (arbitrary `hooks`,
   ZERO `LkMpzAllocClosedOn`!), delivering `lkenv.addConst ci = some lkenv'` and
   `sfOpsDenEnvFramedWf ... false m' envPtr lkenv'`.
2. **`v2NonInd_addConst_cic_step`:**
   discharges `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `env.LE env'`,
   `LkEnvContainsDecl`, `VEnvContainsDecl`, and `SfLiveEnvCore` for a verified `axInfo`,
   `defnInfo`, or `thmInfo` constant addition step.
3. **`v2NonInd_addDecl_axDefnThm_sound_declContains`:**
   unified `axDecl` / `defnDecl` / `thmDecl` `lk_env_add_decl` soundness + declaration containment
   walker over `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks` for ARBITRARY `hooks` (`0#64` Plain
   and `blk + 400#64 ≠ 0#64` Live Mode-V), consuming a pre-verified
   `hSoundDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec ...) ...` directly (ZERO `v2NonIndTcBridge`,
   ZERO `hDet`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveWp5 Env.DeclCicBridge
open Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkQuotErrOfEnvRc)
open TypeChecker.Spec TypeChecker.EngineProofs
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 Wp FullWpCanon FullWpL1Env FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclCoreWpMut UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaSnapWpBase UnivArenaSnapWpCleanCore UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll
  v2ObsEnvConj)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepGates UnivV2CapstoneSoundStepTop
open UnivV2CapstoneSoundStepCore (sfV2Capstone_preDeclHooks_has_all5
  sfV2Capstone_keepMetaOnFrame_ctxSt sfV2Capstone_ax_policy_of_gate_and_type)
open UnivV2SoundStepLeafCloseAddDeclBase
  (ad_qCps_to_spec ad_spec_to_qCps ad_expVoid_to_spec ad_spec_to_expVoid ad_checkCval_to_local
   ad_reach_child ad_liftCtor ad_ctor_tag_det ad_scalar0_det ad_addDeclCastB_defn8
   v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundDeclContains
  (LkEnvContainsDecl VEnvContainsDecl lkEnvContainsDecl_to_vEnv
   lkEnvContainsDecl_ax_of_addConst lkEnvContainsDecl_defn_of_addConst
   lkEnvContainsDecl_thm_of_addConst)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfL1WpEnv sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2NonIndTcBridgeStore leaked arch imports: {arch.toList}"

private theorem st_preDeclHooks_has_addDecl_ext (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec
        lkEnvAddQuotSafeSpec) := by
  have hPostSplit : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  have hNotInTail : "lk_env_add_decl" ∉
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name := fun hm => by
    have ht := List.contains_iff_mem.mpr hm
    rw [show ((lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
      lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name).contains "lk_env_add_decl" = false
      by t_kernel_rfl] at ht
    cases ht
  rw [hPostSplit, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem hNotInTail]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _
    (UnivV2DriverBodyCloseChain.v2AdPost_has_env_add_decl_ext ro Ψ hxb hL1 xs m Q X h)

public section

/-- **Direct `sfEnvStoreConst0Spec` Walker on `sfOpsDenEnvFramedWf ... false` (ZERO
`LkMpzAllocClosedOn`!):**
executes `lk_env_add_const` + `lk_env_update_clean_single` directly from `sfOpsDenEnvFramedWf ...
false` (no `SfZoneCore` / `mpzWf` needed!), yielding `lkenv.addConst ci = some lkenv'` and
`sfOpsDenEnvFramedWf ... false m' envPtr lkenv'`. -/
theorem v2NonInd_storeConst0_walk_wf
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {ci : LkConstInfo}
    {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hCi0 : LiveCInfoIn H0 declPtr ci) (hRootDecl : Roots declPtr)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) false m envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ lkenv' m',
      sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' →
      lkenv.addConst ci = some lkenv' → Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (hSpec : sfEnvStoreConst0Spec (rt, pool, envPtr, declPtr, 1#32, ()) m Q1
      (fun _ _ _ _ => False)) :
    sfEnvStoreConstLocalSpec (rt, pool, envPtr, declPtr, 1#32, ()) m Q2
      (fun _ _ _ _ => False) := by
  have hAddF := @sfOpsDen_addConstFaithful rt pool envPtr declPtr opsPtr addrs H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) Spec.VEnv.empty lkenv lkenv [] ci hKmF hCi0 hRootDecl
  have hUpdF := @sfOpsDen_cleanUpdFaithful sfRealC0AddDeclCoreExtEnvGen
    (fun _ => fun _ _ _ _ _ _ _ => False) RoState.empty rt pool envPtr declPtr opsPtr addrs H0
    Roots ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) Spec.VEnv.empty lkenv []
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF ⟨ci, hCi0⟩ hRootDecl
  dsimp only [sfEnvStoreConst0Spec, sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec, lkCps] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨hrt, henv, hup, hIns⟩
  have hRehM : SpecMono lkEnvRehashSpec := by
    rintro ⟨mh, env, nc, ⟨⟩⟩ mx Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
    refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
    by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
        0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
    · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
    · rw [ite_eq_right hbad] at hbr ⊢
      rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
      exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
        fun m1 hoom hm1 => hi _ _ (hOom m1 hoom hm1),
        fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
          hi _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩
  have hInsToLoc : ∀ {Q' : Post [i32]},
      lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m Q' (fun _ _ _ _ => False) →
      lkSfEnvInsertCoreLocalSpec (rt, pool, envPtr, declPtr, 0#32, ()) m Q'
        (fun _ _ _ _ => False) := by
    intro Q' h
    have hWrap : ∀ (e c n h0 : BitVec 64) es cap len tm qi tl ver up ug sl R mx P,
        lkEnvInsertSlotWrap e c n h0 0#32 es cap len tm qi tl ver up ug sl R mx P →
        lkSfEnvInsertSlotWrap e c n h0 0#32 mx P := by
      intro e c n h0 es cap len tm qi tl ver up ug sl R mx P hw
      dsimp only [lkEnvInsertSlotWrap, lkSfEnvInsertSlotWrap] at hw ⊢
      rw [ite_eq_left rfl] at hw ⊢; exact ⟨es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hw⟩
    have hAfter : ∀ (r e c n h0 : BitVec 64) es cap len tm qi tl ver ug sl R mx P,
        lkEnvInsertAfterLocalSpec r e c n h0 0#32 es cap len tm qi tl ver 0#64 ug sl R mx P →
        lkSfEnvInsertAfterLocalSpec r e c n h0 0#32 cap len tm mx P := by
      intro r e c n h0 es cap len tm qi tl ver ug sl R mx P ha
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec,
        lkSfEnvInsertAfterLocalSpec] at ha ⊢
      rw [ite_eq_right (fun hx => hx.2 rfl)] at ha
      by_cases hc : cap = 0#64
      · rw [ite_eq_left hc] at ha ⊢
        refine lkCps_mono hRehM ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
        rw [ite_eq_right ho] at h2 ⊢
        rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
      · rw [ite_eq_right hc] at ha ⊢
        by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
        · rw [ite_eq_left hg] at ha ⊢
          refine lkCps_mono hRehM ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
          dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
          rw [ite_eq_right ho] at h2 ⊢
          rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
          exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
        · rw [ite_eq_right hg] at ha ⊢; exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
    dsimp only [lkEnvInsertCoreSpec, lkSfEnvInsertCoreLocalSpec] at h ⊢
    by_cases hci : declPtr = 0#64 ∨ isTaggedScalar declPtr = true
    · rw [ite_eq_left hci] at h; rw [ite_eq_left (Or.inr (Or.inr hci))]; exact h
    rw [ite_eq_right hci] at h
    rw [ite_eq_right (by rintro (rfl | rfl | hc); exact hrt rfl; exact henv rfl; exact hci hc)]
    have hns : ¬ isTaggedScalar declPtr = true := fun hs => hci (Or.inr hs)
    dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoKindSpec, lkObjTagSpec] at h ⊢
    rw [ite_eq_right hns] at h ⊢
    rcases h with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
    · rw [ite_eq_left hk7] at hbr0 ⊢; exact hbr0
    rw [ite_eq_right hk7] at hbr0 ⊢
    dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoCValFieldSpec] at hbr0 ⊢
    rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
    refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
    by_cases hnm : nm = 0#64; · rw [ite_eq_left hnm] at hbr1 ⊢; exact hbr1
    rw [ite_eq_right hnm] at hbr1 ⊢
    rcases hbr1 with ⟨qnm, es, cap, len, tm, qi, tl, ver, upEnv, upGen, slots, R, hUpNm, hmEnv, hBr⟩
    obtain ⟨R0, hm0⟩ := hup
    have hUpEq : upEnv = 0#64 := Option.some.inj
      ((loadVal_cell64 (by unfold lkEnvFullMem at hmEnv; fperm hmEnv :
          (cell64 (envPtr + 48#64) upEnv ⋆ _) m)).symm.trans (loadVal_cell64 hm0))
    subst hUpEq
    refine ⟨qnm, hUpNm, es, cap, len, tm, qi, tl, ver, 0#64, upGen, slots, R, ?_, ?_⟩
    · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
      · rw [ite_eq_left hc] at hmEnv ⊢; exact hmEnv
      · rw [ite_eq_right hc] at hmEnv ⊢; fperm hmEnv
    · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
      · rw [ite_eq_left hc] at hBr ⊢
        rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
        refine ⟨kns, hpow, hlt, hsl, hms, ?_⟩
        cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
            (qnm.hash &&& (cap - 1#64)) cap.toNat with
        | some j => rw [hfs] at hpr; exact hpr
        | none => rw [hfs] at hpr; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr
      · rw [ite_eq_right hc] at hBr ⊢; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBr
  have hAdd := hAddF hEnv hFresh hIns
  have hLoc := hInsToLoc hAdd
  refine sfEnvAddConstLocalSpec_mono _ m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hLoc
    fun ⟨rc, ⟨⟩⟩ m2 ⟨hq, hres⟩ => ?_
  dsimp only at hq ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hq ⊢
    exact hErr (lkQuotErrOfEnvRc rc) m2 (lkQuotErrOfEnvRc_ne_zero hrc) hq
  · have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hq ⊢
    obtain ⟨lkenv', hDen', hAddLk⟩ := hres rfl
    have hEnter : cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnvGen
        (fun _ => fun _ _ _ _ _ _ _ => False) RoState.empty) "lk_env_update_clean_single" t4 [i32]
        (rt, pool, envPtr, declPtr, ()) m2 (fun _ m3 => Q1 (true, 0#32, ()) m3)
        (fun _ _ _ _ => False) :=
      lkFullLayer3Base_enter_extern
        (notin_lkAddDeclIndFullFns_of_any_false "lk_env_update_clean_single" (by t_kernel_rfl))
        (Or.inr ⟨by decide, Or.inl ⟨⟨rfl, rfl, rfl⟩, hq⟩⟩)
    obtain ⟨Q', hEu, hQ'⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hUpdF hDen' hEnter)
    have hU2 : sfEnvUpdateCleanSingleGenSpec (rt, pool, envPtr, declPtr, ()) m2
        (fun _ m3 => Q1 (true, 0#32, ()) m3 ∧
          sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
            (SfScratchOwned (sfScratchOwn rt) kept) false m3 envPtr lkenv')
        (fun _ _ _ _ => False) := by
      rcases hEu with ⟨hne, _⟩ | ⟨_, hs⟩
      · exact absurd hne.1 (by decide)
      · rcases hs with ⟨_, hs1⟩ | ⟨hne, _⟩
        · exact sfEnvUpdateCleanSingleGenSpec_mono _ _ _ _ (fun _ _ _ _ => False) _ hs1 hQ'
        · exact absurd ⟨rfl, rfl, rfl⟩ hne
    exact sfEnvUpdateCleanSingleGenSpec_mono _ _ _ _ (fun _ _ _ _ => False) _ hU2
      fun _ m3 ⟨hq2, hDen3⟩ => hOk lkenv' m3 hDen3 hAddLk hq2

/-- **Unified `axDecl` / `defnDecl` / `thmDecl` `lk_env_add_decl` Soundness & Decl-Containment
Closure (`v2NonInd_addDecl_axDefnThm_sound_declContains`, ARBITRARY `hooks`, ZERO
`v2NonIndTcBridge`!):**
consumes the pre-verified `lkLeanAddDeclSpec` carrying CIC soundness directly in `Q_decl` and
fuses it with `Q3` via `v2PreDeclHooks_conj`! -/
theorem v2NonInd_addDecl_axDefnThm_sound_declContains
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks declPtr ctxRaw opsRaw : BitVec 64}
    {env : Spec.VEnv} {H2 : LkHeapMap} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (hSoundDecl :
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ_ad (fun _ _ _ _ => False)
        (sfLeanAddAxiomGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddDefnGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddThmGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkEnvContainsDecl lkenv' decl ∧
              VEnvContainsDecl env' decl ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
        (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ_ad hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hQ3Wp := st_preDeclHooks_has_addDecl_ext ro Ψ_ad hxb hL1
    (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 Q3 (fun _ _ _ _ => False) hPre3
  have hSoundWp := v2PreDeclHooks_has_addDecl_real ro Ψ_ad hxb hΨm hL1
    (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) hSoundDecl
  exact hConjDH hQ3Wp hSoundWp

/-- **Post-`storeConst` Pure CIC Soundness & Decl-Containment Step for `axDecl`, `defnDecl`,
`thmDecl` (`v2NonInd_addConst_cic_step`):**
shared pure CIC promotion from `lkenv.addConst ci = some lkenv'` + `sfOpsDenEnvFramedWf` to
`WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE ∧ LkEnvContainsDecl ∧ VEnvContainsDecl ∧
LkHeapLeOn ∧ SfScratchOwned ∧ SfLiveEnvCore`! -/
theorem v2NonInd_addConst_cic_step
    {rt envPtr stRaw hooks ctxRaw opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {ed : LkDecodeEnvData}
    {decl : LkDecl} {ci : LkConstInfo} {okVal : List Nat → Prop}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop} {m4 : Mem 64}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hAdd : lkenv.addConst ci = some lkenv')
    (hDen' : sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame) (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)])
      false m4 envPtr lkenv')
    (hKind :
      (∃ av ty' u, decl = .axDecl av ∧ ci = .axInfo av ∧
        av.toConstantVal.levelParams.Nodup ∧
        okVal (List.replicate av.toConstantVal.levelParams.length 0) ∧
        TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc av.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] ty' (.sort u)) ∨
      (∃ dv ty' val', decl = .defnDecl dv ∧ ci = .defnInfo dv ∧
        dv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        ty'.WF dv.toConstantVal.levelParams.length 0 ∧
        val'.WF dv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc dv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty')) ∨
      (∃ tv ty' val', decl = .thmDecl tv ∧ ci = .thmInfo tv ∧
        tv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        ty'.WF tv.toConstantVal.levelParams.length 0 ∧
        val'.WF tv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc tv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty'))) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv'' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv'' ∧
      EnvFreshAligned lkenv'' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenv'' decl ∧
      VEnvContainsDecl env' decl ∧
      LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
      SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
      (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv'' ⋆
        region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4 := by
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨H4, _, F4, hLe24, hOwn4, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  rcases hKind with ⟨av, ty', u, rfl, rfl, hnd, hOk0Ax, htrTy, hTyUses, hHasTy⟩ |
    ⟨dv, ty', val', rfl, rfl, hnd, htrTy, htrVal, hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩ |
    ⟨tv, ty', val', rfl, rfl, hnd, htrTy, htrVal, hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩
  · have hTy0 : HasTypeCastB (fun k => k ≤ 8) bud env oc av.toConstantVal.levelParams.length
        (fun _ => 0) [] ty' (.sort u) := by
      have h := (hHasTy (List.replicate av.toConstantVal.levelParams.length 0) (by simp) hOk0Ax).2
      have hEqFn : (fun i => (List.replicate av.toConstantVal.levelParams.length 0).getD i 0) =
          fun _ => 0 := by funext i; simp [List.getD, List.getElem?_replicate]; split <;> rfl
      rwa [hEqFn] at h
    have hPolAx : Std3DeclPolicy env lkenv (.axDecl av) :=
      sfV2Capstone_ax_policy_of_gate_and_type htr hGate hRef htrTy hTy0
    have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
    have hSafe3 := hPolAx.2 ty' htrTy
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        (budAx8 budSub (lkNameToVName av.toConstantVal.name))
        (budAx8 bud (lkNameToVName av.toConstantVal.name))
        (env.addConstRaw (lkNameToVName av.toConstantVal.name)
          ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axPropext hFreshV
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axQuotSound hFreshV
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axClassicalChoice hFreshV
          (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_ax_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, F4, hwf', htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hLe24, hOwn4, hCore4⟩
  · have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
    have hstepCast := ad_addDeclCastB_defn8 (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (nm := lkNameToVName dv.toConstantVal.name) (uv := dv.toConstantVal.levelParams.length)
      (ty' := ty') (val' := val') (okVal := okVal) hSubLE hFreshV (hpol.2 ty' val')
      hTyWf hValWf hTyUses hValUses hHasVal
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
    have hContLk := lkEnvContainsDecl_defn_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, F4, hwf', htr', envFreshAligned_addDefn hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hLe24, hOwn4, hCore4⟩
  · have hpol : Std3DeclPolicy env lkenv (.thmDecl tv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
        (budThm8 budSub nm okVal) (budThm8 bud nm okVal) (env.addConstRaw nm ⟨uv, ty'⟩) :=
      .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
        (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hlen hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hHasVal us hlen hok)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, F4, hwf', htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hLe24, hOwn4, hCore4⟩

end

#assert_std3 v2NonInd_storeConst0_walk_wf
#assert_std3 v2NonInd_addDecl_axDefnThm_sound_declContains
#assert_std3 v2NonInd_addConst_cic_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
