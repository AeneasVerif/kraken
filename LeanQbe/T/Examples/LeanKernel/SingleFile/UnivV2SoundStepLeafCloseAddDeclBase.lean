/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotInstall
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
meta import Lean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2

/-!
# V2 Sound Step Leaf Close — Compiled `lk_env_add_decl` (`hAdSound`) Discharge
(`SingleFile/UnivV2SoundStepLeafCloseAddDecl`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Direct Real-Compiled `lkAddDecl_fns` Soundness Dispatch (`v2PreDeclHooks_has_addDecl_real`):**
   lifts `lean__add_axiom`, `lean__add_defn`, `lean__add_thm`, `lk_env_add_quot`,
   `lean__add_decl_tc_add_inductive`, and `lk_env_add_decl` directly inside
   `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` for ANY exit-free `Γ0` extending
   `sfCanonΓL1 lkSfRtLiveMod RoState.empty` (ZERO `CodeSpec.Conforms`, ZERO `lkAddDeclIndFullEnv`,
   ZERO `ExtraLivePinSafe`!).
2. **All 4 Non-Inductive Decl Kinds (`axDecl`, `defnDecl`, `thmDecl`, `quotDecl`) — ZERO `h438`,
   ZERO `hNonHook`, ZERO `hRef` (`sfV2Leaf_addDecl_nonInd_sound` &
   `sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound`):**
   - Discharges `.axDecl` by calling `sfV2Capstone_ax_policy_of_gate_and_type` RIGHT AFTER
     `sfLeanCheckConstantValRealSpec_castB_sound_zone` yields `HasTypeCastB ... (fun _ => 0)`
     (**eliminating `h438` completely!**).
   - Discharges `.defnDecl`, `.thmDecl`, and `.quotDecl` via
     `lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook`,
     `sfLeanCheckConstantValRealSpec_castB_sound_zone`,
     `sfLeanCheckValHasTypeRealSpec_castB_sound_zone`, `sfEnvStoreConst0_walk_zone`, and
     `sfEnvAddQuot0_castB_sound_zone`.
   - Wires BOTH Plain (`hooks = 0#64`) AND Mode-V (`hooks = blk + 400#64`, MR 163/173 dynamic
     12-pin `mv_kissat_cic`, `workCap = 8192`, `stubRet = 20` via
     `sfV2Capstone_mv_dyn12pin_tcSoundOpsBCast`)!
3. **`.inductDecl` Discharge (`sfV2Leaf_addDecl_ind_sound`):**
   - Walks compiled `lk_env_add_decl` -> `lean__add_decl` -> `lean__add_decl_tc_add_inductive`
     -> `Ψ pAI` (`lk_sf_v2_ad_add_inductive`), plugging MR 187's
     `v2Obs_ad_add_inductive_extract_compiled_discharged` + `sfV2Capstone_indExtract_to_wfStd3`!
4. **Unified `hAdSound` Closure (`sfV2Leaf_hAdSound_discharged`):**
   combines ALL 5 supported declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, `quotDecl`,
   `inductDecl`) into the EXACT `hAdSound` signature of
   `UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Environment Env.Quot Env.ProofsEnv Env.ProofsEnvMut
open Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpVoidCps_mono lkQuotErrOfEnvRc
  lkEnvEraseSpec_mono)
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinWpCore NativeBinWp
  NativeBinMulti
open FullWpCanon FullWpBadHdr FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclCoreWp UnivAddDeclCoreWpEnv UnivAddDeclCoreWpQuotCheck
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcCicRuntimeWpBase UnivTcEnvBridgeBase UnivTcCicEnvWpBase
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg sfRcReach)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3
open UnivTcFullCicCastEnv UnivTcStrictBridgeBase UnivModeVAccelStrictBase
open UnivSingleFileDeclLoop
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpExpr UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk UnivArenaSnapWpZoneQuotInstall
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2AccelSoundBase UnivV2AccelSoundL2Lift UnivV2AccelSoundTop
open UnivV2PinRoDecode UnivV2PinRoDecodeTop UnivV2PinDynSem UnivV2PinDynKissat UnivV2PinFullLink
open UnivGEnvIndBase
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3Main UnivV2IndObsStage4
open UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates
open UnivV2CapstoneSoundStepInd UnivV2CapstoneSoundStepCore UnivV2CapstoneSoundStepTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SoundStepLeafCloseAddDeclBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfCanonΓL1 sfDecRealSpec

/-! ## 0. Private Real-C0 `lkAddDecl_fns` Step Helpers (Zero `CodeSpec.Conforms`!) -/

public theorem ad_qCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {Q : Post b} (h : lkCps S xs Q m) : S xs m Q (fun _ _ _ _ => False) := h
public theorem ad_spec_to_qCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {Q : Post b} (h : S xs m Q (fun _ _ _ _ => False)) : lkCps S xs Q m := h
public theorem ad_expVoid_to_spec {a : List Ty} {S : Spec a [.bool, i32]} {xs : Tup Val a}
    {m : Mem 64} {errQ : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop}
    (h : lkExpVoidCps S xs errQ k m) :
    S xs m (fun (ok, err, ()) m' => if ok = false then errQ err m' else k m')
      (fun _ _ _ _ => False) := h
public theorem ad_spec_to_expVoid {a : List Ty} {S : Spec a [.bool, i32]} {xs : Tup Val a}
    {m : Mem 64} {errQ : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then errQ err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs errQ k m := h

private theorem ad_guard4_split {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G) (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  have hnot : ¬ (rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true) := by
    rintro (rfl | rfl | rfl | hs') <;>
      first | exact hr rfl | exact he rfl | exact hd rfl | exact hs hs'
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rwa [ite_eq_right hnot] at h)

local macro "ad_guard4" h:ident : tactic =>
  `(tactic|
    (refine ad_guard4_split $h (fun hr hp => by subst hr; sym => fsteps)
       (fun h1 he hp => by subst he; sym => fsteps)
       (fun h1 h2 hd hp => by subst hd; sym => fsteps)
       (fun h1 h2 h3 hand hp => by sym => fsteps) ?_;
     clear $h; intro h1 h2 h3 h4 $h:ident))

local macro "ad_rstep" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro _ _ $h))

local macro "ad_rbind" hFn:ident hM:term:max h:ident x:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨$x, ⟨⟩⟩ _ $h))

local macro "ad_try_void" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

local macro "ad_try_val" hFn:ident hM:term:max h:ident x:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $x, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

local macro "ad_try_bool" hFn:ident hM:term:max h:ident x:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $x, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

private theorem ad_objTag_mono : SpecMono lkObjTagSpec :=
  fun _ _ _ _ _ _ h hi => lkCinfoKindSpec_mono h hi

private theorem ad_fieldGet_mono (i : Nat) : SpecMono (lkFieldGetSpec i) := by
  rintro ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩
private theorem ad_ctorGet_mono : SpecMono lkCtorGetSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩
private theorem ad_u8Get_mono (off : Nat) : SpecMono (lkScalarU8GetSpec off) := by
  rintro ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi; exact ⟨v, R, hm, hi _ _ hq⟩
private theorem ad_okRc_mono : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, rc, ⟨⟩⟩ _ _ _ _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hrc] at h ⊢; exact hi _ _ h
private theorem ad_dup_mono : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨_, lps, ⟨⟩⟩ _ _ _ _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : lps = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨ns, hns, hq⟩; exact ⟨ns, hns, hi _ _ hq⟩
private theorem ad_noMv_mono : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ _ _ _ _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, R, hm, hb⟩; refine ⟨hdr, R, hm, ?_⟩
    by_cases h2 : BitVec.setWidth 32 hdr.tag = 2#32
    · rw [ite_eq_left h2] at hb ⊢; exact hi _ _ hb
    · rw [ite_eq_right h2] at hb ⊢
      by_cases hlt : (11#32 : BitVec 32).ult (BitVec.setWidth 32 hdr.tag) = true
      · rw [ite_eq_left hlt] at hb ⊢; exact hi _ _ hb
      · rw [ite_eq_right hlt] at hb ⊢
        by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
        · rw [ite_eq_left hcs] at hb ⊢; exact hi _ _ hb
        · rw [ite_eq_right hcs] at hb ⊢
          rcases hb with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩
private theorem ad_noLb_mono : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ _ _ _ _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, R, hm, hb⟩; refine ⟨hdr, R, hm, ?_⟩
    by_cases hbad : BitVec.setWidth 32 hdr.tag = 0#32 ∨
        (11#32 : BitVec 32).ult (BitVec.setWidth 32 hdr.tag) = true
    · rw [ite_eq_left hbad] at hb ⊢; exact hi _ _ hb
    · rw [ite_eq_right hbad] at hb ⊢
      by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hcs] at hb ⊢; exact hi _ _ hb
      · rw [ite_eq_right hcs] at hb ⊢
        rcases hb with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩
private theorem ad_tcIsProp_mono {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (Env.AddDeclProofs.lkTcIsPropSpec Ψ) := by
  rintro ⟨_, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨f, c, oe, R, hm, hk⟩ hi
  refine ⟨f, c, oe, R, hm, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) fun r m1 ⟨e, R2, hm2, hb⟩ =>
    ⟨e, R2, hm2, ?_⟩⟩
  by_cases he : e ≠ 0#32
  · rw [ite_eq_left he] at hb ⊢; exact hi _ _ hb
  · rw [ite_eq_right he] at hb ⊢; exact hi _ _ hb
private theorem ad_tcIsDefEq_mono {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ) := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨f, c, oe, R, hm, hk⟩ hi
  refine ⟨f, c, oe, R, hm, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) fun r m1 ⟨e, R2, hm2, hb⟩ =>
    ⟨e, R2, hm2, ?_⟩⟩
  by_cases he : e ≠ 0#32
  · rw [ite_eq_left he] at hb ⊢; exact hi _ _ hb
  · rw [ite_eq_right he] at hb ⊢; exact hi _ _ hb

private theorem ad_tc_check_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) :
    ∀ xs m Q X, sfTcExprCallRealSpec Ψ 0#64 13#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]; rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rcases h with ⟨chkFn, tcCtx, oldE, R1, hm1, hk1⟩; rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
  rename_i mw hmw
  refine wpRoInd_callInd (hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE chkFn; rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem ad_tc_ensure_sort_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) :
    ∀ xs m Q X, sfTcExprCallRealSpec Ψ 8#64 7#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]; rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  rcases h with ⟨esFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw; refine wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE esFn; rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem ad_check_cval_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" sfCheckNameLocalSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralGenSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (sfTcExprCallRealSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (sfTcExprCallRealSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body
  dsimp only [sfLeanCheckConstantValRealSpec] at h
  ad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  ad_rstep hNm (ad_fieldGet_mono 0) hbr; ad_rstep hLps (ad_fieldGet_mono 1) hbr
  ad_rstep hTy (ad_fieldGet_mono 2) hbr; ad_rstep hChkNm sfCheckNameLocalSpec_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hDup ad_dup_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hStruct sfExprCheckStructuralGenSpec_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hMv ad_noMv_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hLb ad_noLb_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_try_val hChk (sfTcExprCallRealSpec_mono hΨm 0#64 13#32) hbr sortE; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (sfTcExprCallRealSpec_mono hΨm 8#64 7#32) hbr ?_; clear hbr
  rintro ⟨ok2, ens, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  ad_rstep hDec sfDecRealSpec_mono hbr
  exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ _ => by sym => fsteps

private theorem ad_check_val_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hDec : Γ.Has "lk_dec" sfDecRealSpec) (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" sfExprCheckStructuralGenSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (sfTcExprCallRealSpec Ψ 0#64 13#32))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ)) :
    ∀ xs m Q X, sfLeanCheckValHasTypeRealSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_val_has_type_body; dsimp only [sfLeanCheckValHasTypeRealSpec] at h
  ad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  ad_rstep hStruct sfExprCheckStructuralGenSpec_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hMv ad_noMv_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hLb ad_noLb_mono hbr
  ad_try_void hOk ad_okRc_mono hbr; sym => fsteps; ftactic =>
  ad_rstep hLps (ad_fieldGet_mono 1) hbr; ad_rstep hTy (ad_fieldGet_mono 2) hbr
  ad_try_val hChk (sfTcExprCallRealSpec_mono hΨm 0#64 13#32) hbr valTy; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq (ad_tcIsDefEq_mono hΨm) hbr ?_; clear hbr
  rintro ⟨ok2, deq, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; cases deq
  · sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
        simp only [↓reduceIte] at hq; sym => fsteps
  sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec sfDecRealSpec_mono hbr fun _ _ hq => by
      simp only [Bool.true_eq_false, ↓reduceIte] at hq; sym => fsteps

private theorem ad_add_axiom_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAxU : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hChkCv : Γ.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec)) :
    ∀ xs m Q X,
      sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_axiom.body xs m Q X := by
  dsimp [lean__add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_axiom_body; dsimp only [sfLeanAddAxiomGenRealSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  ad_rbind hKind ad_objTag_mono h k
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk0 : k = 0#32 := Classical.not_not.mp hk; subst hk0
  sym => fsteps; ftactic =>
  ad_rstep hVal (ad_fieldGet_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    ad_rstep hGet ad_ctorGet_mono h; sym => fsteps; ftactic =>
    ad_rbind hAxU (ad_u8Get_mono 8) h iu
    by_cases hiu : iu ≠ 0#32
    · rw [ite_eq_left hiu] at h; sym => fsteps; ftactic =>
      ad_try_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
    rw [ite_eq_right hiu] at h; have hiu0 : iu = 0#32 := Classical.not_not.mp hiu; subst hiu0
    sym => fsteps; ftactic =>
    ad_try_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
    sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
  subst hchk0; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

private theorem ad_add_defn_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hChkCv : Γ.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec))
    (hChkVal : Γ.Has "lean__check_val_has_type" (sfLeanCheckValHasTypeRealSpec Ψ)) :
    ∀ xs m Q X,
      sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_defn.body xs m Q X := by
  dsimp [lean__add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_defn_body; dsimp only [sfLeanAddDefnGenRealSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  ad_rbind hKind ad_objTag_mono h k
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk1 : k = 1#32 := Classical.not_not.mp hk; subst hk1
  sym => fsteps; ftactic =>
  ad_rstep hVal (ad_fieldGet_mono 0) h; ad_rstep hGet ad_ctorGet_mono h
  ad_rstep hDefV (ad_fieldGet_mono 1) h; ad_rbind hSaf (ad_u8Get_mono 32) h safety
  by_cases hs0 : safety = 0#32
  · rw [ite_eq_left hs0] at h; subst hs0
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      ad_try_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
      sym => fsteps; ftactic =>
      ad_try_void hStore sfEnvStoreConstLocalSpec_mono h; rw [ite_eq_left hchk] at h
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hChkVal (sfLeanCheckValHasTypeRealSpec_mono hΨm) h ?_; clear h
      rintro ⟨ok, e, ⟨⟩⟩ _ h; cases ok
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          ad_rstep hCvNm (ad_fieldGet_mono 0) h
          exact wpRoInd_call_m hErase lkEnvEraseSpec_mono h fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps
    rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
    sym => fsteps; ftactic =>
    ad_try_void hStore sfEnvStoreConstLocalSpec_mono h
    simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
  rw [ite_eq_right hs0] at h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    ad_try_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) h
    sym => fsteps; ftactic =>
    ad_try_void hChkVal (sfLeanCheckValHasTypeRealSpec_mono hΨm) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

private theorem ad_add_thm_real_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" sfEnvStoreConstLocalSpec)
    (hIsProp : Γ.Has "lean__add_decl_tc_is_prop" (Env.AddDeclProofs.lkTcIsPropSpec Ψ))
    (hChkCv : Γ.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec))
    (hChkVal : Γ.Has "lean__check_val_has_type" (sfLeanCheckValHasTypeRealSpec Ψ)) :
    ∀ xs m Q X,
      sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_thm.body xs m Q X := by
  dsimp [lean__add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_thm_body; dsimp only [sfLeanAddThmGenRealSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  ad_rbind hKind ad_objTag_mono h k
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk; subst hk2
  sym => fsteps; ftactic =>
  ad_rstep hVal (ad_fieldGet_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h
    by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
    rw [ite_eq_right ho] at h; rcases h with ⟨ipFn, R0, hm0, hbr⟩
    by_cases hip : ipFn = 0#64; · rw [ite_eq_left hip] at hbr; subst hip; sym => fsteps
    rw [ite_eq_right hip] at hbr; sym => fsteps; ftactic =>
    clear R0 hm0
    ad_rstep hGet ad_ctorGet_mono hbr; ad_rstep hCvTy (ad_fieldGet_mono 2) hbr
    ad_rstep hThmV (ad_fieldGet_mono 1) hbr
    ad_try_void hChkCv (sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono) hbr
    sym => fsteps; ftactic =>
    ad_try_bool hIsProp (ad_tcIsProp_mono hΨm) hbr isP
    cases isP
    · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    ad_try_void hChkVal (sfLeanCheckValHasTypeRealSpec_mono hΨm) hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono hbr fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hStore sfEnvStoreConstLocalSpec_mono h fun _ _ hq => hq

private def adPostDHNames : List Sym := by_elab
  let fns := Env.AddDecl.lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    lkSfV2NbRoAccessor_fns ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]
  return Lean.toExpr (fns.map Fn.name)

private theorem ad_postDHNames_eq : lkSfV2AdPostPreDeclHooks.map Fn.name = adPostDHNames := by
  t_kernel_rfl

private def adPostTailNames : List Sym := by_elab
  let fns := lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
    lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]
  return Lean.toExpr (fns.map Fn.name)

private theorem ad_postTailNames_eq :
    (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
     lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name = adPostTailNames := by
  t_kernel_rfl

private theorem ad_not_in_postTail {g : Sym} (hc : adPostTailNames.contains g = false) :
    g ∉ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
      lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name := fun hm => by
  rw [ad_postTailNames_eq] at hm
  have ht := List.contains_iff_mem.mpr hm; rw [ht] at hc; cases hc

private theorem ad_not_in_postDH {g : Sym} (hc : adPostDHNames.contains g = false) :
    g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name := fun hm => by
  rw [ad_postDHNames_eq] at hm
  have ht := List.contains_iff_mem.mpr hm; rw [ht] at hc; cases hc

private theorem ad_preDH_split_addDecl :
    lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
  dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]

private theorem ad_extend_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs)⟩

private theorem ad_fold_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : EnvXFree Γ) (h : Γ.Has g S)
    (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnin]
  exact hxf g as rs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private theorem ad_extend_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : EnvXFree Γ) (h : Γ.Has g S)
    (hne : g ≠ f.name) : (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact hxf g as rs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private theorem ad_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {f : Fn}
    {S : Spec f.as f.rs} (hwp : ∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False) :=
  fun xs m Q hs => wpRoInd_conseq
    ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
     fun _ _ h => by simp [RoState.empty] at h⟩
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ h => h) (fun _ _ _ _ h => h)
    _ m ((wp_iff_wpRoInd_empty _ m).mp (hwp xs m Q (fun _ _ _ _ => False) hs))

private theorem ad_specMono_xFree {as rs : List Ty} {S : Spec as rs} (hM : SpecMono S) :
    S.XFree := fun _ _ _ _ _ hs => hM _ _ _ _ _ _ hs fun _ _ hr => hr

private theorem ad_addAxiomReal_mono {Ψ : CodeSpecEnv} {S_chkNm : Spec [i64, i64, i64] [i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hΨm : CodeSpecMono Ψ) (hNmM : SpecMono S_chkNm) (hStM : SpecMono S_store) :
    SpecMono (sfLeanAddAxiomGenRealSpec Ψ S_chkNm S_store) := by
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfLeanAddAxiomGenRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine lkCps_mono ad_objTag_mono h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (ad_fieldGet_mono 0) h1 fun ⟨v, ⟨⟩⟩ m2 h2 => ?_
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h2 ⊢
    refine lkCps_mono ad_ctorGet_mono h2 fun ⟨cv, ⟨⟩⟩ m3 h3 =>
      lkCps_mono (ad_u8Get_mono 8) h3 fun ⟨iu, ⟨⟩⟩ m4 h4 =>
        lkExpVoidCps_mono (sfLeanCheckConstantValRealSpec_mono hΨm hNmM) h4
          (fun _ _ he => hi _ _ he) (fun _ hs => lkCps_mono hStM hs fun _ _ hr => hi _ _ hr)
  · rw [ite_eq_right hchk] at h2 ⊢; exact lkCps_mono hStM h2 fun _ _ hr => hi _ _ hr

private theorem ad_addDefnReal_mono {Ψ : CodeSpecEnv} {S_chkNm : Spec [i64, i64, i64] [i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hΨm : CodeSpecMono Ψ) (hNmM : SpecMono S_chkNm) (hStM : SpecMono S_store) :
    SpecMono (sfLeanAddDefnGenRealSpec Ψ S_chkNm S_store) := by
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfLeanAddDefnGenRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine lkCps_mono ad_objTag_mono h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (ad_fieldGet_mono 0) h1 fun ⟨v, ⟨⟩⟩ _ h2 =>
    lkCps_mono ad_ctorGet_mono h2 fun ⟨cv, ⟨⟩⟩ _ h3 =>
    lkCps_mono (ad_fieldGet_mono 1) h3 fun ⟨val, ⟨⟩⟩ _ h4 =>
    lkCps_mono (ad_u8Get_mono 32) h4 fun ⟨saf, ⟨⟩⟩ m2 h5 => ?_
  by_cases hs0 : saf = 0#32
  · rw [ite_eq_left hs0] at h5 ⊢
    have hPost : ∀ m3,
        lkExpVoidCps S_store (rt, pool, env, decl, check, ()) (fun e m' => Q1 (false, e, ()) m')
          (fun m4 => if check ≠ 0#32 then
            lkExpVoidCps (sfLeanCheckValHasTypeRealSpec Ψ)
              (rt, env, cv, val, 0#32, ops, ())
              (fun e m5 => lkCps (lkFieldGetSpec 0) (cv, ()) (fun (nm, ()) =>
                lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ m6 =>
                  Q1 (false, e, ()) m6)) m5)
              (fun m5 => Q1 (true, 0#32, ()) m5) m4
          else Q1 (true, 0#32, ()) m4) m3 →
        lkExpVoidCps S_store (rt, pool, env, decl, check, ()) (fun e m' => Q2 (false, e, ()) m')
          (fun m4 => if check ≠ 0#32 then
            lkExpVoidCps (sfLeanCheckValHasTypeRealSpec Ψ)
              (rt, env, cv, val, 0#32, ops, ())
              (fun e m5 => lkCps (lkFieldGetSpec 0) (cv, ()) (fun (nm, ()) =>
                lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ m6 =>
                  Q2 (false, e, ()) m6)) m5)
              (fun m5 => Q2 (true, 0#32, ()) m5) m4
          else Q2 (true, 0#32, ()) m4) m3 := fun m3 hp =>
      lkExpVoidCps_mono hStM hp (fun _ _ he => hi _ _ he) fun m4 h4 => by
        by_cases hchk : check ≠ 0#32
        · rw [ite_eq_left hchk] at h4 ⊢
          exact lkExpVoidCps_mono (sfLeanCheckValHasTypeRealSpec_mono hΨm) h4
            (fun e m5 h5 => lkCps_mono (ad_fieldGet_mono 0) h5 fun _ _ h6 =>
              lkCps_mono lkEnvEraseSpec_mono h6 fun _ _ h7 => hi _ _ h7)
            (fun _ h5 => hi _ _ h5)
        · rw [ite_eq_right hchk] at h4 ⊢; exact hi _ _ h4
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h5 ⊢
      exact lkExpVoidCps_mono (sfLeanCheckConstantValRealSpec_mono hΨm hNmM) h5
        (fun _ _ he => hi _ _ he) hPost
    · rw [ite_eq_right hchk] at h5 ⊢; exact hPost m2 h5
  · rw [ite_eq_right hs0] at h5 ⊢
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h5 ⊢
      exact lkExpVoidCps_mono (sfLeanCheckConstantValRealSpec_mono hΨm hNmM) h5
        (fun _ _ he => hi _ _ he) fun _ h6 =>
        lkExpVoidCps_mono (sfLeanCheckValHasTypeRealSpec_mono hΨm) h6
          (fun _ _ he => hi _ _ he) fun _ h7 => lkCps_mono hStM h7 fun _ _ hr => hi _ _ hr
    · rw [ite_eq_right hchk] at h5 ⊢; exact lkCps_mono hStM h5 fun _ _ hr => hi _ _ hr

private theorem ad_addThmReal_mono {Ψ : CodeSpecEnv} {S_chkNm : Spec [i64, i64, i64] [i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hΨm : CodeSpecMono Ψ) (hNmM : SpecMono S_chkNm) (hStM : SpecMono S_store) :
    SpecMono (sfLeanAddThmGenRealSpec Ψ S_chkNm S_store) := by
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfLeanAddThmGenRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine lkCps_mono ad_objTag_mono h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (ad_fieldGet_mono 0) h1 fun ⟨v, ⟨⟩⟩ m2 h2 => ?_
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h2 ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hops] at h2 ⊢
    rcases h2 with ⟨ipFn, R0, hm0, h3⟩; refine ⟨ipFn, R0, hm0, ?_⟩
    by_cases hip : ipFn = 0#64; · rw [ite_eq_left hip] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hip] at h3 ⊢
    refine lkCps_mono ad_ctorGet_mono h3 fun ⟨cv, ⟨⟩⟩ _ h4 =>
      lkCps_mono (ad_fieldGet_mono 2) h4 fun ⟨ty, ⟨⟩⟩ _ h5 =>
      lkCps_mono (ad_fieldGet_mono 1) h5 fun ⟨val, ⟨⟩⟩ _ h6 =>
      lkExpVoidCps_mono (sfLeanCheckConstantValRealSpec_mono hΨm hNmM) h6
        (fun _ _ he => hi _ _ he) fun _ h7 =>
      lkExpBoolCps_mono (ad_tcIsProp_mono hΨm) h7 (fun _ _ he => hi _ _ he) fun isP _ h8 => ?_
    cases isP
    · simp only [↓reduceIte] at h8 ⊢; exact hi _ _ h8
    · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
      exact lkExpVoidCps_mono (sfLeanCheckValHasTypeRealSpec_mono hΨm) h8
        (fun _ _ he => hi _ _ he) fun _ h9 => lkCps_mono hStM h9 fun _ _ hr => hi _ _ hr
  · rw [ite_eq_right hchk] at h2 ⊢; exact lkCps_mono hStM h2 fun _ _ hr => hi _ _ hr

private theorem ad_leanAddDeclSpec_mono (Ψ : CodeSpecEnv) (hΨm : CodeSpecMono Ψ)
    {S_quot : Spec [i64, i64, i64] [i32]}
    {S_ax S_def S_thm S_op S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    (hQM : SpecMono S_quot) (hAxM : SpecMono S_ax) (hDefM : SpecMono S_def)
    (hThmM : SpecMono S_thm) (hOpM : SpecMono S_op) (hMutM : SpecMono S_mut) :
    SpecMono (lkLeanAddDeclSpec Ψ S_quot S_ax S_def S_thm S_op S_mut) := by
  rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine lkCps_mono ad_objTag_mono h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases h4 : k = 4#32
  · rw [ite_eq_left h4] at h1 ⊢
    by_cases hd9 : decl ≠ 9#64
    · rw [ite_eq_left hd9] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hd9] at h1 ⊢
      exact lkCps_mono hQM h1 fun ⟨rc, ⟨⟩⟩ m2 h2 =>
        lkCps_mono ad_okRc_mono h2 fun _ _ h3 => hi _ _ h3
  rw [ite_eq_right h4] at h1 ⊢
  by_cases hsc : isTaggedScalar decl = true
  · rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hsc] at h1 ⊢
  by_cases h0k : k = 0#32
  · rw [ite_eq_left h0k] at h1 ⊢; exact lkCps_mono hAxM h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right h0k] at h1 ⊢
  by_cases h1k : k = 1#32
  · rw [ite_eq_left h1k] at h1 ⊢; exact lkCps_mono hDefM h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right h1k] at h1 ⊢
  by_cases h2k : k = 2#32
  · rw [ite_eq_left h2k] at h1 ⊢; exact lkCps_mono hThmM h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right h2k] at h1 ⊢
  by_cases h3k : k = 3#32
  · rw [ite_eq_left h3k] at h1 ⊢; exact lkCps_mono hOpM h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right h3k] at h1 ⊢
  by_cases h5k : k = 5#32
  · rw [ite_eq_left h5k] at h1 ⊢; exact lkCps_mono hMutM h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right h5k] at h1 ⊢
  by_cases h6k : k = 6#32
  · rw [ite_eq_left h6k] at h1 ⊢
    dsimp only [lkCps, lkTcAddInductiveSpec] at h1 ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hops] at h1 ⊢; rcases h1 with ⟨pA, RA, hmA, h2⟩; refine ⟨pA, RA, hmA, ?_⟩
    by_cases hp0 : pA = 0#64; · rw [ite_eq_left hp0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hp0] at h2 ⊢; rcases h2 with ⟨ctx, oe, RC, hmC, hkC⟩
    refine ⟨ctx, oe, RC, hmC, fun mw hmw => hΨm _ _ _ _ _ _ _ (hkC mw hmw) fun ⟨rc, ⟨⟩⟩ m2 h3 => ?_⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hrc] at h3 ⊢; rcases h3 with ⟨eb, Re, hme, h4'⟩; refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h4' ⊢; exact hi _ _ h4'
    rw [ite_eq_right heb] at h4' ⊢; exact hi _ _ h4'
  rw [ite_eq_right h6k] at h1 ⊢; exact hi _ _ h1

public section

/-! ## 1. Real-Compiled `lk_env_add_decl` Dispatch in `ΓpreDH` (Zero `CodeSpec.Conforms`!) -/

/-- **Real-Compiled `lk_env_add_decl` Dispatch (`v2PreDeclHooks_has_addDecl_real`):**
for ANY exit-free `Γ0` extending `sfCanonΓL1 lkSfRtLiveMod RoState.empty` and ANY `CodeSpecMono Ψ`,
`foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks` directly realizes `lkCWrapVoidSpec
(lkLeanAddDeclSpec Ψ S_quot S_ax S_def S_thm (fun _ _ _ _ => False) (fun _ _ _ _ => False))` for
ANY `S_quot` realized by `sfL1WpEnv` and real `sfLeanAdd{Axiom,Defn,Thm}GenRealSpec`! -/
theorem v2PreDeclHooks_has_addDecl_real (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {S_quot : Spec [i64, i64, i64] [i32]} (hQM : SpecMono S_quot)
    (hQuotL1 : sfL1WpEnv.Has "lk_env_add_quot" S_quot) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hL1WpHas : ∀ {g as bs} {S : Spec as bs}, sfL1WpEnv.Has g S → Γ0.Has g S :=
    fun h => hL1Has fun xs m Q X hs =>
      sfL1WpEnv_le_sfCanonΓL1 RoState.empty hndRt _ _ _ xs m Q X (h xs m Q X hs)
  let pre21 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
     lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
     lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
     lean__add_thm, lean__add_opaque, lean__add_mutual, lean__add_decl]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns = pre21 ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let L1Ok (G : Env) : Prop :=
    EnvXFree G ∧
    ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      adPostDHNames.contains g = false → G.Has g S
  have hL0 : L1Ok Γ0 := ⟨hxb, fun h _ => hL1Has h⟩
  have hStepL1 : ∀ {G : Env} {f : Fn}, L1Ok G →
      adPostDHNames.contains f.name = true → L1Ok (extendFnEnv ro Ψ G f) :=
    fun {G f} hG hf =>
      ⟨extendFnEnv_xFree ro Ψ G f, fun h hnin =>
        ad_extend_prev hG.1 (hG.2 h hnin) (fun heq => by rw [heq, hf] at hnin; cases hnin)⟩
  have hL : ∀ {G : Env} {g as bs} {S : Spec as bs}, L1Ok G →
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      adPostDHNames.contains g = false → G.Has g S := fun hG h hc => hG.2 h hc
  have hLW : ∀ {G : Env} {g as bs} {S : Spec as bs}, L1Ok G →
      sfL1WpEnv.Has g S → adPostDHNames.contains g = false → G.Has g S :=
    fun hG h hc => hG.2 (fun xs m Q X hs =>
      sfL1WpEnv_le_sfCanonΓL1 RoState.empty hndRt _ _ _ xs m Q X (h xs m Q X hs)) hc
  have hDec0 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_dec" sfDecRealSpec :=
    fun xs m Q X hs => by
      have h1 : sfL1WpEnv "lk_dec" [i64, i64] [i32] xs m Q (fun _ _ _ _ => False) := by
        unfold sfDecRealSpec at hs; exact hs
      exact sfL1WpEnv_le_sfCanonΓL1 RoState.empty hndRt _ _ _ xs m Q X
        (sfL1WpEnv_xFree _ _ _ _ _ _ _ X h1)
  have hSt0 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_expr_check_structural"
      sfExprCheckStructuralGenSpec :=
    sfCanonΓL1_has_expr_check_structural_gen RoState.empty hndRt
  have hUpd0 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_update_clean_single"
      sfEnvUpdateCleanSingleGenSpec :=
    sfCanonΓL1_has_env_update_clean_single_gen RoState.empty hndRt
  have hSetC0 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_set_const"
      sfEnvSetConstLocalSpec := by
    have hEnv : List.Sublist [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" },
        lk_env_set_const] lkSfEnvLocalCore_fns :=
      (by t_kernel_rfl : lkSfEnvLocalCore_fns.filter (fun f =>
        f.name == "lk_env_insert_core" || f.name == "lk_env_set_const") =
        [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" }, lk_env_set_const]) ▸
        List.filter_sublist
    have hSub : List.Sublist ([{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" }] ++
        [lk_env_set_const]) lkSfRtCoreEnv_fns := by
      have h1 := List.Sublist.append (List.nil_sublist Core.Abstract.lkCoreFullMod.fns)
        (List.nil_sublist Env.Decl.lkDecl_fns)
      have h2 := List.Sublist.append h1 hEnv
      dsimp only [lkSfRtCoreEnv_fns]
      exact h2.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)))))))))))
    exact sfL1_has_of_sub_d2 RoState.empty hndRt
      (callees := [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" }])
      (f := lk_env_set_const) hSub (by t_kernel_rfl) lk_env_set_const_wf
      (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs => by
        dsimp [lk_env_set_const]; rcases xs with ⟨rt, pool, env, ci, ⟨⟩⟩
        unfold Func.wp lk_env_set_const_body
        apply wp_call_of_spec; apply sfCanonΓL1_has_env_insert_core_local RoState.empty hndRt
        exact hs)
  have hErase0 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_erase" lkEnvEraseSpec := by
    have hO : List.Sublist [lk_dec] Runtime.LeanObj.lkObj_fns :=
      (by t_kernel_rfl : Runtime.LeanObj.lkObj_fns.filter (·.name == "lk_dec") = [lk_dec]) ▸
        List.filter_sublist
    have hN : List.Sublist [lk_name_hash, lk_name_eq] Core.Name.lkName_fns :=
      (by t_kernel_rfl : Core.Name.lkName_fns.filter (fun f =>
        f.name == "lk_name_hash" || f.name == "lk_name_eq") = [lk_name_hash, lk_name_eq]) ▸
        List.filter_sublist
    have hCore :
        List.Sublist [lk_dec, lk_name_hash, lk_name_eq] Core.Abstract.lkCoreFullMod.fns := by
      have h := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil, List.cons_append] using h
    have hEnv : List.Sublist [lk_env_erase] lkSfEnvLocalCore_fns :=
      (by t_kernel_rfl : lkSfEnvLocalCore_fns.filter (·.name == "lk_env_erase") =
        [lk_env_erase]) ▸ List.filter_sublist
    have hSub : List.Sublist ([lk_dec, lk_name_hash, lk_name_eq] ++ [lk_env_erase])
        lkSfRtCoreEnv_fns := by
      have h1 := List.Sublist.append hCore (List.nil_sublist Env.Decl.lkDecl_fns)
      have h2 := List.Sublist.append h1 hEnv
      dsimp only [lkSfRtCoreEnv_fns]
      exact (by simpa only [List.append_nil] using h2 :
          List.Sublist ([lk_dec, lk_name_hash, lk_name_eq] ++ [lk_env_erase]) _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)))))))))))
    exact sfL1_has_of_sub_d2 RoState.empty hndRt (callees := [lk_dec, lk_name_hash, lk_name_eq])
      (f := lk_env_erase) hSub (by t_kernel_rfl) lk_env_erase_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_env_erase_wp _ (sfCanonΓL1_has_name_hash RoState.empty hndRt)
          (sfCanonΓL1_has_name_eq_ro RoState.empty hndRt)
          (sfCanonΓL1_has_dec_core RoState.empty hndRt) xs m Q _ hs
  -- Step through `pre21` (21 functions):
  let Γ1 := extendFnEnv ro Ψ Γ0 lk_check_name
  have hL1' : L1Ok Γ1 := hStepL1 hL0 (by decide)
  have hCn1 : Γ1.Has "lk_check_name" sfCheckNameLocalSpec :=
    ad_extend_self (ad_specMono_xFree sfCheckNameLocalSpec_mono) fun xs m Q hs =>
      ad_wp_to_wpRoInd (sf_lk_check_name_local_wp Γ0
        (hL hL0 (sfCanonΓL1_has_env_contains_local RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ2 := extendFnEnv ro Ψ Γ1 lk_check_dup_univ_params
  have hL2 : L1Ok Γ2 := hStepL1 hL1' (by decide)
  have hDup2 : Γ2.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ad_wp_to_wpRoInd (lk_check_dup_univ_params_wp Γ1
        (hL hL1' (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_name_eq_ro RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ3 := extendFnEnv ro Ψ Γ2 lk_check_no_mvar_no_fvar
  have hL3 : L1Ok Γ3 := hStepL1 hL2 (by decide)
  have hNoMf3 : Γ3.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ad_wp_to_wpRoInd (lk_check_no_mvar_no_fvar_wp Γ2
        (hL hL2 (sfCanonΓL1_has_expr_has_mvar RoState.empty hndRt) (by decide))
        (hL hL2 (sfCanonΓL1_has_expr_has_fvar RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ4 := extendFnEnv ro Ψ Γ3 lk_check_no_loose_bvars
  have hL4 : L1Ok Γ4 := hStepL1 hL3 (by decide)
  have hNoLb4 : Γ4.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ad_wp_to_wpRoInd (lk_check_no_loose_bvars_wp Γ3
        (hL hL3 (sfCanonΓL1_has_expr_has_loose_bvars RoState.empty hndRt) (by decide))) xs m Q hs
  let Γ5 := extendFnEnv ro Ψ Γ4 lk_name_list_eq
  have hL5 : L1Ok Γ5 := hStepL1 hL4 (by decide)
  let Γ6 := extendFnEnv ro Ψ Γ5 lk_env_rollback_mutual
  have hL6 : L1Ok Γ6 := hStepL1 hL5 (by decide)
  let Γ7 := extendFnEnv ro Ψ Γ6 lean__add_decl_tc_check
  have hL7 : L1Ok Γ7 := hStepL1 hL6 (by decide)
  have hTcChk7 : Γ7.Has "lean__add_decl_tc_check" (sfTcExprCallRealSpec Ψ 0#64 13#32) :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ad_tc_check_real_wp ro Γ6 Ψ (hL hL6 hDec0 (by decide)) xs m Q _ hs
  let Γ8 := extendFnEnv ro Ψ Γ7 lean__add_decl_tc_ensure_sort
  have hL8 : L1Ok Γ8 := hStepL1 hL7 (by decide)
  have hTcES8 : Γ8.Has "lean__add_decl_tc_ensure_sort" (sfTcExprCallRealSpec Ψ 8#64 7#32) :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ad_tc_ensure_sort_real_wp ro Γ7 Ψ (hL hL7 hDec0 (by decide)) xs m Q _ hs
  let Γ9 := extendFnEnv ro Ψ Γ8 lean__add_decl_tc_is_prop
  have hL9 : L1Ok Γ9 := hStepL1 hL8 (by decide)
  have hTcIP9 : Γ9.Has "lean__add_decl_tc_is_prop" (Env.AddDeclProofs.lkTcIsPropSpec Ψ) :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_prop_wp ro Γ8 Ψ xs m Q _ hs
  let Γ10 := extendFnEnv ro Ψ Γ9 lean__add_decl_tc_is_def_eq
  have hL10 : L1Ok Γ10 := hStepL1 hL9 (by decide)
  have hTcDE10 : Γ10.Has "lean__add_decl_tc_is_def_eq" (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ) :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_def_eq_wp ro Γ9 Ψ xs m Q _ hs
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  have hL11 : L1Ok Γ11 := hStepL1 hL10 (by decide)
  have hTcInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _ hs
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  have hL12 : L1Ok Γ12 := hStepL1 hL11 (by decide)
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ hs
  let Γ13 := extendFnEnv ro Ψ Γ12 lean__env_store_const
  have hL13 : L1Ok Γ13 := hStepL1 hL12 (by decide)
  have hSto13 : Γ13.Has "lean__env_store_const" sfEnvStoreConstLocalSpec :=
    ad_extend_self (ad_specMono_xFree sfEnvStoreConstLocalSpec_mono) fun xs m Q hs =>
      lean__env_store_const_wp ro Γ12 Ψ
        sfEnvAddConstLocalSpec sfEnvSetConstLocalSpec sfEnvUpdateCleanSingleGenSpec
        sfEnvAddConstLocalSpec_mono sfEnvSetConstLocalSpec_mono sfEnvUpdateCleanSingleGenSpec_mono
        (hL hL12 (sfCanonΓL1_has_env_add_const_local RoState.empty hndRt) (by decide))
        (hL hL12 hSetC0 (by decide))
        (hL hL12 hUpd0 (by decide))
        (hL hL12 (sfCanonΓL1_has_env_invalidate_clean RoState.empty hndRt) (by decide))
        (hL hL12 (sfCanonΓL1_has_quot_err_of_env_rc RoState.empty hndRt) (by decide)) xs m Q _ hs
  let Γ14 := extendFnEnv ro Ψ Γ13 lean__check_constant_val
  have hL14 : L1Ok Γ14 := hStepL1 hL13 (by decide)
  have hCvM := sfLeanCheckConstantValRealSpec_mono hΨm sfCheckNameLocalSpec_mono
  have hVtM := sfLeanCheckValHasTypeRealSpec_mono hΨm
  have hCv14 : Γ14.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec) :=
    ad_extend_self (ad_specMono_xFree hCvM) fun xs m Q hs =>
      ad_check_cval_real_wp ro Γ13 Ψ hΨm (hL hL13 hDec0 (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (ad_fold_prev (fs := [lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
          lk_check_no_loose_bvars, lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL1'.1 hCn1 (by decide))
        (ad_fold_prev (fs := [lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
          lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
          lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL2.1 hDup2 (by decide))
        (ad_fold_prev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const]) hL3.1 hNoMf3 (by decide))
        (hL hL13 hSt0 (by decide))
        (ad_fold_prev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL4.1 hNoLb4 (by decide))
        (ad_extend_prev hL12.1 hOk12 (by decide))
        (ad_fold_prev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL7.1 hTcChk7 (by decide))
        (ad_fold_prev (fs := [lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL8.1 hTcES8 (by decide)) xs m Q _ hs
  let Γ15 := extendFnEnv ro Ψ Γ14 lean__check_val_has_type
  have hL15 : L1Ok Γ15 := hStepL1 hL14 (by decide)
  have hVt15 : Γ15.Has "lean__check_val_has_type" (sfLeanCheckValHasTypeRealSpec Ψ) :=
    ad_extend_self (ad_specMono_xFree hVtM) fun xs m Q hs =>
      ad_check_val_real_wp ro Γ14 Ψ hΨm (hL hL14 hDec0 (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (ad_fold_prev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val])
          hL3.1 hNoMf3 (by decide))
        (hL hL14 hSt0 (by decide))
        (ad_fold_prev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL4.1 hNoLb4 (by decide))
        (ad_fold_prev (fs := [lean__env_store_const, lean__check_constant_val])
          hL12.1 hOk12 (by decide))
        (ad_fold_prev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL7.1 hTcChk7 (by decide))
        (ad_fold_prev (fs := [lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL10.1 hTcDE10 (by decide)) xs m Q _ hs
  let Γ16 := extendFnEnv ro Ψ Γ15 lean__add_axiom
  have hL16 : L1Ok Γ16 := hStepL1 hL15 (by decide)
  have hSto15 : Γ15.Has "lean__env_store_const" sfEnvStoreConstLocalSpec :=
    ad_fold_prev (fs := [lean__check_constant_val, lean__check_val_has_type]) hL13.1 hSto13
      (by decide)
  have hCv15 : Γ15.Has "lean__check_constant_val"
      (sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec) :=
    ad_extend_prev hL14.1 hCv14 (by decide)
  have hAxM := ad_addAxiomReal_mono hΨm sfCheckNameLocalSpec_mono sfEnvStoreConstLocalSpec_mono
  have hDefM := ad_addDefnReal_mono hΨm sfCheckNameLocalSpec_mono sfEnvStoreConstLocalSpec_mono
  have hThmM := ad_addThmReal_mono hΨm sfCheckNameLocalSpec_mono sfEnvStoreConstLocalSpec_mono
  have hAx16 : Γ16.Has "lean__add_axiom"
      (sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) :=
    ad_extend_self (ad_specMono_xFree hAxM) fun xs m Q hs =>
      ad_add_axiom_real_wp ro Γ15 Ψ hΨm
        (hL hL15 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_ax_val_is_unsafe RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto15 hCv15 xs m Q _ hs
  let Γ17 := extendFnEnv ro Ψ Γ16 lean__add_defn
  have hL17 : L1Ok Γ17 := hStepL1 hL16 (by decide)
  have hDf17 : Γ17.Has "lean__add_defn"
      (sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) :=
    ad_extend_self (ad_specMono_xFree hDefM) fun xs m Q hs =>
      ad_add_defn_real_wp ro Γ16 Ψ hΨm
        (hL hL16 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_defn_val_value RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_defn_val_safety RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        (ad_extend_prev hL15.1 hSto15 (by decide))
        (hL hL16 hErase0 (by decide))
        (ad_extend_prev hL15.1 hCv15 (by decide))
        (ad_extend_prev hL15.1 hVt15 (by decide)) xs m Q _ hs
  let Γ18 := extendFnEnv ro Ψ Γ17 lean__add_thm
  have hL18 : L1Ok Γ18 := hStepL1 hL17 (by decide)
  have hTh18 : Γ18.Has "lean__add_thm"
      (sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec) :=
    ad_extend_self (ad_specMono_xFree hThmM) fun xs m Q hs =>
      ad_add_thm_real_wp ro Γ17 Ψ hΨm
        (hL hL17 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_thm_val_value RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        (ad_fold_prev (fs := [lean__add_axiom, lean__add_defn]) hL15.1 hSto15 (by decide))
        (ad_fold_prev (fs := [lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn]) hL9.1 hTcIP9 (by decide))
        (ad_fold_prev (fs := [lean__add_axiom, lean__add_defn]) hL15.1 hCv15 (by decide))
        (ad_fold_prev (fs := [lean__add_axiom, lean__add_defn]) hL15.1 hVt15 (by decide))
        xs m Q _ hs
  let Γ19 := extendFnEnv ro Ψ Γ18 lean__add_opaque
  have hL19 : L1Ok Γ19 := hStepL1 hL18 (by decide)
  let Γ20 := extendFnEnv ro Ψ Γ19 lean__add_mutual
  have hL20 : L1Ok Γ20 := hStepL1 hL19 (by decide)
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hLDM : SpecMono (lkLeanAddDeclSpec Ψ S_quot
      (sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
      (sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
      (sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) :=
    ad_leanAddDeclSpec_mono Ψ hΨm hQM hAxM hDefM hThmM
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
  have hLd21 : Γ21.Has "lean__add_decl"
      (lkLeanAddDeclSpec Ψ S_quot
        (sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False)) :=
    ad_extend_self (ad_specMono_xFree hLDM) fun xs m Q hs =>
      lean__add_decl_wp ro Γ20 Ψ hΨm S_quot _ _ _ _ _ hQM hAxM hDefM hThmM
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (hL hL20 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (ad_fold_prev (fs := [lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm,
          lean__add_opaque, lean__add_mutual]) hL12.1 hOk12 (by decide))
        (hLW hL20 hQuotL1 (by decide))
        (ad_fold_prev (fs := [lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual])
          hL16.1 hAx16 (by decide))
        (ad_fold_prev (fs := [lean__add_thm, lean__add_opaque, lean__add_mutual])
          hL17.1 hDf17 (by decide))
        (ad_fold_prev (fs := [lean__add_opaque, lean__add_mutual]) hL18.1 hTh18 (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (ad_fold_prev (fs := [lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm,
          lean__add_opaque, lean__add_mutual]) hL11.1 hTcInd11 (by decide)) xs m Q _ hs
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (sfLeanAddAxiomGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddDefnGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
    have hPre21Eq : foldFnEnv ro Ψ Γ0 pre21 = Γ21 := rfl
    rw [hPre21Eq]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl" _ :=
      ad_fold_prev (extendFnEnv_xFree _ _ _ _) hLd21 (by decide)
    exact ad_extend_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLDM hLdSkip xs m Q _ hs
  rw [ad_preDH_split_addDecl, foldFnEnv_append ro Ψ hxb]
  exact ad_fold_prev (foldFnEnv_xFree _ _ _ _) hAdIn (ad_not_in_postTail (by decide))

end

/-! ## 2. Zero-`h438`, Zero-`hNonHook`, Zero-`hRef` Non-Inductive Helpers -/

public theorem ad_checkName_to_local {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkCheckNameSpec (pool, env, nm, ()) m Q X) :
    sfCheckNameLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkCheckNameSpec, sfCheckNameLocalSpec, lkEnvContainsSpec, lkSfEnvContainsLocalSpec,
    lkCps, TypeChecker.EngineWpState.lkCps] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢
  have hne : env ≠ 0#64 := fun hx => hb (Or.inl hx)
  dsimp only [lkEnvFindRawSpec, Wp.lkSfEnvFindLocalSpec] at h ⊢
  rw [ite_eq_right hb] at h ⊢
  rcases h with ⟨es, cap, up, R1, hm1, hbr⟩
  have hEq : up = 0#64 := upCell64_det
    ⟨cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1, by fperm hm1⟩ (hup hne)
  subst hEq; refine ⟨es, cap, cell64 (env + 48#64) 0#64 ⋆ R1, by fperm hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, hR⟩
    refine ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, ?_⟩
    cases hpr : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64)) cap.toNat
    · rw [hpr, ite_eq_left rfl] at hR; exact hR
    · rw [hpr] at hR; exact hR
  · rw [ite_eq_right hloc] at hbr ⊢; rw [ite_eq_left rfl] at hbr; exact hbr

public theorem ad_checkCval_to_local {Ψ : CodeSpecEnv}
    {rt pool env cval ops : BitVec 64} {saf : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : sfLeanCheckConstantValRealSpec Ψ lkCheckNameSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X) :
    sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X := by
  dsimp only [sfLeanCheckConstantValRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢; by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hf] at hbr ⊢; exact hbr
  rw [ite_eq_right hf] at hbr ⊢
  rcases hbr with ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, hChkNm⟩
  exact ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, ad_checkName_to_local hup hChkNm⟩

public theorem ad_zone_liveHeapInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    ∃ H, LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ LkLiveHeapInv rt H m := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, _, hm⟩
  obtain ⟨mZ, mR, huZ, hdZ, hZ, _⟩ := sep_iff.mp (by fperm hm :
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ _) m)
  have hsep : (SfZoneCore rt H raw ⋆
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mR)) m := by
    have t : ((SfZoneCore rt H raw ⋆
        lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mZ, mR, huZ, hdZ, hZ.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
    fperm t
  exact ⟨H, hLe, sfZoneCore_to_liveHeapInv hsep⟩

public theorem ad_zone_denExpr {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr p : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv}
    {e : LkExpr} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hRp : HeapReach H0 Roots p) (he0 : LiveExprIn H0 p e) :
    ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p e := by
  obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, hLe, _, hHeapOf, _, _⟩ :=
    sfOpsDenEnvFramedWf_to_core (sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false h)
  exact ⟨H, hHeapOf, liveExprIn_mono_on hLe (heapClosed_reach H0 Roots) hRp he0⟩

public theorem ad_reach_child {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {p q : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hRp : HeapReach H0 Roots p) (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc)
    (hq : q ∈ objs) : HeapReach H0 Roots q :=
  TwoZoneReach.step hRp (Or.inl ⟨tag, objs, sc, hc, hq⟩)

public theorem ad_liftCtor {H0 H : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hLe : LkHeapLeOn S H0 H) (hSp : S p)
    (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨hp0, hpns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hpay', ht', hot', _⟩ := hLe p o hSp ho
    exact ⟨hp0, hpns, Or.inl ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hpay' ▸ hpay⟩⟩
  · cases hp

public theorem ad_ctor_tag_det {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    {m : Mem 64} (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) :
    hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [sep_assoc] at hSep
    have hEq := upHdrAt_det ⟨R, hm⟩ ⟨_, hSep⟩; subst hEq
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ht]
  · cases hp

private theorem ad_cell8_eq_bytes (p : BitVec 64) (b : BitVec 8) :
    cell (t := i8) p b = bytes p [b.toNat.toUInt8] := by
  unfold cell bytes; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h b]

private theorem ad_mem_cancel_left {a b1 b2 m : Mem 64}
    (hu1 : a.union b1 = m) (hd1 : a.inter b1 = ∅)
    (hu2 : a.union b2 = m) (hd2 : a.inter b2 = ∅) : b1 = b2 := by
  apply ExtHashMap.ext_getElem?; intro k
  have h1 := congrArg (·[k]?) hu1; have h2 := congrArg (·[k]?) hu2
  have hi1 := congrArg (·[k]?) hd1; have hi2 := congrArg (·[k]?) hd2
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at h1 h2
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hi1 hi2
  cases ha : a[k]? with
  | none => simp only [ha, Option.or_none] at h1 h2; exact h1.trans h2.symm
  | some _ =>
    have hb1 : k ∉ b1 := fun hm => by simp [hm, ha] at hi1
    have hb2 : k ∉ b2 := fun hm => by simp [hm, ha] at hi2
    rw [ExtHashMap.getElem?_eq_none hb1, ExtHashMap.getElem?_eq_none hb2]

public theorem ad_scalar0_det {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b : UInt8} {v : BitVec 8} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs [b])
    (hm : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ R) m) :
    v = b.toBitVec := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep; dsimp only [LkObjPayload.atPtr] at hSep
    obtain ⟨RB, hB⟩ : ∃ RB, (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] ⋆ RB) m :=
      ⟨_, by fperm hSep⟩
    have e1 := loadVal_cell (t := i8) (by decide) hm
    have hB' : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b.toBitVec ⋆ RB) m := by
      rw [ad_cell8_eq_bytes,
        show b.toBitVec.toNat.toUInt8 = b from by
          cases b with | ofBitVec bv => exact congrArg UInt8.ofBitVec (by simp)]
      exact hB
    have e2 := loadVal_cell (t := i8) (by decide) hB'
    rw [e1] at e2; exact Option.some.inj e2
  · cases hp

public theorem ad_zone_ops_slot {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    (∀ fn R, (cell64 (opsPtr + 16#64) fn ⋆ R) m → fn = addrs.isPropFn) ∧
    (∀ tc R, (cell64 (opsPtr + 40#64) tc ⋆ R) m → tc = addrs.tcCtx) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  unfold lkAddDeclTcOpsMem at hm
  obtain ⟨R1, h1⟩ : ∃ R1, (cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ R1) m := ⟨_, by fperm hm⟩
  obtain ⟨R2, h2⟩ : ∃ R2, (cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ R2) m := ⟨_, by fperm hm⟩
  exact ⟨fun fn R hf => Option.some.inj ((loadVal_cell64 hf).symm.trans (loadVal_cell64 h1)),
    fun tc R ht => Option.some.inj ((loadVal_cell64 ht).symm.trans (loadVal_cell64 h2))⟩

public theorem ad_zone_err_zero_stable {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv}
    {oldE : BitVec 32} {m1 m2 mRest : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m1 envPtr lkenv)
    (hm1 : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mRest) m1)
    (hm2 : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mRest) m2) :
    sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m2 envPtr lkenv := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hKp, hm⟩
  refine ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hKp, ?_⟩
  unfold lkAddDeclTcOpsMem at hm ⊢
  have h1 : (cell (t := i32) (opsPtr + 48#64) eb ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
       cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m1 := by fperm hm
  obtain ⟨mC1, mO1, hu1, hd1, hC1, hO1⟩ := sep_iff.mp h1
  obtain ⟨mC2, mO2, hu2, hd2, hC2, rfl⟩ := sep_iff.mp hm1
  have hSame : mO1 = mRest := by
    have hE : eb = oldE := Option.some.inj
      ((loadVal_cell (t := i32) (by decide) h1).symm.trans
        (loadVal_cell (t := i32) (by decide) hm1))
    subst hE
    have hCeq : mC1 = mC2 := hC1.symm.trans hC2
    subst hCeq
    exact ad_mem_cancel_left hu1 hd1 hu2 hd2
  subst hSame
  obtain ⟨mC3, mO3, hu3, hd3, hC3, rfl⟩ := sep_iff.mp hm2
  have h2 : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
       cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m2 :=
    sep_iff.mpr ⟨mC3, mO1, hu3, hd3, hC3, hO1⟩
  fperm h2

public theorem ad_addDeclCastB_defn8 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hSubLE : budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hFreshV : env.constants nm = none) (hHooks : RespectsStdHooks (.defn nm uv ty' val'))
    (hTyWf : ty'.WF uv 0) (hValWf : val'.WF uv 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValB : ∀ us, us.length = uv → okVal us →
      HasTypeCastB (fun k => k ≤ 8) bud env oc uv (fun i => us.getD i 0) [] val' ty') :
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.defn nm uv ty' val')
      (budDefn8Sub budSub nm uv ty' val' okVal) (budDefn8 bud nm uv ty' val' okVal)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) :=
  .defn hFreshV hHooks hTyWf hValWf hTyUses hValUses
    (by funext c us; simp only [budDefn8Sub, budDefn8, hSubLE.1])
    (fun d us ⟨hne, hok⟩ => by simp only [budDefn8, ite_eq_right hne]; exact hSubLE.2 d us hok)
    (fun c us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun d us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun _ _ _ ⟨_, hok⟩ => hok)
    (fun us hlen hok => hValB us hlen (hok.elim
      (fun hc => by dsimp only [budDefn8] at hc; rwa [ite_eq_left rfl] at hc)
      (fun hd => by dsimp only [budDefn8] at hd; rwa [ite_eq_left rfl] at hd)))
    (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl))


#assert_std3 ad_qCps_to_spec
#assert_std3 ad_spec_to_qCps
#assert_std3 ad_expVoid_to_spec
#assert_std3 ad_spec_to_expVoid
#assert_std3 v2PreDeclHooks_has_addDecl_real
#assert_std3 ad_checkName_to_local
#assert_std3 ad_checkCval_to_local
#assert_std3 ad_zone_liveHeapInv
#assert_std3 ad_zone_denExpr
#assert_std3 ad_reach_child
#assert_std3 ad_liftCtor
#assert_std3 ad_ctor_tag_det
#assert_std3 ad_scalar0_det
#assert_std3 ad_zone_ops_slot
#assert_std3 ad_zone_err_zero_stable
#assert_std3 ad_addDeclCastB_defn8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
