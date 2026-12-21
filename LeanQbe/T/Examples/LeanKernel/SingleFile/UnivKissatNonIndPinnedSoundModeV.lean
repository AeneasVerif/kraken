/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundPsi
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Pinned Soundness — Pins 1, 2, & 4 (`ModeV` + `ArenaExtFrame`)
(`SingleFile/UnivKissatNonIndPinnedSoundModeV`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) constructive SingleFile discharge of
Pins 1, 2, & 4:

1. **Pins 1 & 2 (`SfModeVAccelCbPinned` & `SfModeVAccelSoundPinned` → Real-Compiled Discharge):**
   - `SfModeVAccelCbPinned`, `SfModeVAccelSoundPinned`, `sfModeVAccelSoundPinned_codeSpec_lift`,
     `sfModeVAccelSoundPinned_of_modeVNonIndPsi`, `sfModeVAccelSoundPinned_bvSolve_selfClosed`.
2. **Pin 4 (Arena-Framed `sfKissatNonIndArenaExtFrame`, `KeepMetaOnFrame`, &
   `AddDeclPayloadCastB`):**
   - `sfKissatNonIndArenaExtFrame`, `sfKissatNonIndArenaExtFrame_keepMeta_st216`,
     `sfKissatNonIndArenaExtFrame_keepMeta_ctxSt`, `sfKissatNonInd_addDeclPayloadCastB`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy (lkTrSpecGateB8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (SpecVEnv lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCtxMem lkSfModeVCtxMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (lkLiveHeapInv_extract_expr_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundPsi
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndPinnedSoundModeV leaked arch imports: {arch.toList}"

public section

/-! ## 2. Pins 1 & 2: Pinned Mode-V / NativeBin Accel Soundness & Real-Compiled Discharge -/

/-- **Pin 2 Callback-Address & Fail-Closed Miss-Gate Context Pin (`SfModeVAccelCbPinned`):**
pins the accel hook callback pointer `cb` strictly to `ro.codeAddr "lk_sf_mode_v_cb" = some cb`
OR `ro.codeAddr "lk_sf_native_bin_cb" = some cb`, together with the fail-closed miss-gate
callback-context precondition (`cbCtx = 0#64` OR mapped `lkSfModeVCtxMem` / `lkSfNativeBinCtxMem`
inside `Fcall` with a null or out-of-range gate field causing the compiled callback to fail closed
to `0#64`). -/
@[expose] def SfModeVAccelCbPinned (ro : RoState) (cb cbCtx : BitVec 64)
    (Fcall : Mem 64 → Prop) : Prop :=
  (ro.codeAddr "lk_sf_mode_v_cb" = some cb ∧
    (cbCtx = 0#64 ∨
     ∃ tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv,
       (tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64) ∧
       ∀ mF, Fcall mF →
         ∃ Rm, (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv ⋆
           Rm) mF)) ∨
  (ro.codeAddr "lk_sf_native_bin_cb" = some cb ∧
    (cbCtx = 0#64 ∨
     ∃ tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv,
       (tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
        (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
        sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64) ∧
       ∀ mF, Fcall mF →
         ∃ Rm, (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
           mrd fl rsv ⋆ Rm) mF))

/-- **Pins 1 & 2 Non-Vacuous Pinned Mode-V Accel Soundness (`SfModeVAccelSoundPinned`):**
exact pinned counterpart of `MR 67`'s `SfStrictModeVAccelSound` pinning `cb` to
`ro.codeAddr "lk_sf_mode_v_cb"` or `ro.codeAddr "lk_sf_native_bin_cb"` under the fail-closed
miss-gate callback-context precondition (`SfModeVAccelCbPinned`), replacing vacuous
`SfUnifiedCicMeta` with `EnvUsesOnlyDeclared env ∧ TcCastMeta` (which holds unconditionally on ALL
11 Kissat prefixes `k = 0..10` with LIVE `kissatPrefixOc k ≠ False`!)! -/
@[expose] def SfModeVAccelSoundPinned {InBound bud env oc lkenv v okV}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (Ψ : CodeSpecEnv) : Prop :=
  EnvUsesOnlyDeclared env ∧
  TcCastMeta InBound bud env oc lkenv ∧
  ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
    (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (raw e : BitVec 64) (e' Aty : VExpr) (cb cbCtx : BitVec 64)
    (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
    (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
    okV lps →
    LkExtFramed A Fcall →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
    SfModeVAccelCbPinned ro cb cbCtx Fcall →
    raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
    SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
      (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
         fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
       region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
    (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
      (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
      (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
      LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
      (werr ≠ 0#32 → r = 0#64) →
      (werr = 0#32 → r ≠ 0#64 →
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      SfStrictModeVCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
        headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
           cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
      Q (r, ()) m3) →
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
      (fun _ _ _ _ => False)

/-- `CodeSpecLe` monotonicity for `SfModeVAccelSoundPinned`. -/
theorem sfModeVAccelSoundPinned_codeSpec_lift {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hLe : CodeSpecLe Ψ₁ Ψ₂) (hP : SfModeVAccelSoundPinned ro cfg Ψ₁) :
    SfModeVAccelSoundPinned ro cfg Ψ₂ :=
  ⟨hP.1, hP.2.1, fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx
      inHook wpMode hits misses rej fuel0 capRaw Fcall m2 Q hv hFr hDen heT hcb hwp hin hPin
      hraw h96 hfl hCore hQ =>
    lkCpp0TryReduceAccelGatedSpec_codeSpec_mono hLe
      (hP.2.2 fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx
        inHook wpMode hits misses rej fuel0 capRaw Fcall m2 Q hv hFr hDen heT hcb hwp hin hPin
        hraw h96 hfl hCore hQ)⟩

private theorem sfModeVNonIndPsi_exec_modeV_cb_miss
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {pCb rt raw e cbCtx envP : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAddr : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEnv : cbCtx ≠ 0#64 → ∃ R0, (cell64 raw envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m)
    (hCtx : cbCtx = 0#64 ∨
      ∃ tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv Rm,
        (tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64) ∧
        (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv ⋆ Rm) m)
    (hq : Q (0#64, ()) m) :
    sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
      pCb [i64, i64, i64, i64] [i64] (rt, raw, e, cbCtx, ()) m Q X := by
  let pre6 : List Fn :=
    [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof,
     lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates]
  have hMvEq : lkSfModeVSrc_fns = pre6 ++ [lk_sf_mode_v_cb] := rfl
  refine Or.inr (Or.inl ⟨rfl, rfl, hAddr, ?_⟩)
  unfold sfCanonΓplain
  have hxf : EnvXFree (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) :=
    foldFnEnv_xFree _ _ _ _
  rw [hMvEq, foldFnEnv_append ro _ hxf]
  dsimp only [foldFnEnv, extendFnEnv]
  have hnm : "lk_sf_mode_v_cb" = lk_sf_mode_v_cb.name := rfl
  rw [ite_eq_left hnm]; refine ⟨rfl, rfl, ?_⟩
  apply lk_sf_mode_v_cb_wp ro _ (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (fun _ _ _ _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  dsimp only [lkSfModeVCbSpec]
  by_cases h0 : rt = 0#64 ∨ raw = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]; exact hq
  · rw [ite_eq_right h0]
    have hcbNe : cbCtx ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨R0, hR0⟩ := hEnv hcbNe
    by_cases he0 : envP = 0#64
    · subst he0
      refine ⟨0#64, 0#64, cell64 (0#64 + 48#64) 0#64 ⋆ R0, ?_, ?_⟩
      · rw [ite_eq_left rfl, sep_emp]; fperm hR0
      · rw [ite_eq_left (Or.inl rfl)]; exact hq
    · refine ⟨envP, 0#64, R0, ?_, ?_⟩
      · rw [ite_eq_right he0]; exact hR0
      · rw [ite_eq_right (fun h => h.elim he0 fun hn => hn rfl)]
        rcases hCtx with hcb0 | ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd,
          fl, rsv, Rm, hBad, hmCtx⟩
        · exact absurd hcb0 hcbNe
        · refine ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv, Rm,
            hmCtx, ?_⟩
          rw [ite_eq_left hBad]; exact hq

private theorem sfModeVNonIndPsi_exec_nativeBin_cb_miss
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {pNbCb rt raw e cbCtx envP : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAddr : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    (hEnv : cbCtx ≠ 0#64 → ∃ R0, (cell64 raw envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m)
    (hCtx : cbCtx = 0#64 ∨
      ∃ tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv Rm,
        (tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
         (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
         sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64) ∧
        (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
          mrd fl rsv ⋆ Rm) m)
    (hq : Q (0#64, ()) m) :
    sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
      pNbCb [i64, i64, i64, i64] [i64] (rt, raw, e, cbCtx, ()) m Q X := by
  have hNbEq : lkSfNativeBinMod.fns = nbPreNativeBinCb ++ [lk_sf_native_bin_cb] := rfl
  refine Or.inr (Or.inr ⟨hAddr, rfl, rfl, ?_⟩)
  dsimp only [sfNativeBinPlainΓ]
  have hxf : EnvXFree (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) :=
    foldFnEnv_xFree _ _ _ _
  rw [hNbEq, foldFnEnv_append ro _ hxf]
  dsimp only [foldFnEnv, extendFnEnv]
  have hnm : "lk_sf_native_bin_cb" = lk_sf_native_bin_cb.name := rfl
  rw [ite_eq_left hnm]; refine ⟨rfl, rfl, ?_⟩
  apply lk_sf_native_bin_cb_wp ro _ (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fun _ _ _ _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  dsimp only [lkSfNativeBinCbSpec]
  by_cases h0 : rt = 0#64 ∨ raw = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]; exact hq
  · rw [ite_eq_right h0]
    have hcbNe : cbCtx ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨R0, hR0⟩ := hEnv hcbNe
    by_cases he0 : envP = 0#64
    · subst he0
      refine ⟨0#64, 0#64, cell64 (0#64 + 48#64) 0#64 ⋆ R0, ?_, ?_⟩
      · rw [ite_eq_left rfl, sep_emp]; fperm hR0
      · rw [ite_eq_left (Or.inl rfl)]; exact hq
    · refine ⟨envP, 0#64, R0, ?_, ?_⟩
      · rw [ite_eq_right he0]; exact hR0
      · rw [ite_eq_right (fun h => h.elim he0 fun hn => hn rfl)]
        rcases hCtx with hcb0 | ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H,
          mrd, fl, rsv, Rm, hBad, hmCtx⟩
        · exact absurd hcb0 hcbNe
        · refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
            Rm, hmCtx, ?_⟩
          rw [ite_eq_left hBad]; exact hq

/-- **Pins 1 & 2 Constructive Non-Vacuous Discharge (`sfModeVAccelSoundPinned_of_modeVNonIndPsi`):**
for ANY `(L1Mod, L2PlainMod, L2Mod, semL2Plain, semL2, ro)` and ANY `cfg` (including live
`cfg.base.hooks ≠ 0#64` AND all 11 Kissat prefixes `k = 0..10` via `tcCastMeta_kissatPrefix`!)
carrying `EnvUsesOnlyDeclared env ∧ TcCastMeta`, literal **`sfModeVNonIndPsi ... ro`** satisfies
**`SfModeVAccelSoundPinned ro cfg (sfModeVNonIndPsi ... ro)`** along the pinned fail-closed miss
path directly through REAL COMPILED `lk_sf_mode_v_cb.body` and `lk_sf_native_bin_cb.body` (`0`
mocks, `0` `SfUnifiedCicMeta`!)! -/
theorem sfModeVAccelSoundPinned_of_modeVNonIndPsi
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta InBound bud env oc lkenv) :
    SfModeVAccelSoundPinned ro cfg
      (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) := by
  refine ⟨hUses, hmE, ?_⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q _ _ ⟨eE, he, _, _, _⟩ _ hcb0 hwp0 hin0 hPin hraw0 _ hfl0
    hCore hQ
  have hinv := hCore.to_liveHeapInv
  rcases hCore with ⟨dyn, cs, R_pin, hrawExt, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
    hrlp, hng, hpin, hm2⟩
  let Frest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
      cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
      dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    region (raw + 96#64) (capRaw - 96) ⋆ Fcall
  have hRet0 : ∀ ih' hi' mi' rj' m3,
      (lkAccelHooksMem cfg.base.hooks cb cbCtx ih' wpMode hi' mi' rj' ⋆ Frest) m3 →
      Q (0#64, ()) m3 := fun ih' hi' mi' rj' m3 hm3 =>
    hQ 0#64 H cb cbCtx ih' wpMode hi' mi' rj' 0#32 0#32 1#32 1#32 cfg.base.envP 0#64 0#64 0#64
      0#64 0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m3 (LkHeapLeOn.refl _ H) hfl0
      (fun _ => rfl) (fun _ hr0 => absurd rfl hr0)
      (by
        rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]
        exact ⟨dyn, cs, R_pin, hrawExt, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp,
          hng, hpin, by dsimp only [Frest] at hm3; fperm hm3⟩)
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide)]
  by_cases hh0 : cfg.base.hooks = 0#64
  · rw [ite_eq_left hh0]; exact hRet0 inHook hits misses rej m2 (by dsimp only [Frest]; fperm hm2)
  rw [ite_eq_right hh0]
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, Frest,
    by dsimp only [Frest]; fperm hm2, ?_⟩
  have hnotDis : ¬ (cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32) := by
    rintro (h | h | h); exact hcb0 h; exact hwp0 h; exact h hin0
  rw [ite_eq_right hnotDis]
  have hExprProps : ∀ {p : BitVec 64} {ex : LkExpr}, LiveExprIn H p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := fun {p ex} hle => by
    cases ex with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases hle with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
    | const _ _ | mdata _ _ =>
      rcases hle with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
    | app _ _ =>
      rcases hle with ⟨_, _, hc, _, _⟩; exact ⟨hc.1, hc.2.1⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases hle with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
    | letE _ _ _ _ _ =>
      rcases hle with ⟨_, _, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
  have heP := hExprProps he
  have hnotBadE : ¬ (e = 0#64 ∨ isTaggedScalar e = true) := by
    rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h
  rw [ite_eq_right hnotBadE]
  obtain ⟨eHdr, ReD, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases hTagNE : eHdr.tag ≠ 5#8
  · rw [ite_eq_left hTagNE]; exact hRet0 inHook hits misses (rej + 1#64)
  · rw [ite_eq_right hTagNE]
    refine ⟨eE.data, ⟨ReD, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact hRet0 inHook hits misses (rej + 1#64)
    · rw [ite_eq_right hgrE]
      have hApp : ∃ fp ap a,
          LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap] (scalarToBytes i64 eE.data) ∧
          LiveExprIn H ap a := by
        have hTagEq : eHdr.tag = 5#8 := Decidable.of_not_not hTagNE
        have hTagNE' : ∀ t : Nat, t ≠ 5 →
            ∀ {fs sc}, ¬ LkTwoZoneCtor H LkPersistMap.empty e t fs sc := fun t ht {fs sc} hc => by
          obtain ⟨hdr, _, htg, _, _, hmHdr⟩ := liveCtor_sep hinv hc
          have hl : ∀ {h : LeanObjHdr} {R : Mem 64 → Prop},
              (LeanObjHdr.bytesRep.atPtr e h ⋆ R) m2 → loadVal m2 i64 e = some h.toWord :=
            fun hm => by rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm; exact loadVal_cell64 hm
          have hw := Option.some.inj
            ((hl (by fperm hmHdr)).symm.trans (hl (by fperm hmED)))
          have hfw := congrArg (fun (w : BitVec 64) => (w >>> 56).setWidth 8) hw
          have htag : ∀ h : LeanObjHdr, (h.toWord >>> 56).setWidth 8 = h.tag := fun h =>
            congrArg LeanObjHdr.tag (LeanObjHdr.fromWord_toWord h)
          rw [htag hdr, htag eHdr] at hfw
          exact ht (by rw [← htg, hfw, hTagEq]; rfl)
        cases eE with
        | app _ a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, a, hc, ha⟩
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE' _ (by decide) hc)
        | const _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE' _ (by decide) hc)
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE' _ (by decide) hc)
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE' _ (by decide) hc)
      obtain ⟨fp, ap, a, hcApp, ha⟩ := hApp
      obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
      refine ⟨ap, Ra, hmAp, ?_⟩
      have haP := hExprProps ha
      have hnotBadA : ¬ (ap = 0#64 ∨ isTaggedScalar ap = true) := by
        rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h
      rw [ite_eq_right hnotBadA]
      obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
      refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
      by_cases hgrA : lkDataIsGround a.data = false
      · rw [ite_eq_left hgrA]; exact hRet0 inHook hits misses (rej + 1#64)
      · rw [ite_eq_right hgrA]; intro m1 hm1
        have hEnvM1 : cbCtx ≠ 0#64 → ∃ R0,
            (cell64 raw cfg.base.envP ⋆ cell64 (cfg.base.envP + 48#64) 0#64 ⋆ R0) m1 := fun _ => by
          obtain ⟨R_rest, h1⟩ : ∃ R_rest,
              (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                  0#64 fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ R_rest)) m1 :=
            ⟨_, by dsimp only [Frest] at hm1; fperm hm1⟩
          obtain ⟨mE, mRest, huE, hdE, hE, hRest⟩ := sep_iff.mp h1
          rcases hE.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
          obtain ⟨R_e, hmE'⟩ : ∃ R_e, (cell64 (cfg.base.envP + 48#64) 0#64 ⋆ R_e) mE :=
            ⟨_, by fperm hmE⟩
          obtain ⟨R_w, hRest'⟩ : ∃ R_w, (cell64 raw cfg.base.envP ⋆ R_w) mRest :=
            ⟨_, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hRest; fperm hRest⟩
          have hComb : ((cell64 (cfg.base.envP + 48#64) 0#64 ⋆ R_e) ⋆
              (cell64 raw cfg.base.envP ⋆ R_w)) m1 :=
            sep_iff.mpr ⟨mE, mRest, huE, hdE, hmE', hRest'⟩
          exact ⟨R_e ⋆ R_w, by fperm hComb⟩
        have hFcallM1 : ∃ mF mR, mF.union mR = m1 ∧ mF.inter mR = ∅ ∧ Fcall mF := by
          obtain ⟨mF, mR, hu, hd, hF, _⟩ := sep_iff.mp (by dsimp only [Frest] at hm1; fperm hm1 :
            (Fcall ⋆ _) m1)
          exact ⟨mF, mR, hu, hd, hF⟩
        have hPost0 :
            ∃ (cb' cbCtx' : BitVec 64) (inH' wpM' : BitVec 32)
              (hits' misses' rej' : BitVec 64) (R2 : Mem 64 → Prop),
              (lkAccelHooksMem cfg.base.hooks cb' cbCtx' inH' wpM' hits' misses' rej' ⋆ R2) m1 ∧
              if (0#64 : BitVec 64) = 0#64 then
                if raw = 0#64 then
                  ∀ m3, (lkAccelHooksMem cfg.base.hooks cb' cbCtx' 0#32 wpM'
                    hits' (misses' + 1#64) rej' ⋆ R2) m3 → Q (0#64, ()) m3
                else
                  ∃ (err2 : BitVec 32) (Re2 : Mem 64 → Prop),
                    (cell (t := i32) (raw + 64#64) err2 ⋆ Re2) m1 ∧
                    if err2 = 0#32 then
                      ∀ m3, (lkAccelHooksMem cfg.base.hooks cb' cbCtx' 0#32 wpM'
                        hits' (misses' + 1#64) rej' ⋆ R2) m3 → Q (0#64, ()) m3
                    else
                      ∀ m3, (lkAccelHooksMem cfg.base.hooks cb' cbCtx' 0#32 wpM'
                        hits' misses' rej' ⋆ R2) m3 → Q (0#64, ()) m3
              else True := by
          refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, Frest, hm1, ?_⟩
          rw [ite_eq_left rfl, ite_eq_right hraw0]
          refine ⟨0#32, _, by
            dsimp only [Frest, TypeChecker.LiveAccelWp.lkWhnfCtxMem] at hm1; fperm hm1, ?_⟩
          rw [ite_eq_left rfl]
          exact fun m3 hm3 => hRet0 0#32 hits (misses + 1#64) rej m3 hm3
        rcases hPin with ⟨hAddrMv, hCtxMv⟩ | ⟨hAddrNb, hCtxNb⟩
        · refine sfModeVNonIndPsi_exec_modeV_cb_miss hAddrMv hEnvM1 ?_ ?_
          · rcases hCtxMv with h0 | ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2,
              mrd, fl, rsv, hBad, hFctx⟩
            · exact Or.inl h0
            · obtain ⟨mF, mR, huF, hdF, hmF⟩ := hFcallM1
              obtain ⟨Rm, hRm⟩ := hFctx mF hmF
              exact Or.inr ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv,
                Rm ⋆ Eq mR, hBad, by
                  have h := sep_iff.mpr ⟨mF, mR, huF, hdF, hRm, rfl⟩; fperm h⟩
          · obtain ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hmH', hBr⟩ := hPost0
            refine ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hmH', ?_⟩
            simpa only [↓reduceIte, hraw0] using hBr
        · refine sfModeVNonIndPsi_exec_nativeBin_cb_miss hAddrNb hEnvM1 ?_ ?_
          · rcases hCtxNb with h0 | ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H,
              mrd, fl, rsv, hBad, hFctx⟩
            · exact Or.inl h0
            · obtain ⟨mF, mR, huF, hdF, hmF⟩ := hFcallM1
              obtain ⟨Rm, hRm⟩ := hFctx mF hmF
              exact Or.inr ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl,
                rsv, Rm ⋆ Eq mR, hBad, by
                  have h := sep_iff.mpr ⟨mF, mR, huF, hdF, hRm, rfl⟩; fperm h⟩
          · obtain ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hmH', hBr⟩ := hPost0
            refine ⟨cb', cbCtx', inH', wpM', hits', misses', rej', R2, hmH', ?_⟩
            simpa only [↓reduceIte, hraw0] using hBr

/-- **Pin 1 + 2 Live `bvSolveVerifiedBin` Hit Bridge
(`sfModeVAccelSoundPinned_bvSolve_selfClosed`):**
lifts `MR 67`'s `sfStrict_modeV_bvSolveCb8_selfClosed` to `SfModeVAccelSoundPinned ro cfg Ψ`
(parameterized by the callback hit contract `hCb`) using `EnvUsesOnlyDeclared env ∧
TcCastMeta InBound8` (Pin 1, NO `SfUnifiedCicMeta`!) AND unconditional `bvSolveVerifiedBin`
`ModuleOk` + `nativeBinRcSpecCore` via `MR 105`'s `bvSolve_universal_alignedSlabIndep`! -/
theorem sfModeVAccelSoundPinned_bvSolve_selfClosed
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound8 bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta InBound8 bud env oc lkenv)
    (hwf : WFStd3B InBound8 bud env)
    (hpin : LkEnvPinnedForNativeBins ns C [bvSolveVerifiedBin] (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} InBound8 ns C [bvSolveVerifiedBin] bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      SfModeVAccelCbPinned ro cb cbCtx Fcall →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bvSolveVerifiedBin b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub InBound8 bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfModeVAccelSoundPinned ro cfg Ψ ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  refine ⟨⟨hUses, hmE, ?_⟩, fun _ hmem =>
    nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
      bvSolve_universal_alignedSlabIndep hmem⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr ⟨eE, he, _, hcohE, htrE⟩ heT hcb0 hwp0 hin0 hPin
    hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hPin hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  obtain ⟨b0, b1, workCap, h, rc, rfl, hgate, hrcMatch, hhWf, hrLive, hlcR, hcohR, htrR,
    htrApp⟩ := hhit hw0 hr0
  have hrcExec : ∀ hwpSem : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
      (zeroByteArray workCap),
      rc = evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1 workCap hwpSem :=
    fun hwpSem => by
      obtain ⟨rc', hsi'⟩ := bvSolve_universal_alignedSlabIndep b0 b1 workCap hwpSem
      rw [hrcMatch rc' hsi', evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwpSem]
  obtain ⟨_, h', _, htrH, hdefB, _, _⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith List.mem_cons_self hgate hrcExec hhWf
  have hcast0 : IsDefEqCastB InBound8 bud env oc lps.length v []
      (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type :=
    isDefEqB_to_castB (hdefB lps.length v)
  have hcastΔ : IsDefEqCastB InBound8 bud env oc lps.length v Δ.toVCtx
      (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type :=
    isDefEqCastB_lift_closed0 hmE.metaCast.closed hmE.curIdx_lt hcast0 C.vUInt64Type_wf.2
  have htrApp' := htrApp h' htrH
  have heEq : IsDefEqCastB InBound8 bud env oc lps.length v Δ.toVCtx
      e' (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h') Aty :=
    hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htrE htrApp'
      (hcohE.top _ _ htrE htrApp') heT
  have hcastAty := hmE.metaCast.defeq_cast hcastΔ (IsDefEqCastB.refl_r heEq)
  exact ⟨C.vUInt64 rc, ⟨C.lkUInt64 rc, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩

/-! ## 3. Pin 4: Arena-Framed `sfKissatNonIndArenaExtFrame`, `KeepMetaOnFrame`, & Payload -/

/-- **Pin 4 Scoped Arena `ExtFrame` (`sfKissatNonIndArenaExtFrame`):**
scopes `ExtFrame` to `sfCbExtFrame` (existentially quantifying mutable `le`/`pad` in `ctxRaw` and
mutable `cs`/`ngPfx`/`ngIdx` in `st`, completely disjoint from `outErr` at `opsRaw + 48#64`!)
paired with the real arena scratch pad `sfScratchPad 216#64 st ⋆ Extra`! -/
@[expose] def sfKissatNonIndArenaExtFrame
    (rt pool st envPtr envVer ctxRaw hooks mrd fuel : BitVec 64)
    (HooksMem Extra : Mem 64 → Prop) : Mem 64 → Prop :=
  sfCbExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem
    (sfScratchPad 216#64 st ⋆ Extra)

/-- `0`-hypothesis `KeepMetaOnFrame` for `sfKissatNonIndArenaExtFrame` keeping `[(216#64, st)]`. -/
theorem sfKissatNonIndArenaExtFrame_keepMeta_st216
    (rt pool st envPtr envVer ctxRaw hooks mrd fuel : BitVec 64)
    (HooksMem Extra : Mem 64 → Prop) :
    KeepMetaOnFrame rt
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) := by
  refine sfScratchOwn_keepMetaOnFrame fun bp hbp mF hF => ?_
  simp only [List.mem_singleton] at hbp; subst hbp
  rcases hF with ⟨le, pad, cs, ngPfx, ngIdx, hm⟩
  obtain ⟨mc, _, rfl, _, hCell, _⟩ := sep_iff.mp (by fperm hm : (cell64 st rt ⋆ _) mF)
  have hMem : st ∈ mc :=
    (region_mem_iff (cell_to_region (b := 8) hCell) st).mpr ⟨0, by decide, by simp⟩
  exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hMem)

/-- `0`-hypothesis `KeepMetaOnFrame` for `sfKissatNonIndArenaExtFrame` keeping
`[(40#64, ctxRaw), (216#64, st)]`. -/
theorem sfKissatNonIndArenaExtFrame_keepMeta_ctxSt
    (rt pool st envPtr envVer ctxRaw hooks mrd fuel : BitVec 64)
    (HooksMem Extra : Mem 64 → Prop) :
    KeepMetaOnFrame rt
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) := by
  refine sfScratchOwn_keepMetaOnFrame fun bp hbp mF hF => ?_
  rcases hF with ⟨le, pad, cs, ngPfx, ngIdx, hm⟩
  rcases List.mem_cons.mp hbp with rfl | hbp1
  · obtain ⟨mc, _, rfl, _, hCtx, _⟩ := sep_iff.mp (by fperm hm :
      (lkSfCtxMem ctxRaw st hooks mrd fuel le pad ⋆ _) mF)
    have hMem : ctxRaw ∈ mc :=
      (region_mem_iff (lkSfCtxMem_to_region hCtx) ctxRaw).mpr ⟨0, by decide, by simp⟩
    exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hMem)
  · simp only [List.mem_singleton] at hbp1; subst hbp1
    obtain ⟨mc, _, rfl, _, hCell, _⟩ := sep_iff.mp (by fperm hm : (cell64 st rt ⋆ _) mF)
    have hMem : st ∈ mc :=
      (region_mem_iff (cell_to_region (b := 8) hCell) st).mpr ⟨0, by decide, by simp⟩
    exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hMem)

/-- **Pin 4 Direct Non-Inductive `AddDeclPayloadCastB` Discharge (`0` `hstepNoTc`!):**
for ALL 4 non-inductive declarations `idx ∈ {3, 7, 8, 9}` of `kissat10MkDecls 20 20` on
`sfModeVWireExtEnv` + `sfKissatNonIndArenaExtFrame`, directly discharges `AddDeclPayloadCastB`! -/
theorem sfKissatNonInd_addDeclPayloadCastB
    {idx : Nat} {decl : LkDecl} {budSub : VBudget} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool st envPtr envVer ctxRaw hooks mrd fuel declPtr opsPtr : BitVec 64}
    {HooksMem Extra : Mem 64 → Prop} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {m : Mem 64}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hDecl : decl.Realizes H0 LkPersistMap.empty declPtr)
    (hRootDecl : Roots declPtr)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) false m envPtr
      (kissatPrefixLkEnv 20 idx)) :
    AddDeclPayloadCastB budSub sfModeVWireExtEnv Ψ ro
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots
        (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])
        (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
      addrs (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) rt pool envPtr declPtr opsPtr
      decl m := by
  have hPin : lkDeclPinOn decl = false := sfModeVWire_noQuot_mkDecls 20 20 hAt
  have hEnv' : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots
      (sfKissatNonIndArenaExtFrame rt pool st envPtr envVer ctxRaw hooks mrd fuel HooksMem Extra)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, st)]) (lkDeclPinOn decl) m envPtr
      (kissatPrefixLkEnv 20 idx) := hPin.symm ▸ hEnv
  have hPayU := sfOpsDen_addDeclPayloadU (allowNested := false) (Γext := sfModeVWireExtEnv)
    (Ψ := Ψ) (ro := ro) (pool := pool) (env := kissatPrefixEnv 20 idx)
    sfModeVWireExtEnv_compat
    (sfKissatNonIndArenaExtFrame_keepMeta_st216 rt pool st envPtr envVer ctxRaw hooks mrd fuel
      HooksMem Extra)
    hOpsAl hDecl hRootDecl hNotInd hEnv'
  rw [hPin] at hPayU
  cases decl with
  | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
  | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ => exact hPayU

end



/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 SfModeVAccelCbPinned
#assert_std3 SfModeVAccelSoundPinned
#assert_std3 sfModeVAccelSoundPinned_codeSpec_lift
#assert_std3 sfModeVAccelSoundPinned_of_modeVNonIndPsi
#assert_std3 sfModeVAccelSoundPinned_bvSolve_selfClosed
#assert_std3 sfKissatNonIndArenaExtFrame
#assert_std3 sfKissatNonIndArenaExtFrame_keepMeta_st216
#assert_std3 sfKissatNonIndArenaExtFrame_keepMeta_ctxSt
#assert_std3 sfKissatNonInd_addDeclPayloadCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV
