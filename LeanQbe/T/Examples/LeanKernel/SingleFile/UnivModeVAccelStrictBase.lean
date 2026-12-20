/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Strict Self-Closed Mode-V Accel Foundation (`SingleFile/UnivModeVAccelStrictBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundation closing the LAST
Mode-V (`cfg.base.hooks ≠ 0#64`) downgrade in `SF-E5-TcStrictBridge`:

1. **`SfStrictModeVCoreInv` & `SfStrictModeVAccelSound`**:
   - Replaces upstream `SfUnifiedCoreInv`'s raw `region (cfg.base.st + 24#64) 16` with live
     **`lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx`** + **`LiveNameIn H ngPfx pfxNm`** +
     `rcUnit ngPfx` inside `R_loc` (`LkAlgRcState`) AND explicitly pins **`headPin : Option
     (BitVec 64)`** (`∀ h, headPin = some h → h = dyn.head`), framing BOTH `lkNameGenMem (st+24)`
     and `Fr.headPin` cleanly across `lk_cpp0_try_reduce_accel_gated`!
   - Proves `SfStrictModeVCoreInv.to_sfUnifiedCoreInv`, `.to_liveHeapInv`, and `.to_headPin`.
2. **Concrete Non-Vacuity Witness (`sfStrictModeVAccelSound_miss_witness`)**:
   - Proves unconditionally that `sfMissCodeSpecEnv` satisfies `SfStrictModeVAccelSound cfg
     sfMissCodeSpecEnv` whenever `cfg.base.hooks ≠ 0#64`!
3. **Direct `SF-4a` + `SF-D1b` Native-Binary Wiring (`sfStrict_modeV_nativeBinCb8_of_bins`,
   `sfStrict_modeV_nativeBinCb8_selfClosed`, `sfStrict_modeV_bvSolveCb8_selfClosed`)**:
   - Connects `SF-4a`'s `lk_sf_native_bin_cb_sound_bounded8` + `SF-D1b`'s unconditional
     **`multi5_universal_alignedSlabIndep`** & **`bvSolve_universal_alignedSlabIndep`** directly
     into **`SfStrictModeVAccelSound cfg Ψ`** + closed `ModuleOk` / `nativeBinRcSpecCore`
     realization (`0` slab-independence hypotheses, `0` extra axioms beyond `std3`!)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem SpecVEnv)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (lkLiveHeapInv_extract_expr_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (lkNameGenMem_to_region_a)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
  (bvSolve_universal_alignedSlabIndep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
  (multi5VerifiedBins multi5_universal_alignedSlabIndep)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVAccelStrictBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Strict Mode-V Core Invariant & Soundness Contract (`lkNameGenMem` + `headPin` Intact) -/

/-- Strict exact-RC `LkTwoZoneExtInv` + `LkAlgRcState` core invariant exposed to live Mode-V
AccelHook callbacks (`raw` scratch buffer of size `capRaw` tracked inside `AllocMap` alongside
`cs.bufLive` and `A`). Unlike upstream `SfUnifiedCoreInv`, this preserves live
`lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx`, `LiveNameIn H ngPfx pfxNm`, `rcUnit ngPfx`
in `R_loc`, AND `headPin` (`∀ h, headPin = some h → h = dyn.head`) with ZERO downgrade! -/
@[expose] def SfStrictModeVCoreInv {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (raw : BitVec 64) (capRaw : Nat)
    (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat),
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    let ext : AllocMap := allocMapUnion cs.bufLive A
    ext raw = none ∧
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    LiveNameIn H ngPfx pfxNm ∧
    (∀ h, headPin = some h → h = dyn.head) ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (ext.insert raw capRaw) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ F) m

/-- Strict live Mode-V (`cfg.base.hooks ≠ 0#64`) 19-rule `IsDefEqCastB` + `LkRcAcc` soundness
contract for `lk_cpp0_try_reduce_accel_gated`, preserving `SfStrictModeVCoreInv` (`lkNameGenMem
(cfg.base.st + 24#64) ngPfx ngIdx`, `LiveNameIn H' ngPfx pfxNm`, AND `headPin` intact!) with
`rcAdd1 R r` on hit (`werr = 0 ∧ r ≠ 0`) and `LkHeapLeOn (sfRcReach cfg H R) H H'`. -/
@[expose] def SfStrictModeVAccelSound {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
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

/-! ## 2. Projections & Refinement into Upstream `SfUnifiedCoreInv` -/

theorem SfStrictModeVCoreInv.to_liveHeapInv {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw F m}
    (h : SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw F m) :
    LkLiveHeapInv cfg.base.rt H m := by
  rcases h with ⟨_, _, _, _, _, hSt, _, _, _, _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hSt.2.2.2.2.2.1

theorem SfStrictModeVCoreInv.to_headPin {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw F m}
    (h : SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw F m) :
    ∀ p, headPin = some p → ∃ R0, (cell64 (cfg.base.tc + 8#64) p ⋆ R0) m := by
  rcases h with ⟨dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, hpin, hm⟩
  intro p hp
  rw [hpin p hp]
  unfold lkTypeCheckerMem lkLocalCtxMem at hm
  exact ⟨_, by fperm hm⟩

theorem SfStrictModeVCoreInv.to_sfUnifiedCoreInv {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw F m}
    (h : SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw F m) :
    SfUnifiedCoreInv cfg fvSt H R A Δ lps k raw capRaw F m := by
  rcases h with ⟨dyn, cs, R_pin, hraw, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, _, _,
    hm⟩
  let R_pin' : BitVec 64 → Nat := fun p => R_pin p + rcUnit ngPfx p
  have hEq : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p) +
        rcFull cfg.R_env R p) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) := by
    funext p; dsimp only [R_pin']; omega
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id (heapReach_mono_root (fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_pin'] at hq ⊢; omega) dyn.lpP)
  have hm' :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ F) m := by
    have h1 := sep_mono (fun _ => lkNameGenMem_to_region_a)
      (by fperm hm : (lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ _) m)
    fperm h1
  exact ⟨dyn, cs, R_pin', hraw, hdisj, hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1,
    hSt.2.2.2.2.2.1, hEq.symm ▸ hSt.2.2.2.2.2.2.1, hEq.symm ▸ hSt.2.2.2.2.2.2.2,
    sfUnifiedCachesWf_mono_Rpin (fun _ => Nat.le_add_right _ _) hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp', hm'⟩

/-! ## 3. Concrete Positive Mode-V Witness (`sfMissCodeSpecEnv`) -/

/-- Concrete positive Mode-V non-vacuity witness for `SfStrictModeVAccelSound` using real
zero-side-effect miss callback `sfMissCodeSpecEnv` (`hooks ≠ 0`, `cb ≠ 0`, `wpMode ≠ 0`,
`inHook = 0`), preserving `lkNameGenMem (st+24) ngPfx ngIdx`, `LiveNameIn H ngPfx pfxNm`, AND
`headPin` verbatim! -/
theorem sfStrictModeVAccelSound_miss_witness {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (hHooksNe : cfg.base.hooks ≠ 0#64) :
    SfStrictModeVAccelSound cfg sfMissCodeSpecEnv := by
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q _ _ ⟨eE, he, _, _, _⟩ _ hcb0 hwp0 hin0 hraw0 _ hfl0 hCore hQ
  have hinv : LkLiveHeapInv cfg.base.rt H m2 := hCore.to_liveHeapInv
  rcases hCore with ⟨dyn, cs, R_pin, hrawNone, hdisjA, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
    hrlp, hng, hpin, hm2⟩
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe]
  let Frest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0
      0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    region (raw + 96#64) (capRaw - 96) ⋆ Fcall
  have hmH :
      (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Frest) m2 := by
    dsimp only [Frest]; fperm hm2
  have hRet0 : ∀ (ih' : BitVec 32) (hi' mi' rj' : BitVec 64) (m3 : Mem 64),
      (lkAccelHooksMem cfg.base.hooks cb cbCtx ih' wpMode hi' mi' rj' ⋆ Frest) m3 →
      Q (0#64, ()) m3 := fun ih' hi' mi' rj' m3 hm3 =>
    hQ 0#64 H cb cbCtx ih' wpMode hi' mi' rj' 0#32 0#32 1#32 1#32 cfg.base.envP 0#64 0#64 0#64 0#64
      0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m3 (LkHeapLeOn.refl _ H) hfl0 (fun _ => rfl)
      (fun _ h => absurd rfl h) (by
        rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]
        exact ⟨dyn, cs, R_pin, hrawNone, hdisjA, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp,
          hng, hpin, by dsimp only [Frest] at hm3; fperm hm3⟩)
  have hExprProps : ∀ {p : BitVec 64} {ex : LkExpr}, LiveExprIn H p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := fun hex =>
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.1⟩
  have heP := hExprProps he
  have hnotDis : ¬ (cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32) := by
    rintro (h | h | h); exact hcb0 h; exact hwp0 h; exact h hin0
  have hnotBadE : ¬ (e = 0#64 ∨ isTaggedScalar e = true) := by
    rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, Frest, hmH, ?_⟩
  rw [ite_eq_right hnotDis, ite_eq_right hnotBadE]
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRet0 inHook hits misses (rej + 1#64)
  · rw [ite_eq_right htag5]
    refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact hRet0 inHook hits misses (rej + 1#64)
    · rw [ite_eq_right hgrE]
      have htag5Eq : eHdr.tag = 5#8 := Decidable.of_not_not htag5
      have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
          (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
        have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
            t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
          intro t objs sc ht hc
          obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
          have h1 := hmH'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1
          have h2 := hmED; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h2
          have hwEq : hdr'.toWord = eHdr.toWord :=
            Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans
              (loadVal_cell64 (by fperm h2)))
          have hEq : hdr' = eHdr := by
            rw [← LeanObjHdr.fromWord_toWord hdr', hwEq, LeanObjHdr.fromWord_toWord eHdr]
          rw [hEq, htag5Eq] at htg'; exact ht htg'.symm
        cases eE with
        | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | const _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
      obtain ⟨fp, ap, f, a, hcApp, ha⟩ := hApp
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
        dsimp only [sfMissCodeSpecEnv]; rw [dite_eq_left rfl]
        refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, Frest, hm1, ?_⟩
        rw [ite_eq_left rfl, ite_eq_right hraw0]
        refine ⟨0#32, _, by
          dsimp only [Frest, TypeChecker.LiveAccelWp.lkWhnfCtxMem] at hm1; fperm hm1, ?_⟩
        rw [ite_eq_left rfl]
        exact fun m3 hm3 => hRet0 0#32 hits (misses + 1#64) rej m3 hm3

/-! ## 4. Direct `SF-4a` + `SF-D1b` Native-Binary Wiring to `SfStrictModeVAccelSound` -/

/-- General parametric `SF-4a` Mode-V callback bridge (`Sort 0..8`, `0` extra axioms beyond `std3`):
whenever a live Mode-V callback `Ψ` executes `lk_sf_native_bin_cb` matching `bin ∈ bins` after
passing `lkQbe3ProofGateB8` and preserving `SfStrictModeVCoreInv` (`lkNameGenMem (st+24)` +
`headPin` intact!), `lk_sf_native_bin_cb_sound_bounded8` + `isDefEqB_to_castB` discharges
**100% of `SfStrictModeVAccelSound`** under 19-rule `IsDefEqCastB (fun k => k ≤ 8)`! -/
theorem sfStrict_modeV_nativeBinCb8_of_bins
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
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
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ bins) (b0 b1 : ByteArray) (workCap : Nat)
            (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
              rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfStrictModeVAccelSound cfg Ψ := by
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr ⟨eE, he, hlcE, hcohE, htrE⟩ heT hcb0 hwp0 hin0
    hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  obtain ⟨bin, hbin, b0, b1, workCap, h, rc, rfl, hgate, hrcExec, hhWf, hrLive, hlcR, hcohR,
    htrR, htrApp⟩ := hhit hw0 hr0
  obtain ⟨_, h', _, htrH, hdefB, _, _⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith hbin hgate hrcExec hhWf
  have hcast0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v []
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type :=
    isDefEqB_to_castB (hdefB lps.length v)
  have hcastΔ : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) C.vUInt64Type :=
    isDefEqCastB_lift_closed0 hmE.metaCast.closed hmE.curIdx_lt hcast0 C.vUInt64Type_wf.2
  have htrApp' := htrApp h' htrH
  have heEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      e' (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') Aty :=
    hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htrE htrApp'
      (hcohE.top _ _ htrE htrApp') heT
  have hcastAty := hmE.metaCast.defeq_cast hcastΔ (IsDefEqCastB.refl_r heEq)
  exact ⟨C.vUInt64 rc, ⟨C.lkUInt64 rc, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩

/-- **Unconditional `SF-4a` + `SF-D1b` Self-Closed Mode-V Native-Binary Bridge
(`sfStrict_modeV_nativeBinCb8_selfClosed`)**: connects `SF-4a`'s
`lk_sf_native_bin_cb_sound_bounded8` AND `SF-D1b`'s unconditional `5/6` universal
`multi5_universal_alignedSlabIndep` (including `bvSolve_universal_alignedSlabIndep` for
`bvSolveVerifiedBin`!) directly into **`SfStrictModeVAccelSound cfg Ψ`** (preserving
`lkNameGenMem (st+24) ngPfx ngIdx` + `LiveNameIn H' ngPfx pfxNm` + `Fr.headPin`!), while ALSO
delivering the unconditional `ModuleOk` + `nativeBinRcSpecCore` realization for every
`bin ∈ multi5VerifiedBins` (`0` slab-independence hypotheses!)! -/
theorem sfStrict_modeV_nativeBinCb8_selfClosed
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C multi5VerifiedBins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C multi5VerifiedBins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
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
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ multi5VerifiedBins) (b0 b1 : ByteArray)
            (workCap : Nat) (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bin b0 b1 workCap rc' → rc = rc') ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False)) :
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ bin ∈ multi5VerifiedBins, ∀ (body : Func qbe3Sig [i64]),
      (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bin xs m Q X → Func.wp Γ body xs m Q X) := by
  refine ⟨sfStrict_modeV_nativeBinCb8_of_bins cfg hmE hwf hpin hfaith ?_, fun bin hbin body hmem =>
    nativeBinRcSpecCore_of_alignedSlabIndep bin (multi5_universal_alignedSlabIndep bin hbin) hmem⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits misses
    rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  obtain ⟨bin, hbin, b0, b1, workCap, h, rc, heEq, hgate, hrcMatch, hhWf, hrLive, hlcR, hcohR,
    htrR, htrApp⟩ := hhit hw0 hr0
  refine ⟨bin, hbin, b0, b1, workCap, h, rc, heEq, hgate, fun hwpSem => ?_, hhWf, hrLive, hlcR,
    hcohR, htrR, htrApp⟩
  obtain ⟨rc', hsi'⟩ := multi5_universal_alignedSlabIndep bin hbin b0 b1 workCap hwpSem
  rw [hrcMatch rc' hsi', evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwpSem]

/-- Dedicated Kissat/Bitblast (`bvSolveVerifiedBin`) specialization explicitly wiring
`SF-D1b`'s unconditional **`bvSolve_universal_alignedSlabIndep`** + `SF-4a`'s
`lk_sf_native_bin_cb_sound_bounded8` directly into **`SfStrictModeVAccelSound cfg Ψ`**! -/
theorem sfStrict_modeV_bvSolveCb8_selfClosed
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C [bvSolveVerifiedBin] (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C [bvSolveVerifiedBin] bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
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
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (C.lkUInt64 rc) ∧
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
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  refine ⟨sfStrict_modeV_nativeBinCb8_of_bins cfg hmE hwf hpin hfaith ?_, fun body hmem =>
    nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
      bvSolve_universal_alignedSlabIndep hmem⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits misses
    rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ
  refine hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
    fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
    hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
      fuelN cenv' cver' m3 hle hflN herr (fun hw0 hr0 => ?_) hCore'
  obtain ⟨b0, b1, workCap, h, rc, heEq, hgate, hrcMatch, hhWf, hrLive, hlcR, hcohR, htrR,
    htrApp⟩ := hhit hw0 hr0
  refine ⟨bvSolveVerifiedBin, List.mem_cons_self, b0, b1, workCap, h, rc, heEq, hgate,
    fun hwpSem => ?_, hhWf, hrLive, hlcR, hcohR, htrR, htrApp⟩
  obtain ⟨rc', hsi'⟩ := bvSolve_universal_alignedSlabIndep b0 b1 workCap hwpSem
  rw [hrcMatch rc' hsi', evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwpSem]

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfStrictModeVCoreInv
#assert_std3 SfStrictModeVAccelSound
#assert_std3 SfStrictModeVCoreInv.to_liveHeapInv
#assert_std3 SfStrictModeVCoreInv.to_headPin
#assert_std3 SfStrictModeVCoreInv.to_sfUnifiedCoreInv
#assert_std3 sfStrictModeVAccelSound_miss_witness
#assert_std3 sfStrict_modeV_nativeBinCb8_of_bins
#assert_std3 sfStrict_modeV_nativeBinCb8_selfClosed
#assert_std3 sfStrict_modeV_bvSolveCb8_selfClosed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
