/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Pinned Soundness — Live Pinned `lk_tc_accel_dispatch`
(`SingleFile/UnivKissatNonIndPinnedSoundDispatch`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) Pin 2 live pinned Mode-V dispatch shard:

- `sfKissatNonInd_pin2_modeVAccelPinned_all4`: unconditional
  `SfModeVAccelSoundPinned ro cfg (sfModeVNonIndPsi ... ro)` across `idx ∈ {3, 7, 8, 9}`
  (including LIVE `cfg.base.hooks ≠ 0#64`!) covering the pinned fail-closed miss-gate path.
- `SfPinnedHooksMem`, `SfLiveHooksFootprint`, `SfPinnedTcStateAt`: zero-structure root-fixed
  TypeChecker state carrying `SfModeVAccelCbPinned ro cb cbCtx Fr.tcFr.mem` (fail-closed miss-gate
  callback-context precondition).
- `sfPinned_accel_dispatch_spec`, `sfPinned_accel_dispatch_full_sound`,
  `sfPinned_accel_dispatch_master_sound`, & `sfKissatNonInd_pin2_accelDispatch_master_sound`:
  executes REAL compiled `lk_tc_accel_dispatch` in `725`-fn
  `sfMasterTcCbClosedEnv ro (sfModeVNonIndPsi ... ro)` across ALL 4 non-inductive declarations
  `idx ∈ {3, 7, 8, 9}` with LIVE `hooks ≠ 0#64` and pinned `cb = pCb ∨ cb = pNbCb` (fail-closed
  miss-gate path)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundDispatch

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
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
  (SpecVEnv lkTypeCheckerMem lkKernelDiagMem lkTcSetErrSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag region_split_r)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion lkExtFramed_union)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
  (SfAssemblyFrame sfAssemblyCore_compiledCalleeEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundModeV
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndPinnedSoundDispatch leaked arch imports: {arch.toList}"

private theorem nonInd_idx_le10_d {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    idx ≤ 10 := by
  rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

private theorem liveExpr_ptr_props_t {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
  | const _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
  | app _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩; exact ⟨hc.1, hc.2.1⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩

private theorem pinned_setErr_zero_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {dyn : SfTcDyn} {c : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆ R) m)
    (hQ : ∀ err' m',
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl err' dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆ R) m' →
      Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hQ dyn.err m hm
  · rw [ite_eq_right he0]; intro m1 hm1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ c m1 (by unfold lkTypeCheckerMem; fperm hm1)

public section

/-! ## 2. Pin 2: Pinned `cb = pCb ∨ cb = pNbCb` Mode-V Accel & Live `lk_tc_accel_dispatch` -/

/-- **Pin 2 Unconditional `SfModeVAccelSoundPinned` Across ALL 4 Non-Inductive Kissat10 Decls
(`sfKissatNonInd_pin2_modeVAccelPinned_all4`):**
for ALL `idx ∈ {3, 7, 8, 9}`, ANY SingleFile module chain `(L1Mod, L2PlainMod, L2Mod, semL2Plain,
semL2, ro)`, and ANY `cfg` (INCLUDING LIVE `cfg.base.hooks ≠ 0#64`!), discharges
`SfModeVAccelSoundPinned ro cfg (sfModeVNonIndPsi ... ro)` along the pinned fail-closed miss-gate
path directly from real compiled `lk_sf_mode_v_cb.body` and `lk_sf_native_bin_cb.body` (`0`
`SfUnifiedCicMeta`!)! -/
theorem sfKissatNonInd_pin2_modeVAccelPinned_all4
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV) :
    SfModeVAccelSoundPinned ro cfg
      (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :=
  sfModeVAccelSoundPinned_of_modeVNonIndPsi cfg
    (wfStd3CastB7_kissatPrefix 20 idx).usesOnlyDeclared
    (tcCastMeta_kissatPrefix 20 idx (nonInd_idx_le10_d hAt hNotInd))

/-- Pin-2 hooks footprint supporting BOTH Plain (`hooks = 0#64`) AND Live Mode-V (`hooks ≠ 0#64`)
with callback address strictly pinned via `SfModeVAccelCbPinned ro cb cbCtx Fcall`! -/
@[expose] def SfPinnedHooksMem {InBound bud env oc lkenv v okV}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (Fcall : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (cfg.base.hooks = 0#64 ∧ emp m) ∨
  (cfg.base.hooks ≠ 0#64 ∧ ∃ cb cbCtx inHook wpMode hits misses rej,
    lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej m ∧
    (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 → SfModeVAccelCbPinned ro cb cbCtx Fcall))

/-- Post-dispatch hooks footprint for `lk_tc_accel_dispatch` (Plain `hooks = 0#64` OR mapped
`lkAccelHooksMem cfg.base.hooks ...` with updated stats). -/
@[expose] def SfLiveHooksFootprint {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (m : Mem 64) : Prop :=
  (cfg.base.hooks = 0#64 ∧ emp m) ∨
  (cfg.base.hooks ≠ 0#64 ∧ ∃ cb cbCtx inHook wpMode hits misses rej,
    lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej m)

/-- Root-fixed exact-RC TypeChecker state parameterized by `HooksMem` (`SfPinnedHooksMem` on entry,
`SfLiveHooksFootprint` on exit), preserving `lkNameGenMem (st + 24#64)` and `Fr.headPin` with
ZERO open structures and ZERO `SfUnifiedModeVAccelSound`! -/
@[expose] def SfPinnedTcStateAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (Fr : SfAssemblyFrame)
    (HooksMem : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem ∧
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    (∀ p, cs.bufLive p = none ∨ Fr.tcFr.allocs p = none) ∧
    LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    LiveNameIn H ngPfx pfxNm ∧
    (∀ h, Fr.headPin = some h → h = dyn.head) ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     HooksMem ⋆ Fr.tcFr.mem) m

/-- **Pin 2 Live Pinned `lkTcAccelDispatchSpec` Soundness (`sfPinned_accel_dispatch_spec`):**
discharges `lkTcAccelDispatchSpec Ψ` directly from `SfModeVAccelSoundPinned ro cfg Ψ` on BOTH
Plain (`hooks = 0#64`) AND LIVE Mode-V (`hooks ≠ 0#64`, `cb = pCb ∨ cb = pNbCb`) states without
`SfUnifiedModeVAccelSound` or `SfUnifiedCicMeta`! -/
theorem sfPinned_accel_dispatch_spec {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps) (hPinned : SfModeVAccelSoundPinned ro cfg Ψ)
    (hm : SfPinnedTcStateAt cfg fvSt H R Fr (SfPinnedHooksMem ro cfg Fr.tcFr.mem) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfPinnedTcStateAt cfg fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr
        (SfLiveHooksFootprint cfg) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    lkTcAccelDispatchSpec Ψ (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl, hcompat,
    hndV, hch, hlp, hrlp, hng, hHeadEq, hmem⟩ := hm
  obtain ⟨eE, he, hlcE, hcohE, htrE⟩ := hd
  have hdOrig : denVOfHC InBound bud env oc lkenv lps v H Δ e e' := ⟨eE, he, hlcE, hcohE, htrE⟩
  have hinv : LkLiveHeapInv cfg.base.rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hmem) hSt.2.2.2.2.2.1
  dsimp only [lkTcAccelDispatchSpec]
  refine ⟨cfg.base.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hh0 : cfg.base.hooks = 0#64
  · rw [ite_eq_left hh0]
    let F_zero : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
        dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      Fr.tcFr.mem
    have hPostH : SfPinnedTcStateAt cfg fvSt H R Fr (SfLiveHooksFootprint cfg) Δ lps k m :=
      ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl, hcompat, hndV, hch,
        hlp, hrlp, hng, hHeadEq,
        by
          have h0 : (SfPinnedHooksMem ro cfg Fr.tcFr.mem ⋆ F_zero) m := by
            dsimp only [F_zero]; fperm hmem
          have h1 : (SfLiveHooksFootprint cfg ⋆ F_zero) m :=
            sep_mono (fun _ hx => Or.inl ⟨hh0, hx.elim And.right fun ⟨hne, _⟩ => absurd hh0 hne⟩) h0
          dsimp only [F_zero] at h1; fperm h1⟩
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hPostH)
      (fun h => absurd rfl h)
  · rw [ite_eq_right hh0]
    have hHsep : (SfPinnedHooksMem ro cfg Fr.tcFr.mem ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         Fr.tcFr.mem)) m := by fperm hmem
    obtain ⟨mH, mR, huH, hdH, hH, hmR⟩ := sep_iff.mp hHsep
    rcases hH with ⟨h0, _⟩ | ⟨_, cb, cbCtx, inHook, wpMode, hits, misses, rej, hHmem, hPinCb⟩
    · exact absurd h0 hh0
    have hmHook : (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         Fr.tcFr.mem)) m := sep_iff.mpr ⟨mH, mR, huH, hdH, hHmem, hmR⟩
    have mkRet0 : ∀ err' rej' m',
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej' ⋆
         (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
          lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
            cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl err' dyn.pad dyn.d1
            dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
          cs.mem cfg.base.st ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
          Fr.tcFr.mem)) m' →
        Q (0#64, ()) m' := fun err' rej' m' hm' => by
      have h1 := sep_mono (P' := SfLiveHooksFootprint cfg) (fun _ hx =>
        Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej', hx⟩) hm'
      have hL : SfPinnedTcStateAt cfg fvSt H R Fr (SfLiveHooksFootprint cfg) Δ lps k m' :=
        ⟨hFr, { dyn with err := err' }, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcs, hfl,
          hcompat, hndV, hch, hlp, hrlp, hng, hHeadEq, by fperm h1⟩
      exact hQ 0#64 H m' (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hL)
        (fun h => absurd rfl h)
    refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, hmHook, ?_⟩
    by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hdis]
      exact mkRet0 dyn.err rej m (by fperm hmHook)
    · rw [ite_eq_right hdis]
      have hcb0 : cb ≠ 0#64 := fun h => hdis (Or.inl h)
      have hwp0 : wpMode ≠ 0#32 := fun h => hdis (Or.inr (Or.inl h))
      have hin0 : inHook = 0#32 := Decidable.of_not_not fun h => hdis (Or.inr (Or.inr h))
      have hPin : SfModeVAccelCbPinned ro cb cbCtx Fr.tcFr.mem := hPinCb hcb0 hwp0 hin0
      have heP := liveExpr_ptr_props_t he
      rw [ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2] at hs; cases hs)]
      obtain ⟨eHdr, eData, Re, hmED, _⟩ :=
        liveExprIn_to_exprHash hinv he (Q := fun _ _ => True) (X := fun _ _ _ _ => False) trivial
      refine ⟨eHdr, _, by fperm hmED, ?_⟩
      by_cases htag5 : eHdr.tag ≠ 5#8
      · rw [ite_eq_left htag5]; exact fun m' hm' => mkRet0 dyn.err (rej + 1#64) m' (by fperm hm')
      · rw [ite_eq_right htag5]
        refine ⟨eData, ⟨Re, hmED⟩, ?_⟩
        by_cases hgr : lkDataIsGround eData = false
        · rw [ite_eq_left hgr]; exact fun m' hm' => mkRet0 dyn.err (rej + 1#64) m' (by fperm hm')
        · rw [ite_eq_right hgr]
          refine ⟨cfg.base.st, cfg.base.rt, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          let Fmal : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
              cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
              dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
            lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
            cs.mem cfg.base.st ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fr.tcFr.mem
          refine lkTwoZoneExt_malloc_buf (by dsimp only [Fmal]; fperm hmHook :
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
               (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Fmal) m) fun raw m1 hres => ?_
          dsimp only
          rcases hres with ⟨rfl, hm1⟩ |
            ⟨capRaw, hrawNe, _, h96le, _, _, _, _, hrawExtNone, _, hm1⟩
          · rw [ite_eq_left rfl]
            exact pinned_setErr_zero_spec (cfg := cfg) (dyn := dyn)
              (by dsimp only [Fmal] at hm1; fperm hm1)
              fun err' m2 hm2 => mkRet0 err' rej m2 (by fperm hm2)
          · rw [ite_eq_right hrawNe]
            have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
            have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
              (by omega) (by omega)
              (by fperm hm1 :
                (region raw capRaw ⋆
                 (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                   ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ Fmal)) m1)
            let FrEnv : Mem 64 → Prop :=
              region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
                dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fr.tcFr.mem
            have hEsep : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                FrEnv) m1 := by
              dsimp only [Fmal] at hspRaw; dsimp only [FrEnv]; fperm hspRaw
            obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
              hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer, hPowE⟩, hmRE⟩ := sep_iff.mp hEsep
            have hveq : ver = cfg.base.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
            have hE' : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
                (lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
                 cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
                 (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) mE := by fperm hmE
            have hComb := sep_iff.mpr ⟨mE, mRE, huE, hdE, hE', hmRE⟩
            let R1 : Mem 64 → Prop :=
              lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
              cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
              cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
              cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
              cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
              lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
              cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
              cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
              cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
              (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl) ⋆
              region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Fr.tcFr.mem
            refine ⟨cfg.base.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
            refine ⟨cfg.base.envVer, by
              dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
              fun m2 hm2 => ?_⟩
            have hm2Core : SfStrictModeVCoreInv cfg fvSt H R Fr.tcFr.allocs Fr.headPin
                ngPfx ngIdx pfxNm Δ lps k raw capRaw
                (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                   0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
                 region (raw + 96#64) (capRaw - 96) ⋆ Fr.tcFr.mem) m2 := by
              have h2 : ((cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
                  (lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
                   cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
                   (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) ⋆
                  (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                     0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
                   region (raw + 96#64) (capRaw - 96) ⋆
                   LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                     ((allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
                   lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                     cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
                     dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
                   cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                   cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
                   lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
                   cs.mem cfg.base.st ⋆
                   cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                   lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                   Fr.tcFr.mem)) m2 := by
                dsimp only [R1] at hm2; unfold lkTypeCheckerMem; fperm hm2
              have hEnvBack := sep_mono
                (P' := lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv)
                (fun mx hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.base.envVer, uE, qi, tl, sl,
                  hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩,
                  fun cap0 Rc0 hcap0 hc0 => by
                    have hcapE : cap0 = cE := by
                      unfold lkEnvStructMem at hx
                      exact Option.some.inj ((loadVal_cell64 hcap0).symm.trans
                        (loadVal_cell64 (by fperm hx)))
                    subst hcapE
                    exact hPowE cap0 _ (by unfold lkEnvStructMem at hmE; fperm hmE) hc0⟩) h2
              exact ⟨dyn, cs, R_pin, hrawExtNone, hdisjA, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
                hrlp, hng, hHeadEq, by fperm hEnvBack⟩
            refine hPinned.2.2 fvSt H R Fr.tcFr.allocs Fr.headPin ngPfx ngIdx pfxNm Δ lps k
              raw e e' Aty cb cbCtx inHook wpMode hits misses rej dyn.fl capRaw Fr.tcFr.mem m2 _
              hv hFr hdOrig heT hcb0 hwp0 hin0 hPin hrawNe h96le hfl hm2Core ?_
            intro r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi'
              ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' m3 hle' hflN hErrR hOkR hCore3
            rcases hCore3 with ⟨dyn', cs', R_pin', hrawNone', hdisj', hSt', hcs', _, hcompat',
              hndV', hch', hlp', hrlp', hng', hpin', hm3⟩
            let R3 : Mem 64 → Prop :=
              LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
              cell64 cfg.base.tc cfg.base.st ⋆
              lkLocalCtxMem (cfg.base.tc + 8#64) dyn'.head dyn'.numIdx cfg.base.pool ⋆
              cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
              cell (t := i32) (cfg.base.tc + 36#64) dyn'.er ⋆
              cell64 (cfg.base.tc + 40#64) dyn'.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn'.recD ⋆
              cell64 (cfg.base.tc + 56#64) dyn'.maxRecD ⋆
              lkKernelDiagMem (cfg.base.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
              cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
              cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs'.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
              region (raw + 96#64) (capRaw - 96) ⋆ Fr.tcFr.mem
            refine ⟨dyn'.fl, fuelN, werr, ew', wcE, wcC, wcL, dcE, dcC, dcL, cenv', cver',
              uc', pi', cpi', R3, by dsimp only [R3]; unfold lkTypeCheckerMem at hm3; fperm hm3,
              fun m4 hm4 => ?_⟩
            let FrM4 : Mem 64 → Prop :=
              (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn'.head dyn'.numIdx cfg.base.pool
                cfg.base.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad
                dyn'.d1 dyn'.d2 dyn'.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj') ⋆
              (cs'.mem cfg.base.st ⋆ Fr.tcFr.mem)
            have hm4Mrg : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆
                region raw capRaw ⋆ FrM4) m4 := by
              have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                  (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                    ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw) ⋆ FrM4)) m4 := by
                dsimp only [R3] at hm4; dsimp only [FrM4]; unfold lkTypeCheckerMem; fperm hm4
              rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)] at hsp4; fperm hsp4
            have hEraseEq : ((allocMapUnion cs'.bufLive Fr.tcFr.allocs).insert raw capRaw).erase raw
                = allocMapUnion cs'.bufLive Fr.tcFr.allocs := by
              funext q; by_cases hq : q = raw
              · subst hq; simp [AllocMap.erase, hrawNone']
              · simp [AllocMap.erase, AllocMap.insert, hq]
            refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
              (by rw [hEraseEq]
                  exact lkExtFramed_sep_right (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs')
                    hFr))
              hm4Mrg fun m5 hm5 => ?_
            rw [hEraseEq] at hm5
            dsimp only; by_cases hw0 : werr ≠ 0#32
            · rw [ite_eq_left hw0, ite_eq_right (by rw [hErrR hw0]; decide)]
              have hcondF : ¬ (werr = 0#32 ∧ r ≠ 0#64) := fun hc => hw0 hc.1
              rw [ite_eq_right hcondF] at hSt'
              exact pinned_setErr_zero_spec (cfg := cfg) (dyn := { dyn' with fl := fuelN })
                (by dsimp only [FrM4] at hm5; fperm hm5) fun err' m6 hm6 => by
                  let F6 : Mem 64 → Prop :=
                    LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                      (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
                    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn'.head dyn'.numIdx cfg.base.pool
                      cfg.base.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD fuelN err' dyn'.pad
                      dyn'.d1 dyn'.d2 dyn'.dn cfg.base.hooks cfg.base.natMax ⋆
                    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
                    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs'.mem cfg.base.st ⋆
                    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                    lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                    Fr.tcFr.mem
                  have hm6H : (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
                      F6) m6 := by dsimp only [F6]; fperm hm6
                  have hH6 : (SfLiveHooksFootprint cfg ⋆ F6) m6 :=
                    sep_mono (fun _ hx => Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx⟩)
                      hm6H
                  exact hQ 0#64 H' m6 hle'
                    (by rw [ite_eq_left rfl]
                        exact ⟨hFr, { dyn' with fl := fuelN, err := err' }, cs', R_pin', ngPfx,
                          ngIdx, pfxNm, hdisj', hSt', hcs', hflN, hcompat', hndV', hch', hlp',
                          hrlp', hng', hpin', by dsimp only [F6] at hH6; fperm hH6⟩)
                    (fun h => absurd rfl h)
            · rw [ite_eq_right hw0]
              have hwEq : werr = 0#32 := Decidable.of_not_not hw0
              have hRmatch : (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) =
                  (if r = 0#64 then R else rcAdd1 R r) := by
                by_cases hr0 : r = 0#64
                · rw [ite_eq_left hr0, ite_eq_right (by simp [hr0])]
                · rw [ite_eq_right hr0, ite_eq_left ⟨hwEq, hr0⟩]
              rw [hRmatch] at hSt'
              let F5 : Mem 64 → Prop :=
                LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                  (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
                lkTypeCheckerMem cfg.base.tc cfg.base.st dyn'.head dyn'.numIdx cfg.base.pool
                  cfg.base.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad
                  dyn'.d1 dyn'.d2 dyn'.dn cfg.base.hooks cfg.base.natMax ⋆
                cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
                lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs'.mem cfg.base.st ⋆
                cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                Fr.tcFr.mem
              have hm5H : (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
                  F5) m5 := by dsimp only [FrM4] at hm5; dsimp only [F5]; fperm hm5
              have hH5 : (SfLiveHooksFootprint cfg ⋆ F5) m5 :=
                sep_mono (fun _ hx => Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx⟩) hm5H
              exact hQ r H' m5 hle'
                ⟨hFr, { dyn' with fl := fuelN }, cs', R_pin', ngPfx, ngIdx, pfxNm, hdisj', hSt',
                  hcs', hflN, hcompat', hndV', hch', hlp', hrlp', hng', hpin',
                  by dsimp only [F5] at hH5; fperm hH5⟩
                (fun hr0 => hOkR hwEq hr0)

/-- Generic lift of `sfPinned_accel_dispatch_spec` into `sfFullCompiledTcEnv Ψ` (`0` WHNF!). -/
theorem sfPinned_accel_dispatch_full_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps) (hPinned : SfModeVAccelSoundPinned ro cfg Ψ)
    (hm : SfPinnedTcStateAt cfg fvSt H R Fr (SfPinnedHooksMem ro cfg Fr.tcFr.mem) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfPinnedTcStateAt cfg fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr
        (SfLiveHooksFootprint cfg) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64]
      (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _
    (sfPinned_accel_dispatch_spec hv hPinned hm hd heT hQ)

/-- Generic lift of `sfPinned_accel_dispatch_spec` directly into closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch"` (`0` `SfUnifiedCicMeta`, `0` WHNF!). -/
theorem sfPinned_accel_dispatch_master_sound {InBound bud env oc lkenv v okV}
    {ro : RoState} {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps) (hPinned : SfModeVAccelSoundPinned ro cfg Ψ)
    (hm : SfPinnedTcStateAt cfg fvSt H R Fr (SfPinnedHooksMem ro cfg Fr.tcFr.mem) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfPinnedTcStateAt cfg fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr
        (SfLiveHooksFootprint cfg) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64]
      (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv _ _ _ _ _ _ _
    (sfPinned_accel_dispatch_full_sound hv hPinned hm hd heT hQ)

/-- **Pin 2 Live Pinned `lk_tc_accel_dispatch` in Closed `725`-Fn `sfMasterTcCbClosedEnv` Across ALL
4 Non-Inductive Kissat10 Decls (`sfKissatNonInd_pin2_accelDispatch_master_sound`):**
executes REAL compiled `lk_tc_accel_dispatch` directly inside
`sfMasterTcCbClosedEnv ro (sfModeVNonIndPsi ... ro)` for ALL `idx ∈ {3, 7, 8, 9}`, supporting
LIVE `cfg.base.hooks ≠ 0#64` with pinned `cb = pCb ∨ cb = pNbCb` under the fail-closed miss-gate
callback-context precondition (`0` `SfUnifiedCicMeta`!)! -/
theorem sfKissatNonInd_pin2_accelDispatch_master_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {ro : RoState} {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {v : Nat → Nat} {okV : List LkName → Prop}
    {cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV}
    {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps)
    (hm : SfPinnedTcStateAt cfg fvSt H R Fr (SfPinnedHooksMem ro cfg Fr.tcFr.mem) Δ lps k m)
    (hd : denVOfHC InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) lps v H Δ e e')
    (heT : HasTypeCastB InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfPinnedTcStateAt cfg fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr
        (SfLiveHooksFootprint cfg) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) lps v H' Δ ar r' ∧
        IsDefEqCastB InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    let Ψall := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
    sfMasterTcCbClosedEnv ro Ψall "lk_tc_accel_dispatch" [i64, i64] [i64]
      (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  sfPinned_accel_dispatch_master_sound
    (sfModeVAdCodeWithNb_specMono deps [bvSolveVerifiedBin] ro hCoreVm)
    hv
    (sfKissatNonInd_pin2_modeVAccelPinned_all4 (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
      (L2Mod := L2Mod) (semL2Plain := semL2Plain) (semL2 := semL2) (ro := ro) hAt hNotInd cfg)
    hm hd heT hQ

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfKissatNonInd_pin2_modeVAccelPinned_all4
#assert_std3 SfPinnedHooksMem
#assert_std3 SfLiveHooksFootprint
#assert_std3 SfPinnedTcStateAt
#assert_std3 sfPinned_accel_dispatch_spec
#assert_std3 sfPinned_accel_dispatch_full_sound
#assert_std3 sfPinned_accel_dispatch_master_sound
#assert_std3 sfKissatNonInd_pin2_accelDispatch_master_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundDispatch
