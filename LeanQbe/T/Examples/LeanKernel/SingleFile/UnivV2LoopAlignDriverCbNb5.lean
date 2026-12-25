/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbGate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5RecMr128
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: Real-Driver Live Tier-2 `nb5` & `SfMemSafeAccelReachExtOk`
(`SingleFile/UnivV2LoopAlignDriverCbNb5`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Completes Piece 2d's live Kissat accelerator callback closure over real-driver `v2KissatExtInv`
(allowing `blk = tcSt` and `pins` inside `rawOuter`!) AND eliminates ALL `25` `.Has` base-env
hypotheses + `hΓ₀` by wiring `UnivV2LoopAlignDriverCbL1.sfCanonΓ2Plain_has_kissatCb_all25` and
`UnivV2LoopAlignDriverCbGate.v2Drv_verifyExpTy_mr128` directly into:
1. `v2Drv_nb5CheckProof_mr128`
2. `v2Drv_nb5Cb_mr128`
3. `v2Drv_accelCb_kissat_live_safe`
4. `sfMemSafeAccelReachExtOk_v2Drv_kissat_live`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbNb5

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkEnvStructMem lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivModeVTotalSafeRo (lkDecodeObjsRo_ctor_ro)
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 rcAdd1_self_pos LkRcInv heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeModeVWp (lkSfV2AccelCbSpec)
open UnivV2AccelTcSafeNb5Wp
  (lkSfV2NbVerifyExpTySpec lkSfV2NativeBinCbSpec lkSfV2Nb5TableFindSpec lkSfV2IsBaMkNameSpec)
open UnivV2AccelTcSafeNb5Wp2
  (lkSfV2Nb5RecognizeSpec lkSfV2Nb5CheckProofSpec lkSfV2Nb5RunBinSpec lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2AccelTcPlugNb5RecMr128
open UnivV2LoopInvAlignState
open UnivV2LoopInvAlignKissatCb
open UnivV2LoopAlignDriverCbGate
open UnivV2LoopAlignDriverCbL1
open UnivV2LoopAlignDriverRoStd3Top
open UnivV2LoopAlignDriverRoPin
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓ2Plain sfCanonΓ1bPlain sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverCbNb5 leaked arch imports: {arch.toList}"

private theorem dn5_cell64_base {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) : a ∈ m :=
  mem_dom_of_region_pos (by decide) (cell_to_region (b := 8) h)

private theorem dn5_pins_base {pins : BitVec 64} {pes : List PinEntryTuple} {m : Mem 64}
    (hne : 0 < pes.length) (h : univPinArrayMem pins pes m) : pins ∈ m := by
  cases pes with
  | nil => simp at hne
  | cons pe rest =>
    rcases pe with ⟨nm, ci, pk, pad, resv⟩
    unfold univPinArrayMem univPinEntryMem at h
    exact sep_mem_of_left (by fperm h : (cell64 pins nm ⋆ _) m) (fun _ hc => dn5_cell64_base hc)

private theorem kn5_liveName_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => subst h; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, hHp, _, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, hHp⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, hHp, _, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, hHp⟩)
    · cases hp

private theorem kn5_ctor2_ro_cells {H : LkHeapMap} {mOk m : Mem 64} {R_rem : Mem 64 → Prop}
    {p f x : BitVec 64} {tag : Nat} {sc : List UInt8}
    (hRoOk : UnivModeVTotalSafeRo.LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hmSp : (Eq mOk ⋆ R_rem) m)
    (hct : LkTwoZoneCtor H LkPersistMap.empty p tag [f, x] sc) :
    (∃ R, (cell64 (p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64))) f ⋆ R) m) ∧
    (∃ R, (cell64 (p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64))) x ⋆ R) m) := by
  have hctG : LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag [f, x] sc := by
    rcases hct with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
    · cases hp
  obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRoOk hctG
  rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
  have h1 := sep_mono (P := Eq mOk) (fun _ hx => hx ▸ hma) (by fperm hmSp : (Eq mOk ⋆ _) m)
  constructor
  · rw [show p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = p + 8#64 by
      change p + 8#64 + 0#64 = p + 8#64; bv_omega]
    exact ⟨_, by framecalc using h1⟩
  · rw [show p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
      p + (8#64 + 8#64) by change p + 8#64 + 8#64 = p + (8#64 + 8#64); bv_omega]
    exact ⟨_, by framecalc using h1⟩

private theorem kn5_frAll_werr1 {A_tot0 : AllocMap}
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {P : Mem 64 → Prop}
    (hFrAll : LkExtFramed A_tot0
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ P)) :
    LkExtFramed A_tot0
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
        uc pi cpi cenv cver ⋆ P) := fun q c hq mx hmx => by
  obtain ⟨mC, mRest, hu, hd, hC, hRest⟩ := sep_iff.mp (by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hmx; fperm hmx :
    (cell (t := i32) (wctx + 64#64) 1#32 ⋆ _) mx)
  have h0 : cell (t := i32) (wctx + 64#64) 0#32 ((scalarToBytes i32 0#32).At (wctx + 64#64)) :=
    rfl
  have hSameDom : ∀ k, k ∈ mC ↔ k ∈ (scalarToBytes i32 0#32).At (wctx + 64#64) := fun k => by
    have hC' : (scalarToBytes i32 1#32).At (wctx + 64#64) = mC := hC
    rw [← hC', mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
  have hd0 : ((scalarToBytes i32 0#32).At (wctx + 64#64)).inter mRest = ∅ :=
    plug_mem_disj_of fun k hk1 hk2 => plug_mem_disj_not_both hd ((hSameDom k).mpr hk1) hk2
  have hm0 : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ P)
      (((scalarToBytes i32 0#32).At (wctx + 64#64)).union mRest) := by
    have h1 := sep_iff.mpr ⟨_, mRest, rfl, hd0, h0, hRest⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm h1
  have hq0 := hFrAll q c hq _ hm0
  rw [← hu]
  rcases plug_mem_union_iff.mp hq0 with h1 | h2
  · exact plug_mem_union_iff.mpr (Or.inl ((hSameDom q).mpr h1))
  · exact plug_mem_union_iff.mpr (Or.inr h2)

private theorem kn5_verify_and_clean_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState)
    {rt pool envP envVer tcSt mvEnv mvEnvVer wctx nctx trBuf singH wpHead proofE b0N b1N
      baMk expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {tcCs : SfTcCaches}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {H H11 : LkHeapMap} {proofExpr expE : LkExpr}
    {mEnv mW0 mF0 m11 : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (htc0 : tcSt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : ∀ q c, rawOuter q = some c → q = tcSt ∨ ∀ mx, F_outer mx → q ∈ mx)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hFrRestF0 : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mF0))
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmF0 : F_rest mF0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe 0 H (fun p => R_tc p + rcFull R_env R_keep p))
    (hle011 : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapLeOn (HeapReach H (rcSupp (fun p => R_tc p + rcFull R_env R_keep p))) H H11)
    (hSt11 : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe 0 H11 (rcAdd1 (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) baMk) expTy))
    (hB11 : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapMpzBoundWfOnReach H11
        (rcSupp (rcAdd1 (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) baMk) expTy)))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNg : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hexpL : LiveExprIn H11 expTy expE)
    (hCells : ∀ mx, F_outer mx →
      ∃ R0, (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 48#64) proofE ⋆ cell64 singH wpHead ⋆ R0) mx)
    (hm11 : (LkTwoZoneExtInv rt H11 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      Eq mEnv ⋆ F_outer ⋆ Eq mF0) m11)
    (hOut : ∀ (prfOk werr' : BitVec 32) (mvEnv' mvEnvVer' : BitVec 64)
        (H' : LkHeapMap) (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat)
        (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      mEnv' = mEnv →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvEnvVer' ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' → Q (prfOk, ()) m') :
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    lkCps S_ver (rt, wctx, nctx, expTy, ())
      (fun (ok, ()) m1 => lkCps lkDecExtCoreSpec (rt, 1#64, ())
        (fun _ m2 => lkCps lkDecExtCoreSpec (rt, 1#64, ())
          (fun _ m3 => lkCps lkDecExtCoreSpec (rt, baMk, ())
            (fun _ m4 => Q (ok, ()) m4) m3) m2) m1) m11 := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_tot0 : BitVec 64 → Nat := fun p => R_tc0 p + rcFull R_env R_keep p
  have hSubKeep : ∀ q, 0 < R_env q + R_keep q → 0 < R_tot0 q := fun q hq => by
    dsimp only [R_tot0]; unfold rcFull; omega
  let R_keepB : BitVec 64 → Nat := rcAdd1 R_keep baMk
  have hEqB : rcAdd1 (rcAdd1 (fun p => R_tc0 p + rcFull R_env R_keep p) baMk) expTy =
      rcAdd1 (fun p => R_tc0 p + rcFull R_env R_keepB p) expTy := by
    funext q; dsimp only [R_keepB]; simp only [rcAdd1, rcFull]; omega
  dsimp only [R_tc0] at hEqB; dsimp only at hSt11 hB11; rw [hEqB] at hSt11 hB11
  have hleEnv11 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H11 :=
    hle011.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
  have hmEnv11 := lkEnvLiveMemVerCov_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
    simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv11 hmEnv
  have hCs11 := sfMemSafeCachesWf_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
    simp only [rcSupp] at hq ⊢; omega))
    (hle011.anti (heapReach_mono_root fun q hq => by simp only [rcSupp] at hq ⊢; omega)) hCsWf
  have hNg11 := liveNameIn_mono_on hle011 (heapClosed_reach H _) (TwoZoneReach.root (by
    simp only [rcSupp, rcUnit]; simp; omega)) hNg
  have hPrf11 := liveExprIn_mono_on hle011 (heapClosed_reach H _)
    (heapReach_mono_root hSubKeep _ hRPrf) hPrf
  have hRPrf11 : HeapReach H11 (rcSupp (fun p => R_env p + R_keepB p)) proofE :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, R_keepB, rcAdd1] at hq ⊢; omega) _
      (plug_heapReach_mono_on (hle011.anti (heapReach_mono_root hSubKeep)) hRPrf)
  refine v2Drv_verifyExpTy_mr128 api ro (nctx := nctx) (trBuf := trBuf)
    hB hrt0 htc0 hRecAr hDisjBE hDisjEA hDisjCO hFrOuter hFrRestF0
    hSt11 hB11 hmEnv11 hCs11 hNg11 hNgIdx hPrf11 hRPrf11 hexpL
    (fun mx hmx => let ⟨R0, h0⟩ := hCells mx hmx; ⟨cell64 (nctx + 48#64) singH ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 singH wpHead ⋆ R0, by fperm h0⟩)
    hm11 fun prfOk werr12 mvEnv12 mvEnvVer12 H12 cs12 R_pin12 ngPfx12 ngIdx12 pfxNm12 mEnv12 m12
      hle1112 hleEnv1112 hSt12 hB12 hCs12 hNg12 hNgI12 hmEnv12 hEqE12 hDomE12 hDBE12 hDEA12 hPrfWerr
      hm12 => ?_
  dsimp only
  let R_tc12 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs12 p + R_pin12 p + rcUnit ngPfx12 p
  let R_tot12 : BitVec 64 → Nat := fun p => R_tc12 p + rcFull R_env R_keep p
  have hEq12 : (fun p => R_tc12 p + rcFull R_env R_keepB p) = rcAdd1 R_tot12 baMk := by
    funext q; dsimp only [R_tot12, R_keepB]; simp only [rcAdd1, rcFull]; omega
  rw [hEq12] at hSt12 hB12
  have hFr12 : LkExtFramed (allocMapUnion rawBase (allocMapUnion (allocMapUnion cs12.bufLive
    rawOuter) A))
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr12
        uc pi cpi cenv cver ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv12 ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx12 ngIdx12 ⋆ cs12.mem tcSt ⋆
       cell64 (tcSt + 208#64) mvEnvVer12 ⋆ Eq mEnv12 ⋆ F_outer ⋆ Eq mF0) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hr]) _ hmOrigWF
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr12
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW']
        exact plug_mem_union_iff.mpr (Or.inl ((plug_whnfCtx_sameDom hmW0 hmW' q).mp hqW))
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv12 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl (hDomE12 q cr (by simp [allocMapUnion, hr]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
    | none =>
      rw [hr] at hq
      cases hcs : cs12.bufLive q with
      | some ccs =>
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (cs12.mem tcSt ⋆ _) mx)
        rw [← hu]
        exact plug_mem_union_iff.mpr (Or.inl
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCs12 q ccs hcs m1 h1))
      | none =>
        rw [hcs] at hq
        cases ho : rawOuter q with
        | some co =>
          rcases hFrOuter q co ho with rfl | hF
          · exact sep_mem_of_left (by fperm hmx : (cell64 q rt ⋆ _) mx)
              (fun _ hc => dn5_cell64_base hc)
          · obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
            rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hF m1 h1))
        | none =>
          rw [ho] at hq
          have hOld := hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) _ hmOrigWF
          rcases plug_mem_union_iff.mp hOld with hqW | hqEF
          · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
              (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr12
                uc pi cpi cenv cver ⋆ _) mx)
            rw [← huW']
            exact plug_mem_union_iff.mpr (Or.inl ((plug_whnfCtx_sameDom hmW0 hmW' q).mp hqW))
          · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
            · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv12 ⋆ _) mx)
              subst hmE'; rw [← huE']
              exact plug_mem_union_iff.mpr (Or.inl
                (hDomE12 q c (by simp [allocMapUnion, hr, hq]) hqE))
            · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
              subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  refine plug_dec1_noop (plug_dec1_noop
    (lkAlgLe_dec hFr12 hSt12 (by fperm hm12) fun _ H13 m13 hle13 hsub13 hSt13 hm13 => ?_))
  have hB13 := plug_sub_mpzOnReach hB12 hle13 hsub13 fun p hp =>
    TwoZoneReach.root (rcSupp_sub_add1 R_tot12 baMk p hp)
  have hleMask011 : LkHeapLeOn
      (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H11) :=
    (lkHeapLeOn_mask (hle011.anti (heapReach_mono_root hSubKeep))).anti
      fun _ h => heapReach_mask_iff.mp h
  have hleMask012 : LkHeapLeOn
      (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H12) :=
    plug_heapLeOn_trans hleMask011
      (hle1112.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_keepB, rcAdd1] at hq ⊢; omega))
  have hleMask013 : LkHeapLeOn
      (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H13) :=
    plug_heapLeOn_trans hleMask012
      ((lkHeapLeOn_mask (hle13.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot12, rcFull] at hq ⊢; omega))).anti
        fun _ h => heapReach_mask_iff.mp h)
  have hCs13 := sfMemSafeCachesWf_mono_on hSt12.2.1 (fun q hq => hSt12.2.2.2.2.2.2.2 q (by
    simp only [rcSupp, R_tot12, R_tc12, rcAdd1] at hq ⊢; omega))
    (hle13.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, R_tot12, R_tc12] at hq ⊢; omega)) hCs12
  have hNg13 := liveNameIn_mono_on hle13 (heapClosed_reach H12 _) (TwoZoneReach.root (by
    simp only [rcSupp, R_tot12, R_tc12, rcUnit]; simp; omega)) hNg12
  have hmEnv13 := lkEnvLiveMemVerCov_mono_on hSt12.2.1 (fun q hq => hSt12.2.2.2.2.2.2.2 q (by
    simp only [rcSupp, R_tot12, rcAdd1, rcFull] at hq ⊢; omega))
    (hle13.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, R_tot12, rcFull] at hq ⊢; omega)) hmEnv12
  have hm13F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm13 : (Eq mF0 ⋆ _) m13)
  have hleEnv013 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H13 :=
    plug_heapLeOn_trans (plug_heapLeOn_trans hleEnv11 hleEnv1112)
      (hle13.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot12, rcFull] at hq ⊢; omega))
  exact hOut prfOk werr12 mvEnv12 mvEnvVer12 H13 cs12 R_pin12 ngPfx12 ngIdx12 pfxNm12 mEnv12 m13
    hleMask013 hleEnv013 hSt13 hB13 hCs13 hNg13 hNgI12 hmEnv13 hEqE12 hDomE12 hDBE12 hDEA12 hPrfWerr
    (by fperm hm13F)

public section

/-- **Real-Driver Kissat `lkSfV2Nb5CheckProofSpec` Discharge (`v2Drv_nb5CheckProof_mr128`):**
builds the 5-arg NativeBin expected type and calls `v2Drv_verifyExpTy_mr128` (syncing arbitrary
`(mvEnv, mvEnvVer)` via `v2TcClearCachesSpec`, allowing `q = tcSt` in `rawOuter`!) + `baMk`
cleanup. -/
theorem v2Drv_nb5CheckProof_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState)
    {rt pool envP envVer tcSt mvEnv mvEnvVer wctx nctx trBuf singH wpHead e baMkNm : BitVec 64}
    {e1P e2P e3P e4P aSymP aWP proofE b0N b1N : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {tcCs : SfTcCaches}
    {ngPfx ngIdx : BitVec 64} {pfxNm baMkName : LkName}
    {H : LkHeapMap} {wpHeadE aSymE aWE proofExpr eE : LkExpr} {n0 n1 : Nat}
    {mEnv m : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (htc0 : tcSt ≠ 0#64) (hwp0 : wpHead ≠ 0#64) (hba0 : baMkNm ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : ∀ q c, rawOuter q = some c → q = tcSt ∨ ∀ mx, F_outer mx → q ∈ mx)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe 0 H (fun p => R_tc p + rcFull R_env R_keep p))
    (hMpzR : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapMpzBoundWfOnReach H (rcSupp (fun p => R_tc p + rcFull R_env R_keep p)))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNg : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hWp : LiveExprIn H wpHead wpHeadE)
    (hRWp : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) wpHead)
    (hBa : LiveNameIn H baMkNm baMkName)
    (hRBa : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) baMkNm)
    (hSym : LiveExprIn H aSymP aSymE)
    (hRSym : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) aSymP)
    (hW : LiveExprIn H aWP aWE)
    (hRW : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) aWP)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hB0 : LiveNatIn H b0N n0) (hRB0 : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) b0N)
    (hB1 : LiveNatIn H b1N n1) (hRB1 : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) b1N)
    (hct0 : LkTwoZoneCtor H LkPersistMap.empty e 5 [e1P, proofE] (scalarToBytes i64 eE.data))
    (hct1 : ∃ s1, LkTwoZoneCtor H LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hct2 : ∃ s2 b1, LkTwoZoneCtor H LkPersistMap.empty e2P 5 [e3P, b1] s2)
    (hct3 : ∃ s3 b0, LkTwoZoneCtor H LkPersistMap.empty e3P 5 [e4P, b0] s3)
    (hct4 : ∃ s4 hd, LkTwoZoneCtor H LkPersistMap.empty e4P 5 [hd, aSymP] s4)
    (hCells : ∀ mx, F_outer mx →
      ∃ R0, (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 48#64) proofE ⋆ cell64 singH wpHead ⋆ R0) mx)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      Eq mEnv ⋆ F_outer ⋆ F_rest) m)
    (hOut : ∀ (prfOk werr' : BitVec 32) (mvEnv' mvEnvVer' : BitVec 64)
        (H' : LkHeapMap) (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat)
        (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      mEnv' = mEnv →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvEnvVer' ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' → Q (prfOk, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    lkCps (lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
        lkExprMkAppExtSpec lkDecExtCoreSpec S_ver) (rt, wctx, nctx, e, baMkNm, ()) Q m := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_tot0 : BitVec 64 → Nat := fun p => R_tc0 p + rcFull R_env R_keep p
  let A_tot0 : AllocMap :=
    allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)
  have hLiftCells : ∀ {mx : Mem 64} {Px : Mem 64 → Prop}, (F_outer ⋆ Px) mx →
      ∃ Rc, (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 48#64) proofE ⋆ cell64 singH wpHead ⋆ Rc) mx := fun {mx Px} hmx => by
    obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp hmx
    obtain ⟨R0, h0⟩ := hCells mO hO
    have h1 := sep_iff.mpr ⟨mO, mR, hu, hd, h0, hR⟩; exact ⟨_, by fperm h1⟩
  obtain ⟨mF0, mRemF0, huF0, hdF0, hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hm : (F_rest ⋆ _) m)
  obtain ⟨mW0, mRemW0, huW0, hdW0, hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hmRemF0 :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ _) mRemF0)
  have hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
    obtain ⟨mE0, _, huE0, _, hEqE0, _⟩ := sep_iff.mp (by fperm hmRemW0 : (Eq mEnv ⋆ _) mRemW0)
    subst hEqE0
    have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
      plug_mem_disj_not_both hdF0 hkF (by
        rw [← huW0, ← huE0]
        exact plug_mem_union_iff.mpr (Or.inr (plug_mem_union_iff.mpr (Or.inl hkE))))
    have hdWEF : mW0.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
      rcases plug_mem_union_iff.mp hkEF with hkE | hkF
      · exact plug_mem_disj_not_both hdW0 hkW (by
          rw [← huE0]; exact plug_mem_union_iff.mpr (Or.inl hkE))
      · exact plug_mem_disj_not_both hdF0 hkF (by
          rw [← huW0]; exact plug_mem_union_iff.mpr (Or.inl hkW))
    have h1 := sep_iff.mpr ⟨mW0, mEnv.union mF0, rfl, hdWEF, hmW0,
      sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
    fperm h1
  have hFrRestF0 : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mF0) := fun q c hq mx hmx =>
    hFrRest q c hq mx (sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0)
      (by fperm hmx : (Eq mF0 ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
        dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mEnv)) mx) |> fun h => by fperm h)
  have hmF0Lift : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot0 ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0)) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hFrAll : LkExtFramed A_tot0
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
       cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0) := by
    intro q c hq mx hmx; dsimp only [A_tot0] at hq; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
        ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mF0) ⋆ _) mx)
      rw [← hu]
      exact plug_mem_union_iff.mpr
        (Or.inl (hFrRestF0 q cr (by unfold allocMapUnion; rw [hr]) m1 h1))
    | none =>
      rw [hr] at hq
      cases hcs : tcCs.bufLive q with
      | some ccs =>
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (tcCs.mem tcSt ⋆ _) mx)
        rw [← hu]
        exact plug_mem_union_iff.mpr (Or.inl
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf q ccs hcs m1 h1))
      | none =>
        rw [hcs] at hq
        cases ho : rawOuter q with
        | some co =>
          rcases hFrOuter q co ho with rfl | hF
          · exact sep_mem_of_left (by fperm hmx : (cell64 q rt ⋆ _) mx)
              (fun _ hc => dn5_cell64_base hc)
          · obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
            rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hF m1 h1))
        | none =>
          rw [ho] at hq
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
            ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
                uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mF0) ⋆ _) mx)
          rw [← hu]
          exact plug_mem_union_iff.mpr (Or.inl
            (hFrRestF0 q c (by unfold allocMapUnion; rw [hr, hq]) m1 h1))
  obtain ⟨_, mOk, _, hRoOk, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hAlg (by fperm hm)
  obtain ⟨_, hmSpOk⟩ : ∃ R_rem, (Eq mOk ⋆ R_rem) m := ⟨_, by framecalc using hmSp⟩
  rcases hct1 with ⟨_, hct1'⟩; rcases hct2 with ⟨_, _, hct2'⟩
  rcases hct3 with ⟨_, _, hct3'⟩; rcases hct4 with ⟨_, _, hct4'⟩
  obtain ⟨⟨R00, hm00⟩, _⟩ := kn5_ctor2_ro_cells hRoOk hmSpOk hct0
  obtain ⟨⟨R10, hm10⟩, ⟨R11, hm11⟩⟩ := kn5_ctor2_ro_cells hRoOk hmSpOk hct1'
  obtain ⟨⟨R20, hm20⟩, _⟩ := kn5_ctor2_ro_cells hRoOk hmSpOk hct2'
  obtain ⟨⟨R30, hm30⟩, _⟩ := kn5_ctor2_ro_cells hRoOk hmSpOk hct3'
  obtain ⟨_, ⟨R41, hm41⟩⟩ := kn5_ctor2_ro_cells hRoOk hmSpOk hct4'
  obtain ⟨Rc0, hmRc0⟩ := hLiftCells (by fperm hm)
  dsimp only [lkCps]; unfold lkSfV2Nb5CheckProofSpec; dsimp only
  refine ⟨trBuf, singH, 0#64, wpHead, _,
    by rw [show singH + 0#64 * 8#64 = singH by bv_omega]; fperm hmRc0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact hwp0 h; exact hba0 h)]
  refine ⟨e1P, R00, hm00, aWP, R11, hm11, e2P, R10, hm10, e3P, R20, hm20,
    e4P, R30, hm30, aSymP, R41, hm41, ?_⟩
  have hSubKeep : ∀ q, 0 < R_env q + R_keep q → 0 < R_tot0 q := fun q hq => by
    dsimp only [R_tot0]; unfold rcFull; omega
  have hRetOom : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R_tot0)) H H' →
      LkAlgHeapInvLe 0 H' R_tot0 → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty A_tot0 ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0)) m' → Q (0#32, ()) m' :=
    fun H' m' hle hA hB' hm' => by
      have hm'F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm' : (Eq mF0 ⋆ _) m')
      have hleK : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_env p + R_keep p))) H H' :=
        hle.anti (heapReach_mono_root hSubKeep)
      have hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' :=
        hle.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega)
      have hCs' := sfMemSafeCachesWf_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
        simp only [rcSupp] at hq ⊢; omega))
        (hle.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot0, R_tc0] at hq ⊢; omega)) hCsWf
      have hNg' := liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, R_tot0, R_tc0, rcUnit]; simp; omega)) hNg
      exact hOut 0#32 1#32 mvEnv mvEnvVer H' tcCs R_pin ngPfx ngIdx pfxNm mEnv m'
        ((lkHeapLeOn_mask hleK).anti fun _ h => heapReach_mask_iff.mp h) hleEnv hA hB' hCs' hNg'
        hNgIdx
        (lkEnvLiveMemVerCov_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv hmEnv) rfl
        (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun h => absurd rfl h) (by fperm hm'F)
  have hProp15 : ∀ (wF : Mem 64 → Prop) (mX : Mem 64),
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ wF) mX →
      ∀ (K : Mem 64 → Prop),
      (∀ mY, (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
          uc pi cpi cenv cver ⋆ wF) mY → K mY) →
      sfPropOomToWctx wctx 15#32 mX K := fun wF mX hmX K hK => by
    unfold sfPropOomToWctx; rw [ite_eq_left rfl]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hmX; fperm hmX,
      fun mY hmY => hK mY (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm hmY)⟩
  let P_rest15 : Mem 64 → Prop :=
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
    lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
    cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0
  have hFr15 : LkExtFramed A_tot0
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
        uc pi cpi cenv cver ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
       cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0) :=
    fun q c hq mx hmx =>
      kn5_frAll_werr1 (P := P_rest15)
        (fun q' c' hq' mx' hmx' =>
          hFrAll q' c' hq' mx' (by dsimp only [P_rest15] at hmx'; fperm hmx'))
        q c hq mx (by dsimp only [P_rest15]; fperm hmx)
  refine lkAlgLe_inc hAlg (kn5_liveName_liveObjAt hBa) hmF0Lift
    fun m1 hle1 hSt1 hm1 => ?_
  have hB1' := plug_inc_mpzOnReach hMpzR ⟨hle1, plug_incAtN_sub H baMkNm⟩
    (heapReach_mono_root hSubKeep _ hRBa)
  refine plug_mkConstNil_mr128 hFrAll hSt1 hB1' (liveNameIn_mono hle1 hBa) hm1
    fun baMk H2 m2 hle2 hSt2 hB2 hm2 hbaMk => ?_
  have hle02 := plug_heapLeOn_trans hle1.to_on hle2; dsimp only
  by_cases hbm0 : baMk = 0#64
  · rw [ite_eq_left hbm0]; subst hbm0; rw [ite_eq_left rfl] at hSt2 hB2
    exact hProp15 _ m2 (by fperm hm2) _ fun m3 hm3 => hRetOom H2 m3 hle02 hSt2 hB2 (by fperm hm3)
  rw [ite_eq_right hbm0]; rw [ite_eq_right hbm0] at hSt2 hB2
  obtain ⟨hle12, hbaMkL⟩ := hbaMk hbm0; have hle02s : H ⊆_heap H2 := hle1.trans hle12
  obtain ⟨Rc2, hmRc2⟩ := hLiftCells (by fperm hm2); refine ⟨b0N, _, by fperm hmRc2, ?_⟩
  refine plug_mkAppBorrowedNat_mr128 hFrAll hSt2 hB2 hbaMkL
    (TwoZoneReach.root (rcAdd1_self_pos R_tot0 baMk)) (liveNatIn_mono hle02s hB0)
    (heapReach_mono_root (rcSupp_sub_add1 _ baMk) _
      (plug_heapReach_mono_on hle02s.to_on (heapReach_mono_root hSubKeep _ hRB0)))
    hm2 fun eB0 H3 m3 hle3 hSt3 hB3 hm3 heB0 => ?_
  have hle03 := plug_heapLeOn_trans hle02s.to_on
    (hle3.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk))); dsimp only
  by_cases hb00 : eB0 = 0#64
  · rw [ite_eq_left hb00]; subst hb00; rw [ite_eq_left rfl] at hSt3 hB3
    refine hProp15 _ m3 (by fperm hm3) _ fun m4 hm4 => ?_
    refine lkAlgLe_dec hFr15 hSt3 (by fperm hm4) fun _ H4 m5 hle4 hsub4 hSt4 hm5 => ?_
    have hB4 := plug_sub_mpzOnReach hB3 hle4 hsub4 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H4 m5 (plug_heapLeOn_trans hle03 hle4) hSt4 hB4 hm5
  rw [ite_eq_right hb00]; rw [ite_eq_right hb00] at hSt3 hB3
  obtain ⟨Rc3, hmRc3⟩ := hLiftCells (by fperm hm3); refine ⟨b1N, _, by fperm hmRc3, ?_⟩
  have hbaMk3 := liveExprIn_mono_on hle3 (heapClosed_reach H2 _)
    (TwoZoneReach.root (rcAdd1_self_pos _ baMk)) hbaMkL
  have hRbaMk3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R_tot0 baMk) eB0)) baMk :=
    TwoZoneReach.root (rcSupp_sub_add1 _ eB0 _ (rcAdd1_self_pos _ baMk))
  refine plug_mkAppBorrowedNat_mr128 hFrAll hSt3 hB3 hbaMk3 hRbaMk3
    (liveNatIn_mono_on hle03 (heapReach_mono_root hSubKeep _ hRB1) hB1)
    (heapReach_mono_root (fun q hq => rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq)) _
      (plug_heapReach_mono_on hle03 (heapReach_mono_root hSubKeep _ hRB1)))
    hm3 fun eB1 H4 m4 hle4 hSt4 hB4 hm4 heB1 => ?_
  have hle04 := plug_heapLeOn_trans hle03 (hle4.anti (heapReach_mono_root fun q hq =>
    rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq))); dsimp only
  by_cases hb10 : eB1 = 0#64
  · rw [ite_eq_left hb10]; subst hb10; rw [ite_eq_left rfl] at hSt4 hB4
    refine hProp15 _ m4 (by fperm hm4) _ fun m5 hm5 => ?_
    refine lkAlgLe_dec hFr15 hSt4 (by fperm hm5) fun _ H5 m6 hle5 hsub5 hSt5 hm6 => ?_
    have hB5 := plug_sub_mpzOnReach hB4 hle5 hsub5 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R_tot0 baMk) eB0 p hp)
    refine lkAlgLe_dec hFr15 hSt5 hm6 fun _ H6 m7 hle6 hsub6 hSt6 hm7 => ?_
    have hle05 := plug_heapLeOn_trans hle04
      (hle5.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk)))
    have hB6 := plug_sub_mpzOnReach hB5 hle6 hsub6 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H6 m7 (plug_heapLeOn_trans hle05 hle6) hSt6 hB6 hm7
  rw [ite_eq_right hb10]; rw [ite_eq_right hb10] at hSt4 hB4
  have hWp4 := liveExprIn_mono_on hle04 (heapClosed_reach H _)
    (heapReach_mono_root hSubKeep _ hRWp) hWp
  have hSym4 := liveExprIn_mono_on hle04 (heapClosed_reach H _)
    (heapReach_mono_root hSubKeep _ hRSym) hSym
  have hRWp4 : HeapReach H4 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R_tot0 baMk) eB0) eB1)) wpHead :=
    heapReach_mono_root (fun q hq =>
      rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq))) _
      (plug_heapReach_mono_on hle04 (heapReach_mono_root hSubKeep _ hRWp))
  have hRSym4 : HeapReach H4 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R_tot0 baMk) eB0) eB1)) aSymP :=
    heapReach_mono_root (fun q hq =>
      rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq))) _
      (plug_heapReach_mono_on hle04 (heapReach_mono_root hSubKeep _ hRSym))
  refine lkAlgLe_inc hSt4 (plug_liveExpr_liveObjAt hWp4) hm4 fun m5 hle5 hSt5 hm5 => ?_
  have hB5 := plug_inc_mpzOnReach hB4 ⟨hle5, plug_incAtN_sub H4 wpHead⟩ hRWp4
  refine lkAlgLe_inc hSt5 (plug_liveExpr_liveObjAt (liveExprIn_mono hle5 hSym4)) hm5
    fun m6 hle6 hSt6 hm6 => ?_
  have hB6 := plug_inc_mpzOnReach hB5 ⟨hle6, plug_incAtN_sub (H4.incAtN wpHead 1) aSymP⟩
    (heapReach_mono_root (rcSupp_sub_add1 _ wpHead) _ (plug_heapReach_mono_on hle5.to_on hRSym4))
  have hle46s : H4 ⊆_heap (H4.incAtN wpHead 1).incAtN aSymP 1 := hle5.trans hle6
  have hle06 := plug_heapLeOn_trans hle04 hle46s.to_on
  refine plug_mkApp_mr128 hFrAll hSt6 hB6 (liveExprIn_mono hle46s hWp4)
    (liveExprIn_mono hle46s hSym4) hm6 fun p1 H7 m7 hle7 hSt7 hB7 hm7 hp1 => ?_
  have hle07 := plug_heapLeOn_trans hle06 (hle7.anti (heapReach_mono_root fun q hq =>
    rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq)))); dsimp only
  by_cases hp10 : p1 = 0#64
  · rw [ite_eq_left hp10]; subst hp10; rw [ite_eq_left rfl] at hSt7 hB7
    refine hProp15 _ m7 (by fperm hm7) _ fun m8 hm8 => ?_
    refine lkAlgLe_dec hFr15 hSt7 (by fperm hm8) fun _ H8 m9 hle8 hsub8 hSt8 hm9 => ?_
    have hB8 := plug_sub_mpzOnReach hB7 hle8 hsub8 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 (rcAdd1 R_tot0 baMk) eB0) eB1 p hp)
    refine lkAlgLe_dec hFr15 hSt8 hm9 fun _ H9 m10 hle9 hsub9 hSt9 hm10 => ?_
    have hB9 := plug_sub_mpzOnReach hB8 hle9 hsub9 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R_tot0 baMk) eB0 p hp)
    refine lkAlgLe_dec hFr15 hSt9 hm10 fun _ H10 m11 hle10 hsub10 hSt10 hm11 => ?_
    have hle08 := plug_heapLeOn_trans hle07 (hle8.anti (heapReach_mono_root fun q hq =>
      rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq)))
    have hle09 := plug_heapLeOn_trans hle08
      (hle9.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk)))
    have hB10 := plug_sub_mpzOnReach hB9 hle10 hsub10 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H10 m11 (plug_heapLeOn_trans hle09 hle10) hSt10 hB10 hm11
  rw [ite_eq_right hp10]; rw [ite_eq_right hp10] at hSt7 hB7
  obtain ⟨hle67, hp1L⟩ := hp1 hp10
  have heB0_7 := liveExprIn_mono_on (plug_heapLeOn_trans hle4 (hle46s.trans hle67).to_on)
    (heapClosed_reach H3 _) (TwoZoneReach.root (rcAdd1_self_pos _ eB0)) (heB0 hb00)
  have heB1_7 := liveExprIn_mono (hle46s.trans hle67) (heB1 hb10)
  have hSwP1 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_tot0 baMk) eB0) eB1) p1 =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_tot0 baMk) eB1) p1) eB0 := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFrAll (hSwP1 ▸ hSt7) (hSwP1 ▸ hB7) hp1L heB0_7 hm7
    fun p2 H8 m8 hle8 hSt8 hB8 hm8 hp2 => ?_
  have hle08 := plug_heapLeOn_trans hle07 (hle8.anti (heapReach_mono_root fun q hq =>
    rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 _ baMk q hq))); dsimp only
  by_cases hp20 : p2 = 0#64
  · rw [ite_eq_left hp20]; subst hp20; rw [ite_eq_left rfl] at hSt8 hB8
    refine hProp15 _ m8 (by fperm hm8) _ fun m9 hm9 => ?_
    refine lkAlgLe_dec hFr15 hSt8 (by fperm hm9) fun _ H9 m10 hle9 hsub9 hSt9 hm10 => ?_
    have hB9 := plug_sub_mpzOnReach hB8 hle9 hsub9 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R_tot0 baMk) eB1 p hp)
    refine plug_dec1_noop (lkAlgLe_dec hFr15 hSt9 hm10 fun _ H10 m11 hle10 hsub10 hSt10 hm11 => ?_)
    have hle09 := plug_heapLeOn_trans hle08
      (hle9.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk)))
    have hB10 := plug_sub_mpzOnReach hB9 hle10 hsub10 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H10 m11 (plug_heapLeOn_trans hle09 hle10) hSt10 hB10 hm11
  rw [ite_eq_right hp20]; rw [ite_eq_right hp20] at hSt8 hB8
  obtain ⟨hle78, hp2L⟩ := hp2 hp20
  have hSwP2 : rcAdd1 (rcAdd1 (rcAdd1 R_tot0 baMk) eB1) p2 =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot0 baMk) p2) eB1 := by funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFrAll (hSwP2 ▸ hSt8) (hSwP2 ▸ hB8) hp2L
    (liveExprIn_mono hle78 heB1_7) hm8 fun p3 H9 m9 hle9 hSt9 hB9 hm9 hp3 => ?_
  have hle09 := plug_heapLeOn_trans hle08 (hle9.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk)))
  dsimp only
  by_cases hp30 : p3 = 0#64
  · rw [ite_eq_left hp30]; subst hp30; rw [ite_eq_left rfl] at hSt9 hB9
    refine hProp15 _ m9 (by fperm hm9) _ fun m10 hm10 => ?_
    refine plug_dec1_noop (plug_dec1_noop
      (lkAlgLe_dec hFr15 hSt9 (by fperm hm10) fun _ H10 m11 hle10 hsub10 hSt10 hm11 => ?_))
    have hB10 := plug_sub_mpzOnReach hB9 hle10 hsub10 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H10 m11 (plug_heapLeOn_trans hle09 hle10) hSt10 hB10 hm11
  rw [ite_eq_right hp30]; rw [ite_eq_right hp30] at hSt9 hB9
  obtain ⟨hle89, hp3L⟩ := hp3 hp30
  have hW9 := liveExprIn_mono_on hle09 (heapClosed_reach H _) (heapReach_mono_root hSubKeep _ hRW)
    hW
  have hRW9 : HeapReach H9 (rcSupp (rcAdd1 (rcAdd1 R_tot0 baMk) p3)) aWP :=
    heapReach_mono_root (fun q hq => rcSupp_sub_add1 _ p3 q (rcSupp_sub_add1 _ baMk q hq)) _
      (plug_heapReach_mono_on hle09 (heapReach_mono_root hSubKeep _ hRW))
  refine lkAlgLe_inc hSt9 (plug_liveExpr_liveObjAt hW9) hm9 fun m10 hle10 hSt10 hm10 => ?_
  have hB10 := plug_inc_mpzOnReach hB9 ⟨hle10, plug_incAtN_sub H9 aWP⟩ hRW9
  have hle010 := plug_heapLeOn_trans hle09 hle10.to_on
  refine plug_mkApp_mr128 hFrAll hSt10 hB10 (liveExprIn_mono hle10 hp3L)
    (liveExprIn_mono hle10 hW9) hm10 fun expTy H11 m11 hle11 hSt11 hB11 hm11 hexp => ?_
  have hle011 := plug_heapLeOn_trans hle010
    (hle11.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk))); dsimp only
  by_cases hex0 : expTy = 0#64
  · rw [ite_eq_left hex0]; subst hex0; rw [ite_eq_left rfl] at hSt11 hB11
    refine hProp15 _ m11 (by fperm hm11) _ fun m12 hm12 => ?_
    refine plug_dec1_noop (plug_dec1_noop
      (lkAlgLe_dec hFr15 hSt11 (by fperm hm12) fun _ H12 m13 hle12 hsub12 hSt12 hm13 => ?_))
    have hB12 := plug_sub_mpzOnReach hB11 hle12 hsub12 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H12 m13 (plug_heapLeOn_trans hle011 hle12) hSt12 hB12 hm13
  rw [ite_eq_right hex0]; rw [ite_eq_right hex0] at hSt11 hB11
  obtain ⟨_, hexpL⟩ := hexp hex0
  exact kn5_verify_and_clean_mr128 api ro hB hrt0 htc0 hRecAr hDisjBE hDisjEA hDisjCO
    hFrOuter hFrRest hFrRestF0 hmW0 hmF0 hmOrigWF hAlg hle011 hSt11 hB11 hmEnv hCsWf hNg hNgIdx
    hPrf hRPrf hexpL hCells (by fperm hm11) hOut

end

private theorem kn5_table_fnCell_ro {ro : RoState} {tbl : BitVec 64} {mTbl : Mem 64}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl mTbl)
    (hTblRo : ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) :
    ∃ fnPtr, ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr ∧
      ∃ Rro', (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ Rro') ro.mem := by
  obtain ⟨Rro, hmRo⟩ := hTblRo
  obtain ⟨_, entries, hEntL, hEntOk, hmT⟩ := hTbl
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨hAddr, _, _, _, _⟩ := hEntOk 0 (by decide) (by simp)
  have hmT' : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs)) mTbl := by
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      SfNativeBinTrigsMem, sep_emp] at hmT
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega]; fperm hmT
  have h1 := sep_mono (P := Eq mTbl) (fun _ he => he ▸ hmT') hmRo
  exact ⟨ent.fnPtr, hAddr, _, by fperm h1⟩

private theorem kn5_pinsDen_idx {H : LkHeapMap}
    (pes : List PinEntryTuple) (peMs : List UnivPinSpec)
    (h : PinsDen lkDecodeModel (H, AllocMap.empty) pes peMs) :
    pes.length = peMs.length ∧
    ∀ (j : Nat) (hj : j < pes.length),
      LiveNameIn H (pes[j]'hj).1 (peMs[j]'(h.1 ▸ hj)).name :=
  ⟨h.1, fun j hj => (h.2 j hj (h.1 ▸ hj)).2.2.2.2.1.2⟩

private theorem kn5_pin_nm_in_roots {H : LkHeapMap} {rsl ev cs : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {roots : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (h : SfModeVRootsIn rsl ev 0#64 0#64 0#64 cs pes roots)
    {j : Nat} (hj : j < pes.length) : 0 < roots (pes[j]'hj).1 := by
  have hlen := hPins.1
  have hne : (pes[j]'hj).1 ≠ 0#64 := (hPins.2 j hj (by omega)).1
  exact h _ (by
    unfold sfModeVRootsBag
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right ((bagOfPins_pos_of_getElem hj).1 hne)))))))

private theorem kn5_pin_ci_in_roots {H : LkHeapMap} {rsl ev cs : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {roots : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (h : SfModeVRootsIn rsl ev 0#64 0#64 0#64 cs pes roots)
    {pe : PinEntryTuple} (hmem : pe ∈ pes) : 0 < roots pe.2.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hlen := hPins.1
  have hne : (pes[i]'hi).2.1 ≠ 0#64 := (hPins.2 i hi (by omega)).2.1
  exact h _ (by
    unfold sfModeVRootsBag
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right ((bagOfPins_pos_of_getElem hi).2 hne)))))))

private theorem kn5_exec_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt mvEnv mvEnvVer hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest exBag : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm baMkName : LkName}
    {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {e1P e2P e3P e4P aSymP aWP proofE b0N b1N baMkNm : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {eE aSymE aWE proofExpr : LkExpr}
    {H : LkHeapMap} {mTbl mEnv mEnv2 mW0 mF0 m3 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hDisj3 : m3.inter ro.mem = ∅)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (htc0 : tcSt ≠ 0#64) (hcs0 : csH ≠ 0#64) (hba0 : baMkNm ≠ 0#64)
    (hPesPos : 0 < pes.length)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0L : LiveNatIn H b0N n0) (hb1L : LiveNatIn H b1N n1)
    (hRb0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b0N)
    (hRb1 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b1N)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hSymL : LiveExprIn H aSymP aSymE)
    (hRSym : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aSymP)
    (hWL : LiveExprIn H aWP aWE)
    (hRW : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aWP)
    (hPrfL : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) proofE)
    (hBaL : LiveNameIn H baMkNm baMkName) (hBaRest : 0 < rest baMkNm)
    (hct0 : LkTwoZoneCtor H LkPersistMap.empty e 5 [e1P, proofE] (scalarToBytes i64 eE.data))
    (hct1 : ∃ s1, LkTwoZoneCtor H LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hct2 : ∃ s2 b1, LkTwoZoneCtor H LkPersistMap.empty e2P 5 [e3P, b1] s2)
    (hct3 : ∃ s3 b0, LkTwoZoneCtor H LkPersistMap.empty e3P 5 [e4P, b0] s3)
    (hct4 : ∃ s4 hd, LkTwoZoneCtor H LkPersistMap.empty e4P 5 [hd, aSymP] s4)
    (hFrO : ∀ q c, rawOuter q = some c → q = tcSt ∨ q = pins ∨ ∀ mx, F_outer mx → q ∈ mx)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hRextEq : R_ext = bagAdd exBag (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hCsDen : csH ≠ 0#64 → ∃ e0, lkDecodeModel.den (H, AllocMap.empty) csH (.expr e0))
    (hRootsIn : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmF0 : F_rest mF0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)))
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hmEnv2 : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv2)
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2)
    (hMutEnv : v2EnvCacheMut envP mEnv mEnv2)
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m3)
    (hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64)
        (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX)
    (hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
        (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H'
        R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    let S_chk5 : Spec [i64, i64, i64, i64, i64] [i32] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
        lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_ac : Spec [i64, i64, i64] [i64] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_aw : Spec [i64, i64] [i64] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec lkNatFromU64Spec S_ml
    lkCps S_chk5 (rt, wctx, nbCtx, e, baMkNm, ())
      (fun (prfOk, ()) m4 =>
        if prfOk = 0#32 then Q (0#64, ()) m4
        else lkCps S_run5 (rt, wctx, nbCtx, ()) Q m4) m3 := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_keep : BitVec 64 → Nat := fun q => R_loc0 q + exBag q + rest q + R q
  have hBagEq : (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) =
      (fun p => R_tc0 p + rcFull R_env R_keep p) := by
    funext q; dsimp only [R_tc0, R_keep]; rw [hRextEq]; simp only [bagAdd, rcFull]; omega
  have hFrRest2 : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) := fun q c hq mx hmx =>
    plug_fr_replace_env (P := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
        dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mF0)
      (fun q' c' hq' mx' hmx' => hFrRest q' c' hq' mx'
        (sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0)
          (by fperm hmx' : (Eq mF0 ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
            dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mEnv)) mx') |> fun h => by fperm h))
      hEnvDom2 q c hq mx (by fperm hmx)
  let F_ext5 : Mem 64 → Prop :=
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
      (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    array64 singH [csH] ⋆
    univPinArrayMem pins pes ⋆ F_outer
  have hFrO5 : ∀ q c, rawOuter q = some c → q = tcSt ∨ ∀ mx, F_ext5 mx → q ∈ mx := fun q c hq => by
    rcases hFrO q c hq with rfl | rfl | hF
    · exact Or.inl rfl
    · right; intro mx hmx
      exact sep_mem_of_left (by dsimp only [F_ext5] at hmx; fperm hmx : (univPinArrayMem q pes ⋆
        _) mx)
        (fun _ hp => dn5_pins_base hPesPos hp)
    · right; intro mx hmx
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by dsimp only [F_ext5] at hmx; fperm hmx :
        (F_outer ⋆ _) mx)
      rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hF m1 h1))
  obtain ⟨shE, ⟨_, hShL⟩⟩ := hCsDen hcs0
  have hSubK : ∀ q, 0 < R_loc0 q + rcFull R_env R q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; unfold rcFull at hq; omega
  have hSubRestK : ∀ q, 0 < rest q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; omega
  have hCsRestPos : 0 < rest csH := hRootsIn csH (by
    unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hcs0]; simp; omega)
  refine ⟨hDisj3, v2Drv_nb5CheckProof_mr128 api ro (eE := eE) hB hrt0 htc0 hcs0 hba0 hRecAr
    (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) hDisjCO hFrO5 hFrRest2
    (by dsimp only; rw [← hBagEq]; exact hAlg) (by dsimp only; rw [← hBagEq]; exact hMpzR)
    hmEnv2 hCsWf hNgL hNgIdx hShL (TwoZoneReach.root (hSubRestK _ hCsRestPos))
    hBaL (TwoZoneReach.root (hSubRestK _ hBaRest))
    hSymL (heapReach_mono_root hSubK _ hRSym) hWL (heapReach_mono_root hSubK _ hRW)
    hPrfL (heapReach_mono_root hSubK _ hRPrf)
    hb0L (heapReach_mono_root hSubK _ hRb0) hb1L (heapReach_mono_root hSubK _ hRb1)
    hct0 hct1 hct2 hct3 hct4
    (fun mx hmx => ⟨lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
        cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆
        cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
        cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        univPinArrayMem pins pes ⋆ F_outer,
      by dsimp only [F_ext5] at hmx; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
         simp only [array64, sep_emp] at hmx; fperm hmx⟩)
    (by rw [hAextEq] at hm3; dsimp only [F_ext5]; fperm hm3)
    fun prfOk werr4 mvE4 mvV4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4 hle04 hleEnv04 hSt4 hB4
      hCs4 hNg4 hNgI4 hmEnv4 hEqE4 hDomE4 hDBE4 hDEA4 hPrfWerr hm4 hDisj4 => ?_⟩
  have hMut04 : v2EnvCacheMut envP mEnv mEnv4 := hEqE4 ▸ hMutEnv
  dsimp only
  let R_tc4 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p
  let R_ext4 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc4 rest)
  let A_ext4 : AllocMap := allocMapUnion cs4.bufLive rawOuter
  have hBag4 : (fun p => R_tc4 p + rcFull R_env R_keep p) =
      (fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q) := by
    funext q; dsimp only [R_tc4, R_ext4, R_keep]; simp only [bagAdd, rcFull]; omega
  rw [hBag4] at hSt4 hB4
  have hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) := hle04.anti (heapReach_mono_root hSubK)
  have hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) := hle04.anti (heapReach_mono_root hSubRestK)
  have hDomE04 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv4 :=
    fun q c hrb hq => hDomE4 q c hrb (hEnvDom2 q hq)
  by_cases hpk : prfOk = 0#32
  · rw [ite_eq_left hpk]
    exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
      (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 werr4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4
      hleMask04 hleEnv04 hleRestMask04 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask04 hMpzClRest)
      hSt4 hB4 hCs4 hNg4 hNgI4 hmEnv4 hMut04 hDomE04 hDBE4 hDEA4
        (by dsimp only [F_ext5] at hm4; fperm hm4)
  rw [ite_eq_right hpk]
  have hwerr40 : werr4 = 0#32 := hPrfWerr hpk; subst hwerr40
  let R_tot4 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q
  have hb0_4 := plug_liveNatIn_mono_on_mask hleMask04 hRb0 hb0L
  have hb1_4 := plug_liveNatIn_mono_on_mask hleMask04 hRb1 hb1L
  obtain ⟨fnPtr4, hAddr4, hCellRo4⟩ := kn5_table_fnCell_ro hTbl.1 hTbl.2
  have hFr4 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext4 A))
      (cell64 (nbCtx + 40#64) nbTrig ⋆
       cell64 (nbCtx + 24#64) tbl ⋆ cell64 nbTrig 0#64 ⋆
       cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
       cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
       (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv4 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE4 ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx4 ngIdx4 ⋆ cs4.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV4 ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 48#64) proofE ⋆
        cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 48#64) singH ⋆
        cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
        cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0)) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hr]) _ hmOrigWF
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl (hDomE04 q cr (by simp [allocMapUnion, hr]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
    | none =>
      rw [hr] at hq
      cases hae : A_ext4 q with
      | some cae =>
        dsimp only [A_ext4] at hae; unfold allocMapUnion at hae
        cases hcs : cs4.bufLive q with
        | some ccs =>
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (cs4.mem tcSt ⋆ _) mx)
          rw [← hu]
          exact plug_mem_union_iff.mpr (Or.inl
            (sfMemSafeCachesWf_extFramed (st := tcSt) hCs4 q ccs hcs m1 h1))
        | none =>
          rw [hcs] at hae
          rcases hFrO q cae hae with rfl | rfl | hF
          · exact sep_mem_of_left (by fperm hmx : (cell64 q rt ⋆ _) mx)
              (fun _ hc => dn5_cell64_base hc)
          · exact sep_mem_of_left (by fperm hmx : (univPinArrayMem q pes ⋆ _) mx)
              (fun _ hp => dn5_pins_base hPesPos hp)
          · obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
            rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hF m1 h1))
      | none =>
        rw [hae] at hq
        have hOld := hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) _ hmOrigWF
        rcases plug_mem_union_iff.mp hOld with hqW | hqEF
        · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
            (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ _) mx)
          rw [← huW', plug_whnfCtx_det hmW' hmW0]
          exact plug_mem_union_iff.mpr (Or.inl hqW)
        · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
          · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
            subst hmE'; rw [← huE']
            exact plug_mem_union_iff.mpr
              (Or.inl (hDomE04 q c (by simp [allocMapUnion, hr, hq]) hqE))
          · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
            subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  refine plug_nb5RunBin_ro_mr128 hΨNb hAddr4 hCellRo4 hDisj4 hfit hwLe hSt4 hB4 hFr4 hb0_4 hb1_4
    hEnc0 hEnc1
    (by dsimp only [F_ext5] at hm4; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm4
        fperm hm4)
    (fun H5 v0' v1' m5 hle45 hSt5 hB5 hm5 => by
      refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm5; fperm hm5,
        fun m6 hm6 => ?_⟩
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 := sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
        (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
      have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd, rcUnit]; simp; omega)) hNg4
      have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
        plug_heapLeOn_trans hleMask04
          ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp] at hq ⊢; omega))).anti fun _ h => heapReach_mask_iff.mp h)
      exact hRetZero 0#64 b0N b1N v0' v1' (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 1#32 H5 cs4
        R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m6 hleMask05 (plug_heapLeOn_trans hleEnv04 hleEnv45)
        hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hSt5 hB5 hCs5 hNg5 hNgI4 hmEnv5
        hMut04 hDomE04 hDBE4 hDEA4
        (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem
            fperm hm6))
    (fun outE H5 m5 outExpr hout0 hle45 hSt5 hB5 houtL houtG hm5 => by
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 := sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
        (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
      have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd, rcUnit]; simp; omega)) hNg4
      have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
        plug_heapLeOn_trans hleMask04
          ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp] at hq ⊢; omega))).anti fun _ h => heapReach_mask_iff.mp h)
      have hEq5 : rcAdd1 R_tot4 outE =
          (fun q => (R_loc0 q + R_ext4 q) +
            rcFull R_env (if outE = 0#64 then R else rcAdd1 R outE) q) := by
        rw [ite_eq_right hout0]; funext q; dsimp only [R_tot4]; simp only [rcAdd1, rcFull]; omega
      rw [hEq5] at hSt5 hB5
      obtain ⟨mExt5, hP5, hmE5⟩ := hPackNb 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 cs4 R_pin4 ngPfx4
        ngIdx4 pfxNm4 H5 m5 _ hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hCs5 hNg5 hNgI4
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; fperm hm5)
      exact hOut outE 0#32 H5 R_ext4 A_ext4 mEnv4 mExt5 m5 hleMask05
        (plug_heapLeOn_trans hleEnv04 hleEnv45) hSt5 hB5 hP5 hmEnv5 hMut04
        hDomE04 hDBE4 hDEA4 (fun h => absurd rfl h) (fun _ => ⟨outExpr, houtL, houtG⟩)
        (by fperm hmE5))

public section

/-- **Real-Driver Kissat Live Tier-2 (`lk_sf_v2_native_bin5_cb`) Total Safety
(`v2Drv_nb5Cb_mr128`):** matches `lkSfV2ModeVBlkInv` 1:1 on real `mv_kissat` over
`v2KissatExtInv` (allowing `blk = tcSt` and `pins` in `rawOuter`, ZERO `hΓ₀`!). -/
theorem v2Drv_nb5Cb_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mTbl mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H R_ext A_ext
      mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hDisjRo : m.inter ro.mem = ∅)
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H'
        R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 : Spec [i64, i64, i64, i64, i64] [i32] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
        (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
        S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_s3 : Spec [i64, i64, i64] [i32] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfCheckExprStd3SafeSpec xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_pi : Spec [i64, i64, i64, i64] [i32] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfVerifyEnvPinnedSafeSpec xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_chk5 : Spec [i64, i64, i64, i64, i64] [i32] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
        lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_ac : Spec [i64, i64, i64] [i64] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_aw : Spec [i64, i64] [i64] := fun xs m Q X => m.inter ro.mem = ∅ ∧
      lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
        xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m') X
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec lkNatFromU64Spec S_ml
    lkCps (lkSfV2NativeBin5CbSpec S_rec5 S_isBa S_s3 S_pi S_chk5 S_run5)
      (rt, wctx, e, nbCtx, ev, ()) Q m := by
  have hPlugSave := hPlug
  rcases hPlug with ⟨hTbl, hFrO, hMpzClRest, exBag, hits, misses, rej, mvEnv, mvEnvVer,
    tcCs, R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0,
    hCsWf, hNgL, hNgIdx, hMvDen, hCsDen, hRootsIn, hmExtBody⟩
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  dsimp only [lkCps]; unfold lkSfV2NativeBin5CbSpec; dsimp only
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt m (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR) hPlugSave hmEnv
      (v2EnvCacheMut_refl _ _) (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl) (fun h =>
        absurd rfl h) hm
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hnbCtx0 h; exact he0 h; exact hev0 h)]
  obtain ⟨evNm, hEvL⟩ : ∃ nm, LiveNameIn H ev nm := by
    have hE' := hMvDen.2.1; unfold OptDen at hE'
    cases hEq : mvM.evalWpName with
    | none => rw [hEq] at hE'; exact absurd hE' hev0
    | some nm => rw [hEq] at hE'; exact ⟨nm, hE'.2.2⟩
  have hmExtLift0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ F_rest) m := by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtBody) (by fperm hm : (Eq mExt ⋆ _) m)
    fperm h1
  obtain ⟨mF0, mRemF0, huF0, hdF0, hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hmExtLift0 :
    (F_rest ⋆ _) m)
  obtain ⟨mW0, mRemW0, huW0, hdW0, hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hmRemF0 :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mRemF0)
  have hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
    obtain ⟨mE0, _, huE0, _, hEqE0, _⟩ := sep_iff.mp (by fperm hmRemW0 : (Eq mEnv ⋆ _) mRemW0)
    subst hEqE0
    have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
      plug_mem_disj_not_both hdF0 hkF (by
        rw [← huW0, ← huE0]
        exact plug_mem_union_iff.mpr (Or.inr (plug_mem_union_iff.mpr (Or.inl hkE))))
    have hdWEF : mW0.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
      rcases plug_mem_union_iff.mp hkEF with hkE | hkF
      · exact plug_mem_disj_not_both hdW0 hkW (by
          rw [← huE0]; exact plug_mem_union_iff.mpr (Or.inl hkE))
      · exact plug_mem_disj_not_both hdF0 hkF (by
          rw [← huW0]; exact plug_mem_union_iff.mpr (Or.inl hkW))
    have h1 := sep_iff.mpr ⟨mW0, mEnv.union mF0, rfl, hdWEF, hmW0,
      sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
    fperm h1
  have hmExtLift : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none := fun p => by
    have h1 := sep_iff.mp (by fperm hmExtBody :
      (tcCs.mem tcSt ⋆ (cell64 tcSt rt ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ _)) mExt)
    obtain ⟨mC, mRestC, _, hdC, hC, hRestC⟩ := h1
    cases hcs : tcCs.bufLive p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases ho : rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        have h1' := sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf p c1 hcs mC hC
        have h2' : p ∈ mRestC := by
          rcases hFrO p c2 ho with rfl | rfl | hF
          · exact sep_mem_of_left (by fperm hRestC : (cell64 p rt ⋆ _) mRestC)
              (fun _ hc => dn5_cell64_base hc)
          · exact sep_mem_of_left (by fperm hRestC : (univPinArrayMem p pes ⋆ _) mRestC)
              (fun _ hp => dn5_pins_base (by omega) hp)
          · exact sep_mem_of_left (by fperm hRestC : (F_outer ⋆ _) mRestC) hF
        exact False.elim (plug_mem_disj_not_both hdC h1' h2')
  have hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64)
      (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' tcCs' R_pin' ngPfx' ngIdx' pfxNm' H' mX P_o
      hleRest hMpz' hCs' hNg' hNgI' hmX => by
    have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
    obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmXF :
      ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer) ⋆ (F_rest ⋆ P_o)) mX)
    have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
        lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
      plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
    refine ⟨mExt', ⟨hTbl, hFrO, hMpz', exBag, hits, misses, rej, mvE', mvV', tcCs', R_pin',
      ngPfx', ngIdx', pfxNm', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      w0, w1, w2, w3, w4, w5, w6, nbMrd, nbFl, nbRsv, rfl, rfl,
      hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
      hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0, hCs', hNg', hNgI',
      modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn,
      fun hne => let ⟨e0, hd0⟩ := hCsDen hne
        have hCsPos : 0 < rest csH := hRootsIn csH (by
          unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega)
        ⟨e0, hDenMono _ _ hCsPos hd0⟩,
      hRootsIn, hmE'⟩, by have h1 := sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩; fperm h1⟩
  have hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
      (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' mX
      hle hleEnv hleR hMpz' hA' hB' hCs' hNg' hNgI' hmEnv' hMut' hDom' hDBE' hDEA' hmX => by
      obtain ⟨mExt', hP', hmE'⟩ := hPackNb w0 w1 w2 w3 w4 w5 w6 mvE' mvV' cs' R_pin' ngPfx' ngIdx'
        pfxNm' H' mX _ hleR hMpz' hCs' hNg' hNgI' (by fperm hmX)
      exact hOut 0#64 werr' H' _ _ mEnv' mExt' mX hle hleEnv (by rw [ite_eq_left rfl]; exact hA')
        (by rw [ite_eq_left rfl]; exact hB') hP' hmEnv' hMut' hDom' hDBE' hDEA' (fun _ => rfl)
        (fun h => absurd rfl h) (by fperm hmE')
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨R0, hm0E⟩ := hmUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hm0E, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, _,
    by unfold lkSfNativeBinCtxMem at hmExtLift; fperm hmExtLift, ?_⟩
  have hnp0 : np ≠ 0#64 := fun h => by rw [h] at hnp1; exact absurd hnp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    · exact htcSt0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hnbTrig0 h
    · exact hsing0 h)]
  obtain ⟨mTr0, mRecRest, huTr0, hdTr0, hmTr0, hmRecRest⟩ := sep_iff.mp (by fperm hmExtLift :
    (lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆ _) m)
  obtain ⟨RroT, hmRoT⟩ := hTbl.2
  have hTblRo : ∃ Rro, (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ Rro) ro.mem :=
    ⟨RroT, sep_mono (P := Eq mTbl) (fun _ he => he ▸ hTbl.1) hmRoT⟩
  refine ⟨hDisjRo, v2Drv_nb5_recog_elim_keep ro
    ⟨nb0, nb1, nb2, nb3, nb4, nb5, nb6, sep_iff.mpr ⟨mTr0, mRecRest, huTr0, hdTr0, hmTr0, rfl⟩⟩ ?_⟩
  refine plug_nb5Recognize_ro_mr128 ro hTblRo hDisjRo hev0 hAlg hE hRE hEvL (by fperm hmExtLift)
    (fun w0 w1 w2 w3 w4 w5 w6 m1 _ hKeep1 _ => by
      obtain ⟨b0', b1', b2', b3', b4', b5', b6', hm1K⟩ := hKeep1
      have hm1' := sep_mono_r (fun _ he => he ▸ hmRecRest) hm1K
      dsimp only; rw [ite_eq_left rfl]
      exact hRetZero b0' b1' b2' b3' b4' b5' b6' mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx
        pfxNm mEnv m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
        (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
        hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _) (fun _ _ _ hq => hq)
        (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
        (by rw [hAextEq] at hm1'; fperm hm1'))
    (fun e1P e2P e3P e4P aSymP aWP proofE b0N b1N b0 b1 workCap n0 n1 aSymE aWE proofExpr m1
        hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW hPrfL hRPrf
        hct0 hct1 hct2 hct3 hct4 hm1Weak hKeep1 hDisj1 => by
      obtain ⟨b0', b1', b2', b3', b4', b5', b6', hm1K⟩ := hKeep1
      have hm1Eq := v2Drv_nb5_trig_vals_eq hm1K (by fperm hm1Weak)
      have hm1 := sep_mono_r (fun _ he => he ▸ hmRecRest) hm1Eq
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨0#64, 1#64, singH, _, by
        unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hm1; fperm hm1, ?_⟩
      rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
      refine ⟨csH, _, by
        rw [show singH + 0#64 * 8#64 = singH by bv_omega]; simp only [array64, sep_emp] at hm1
        fperm hm1, ?_⟩
      by_cases hcs0 : csH = 0#64
      · rw [ite_eq_left hcs0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
          (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hcs0]
      obtain ⟨hPesML, hPesIdx⟩ := kn5_pinsDen_idx pes mvM.pins hMvDen.2.2.2.2.2.2
      refine ⟨pins, np, pes.map Prod.fst, by simp [hpesLen], by omega, ?_⟩
      refine plug_nb5PinScan_mr128 ro hAlg hMpzClRest hPesML
        (fun j hj => ⟨hPesIdx j hj, kn5_pin_nm_in_roots hMvDen.2.2.2.2.2.2 hRootsIn hj⟩)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        fun baMkNm hba => ?_
      by_cases hba0 : baMkNm = 0#64
      · rw [ite_eq_left hba0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
          (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hba0]
      obtain ⟨baMkName, hBaL, hBaRest⟩ := hba.resolve_left hba0
      refine ⟨proofE, _, by unfold lkSfNativeBinTrigMem at hm1; fperm hm1, hDisj1, ?_⟩
      refine plug_checkExprStd3_noEnvCl hrt0 hAlg hmEnv hPrfL (by fperm hm1)
        fun stdOk m2 hm2 hDisj2 => ?_
      dsimp only
      by_cases hso : stdOk = 0#32
      · rw [ite_eq_left hso]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m2 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
          (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm2; fperm hm2)
      rw [ite_eq_right hso]
      refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; fperm hm2, hDisj2, ?_⟩
      refine plug_verifyEnvPinned_noEnvCl hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hAlg hmEnv
        (by fperm hm2)
        fun pinOk mEnv2 m3 hmEnv2 hEnvDom2 hMut2 hm3 hDisj3 => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv2
          m3 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv2 hMut2
          (fun q _ _ hq => hEnvDom2 q hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm3; fperm hm3)
      rw [ite_eq_right hpo]
      exact kn5_exec_mr128 api ro Ψ hΨNb hTbl hDisj3 hB hrt0 htcSt0 hcs0 hba0 (by omega) hRecAr
        hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW hPrfL hRPrf hBaL hBaRest
        hct0 hct1 hct2 hct3 hct4 hFrO hMpzClRest hRextEq hAextEq hCsWf hNgL hNgIdx hCsDen hRootsIn
        hDisjCO hDisjBE hDisjEA hmW0 hmF0 hmOrigWF hFrRest hmEnv2 hEnvDom2 hMut2 hAlg hMpzR
        (by fperm hm3) hPackNb hRetZero hOut)

end

private theorem kn5_whnfCtx_to_region96 {raw envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec
    64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64} {R : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP wcE wcC wcL dcE dcC dcL fuel0 werr
      uc pi cpi cenv cver ⋆ R) m) : (region raw 96 ⋆ R) m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
  have hc4 : ∀ (a : BitVec 64) (v : BitVec 32) {P : Mem 64 → Prop},
      (cell (t := i32) a v ⋆ P) m → (region a 4 ⋆ P) m := fun a v {_} h =>
    sep_mono (P := cell (t := i32) a v) (P' := region a 4)
      (fun _ h0 => ⟨scalarToBytes i32 v, rfl, h0.symm⟩) h
  have hc8 : ∀ (a : BitVec 64) (v : BitVec 64) {P : Mem 64 → Prop},
      (cell64 a v ⋆ P) m → (region a 8 ⋆ P) m := fun a v {_} h =>
    sep_mono (P := cell64 a v) (P' := region a 8)
      (fun _ h0 => ⟨scalarToBytes i64 v, rfl, h0.symm⟩) h
  have h1 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by have ha := hc4 (raw + 68#64) uc (by fperm hm)
        have hb := hc4 (raw + 64#64) werr (by fperm ha)
        rw [show raw + 64#64 + 4#64 = raw + 68#64 by bv_omega]; fperm hb)
  have h2 := FullWpBadHdr.sf_region_merge (a := raw + 72#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by have ha := hc4 (raw + 76#64) cpi (by fperm h1)
        have hb := hc4 (raw + 72#64) pi (by fperm ha)
        rw [show raw + 72#64 + 4#64 = raw + 76#64 by bv_omega]; fperm hb)
  have h3 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by rw [show raw + 64#64 + 8#64 = raw + 72#64 by bv_omega]; fperm h2)
  have h4 := FullWpBadHdr.sf_region_merge (a := raw + 80#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 88#64) cver (by fperm h3)
        have hb := hc8 (raw + 80#64) cenv (by fperm ha)
        rw [show raw + 80#64 + 8#64 = raw + 88#64 by bv_omega]; fperm hb)
  have h5 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 16) (n₂ := 16) (by decide)
    (by rw [show raw + 64#64 + 16#64 = raw + 80#64 by bv_omega]; fperm h4)
  have h6 := FullWpBadHdr.sf_region_merge (a := raw + 48#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 56#64) fuel0 (by fperm h5)
        have hb := hc8 (raw + 48#64) dcL (by fperm ha)
        rw [show raw + 48#64 + 8#64 = raw + 56#64 by bv_omega]; fperm hb)
  have h7 := FullWpBadHdr.sf_region_merge (a := raw + 48#64) (n₁ := 16) (n₂ := 32) (by decide)
    (by rw [show raw + 48#64 + 16#64 = raw + 64#64 by bv_omega]; fperm h6)
  have h8 := FullWpBadHdr.sf_region_merge (a := raw + 32#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 40#64) dcC (by fperm h7)
        have hb := hc8 (raw + 32#64) dcE (by fperm ha)
        rw [show raw + 32#64 + 8#64 = raw + 40#64 by bv_omega]; fperm hb)
  have h9 := FullWpBadHdr.sf_region_merge (a := raw + 32#64) (n₁ := 16) (n₂ := 48) (by decide)
    (by rw [show raw + 32#64 + 16#64 = raw + 48#64 by bv_omega]; fperm h8)
  have h10 := FullWpBadHdr.sf_region_merge (a := raw + 16#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 24#64) wcL (by fperm h9)
        have hb := hc8 (raw + 16#64) wcC (by fperm ha)
        rw [show raw + 16#64 + 8#64 = raw + 24#64 by bv_omega]; fperm hb)
  have h11 := FullWpBadHdr.sf_region_merge (a := raw + 16#64) (n₁ := 16) (n₂ := 64) (by decide)
    (by rw [show raw + 16#64 + 16#64 = raw + 32#64 by bv_omega]; fperm h10)
  have h12 := FullWpBadHdr.sf_region_merge (a := raw) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 8#64) wcE (by fperm h11)
        have hb := hc8 raw envP (by fperm ha)
        fperm hb)
  have h13 := FullWpBadHdr.sf_region_merge (a := raw) (n₁ := 16) (n₂ := 80) (by decide)
    (by fperm h12)
  simpa using h13

public section

/-- **Real-Driver Full 3-Tier `lk_sf_v2_accel_cb` Closure (`v2Drv_accelCb_kissat_live_safe`,
ZERO 25-`.Has`, ZERO `hΓ₀`, ZERO `hJitExec`!):**
plugs `sfCanonΓ2Plain_has_kissatCb_all25` directly into `sfV2AccelCbEnv_has_accel_cb_kissat_mr128`
on Pass-1 `sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro`! -/
theorem v2Drv_accelCb_kissat_live_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mTbl mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H R_ext A_ext
      mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ p a b xs m P E →
      Ψ p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hDisjRo : m.inter ro.mem = ∅)
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook H' R_ext'
        A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have hd : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepCost hd) minFloor) hB
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    sfCanonΓ2Plain_has_kissatCb_all25 api ro h2step
  apply sfV2AccelCbEnv_has_accel_cb_kissat_safe ro Ψ _ hxb hΨM hPresPlain hMonoPlain hPresΨ
    hCkM hDqM hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hInc hDec hNat hNil hApp hMc hMkLit
  dsimp only [lkSfV2AccelCbSpec]
  have hPlugCells : ∀ {Hx Rx Ax mEx},
      v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook Hx Rx Ax mEx →
      actx ≠ 0#64 ∧ mctx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
      ∃ (u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆
         lkSfHookCfgMem hkCfg rsl ev pins np ⋆
         lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆ R0) mEx := fun hP => by
    rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      u8, u9, u10, u11, u12, _, _, _, _, _, _, _, nbMrd, nbFl, nbRsv, _, _,
      hActx, _, hHk, _, hMctx, _, hNb, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    refine ⟨hActx, hMctx, hHk, hNb, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
      _, by unfold lkSfV2AccelCtxMem at hmE; framecalc using hmE⟩
  obtain ⟨hActx0, hMctx0, hHkCfg0, hNbCtx0, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
    Ract0, hmAct0⟩ := hPlugCells hPlug
  have hm0Cells := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmAct0) (by fperm hm : (Eq mExt ⋆ _) m)
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hActx0 h; exact he0 h)]
  refine ⟨nbCtx, _, by fperm hm0Cells, ?_⟩
  rw [ite_eq_right hNbCtx0]
  -- Tier 1 (`lk_sf_v2_native_bin_cb`): immediate zero-mutation miss on `sbaH = 0#64`!
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup0, hmRup0⟩ := hmUp0
  dsimp only [lkCps, lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hNbCtx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, 0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv, _,
    by fperm hm0Cells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  -- Check `werr = 0#32`, then enter Tier 2 (`v2Kissat_nb5Cb_mr128`)!
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨mctx, _, by fperm hm0Cells, ?_⟩; rw [ite_eq_right hMctx0]
  refine ⟨hkCfg, _, by unfold lkSfModeVCtxMem at hm0Cells; fperm hm0Cells, ?_⟩
  rw [ite_eq_right hHkCfg0]
  refine ⟨nbCtx, ev, _, by unfold lkSfHookCfgMem at hm0Cells; fperm hm0Cells, ?_⟩
  refine v2Drv_nb5Cb_mr128 api ro Ψ hΨNb hB hrt0 hwctx0 he0 hRecAr hPlug hmEnv
    hDisjBE hDisjEA hFrRest hDisjRo hAlg hMpzR hE hRE hm
    fun res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02 hAlg2 hMpz2 hPlug2 hmEnv2 hMut02
      hDom02
      hDBE2 hDEA2 hWerr2 hRes2 hm2 => ?_
  dsimp only
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
  by_cases h2done : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2done]
    exact hOut res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02 hAlg2 hMpz2 hPlug2 hmEnv2
      hMut02 hDom02 hDBE2 hDEA2 hWerr2 hRes2 hm2
  rw [ite_eq_right h2done]
  have ⟨hr50, hw20⟩ := not_or.mp h2done
  have hr5eq : res5 = 0#64 := Classical.not_not.mp hr50
  have hw2eq : werr2 = 0#32 := Classical.not_not.mp hw20
  subst hr5eq; subst hw2eq; rw [ite_eq_left rfl] at hAlg2 hMpz2
  -- Tier 3 (`lk_sf_v2_mode_v_cb`): immediate zero-mutation miss on `pm = 0#64`!
  obtain ⟨_, _, _, _, u8', u9', u10', u11', u12', _, _, _, Ract2, hmAct2⟩ := hPlugCells hPlug2
  have hm2Cells := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmAct2)
    (by fperm hm2 : (Eq mExt2 ⋆ _) m2)
  refine ⟨mctx, _, by fperm hm2Cells, ?_⟩; rw [ite_eq_right hMctx0]
  have hmUp2 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m2 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE2⟩, _, _⟩ := hmEnv2
    unfold lkEnvStructMem at hmE2
    have h1 := sep_mono (P := Eq mEnv2) (fun _ hx => hx ▸ hmE2) (by fperm hm2 : (Eq mEnv2 ⋆ _) m2)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup2, hmRup2⟩ := hmUp2
  dsimp only [lkCps, lkSfModeVCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hMctx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup2, by rw [ite_eq_right henv0]; exact hmRup2, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, hkCfg, mvTrig, 0#64, 0#64, 0#64, csH, pExec, u8', u9', u10', u11', u12', _,
    by fperm hm2Cells, ?_⟩
  rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  exact hOut 0#64 0#32 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02
    (by rw [ite_eq_left rfl]; exact hAlg2)
    (by rw [ite_eq_left rfl]; exact hMpz2) hPlug2 hmEnv2 hMut02 hDom02 hDBE2 hDEA2 (fun _ => rfl)
    (fun h => absurd rfl h) hm2

/-- **Real-Driver MR 128 Live Kissat `SfMemSafeAccelReachExtOk` Discharge
(`sfMemSafeAccelReachExtOk_v2Drv_kissat_live`, ZERO 25-`.Has`, ZERO `hΓ₀`, ZERO `hJitExec`!):**
connects REAL compiled `sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain ... ro) "lk_sf_v2_accel_cb"`
directly to MR 128's `lkCpp0TryReduceAccelGatedSpec Ψ` over real-driver `v2KissatExtInv`! -/
theorem sfMemSafeAccelReachExtOk_v2Drv_kissat_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev csH pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {mTbl : Mem 64} {F_outer : Mem 64 → Prop}
    (hM0 : cfg.M = 0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hHk0 : cfg.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hEP : ∀ mA mB, cfg.envMemPin mA → v2EnvCacheMut cfg.envP mA mB → cfg.envMemPin mB :=
      by intro _ _ h _; exact h) :
    SfMemSafeAccelReachExtOk cfg Ψ rawBase
      (v2KissatExtInv ro cfg.rt cfg.pool cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx
        nbTrig nbCtx pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer
        0#32) := by
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have hd : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepCost hd) minFloor) hB
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    sfCanonΓ2Plain_has_kissatCb_all25 api ro h2step
  refine ⟨fun H R_ext A_ext mExt hExt =>
    let ⟨hits, misses, rej, F_ext, hm, hRep⟩ := v2KissatExtInv_hooks hExt
    ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, F_ext, hm,
      fun rj' mExt' hm' => hRep 0#32 hits misses rj' mExt' hm'⟩, ?_⟩
  intro H R_loc0 R_ext R A_ext A raw e eE fuel0 mExt mEnv F_rest m Q
  dsimp only
  intro hExt hmEnv hDisjBE _ hDisjEA hFrNoExt _ hwf hnd hmd hmpz hmpzLe hB0 hcsSz hrc hLive
    he hRe hm hQ
  obtain ⟨hits, misses, rej, F_ext, hmExt, hRepExt⟩ := v2KissatExtInv_hooks hExt
  have hmH : (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m := by
    have h0 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExt) (by fperm hm); fperm h0
  have hRet0 : ∀ hi' mi' rj' m',
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
          0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m' → Q (0#64, ()) m' :=
    fun hi' mi' rj' m' hm' => by
      obtain ⟨mE', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm' :
        ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext) ⋆ _) m')
      refine hQ 0#64 H R_ext A_ext mE' mEnv m' fuel0 0#32 cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
        cfg.envP cfg.envVer 0#32 1#32 1#32 (LkHeapLeOn.refl _ _) (Nat.le_refl _)
        (fun _ => rfl) (hRepExt 0#32 hi' mi' rj' mE' hmE') hmEnv (fun _ _ _ hq => hq) hDisjBE
        hDisjEA hwf hnd hmd hmpz hmpzLe (by simpa using hB0) hcsSz (by simpa using hrc)
        (by simpa using hLive) (fun h => absurd rfl h) ?_
      have h0 := sep_iff.mpr ⟨mE', mR', hu', hd', rfl, hmR'⟩; fperm h0
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
    ite_eq_right hHk0]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmH, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact hCb0 h; cases h; exact h rfl)]
  have hExprProps : ∀ {Hx : LkHeapMap} {p : BitVec 64} {ex : LkExpr}, LiveExprIn Hx p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := fun hex =>
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.1⟩
  have heP := hExprProps he
  rw [ite_eq_right (by rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h)]
  have hinv : LkLiveHeapInv cfg.rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgrE : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgrE]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrE]
  have htag5Eq : eHdr.tag = 5#8 := Classical.not_not.mp htag5
  have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
      (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
    have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
      intro t objs sc ht hc
      obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
      have hEq := leanObjHdr_tag_det (by fperm hmH') (by fperm hmED)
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
  rw [ite_eq_right (by rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h)]
  obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
  refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
  by_cases hgrA : lkDataIsGround a.data = false
  · rw [ite_eq_left hgrA]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrA]; intro m1 hm1
  obtain ⟨mExt1, mRest1, hu1, hd1, hmExt1, hmRest1⟩ := sep_iff.mp (by fperm hm1 :
    ((lkAccelHooksMem cfg.hooks pAccelCb actx 1#32 1#32 hits misses rej ⋆ F_ext) ⋆ _) m1)
  have hPlug1 := hRepExt 1#32 hits misses rej mExt1 hmExt1
  have hm1Pack : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ Eq mExt1 ⋆ F_rest) m1 := by
    have h0 := sep_iff.mpr ⟨mExt1, mRest1, hu1, hd1, rfl, hmRest1⟩; fperm h0
  by_cases hraw0 : raw = 0#64
  · apply hCb; intro _
    apply sfV2AccelCbEnv_has_accel_cb_kissat_safe ro Ψ_inner _ hxb hΨM hPresPlain hMonoPlain
      hPresΨ hCkM hDqM hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd
      hChk hDeq hInc hDec hNat hNil hApp hMc hMkLit
    dsimp only [lkSfV2AccelCbSpec]; rw [ite_eq_left (Or.inr (Or.inl hraw0))]
    refine ⟨pAccelCb, actx, 1#32, 1#32, hits, misses, rej, _, hm1, ?_⟩
    rw [ite_eq_left rfl, ite_eq_left hraw0]; exact hRet0 hits (misses + 1#64) rej
  have hFrWctx : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest) := fun q c hq mx hmx =>
    hFrNoExt q c hq mx (by
      have h1 := kn5_whnfCtx_to_region96 (R := Eq mEnv ⋆ F_rest) (by fperm hmx); fperm h1)
  have hAlg0 : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q) := by
    rw [← hM0]; exact ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hRE0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRe
  apply hCb; intro hDisjRo
  refine v2Drv_accelCb_kissat_live_safe api ro Ψ_inner hΨM hΨNb hCkM hDqM hB cfg.rtNe hraw0 heP.1
    cfg.recArityLt hPlug1 hmEnv.1 hDisjBE hDisjEA hFrWctx hPresPlain hMonoPlain hPresΨ hDisjRo
    hAlg0 hB0 he hRE0 hm1Pack
    fun rawR werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02 hAlg2 hMpz2 hPlug2 hmEnv2 hMut02
      hDom02
      hDBE2 hDEA2 hWerr2 hRes2 hm2 => ?_
  obtain ⟨hits2, misses2, rej2, F_ext2, hmExt2, hRepExt2⟩ := v2KissatExtInv_hooks hPlug2
  have hm2H : (lkAccelHooksMem cfg.hooks pAccelCb actx 1#32 1#32 hits2 misses2 rej2 ⋆
      (F_ext2 ⋆ LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr2
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv2 ⋆ F_rest)) m2 := by
    have h0 := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmExt2) (by fperm hm2); fperm h0
  refine ⟨pAccelCb, actx, 1#32, 1#32, hits2, misses2, rej2, _, hm2H, ?_⟩
  have hFinish : ∀ hi' mi' rj' m3,
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext2 ⋆ LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr2
          0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv2 ⋆ F_rest)) m3 → Q (rawR, ()) m3 :=
    fun hi' mi' rj' m3 hm3 => by
      obtain ⟨mE3, mR3, hu3, hd3, hmE3, hmR3⟩ := sep_iff.mp (by fperm hm3 :
        ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext2) ⋆ _) m3)
      have hAlg2M : LkAlgHeapInvLe cfg.M H2 (fun q => (R_loc0 q + R_ext2 q) +
          rcFull cfg.R_env (if rawR = 0#64 then R else rcAdd1 R rawR) q) := by
        rw [hM0]; exact hAlg2
      refine hQ rawR H2 R_ext2 A_ext2 mE3 mEnv2 m3 fuel0 werr2 cfg.envP 0#64 0#64 0#64 0#64 0#64
        0#64 cfg.envP cfg.envVer 0#32 1#32 1#32 hle02 (Nat.le_refl _) hWerr2
        (hRepExt2 0#32 hi' mi' rj' mE3 hmE3)
        ⟨hmEnv2, hEP mEnv mEnv2 hmEnv.2.1 hMut02, cfg.heapEnvPin_mono hleEnv02 hmEnv.2.2⟩
        (fun q c hr hq => hDom02 q c (by simp [allocMapUnion, hr]) hq) hDBE2 hDEA2
        hAlg2M.1 hAlg2M.2.1 hAlg2M.2.2.1 hAlg2M.2.2.2.1 hAlg2M.2.2.2.2.1 hMpz2
        hAlg2M.2.2.2.2.2.1 hAlg2M.2.2.2.2.2.2.1 hAlg2M.2.2.2.2.2.2.2
        (fun h => let ⟨outE, hl, _⟩ := hRes2 h; ⟨outE, hl⟩) ?_
      have h0 := sep_iff.mpr ⟨mE3, mR3, hu3, hd3, rfl, hmR3⟩; fperm h0
  by_cases hr0 : rawR = 0#64
  · rw [ite_eq_left hr0, ite_eq_right hraw0]
    refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2H; fperm hm2H, ?_⟩
    by_cases hw0 : werr2 = 0#32
    · rw [ite_eq_left hw0]; exact fun m3 hm3 => hr0 ▸ hFinish hits2 (misses2 + 1#64) rej2 m3 hm3
    · rw [ite_eq_right hw0]; exact fun m3 hm3 => hr0 ▸ hFinish hits2 misses2 rej2 m3 hm3
  rw [ite_eq_right hr0]
  obtain ⟨outE, houtL, houtG⟩ := hRes2 hr0
  have houtP := hExprProps houtL
  rw [ite_eq_right (by rw [houtP.2]; decide)]
  have hinv2 : LkLiveHeapInv cfg.rt H2 m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hAlg2.2.2.2.2.2.1
  obtain ⟨rHdr, Rr, hmRD⟩ := lkLiveHeapInv_extract_expr_data hinv2 houtL
  refine ⟨rHdr, outE.data, ⟨Rr, hmRD⟩, ?_⟩
  rw [ite_eq_right (by rw [houtG]; decide)]
  exact hFinish (hits2 + 1#64) misses2 rej2

end

#assert_std3 v2Drv_nb5CheckProof_mr128
#assert_std3 v2Drv_nb5Cb_mr128
#assert_std3 v2Drv_accelCb_kissat_live_safe
#assert_std3 sfMemSafeAccelReachExtOk_v2Drv_kissat_live

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbNb5
