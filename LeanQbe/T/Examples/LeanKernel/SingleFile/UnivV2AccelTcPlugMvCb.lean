/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugStd3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Live Mode-V Callback Bridge (`SingleFile/UnivV2AccelTcPlugMvCb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) MR 128 live Mode-V callback proofs:

1. `plug_mkExpectedCsType_mr128`: builds expected Mode-V `cs_within`/`cs` type over MR 128 heap.
2. `plug_modeVRunJit_mr128`: executes MR 128 JIT contract (`hJitExec`) and builds `Res.ok`/`Prod`.
3. `plug_modeVCb_mr128`: full live hit/miss `lk_sf_v2_mode_v_cb` total safety over
   `SfV2AccelPlugExtInv` + MR 128 `LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugMvCb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkEnvStructMem lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState (SpecMono lkCps lkCps_mono lkTcEnvVerTag)
open Accel.Hook.Spec Accel.Hook.ProofGateSpec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpL2Api NativeBinCb NativeBinWpCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivModeVTotalSafeGates (lkDataIsGround_lit lkDataIsGround_app)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec)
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
open UnivMpzBoundLePart1 UnivMpzBoundLePart2
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeBase (SfV2RootsIn lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeModeVWp (lkSfV2ModeVCheckProofSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "architecture-independence violation: imported {arch}"

private theorem mv_pin_ci_in_roots {H : LkHeapMap} {rsl ev roH pm cw cs : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {roots : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (h : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    {pe : PinEntryTuple} (hmem : pe ∈ pes) : 0 < roots pe.2.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hlen := hPins.1
  have hne : (pes[i]'hi).2.1 ≠ 0#64 := (hPins.2 i hi (by omega)).2.1
  exact h _ (by
    unfold sfModeVRootsBag
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right ((bagOfPins_pos_of_getElem hi).2 hne)))))))

private theorem mv_mkCsApp3_mr128 {M : Nat} {rt head trig progN inN scrL : BitVec 64}
    {headE : LkExpr} {nP nI : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext (cell64 (trig + 8#64) progN ⋆ cell64 (trig + 16#64) inN ⋆
      cell64 (trig + 24#64) scrL ⋆ F))
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hHead : LiveExprIn H head headE) (hRHead : HeapReach H (rcSupp R) head)
    (hProg : LiveNatIn H progN nP) (hRProg : HeapReach H (rcSupp R) progN)
    (hIn : LiveNatIn H inN nI) (hRIn : HeapReach H (rcSupp R) inN)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell64 (trig + 8#64) progN ⋆ cell64 (trig + 16#64) inN ⋆
      cell64 (trig + 24#64) scrL ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 (trig + 8#64) progN ⋆ cell64 (trig + 16#64) inN ⋆
        cell64 (trig + 24#64) scrL ⋆ F) m' →
      (r ≠ 0#64 → ∃ eOut, LiveExprIn H' r eOut) → Q (r, ()) m') :
    lkCps (lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkNatFromU64Spec lkExprMkAppExtSpec)
      (rt, head, trig, ()) Q m := by
  dsimp only [lkCps, lkSfMkCsApp3Spec]
  refine ⟨progN, _, by fperm hm, ?_⟩
  refine lkAlgLe_inc hSt (plug_liveNat_liveObjAt hProg) (by fperm hm) fun m1 hle1 hSt1 hm1 => ?_
  have hB1 : LkHeapMpzBoundWfOnReach (H.incAtN progN 1) (rcSupp (rcAdd1 R progN)) :=
    plug_inc_mpzOnReach hB ⟨hle1, plug_incAtN_sub H progN⟩ hRProg
  refine ⟨progN, _, by fperm hm1, ?_⟩
  refine plug_mkNatLit_mr128 hFr hSt1 hB1 (liveNatIn_mono hle1 hProg) (by fperm hm1)
    fun eP H2 m2 hle2 hSt2 hB2 hm2 heP => ?_
  have hle02 := plug_heapLeOn_trans hle1.to_on hle2
  dsimp only
  by_cases hp0 : eP = 0#64
  · rw [ite_eq_left hp0]; subst hp0; rw [ite_eq_left rfl] at hSt2 hB2
    exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hSt2)
      (by rw [ite_eq_left rfl]; exact hB2) (by fperm hm2) fun h => absurd rfl h
  rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hSt2 hB2
  obtain ⟨hle12, hePL⟩ := heP hp0
  have hle02s : H ⊆_heap H2 := hle1.trans hle12
  have hIn2 : LiveNatIn H2 inN nI := liveNatIn_mono hle02s hIn
  have hRIn2 : HeapReach H2 (rcSupp (rcAdd1 R eP)) inN :=
    heapReach_mono_root (rcSupp_sub_add1 R eP) _ (plug_heapReach_mono_on hle02s.to_on hRIn)
  refine ⟨inN, _, by fperm hm2, ?_⟩
  refine lkAlgLe_inc hSt2 (plug_liveNat_liveObjAt hIn2) hm2 fun m3 hle3 hSt3 hm3 => ?_
  have hB3 := plug_inc_mpzOnReach hB2 ⟨hle3, plug_incAtN_sub H2 inN⟩ hRIn2
  refine ⟨inN, _, by fperm hm3, ?_⟩
  refine plug_mkNatLit_mr128 hFr hSt3 hB3 (liveNatIn_mono hle3 hIn2) hm3
    fun eI H4 m4 hle4 hSt4 hB4 hm4 heI => ?_
  have hle03s : H ⊆_heap H2.incAtN inN 1 := hle02s.trans hle3
  dsimp only
  by_cases hi0 : eI = 0#64
  · rw [ite_eq_left hi0]; subst hi0; rw [ite_eq_left rfl] at hSt4 hB4
    refine lkAlgLe_dec hFr hSt4 hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
    have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
      plug_heapLeOn_trans hle03s.to_on (hle4.anti (heapReach_mono_root (rcSupp_sub_add1 R eP)))
    have hB5 := plug_sub_mpzOnReach hB4 hle5 hsub5 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eP p hp)
    exact hQ 0#64 H5 m5 (plug_heapLeOn_trans hle04 hle5) (by rw [ite_eq_left rfl]; exact hSt5)
      (by rw [ite_eq_left rfl]; exact hB5) (by fperm hm5) fun h => absurd rfl h
  rw [ite_eq_right hi0]; rw [ite_eq_right hi0] at hSt4 hB4
  obtain ⟨hle34, heIL⟩ := heI hi0
  have hle04s : H ⊆_heap H4 := hle03s.trans hle34
  refine ⟨scrL, _, by fperm hm4, ?_⟩
  refine plug_natFromU64_mr128 hSt4 hB4 hm4 fun scrN H5 m5 hle5 hSt5 hB5 hm5 hscrN => ?_
  dsimp only
  by_cases hs0 : scrN = 0#64
  · rw [ite_eq_left hs0]; subst hs0; rw [ite_eq_left rfl] at hSt5 hB5
    refine lkAlgLe_dec hFr hSt5 hm5 fun _ H6 m6 hle6 hsub6 hSt6 hm6 => ?_
    have hB6 := plug_sub_mpzOnReach hB5 hle6 hsub6 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R eP) eI p hp)
    refine lkAlgLe_dec hFr hSt6 hm6 fun _ H7 m7 hle7 hsub7 hSt7 hm7 => ?_
    have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
      plug_heapLeOn_trans hle04s.to_on (hle5.anti (heapReach_mono_root fun q hq =>
        rcSupp_sub_add1 (rcAdd1 R eP) eI q (rcSupp_sub_add1 R eP q hq)))
    have hle06 := plug_heapLeOn_trans hle05 (hle6.anti (heapReach_mono_root (rcSupp_sub_add1 R eP)))
    have hB7 := plug_sub_mpzOnReach hB6 hle7 hsub7 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eP p hp)
    exact hQ 0#64 H7 m7 (plug_heapLeOn_trans hle06 hle7) (by rw [ite_eq_left rfl]; exact hSt7)
      (by rw [ite_eq_left rfl]; exact hB7) (by fperm hm7) fun h => absurd rfl h
  rw [ite_eq_right hs0]; rw [ite_eq_right hs0] at hSt5 hB5
  have hscrNL := hscrN hs0
  have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
    plug_heapLeOn_trans hle04s.to_on (hle5.anti (heapReach_mono_root fun q hq =>
      rcSupp_sub_add1 (rcAdd1 R eP) eI q (rcSupp_sub_add1 R eP q hq)))
  refine plug_mkNatLit_mr128 hFr hSt5 hB5 hscrNL hm5 fun eS H6 m6 hle6 hSt6 hB6 hm6 heS => ?_
  have hle06 : LkHeapLeOn (HeapReach H (rcSupp R)) H H6 :=
    plug_heapLeOn_trans hle05 (hle6.anti (heapReach_mono_root fun q hq =>
      rcSupp_sub_add1 (rcAdd1 R eP) eI q (rcSupp_sub_add1 R eP q hq)))
  dsimp only
  by_cases hes0 : eS = 0#64
  · rw [ite_eq_left hes0]; subst hes0; rw [ite_eq_left rfl] at hSt6 hB6
    refine lkAlgLe_dec hFr hSt6 hm6 fun _ H7 m7 hle7 hsub7 hSt7 hm7 => ?_
    have hB7 := plug_sub_mpzOnReach hB6 hle7 hsub7 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R eP) eI p hp)
    refine lkAlgLe_dec hFr hSt7 hm7 fun _ H8 m8 hle8 hsub8 hSt8 hm8 => ?_
    have hle07 := plug_heapLeOn_trans hle06 (hle7.anti (heapReach_mono_root (rcSupp_sub_add1 R eP)))
    have hB8 := plug_sub_mpzOnReach hB7 hle8 hsub8 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eP p hp)
    exact hQ 0#64 H8 m8 (plug_heapLeOn_trans hle07 hle8) (by rw [ite_eq_left rfl]; exact hSt8)
      (by rw [ite_eq_left rfl]; exact hB8) (by fperm hm8) fun h => absurd rfl h
  rw [ite_eq_right hes0]; rw [ite_eq_right hes0] at hSt6 hB6
  obtain ⟨hle56, heSL⟩ := heS hes0
  have hle46 : LkHeapLeOn (HeapReach H4 (rcSupp (rcAdd1 (rcAdd1 R eP) eI))) H4 H6 :=
    plug_heapLeOn_trans hle5 (hle56.to_on.anti (heapReach_mono_root (rcSupp_sub_add1 _ scrN)))
  have hHd6 : LiveExprIn H6 head headE :=
    liveExprIn_mono_on hle06 (heapClosed_reach H _) hRHead hHead
  have hRHd6 : HeapReach H6 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R eP) eI) eS)) head :=
    heapReach_mono_root (fun q hq =>
      rcSupp_sub_add1 _ eS q (rcSupp_sub_add1 _ eI q (rcSupp_sub_add1 R eP q hq))) _
      (plug_heapReach_mono_on hle06 hRHead)
  refine lkAlgLe_inc hSt6 (plug_liveExpr_liveObjAt hHd6) hm6 fun m7 hle7 hSt7 hm7 => ?_
  have hB7 := plug_inc_mpzOnReach hB6 ⟨hle7, plug_incAtN_sub H6 head⟩ hRHd6
  have hle07 : LkHeapLeOn (HeapReach H (rcSupp R)) H (H6.incAtN head 1) :=
    plug_heapLeOn_trans hle06 hle7.to_on
  have hSw1 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eP) eI) eS) head =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eI) eS) head) eP := by
    funext q; simp only [rcAdd1]; omega
  have hePL6 : LiveExprIn H6 eP _ :=
    liveExprIn_mono_on hle46 (heapClosed_reach H4 _)
      (TwoZoneReach.root (rcSupp_sub_add1 _ eI _ (rcAdd1_self_pos R eP)))
      (liveExprIn_mono (hle3.trans hle34) hePL)
  have heIL6 : LiveExprIn H6 eI _ :=
    liveExprIn_mono_on hle46 (heapClosed_reach H4 _)
      (TwoZoneReach.root (rcAdd1_self_pos (rcAdd1 R eP) eI)) heIL
  refine plug_mkApp_mr128 hFr (hSw1 ▸ hSt7) (hSw1 ▸ hB7) (liveExprIn_mono hle7 hHd6)
    (liveExprIn_mono hle7 hePL6) hm7 fun a1 H8 m8 hle8 hSt8 hB8 hm8 ha1 => ?_
  dsimp only
  by_cases ha10 : a1 = 0#64
  · rw [ite_eq_left ha10]; subst ha10; rw [ite_eq_left rfl] at hSt8 hB8
    refine lkAlgLe_dec hFr hSt8 hm8 fun _ H9 m9 hle9 hsub9 hSt9 hm9 => ?_
    have hB9 := plug_sub_mpzOnReach hB8 hle9 hsub9 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R eI) eS p hp)
    refine lkAlgLe_dec hFr hSt9 hm9 fun _ H10 m10 hle10 hsub10 hSt10 hm10 => ?_
    have hB10 := plug_sub_mpzOnReach hB9 hle10 hsub10 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eI p hp)
    have hle08 : LkHeapLeOn (HeapReach H (rcSupp R)) H H8 :=
      plug_heapLeOn_trans hle07 (hle8.anti (heapReach_mono_root fun q hq =>
        rcSupp_sub_add1 _ eS q (rcSupp_sub_add1 R eI q hq)))
    have hle09 := plug_heapLeOn_trans hle08 (hle9.anti (heapReach_mono_root (rcSupp_sub_add1 R eI)))
    exact plug_dec1_noop (hQ 0#64 H10 m10 (plug_heapLeOn_trans hle09 hle10)
      (by rw [ite_eq_left rfl]; exact hSt10) (by rw [ite_eq_left rfl]; exact hB10) (by fperm hm10)
      fun h => absurd rfl h)
  rw [ite_eq_right ha10]; rw [ite_eq_right ha10] at hSt8 hB8
  obtain ⟨hle78, ha1L⟩ := ha1 ha10
  have hle08 : LkHeapLeOn (HeapReach H (rcSupp R)) H H8 :=
    plug_heapLeOn_trans hle07 hle78.to_on
  have hSw2 : rcAdd1 (rcAdd1 (rcAdd1 R eI) eS) a1 = rcAdd1 (rcAdd1 (rcAdd1 R eS) a1) eI := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFr (hSw2 ▸ hSt8) (hSw2 ▸ hB8) ha1L
    (liveExprIn_mono (hle7.trans hle78) heIL6) hm8
    fun a2 H9 m9 hle9 hSt9 hB9 hm9 ha2 => ?_
  dsimp only
  by_cases ha20 : a2 = 0#64
  · rw [ite_eq_left ha20]; subst ha20; rw [ite_eq_left rfl] at hSt9 hB9
    refine lkAlgLe_dec hFr hSt9 hm9 fun _ H10 m10 hle10 hsub10 hSt10 hm10 => ?_
    have hB10 := plug_sub_mpzOnReach hB9 hle10 hsub10 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eS p hp)
    have hle09 : LkHeapLeOn (HeapReach H (rcSupp R)) H H9 :=
      plug_heapLeOn_trans hle08 (hle9.anti (heapReach_mono_root (rcSupp_sub_add1 R eS)))
    exact plug_dec1_noop (plug_dec1_noop (hQ 0#64 H10 m10 (plug_heapLeOn_trans hle09 hle10)
      (by rw [ite_eq_left rfl]; exact hSt10) (by rw [ite_eq_left rfl]; exact hB10) (by fperm hm10)
      fun h => absurd rfl h))
  rw [ite_eq_right ha20]; rw [ite_eq_right ha20] at hSt9 hB9
  obtain ⟨hle89, ha2L⟩ := ha2 ha20
  have hle09 : LkHeapLeOn (HeapReach H (rcSupp R)) H H9 :=
    plug_heapLeOn_trans hle08 hle89.to_on
  have hSw3 : rcAdd1 (rcAdd1 R eS) a2 = rcAdd1 (rcAdd1 R a2) eS := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFr (hSw3 ▸ hSt9) (hSw3 ▸ hB9) ha2L
    (liveExprIn_mono (hle7.trans (hle78.trans hle89)) heSL) hm9
    fun a3 H10 m10 hle10 hSt10 hB10 hm10 ha3 => ?_
  exact plug_dec1_noop (plug_dec1_noop (plug_dec1_noop
    (hQ a3 H10 m10 (plug_heapLeOn_trans hle09 hle10) hSt10 hB10 (by fperm hm10)
      fun h => ⟨_, (ha3 h).2⟩)))

public section

/-- MR 128 bridge for `lkSfMkExpectedCsTypeSpec` over `LkTwoZoneExtInv + LkAlgHeapInvLe`. -/
theorem plug_mkExpectedCsType_mr128 {M : Nat}
    {rt mctx trig progN inN scrL fuel cw csH : BitVec 64} {kind : BitVec 32}
    {nP nI : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hk23 : kind = 2#32 ∨ kind = 3#32)
    (hCw : cw ≠ 0#64 → ∃ e, LiveExprIn H cw e ∧ HeapReach H (rcSupp R) cw)
    (hCs : csH ≠ 0#64 → ∃ e, LiveExprIn H csH e ∧ HeapReach H (rcSupp R) csH)
    (hFr : LkExtFramed ext (cell (t := i32) trig kind ⋆ cell64 (trig + 8#64) progN ⋆
      cell64 (trig + 16#64) inN ⋆ cell64 (trig + 24#64) scrL ⋆ cell64 (trig + 32#64) fuel ⋆
      cell64 (mctx + 40#64) cw ⋆ cell64 (mctx + 48#64) csH ⋆ F))
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hProg : LiveNatIn H progN nP) (hRProg : HeapReach H (rcSupp R) progN)
    (hIn : LiveNatIn H inN nI) (hRIn : HeapReach H (rcSupp R) inN)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell (t := i32) trig kind ⋆ cell64 (trig + 8#64) progN ⋆
      cell64 (trig + 16#64) inN ⋆ cell64 (trig + 24#64) scrL ⋆ cell64 (trig + 32#64) fuel ⋆
      cell64 (mctx + 40#64) cw ⋆ cell64 (mctx + 48#64) csH ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell (t := i32) trig kind ⋆ cell64 (trig + 8#64) progN ⋆
        cell64 (trig + 16#64) inN ⋆ cell64 (trig + 24#64) scrL ⋆ cell64 (trig + 32#64) fuel ⋆
        cell64 (mctx + 40#64) cw ⋆ cell64 (mctx + 48#64) csH ⋆ F) m' →
      (r ≠ 0#64 → ∃ eOut, LiveExprIn H' r eOut) → Q (r, ()) m') :
    lkCps (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkNatFromU64Spec lkExprMkAppExtSpec)
        lkDecExtCoreSpec lkNatFromU64Spec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec)
      (rt, mctx, trig, ()) Q m := by
  dsimp only [lkCps, lkSfMkExpectedCsTypeSpec]
  refine ⟨kind, cw, csH, _, by fperm hm, ?_⟩
  let head := if kind = 2#32 then cw else csH
  by_cases hh0 : head = 0#64
  · rw [ite_eq_left hh0]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ _) (by rw [ite_eq_left rfl]; exact hSt)
      (by rw [ite_eq_left rfl]; exact hB) hm fun h => absurd rfl h
  rw [ite_eq_right hh0]
  obtain ⟨headE, hHead, hRHead⟩ : ∃ e, LiveExprIn H head e ∧ HeapReach H (rcSupp R) head := by
    dsimp only [head] at hh0 ⊢
    rcases hk23 with rfl | rfl
    · rw [ite_eq_left rfl] at hh0 ⊢; exact hCw hh0
    · rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 2#32)] at hh0 ⊢; exact hCs hh0
  let F_in : Mem 64 → Prop :=
    cell (t := i32) trig kind ⋆ cell64 (trig + 32#64) fuel ⋆
    cell64 (mctx + 40#64) cw ⋆ cell64 (mctx + 48#64) csH ⋆ F
  refine mv_mkCsApp3_mr128 (F := F_in)
    (fun q c hq mx hmx => hFr q c hq mx (by dsimp only [F_in] at hmx; fperm hmx))
    hSt hB hHead hRHead hProg hRProg hIn hRIn (by dsimp only [F_in]; fperm hm)
    fun a3 H1 m1 hle1 hSt1 hB1 hm1 ha3 => ?_
  have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cell (t := i32) trig kind ⋆ cell64 (trig + 8#64) progN ⋆
      cell64 (trig + 16#64) inN ⋆ cell64 (trig + 24#64) scrL ⋆ cell64 (trig + 32#64) fuel ⋆
      cell64 (mctx + 40#64) cw ⋆ cell64 (mctx + 48#64) csH ⋆ F) m1 := by
    dsimp only [F_in] at hm1; fperm hm1
  dsimp only
  by_cases ha30 : a3 = 0#64
  · rw [ite_eq_left ha30]; subst ha30; rw [ite_eq_left rfl] at hSt1 hB1
    exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hSt1)
      (by rw [ite_eq_left rfl]; exact hB1) hm1' fun h => absurd rfl h
  rw [ite_eq_right ha30]; rw [ite_eq_right ha30] at hSt1 hB1
  obtain ⟨a3E, ha3L⟩ := ha3 ha30
  by_cases hk3 : kind = 3#32
  · rw [ite_eq_left hk3]
    exact hQ a3 H1 m1 hle1 (by rw [ite_eq_right ha30]; exact hSt1)
      (by rw [ite_eq_right ha30]; exact hB1) hm1' fun _ => ⟨a3E, ha3L⟩
  rw [ite_eq_right hk3]
  refine ⟨fuel, _, by fperm hm1', ?_⟩
  refine plug_natFromU64_mr128 hSt1 hB1 (by fperm hm1') fun fN H2 m2 hle2 hSt2 hB2 hm2 hfN => ?_
  dsimp only
  by_cases hf0 : fN = 0#64
  · rw [ite_eq_left hf0]; subst hf0; rw [ite_eq_left rfl] at hSt2 hB2
    refine lkAlgLe_dec hFr hSt2 (by fperm hm2) fun _ H3 m3 hle3 hsub3 hSt3 hm3 => ?_
    have hle02 := plug_heapLeOn_trans hle1 (hle2.anti (heapReach_mono_root (rcSupp_sub_add1 R a3)))
    have hB3 := plug_sub_mpzOnReach hB2 hle3 hsub3 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R a3 p hp)
    exact hQ 0#64 H3 m3 (plug_heapLeOn_trans hle02 hle3) (by rw [ite_eq_left rfl]; exact hSt3)
      (by rw [ite_eq_left rfl]; exact hB3) (by fperm hm3) fun h => absurd rfl h
  rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hSt2 hB2
  have hfNL := hfN hf0
  refine plug_mkNatLit_mr128 hFr hSt2 hB2 hfNL (by fperm hm2)
    fun eF H3 m3 hle3 hSt3 hB3 hm3 heF => ?_
  have hle13 : LkHeapLeOn (HeapReach H1 (rcSupp (rcAdd1 R a3))) H1 H3 :=
    plug_heapLeOn_trans hle2 hle3
  dsimp only
  by_cases hef0 : eF = 0#64
  · rw [ite_eq_left hef0]; subst hef0; rw [ite_eq_left rfl] at hSt3 hB3
    refine lkAlgLe_dec hFr hSt3 hm3 fun _ H4 m4 hle4 hsub4 hSt4 hm4 => ?_
    have hle03 := plug_heapLeOn_trans hle1
      (hle13.anti (heapReach_mono_root (rcSupp_sub_add1 R a3)))
    have hB4 := plug_sub_mpzOnReach hB3 hle4 hsub4 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R a3 p hp)
    exact hQ 0#64 H4 m4 (plug_heapLeOn_trans hle03 hle4) (by rw [ite_eq_left rfl]; exact hSt4)
      (by rw [ite_eq_left rfl]; exact hB4) (by fperm hm4) fun h => absurd rfl h
  rw [ite_eq_right hef0]; rw [ite_eq_right hef0] at hSt3 hB3
  obtain ⟨_, heFL⟩ := heF hef0
  have ha3L3 : LiveExprIn H3 a3 a3E :=
    liveExprIn_mono_on hle13 (heapClosed_reach H1 _)
      (TwoZoneReach.root (rcAdd1_self_pos R a3)) ha3L
  refine plug_mkApp_mr128 hFr hSt3 hB3 ha3L3 heFL hm3
    fun a4 H4 m4 hle4 hSt4 hB4 hm4 ha4 => ?_
  have hle04 := plug_heapLeOn_trans hle1
    (plug_heapLeOn_trans (hle13.anti (heapReach_mono_root (rcSupp_sub_add1 R a3))) hle4)
  exact plug_dec1_noop (hQ a4 H4 m4 hle04 hSt4 hB4 (by fperm hm4) fun h => ⟨_, (ha4 h).2⟩)

/-- MR 128 bridge for `lkSfModeVRunJitSpec` over `LkTwoZoneExtInv + LkAlgHeapInvLe` using an
MR 128 `hJitExec` contract and `PlugOps.{plug_mkResOk_mr128,plug_mkProd_mr128}`. -/
theorem plug_modeVRunJit_mr128 {M : Nat} {Ψ : CodeSpecEnv}
    {rt wctx mctx mvTrig pN iN sL roH pm pExec u8 u9 : BitVec 64} {kind : BitVec 32}
    {nP nI : Nat} {pmE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRoIf : kind = 2#32 → ∃ rE, LiveExprIn H roH rE ∧ HeapReach H (rcSupp R) roH ∧
      lkDataIsGround rE.data = true)
    (hPm : LiveExprIn H pm pmE) (hRPm : HeapReach H (rcSupp R) pm)
    (hPmG : lkDataIsGround pmE.data = true)
    (hFr : LkExtFramed ext (cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
      cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
      cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
      cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F))
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hP : LiveNatIn H pN nP) (hI : LiveNatIn H iN nI)
    (hRP : HeapReach H (rcSupp R) pN) (hRI : HeapReach H (rcSupp R) iN)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
      cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
      cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
      cell64 (mctx + 64#64) u8 ⋆ cell64 (mctx + 72#64) u9 ⋆ F) m)
    (hFail : ∀ H' ex' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (bagAdd ex' R) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (bagAdd ex' R)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
        cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
        cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F) m' → Q (0#64, ()) m')
    (hOom : ∀ H' ex' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (bagAdd ex' R) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (bagAdd ex' R)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
        cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
        cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE H' ex' m' (outExpr : LkExpr), outE ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (rcAdd1 (bagAdd ex' R) outE) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (rcAdd1 (bagAdd ex' R) outE)) →
      LiveExprIn H' outE outExpr → lkDataIsGround outExpr.data = true →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
        cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
        cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfModeVRunJitSpec Ψ lkDecExtCoreSpec
        (lkCpp0MkResOkPairGenSpec
          (lkCpp0MkProdNatNatGenSpec
            (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
            lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
          lkIncSpec lkExprMkAppExtSpec)
        (lkCpp0MkProdNatNatGenSpec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
      (rt, wctx, mctx, kind, ()) Q m := by
  dsimp only [lkCps, lkSfModeVRunJitSpec]
  refine ⟨mvTrig, pN, iN, sL, pExec, u8, u9, _, by fperm hm, fun m1 hm1 => ?_⟩
  let F_j : Mem 64 → Prop :=
    cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
    cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
    cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆ F
  refine hJitExec H R ext F_j pN iN sL nP nI m1 _ hSt hB
    (fun q c hq mx hmx => hFr q c hq mx (by dsimp only [F_j] at hmx; fperm hmx))
    hP hI hRP hRI (by dsimp only [F_j]; fperm hm1)
    fun ok rcN bufN H1 ex1 m2 hle1 hSt1 hB1 hLive1 hm2 => ?_
  refine ⟨rcN, bufN, _, by dsimp only [F_j] at hm2; fperm hm2, fun m3 hm3 => ?_⟩
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
      cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
      cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
      cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F) m3 := by
    fperm hm3
  by_cases hbad : ok = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
  · rw [ite_eq_left hbad]
    have hCleanBuf : ∀ (H2 : LkHeapMap) (mA : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H2 →
        LkAlgHeapInvLe M H2
          (bagAdd ex1 (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R)) →
        LkHeapMpzBoundWfOnReach H2
          (rcSupp (bagAdd ex1 (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R))) →
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mvTrig + 8#64) pN ⋆
          cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆ cell64 (mctx + 24#64) roH ⋆
          cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
          cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F) mA →
        if bufN ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, bufN, ()) (fun _ mF => Q (0#64, ()) mF) mA
        else Q (0#64, ()) mA := fun H2 mA hleA hStA hBA hmA => by
      by_cases hb0 : bufN = 0#64
      · rw [ite_eq_right (Classical.not_not.mpr hb0)]
        have hEqR : bagAdd ex1 (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R) =
            bagAdd ex1 R := by rw [ite_eq_left hb0, bagAdd_empty_left]
        rw [hEqR] at hStA hBA; exact hFail H2 ex1 mA hleA hStA hBA hmA
      · rw [ite_eq_left hb0]
        have hEqR : bagAdd ex1 (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R) =
            rcAdd1 (bagAdd ex1 R) bufN := by
          rw [ite_eq_right hb0]; funext q; simp only [bagAdd, rcAdd1, rcUnit]; omega
        rw [hEqR] at hStA hBA
        refine lkAlgLe_dec hFr hStA (by fperm hmA) fun _ H3 mF hle3 hsub3 hSt3 hmF => ?_
        have hle03 := plug_heapLeOn_trans hleA (hle3.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega))
        have hB3 := plug_sub_mpzOnReach hBA hle3 hsub3 fun p hp =>
          TwoZoneReach.root (rcSupp_sub_add1 (bagAdd ex1 R) bufN p hp)
        exact hFail H3 ex1 mF hle03 hSt3 hB3 (by fperm hmF)
    by_cases hr0 : rcN = 0#64
    · rw [ite_eq_right (Classical.not_not.mpr hr0)]
      have hEqR : bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
          (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R)) =
          bagAdd ex1 (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R) := by
        rw [ite_eq_left hr0, bagAdd_empty_left]
      rw [hEqR] at hSt1 hB1
      exact hCleanBuf H1 m3 hle1 hSt1 hB1 hm3'
    · rw [ite_eq_left hr0]
      let Rmid := bagAdd ex1 (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R)
      have hEqR : bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
          (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R)) = rcAdd1 Rmid rcN := by
        rw [ite_eq_right hr0]; funext q; simp only [Rmid, bagAdd, rcAdd1, rcUnit]; omega
      rw [hEqR] at hSt1 hB1
      refine lkAlgLe_dec hFr hSt1 (by fperm hm3') fun _ H2 mA hle2 hsub2 hSt2 hmA => ?_
      have hle02 := plug_heapLeOn_trans hle1 (hle2.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, Rmid, bagAdd] at hq ⊢; omega))
      have hB2 := plug_sub_mpzOnReach hB1 hle2 hsub2 fun p hp =>
        TwoZoneReach.root (rcSupp_sub_add1 Rmid rcN p hp)
      exact hCleanBuf H2 mA hle02 hSt2 hB2 (by fperm hmA)
  rw [ite_eq_right hbad]
  have ⟨hok, hrb⟩ := not_or.mp hbad; have ⟨hrc0, hbuf0⟩ := not_or.mp hrb
  obtain ⟨⟨nR, hrcL⟩, ⟨nO, hbufL⟩⟩ := hLive1 hok hrc0 hbuf0
  have hEqR : bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
      (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R)) =
      rcAdd1 (rcAdd1 (bagAdd ex1 R) rcN) bufN := by
    rw [ite_eq_right hrc0, ite_eq_right hbuf0]
    funext q; simp only [bagAdd, rcAdd1, rcUnit]; omega
  rw [hEqR] at hSt1 hB1
  have hPm1 : LiveExprIn H1 pm pmE :=
    liveExprIn_mono_on hle1 (heapClosed_reach H _) hRPm hPm
  have hRPm1 : HeapReach H1 (rcSupp (bagAdd ex1 R)) pm :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) _
      (plug_heapReach_mono_on hle1 hRPm)
  by_cases hk2 : kind = 2#32
  · rw [ite_eq_left hk2]
    obtain ⟨rE, hRoE, hRRo, hRoG⟩ := hRoIf hk2
    have hRo1 : LiveExprIn H1 roH rE :=
      liveExprIn_mono_on hle1 (heapClosed_reach H _) hRRo hRoE
    have hRRo1 : HeapReach H1 (rcSupp (bagAdd ex1 R)) roH :=
      heapReach_mono_root (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) _
        (plug_heapReach_mono_on hle1 hRRo)
    refine ⟨roH, pm, _, by fperm hm3', ?_⟩
    refine plug_mkResOk_mr128 hFr hSt1 hB1 hRo1 hRRo1 hPm1 hRPm1 hrcL hbufL (by fperm hm3')
      fun outE H2 m4 hle2 hSt2 hB2 hm4 hout => ?_
    have hle02 := plug_heapLeOn_trans hle1 (hle2.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega))
    dsimp only
    by_cases ho0 : outE = 0#64
    · rw [ite_eq_left ho0]; subst ho0; rw [ite_eq_left rfl] at hSt2 hB2
      exact hOom H2 ex1 m4 hle02 hSt2 hB2 (by fperm hm4)
    · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt2 hB2
      exact hOk outE H2 ex1 m4 _ ho0 hle02 hSt2 hB2 (hout ho0)
        (lkDataIsGround_app hRoG (lkDataIsGround_app (lkDataIsGround_app hPmG
          (lkDataIsGround_lit _)) (lkDataIsGround_lit _))) (by fperm hm4)
  · rw [ite_eq_right hk2]
    refine ⟨pm, _, by fperm hm3', ?_⟩
    refine plug_mkProd_mr128 hFr hSt1 hB1 hPm1 hRPm1 hrcL hbufL (by fperm hm3')
      fun outE H2 m4 hle2 hSt2 hB2 hm4 hout => ?_
    have hle02 := plug_heapLeOn_trans hle1 (hle2.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega))
    dsimp only
    by_cases ho0 : outE = 0#64
    · rw [ite_eq_left ho0]; subst ho0; rw [ite_eq_left rfl] at hSt2 hB2
      exact hOom H2 ex1 m4 hle02 hSt2 hB2 (by fperm hm4)
    · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt2 hB2
      exact hOk outE H2 ex1 m4 _ ho0 hle02 hSt2 hB2 (hout ho0)
        (lkDataIsGround_app (lkDataIsGround_app hPmG (lkDataIsGround_lit _))
          (lkDataIsGround_lit _)) (by fperm hm4)

end -- public section

private theorem mv_runJit_pack_mr128
    (ro : RoState) (bins : List VerifiedNativeBin) (Ψ : CodeSpecEnv)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest exBag : Bag} {rawBase A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {cs5 : SfTcCaches} {R_pin5 : BitVec 64 → Nat}
    {ngPfx5 ngIdx5 : BitVec 64} {pfxNm5 : LkName}
    {tK' t1 : BitVec 32} {tPr' tIn' tSc' tFu' tPf' : BitVec 64}
    {u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64}
    {nP nI : Nat}
    {H H5 : LkHeapMap} {mEnv mEnv5 mW0 mF0 m5 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hpm0 : pm ≠ 0#64) (hroBad : ¬ (tK' = 2#32 ∧ roH = 0#64))
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hPrN : LiveNatIn H tPr' nP)
    (hRPr : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tPr')
    (hInN : LiveNatIn H tIn' nI)
    (hRIn : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tIn')
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hMvDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM)
    (hRootsIn : SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes shWords rest)
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmF0 : F_rest mF0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)))
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5))
    (hleRestMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5))
    (hSt5 : let R_tc5 : BitVec 64 → Nat :=
        fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
      let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
      LkAlgHeapInvLe M H5 (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q))
    (hB5 : let R_tc5 : BitVec 64 → Nat :=
        fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
      let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
      LkHeapMpzBoundWfOnReach H5 (rcSupp (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q)))
    (hCs5 : SfMemSafeCachesWf H5 R_pin5 cs5)
    (hNg5 : LiveNameIn H5 ngPfx5 pfxNm5) (hNgI5 : ngIdx5.toNat ≤ 0xFFFFFFFF)
    (hmEnv5 : lkEnvLiveMemVerCov H5 R_env envP envVer lkenv mEnv5)
    (hEnvDom05 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv5)
    (hDisjBE5 : ∀ p, rawBase p = none ∨ allocMapUnion cs5.bufLive rawOuter p = none)
    (hDisjEA5 : ∀ p, allocMapUnion cs5.bufLive rawOuter p = none ∨ A p = none)
    (hm5 : (LkTwoZoneExtInv rt H5 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion cs5.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ Eq mF0) m5)
    (hPackExt1 : ∀ (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (u8' u9' : BitVec 64) (exBag' : Bag) (H' : LkHeapMap) (mX : Mem 64)
        (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8' u9' u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes
            mvM
          shWords rest rawOuter F_outer inHook H'
          (bagAdd exBag' (bagAdd (fun p =>
            rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p + rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ P_other) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
        shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' →
      Q (res, ()) m') :
    let S_rj := lkSfModeVRunJitSpec Ψ lkDecExtCoreSpec
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec)
      (lkCpp0MkProdNatNatGenSpec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
    lkCps S_rj (rt, wctx, mctx, tK', ()) Q m5 := by
  let R_tc5 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
  let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
  let A_ext5 : AllocMap := allocMapUnion cs5.bufLive rawOuter
  let R_tot5 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q
  have hSubRest5 : ∀ q, 0 < rest q → 0 < R_tot5 q := fun q hq => by
    dsimp only [R_tot5, R_ext5]; simp only [bagAdd]; omega
  have hRoIf5 : tK' = 2#32 → ∃ rE, LiveExprIn H5 roH rE ∧ HeapReach H5 (rcSupp R_tot5) roH ∧
      lkDataIsGround rE.data = true := fun hk2 => by
    have hro0 : roH ≠ 0#64 := fun h => hroBad ⟨hk2, h⟩
    have hRo := hMvDen.2.2.1; unfold OptDen at hRo
    cases hEqR : mvM.resOkHead with
    | none => rw [hEqR] at hRo; exact absurd hRo hro0
    | some rE =>
      rw [hEqR] at hRo
      have hRro0 : HeapReach H (rcSupp rest) roH := TwoZoneReach.root (hRootsIn.1 _ (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hro0]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))))
      exact ⟨rE, plug_liveExprIn_mono_on_mask hleRestMask05 hRro0 hRo.2.2,
        TwoZoneReach.root (hSubRest5 _ (hRootsIn.1 _ (by
          unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hro0]
          exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))))),
        hRoGnd rE hEqR⟩
  obtain ⟨pmE, hPmEq, hPmL0⟩ : ∃ pmE, mvM.prodMkHead = some pmE ∧ LiveExprIn H pm pmE := by
    have hPm := hMvDen.2.2.2.1; unfold OptDen at hPm
    cases hEq : mvM.prodMkHead with
    | none => rw [hEq] at hPm; exact absurd hPm hpm0
    | some pmE => rw [hEq] at hPm; exact ⟨pmE, rfl, hPm.2.2⟩
  have hRPmRest : HeapReach H (rcSupp rest) pm := TwoZoneReach.root (hRootsIn.1 _ (by
    unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hpm0]
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_left (bagSingle_pos _))))))
  have hPm5 : LiveExprIn H5 pm pmE := plug_liveExprIn_mono_on_mask hleRestMask05 hRPmRest hPmL0
  have hRPm5 : HeapReach H5 (rcSupp R_tot5) pm := TwoZoneReach.root (hSubRest5 _ (hRootsIn.1 _ (by
    unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hpm0]
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_left (bagSingle_pos _)))))))
  have hPr5 : LiveNatIn H5 tPr' nP := plug_liveNatIn_mono_on_mask hleMask05 hRPr hPrN
  have hIn5 : LiveNatIn H5 tIn' nI := plug_liveNatIn_mono_on_mask hleMask05 hRIn hInN
  have hRPr5 : HeapReach H5 (rcSupp R_tot5) tPr' :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, R_tot5] at hq ⊢; omega) _
      (heapReach_mask_iff.mp (plug_heapReach_mono_on hleMask05 (heapReach_mask_iff.mpr hRPr)))
  have hRIn5 : HeapReach H5 (rcSupp R_tot5) tIn' :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, R_tot5] at hq ⊢; omega) _
      (heapReach_mask_iff.mp (plug_heapReach_mono_on hleMask05 (heapReach_mask_iff.mpr hRIn)))
  have hFr5 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext5 A))
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
       cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
       lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec 0#64 0#64 u10 u11 u12 ⋆
       lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
         sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       lkSfV2AccelCtxMem actx mctx nbCtx ⋆
       SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
       F_outer ⋆ Eq mF0) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hrb : rawBase q with
    | some cr =>
      have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hrb]) _ hmOrigWF
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv5 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl
            (hEnvDom05 q cr (by simp [allocMapUnion, hrb]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
    | none =>
      rw [hrb] at hq
      cases hae : A_ext5 q with
      | some cae =>
        dsimp only [A_ext5] at hae; unfold allocMapUnion at hae
        cases hcs : cs5.bufLive q with
        | some ccs =>
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (cs5.mem tcSt ⋆ _) mx)
          rw [← hu]
          exact plug_mem_union_iff.mpr (Or.inl
            (sfMemSafeCachesWf_extFramed (st := tcSt) hCs5 q ccs hcs m1 h1))
        | none =>
          rw [hcs] at hae
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q cae hae m1 h1))
      | none =>
        rw [hae] at hq
        have hOld := hFrRest q c (by unfold allocMapUnion; rw [hrb, hq]) _ hmOrigWF
        rcases plug_mem_union_iff.mp hOld with hqW | hqEF
        · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
            (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ _) mx)
          rw [← huW', plug_whnfCtx_det hmW' hmW0]
          exact plug_mem_union_iff.mpr (Or.inl hqW)
        · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
          · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv5 ⋆ _) mx)
            subst hmE'; rw [← huE']
            exact plug_mem_union_iff.mpr (Or.inl
              (hEnvDom05 q c (by simp [allocMapUnion, hrb, hq]) hqE))
          · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
            subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  have hWrapOut : ∀ (res : BitVec 64) (werr6 : BitVec 32) (H6 : LkHeapMap) (ex6 : Bag)
      (m6 : Mem 64),
      LkHeapLeOn (HeapReach H5 (rcSupp R_tot5)) H5 H6 →
      let R_res6 := if res = 0#64 then bagAdd ex6 R_tot5 else rcAdd1 (bagAdd ex6 R_tot5) res
      LkAlgHeapInvLe M H6 R_res6 → LkHeapMpzBoundWfOnReach H6 (rcSupp R_res6) →
      (werr6 ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H6 res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H6 LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext5 A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr6
          uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec 0#64 0#64 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer ⋆ Eq mF0) m6 → Q (res, ()) m6 :=
      fun res werr6 H6 ex6 m6 hle56 hSt6 hB6 hW6 hRes6 hm6 => by
    let R_ext6 : BitVec 64 → Nat := bagAdd (bagAdd ex6 exBag) (bagAdd R_tc5 rest)
    have hEq6 : (if res = 0#64 then bagAdd ex6 R_tot5 else rcAdd1 (bagAdd ex6 R_tot5) res) =
        (fun q => (R_loc0 q + R_ext6 q) +
          rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q) := by
      by_cases h0 : res = 0#64
      · rw [ite_eq_left h0, ite_eq_left h0]; funext q
        dsimp only [R_tot5, R_ext5, R_ext6]; simp only [bagAdd, rcFull]; omega
      · rw [ite_eq_right h0, ite_eq_right h0]; funext q
        dsimp only [R_tot5, R_ext5, R_ext6]; simp only [bagAdd, rcFull, rcAdd1]; omega
    rw [hEq6] at hSt6 hB6
    have hleRestMask06 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
      plug_heapLeOn_trans hleRestMask05
        ((lkHeapLeOn_mask (hle56.anti (heapReach_mono_root hSubRest5))).anti
          fun _ h => heapReach_mask_iff.mp h)
    have hleEnv56 : LkHeapLeOn (HeapReach H5 (rcSupp R_env)) H5 H6 :=
      hle56.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot5, rcFull] at hq ⊢; omega)
    have hmEnv6 : lkEnvLiveMemVerCov H6 R_env envP envVer lkenv mEnv5 :=
      lkEnvLiveMemVerCov_mono_on hSt5.2.1 (fun q hq => hSt5.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv56 hmEnv5
    have hCs6 : SfMemSafeCachesWf H6 R_pin5 cs5 :=
      sfMemSafeCachesWf_mono_on hSt5.2.1 (fun q hq => hSt5.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, bagAdd] at hq ⊢; omega))
        (hle56.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot5, R_ext5, R_tc5, bagAdd] at hq ⊢; omega)) hCs5
    have hNg6 : LiveNameIn H6 ngPfx5 pfxNm5 :=
      liveNameIn_mono_on hle56 (heapClosed_reach H5 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_tot5, R_ext5, R_tc5, bagAdd, rcUnit]; simp; omega)) hNg5
    have hleMask06 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
        (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
      plug_heapLeOn_trans hleMask05
        ((lkHeapLeOn_mask (hle56.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot5] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
    have hm6F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm6 : (Eq mF0 ⋆ _) m6)
    obtain ⟨mExt6, hP6, hmE6⟩ := hPackExt1 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 0#64 0#64
      (bagAdd ex6 exBag) H6 m6 _ hleRestMask06
      (plug_lkMpzAllocClosedOn_mono_mask hleRestMask06 hMpzClRest) hCs6 hNg6 hNgI5 (by fperm hm6F)
    exact hOut res werr6 H6 R_ext6 A_ext5 mEnv5 mExt6 m6 hleMask06 hSt6 hB6 hP6 hmEnv6
      hEnvDom05 hDisjBE5 hDisjEA5 hW6 hRes6 (by fperm hmE6)
  let F_jit : Mem 64 → Prop :=
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
    lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
    cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    cell (t := i32) mvTrig tK' ⋆ cell (t := i32) (mvTrig + 4#64) t1 ⋆
    cell64 (mvTrig + 32#64) tFu' ⋆ cell64 (mvTrig + 40#64) tPf' ⋆
    cell64 mctx tcSt ⋆ cell64 (mctx + 8#64) hkCfg ⋆ cell64 (mctx + 40#64) cw ⋆
    cell64 (mctx + 48#64) csH ⋆ cell64 (mctx + 80#64) u10 ⋆
    cell64 (mctx + 88#64) u11 ⋆ cell64 (mctx + 96#64) u12 ⋆
    lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
      sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
    F_outer ⋆ Eq mF0
  refine plug_modeVRunJit_mr128 (F := F_jit) hJitExec hRoIf5 hPm5 hRPm5 (hPmGnd pmE hPmEq)
    (fun q c hq mx hmx => hFr5 q c hq mx (by
      dsimp only [F_jit] at hmx; unfold lkSfWpTriggerMem lkSfModeVCtxMem; fperm hmx))
    hSt5 hB5 hPr5 hIn5 hRPr5 hRIn5
    (by dsimp only [F_jit]; unfold lkSfWpTriggerMem lkSfModeVCtxMem at hm5; fperm hm5)
    (fun H6 ex6 m6 hle56 hSt6 hB6 hm6 =>
      hWrapOut 0#64 0#32 H6 ex6 m6 hle56 (by rw [ite_eq_left rfl]; exact hSt6)
        (by rw [ite_eq_left rfl]; exact hB6) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (by dsimp only [F_jit] at hm6; unfold lkSfWpTriggerMem lkSfModeVCtxMem; fperm hm6))
    (fun H6 ex6 m6 hle56 hSt6 hB6 hm6 => by
      refine ⟨0#32, _, by
        dsimp only [F_jit] at hm6; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm6; fperm hm6,
        fun m7 hm7 => ?_⟩
      exact hWrapOut 0#64 1#32 H6 ex6 m7 hle56 (by rw [ite_eq_left rfl]; exact hSt6)
        (by rw [ite_eq_left rfl]; exact hB6) (fun _ => rfl) (fun h => absurd rfl h)
        (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfWpTriggerMem lkSfModeVCtxMem
            fperm hm7))
    (fun outE H6 ex6 m6 outExpr hout0 hle56 hSt6 hB6 houtL houtG hm6 =>
      hWrapOut outE 0#32 H6 ex6 m6 hle56 (by rw [ite_eq_right hout0]; exact hSt6)
        (by rw [ite_eq_right hout0]; exact hB6) (fun h => absurd rfl h)
        (fun _ => ⟨outExpr, houtL, houtG⟩)
        (by dsimp only [F_jit] at hm6; unfold lkSfWpTriggerMem lkSfModeVCtxMem; fperm hm6))

private theorem mv_frAll_mr128
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver tcSt rt pool ngPfx ngIdx : BitVec 64}
    {envVer : BitVec 64} {uc pi cpi : BitVec 32} {H : LkHeapMap}
    {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {rawBase A_ext A rawOuter : AllocMap} {mEnv mEnv2 mF0 : Mem 64}
    {F_extFixed F_rest : Mem 64 → Prop}
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hFrOExt : LkExtFramed rawOuter F_extFixed)
    (hmF0 : F_rest mF0)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2) :
    LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) ∧
    LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext A))
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
       cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F_extFixed ⋆ Eq mF0) := by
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
  refine ⟨hFrRest2, fun q c hq mx hmx => ?_⟩
  unfold allocMapUnion at hq
  cases hrb : rawBase q with
  | some cr =>
    obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
      ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) ⋆ _) mx)
    rw [← hu]
    exact plug_mem_union_iff.mpr (Or.inl
      (hFrRest2 q cr (by unfold allocMapUnion; rw [hrb]) m1 h1))
  | none =>
    rw [hrb] at hq
    cases hae : A_ext q with
    | some cae =>
      rw [hAextEq] at hae; unfold allocMapUnion at hae
      cases hcs : tcCs.bufLive q with
      | some ccs =>
        obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (tcCs.mem tcSt ⋆ _) mx)
        rw [← hu]
        exact plug_mem_union_iff.mpr (Or.inl
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf q ccs hcs m1 h1))
      | none =>
        rw [hcs] at hae
        obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_extFixed ⋆ _) mx)
        rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrOExt q cae hae m1 h1))
    | none =>
      rw [hae] at hq
      obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
        ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) ⋆ _) mx)
      rw [← hu]
      exact plug_mem_union_iff.mpr (Or.inl
        (hFrRest2 q c (by unfold allocMapUnion; rw [hrb, hq]) m1 h1))

private theorem mv_verifyCore_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer tcSt mvTrig wctx tPf' expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {rest exBag : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {pfE expE : LkExpr} {H H4 : LkHeapMap} {mEnv mEnv2 mF0 m4 : Mem 64}
    {F_ext : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRextEq : R_ext = bagAdd exBag (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrOExt : LkExtFramed rawOuter F_ext)
    (hFrRest2 : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0))
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2)
    (hPfL : LiveExprIn H tPf' pfE)
    (hRPf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tPf')
    (hle04 : LkHeapLeOn (HeapReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
      H H4)
    (hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
        (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4))
    (hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4))
    (hSt4 : LkAlgHeapInvLe M H4 (rcAdd1 (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) expTy))
    (hB4 : LkHeapMpzBoundWfOnReach H4
      (rcSupp (rcAdd1 (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) expTy)))
    (hmEnv4 : lkEnvLiveMemVerCov H4 R_env envP envVer lkenv mEnv2)
    (hCs4 : SfMemSafeCachesWf H4 R_pin tcCs)
    (hNg4 : LiveNameIn H4 ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hexpL : LiveExprIn H4 expTy expE)
    (hPfCell : ∀ mx, F_ext mx → ∃ R0, (cell64 (mvTrig + 40#64) tPf' ⋆ R0) mx)
    (hm4Full : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F_ext ⋆ Eq mF0) m4)
    (hOut : ∀ (prfOk werr5 : BitVec 32) (H5 : LkHeapMap) (cs5 : SfTcCaches)
        (R_pin5 : BitVec 64 → Nat) (ngPfx5 ngIdx5 : BitVec 64) (pfxNm5 : LkName)
        (mEnv5 m5 : Mem 64),
      let R_tc5 : BitVec 64 → Nat :=
        fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
      let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
      let A_ext5 : AllocMap := allocMapUnion cs5.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) →
      LkAlgHeapInvLe M H5 (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H5 (rcSupp (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H5 R_pin5 cs5 → LiveNameIn H5 ngPfx5 pfxNm5 →
      ngIdx5.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H5 R_env envP envVer lkenv mEnv5 →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv5) →
      (∀ p, rawBase p = none ∨ A_ext5 p = none) →
      (∀ p, A_ext5 p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr5 = 0#32) →
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext5 A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr5
          uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F_ext ⋆ Eq mF0) m5 →
      Q (prfOk, ()) m5) :
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_sync := lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)
    ∃ (proofE1 : BitVec 64) (Rp1 : Mem 64 → Prop),
      (cell64 (mvTrig + 40#64) proofE1 ⋆ Rp1) m4 ∧
      lkCps S_fp (rt, 0#64, envP, proofE1, expTy, ()) (fun (fp, ()) m2 =>
      if fp ≠ 0#32 then lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) m2
      else lkCps S_sync (tcSt, envP, ()) (fun () m3 =>
      lkCps c0MheapMallocSpec (rt, 120#64, ()) (fun (tcRaw, ()) m4a =>
      if tcRaw = 0#64 then
        sfPropOomToWctx wctx 15#32 m4a fun m5 =>
          lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m6 => Q (0#32, ()) m6) m5
      else lkCps lkTcInitSpec (tcRaw, tcSt, 1#32, 64#64, 128#64, 0#64, ()) (fun () m5 =>
        ∃ (proofE5 : BitVec 64) (Rp5 : Mem 64 → Prop),
          (cell64 (mvTrig + 40#64) proofE5 ⋆ Rp5) m5 ∧
          lkCps (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64]) (tcRaw, proofE5, 1#64, ())
            (fun (infTy, ()) m6 =>
          ∃ (chkErr : BitVec 32) (Rc6 : Mem 64 → Prop),
            (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc6) m6 ∧
            if infTy = 0#64 ∨ chkErr ≠ 0#32 then
              let kFail (m6b : Mem 64) : Prop :=
                lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m7 =>
                lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m8 =>
                  sfPropOomToWctx wctx chkErr m8 fun m9 =>
                    lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m10 => Q (0#32, ()) m10) m9)
                  m7) m6b
              if infTy ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m6b =>
                kFail m6b) m6
              else kFail m6
            else lkCps (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32])
              (tcRaw, infTy, expTy, ()) (fun (deq, ()) m7 =>
              ∃ (deqErr : BitVec 32) (Rd7 : Mem 64 → Prop),
                (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd7) m7 ∧
                lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m8 =>
                lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m9 =>
                lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m10 =>
                  if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                    sfPropOomToWctx wctx deqErr m10 fun m11 =>
                      lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m12 => Q (0#32, ()) m12) m11
                  else lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m11 => Q (1#32, ()) m11) m10)
                  m9) m8) m7) m6) m5) m4a) m3) m2) m4 := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_keep : BitVec 64 → Nat := fun q => R_loc0 q + exBag q + rest q + R q
  have hBagEq : (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) =
      (fun p => R_tc0 p + rcFull R_env R_keep p) := by
    funext q; dsimp only [R_tc0, R_keep]; rw [hRextEq]; simp only [bagAdd, rcFull]; omega
  rw [hBagEq] at hSt4 hB4
  have hPrf4 : LiveExprIn H4 tPf' pfE :=
    liveExprIn_mono_on hle04 (heapClosed_reach H _)
      (heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRPf) hPfL
  have hRPrf4 : HeapReach H4 (rcSupp (fun p => R_env p + R_keep p)) tPf' := by
    have h1 : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) tPf' :=
      heapReach_mono_root (fun q hq => by
        simp only [rcSupp, R_keep, rcFull] at hq ⊢; omega) _ hRPf
    exact plug_heapReach_mono_on (hle04.anti (heapReach_mono_root fun q hq => by
      rw [hRextEq]; simp only [rcSupp, R_keep, bagAdd, rcFull] at hq ⊢; omega)) h1
  obtain ⟨mO4, mR4, hu4, hd4, hO4, hR4⟩ := sep_iff.mp (by fperm hm4Full : (F_ext ⋆ _) m4)
  obtain ⟨Rp1, hRp1⟩ := hPfCell mO4 hO4
  refine ⟨tPf', _, by have h := sep_iff.mpr ⟨mO4, mR4, hu4, hd4, hRp1, hR4⟩; fperm h, ?_⟩
  refine plug_verifyExpTy_core_mr128 api Ψ hΓ₀ (proofCellAddr := mvTrig + 40#64) (m := m4)
    (F_outer := F_ext) (F_rest := Eq mF0) (Q := Q)
    hB hrt0 hmGe hRecAr (hAextEq ▸ hDisjBE) hDisjBA (hAextEq ▸ hDisjEA) hDisjCO hFrOExt hFrRest2
    hSt4 hB4 hmEnv4 hCs4 hNg4 hNgIdx hPrf4 hRPrf4 hexpL hPfCell
    (by rw [hAextEq] at hm4Full; fperm hm4Full)
    fun prfOk werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5 hle45 hSt5 hB5 hCs5 hNg5 hNgI5
      hmEnv5 hEnvDom5 hDisjBE5 hDisjEA5 hPrfWerr hm5 => ?_
  let R_tc5 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
  let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
  have hBag5 : (fun p => R_tc5 p + rcFull R_env R_keep p) =
      (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q) := by
    funext q; dsimp only [R_tc5, R_ext5, R_keep]; simp only [bagAdd, rcFull]; omega
  rw [hBag5] at hSt5 hB5
  have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
    plug_heapLeOn_trans hleMask04
      (hle45.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_keep, rcFull] at hq ⊢; omega))
  have hleRestMask45 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H4) (rcSupp rest))
      (lkHeapMaskTwoZone H4) (lkHeapMaskTwoZone H5) :=
    hle45.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, R_keep] at hq ⊢; omega)
  have hleRestMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
    plug_heapLeOn_trans hleRestMask04 hleRestMask45
  have hEnvDom05 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv5 :=
    fun q c hrb hq => hEnvDom5 q c hrb (hEnvDom2 q hq)
  exact hOut prfOk werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5 hleMask05 hleRestMask05
    hSt5 hB5 hCs5 hNg5 hNgI5 hmEnv5 hEnvDom05 hDisjBE5 hDisjEA5 hPrfWerr (by fperm hm5)

private theorem mv_checkProof_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (bins : List VerifiedNativeBin) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest exBag : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {tK' t1 : BitVec 32} {tPr' tIn' tSc' tFu' tPf' : BitVec 64}
    {u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64}
    {nP nI : Nat} {pfE : LkExpr}
    {H : LkHeapMap} {mEnv mEnv2 mF0 m3 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (henv0 : envP ≠ 0#64)
    (htcSt0 : tcSt ≠ 0#64) (hmvTrig0 : mvTrig ≠ 0#64) (hmctx0 : mctx ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hk23 : tK' = 2#32 ∨ tK' = 3#32)
    (hPrN : LiveNatIn H tPr' nP)
    (hRPr : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tPr')
    (hInN : LiveNatIn H tIn' nI)
    (hRIn : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tIn')
    (hPfL : LiveExprIn H tPf' pfE)
    (hRPf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tPf')
    (hFrO : LkExtFramed rawOuter F_outer)
    (hRextEq : R_ext = bagAdd exBag (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hMvDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM)
    (hRootsIn : SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes shWords rest)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hmF0 : F_rest mF0)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hmEnv2 : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv2)
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2)
    (hAlg : LkAlgHeapInvLe M H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ Eq mF0) m3)
    (hOut : ∀ (prfOk werr5 : BitVec 32) (H5 : LkHeapMap) (cs5 : SfTcCaches)
        (R_pin5 : BitVec 64 → Nat) (ngPfx5 ngIdx5 : BitVec 64) (pfxNm5 : LkName)
        (mEnv5 m5 : Mem 64),
      let R_tc5 : BitVec 64 → Nat :=
        fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
      let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
      let A_ext5 : AllocMap := allocMapUnion cs5.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) →
      LkAlgHeapInvLe M H5 (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H5 (rcSupp (fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H5 R_pin5 cs5 → LiveNameIn H5 ngPfx5 pfxNm5 →
      ngIdx5.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H5 R_env envP envVer lkenv mEnv5 →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv5) →
      (∀ p, rawBase p = none ∨ A_ext5 p = none) →
      (∀ p, A_ext5 p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr5 = 0#32) →
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext5 A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr5
          uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer ⋆ Eq mF0) m5 →
      Q (prfOk, ()) m5) :
    let S_a3 := lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
      lkNatFromU64Spec lkExprMkAppExtSpec
    let S_me := lkSfMkExpectedCsTypeSpec S_a3 lkDecExtCoreSpec lkNatFromU64Spec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_cp := lkSfV2ModeVCheckProofSpec S_me S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    lkCps S_cp (rt, wctx, mctx, ()) Q m3 := by
  let R_tot0 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext q) + rcFull R_env R q
  dsimp only [lkCps]
  unfold lkSfV2ModeVCheckProofSpec
  dsimp only
  rw [ite_eq_right (by rintro (h | h | h); exact hrt0 h; exact hwctx0 h; exact hmctx0 h)]
  refine ⟨envP, tcSt, mvTrig, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem at hm3; fperm hm3, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact henv0 h; exact htcSt0 h; exact hmvTrig0 h)]
  refine ⟨tPf', _, by unfold lkSfWpTriggerMem at hm3; fperm hm3, ?_⟩
  have ⟨hPfNe0, hPfNotSc⟩ := plug_liveExpr_ne_and_notScalar hPfL
  rw [ite_eq_right (by rintro (h | h); exact hPfNe0 h; rw [hPfNotSc] at h; cases h)]
  let F_extTail : Mem 64 → Prop :=
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
      sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_outer
  let F_extFixed : Mem 64 → Prop :=
    lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
    F_extTail
  have hFrOExt : LkExtFramed rawOuter F_extFixed := fun q c hq mx hmx => by
    obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp (by
      dsimp only [F_extFixed, F_extTail] at hmx; fperm hmx : (F_outer ⋆ _) mx)
    rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q c hq m1 h1))
  have ⟨hFrRest2, hFrAll2⟩ := mv_frAll_mr128 (tcSt := tcSt) (rt := rt) (pool := pool)
    (ngPfx := ngPfx) (ngIdx := ngIdx) (envVer := envVer)
    hAextEq hCsWf hFrOExt hmF0 hFrRest hEnvDom2
  have hSubRestTot : ∀ q, 0 < rest q → 0 < R_tot0 q := fun q hq => by
    dsimp only [R_tot0]; rw [hRextEq]; simp only [bagAdd]; omega
  have hCwOpt : cw ≠ 0#64 → ∃ e0, LiveExprIn H cw e0 ∧ HeapReach H (rcSupp R_tot0) cw :=
      fun hne => by
    have hCw := hMvDen.2.2.2.2.1; unfold OptDen at hCw
    cases hEq : mvM.csWithinHead with
    | none => rw [hEq] at hCw; exact absurd hCw hne
    | some e0 =>
      rw [hEq] at hCw
      refine ⟨e0, hCw.2.2, TwoZoneReach.root (hSubRestTot _ (hRootsIn.1 _ ?_))⟩
      unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _)))))
  have hCsOpt : csH ≠ 0#64 → ∃ e0, LiveExprIn H csH e0 ∧ HeapReach H (rcSupp R_tot0) csH :=
      fun hne => by
    have hCs := hMvDen.2.2.2.2.2.1; unfold OptDen at hCs
    cases hEq : mvM.csHead with
    | none => rw [hEq] at hCs; exact absurd hCs hne
    | some e0 =>
      rw [hEq] at hCs
      refine ⟨e0, hCs.2.2, TwoZoneReach.root (hSubRestTot _ (hRootsIn.1 _ ?_))⟩
      unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))))))
  have hRPr_tot : HeapReach H (rcSupp R_tot0) tPr' :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, R_tot0] at hq ⊢; omega) _ hRPr
  have hRIn_tot : HeapReach H (rcSupp R_tot0) tIn' :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, R_tot0] at hq ⊢; omega) _ hRIn
  let F_tcBase : Mem 64 → Prop :=
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
    lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
    cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer)
  let F_exp : Mem 64 → Prop :=
    F_tcBase ⋆ F_extTail ⋆
    cell (t := i32) (mvTrig + 4#64) t1 ⋆ cell64 (mvTrig + 40#64) tPf' ⋆
    cell64 mctx tcSt ⋆ cell64 (mctx + 8#64) hkCfg ⋆ cell64 (mctx + 16#64) mvTrig ⋆
    cell64 (mctx + 24#64) roH ⋆ cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 56#64) pExec ⋆
    cell64 (mctx + 64#64) u8 ⋆ cell64 (mctx + 72#64) u9 ⋆ cell64 (mctx + 80#64) u10 ⋆
    cell64 (mctx + 88#64) u11 ⋆ cell64 (mctx + 96#64) u12 ⋆ Eq mF0
  have hm3Pack : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆ F_tcBase ⋆ F_extFixed ⋆ Eq mF0) m3 := by
    dsimp only [F_tcBase, F_extFixed, F_extTail]; fperm hm3
  refine plug_mkExpectedCsType_mr128 (F := F_exp) hk23 hCwOpt hCsOpt
    (fun q c hq mx hmx => hFrAll2 q c hq mx (by
      have h1 : (F_tcBase ⋆ F_extFixed ⋆ Eq mF0) mx := by
        dsimp only [F_extFixed, F_exp] at hmx ⊢; unfold lkSfWpTriggerMem lkSfModeVCtxMem; fperm hmx
      dsimp only [F_tcBase] at h1; fperm h1))
    hAlg hMpzR hPrN hRPr_tot hInN hRIn_tot
    (by dsimp only [F_exp]; dsimp only [F_extFixed] at hm3Pack
        unfold lkSfWpTriggerMem lkSfModeVCtxMem at hm3Pack; fperm hm3Pack)
    fun expTy H4 m4 hle04 hSt4 hB4 hm4 hexp4 => ?_
  dsimp only
  have hm4Full : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F_extFixed ⋆ Eq mF0) m4 := by
    have h1 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆ F_tcBase ⋆ F_extFixed ⋆ Eq mF0) m4 := by
      dsimp only [F_extFixed, F_exp] at hm4 ⊢; unfold lkSfWpTriggerMem lkSfModeVCtxMem; fperm hm4
    dsimp only [F_tcBase] at h1; fperm h1
  have hleRest04 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H4 :=
    hle04.anti (heapReach_mono_root hSubRestTot)
  have hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
    (lkHeapLeOn_mask hleRest04).anti fun _ h => heapReach_mask_iff.mp h
  have hleEnv04 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H4 :=
    hle04.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega)
  have hmEnv4 : lkEnvLiveMemVerCov H4 R_env envP envVer lkenv mEnv2 :=
    lkEnvLiveMemVerCov_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
      simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv04 hmEnv2
  have hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
    (lkHeapLeOn_mask hle04).anti fun _ h =>
      heapReach_mono_root (fun q hq => by simp only [rcSupp, R_tot0] at hq ⊢; omega) _
        (heapReach_mask_iff.mp h)
  have hCs4 : SfMemSafeCachesWf H4 R_pin tcCs :=
    sfMemSafeCachesWf_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
      simp only [rcSupp] at hq ⊢; rw [hRextEq]; simp only [bagAdd]; omega))
      (hle04.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot0] at hq ⊢; rw [hRextEq]; simp only [bagAdd]; omega)) hCsWf
  have hNg4 : LiveNameIn H4 ngPfx pfxNm :=
    liveNameIn_mono_on hle04 (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, R_tot0]; rw [hRextEq]; simp only [bagAdd, rcUnit]; simp; omega)) hNgL
  by_cases hex0 : expTy = 0#64
  · rw [ite_eq_left hex0]; subst hex0; rw [ite_eq_left rfl] at hSt4 hB4
    unfold sfPropOomToWctx; rw [ite_eq_left rfl]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm4Full; fperm hm4Full,
      fun m5 hm5 => ?_⟩
    exact hOut 0#32 1#32 H4 tcCs R_pin ngPfx ngIdx pfxNm mEnv2 m5 hleMask04 hleRestMask04
      (by dsimp only [R_tot0] at hSt4; rw [hRextEq] at hSt4; exact hSt4)
      (by dsimp only [R_tot0] at hB4; rw [hRextEq] at hB4; exact hB4)
      hCs4 hNg4 hNgIdx hmEnv4 (fun q _ _ hq => hEnvDom2 q hq)
      (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (fun h => absurd rfl h)
      (by rw [hAextEq] at hm5; dsimp only [F_extFixed, F_extTail] at hm5
          unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm hm5)
  rw [ite_eq_right hex0]; rw [ite_eq_right hex0] at hSt4 hB4
  obtain ⟨expE, hexpL⟩ := hexp4 hex0
  have hPfCell : ∀ mx, F_extFixed mx → ∃ R0, (cell64 (mvTrig + 40#64) tPf' ⋆ R0) mx :=
    fun mx hmx => by
      dsimp only [F_extFixed] at hmx; unfold lkSfWpTriggerMem at hmx
      exact ⟨cell (t := i32) mvTrig tK' ⋆ cell (t := i32) (mvTrig + 4#64) t1 ⋆
        cell64 (mvTrig + 8#64) tPr' ⋆ cell64 (mvTrig + 16#64) tIn' ⋆
        cell64 (mvTrig + 24#64) tSc' ⋆ cell64 (mvTrig + 32#64) tFu' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        F_extTail, by fperm hmx⟩
  exact mv_verifyCore_mr128 api Ψ hΓ₀ hB hrt0 hmGe hRecAr hRextEq hAextEq hDisjCO hDisjBE hDisjBA
    hDisjEA hFrOExt hFrRest2 hEnvDom2 hPfL hRPf hle04 hleMask04 hleRestMask04 hSt4 hB4 hmEnv4 hCs4
    hNg4 hNgIdx hexpL hPfCell hm4Full
    (fun prfOk werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        h11 h12 hm5 =>
      hOut prfOk werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        h11 h12 (by dsimp only [F_extFixed, F_extTail] at hm5; fperm hm5))

private theorem mv_exec_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (bins : List VerifiedNativeBin) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest exBag : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {tK' t1 : BitVec 32} {tPr' tIn' tSc' tFu' tPf' : BitVec 64}
    {u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64}
    {nP nI : Nat} {pfE : LkExpr}
    {H : LkHeapMap} {mEnv mEnv2 mW0 mF0 m3 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (henv0 : envP ≠ 0#64)
    (htcSt0 : tcSt ≠ 0#64) (hmvTrig0 : mvTrig ≠ 0#64) (hmctx0 : mctx ≠ 0#64)
    (hpm0 : pm ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hk23 : tK' = 2#32 ∨ tK' = 3#32) (hroBad : ¬ (tK' = 2#32 ∧ roH = 0#64))
    (hPrN : LiveNatIn H tPr' nP)
    (hRPr : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tPr')
    (hInN : LiveNatIn H tIn' nI)
    (hRIn : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tIn')
    (hPfL : LiveExprIn H tPf' pfE)
    (hRPf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) tPf')
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hRextEq : R_ext = bagAdd exBag (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hMvDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM)
    (hRootsIn : SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes shWords rest)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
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
    (hAlg : LkAlgHeapInvLe M H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ Eq mF0) m3)
    (hPackExt1 : ∀ (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (u8' u9' : BitVec 64) (exBag' : Bag) (H' : LkHeapMap) (mX : Mem 64)
        (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8' u9' u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes
            mvM
          shWords rest rawOuter F_outer inHook H'
          (bagAdd exBag' (bagAdd (fun p =>
            rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p + rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ P_other) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
        shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' →
      Q (res, ()) m') :
    let S_a3 := lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
      lkNatFromU64Spec lkExprMkAppExtSpec
    let S_me := lkSfMkExpectedCsTypeSpec S_a3 lkDecExtCoreSpec lkNatFromU64Spec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_cp := lkSfV2ModeVCheckProofSpec S_me S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    let S_rj := lkSfModeVRunJitSpec Ψ lkDecExtCoreSpec
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec)
      (lkCpp0MkProdNatNatGenSpec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
    lkCps (lkSfModeVExecSpec S_cp S_rj) (rt, wctx, mctx, tK', ()) Q m3 := by
  dsimp only [lkCps, lkSfModeVExecSpec]
  refine mv_checkProof_mr128 api ro bins Ψ hΓ₀ hB hrt0 hwctx0 henv0 htcSt0 hmvTrig0 hmctx0 hmGe
    hRecAr hk23 hPrN hRPr hInN hRIn hPfL hRPf hFrO hRextEq hAextEq hCsWf hNgL hNgIdx hMvDen
    hRootsIn hDisjCO hDisjBE hDisjBA hDisjEA hmF0 hFrRest hmEnv2 hEnvDom2 hAlg hMpzR hm3
    fun prfOk werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5 hleMask05 hleRestMask05 hSt5 hB5
      hCs5 hNg5 hNgI5 hmEnv5 hEnvDom05 hDisjBE5 hDisjEA5 hPrfWerr hm5 => ?_
  dsimp only
  let R_tc5 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
  let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
  let A_ext5 : AllocMap := allocMapUnion cs5.bufLive rawOuter
  by_cases hpk : prfOk = 0#32
  · rw [ite_eq_left hpk]
    have hm5F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm5 : (Eq mF0 ⋆ _) m5)
    obtain ⟨mExt5, hP5, hmE5⟩ := hPackExt1 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 u8 u9 exBag H5 m5 _
      hleRestMask05 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hCs5 hNg5 hNgI5
      (by fperm hm5F)
    exact hOut 0#64 werr5 H5 R_ext5 A_ext5 mEnv5 mExt5 m5 hleMask05
      (by rw [ite_eq_left rfl]; exact hSt5) (by rw [ite_eq_left rfl]; exact hB5) hP5 hmEnv5
      hEnvDom05 hDisjBE5 hDisjEA5 (fun _ => rfl) (fun h => absurd rfl h) (by fperm hmE5)
  rw [ite_eq_right hpk]
  have hwerr50 : werr5 = 0#32 := hPrfWerr hpk; subst hwerr50
  exact mv_runJit_pack_mr128 ro bins Ψ hpm0 hroBad hRoGnd hPmGnd hJitExec hPrN hRPr hInN hRIn hFrO
    hMpzClRest hMvDen hRootsIn hmW0 hmF0 hmOrigWF hFrRest hleMask05 hleRestMask05 hSt5 hB5 hCs5
    hNg5 hNgI5 hmEnv5 hEnvDom05 hDisjBE5 hDisjEA5 hm5 hPackExt1 hOut

public section

/-- Full live hit/miss MR 128 total safety theorem for Tier 3 (`lk_sf_v2_mode_v_cb`) over
`SfV2AccelPlugExtInv` + MR 128 `LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov`! -/
theorem plug_modeVCb_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (bins : List VerifiedNativeBin) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hPlug : SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
      shWords rest rawOuter F_outer inHook H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe M H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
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
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
        shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' →
      Q (res, ()) m') :
    let S_a3 := lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
      lkNatFromU64Spec lkExprMkAppExtSpec
    let S_me := lkSfMkExpectedCsTypeSpec S_a3 lkDecExtCoreSpec lkNatFromU64Spec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_cp := lkSfV2ModeVCheckProofSpec S_me S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    let S_rj := lkSfModeVRunJitSpec Ψ lkDecExtCoreSpec
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec)
      (lkCpp0MkProdNatNatGenSpec
        (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
    lkCps (lkSfModeVCbSpec lkRoRecognizeWpTriggerSafeSpec
        (lkSfModeVCbGatesSpec lkSfCheckExprStd3Mr128Spec lkSfVerifyEnvPinnedRealSpec
          (lkSfModeVExecSpec S_cp S_rj)))
      (rt, wctx, e, mctx, ()) Q m := by
  have hRet0 : ∀ (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat) (A_ext' : AllocMap)
      (mEnv' mExt' m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
        shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' →
      Q (0#64, ()) m' :=
        fun werr' H' R_ext' A_ext' mEnv' mExt' m' hle hA hB' hP' hE' hD h1 h2 hm' =>
    hOut 0#64 werr' H' R_ext' A_ext' mEnv' mExt' m' hle (by rw [ite_eq_left rfl]; exact hA)
      (by rw [ite_eq_left rfl]; exact hB') hP' hE' hD h1 h2 (fun _ => rfl) (fun h => absurd rfl h)
      hm'
  have hPlugSave := hPlug
  rcases hPlug with ⟨hFrO, hEnvSubRest, hMpzClRest, exBag, hits, misses, rej, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hbins1, hbinsLe, hsing0, hshLen,
    hsba0, hzba0, hu640, hpExec0, hCsWf, hNgL, hNgIdx, hMvDen, hu64Den, hsbaDen, hzbaDen,
    hshDen, hRootsIn, hmExtBody⟩
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  have hmExtLift0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ F_rest) m :=
    sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtBody) (by fperm hm : (Eq mExt ⋆ _) m) |>
      fun h => by fperm h
  obtain ⟨mF0, mRemF0, huF0', hdF0', hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hmExtLift0 :
    (F_rest ⋆ _) m)
  have hmExtLift : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0', hdF0', rfl, hmRemF0⟩; fperm h1
  obtain ⟨mW0, mRemW0, huW0', hdW0', hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hm :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) m)
  have hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
    obtain ⟨mW1, mRemW1, huW1, hdW1, hmW1, hmRemW1⟩ := sep_iff.mp (by fperm hmRemF0 :
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mRemF0)
    have hWeq : mW1 = mW0 := plug_whnfCtx_det hmW1 hmW0; subst hWeq
    obtain ⟨mE1, _, huE1, _, hEqE1, _⟩ := sep_iff.mp (by fperm hmRemW1 : (Eq mEnv ⋆ _) mRemW1)
    subst hEqE1
    have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
      plug_mem_disj_not_both hdF0' hkF (by
        rw [← huW1, ← huE1]
        exact plug_mem_union_iff.mpr (Or.inr
          (plug_mem_union_iff.mpr (Or.inl hkE))))
    have hdWEF : mW1.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
      rcases plug_mem_union_iff.mp hkEF with hkE | hkF
      · exact plug_mem_disj_not_both hdW1 hkW (by
          rw [← huE1]; exact plug_mem_union_iff.mpr (Or.inl hkE))
      · exact plug_mem_disj_not_both hdF0' hkF (by
          rw [← huW1]; exact plug_mem_union_iff.mpr (Or.inl hkW))
    have h1 := sep_iff.mpr ⟨mW1, mEnv.union mF0, rfl, hdWEF, hmW1,
      sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
    fperm h1
  have hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none := fun p => by
    cases hc : tcCs.bufLive p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases ho : rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        exfalso
        obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp (by fperm hmExtBody :
          (tcCs.mem tcSt ⋆ (F_outer ⋆ _)) mExt)
        obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp h2
        exact plug_mem_disj_not_both hd
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf p c1 hc m1 h1)
          (by rw [← huO]; exact plug_mem_union_iff.mpr (Or.inl (hFrO p c2 ho mO hO)))
  dsimp only [lkCps, lkSfModeVCbSpec]
  rw [ite_eq_right (by rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hmctx0 h; exact he0 h)]
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨R0, hm0E⟩ := hmUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hm0E, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, hkCfg, mvTrig, roH, pm, cw, csH, pExec, u8, u9, u10, u11, u12, _,
    by fperm hmExtLift, ?_⟩
  by_cases hpm0 : pm = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hpm0))))]
    exact hRet0 0#32 H R_ext A_ext mEnv mExt m (LkHeapLeOn.refl _ _) hAlg hMpzR hPlugSave hmEnv
      (fun _ _ _ hq => hq) hDisjBE hDisjEA hm
  rw [ite_eq_right (by rintro (h | h | h | h | h)
                       · exact htcSt0 h
                       · exact hhkCfg0 h
                       · exact hmvTrig0 h
                       · exact hpExec0 h
                       · exact hpm0 h)]
  refine ⟨rsl, ev, _, by unfold lkSfHookCfgMem at hmExtLift; fperm hmExtLift, ?_⟩
  obtain ⟨w, mOk, mBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hAlg (by fperm hmExtLift :
      (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) m)
  have hRslOpt : rsl = 0#64 ∨ PlugRoName H mOk mBad rsl := by
    by_cases h0 : rsl = 0#64; · exact Or.inl h0
    have hR := hMvDen.1; unfold OptDen at hR
    cases hEq : mvM.rslWpName with
    | none => rw [hEq] at hR; exact absurd hR h0
    | some nm => rw [hEq] at hR; exact Or.inr ⟨hRoOk, hBad, nm, hR.2.2⟩
  have hEvOpt : ev = 0#64 ∨ PlugRoName H mOk mBad ev := by
    by_cases h0 : ev = 0#64; · exact Or.inl h0
    have hE' := hMvDen.2.1; unfold OptDen at hE'
    cases hEq : mvM.evalWpName with
    | none => rw [hEq] at hE'; exact absurd hE' h0
    | some nm => rw [hEq] at hE'; exact Or.inr ⟨hRoOk, hBad, nm, hE'.2.2⟩
  refine ⟨H, rcSupp (fun q => R_loc0 q + rcFull R_env R q), mOk, mBad, eE,
    t0, t1, t2, t3, t4, t5, t6, _,
    hRoOk, hBad, hE, hRE, hRslOpt, hEvOpt, hmvTrig0,
    by unfold lkSfWpTriggerMem at hmSp; unfold triggerMem; fperm hmSp,
    fun trRc tK' tPr' tIn' tSc' tFu' tPf' m1 hRecOk hm1 => ?_⟩
  have hm1Ext : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ Eq mF0) m1 := by
    have h1 := hRepackSp w.regs _ m1 (by unfold triggerMem at hm1; framecalc using hm1)
    unfold lkSfWpTriggerMem; framecalc using h1
  have hPackExt1 : ∀ (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (u8' u9' : BitVec 64) (exBag' : Bag) (H' : LkHeapMap) (mX : Mem 64)
      (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8' u9' u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes
            mvM
          shWords rest rawOuter F_outer inHook H'
          (bagAdd exBag' (bagAdd (fun p =>
            rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p + rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ P_other) mX := fun tcCs' R_pin' ngPfx' ngIdx' pfxNm' u8' u9' exBag' H' mX P_o
      hleRest hMpz' hCs' hNg' hNgI' hmX => by
    obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmX :
      ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8' u9' u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer) ⋆ P_o) mX)
    have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
        lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
      plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
    refine ⟨mExt', ⟨hFrO, hEnvSubRest, hMpz', exBag', hits, misses, rej, tcCs', R_pin',
      ngPfx', ngIdx', pfxNm', tK', t1, tPr', tIn', tSc', tFu', tPf', u8', u9', u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
      hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
      hpins0, hnp1, hnpLe, hpesLen, htbl0, hbins1, hbinsLe, hsing0, hshLen,
      hsba0, hzba0, hu640, hpExec0, hCs', hNg', hNgI',
      UnivArenaTotalSafetyWpLoop.modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn.1,
      let ⟨e0, hd0, hg0⟩ := hu64Den; ⟨e0, hDenMono _ _ hRootsIn.2.2.2.1 hd0, hg0⟩,
      let ⟨e0, hd0⟩ := hsbaDen; ⟨e0, hDenMono _ _ hRootsIn.2.1 hd0⟩,
      let ⟨e0, hd0⟩ := hzbaDen; ⟨e0, hDenMono _ _ hRootsIn.2.2.1 hd0⟩,
      fun sh hmem hne => let ⟨e0, hd0⟩ := hshDen sh hmem hne
        ⟨e0, hDenMono _ _ (hRootsIn.2.2.2.2 sh hmem hne) hd0⟩,
      hRootsIn, hmE'⟩, sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩⟩
  have hRet1 : ∀ mX, (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
      F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX := fun mX hmX => by
    have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
    obtain ⟨mExt1, hP1, hmE1⟩ := hPackExt1 tcCs R_pin ngPfx ngIdx pfxNm u8 u9 exBag H mX _
      (LkHeapLeOn.refl _ _) hMpzClRest hCsWf hNgL hNgIdx (by fperm hmXF)
    exact hRet0 0#32 H R_ext A_ext mEnv mExt1 mX (LkHeapLeOn.refl _ _) hAlg hMpzR
      (hRextEq ▸ hAextEq ▸ hP1) hmEnv (fun _ _ _ hq => hq) hDisjBE hDisjEA (by fperm hmE1)
  dsimp only
  by_cases hrc : trRc ≠ 0#32; · rw [ite_eq_left hrc]; exact hRet1 m1 hm1Ext
  rw [ite_eq_right hrc]
  obtain ⟨hk23, ⟨nP, hPrN, hRPr⟩, ⟨nI, hInN, hRIn⟩, _, ⟨pfE, hPfL, _, hRPf⟩⟩ :=
    hRecOk (Classical.not_not.mp hrc)
  refine ⟨tK', _, by unfold lkSfWpTriggerMem at hm1Ext; fperm hm1Ext, ?_⟩
  rw [ite_eq_right (by intro ⟨h2, h3⟩; rcases hk23 with rfl | rfl; exact h2 rfl; exact h3 rfl)]
  have hRoMem : ∃ R, (if tK' = 2#32 then cell64 (mctx + 24#64) roH ⋆ R else R) m1 := by
    by_cases h2 : tK' = 2#32
    · refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext
        A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig tK' t1 tPr' tIn' tSc' tFu' tPf' ⋆
        cell64 mctx tcSt ⋆ cell64 (mctx + 8#64) hkCfg ⋆ cell64 (mctx + 16#64) mvTrig ⋆
        cell64 (mctx + 32#64) pm ⋆ cell64 (mctx + 40#64) cw ⋆ cell64 (mctx + 48#64) csH ⋆
        cell64 (mctx + 56#64) pExec ⋆ cell64 (mctx + 64#64) u8 ⋆ cell64 (mctx + 72#64) u9 ⋆
        cell64 (mctx + 80#64) u10 ⋆ cell64 (mctx + 88#64) u11 ⋆ cell64 (mctx + 96#64) u12 ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords ⋆ univPinArrayMem pins pes ⋆
        F_outer ⋆ Eq mF0, by rw [ite_eq_left h2]; unfold lkSfModeVCtxMem at hm1Ext; fperm hm1Ext⟩
    · exact ⟨fun _ => True, by rw [ite_eq_right h2]; trivial⟩
  obtain ⟨Rro, hmRo⟩ := hRoMem
  refine ⟨roH, Rro, hmRo, ?_⟩
  by_cases hroBad : tK' = 2#32 ∧ roH = 0#64
  · rw [ite_eq_left hroBad]; exact hRet1 m1 hm1Ext
  rw [ite_eq_right hroBad]
  dsimp only [lkCps, lkSfModeVCbGatesSpec]
  refine ⟨envP, hkCfg, mvTrig, tPf', _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem lkSfWpTriggerMem at hm1Ext
    fperm hm1Ext, ?_⟩
  refine plug_checkExprStd3_mr128 hrt0 hAlg hMpzClRest hEnvSubRest hmEnv hPfL
    (by fperm hm1Ext) fun stdOk m2 hm2 => ?_
  dsimp only
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso]; exact hRet1 m2 (by fperm hm2)
  rw [ite_eq_right hso]
  refine ⟨pins, np, _, by unfold lkSfHookCfgMem at hm2; fperm hm2, ?_⟩
  have hPinsSub : ∀ pe ∈ pes, rcSupp rest pe.2.1 := fun pe hmem => by
    unfold rcSupp; exact mv_pin_ci_in_roots hMvDen.2.2.2.2.2.2 hRootsIn.1 hmem
  refine plug_verifyEnvPinned_envCov hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hAlg hMpzClRest
    hEnvSubRest hPinsSub hmEnv (by fperm hm2) fun pinOk mEnv2 m3 hmEnv2 hEnvDom2 hm3 => ?_
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    have hm3F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm3 : (Eq mF0 ⋆ _) m3)
    obtain ⟨mExt2, hP2, hmE2⟩ := hPackExt1 tcCs R_pin ngPfx ngIdx pfxNm u8 u9 exBag H m3 _
      (LkHeapLeOn.refl _ _) hMpzClRest hCsWf hNgL hNgIdx (by fperm hm3F)
    exact hRet0 0#32 H R_ext A_ext mEnv2 mExt2 m3 (LkHeapLeOn.refl _ _) hAlg hMpzR
      (hRextEq ▸ hAextEq ▸ hP2) hmEnv2 (fun q _ _ hq => hEnvDom2 q hq) hDisjBE hDisjEA
      (by fperm hmE2)
  rw [ite_eq_right hpo]
  exact mv_exec_mr128 api ro bins Ψ hΓ₀ hB hrt0 hwctx0 henv0 htcSt0 hmvTrig0 hmctx0 hpm0 hmGe
    hRecAr hRoGnd hPmGnd hJitExec hk23 hroBad hPrN hRPr hInN hRIn hPfL hRPf hFrO hMpzClRest
    hRextEq hAextEq hCsWf hNgL hNgIdx hMvDen hRootsIn hDisjCO hDisjBE hDisjBA hDisjEA hmW0 hmF0
    hmOrigWF hFrRest hmEnv2 hEnvDom2 hAlg hMpzR (by fperm hm3) hPackExt1 hOut

end -- public section

#assert_std3 plug_mkExpectedCsType_mr128
#assert_std3 plug_modeVRunJit_mr128
#assert_std3 plug_modeVCb_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugMvCb
