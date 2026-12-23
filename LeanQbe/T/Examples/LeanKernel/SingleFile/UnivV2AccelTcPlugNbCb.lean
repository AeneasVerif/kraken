/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5RecMr128
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugMvCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Live NativeBin4 & NativeBin5-Check Bridges (`SingleFile/UnivV2AccelTcPlugNbCb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) MR 128 live NativeBin proofs:

1. `plug_nb4MkExpTy_mr128`: builds expected 4-arg NativeBin proof type over MR 128 heap.
2. `plug_nb5CheckProof_mr128`: builds expected 5-arg NativeBin proof type and discharges
   `plug_verifyExpTy_mr128` + `lk_dec` cleanup over MR 128 heap.
3. `plug_nb4Cb_mr128`: full live hit/miss Tier-1 (`lk_sf_v2_native_bin_cb`) total safety over
   `SfV2AccelPlugExtInv` + MR 128 `LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNbCb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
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
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeRo (lkDecodeObjsRo_ctor_ro)
open UnivModeVTotalSafeGates
  (lkSfNbStrEqSliceRealSpec lkSfNbTableFindRealSpec SfNativeBinTableRo
   lkDataIsGround_lit lkDataIsGround_app)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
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
open UnivMpzBoundLePart1 UnivMpzBoundLePart2
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeBase (SfV2RootsIn lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeNb5Wp
  (lkSfV2NbCheckProofSpec lkSfV2NbVerifyExpTySpec lkSfV2NativeBinCbSpec
   lkSfV2Nb5TableFindSpec lkSfV2IsBaMkNameSpec)
open UnivV2AccelTcSafeNb5Wp2
  (lkSfV2Nb5RecognizeSpec lkSfV2Nb5CheckProofSpec lkSfV2Nb5RunBinSpec lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2AccelTcPlugNb5RecMr128 UnivV2AccelTcPlugMvCb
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

private theorem nb_pin_ci_in_roots {H : LkHeapMap} {rsl ev roH pm cw cs : BitVec 64}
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

private theorem nb_liveName_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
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

private theorem nb_table_split_one {ro : RoState} {tbl : BitVec 64} {m : Mem 64}
    {P : Mem 64 → Prop}
    (hm : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ P) m) :
    ∃ fnPtr F_tbl,
      ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr ∧
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P) m ∧
      ∀ m' P', (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P') m' →
        (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ P') m' := by
  obtain ⟨mT, mR, huT, hdT, ⟨hLenLe, entries, hEntL, hEntOk, hmT⟩, hmR⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨hAddr, _, _, _, _⟩ := hEntOk 0 (by decide) (by simp)
  have hmT' : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs)) mT := by
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      SfNativeBinTrigsMem, sep_emp] at hmT
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega]; fperm hmT
  refine ⟨ent.fnPtr, cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
      cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
      bytes ent.trigPtr trigBs, hAddr,
    by have h1 := sep_iff.mpr ⟨mT, mR, huT, hdT, hmT', hmR⟩; fperm h1,
    fun m' P' hm' => by
      obtain ⟨mT', mR', hu', hd', h1', h2'⟩ := sep_iff.mp (by fperm hm' :
        ((cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
          cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
          cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
          bytes ent.trigPtr trigBs) ⋆ P') m')
      refine sep_iff.mpr ⟨mT', mR', hu', hd', ⟨hLenLe, [(ent, trigBs)], rfl, hEntOk, ?_⟩, h2'⟩
      simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
        SfNativeBinTrigsMem, sep_emp]
      rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega] at h1'; fperm h1'⟩

public section

/-- MR 128 bridge for `lkSfNbMkExpectedTypeSpec` (4-arg NativeBin expected type builder) over
`LkTwoZoneExtInv + LkAlgHeapInvLe`. -/
theorem plug_nb4MkExpTy_mr128 {M : Nat}
    {rt nctx trig singHeads sh0 sbaH zbaH b0N b1N wc : BitVec 64}
    {shE sbaE zbaE : LkExpr} {n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hsh0 : sh0 ≠ 0#64)
    (hFr : LkExtFramed ext (cell64 (nctx + 48#64) singHeads ⋆ cell64 (nctx + 56#64) sbaH ⋆
      cell64 (nctx + 64#64) zbaH ⋆ cell64 trig 0#64 ⋆ cell64 (trig + 8#64) b0N ⋆
      cell64 (trig + 16#64) b1N ⋆ cell64 (trig + 40#64) wc ⋆ cell64 singHeads sh0 ⋆ F))
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hSh : LiveExprIn H sh0 shE) (hRSh : HeapReach H (rcSupp R) sh0)
    (hSba : LiveExprIn H sbaH sbaE) (hRSba : HeapReach H (rcSupp R) sbaH)
    (hZba : LiveExprIn H zbaH zbaE) (hRZba : HeapReach H (rcSupp R) zbaH)
    (hB0 : LiveNatIn H b0N n0) (hRB0 : HeapReach H (rcSupp R) b0N)
    (hNat1 : LiveNatIn H b1N n1) (hRB1 : HeapReach H (rcSupp R) b1N)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell64 (nctx + 48#64) singHeads ⋆ cell64 (nctx + 56#64) sbaH ⋆
      cell64 (nctx + 64#64) zbaH ⋆ cell64 trig 0#64 ⋆ cell64 (trig + 8#64) b0N ⋆
      cell64 (trig + 16#64) b1N ⋆ cell64 (trig + 40#64) wc ⋆ cell64 singHeads sh0 ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 (nctx + 48#64) singHeads ⋆ cell64 (nctx + 56#64) sbaH ⋆
        cell64 (nctx + 64#64) zbaH ⋆ cell64 trig 0#64 ⋆ cell64 (trig + 8#64) b0N ⋆
        cell64 (trig + 16#64) b1N ⋆ cell64 (trig + 40#64) wc ⋆ cell64 singHeads sh0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ eOut, LiveExprIn H' r eOut) → Q (r, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    lkCps (lkSfNbMkExpectedTypeSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec)
        (lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
      (rt, nctx, trig, ()) Q m := by
  dsimp only [lkCps, lkSfNbMkExpectedTypeSpec]
  refine ⟨singHeads, 0#64, sh0, _,
    by rw [show singHeads + 0#64 * 8#64 = singHeads by bv_omega]; fperm hm, ?_⟩
  rw [ite_eq_right hsh0]
  refine ⟨sbaH, b0N, _, by fperm hm, ?_⟩
  refine plug_mkAppBorrowedNat_mr128 hFr hSt hB hSba hRSba hB0 hRB0 (by fperm hm)
    fun eB0 H1 m1 hle1 hSt1 hB1 hm1 heB0 => ?_
  dsimp only
  by_cases h0 : eB0 = 0#64
  · rw [ite_eq_left h0]; subst h0; rw [ite_eq_left rfl] at hSt1 hB1
    exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hSt1)
      (by rw [ite_eq_left rfl]; exact hB1) (by fperm hm1) fun h => absurd rfl h
  rw [ite_eq_right h0]; rw [ite_eq_right h0] at hSt1 hB1
  have hSba1 := liveExprIn_mono_on hle1 (heapClosed_reach H _) hRSba hSba
  have hRSba1 : HeapReach H1 (rcSupp (rcAdd1 R eB0)) sbaH :=
    heapReach_mono_root (rcSupp_sub_add1 R eB0) _ (plug_heapReach_mono_on hle1 hRSba)
  have hB1_1 := liveNatIn_mono_on hle1 hRB1 hNat1
  have hRB1_1 : HeapReach H1 (rcSupp (rcAdd1 R eB0)) b1N :=
    heapReach_mono_root (rcSupp_sub_add1 R eB0) _ (plug_heapReach_mono_on hle1 hRB1)
  refine ⟨sbaH, b1N, _, by fperm hm1, ?_⟩
  refine plug_mkAppBorrowedNat_mr128 hFr hSt1 hB1 hSba1 hRSba1 hB1_1 hRB1_1 hm1
    fun eB1 H2 m2 hle2 hSt2 hB2 hm2 heB1 => ?_
  have hle02 := plug_heapLeOn_trans hle1 (hle2.anti (heapReach_mono_root (rcSupp_sub_add1 R eB0)))
  dsimp only
  by_cases h1 : eB1 = 0#64
  · rw [ite_eq_left h1]; subst h1; rw [ite_eq_left rfl] at hSt2 hB2
    refine lkAlgLe_dec hFr hSt2 hm2 fun _ H3 m3 hle3 hsub3 hSt3 hm3 => ?_
    have hB3 := plug_sub_mpzOnReach hB2 hle3 hsub3 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eB0 p hp)
    exact hQ 0#64 H3 m3 (plug_heapLeOn_trans hle02 hle3) (by rw [ite_eq_left rfl]; exact hSt3)
      (by rw [ite_eq_left rfl]; exact hB3) (by fperm hm3) fun h => absurd rfl h
  rw [ite_eq_right h1]; rw [ite_eq_right h1] at hSt2 hB2
  have hZba2 := liveExprIn_mono_on hle02 (heapClosed_reach H _) hRZba hZba
  have hRZba2 : HeapReach H2 (rcSupp (rcAdd1 (rcAdd1 R eB0) eB1)) zbaH :=
    heapReach_mono_root (fun q hq => rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 R eB0 q hq)) _
      (plug_heapReach_mono_on hle02 hRZba)
  refine ⟨zbaH, wc, _, by fperm hm2, ?_⟩
  refine plug_mkU64Expr_mr128 hFr hSt2 hB2 hZba2 hRZba2 hm2
    fun eB2 H3 m3 hle3 hSt3 hB3 hm3 heB2 => ?_
  have hle03 := plug_heapLeOn_trans hle02 (hle3.anti (heapReach_mono_root fun q hq =>
    rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 R eB0 q hq)))
  dsimp only
  by_cases h2 : eB2 = 0#64
  · rw [ite_eq_left h2]; subst h2; rw [ite_eq_left rfl] at hSt3 hB3
    refine lkAlgLe_dec hFr hSt3 hm3 fun _ H4 m4 hle4 hsub4 hSt4 hm4 => ?_
    have hB4 := plug_sub_mpzOnReach hB3 hle4 hsub4 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R eB0) eB1 p hp)
    refine lkAlgLe_dec hFr hSt4 hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
    have hle04 :=
      plug_heapLeOn_trans hle03 (hle4.anti (heapReach_mono_root (rcSupp_sub_add1 R eB0)))
    have hB5 := plug_sub_mpzOnReach hB4 hle5 hsub5 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eB0 p hp)
    exact hQ 0#64 H5 m5 (plug_heapLeOn_trans hle04 hle5) (by rw [ite_eq_left rfl]; exact hSt5)
      (by rw [ite_eq_left rfl]; exact hB5) (by fperm hm5) fun h => absurd rfl h
  rw [ite_eq_right h2]; rw [ite_eq_right h2] at hSt3 hB3
  have hSh3 := liveExprIn_mono_on hle03 (heapClosed_reach H _) hRSh hSh
  have hRSh3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 R eB0) eB1) eB2)) sh0 :=
    heapReach_mono_root (fun q hq =>
      rcSupp_sub_add1 _ eB2 q (rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 R eB0 q hq))) _
      (plug_heapReach_mono_on hle03 hRSh)
  have heB0_3 : LiveExprIn H3 eB0 _ :=
    liveExprIn_mono_on
      (plug_heapLeOn_trans hle2 (hle3.anti (heapReach_mono_root (rcSupp_sub_add1 _ eB1))))
      (heapClosed_reach H1 _) (TwoZoneReach.root (rcAdd1_self_pos R eB0)) (heB0 h0)
  have heB1_3 : LiveExprIn H3 eB1 _ :=
    liveExprIn_mono_on hle3 (heapClosed_reach H2 _)
      (TwoZoneReach.root (rcAdd1_self_pos _ eB1)) (heB1 h1)
  refine lkAlgLe_inc hSt3 (plug_liveExpr_liveObjAt hSh3) hm3 fun m4 hle4 hSt4 hm4 => ?_
  have hB4 := plug_inc_mpzOnReach hB3 ⟨hle4, plug_incAtN_sub H3 sh0⟩ hRSh3
  have hle04 := plug_heapLeOn_trans hle03 hle4.to_on
  have hSw1 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eB0) eB1) eB2) sh0 =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eB1) eB2) sh0) eB0 := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFr (hSw1 ▸ hSt4) (hSw1 ▸ hB4) (liveExprIn_mono hle4 hSh3)
    (liveExprIn_mono hle4 heB0_3) hm4 fun a1 H5 m5 hle5 hSt5 hB5 hm5 ha1 => ?_
  have hle05 := plug_heapLeOn_trans hle04 (hle5.anti (heapReach_mono_root fun q hq =>
    rcSupp_sub_add1 _ eB2 q (rcSupp_sub_add1 R eB1 q hq)))
  dsimp only
  by_cases ha10 : a1 = 0#64
  · rw [ite_eq_left ha10]; subst ha10; rw [ite_eq_left rfl] at hSt5 hB5
    refine lkAlgLe_dec hFr hSt5 hm5 fun _ H6 m6 hle6 hsub6 hSt6 hm6 => ?_
    have hB6 := plug_sub_mpzOnReach hB5 hle6 hsub6 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 (rcAdd1 R eB1) eB2 p hp)
    refine lkAlgLe_dec hFr hSt6 hm6 fun _ H7 m7 hle7 hsub7 hSt7 hm7 => ?_
    have hle06 :=
      plug_heapLeOn_trans hle05 (hle6.anti (heapReach_mono_root (rcSupp_sub_add1 R eB1)))
    have hB7 := plug_sub_mpzOnReach hB6 hle7 hsub7 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eB1 p hp)
    exact plug_dec1_noop (hQ 0#64 H7 m7 (plug_heapLeOn_trans hle06 hle7)
      (by rw [ite_eq_left rfl]; exact hSt7) (by rw [ite_eq_left rfl]; exact hB7) (by fperm hm7)
      fun h => absurd rfl h)
  rw [ite_eq_right ha10]; rw [ite_eq_right ha10] at hSt5 hB5
  obtain ⟨hle45, ha1L⟩ := ha1 ha10
  have hSw2 : rcAdd1 (rcAdd1 (rcAdd1 R eB1) eB2) a1 = rcAdd1 (rcAdd1 (rcAdd1 R eB2) a1) eB1 := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFr (hSw2 ▸ hSt5) (hSw2 ▸ hB5) ha1L
    (liveExprIn_mono (hle4.trans hle45) heB1_3) hm5 fun a2 H6 m6 hle6 hSt6 hB6 hm6 ha2 => ?_
  have hle06 := plug_heapLeOn_trans hle05 (hle6.anti (heapReach_mono_root (rcSupp_sub_add1 R eB2)))
  dsimp only
  by_cases ha20 : a2 = 0#64
  · rw [ite_eq_left ha20]; subst ha20; rw [ite_eq_left rfl] at hSt6 hB6
    refine lkAlgLe_dec hFr hSt6 hm6 fun _ H7 m7 hle7 hsub7 hSt7 hm7 => ?_
    have hB7 := plug_sub_mpzOnReach hB6 hle7 hsub7 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R eB2 p hp)
    exact plug_dec1_noop (plug_dec1_noop (hQ 0#64 H7 m7 (plug_heapLeOn_trans hle06 hle7)
      (by rw [ite_eq_left rfl]; exact hSt7) (by rw [ite_eq_left rfl]; exact hB7) (by fperm hm7)
      fun h => absurd rfl h))
  rw [ite_eq_right ha20]; rw [ite_eq_right ha20] at hSt6 hB6
  obtain ⟨hle56, ha2L⟩ := ha2 ha20
  have hSw3 : rcAdd1 (rcAdd1 R eB2) a2 = rcAdd1 (rcAdd1 R a2) eB2 := by
    funext q; simp only [rcAdd1]; omega
  refine plug_mkApp_mr128 hFr (hSw3 ▸ hSt6) (hSw3 ▸ hB6) ha2L
    (liveExprIn_mono ((hle4.trans hle45).trans hle56) (heB2 h2)) hm6
    fun a3 H7 m7 hle7 hSt7 hB7 hm7 ha3 => ?_
  exact plug_dec1_noop (plug_dec1_noop (plug_dec1_noop
    (hQ a3 H7 m7 (plug_heapLeOn_trans hle06 hle7) hSt7 hB7 (by fperm hm7) fun h => ⟨_, (ha3 h).2⟩)))

end -- public section

private theorem nb5_verify_and_clean_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer tcSt wctx nctx trBuf singH wpHead proofE b0N b1N
      baMk expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {tcCs : SfTcCaches}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {H H11 : LkHeapMap} {proofExpr expE : LkExpr}
    {mEnv mW0 mF0 m11 : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : LkExtFramed rawOuter F_outer)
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
      LkAlgHeapInvLe M H (fun p => R_tc p + rcFull R_env R_keep p))
    (hle011 : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapLeOn (HeapReach H (rcSupp (fun p => R_tc p + rcFull R_env R_keep p))) H H11)
    (hSt11 : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe M H11 (rcAdd1 (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) baMk) expTy))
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
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ F_outer ⋆ Eq mF0) m11)
    (hOut : ∀ (prfOk werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' → Q (prfOk, ()) m') :
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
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
  dsimp only [R_tc0] at hEqB
  dsimp only at hSt11 hB11
  rw [hEqB] at hSt11 hB11
  have hleEnv11 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H11 :=
    hle011.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, rcFull] at hq ⊢; omega)
  have hmEnv11 := lkEnvLiveMemVerCov_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
    simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv11 hmEnv
  have hCs11 := sfMemSafeCachesWf_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
    simp only [rcSupp] at hq ⊢; omega))
    (hle011.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp] at hq ⊢; omega)) hCsWf
  have hNg11 := liveNameIn_mono_on hle011 (heapClosed_reach H _) (TwoZoneReach.root (by
    simp only [rcSupp, rcUnit]; simp; omega)) hNg
  have hPrf11 := liveExprIn_mono_on hle011 (heapClosed_reach H _)
    (heapReach_mono_root hSubKeep _ hRPrf) hPrf
  have hRPrf11 : HeapReach H11 (rcSupp (fun p => R_env p + R_keepB p)) proofE :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp, R_keepB, rcAdd1] at hq ⊢; omega) _
      (plug_heapReach_mono_on (hle011.anti (heapReach_mono_root hSubKeep)) hRPrf)
  refine plug_verifyExpTy_mr128 api Ψ hΓ₀ (nctx := nctx) (trBuf := trBuf)
    hB hrt0 hmGe hRecAr hDisjBE hDisjBA hDisjEA hDisjCO hFrOuter hFrRestF0
    hSt11 hB11 hmEnv11 hCs11 hNg11 hNgIdx hPrf11 hRPrf11 hexpL
    (fun mx hmx => let ⟨R0, h0⟩ := hCells mx hmx; ⟨cell64 (nctx + 48#64) singH ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 singH wpHead ⋆ R0, by fperm h0⟩)
    hm11 fun prfOk werr12 H12 cs12 R_pin12 ngPfx12 ngIdx12 pfxNm12 mEnv12 m12 hle1112
      hSt12 hB12 hCs12 hNg12 hNgI12 hmEnv12 hDomE12 hDBE12 hDEA12 hPrfWerr hm12 => ?_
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
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx12 ngIdx12 ⋆ cs12.mem tcSt ⋆
       cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv12 ⋆ F_outer ⋆ Eq mF0) := by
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
          exact plug_mem_union_iff.mpr (Or.inl
            (hDomE12 q cr (by simp [allocMapUnion, hr]) hqE))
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
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrOuter q co ho m1 h1))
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
  have hle1213 : LkHeapLeOn (HeapReach H12 (rcSupp R_tot12)) H12 H13 := hle13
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
      ((lkHeapLeOn_mask (hle1213.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot12, rcFull] at hq ⊢; omega))).anti
        fun _ h => heapReach_mask_iff.mp h)
  have hCs13 := sfMemSafeCachesWf_mono_on hSt12.2.1 (fun q hq => hSt12.2.2.2.2.2.2.2 q (by
    simp only [rcSupp, R_tot12, R_tc12, rcAdd1] at hq ⊢; omega))
    (hle1213.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, R_tot12, R_tc12] at hq ⊢; omega)) hCs12
  have hNg13 := liveNameIn_mono_on hle1213 (heapClosed_reach H12 _) (TwoZoneReach.root (by
    simp only [rcSupp, R_tot12, R_tc12, rcUnit]; simp; omega)) hNg12
  have hmEnv13 := lkEnvLiveMemVerCov_mono_on hSt12.2.1 (fun q hq => hSt12.2.2.2.2.2.2.2 q (by
    simp only [rcSupp, R_tot12, rcAdd1, rcFull] at hq ⊢; omega))
    (hle1213.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, R_tot12, rcFull] at hq ⊢; omega)) hmEnv12
  have hm13F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm13 : (Eq mF0 ⋆ _) m13)
  exact hOut prfOk werr12 H13 cs12 R_pin12 ngPfx12 ngIdx12 pfxNm12 mEnv12 m13 hleMask013 hSt13 hB13
    hCs13 hNg13 hNgI12 hmEnv13 hDomE12 hDBE12 hDEA12 hPrfWerr (by fperm hm13F)

private theorem nb5_ctor2_ro_cells {H : LkHeapMap} {mOk m : Mem 64} {R_rem : Mem 64 → Prop}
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

private theorem nb5_frAll_werr1 {A_tot0 : AllocMap}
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

public section

/-- MR 128 bridge for `lkSfV2Nb5CheckProofSpec` (5-arg NativeBin expected type builder + Pass-1
proof verifier + `baMk` cleanup) over `LkTwoZoneExtInv + LkAlgHeapInvLe`. -/
theorem plug_nb5CheckProof_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer tcSt wctx nctx trBuf singH wpHead e baMkNm : BitVec 64}
    {e1P e2P e3P e4P aSymP aWP proofE b0N b1N : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {tcCs : SfTcCaches}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {baMkName : LkName}
    {H : LkHeapMap} {wpHeadE aSymE aWE proofExpr eE : LkExpr} {n0 n1 : Nat}
    {mEnv m : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwp0 : wpHead ≠ 0#64) (hba0 : baMkNm ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : LkExtFramed rawOuter F_outer)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe M H (fun p => R_tc p + rcFull R_env R_keep p))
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
    (hB0 : LiveNatIn H b0N n0)
    (hRB0 : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) b0N)
    (hB1 : LiveNatIn H b1N n1)
    (hRB1 : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) b1N)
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
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ F_outer ⋆ F_rest) m)
    (hOut : ∀ (prfOk werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' → Q (prfOk, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    lkCps (lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec)
        lkExprMkAppExtSpec lkDecExtCoreSpec S_ver)
      (rt, wctx, nctx, e, baMkNm, ()) Q m := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_tot0 : BitVec 64 → Nat := fun p => R_tc0 p + rcFull R_env R_keep p
  let A_tot0 : AllocMap :=
    allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)
  have hLiftCells : ∀ {mX : Mem 64} {PX : Mem 64 → Prop}, (F_outer ⋆ PX) mX →
      ∃ R0, (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 48#64) proofE ⋆ cell64 singH wpHead ⋆ R0) mX := fun {mX PX} hmX => by
    obtain ⟨mO, mP, hu, hd, hO, hP⟩ := sep_iff.mp hmX
    obtain ⟨R0, h0⟩ := hCells mO hO
    exact ⟨R0 ⋆ PX, by have h1 := sep_iff.mpr ⟨mO, mP, hu, hd, h0, hP⟩; fperm h1⟩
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
        exact plug_mem_union_iff.mpr (Or.inr
          (plug_mem_union_iff.mpr (Or.inl hkE))))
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
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ F_outer ⋆ Eq mF0)) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hFrAll : LkExtFramed A_tot0
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
       cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0) := by
    intro q c hq mx hmx; dsimp only [A_tot0] at hq; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
        ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mF0) ⋆ _) mx)
      rw [← hu]
      exact plug_mem_union_iff.mpr (Or.inl
        (hFrRestF0 q cr (by unfold allocMapUnion; rw [hr]) m1 h1))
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
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrOuter q co ho m1 h1))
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
  obtain ⟨⟨R00, hm00⟩, _⟩ := nb5_ctor2_ro_cells hRoOk hmSpOk hct0
  obtain ⟨⟨R10, hm10⟩, ⟨R11, hm11⟩⟩ := nb5_ctor2_ro_cells hRoOk hmSpOk hct1'
  obtain ⟨⟨R20, hm20⟩, _⟩ := nb5_ctor2_ro_cells hRoOk hmSpOk hct2'
  obtain ⟨⟨R30, hm30⟩, _⟩ := nb5_ctor2_ro_cells hRoOk hmSpOk hct3'
  obtain ⟨_, ⟨R41, hm41⟩⟩ := nb5_ctor2_ro_cells hRoOk hmSpOk hct4'
  obtain ⟨Rc0, hmRc0⟩ := hLiftCells (by fperm hm)
  dsimp only [lkCps]
  unfold lkSfV2Nb5CheckProofSpec
  dsimp only
  refine ⟨trBuf, singH, 0#64, wpHead, _,
    by rw [show singH + 0#64 * 8#64 = singH by bv_omega]; fperm hmRc0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact hwp0 h; exact hba0 h)]
  refine ⟨e1P, R00, hm00, aWP, R11, hm11, e2P, R10, hm10, e3P, R20, hm20,
    e4P, R30, hm30, aSymP, R41, hm41, ?_⟩
  have hSubKeep : ∀ q, 0 < R_env q + R_keep q → 0 < R_tot0 q := fun q hq => by
    dsimp only [R_tot0]; unfold rcFull; omega
  have hRetOom : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R_tot0)) H H' →
      LkAlgHeapInvLe M H' R_tot0 → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty A_tot0 ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ F_outer ⋆ Eq mF0)) m' → Q (0#32, ()) m' := fun H' m' hle hA hB' hm' => by
    have hm'F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm' : (Eq mF0 ⋆ _) m')
    have hleK : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_env p + R_keep p))) H H' :=
      hle.anti (heapReach_mono_root hSubKeep)
    have hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' :=
      hle.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega)
    have hCs' : SfMemSafeCachesWf H' R_pin tcCs :=
      sfMemSafeCachesWf_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
        simp only [rcSupp] at hq ⊢; omega))
        (hle.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot0, R_tc0] at hq ⊢; omega)) hCsWf
    have hNg' : LiveNameIn H' ngPfx pfxNm :=
      liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, R_tot0, R_tc0, rcUnit]; simp; omega)) hNg
    exact hOut 0#32 1#32 H' tcCs R_pin ngPfx ngIdx pfxNm mEnv m'
      ((lkHeapLeOn_mask hleK).anti fun _ h => heapReach_mask_iff.mp h) hA hB'
      hCs' hNg' hNgIdx (lkEnvLiveMemVerCov_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv hmEnv)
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
      fun mY hmY => ?_⟩
    exact hK mY (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm hmY)
  let P_rest15 : Mem 64 → Prop :=
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
    lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
    cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0
  have hFr15 : LkExtFramed A_tot0
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
        uc pi cpi cenv cver ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
       cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ F_outer ⋆ Eq mF0) :=
    fun q c hq mx hmx =>
      nb5_frAll_werr1 (P := P_rest15)
        (fun q' c' hq' mx' hmx' =>
          hFrAll q' c' hq' mx' (by dsimp only [P_rest15] at hmx'; fperm hmx'))
        q c hq mx (by dsimp only [P_rest15]; fperm hmx)
  refine lkAlgLe_inc hAlg (nb_liveName_liveObjAt hBa) hmF0Lift
    fun m1 hle1 hSt1 hm1 => ?_
  have hB1' := plug_inc_mpzOnReach hMpzR ⟨hle1, plug_incAtN_sub H baMkNm⟩
    (heapReach_mono_root hSubKeep _ hRBa)
  refine plug_mkConstNil_mr128 hFrAll hSt1 hB1' (liveNameIn_mono hle1 hBa) hm1
    fun baMk H2 m2 hle2 hSt2 hB2 hm2 hbaMk => ?_
  have hle02 := plug_heapLeOn_trans hle1.to_on hle2
  dsimp only
  by_cases hbm0 : baMk = 0#64
  · rw [ite_eq_left hbm0]; subst hbm0; rw [ite_eq_left rfl] at hSt2 hB2
    exact hProp15 _ m2 (by fperm hm2) _ fun m3 hm3 => hRetOom H2 m3 hle02 hSt2 hB2 (by fperm hm3)
  rw [ite_eq_right hbm0]; rw [ite_eq_right hbm0] at hSt2 hB2
  obtain ⟨hle12, hbaMkL⟩ := hbaMk hbm0
  have hle02s : H ⊆_heap H2 := hle1.trans hle12
  obtain ⟨Rc2, hmRc2⟩ := hLiftCells (by fperm hm2)
  refine ⟨b0N, _, by fperm hmRc2, ?_⟩
  refine plug_mkAppBorrowedNat_mr128 hFrAll hSt2 hB2 hbaMkL
    (TwoZoneReach.root (rcAdd1_self_pos R_tot0 baMk)) (liveNatIn_mono hle02s hB0)
    (heapReach_mono_root (rcSupp_sub_add1 _ baMk) _
      (plug_heapReach_mono_on hle02s.to_on (heapReach_mono_root hSubKeep _ hRB0)))
    hm2 fun eB0 H3 m3 hle3 hSt3 hB3 hm3 heB0 => ?_
  have hle03 := plug_heapLeOn_trans hle02s.to_on
    (hle3.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk)))
  dsimp only
  by_cases hb00 : eB0 = 0#64
  · rw [ite_eq_left hb00]; subst hb00; rw [ite_eq_left rfl] at hSt3 hB3
    refine hProp15 _ m3 (by fperm hm3) _ fun m4 hm4 => ?_
    refine lkAlgLe_dec hFr15 hSt3 (by fperm hm4) fun _ H4 m5 hle4 hsub4 hSt4 hm5 => ?_
    have hB4 := plug_sub_mpzOnReach hB3 hle4 hsub4 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 _ baMk p hp)
    exact hRetOom H4 m5 (plug_heapLeOn_trans hle03 hle4) hSt4 hB4 hm5
  rw [ite_eq_right hb00]; rw [ite_eq_right hb00] at hSt3 hB3
  obtain ⟨Rc3, hmRc3⟩ := hLiftCells (by fperm hm3)
  refine ⟨b1N, _, by fperm hmRc3, ?_⟩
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
    rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq)))
  dsimp only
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
    rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 _ eB0 q (rcSupp_sub_add1 _ baMk q hq))))
  dsimp only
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
    rcSupp_sub_add1 _ eB1 q (rcSupp_sub_add1 _ baMk q hq)))
  dsimp only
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
    (hle11.anti (heapReach_mono_root (rcSupp_sub_add1 _ baMk)))
  dsimp only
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
  exact nb5_verify_and_clean_mr128 api Ψ hΓ₀ hB hrt0 hmGe hRecAr hDisjBE hDisjBA hDisjEA hDisjCO
    hFrOuter hFrRest hFrRestF0 hmW0 hmF0 hmOrigWF hAlg hle011 hSt11 hB11 hmEnv hCsWf hNg hNgIdx
    hPrf hRPrf hexpL hCells (by fperm hm11) hOut

end -- public section

private theorem nb4_runBin_pack_mr128
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx sh0 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest exBag : Bag} {rawBase A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {cs5 : SfTcCaches} {R_pin5 : BitVec 64 → Nat}
    {ngPfx5 ngIdx5 : BitVec 64} {pfxNm5 : LkName}
    {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {b0N b1N proofE : BitVec 64} {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H H5 : LkHeapMap} {mEnv mEnv5 mW0 mF0 m5 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0L : LiveNatIn H b0N n0) (hb1L : LiveNatIn H b1N n1)
    (hRb0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b0N)
    (hRb1 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b1N)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hu64Den : ∃ e0, lkDecodeModel.den (H, AllocMap.empty) u64H (.expr e0) ∧
      lkDataIsGround e0.data = true)
    (hRootsIn : SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes [sh0] rest)
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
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
    (hDomE05 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv5)
    (hDBE5 : ∀ p, rawBase p = none ∨ allocMapUnion cs5.bufLive rawOuter p = none)
    (hDEA5 : ∀ p, allocMapUnion cs5.bufLive rawOuter p = none ∨ A p = none)
    (hm5 : (LkTwoZoneExtInv rt H5 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion cs5.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m5)
    (hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 : BitVec 64)
        (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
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
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
          tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
          pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX)
    (hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 (werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 →
          Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe M H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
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
    let S_u6 := lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec
    let S_rb4 := lkSfNbRunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec S_u6
    lkCps S_rb4 (rt, wctx, nbCtx, ()) Q m5 := by
  let R_tc5 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
  let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
  let A_ext5 : AllocMap := allocMapUnion cs5.bufLive rawOuter
  let R_tot5 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext5 q) + rcFull R_env R q
  obtain ⟨u64E, ⟨_, hu64L⟩, hu64G⟩ := hu64Den
  have hb0_5 := plug_liveNatIn_mono_on_mask hleMask05 hRb0 hb0L
  have hb1_5 := plug_liveNatIn_mono_on_mask hleMask05 hRb1 hb1L
  have hu64_5 := plug_liveExprIn_mono_on_mask hleRestMask05
    (TwoZoneReach.root hRootsIn.2.2.2.1) hu64L
  have hRu64_5 : HeapReach H5 (rcSupp R_tot5) u64H := TwoZoneReach.root (by
    dsimp only [R_tot5, R_ext5]; simp only [rcSupp, bagAdd]; have := hRootsIn.2.2.2.1; omega)
  obtain ⟨fnPtr5, F_tbl5, hAddr5, hm5Tbl, hRepTbl5⟩ := nb_table_split_one (by
    fperm hm5 : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ _) m5)
  have hFr5 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext5 A))
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr5 ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
       cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 72#64) u64H ⋆
       cell64 nbTrig 0#64 ⋆ cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
       cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
       (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv5 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx5 ngIdx5 ⋆ cs5.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 48#64) proofE ⋆
        cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 48#64) singH ⋆
        cell64 (nbCtx + 56#64) sbaH ⋆ cell64 (nbCtx + 64#64) zbaH ⋆
        cell64 (nbCtx + 80#64) nbMrd ⋆ cell64 (nbCtx + 88#64) nbFl ⋆
        cell64 (nbCtx + 96#64) nbRsv ⋆ lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        F_tbl5 ⋆ array64 singH [sh0] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0)) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hr]) _ hmOrigWF
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW']
        exact plug_mem_union_iff.mpr (Or.inl ((plug_whnfCtx_sameDom hmW0 hmW' q).mp hqW))
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv5 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl
            (hDomE05 q cr (by simp [allocMapUnion, hr]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
    | none =>
      rw [hr] at hq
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
        have hOld := hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) _ hmOrigWF
        rcases plug_mem_union_iff.mp hOld with hqW | hqEF
        · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
            (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ _) mx)
          rw [← huW']
          exact plug_mem_union_iff.mpr (Or.inl ((plug_whnfCtx_sameDom hmW0 hmW' q).mp hqW))
        · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
          · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv5 ⋆ _) mx)
            subst hmE'; rw [← huE']
            exact plug_mem_union_iff.mpr (Or.inl
              (hDomE05 q c (by simp [allocMapUnion, hr, hq]) hqE))
          · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
            subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  refine plug_nb4RunBin_mr128 hΨNb hAddr5 hfit hwLe hSt5 hB5 hFr5 hb0_5 hb1_5 hEnc0 hEnc1
    hu64_5 hRu64_5 hu64G
    (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm5Tbl; fperm hm5Tbl)
    (fun H6 v0' v1' m6 hle56 hSt6 hB6 hm6 => by
      refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm6; fperm hm6,
        fun m7 hm7 => ?_⟩
      have hm7T := hRepTbl5 m7 _ (by fperm hm7)
      have hleRestMask06 := plug_heapLeOn_trans hleRestMask05
        ((lkHeapLeOn_mask (hle56.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv56 : LkHeapLeOn (HeapReach H5 (rcSupp R_env)) H5 H6 :=
        hle56.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv6 : lkEnvLiveMemVerCov H6 R_env envP envVer lkenv mEnv5 :=
        lkEnvLiveMemVerCov_mono_on hSt5.2.1 (fun q hq => hSt5.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv56 hmEnv5
      have hCs6 : SfMemSafeCachesWf H6 R_pin5 cs5 :=
        sfMemSafeCachesWf_mono_on hSt5.2.1 (fun q hq => hSt5.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, bagAdd] at hq ⊢; omega))
          (hle56.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)) hCs5
      have hNg6 := liveNameIn_mono_on hle56 (heapClosed_reach H5 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, rcUnit]; simp; omega)) hNg5
      have hleMask06 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
        plug_heapLeOn_trans hleMask05
          ((lkHeapLeOn_mask (hle56.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp] at hq ⊢; omega))).anti
            fun _ h => heapReach_mask_iff.mp h)
      exact hRetZero 0#64 b0N b1N v0' v1' (BitVec.ofNat 64 workCap) proofE 1#32 H6 cs5 R_pin5
        ngPfx5 ngIdx5 pfxNm5 mEnv5 m7 hleMask06 hleRestMask06
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask06 hMpzClRest) hSt6 hB6 hCs6 hNg6 hNgI5 hmEnv6
        hDomE05 hDBE5 hDEA5
        (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem
            fperm hm7T))
    (fun outE H6 m6 outExpr hout0 hle56 hSt6 hB6 houtL houtG hm6 => by
      have hm6T := hRepTbl5 m6 _ (by fperm hm6)
      have hleRestMask06 := plug_heapLeOn_trans hleRestMask05
        ((lkHeapLeOn_mask (hle56.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv56 : LkHeapLeOn (HeapReach H5 (rcSupp R_env)) H5 H6 :=
        hle56.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv6 : lkEnvLiveMemVerCov H6 R_env envP envVer lkenv mEnv5 :=
        lkEnvLiveMemVerCov_mono_on hSt5.2.1 (fun q hq => hSt5.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv56 hmEnv5
      have hCs6 : SfMemSafeCachesWf H6 R_pin5 cs5 :=
        sfMemSafeCachesWf_mono_on hSt5.2.1 (fun q hq => hSt5.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, bagAdd] at hq ⊢; omega))
          (hle56.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)) hCs5
      have hNg6 := liveNameIn_mono_on hle56 (heapClosed_reach H5 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, rcUnit]; simp; omega)) hNg5
      have hleMask06 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
        plug_heapLeOn_trans hleMask05
          ((lkHeapLeOn_mask (hle56.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp] at hq ⊢; omega))).anti
            fun _ h => heapReach_mask_iff.mp h)
      have hEq6 : rcAdd1 R_tot5 outE =
          (fun q => (R_loc0 q + R_ext5 q) +
            rcFull R_env (if outE = 0#64 then R else rcAdd1 R outE) q) := by
        rw [ite_eq_right hout0]; funext q; dsimp only [R_tot5]; simp only [rcAdd1, rcFull]; omega
      rw [hEq6] at hSt6 hB6
      obtain ⟨mExt6, hP6, hmE6⟩ := hPackNb 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5
        H6 m6 _ hleRestMask06 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask06 hMpzClRest) hCs6
        hNg6 hNgI5 (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; fperm hm6T)
      exact hOut outE 0#32 H6 R_ext5 A_ext5 mEnv5 mExt6 m6 hleMask06 hSt6 hB6 hP6 hmEnv6
        hDomE05 hDBE5 hDEA5
        (fun h => absurd rfl h) (fun _ => ⟨outExpr, houtL, houtG⟩) (by fperm hmE6))

private theorem nb4_gates_exec_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx sh0 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest exBag : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {b0N b1N proofE : BitVec 64} {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {proofExpr : LkExpr}
    {H : LkHeapMap} {mEnv mEnv2 mW0 mF0 m3 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (henv0 : envP ≠ 0#64)
    (htcSt0 : tcSt ≠ 0#64) (hnbTrig0 : nbTrig ≠ 0#64) (hnbCtx0 : nbCtx ≠ 0#64)
    (hsing0 : singH ≠ 0#64) (hsh0 : sh0 ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0L : LiveNatIn H b0N n0) (hb1L : LiveNatIn H b1N n1)
    (hRb0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b0N)
    (hRb1 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b1N)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hPrfL : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) proofE)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hRextEq : R_ext = bagAdd exBag (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hu64Den : ∃ e0, lkDecodeModel.den (H, AllocMap.empty) u64H (.expr e0) ∧
      lkDataIsGround e0.data = true)
    (hsbaDen : ∃ e0, lkDecodeModel.den (H, AllocMap.empty) sbaH (.expr e0))
    (hzbaDen : ∃ e0, lkDecodeModel.den (H, AllocMap.empty) zbaH (.expr e0))
    (hshDen : ∀ sh ∈ ([sh0] : List (BitVec 64)), sh ≠ 0#64 →
      ∃ e0, lkDecodeModel.den (H, AllocMap.empty) sh (.expr e0))
    (hRootsIn : SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes [sh0] rest)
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
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m3)
    (hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 : BitVec 64)
        (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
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
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
          tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
          pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX)
    (hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 (werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 →
          Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe M H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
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
    let S_u6 := lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec
    let S_me := lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    let S_rb4 := lkSfNbRunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec S_u6
    lkCps (lkSfV2NbCheckProofSpec S_me S_ver) (rt, wctx, nbCtx, ())
      (fun (prfOk, ()) m4 =>
        if prfOk = 0#32 then Q (0#64, ()) m4
        else lkCps S_rb4 (rt, wctx, nbCtx, ()) Q m4) m3 := by
  dsimp only [lkCps]
  unfold lkSfV2NbCheckProofSpec
  dsimp only
  rw [ite_eq_right (by rintro (h | h | h); exact hrt0 h; exact hwctx0 h; exact hnbCtx0 h)]
  refine ⟨envP, tcSt, nbTrig, singH, 1#64, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem at hm3; fperm hm3, ?_⟩
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h)
    · exact henv0 h
    · exact htcSt0 h
    · exact hnbTrig0 h
    · exact hsing0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide))]
  refine ⟨0#64, proofE, _, by unfold lkSfNativeBinTrigMem at hm3; fperm hm3, ?_⟩
  have ⟨hPfNe0, hPfNotSc⟩ := plug_liveExpr_ne_and_notScalar hPrfL
  rw [ite_eq_right (by rintro (h | h | h); exact absurd h (by decide)
                       exact hPfNe0 h; rw [hPfNotSc] at h; cases h)]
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
  let F_ext4 : Mem 64 → Prop :=
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
      (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
      sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
    univPinArrayMem pins pes ⋆ F_outer
  have hFrO4 : LkExtFramed rawOuter F_ext4 := fun q c hq mx hmx => by
    obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by dsimp only [F_ext4] at hmx; fperm hmx :
      (F_outer ⋆ _) mx)
    rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q c hq m1 h1))
  have hFrAll2 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext A))
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
       cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
       lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
       cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F_ext4 ⋆ Eq mF0) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
        ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) ⋆ _) mx)
      rw [← hu]
      exact plug_mem_union_iff.mpr (Or.inl
        (hFrRest2 q cr (by unfold allocMapUnion; rw [hr]) m1 h1))
    | none =>
      rw [hr] at hq
      cases hae : A_ext q with
      | some cae =>
        rw [hAextEq] at hae; unfold allocMapUnion at hae
        cases hcs : tcCs.bufLive q with
        | some ccs =>
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (tcCs.mem tcSt ⋆ _) mx)
          rw [← hu]
          exact plug_mem_union_iff.mpr (Or.inl
            (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf q ccs hcs m1 h1))
        | none =>
          rw [hcs] at hae
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_ext4 ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO4 q cae hae m1 h1))
      | none =>
        rw [hae] at hq
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
          ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) ⋆ _) mx)
        rw [← hu]
        exact plug_mem_union_iff.mpr (Or.inl
          (hFrRest2 q c (by unfold allocMapUnion; rw [hr, hq]) m1 h1))
  let R_tot0 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext q) + rcFull R_env R q
  have hSubRest : ∀ q, 0 < rest q → 0 < R_tot0 q := fun q hq => by
    dsimp only [R_tot0]; rw [hRextEq]; simp only [bagAdd]; omega
  obtain ⟨shE, ⟨_, hShL⟩⟩ := hshDen sh0 (by simp) hsh0
  obtain ⟨sbaE, ⟨_, hSbaL⟩⟩ := hsbaDen; obtain ⟨zbaE, ⟨_, hZbaL⟩⟩ := hzbaDen
  let F_mk4 : Mem 64 → Prop :=
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
    lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
    cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
    cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆ cell64 (nbTrig + 48#64) proofE ⋆
    cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
    cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
    cell64 (nbCtx + 72#64) u64H ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
    cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
    univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0
  refine plug_nb4MkExpTy_mr128 (F := F_mk4) hsh0
    (fun q c hq mx hmx => hFrAll2 q c hq mx (by
      dsimp only [F_ext4, F_mk4] at hmx ⊢; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem
      simp only [array64, sep_emp]; fperm hmx))
    hAlg hMpzR hShL (TwoZoneReach.root (hSubRest _ (hRootsIn.2.2.2.2 sh0 (by simp) hsh0)))
    hSbaL (TwoZoneReach.root (hSubRest _ hRootsIn.2.1))
    hZbaL (TwoZoneReach.root (hSubRest _ hRootsIn.2.2.1))
    hb0L (heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRb0)
    hb1L (heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRb1)
    (by dsimp only [F_mk4]; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm3
        simp only [array64, sep_emp] at hm3; fperm hm3)
    fun expTy H4 m4 hle04 hSt4 hB4 hm4 hexp4 => ?_
  dsimp only
  have hm4Full : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F_ext4 ⋆ Eq mF0) m4 := by
    dsimp only [F_ext4, F_mk4] at hm4 ⊢; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem
    simp only [array64, sep_emp]; fperm hm4
  have hleRest04 := hle04.anti (heapReach_mono_root hSubRest)
  have hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
    (lkHeapLeOn_mask hleRest04).anti fun _ h => heapReach_mask_iff.mp h
  have hleEnv04 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H4 :=
    hle04.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp, rcFull] at hq ⊢; omega)
  have hmEnv4 : lkEnvLiveMemVerCov H4 R_env envP envVer lkenv mEnv2 :=
    lkEnvLiveMemVerCov_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
      simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv04 hmEnv2
  have hCs4 : SfMemSafeCachesWf H4 R_pin tcCs :=
    sfMemSafeCachesWf_mono_on hAlg.2.1 (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
      simp only [rcSupp] at hq ⊢; rw [hRextEq]; simp only [bagAdd]; omega))
      (hle04.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp] at hq ⊢; rw [hRextEq]; simp only [bagAdd]; omega)) hCsWf
  have hNg4 := liveNameIn_mono_on hle04 (heapClosed_reach H _) (TwoZoneReach.root (by
    simp only [rcSupp]; rw [hRextEq]; simp only [bagAdd, rcUnit]; simp; omega)) hNgL
  have hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
    (lkHeapLeOn_mask hle04).anti fun _ h =>
      heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _
        (heapReach_mask_iff.mp h)
  by_cases hex0 : expTy = 0#64
  · rw [ite_eq_left hex0]; subst hex0; rw [ite_eq_left rfl] at hSt4 hB4
    unfold sfPropOomToWctx; rw [ite_eq_left rfl]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm4Full; fperm hm4Full,
      fun m5 hm5 => ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
      (BitVec.ofNat 64 workCap) proofE 1#32 H4 tcCs R_pin ngPfx ngIdx pfxNm mEnv2 m5
      hleMask04 hleRestMask04 (lkMpzAllocClosedOn_mono hleRest04 hMpzClRest)
      (by rw [hRextEq] at hSt4; exact hSt4)
      (by rw [hRextEq] at hB4; exact hB4)
      hCs4 hNg4 hNgIdx hmEnv4 (fun q _ _ hq => hEnvDom2 q hq)
      (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
      (by rw [hAextEq] at hm5; dsimp only [F_ext4] at hm5
          unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm hm5)
  rw [ite_eq_right hex0]; rw [ite_eq_right hex0] at hSt4 hB4
  obtain ⟨expE, hexpL⟩ := hexp4 hex0
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_keep : BitVec 64 → Nat := fun q => R_loc0 q + exBag q + rest q + R q
  have hBagEq : (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) =
      (fun p => R_tc0 p + rcFull R_env R_keep p) := by
    funext q; dsimp only [R_tc0, R_keep]; rw [hRextEq]; simp only [bagAdd, rcFull]; omega
  rw [hBagEq] at hSt4 hB4
  have hPrf4 := liveExprIn_mono_on hle04 (heapClosed_reach H _)
    (heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRPrf) hPrfL
  have hRPrf4 : HeapReach H4 (rcSupp (fun p => R_env p + R_keep p)) proofE :=
    plug_heapReach_mono_on (hle04.anti (heapReach_mono_root fun q hq => by
      rw [hRextEq]; simp only [rcSupp, R_keep, bagAdd, rcFull] at hq ⊢; omega))
      (heapReach_mono_root (fun q hq => by
        simp only [rcSupp, R_keep, rcFull] at hq ⊢; omega) _ hRPrf)
  refine plug_verifyExpTy_mr128 api Ψ hΓ₀ (nctx := nbCtx) (trBuf := nbTrig)
    hB hrt0 hmGe hRecAr (hAextEq ▸ hDisjBE) hDisjBA (hAextEq ▸ hDisjEA) hDisjCO hFrO4 hFrRest2
    hSt4 hB4 hmEnv4 hCs4 hNg4 hNgIdx hPrf4 hRPrf4 hexpL
    (fun mx hmx => ⟨lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 nbTrig 0#64 ⋆ cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
        cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
        cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆
        cell64 (nbCtx + 48#64) singH ⋆ cell64 (nbCtx + 56#64) sbaH ⋆
        cell64 (nbCtx + 64#64) zbaH ⋆ cell64 (nbCtx + 72#64) u64H ⋆
        cell64 (nbCtx + 80#64) nbMrd ⋆ cell64 (nbCtx + 88#64) nbFl ⋆
        cell64 (nbCtx + 96#64) nbRsv ⋆ lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer,
      by dsimp only [F_ext4] at hmx; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
         fperm hmx⟩)
    (by rw [hAextEq] at hm4Full; fperm hm4Full)
    fun prfOk werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5 hle45 hSt5 hB5 hCs5 hNg5 hNgI5
      hmEnv5 hDomE5 hDBE5 hDEA5 hPrfWerr hm5 => ?_
  dsimp only
  let R_tc5 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs5 p + R_pin5 p + rcUnit ngPfx5 p
  let R_ext5 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc5 rest)
  let A_ext5 : AllocMap := allocMapUnion cs5.bufLive rawOuter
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
  have hleRestMask05 := plug_heapLeOn_trans hleRestMask04 hleRestMask45
  have hDomE05 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv5 :=
    fun q c hrb hq => hDomE5 q c hrb (hEnvDom2 q hq)
  by_cases hpk : prfOk = 0#32
  · rw [ite_eq_left hpk]
    exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
      (BitVec.ofNat 64 workCap) proofE werr5 H5 cs5 R_pin5 ngPfx5 ngIdx5 pfxNm5 mEnv5 m5
      hleMask05 hleRestMask05 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest)
      hSt5 hB5 hCs5 hNg5 hNgI5 hmEnv5 hDomE05 hDBE5 hDEA5 (by dsimp only [F_ext4] at hm5; fperm hm5)
  rw [ite_eq_right hpk]
  have hwerr50 : werr5 = 0#32 := hPrfWerr hpk; subst hwerr50
  exact nb4_runBin_pack_mr128 ro Ψ hΨNb hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hFrO hMpzClRest
    hu64Den hRootsIn hmW0 hmOrigWF hFrRest hleMask05 hleRestMask05 hSt5 hB5 hCs5 hNg5 hNgI5 hmEnv5
    hDomE05 hDBE5 hDEA5 (by dsimp only [F_ext4] at hm5; fperm hm5) hPackNb hRetZero hOut

public section

/-- Full live hit/miss MR 128 total safety theorem for Tier 1 (`lk_sf_v2_native_bin_cb`) on
`[bvSolveVerifiedBin]` over `SfV2AccelPlugExtInv` + MR 128 `LkTwoZoneExtInv + LkAlgHeapInvLe`. -/
theorem plug_nb4Cb_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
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
    (hPlug : SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
      pExec R_env pes mvM shWords rest rawOuter F_outer inHook H R_ext A_ext mExt)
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
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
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
    let S_u6 := lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec
    let S_me := lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    let S_rec4 := lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro)
      (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
        lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec)
    let S_rb4 := lkSfNbRunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec S_u6
    lkCps (lkSfV2NativeBinCbSpec S_rec4
        (lkSfNbCbGatesSpec lkSfCheckExprStd3Mr128Spec lkSfVerifyEnvPinnedRealSpec
          (lkSfV2NbCheckProofSpec S_me S_ver) S_rb4))
      (rt, wctx, e, nbCtx, ()) Q m := by
  rcases hPlug with ⟨hFrO, hEnvSubRest, hMpzClRest, exBag, hits, misses, rej, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hbins1, hbinsLe, hsing0, hshLen,
    hsba0, hzba0, hu640, hpExec0, hCsWf, hNgL, hNgIdx, hMvDen, hu64Den, hsbaDen, hzbaDen,
    hshDen, hRootsIn, hmExtBody⟩
  cases shWords with
  | nil => simp at hshLen
  | cons sh0 shTail =>
  cases shTail with
  | cons _ _ => simp at hshLen
  | nil =>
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
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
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
        exact plug_mem_union_iff.mpr (Or.inr
          (plug_mem_union_iff.mpr (Or.inl hkE))))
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
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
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
  have hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 : BitVec 64)
      (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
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
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
          tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
          pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX := fun w0 w1 w2 w3 w4 w5 w6 tcCs' R_pin' ngPfx' ngIdx'
      pfxNm' H' mX P_o hleRest hMpz' hCs' hNg' hNgI' hmX => by
    have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
    obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmXF :
      ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer) ⋆ (F_rest ⋆ P_o)) mX)
    have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
        lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
      plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
    refine ⟨mExt', ⟨hFrO, hEnvSubRest, hMpz', exBag, hits, misses, rej, tcCs', R_pin',
      ngPfx', ngIdx', pfxNm', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      w0, w1, w2, w3, w4, w5, w6, nbMrd, nbFl, nbRsv, rfl, rfl,
      hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
      hpins0, hnp1, hnpLe, hpesLen, htbl0, hbins1, hbinsLe, hsing0, hshLen,
      hsba0, hzba0, hu640, hpExec0, hCs', hNg', hNgI',
      UnivArenaTotalSafetyWpLoop.modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn.1,
      let ⟨e0, hd0, hg0⟩ := hu64Den; ⟨e0, hDenMono _ _ hRootsIn.2.2.2.1 hd0, hg0⟩,
      let ⟨e0, hd0⟩ := hsbaDen; ⟨e0, hDenMono _ _ hRootsIn.2.1 hd0⟩,
      let ⟨e0, hd0⟩ := hzbaDen; ⟨e0, hDenMono _ _ hRootsIn.2.2.1 hd0⟩,
      fun sh hmem hne => let ⟨e0, hd0⟩ := hshDen sh hmem hne
        ⟨e0, hDenMono _ _ (hRootsIn.2.2.2.2 sh hmem hne) hd0⟩,
      hRootsIn, hmE'⟩, by have h1 := sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩; fperm h1⟩
  have hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 (werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
      (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe M H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' mX
      hle hleR hMpz' hA' hB' hCs' hNg' hNgI' hmEnv' hDom' hDBE' hDEA' hmX => by
      obtain ⟨mExt', hP', hmE'⟩ := hPackNb w0 w1 w2 w3 w4 w5 w6 cs' R_pin' ngPfx' ngIdx' pfxNm' H'
        mX _ hleR hMpz' hCs' hNg' hNgI' (by fperm hmX)
      exact hOut 0#64 werr' H' _ _ mEnv' mExt' mX hle (by rw [ite_eq_left rfl]; exact hA')
        (by rw [ite_eq_left rfl]; exact hB') hP' hmEnv' hDom' hDBE' hDEA' (fun _ => rfl)
        (fun h => absurd rfl h) (by fperm hmE')
  dsimp only [lkCps, lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hnbCtx0 h; exact he0 h)]
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨R0, hm0E⟩ := hmUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hm0E, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, sbaH, zbaH, u64H, nbMrd, nbFl, nbRsv, _,
    by fperm hmExtLift, ?_⟩
  have hnp0 : np ≠ 0#64 := fun h => by rw [h] at hnp1; exact absurd hnp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h | h | h | h)
    · exact htcSt0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hnbTrig0 h
    · exact hsing0 h
    · exact hsba0 h
    · exact hzba0 h
    · exact hu640 h)]
  refine plug_nb4Recognize_noDepth (bins := [bvSolveVerifiedBin])
    (trW := [nb0, nb1, nb2, nb3, nb4, nb5, nb6]) rfl hAlg hE hRE
    (by unfold lkSfNativeBinTrigMem at hmExtLift
        simp only [array64, sep_emp, BitVec.add_assoc]; fperm hmExtLift)
    (fun trW' m1 hlen' hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      rcases trW' with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
        _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp at hlen')
      simp only [array64, sep_emp, BitVec.add_assoc] at hm1
      exact hRetZero w0 w1 w2 w3 w4 w5 w6 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m1
        (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
        hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
        (by rw [hAextEq] at hm1; unfold lkSfNativeBinTrigMem; simp only [array64,
          sep_emp]; fperm hm1))
    (fun i hi b0N b1N proofE b0 b1 workCap n0 n1 proofExpr m1 hfit hwLe hb0L hb1L hRb0 hRb1
        hEnc0 hEnc1 hPrfL hRPrf hm1 => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      have hm1T : (LkTwoZoneExtInv rt H LkPersistMap.empty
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
          lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
            (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
          lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
            sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
          lkSfV2AccelCtxMem actx mctx nbCtx ⋆
          SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
          univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m1 := by
        simp only [array64, sep_emp, BitVec.add_assoc] at hm1
        unfold lkSfNativeBinTrigMem; simp only [array64, sep_emp]; fperm hm1
      refine ⟨1#64, singH, 0#64, sh0, _, by
        rw [ite_eq_left (by decide : (0#64 : BitVec 64).ult 1#64 = true),
          show singH + 0#64 * 8#64 = singH by bv_omega]
        unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm1T
        simp only [array64, sep_emp] at hm1T
        fperm hm1T, ?_⟩
      by_cases hsh0 : sh0 = 0#64
      · rw [ite_eq_left (Or.inr hsh0)]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m1
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1T; exact hm1T)
      rw [ite_eq_right (by rintro (h | h); exact absurd h (by decide); exact hsh0 h)]
      dsimp only [lkCps, lkSfNbCbGatesSpec]
      refine ⟨envP, nbTrig, proofE, _, by
        unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm1T
        fperm hm1T, ?_⟩
      refine plug_checkExprStd3_mr128 hrt0 hAlg hMpzClRest hEnvSubRest hmEnv hPrfL (by fperm hm1T)
        fun stdOk m2 hm2 => ?_
      dsimp only
      by_cases hso : stdOk = 0#32
      · rw [ite_eq_left hso]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m2
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm2; fperm hm2)
      rw [ite_eq_right hso]
      refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; fperm hm2, ?_⟩
      have hPinsSub : ∀ pe ∈ pes, rcSupp rest pe.2.1 := fun pe hmem => by
        unfold rcSupp; exact nb_pin_ci_in_roots hMvDen.2.2.2.2.2.2 hRootsIn.1 hmem
      refine plug_verifyEnvPinned_envCov hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hAlg hMpzClRest
        hEnvSubRest hPinsSub hmEnv (by fperm hm2) fun pinOk mEnv2 m3 hmEnv2 hEnvDom2 hm3 => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv2 m3
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv2 (fun q _ _ hq => hEnvDom2 q hq) (hAextEq ▸ hDisjBE)
          (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm3; fperm hm3)
      rw [ite_eq_right hpo]
      exact nb4_gates_exec_mr128 api ro Ψ hΓ₀ hΨNb hB hrt0 hwctx0 henv0 htcSt0 hnbTrig0 hnbCtx0
        hsing0 hsh0 hmGe hRecAr hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hPrfL hRPrf hFrO
        hMpzClRest hRextEq hAextEq hCsWf hNgL hNgIdx hu64Den hsbaDen hzbaDen hshDen hRootsIn
        hDisjCO hDisjBE hDisjBA hDisjEA hmW0 hmF0 hmOrigWF hFrRest hmEnv2 hEnvDom2 hAlg hMpzR
        (by fperm hm3) hPackNb hRetZero hOut)

end -- public section

#assert_std3 plug_nb4MkExpTy_mr128
#assert_std3 plug_nb5CheckProof_mr128
#assert_std3 plug_nb4Cb_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNbCb
