/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Top-Level Single-File Total Memory Safety
(`SingleFile/UnivV2LoopAlignDriverTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves `v2AlignCheckSingleFileStd3_noMData_totalMemSafe`: full `ArenaSpecLiftNoWrap` total memory
safety (`0` leaks, `XPost := False`, writing an `8`-byte `hits` output buffer) for
`lk_sf_v2_check_single_file_std3` across ALL inputs in
`lkSfV2SingleFileStd3NoMDataDom slabLen maxArena` (100% of malformed streams + 100% of
`.mdata`-free LKSF streams including `bs_kissat*`) with **ZERO** memory-safety hooks!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti NativeBinWpCore
  NativeBinWp
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp2
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_dec)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain
open UnivV2LoopInvAlignState UnivV2LoopInvAlignDecode UnivV2LoopAlignDecodeWpOps
open UnivV2LoopAlignDecodeWpFile UnivV2LoopAlignDecodeWp
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverLoop UnivV2LoopAlignDriverDom UnivV2LoopAlignDriverTopBase
open UnivV2Std3GateWpTop (lkV2IndMkShortNameEqSpec)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverTop leaked arch imports: {arch.toList}"

/-! ## 1. Post-Decode Support & Teardown Helpers -/

private theorem dt_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hCl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  rcases hCl with ⟨Sok, _, hObj, hRoot⟩
  refine ⟨fun p => Sok p ∧ HeapReach H S1 p, fun _ hp => hp.2, fun p hp => ?_, fun r hr => ?_⟩
  · obtain ⟨o, hHo, hMpz, hEd⟩ := hObj p hp.1
    refine ⟨o, hHo, hMpz, fun q hq => ?_⟩
    rcases hEd q hq with h0 | hs | hok
    · exact Or.inl h0
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨hok, TwoZoneReach.step hp.2 hq⟩)
  · rcases hRoot r (hSub r hr) with h0 | hs | hok
    · exact Or.inl h0
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨hok, TwoZoneReach.root hr⟩)

private theorem dt_bagOfNzList_pos {xs : List (BitVec 64)} {p : BitVec 64}
    (hm : p ∈ xs) (hne : p ≠ 0#64) : 0 < bagOfNzList xs p := by
  induction xs with
  | nil => cases hm
  | cons x tl ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · dsimp only [bagOfNzList]; rw [ite_eq_right hne]; dsimp only [bagAdd, bagSingle]; simp; omega
    · have h := ih htl
      dsimp only [bagOfNzList]
      by_cases hx : x = 0#64
      · rw [ite_eq_left hx]; exact h
      · rw [ite_eq_right hx]; dsimp only [bagAdd]; omega

private theorem dt_optRawArray64_base {G : List RegionEntry → Prop} {st : DecodeSt} {dp : BitVec 64}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {m : Mem 64}
    (hdp : dp ≠ 0#64) (hm : optRawArray64 (lkDecodeModelV2NoMdGeom G) st dp dPtrs tokD m) :
    dp ∈ m := by
  unfold optRawArray64 at hm
  cases dPtrs with
  | nil => simp only [List.length_nil, ↓reduceIte] at hm; exact absurd hm.1 hdp
  | cons x xs =>
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte] at hm
    cases tokD with
    | none => exact False.elim hm
    | some cap =>
      have h0 := hm.2.2; rw [array64_cons] at h0
      exact sep_mem_of_left (by fperm h0 : (cell64 dp x ⋆ _) m) fun _ hc => dl_cell64_base hc

private theorem dt_arenaBuf_any_to_region88 {ab d0 d1 r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64}
    {e0 e1 : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) r0 r1 r2 r3 r4 r5 r6 r7 e0 e1) m) :
    region ab 88 m := by
  have h1 := sep_mono (P := cell64 ab d0) (fun _ hc => cell_to_region (b := 8) hc)
    (by fperm h : (cell64 ab d0 ⋆ _) m)
  have h2 := sep_mono (P := cell64 (ab + 8#64) d1) (fun _ hc => cell_to_region (b := 8) hc)
    (by fperm h1 : (cell64 (ab + 8#64) d1 ⋆ _) m)
  have h3 := sep_mono (P := lkSfModeVSpecMem (ab + 16#64) r0 r1 r2 r3 r4 r5 r6 r7 e0 e1)
    (fun _ hm => dt_mvSpec_to_region72 hm) (by fperm h2)
  have h16 : (region ab 16 ⋆ region (ab + 16#64) 72) m := by
    have t : ((region ab 8 ⋆ region (ab + 8#64) 8) ⋆ region (ab + 16#64) 72) m := by fperm h3
    rwa [region_merge_eq (n := 16) (by decide) (by decide)] at t
  rwa [region_merge_eq (n := 88) (by decide) (by decide)] at h16

private theorem dt_mv_err_teardown
    {slabPtr filePtr ab declsPtr : BitVec 64} {slabLen abCap : Nat}
    {bs : List UInt8} {st5 stE : DecodeSt} {ex5 exE : Bag}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {declsM : List LkDecl}
    {mrc : BitVec 32} {F_keep0 : Mem 64 → Prop} {m0 mE : Mem 64} {Q : Post [i64]}
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (hge88 : 88 ≤ abCap)
    (hnwAb : ab.toNat + abCap < 2 ^ 64) (hFitRt1600 : slabPtr.toNat + 1600 < 2 ^ 64)
    (hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hSlabBodyProps : ∀ q : BitVec 64,
      (slabPtr + 1600#64).toNat ≤ q.toNat →
      q.toNat < (slabPtr + 1600#64).toNat + ((BitVec.ofNat 64 slabLen).toNat - 1600) →
      q ∈ m0 ∧ (∀ mF, bytes filePtr bs mF → q ∉ mF) ∧ (∀ mK, F_keep0 mK → q ∉ mK))
    (habE : lkDecodeModel.rawLive stE ab 88 abCap)
    (hprE : (lkDecodeModelV2NoMdGeom fun regs =>
      ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600)
      |>.PreservesRoots st5 stE (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)))
    (hDomE : ∀ k, k ∈ mE ↔ k ∈ m0)
    (hmE : (lkV2NoMdGeomInv
        (fun regs => ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧
          r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600)
        slabPtr stE (bagAdd exE (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32
        0#32 ⋆
      optRawArray64 (lkDecodeModelV2NoMdGeom fun regs => ∀ r ∈ regs,
        r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600)
        st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0) mE)
    (hEnd : ∀ rc' mEnd Rh, (F_keep0 ⋆ Rh) mEnd → Q (rc', ()) mEnd) :
    lkCps v2FreeObjArraySpec
      (slabPtr, declsPtr, BitVec.ofNat 64 declsM.length, ())
      (fun () m1 => lkCps c0MheapFreeSpec (slabPtr, ab, ())
        (fun () m2 => ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m2 ∧
          lkCps lkRtDestroySpec (slabPtr, ())
            (fun () m3 => Q (if mrc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
              then 13#64 else mrc.setWidth 64, ()) m3)
            m2) m1) mE := by
  let G_slab : List RegionEntry → Prop := fun regs =>
    ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600
  have ⟨htzE, hInvE, _⟩ := dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv
    (rt := slabPtr) (st := stE)
    (roots := bagAdd exE (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))) (m := mE)
    (F := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#32 0#32 ⋆ optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0) (by fperm hmE)
  have hSpE : ∀ q c, stE.2 q = some c → q = ab ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) := by
    intro q c hq
    obtain ⟨mInvE, mRestE, huE, _, ⟨⟨wE, hGwE, _, _, _, hwE⟩, _⟩, hRestE⟩ :=
      sep_iff.mp (by
        fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel, lkDecodeRawSlack] hmE :
        (lkV2NoMdGeomInv G_slab slabPtr stE _ ⋆
          ((cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32
              0#32 ⋆ region (ab + 88#64) (abCap - 88)) ⋆
           (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
            (bytes filePtr bs ⋆ F_keep0)))) mE)
    have ⟨⟨r, hr, hrc⟩, hqNotW⟩ := dt_lkDecodeZone_ext_not_mem wE hFitRt1600
      (fun r' hr' k hk ⟨h1, h2⟩ => by
        have ⟨hb, _⟩ := hGwE r' hr'; unfold RegionEntry.contains at hk; rw [hb] at hk; omega)
      hq hwE
    have ⟨hbR, hcR⟩ := hGwE r hr
    unfold RegionEntry.contains at hrc; rw [hbR, hcR] at hrc
    have ⟨hqM0, hqNotF, hqNotK⟩ := hSlabBodyProps q hrc.1 hrc.2
    have hqInE : q ∈ mE := (hDomE q).mpr hqM0
    rw [← huE, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqInE
    have hqInR : q ∈ mRestE := hqInE.resolve_left hqNotW
    obtain ⟨mAbE, mR1, hu1, _, hAbE, hR1⟩ := sep_iff.mp hRestE
    rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqInR
    rcases hqInR with hqAb | hq1
    · left
      have hRegAb : region ab abCap mAbE := by
        obtain ⟨m88, mSl, hu88, hd88, h88, hSl⟩ := sep_iff.mp (by fperm hAbE :
          ((cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
            region (ab + 88#64) (abCap - 88)) mAbE)
        have h1 : (region ab 88 ⋆ region (ab + 88#64) (abCap - 88)) mAbE :=
          sep_iff.mpr ⟨m88, mSl, hu88, hd88, dt_arenaBuf_to_region88 h88, hSl⟩
        rwa [region_merge_eq (by omega : 88 + (abCap - 88) = abCap) (by omega)] at h1
      exact (dl_live_in_region_eq htzE habE.1 hq ⟨mAbE, hRegAb, hqAb⟩).1
    · obtain ⟨mArrE, mR2, hu2, _, hArrE, hR2⟩ := sep_iff.mp hR1
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq1
      rcases hq1 with hqArr | hq2
      · right
        unfold optRawArray64 at hArrE
        by_cases hlen0 : dPtrs.length = 0
        · rw [ite_eq_left hlen0] at hArrE
          rw [emp_iff.mp hArrE.2] at hqArr; exact False.elim (not_mem_empty hqArr)
        · rw [ite_eq_right hlen0] at hArrE
          cases tokD with
          | none => exact False.elim hArrE
          | some dCap =>
            obtain ⟨hd0, hDLive5, hDArrMem⟩ := hArrE
            have hDLiveE := hprE.2 declsPtr _ dCap hDLive5
            refine ⟨hd0, ?_⟩
            have hDReg : region declsPtr dCap mArrE := by
              dsimp only [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] at hDArrMem
              have h1 := sf_array64_to_region (base := declsPtr) (vs := dPtrs)
                (by have := hDLiveE.2.2.1; have := hDLiveE.2.2.2.2; omega) hDArrMem
              rwa [region_merge_eq (n := dCap) (by have := hDLiveE.2.2.1; omega)
                  (by have := hDLiveE.2.2.2.2; omega)] at h1
            exact (dl_live_in_region_eq htzE hDLiveE.1 hq ⟨mArrE, hDReg, hqArr⟩).1
      · obtain ⟨mFE, mKE, hu3, _, hFE, hKE⟩ := sep_iff.mp hR2
        rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq2
        rcases hq2 with hqF | hqK
        · exact False.elim (hqNotF mFE hFE hqF)
        · exact False.elim (hqNotK mKE hKE hqK)
  have hArrE_mono : (LkTwoZoneExtInv slabPtr stE.1 LkPersistMap.empty stE.2 ⋆
      optRawArray64 lkDecodeModel (stE.1, stE.2) declsPtr dPtrs tokD ⋆
      (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)) mE := by
    have h0 := sep_mono (P :=
      optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD)
      (P' := optRawArray64 lkDecodeModel (stE.1, stE.2) declsPtr dPtrs tokD)
      (fun mx hmx => by
        unfold optRawArray64 at hmx ⊢; by_cases hlen0 : dPtrs.length = 0
        · rw [ite_eq_left hlen0] at hmx ⊢; exact hmx
        · rw [ite_eq_right hlen0] at hmx ⊢
          cases tokD with
          | none => exact hmx
          | some dCap => exact ⟨hmx.1, hprE.2 declsPtr _ dCap hmx.2.1, hmx.2.2⟩) (by fperm htzE)
    fperm h0
  have hLen0Iff : dPtrs.length = 0 ↔ declsPtr = 0#64 := by
    obtain ⟨_, _, _, _, hArr, _⟩ := sep_iff.mp (by fperm hArrE_mono :
      (optRawArray64 lkDecodeModel (stE.1, stE.2) declsPtr dPtrs tokD ⋆ _) mE)
    unfold optRawArray64 at hArr; constructor
    · intro h0; rw [ite_eq_left h0] at hArr; exact hArr.1
    · intro hd0; by_cases h0 : dPtrs.length = 0; · exact h0
      rw [ite_eq_right h0] at hArr
      cases tokD with
      | none => exact False.elim hArr
      | some dCap => exact absurd hd0 hArr.1
  have hFrE : LkExtFramed (if dPtrs.length = 0 then stE.2 else stE.2.erase declsPtr)
      (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0) := by
    intro q c hq mx hmx
    have hqAb : q = ab := by
      by_cases h0 : dPtrs.length = 0
      · rw [ite_eq_left h0] at hq
        rcases hSpE q c hq with rfl | ⟨hne, _⟩; · rfl
        · exact absurd (hLen0Iff.mp h0) hne
      · rw [ite_eq_right h0] at hq
        have hneD : q ≠ declsPtr := fun he => by subst he; simp [AllocMap.erase] at hq
        rw [AllocMap.erase_ne _ hneD] at hq
        rcases hSpE q c hq with rfl | ⟨_, rfl⟩; · rfl
        · exact absurd rfl hneD
    subst hqAb
    exact sep_mem_of_left (by fperm hmx : (cell64 q declsPtr ⋆ _) mx) fun _ hc => dl_cell64_base hc
  have hInvE' : v2HeapInv stE.1 (bagAdd (bagOfNzList dPtrs) (bagAdd exE ex5)) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd, bagEmpty]; omega) hInvE
  have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [lkCps, v2FreeObjArraySpec]
  refine ⟨hslabNe, by rw [hLenTn]; omega, stE.1, stE.2, dPtrs, tokD, bagAdd exE ex5, _,
    by rw [hLenTn]; exact hdLen, hInvE', hFrE, hArrE_mono, fun H9 m9 _ _ _ hm9 => ?_⟩
  have hAbE9 : (if dPtrs.length = 0 then stE.2 else stE.2.erase declsPtr) ab = some abCap := by
    by_cases h0 : dPtrs.length = 0
    · rw [ite_eq_left h0]; exact habE.1
    · rw [ite_eq_right h0]
      have hd0 : declsPtr ≠ 0#64 := fun h => h0 (hLen0Iff.mpr h)
      have hAbNeD : ab ≠ declsPtr := fun he => by
        subst he; obtain ⟨mA, mB, _, hd1, hA, hB⟩ := sep_iff.mp (by fperm htzE :
          (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 ab dPtrs tokD ⋆
            (cell64 ab ab ⋆ _)) mE)
        have h0' : ab ∈ mA.inter mB := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨dt_optRawArray64_base hd0 hA, sep_mem_of_left hB fun _ hc => dl_cell64_base hc⟩
        rw [hd1] at h0'; exact ExtHashMap.not_mem_empty h0'
      rw [AllocMap.erase_ne _ hAbNeD]; exact habE.1
  have hFr9E : LkExtFramed ((if dPtrs.length = 0 then stE.2 else stE.2.erase declsPtr).erase ab)
      (bytes filePtr bs ⋆ F_keep0) := by
    intro q c hq
    have hneAb : q ≠ ab := fun he => by subst he; simp [AllocMap.erase] at hq
    rw [AllocMap.erase_ne _ hneAb] at hq
    exfalso
    by_cases h0 : dPtrs.length = 0
    · rw [ite_eq_left h0] at hq
      rcases hSpE q c hq with rfl | ⟨hne, _⟩; · exact hneAb rfl
      · exact hne (hLen0Iff.mp h0)
    · rw [ite_eq_right h0] at hq
      have hneD : q ≠ declsPtr := fun he => by subst he; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hneD] at hq
      rcases hSpE q c hq with rfl | ⟨_, rfl⟩; · exact hneAb rfl
      · exact hneD rfl
  exact dt_free_ab_rt_destroy_v2 (rc := mrc) habNe hge88 hnwAb hAbE9 hFr9E
    (by fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel, lkDecodeRawSlack] hm9)
    fun rc' mEnd Rh hmEnd =>
      hEnd (if mrc.setWidth 64 = 0#64 ∧ rc' ≠ 0#64 then 13#64 else mrc.setWidth 64) mEnd Rh hmEnd

private theorem dt_mv_ok_ext_support
    {slabPtr filePtr ab declsPtr rsl ev csH pins np : BitVec 64}
    {slabLen abCap pinCap : Nat} {bs : List UInt8}
    {st5 st6 : DecodeSt} {roots6 : Bag} {dPtrs : List (BitVec 64)} {tokD : Option Nat}
    {declsM : List LkDecl} {pes : List PinEntryTuple}
    {F_keep0 : Mem 64 → Prop} {m0 m6 : Mem 64}
    (hge88 : 88 ≤ abCap) (hnwAb : ab.toNat + abCap < 2 ^ 64)
    (hFitRt1600 : slabPtr.toNat + 1600 < 2 ^ 64)
    (hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600)
    (hPesL : pes.length = np.toNat)
    (hSlabBodyProps : ∀ q : BitVec 64,
      (slabPtr + 1600#64).toNat ≤ q.toNat →
      q.toNat < (slabPtr + 1600#64).toNat + ((BitVec.ofNat 64 slabLen).toNat - 1600) →
      q ∈ m0 ∧ (∀ mF, bytes filePtr bs mF → q ∉ mF) ∧ (∀ mK, F_keep0 mK → q ∉ mK))
    (hab6 : lkDecodeModel.rawLive st6 ab 88 abCap)
    (hPinLive6 : lkDecodeModel.rawLive st6 pins (np.toNat * 32) pinCap)
    (hpr6 : ∀ p sz cap, lkDecodeModel.rawLive st5 p sz cap → lkDecodeModel.rawLive st6 p sz cap)
    (hDom6 : ∀ k, k ∈ m6 ↔ k ∈ m0)
    (htz6 : (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      optRawArray64 (lkDecodeModelV2NoMdGeom fun regs => ∀ r ∈ regs,
        r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600)
        st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0) m6)
    (hm6 : (lkV2NoMdGeomInv
        (fun regs => ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧
          r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600)
        slabPtr st6 roots6 ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      optRawArray64 (lkDecodeModelV2NoMdGeom fun regs => ∀ r ∈ regs,
        r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600)
        st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0) m6) :
    ∀ q c, st6.2 q = some c → q = pins ∨ q = ab ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) := by
  let G_slab : List RegionEntry → Prop := fun regs =>
    ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600
  intro q c hq
  obtain ⟨mInv6, mRest6, hu6a, _, ⟨⟨w6, hGw6, _, _, _, hw6⟩, _⟩, hRest6⟩ :=
    sep_iff.mp (by
      fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel, lkDecodeRawSlack] hm6 :
      (lkV2NoMdGeomInv G_slab slabPtr st6 roots6 ⋆
        ((univPinArrayMem pins pes ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32)) ⋆
         ((cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
           lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
           region (ab + 88#64) (abCap - 88)) ⋆
          (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
           (bytes filePtr bs ⋆ F_keep0))))) m6)
  have ⟨⟨r, hr, hrc⟩, hqNotW⟩ := dt_lkDecodeZone_ext_not_mem w6 hFitRt1600
    (fun r' hr' k hk ⟨h1, h2⟩ => by
      have ⟨hb, _⟩ := hGw6 r' hr'; unfold RegionEntry.contains at hk; rw [hb] at hk; omega)
    hq hw6
  have ⟨hbR, hcR⟩ := hGw6 r hr
  unfold RegionEntry.contains at hrc; rw [hbR, hcR] at hrc
  have ⟨hqM0, hqNotF, hqNotK⟩ := hSlabBodyProps q hrc.1 hrc.2
  have hqIn6 : q ∈ m6 := (hDom6 q).mpr hqM0
  rw [← hu6a, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqIn6
  have hqInR : q ∈ mRest6 := hqIn6.resolve_left hqNotW
  obtain ⟨mPin6, mR1, hu1, _, hPin6, hR1⟩ := sep_iff.mp hRest6
  rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqInR
  rcases hqInR with hqPin | hq1
  · left
    have hRegP1 := univPinArrayMem_to_region
      (by rw [hPesL]; have := hPinLive6.2.2.1; have := hPinLive6.2.2.2.2; omega) hPin6
    rw [hPesL] at hRegP1
    have hRegP : region pins pinCap mPin6 := by
      rwa [region_merge_eq (n := pinCap) (by have := hPinLive6.2.2.1; omega)
        (by have := hPinLive6.2.2.2.2; omega)] at hRegP1
    exact (dl_live_in_region_eq (by fperm htz6 :
      (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆ _) m6)
      hPinLive6.1 hq ⟨mPin6, hRegP, hqPin⟩).1
  · obtain ⟨mAb6, mR2, hu2, _, hAb6, hR2⟩ := sep_iff.mp hR1
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq1
    rcases hq1 with hqAb | hq2
    · right; left
      have hRegAb : region ab abCap mAb6 := by
        obtain ⟨m88, mSl, hu88, hd88, h88, hSl⟩ := sep_iff.mp (by fperm hAb6 :
          ((cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32) ⋆
            region (ab + 88#64) (abCap - 88)) mAb6)
        have h1 : (region ab 88 ⋆ region (ab + 88#64) (abCap - 88)) mAb6 :=
          sep_iff.mpr ⟨m88, mSl, hu88, hd88, dt_arenaBuf_any_to_region88 h88, hSl⟩
        rwa [region_merge_eq (n := abCap) (by omega) (by omega)] at h1
      exact (dl_live_in_region_eq (by fperm htz6 :
        (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆ _) m6)
        hab6.1 hq ⟨mAb6, hRegAb, hqAb⟩).1
    · obtain ⟨mArr6, mR3, hu3, _, hArr6, hR3⟩ := sep_iff.mp hR2
      rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq2
      rcases hq2 with hqArr | hq3
      · right; right
        unfold optRawArray64 at hArr6
        by_cases hlen0 : dPtrs.length = 0
        · rw [ite_eq_left hlen0] at hArr6
          rw [emp_iff.mp hArr6.2] at hqArr; exact False.elim (not_mem_empty hqArr)
        · rw [ite_eq_right hlen0] at hArr6
          cases tokD with
          | none => exact False.elim hArr6
          | some dCap =>
            obtain ⟨hd0, hDLive5, hDArrMem⟩ := hArr6
            have hDLive6 := hpr6 declsPtr _ dCap hDLive5
            refine ⟨hd0, ?_⟩
            have hDReg : region declsPtr dCap mArr6 := by
              dsimp only [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] at hDArrMem
              have h1 := sf_array64_to_region (base := declsPtr) (vs := dPtrs)
                (by have := hDLive6.2.2.1; have := hDLive6.2.2.2.2; omega) hDArrMem
              rwa [region_merge_eq (n := dCap) (by have := hDLive6.2.2.1; omega)
                  (by have := hDLive6.2.2.2.2; omega)] at h1
            exact (dl_live_in_region_eq (by fperm htz6 :
              (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆ _) m6)
              hDLive6.1 hq ⟨mArr6, hDReg, hqArr⟩).1
      · obtain ⟨mF6, mK6, hu4, _, hF6, hK6⟩ := sep_iff.mp hR3
        rw [← hu4, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq3
        rcases hq3 with hqF | hqK
        · exact False.elim (hqNotF mF6 hF6 hqF)
        · exact False.elim (hqNotK mK6 hK6 hqK)

private theorem dt_post_jit_teardown
    {G_slab : List RegionEntry → Prop}
    {slabPtr filePtr hitsPtr ab declsPtr rsl ev csH pins np hitsOut : BitVec 64}
    {rc : BitVec 32} {abCap pinCap : Nat} {bs : List UInt8}
    {st5 st6 : DecodeSt} {H7 : LkHeapMap} {ext7 : AllocMap}
    {ex5 ex6 ex7 : Bag} {dPtrs : List (BitVec 64)} {tokD : Option Nat}
    {declsM : List LkDecl} {pes : List PinEntryTuple}
    {mOutBase m7 : Mem 64} {Q : Post [i64]}
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (habOff16 : ab + 16#64 ≠ 0#64)
    (hPinsNe : pins ≠ 0#64) (hge88 : 88 ≤ abCap) (hnwAb : ab.toNat + abCap < 2 ^ 64)
    (hnp1 : 1 ≤ np.toNat) (hPesL : pes.length = np.toNat)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hab6 : lkDecodeModel.rawLive st6 ab 88 abCap)
    (hPinLive6 : lkDecodeModel.rawLive st6 pins (np.toNat * 32) pinCap)
    (hpr6 : ∀ p sz cap, lkDecodeModel.rawLive st5 p sz cap → lkDecodeModel.rawLive st6 p sz cap)
    (hKeep7 : ∀ q c, (q = pins ∨ q ∈ mOutBase) → st6.2 q = some c → ext7 q = some c)
    (hmOut6 : (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      region (ab + 88#64) (abCap - 88) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) mOutBase)
    (hInv7 : v2HeapInv H7 (bagAdd ex7
      (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)
        (bagAdd ex6 (bagAdd ex5 (bagOfNzList dPtrs))))))
    (hFr7 : LkExtFramed ext7
      (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
       univPinArrayMem pins pes ⋆
       region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
       (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase))
    (hm7 : (LkTwoZoneExtInv slabPtr H7 LkPersistMap.empty ext7 ⋆
      lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase) m7)
    (hEnd : ∀ rc' mEnd Rh,
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) mEnd → Q (rc', ()) mEnd) :
    lkCps v2FreeModeVSpecSpec (slabPtr, ab + 16#64, ())
      (fun () m8 => ∃ d1 n1 R8, (cell64 ab d1 ⋆ cell64 (ab + 8#64) n1 ⋆ R8) m8 ∧
        lkCps v2FreeObjArraySpec (slabPtr, d1, n1, ())
          (fun () m9 => lkCps c0MheapFreeSpec (slabPtr, ab, ())
            (fun () m10 => ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m10 ∧
              lkCps lkRtDestroySpec (slabPtr, ())
                (fun () m11 => Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                  then 13#64 else rc.setWidth 64, ()) m11) m10) m9) m8) m7 := by
  let F_init : Mem 64 → Prop := if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp
  let rest6 := bagAdd ex6 (bagAdd ex5 (bagOfNzList dPtrs))
  have hPinE7 : ext7 pins = some pinCap := hKeep7 pins pinCap (Or.inl rfl) hPinLive6.1
  have hAbInOut : ab ∈ mOutBase :=
    sep_mem_of_left (by fperm hmOut6 : (cell64 ab declsPtr ⋆ _) mOutBase)
      fun _ hc => dl_cell64_base hc
  have hAbE7 : ext7 ab = some abCap := hKeep7 ab abCap (Or.inr hAbInOut) hab6.1
  have hFixedF7 : ∀ m1 m2,
      (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
       ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase)) m1 →
      (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
       ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase)) m2 →
      ∀ k, k ∈ m1 ↔ k ∈ m2 :=
    dt_fixedDom_sep
      (dt_fixedDom_mvSpec (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32)
      (dt_fixedDom_sep (dt_fixedDom_ifCell64 hitsPtr hitsOut) (dt_fixedDom_eq mOutBase))
  have hFr7Er : LkExtFramed (ext7.erase pins)
      (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
       ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase)) :=
    dt_fixedDom_framed_peel
      (by fperm hm7 : (LkTwoZoneExtInv slabPtr H7 LkPersistMap.empty ext7 ⋆
        (univPinArrayMem pins pes ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32)) ⋆
        (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
          ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase))) m7)
      hPinE7
      (fun mp hmp => by
        have h1 := univPinArrayMem_to_region
          (by rw [hPesL]; have := hPinLive6.2.2.1; have := hPinLive6.2.2.2.2; omega) hmp
        rw [hPesL] at h1
        rwa [region_merge_eq (n := pinCap) (by have := hPinLive6.2.2.1; omega)
          (by have := hPinLive6.2.2.2.2; omega)] at h1)
      hFixedF7 (fun q c hq mx hmx => hFr7 q c hq mx (by fperm hmx))
  have hInv7' : v2HeapInv H7 (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt 0#64)
      (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt csH)
        (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) (bagAdd ex7 rest6)))))))) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [sfModeVRootsBag, rest6, bagAdd, bagOfOpt, bagEmpty]; omega) hInv7
  dsimp only [lkCps, v2FreeModeVSpecSpec]
  rw [ite_eq_right (not_or.mpr ⟨hslabNe, habOff16⟩)]
  refine ⟨H7, ext7, rsl, ev, 0#64, 0#64, 0#64, csH, pins, np, 1#32, 0#32, pes, some pinCap,
    bagAdd ex7 rest6, (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase,
    by rw [ite_eq_right hPinsNe]
       exact ⟨hPesL, by have := hPinLive6.2.2.1; have := hPinLive6.2.2.2.2; omega,
         pinCap, rfl, ⟨hPinE7, hPinLive6.2⟩⟩,
    hInv7',
    by rw [ite_eq_right hPinsNe]; exact hFr7Er,
    by dsimp only [Option.elim, lkDecodeRawSlack]
       fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] hm7,
    fun H8 m8 _ _ hInv8 hm8 => ?_⟩
  rw [ite_eq_right hPinsNe] at hm8
  have hFr8 : LkExtFramed (ext7.erase pins)
      (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase)) := by
    intro q c hq mx hmx
    obtain ⟨_, mF7, _, _, _, hF7m⟩ := sep_iff.mp (by fperm hm7 :
      ((LkTwoZoneExtInv slabPtr H7 LkPersistMap.empty ext7 ⋆ univPinArrayMem pins pes ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32)) ⋆
       (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
         ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase))) m7)
    have hqIn7 : q ∈ mF7 := hFr7Er q c hq mF7 hF7m
    have hDom78 : ∀ m1 m2,
        (lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
         ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase)) m1 →
        (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
         ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase)) m2 →
        ∀ k, k ∈ m1 ↔ k ∈ m2 := by
      intro m1 m2 h1 h2 k
      obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
      obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
      rw [← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
      refine or_congr ?_ (dt_fixedDom_sep (dt_fixedDom_ifCell64 hitsPtr hitsOut)
        (dt_fixedDom_eq mOutBase) b1 b2 hb1 hb2 k)
      exact dt_fixedDom_region (ab + 16#64) 72 a1 a2
        (dt_mvSpec_to_region72 ha1) (dt_mvSpec_to_region72 ha2) k
    exact (hDom78 mF7 mx hF7m hmx q).mp hqIn7
  have hDeclNePin : declsPtr ≠ 0#64 → declsPtr ≠ pins := fun hd0 he => by
    obtain ⟨mA, mB, _, hd1, hA, hB⟩ := sep_iff.mp (by fperm hm7 :
      (univPinArrayMem pins pes ⋆ (Eq mOutBase ⋆ _)) m7)
    have h0 : pins ∈ mA.inter mB := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      exact ⟨dl_pins_base (by omega) hA,
        sep_mem_of_left hB fun _ h => h ▸ he ▸ sep_mem_of_left
          (by fperm hmOut6 :
            (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
            (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
              cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
              region (ab + 88#64) (abCap - 88) ⋆ F_init)) mOutBase)
          fun _ hO => dt_optRawArray64_base hd0 hO⟩
    rw [hd1] at h0; exact ExtHashMap.not_mem_empty h0
  have hArrLift : ∀ mx, optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD mx →
      optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD mx := by
    intro mx hmx; unfold optRawArray64 at hmx ⊢; by_cases hlen0 : dPtrs.length = 0
    · rw [ite_eq_left hlen0] at hmx ⊢; exact hmx
    · rw [ite_eq_right hlen0] at hmx ⊢
      cases htk : tokD with
      | none => rw [htk] at hmx; exact hmx
      | some dCap =>
        rw [htk] at hmx
        have hL6 := hpr6 declsPtr _ dCap hmx.2.1
        have hd0 : declsPtr ≠ 0#64 := hmx.1
        have hInOut : declsPtr ∈ mOutBase :=
          sep_mem_of_left
            (by fperm hmOut6 :
              (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
              (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                region (ab + 88#64) (abCap - 88) ⋆ F_init)) mOutBase)
            fun _ hO => dt_optRawArray64_base hd0 hO
        have hL7 := hKeep7 declsPtr dCap (Or.inr hInOut) hL6.1
        exact ⟨hd0, ⟨by dsimp only; rw [AllocMap.erase_ne ext7 (hDeclNePin hd0)]; exact hL7, hL6.2⟩,
          hmx.2.2⟩
  have hm8Unp : (LkTwoZoneExtInv slabPtr H8 LkPersistMap.empty (ext7.erase pins) ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
      optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      region (ab + 88#64) (abCap - 88) ⋆ F_init) m8 := by
    have h1 := sep_mono (P := Eq mOutBase) (fun _ he => he ▸ hmOut6)
      (by fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] hm8)
    have h2 := sep_mono hArrLift (by fperm h1)
    dsimp only [F_init]; fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] h2
  refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm8Unp, ?_⟩
  have hInv8' : v2HeapInv H8 (bagAdd (bagOfNzList dPtrs) (bagAdd ex7 (bagAdd ex6 ex5))) :=
    v2HeapInv_weaken (fun q => by dsimp only [rest6, bagAdd]; omega) hInv8
  have hFixedFInit : ∀ m1 m2, F_init m1 → F_init m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
    dsimp only [F_init]; by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh]; exact dt_fixedDom_cell64 hitsPtr 0#64
    · rw [ite_eq_right hh]; exact dt_fixedDom_emp
  have hFixedRest8 : ∀ m1 m2,
      (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
       bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
       cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
       region (ab + 88#64) (abCap - 88) ⋆ F_init) m1 →
      (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
       bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
       cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
       region (ab + 88#64) (abCap - 88) ⋆ F_init) m2 →
      ∀ k, k ∈ m1 ↔ k ∈ m2 :=
    dt_fixedDom_sep (dt_fixedDom_sep (dt_fixedDom_sep (dt_fixedDom_sep
      (dt_fixedDom_sep (dt_fixedDom_sep
        (dt_fixedDom_mvSpec (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32)
        (dt_fixedDom_ifCell64 hitsPtr hitsOut))
        (dt_fixedDom_bytes filePtr bs))
        (dt_fixedDom_cell64 ab declsPtr))
        (dt_fixedDom_cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length)))
        (dt_fixedDom_region (ab + 88#64) (abCap - 88))) hFixedFInit
  have hFr8Unp : LkExtFramed (ext7.erase pins)
      (optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD ⋆
       (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
        bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        region (ab + 88#64) (abCap - 88) ⋆ F_init)) := by
    intro q c hq mx hmx
    obtain ⟨_, mF8, _, _, _, hF8m⟩ := sep_iff.mp (by
      fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] hm8 :
      (LkTwoZoneExtInv slabPtr H8 LkPersistMap.empty (ext7.erase pins) ⋆
        (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
          ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ Eq mOutBase))) m8)
    have hqInF8 : q ∈ mF8 := hFr8 q c hq mF8 hF8m
    have hF8Unp : (optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD ⋆
        (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
         (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
         bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
         cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
         region (ab + 88#64) (abCap - 88) ⋆ F_init)) mF8 := by
      have t1 := sep_mono (P := Eq mOutBase) (fun _ he => he ▸ hmOut6) (by fperm hF8m)
      have t2 := sep_mono hArrLift (by fperm t1)
      dsimp only [F_init]; fperm t2
    have hFixedArr : ∀ m1 m2,
        optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD m1 →
        optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD m2 →
        ∀ k, k ∈ m1 ↔ k ∈ m2 := by
      intro m1 m2 ha1 ha2 k
      unfold optRawArray64 at ha1 ha2; by_cases hlen0 : dPtrs.length = 0
      · rw [ite_eq_left hlen0] at ha1 ha2
        exact dt_fixedDom_emp m1 m2 ha1.2 ha2.2 k
      · rw [ite_eq_right hlen0] at ha1 ha2
        cases tokD with
        | none => exact False.elim ha1
        | some dCap =>
          have hR1 : region declsPtr dCap m1 := by
            have h0 := sf_array64_to_region (base := declsPtr) (vs := dPtrs)
              (by have := ha1.2.1.2.2.1; have := ha1.2.1.2.2.2.2; omega) ha1.2.2
            dsimp only [lkDecodeModel, lkDecodeRawSlack] at h0
            rwa [region_merge_eq (n := dCap) (by have := ha1.2.1.2.2.1; omega)
              (by have := ha1.2.1.2.2.2.2; omega)] at h0
          have hR2 : region declsPtr dCap m2 := by
            have h0 := sf_array64_to_region (base := declsPtr) (vs := dPtrs)
              (by have := ha2.2.1.2.2.1; have := ha2.2.1.2.2.2.2; omega) ha2.2.2
            dsimp only [lkDecodeModel, lkDecodeRawSlack] at h0
            rwa [region_merge_eq (n := dCap) (by have := ha2.2.1.2.2.1; omega)
              (by have := ha2.2.1.2.2.2.2; omega)] at h0
          exact dt_fixedDom_region declsPtr dCap m1 m2 hR1 hR2 k
    exact (dt_fixedDom_sep hFixedArr hFixedRest8 mF8 mx hF8Unp hmx q).mp hqInF8
  have hLen0Iff : dPtrs.length = 0 ↔ declsPtr = 0#64 := by
    obtain ⟨_, _, _, _, hArr, _⟩ := sep_iff.mp (by fperm hm8Unp :
      (optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD ⋆ _) m8)
    unfold optRawArray64 at hArr; constructor
    · intro h0; rw [ite_eq_left h0] at hArr; exact hArr.1
    · intro hd0; by_cases h0 : dPtrs.length = 0; · exact h0
      rw [ite_eq_right h0] at hArr
      cases tokD with
      | none => exact False.elim hArr
      | some dCap => exact absurd hd0 hArr.1
  have hFr8Arr : LkExtFramed (if dPtrs.length = 0 then ext7.erase pins
      else (ext7.erase pins).erase declsPtr)
      (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
       bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
       cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
       region (ab + 88#64) (abCap - 88) ⋆ F_init) := by
    by_cases hlen0 : dPtrs.length = 0
    · rw [ite_eq_left hlen0]
      intro q c hq mx hmx
      have hd0 : declsPtr = 0#64 := hLen0Iff.mp hlen0
      exact hFr8Unp q c hq mx (by
        unfold optRawArray64; rw [ite_eq_left hlen0]
        exact sep_mono (fun _ h => ⟨hd0, h⟩) (by rw [emp_sep]; exact hmx))
    · rw [ite_eq_right hlen0]
      obtain ⟨_, _, _, _, hArr, _⟩ := sep_iff.mp (by fperm hm8Unp :
        (optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs tokD ⋆ _) m8)
      unfold optRawArray64 at hArr; rw [ite_eq_right hlen0] at hArr
      cases tokD with
      | none => exact False.elim hArr
      | some dCap =>
        exact dt_fixedDom_framed_peel
          (by fperm hm8Unp : (LkTwoZoneExtInv slabPtr H8 LkPersistMap.empty (ext7.erase pins) ⋆
            optRawArray64 lkDecodeModel (H8, ext7.erase pins) declsPtr dPtrs (some dCap) ⋆
            (lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
             (if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆
             bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
             cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
             region (ab + 88#64) (abCap - 88) ⋆ F_init)) m8)
          hArr.2.1.1
          (fun mp hmp => by
            unfold optRawArray64 at hmp; rw [ite_eq_right hlen0] at hmp
            have h0 := sf_array64_to_region (base := declsPtr) (vs := dPtrs)
              (by have := hmp.2.1.2.2.1; have := hmp.2.1.2.2.2.2; omega) hmp.2.2
            dsimp only [lkDecodeModel, lkDecodeRawSlack] at h0
            rwa [region_merge_eq (n := dCap) (by have := hmp.2.1.2.2.1; omega)
              (by have := hmp.2.1.2.2.2.2; omega)] at h0)
          hFixedRest8 hFr8Unp
  have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [lkCps, v2FreeObjArraySpec]
  refine ⟨hslabNe, by rw [hLenTn]; omega, H8, ext7.erase pins, dPtrs, tokD,
    bagAdd ex7 (bagAdd ex6 ex5), _, by rw [hLenTn]; exact hdLen, hInv8', hFr8Arr,
    by fperm hm8Unp, fun H9 m9 _ _ _ hm9 => ?_⟩
  have hAbE9 : (if dPtrs.length = 0 then ext7.erase pins
      else (ext7.erase pins).erase declsPtr) ab = some abCap := by
    have hAbNeP : ab ≠ pins := fun he => by
      subst he; obtain ⟨mA, mB, _, hd0, hA, hB⟩ := sep_iff.mp (by fperm hm7 :
        (univPinArrayMem ab pes ⋆ (Eq mOutBase ⋆ _)) m7)
      have h0 : ab ∈ mA.inter mB := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨dl_pins_base (by omega) hA, sep_mem_of_left hB fun _ h => h ▸ hAbInOut⟩
      rw [hd0] at h0; exact ExtHashMap.not_mem_empty h0
    by_cases hlen0 : dPtrs.length = 0
    · rw [ite_eq_left hlen0, AllocMap.erase_ne _ hAbNeP]; exact hAbE7
    · rw [ite_eq_right hlen0]
      have hd0 : declsPtr ≠ 0#64 := fun h => hlen0 (hLen0Iff.mpr h)
      have hAbNeD : ab ≠ declsPtr := fun he => by
        subst he; obtain ⟨mA, mB, _, hd1, hA, hB⟩ := sep_iff.mp (by fperm hmOut6 :
          (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 ab dPtrs tokD ⋆
            (cell64 ab ab ⋆ _)) mOutBase)
        have h0 : ab ∈ mA.inter mB := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨dt_optRawArray64_base hd0 hA, sep_mem_of_left hB fun _ hc => dl_cell64_base hc⟩
        rw [hd1] at h0; exact ExtHashMap.not_mem_empty h0
      rw [AllocMap.erase_ne _ hAbNeD, AllocMap.erase_ne _ hAbNeP]; exact hAbE7
  have hFr9Ab : LkExtFramed ((if dPtrs.length = 0 then ext7.erase pins
      else (ext7.erase pins).erase declsPtr).erase ab)
      (bytes filePtr bs ⋆
        ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ F_init)) :=
    dt_fixedDom_framed_peel
      (by fperm hm9 : (LkTwoZoneExtInv slabPtr H9 LkPersistMap.empty _ ⋆
        (cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
          lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
          region (ab + 88#64) (abCap - 88)) ⋆
        (bytes filePtr bs ⋆
          ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hitsOut) ⋆ F_init))) m9)
      hAbE9
      (fun mp hmp => by
        obtain ⟨m88, mSl, hu88, hd88, h88, hSl⟩ := sep_iff.mp (by fperm hmp :
          ((cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
            region (ab + 88#64) (abCap - 88)) mp)
        have h1 : (region ab 88 ⋆ region (ab + 88#64) (abCap - 88)) mp :=
          sep_iff.mpr ⟨m88, mSl, hu88, hd88, dt_arenaBuf_to_region88 h88, hSl⟩
        rwa [region_merge_eq (by omega : 88 + (abCap - 88) = abCap) (by omega)] at h1)
      (dt_fixedDom_sep (dt_fixedDom_bytes filePtr bs)
        (dt_fixedDom_sep (dt_fixedDom_ifCell64 hitsPtr hitsOut) hFixedFInit))
      (fun q c hq mx hmx => hFr8Arr q c hq mx (by fperm hmx))
  exact dt_free_ab_rt_destroy_v2 (rc := rc) habNe hge88 hnwAb hAbE9 hFr9Ab
    (by fperm hm9) fun rc' mEnd Rh hmEnd =>
      hEnd (if rc.setWidth 64 = 0#64 ∧ rc' ≠ 0#64 then 13#64 else rc.setWidth 64) mEnd Rh
        (by dsimp only [F_init] at hmEnd; fperm hmEnd)

private theorem dt_mk_out {slabPtr hitsPtr : BitVec 64} {slabLen : Nat}
    {m' : Mem 64} {hits : BitVec 64} {Rh : Mem 64 → Prop}
    (hm' : ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m') :
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
        (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
      outs.size = 1 ∧ outs[0]!.length = 8 := by
  have hCell : ∃ v Rh', (cell64 hitsPtr v ⋆ Rh') m' := by
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨0#64, _, by fperm hm'⟩
    · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨hits, _, by fperm hm'⟩
  obtain ⟨v, Rh', hmV⟩ := hCell
  have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 v.toInt) := by
    have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 v.toInt)
      (by rw [Int.toBytes_length]; decide) hmV
    rwa [Int.toBytes_length] at h0
  exact ⟨#[Int.toBytes 8 v.toInt], ArenaReadsOuts.singleton (j := 1) (len := 8)
    (bs := Int.toBytes 8 v.toInt) (by simpa using hld), rfl, by simp [Int.toBytes_length]⟩

private theorem dt_writeOptU64_init {ro : RoState} {filePtr slabPtr hitsPtr : BitVec 64}
    {bs : List UInt8} {slabN : Nat} {m0 : Mem 64} {k : Mem 64 → Prop}
    (hdisj0 : m0.inter ro.mem = ∅)
    (hmFull : (bytes filePtr bs ⋆ region slabPtr slabN ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0)
    (hk : ∀ m0b, m0b.inter ro.mem = ∅ → (∀ j, j ∈ m0b ↔ j ∈ m0) →
      (bytes filePtr bs ⋆ region slabPtr slabN ⋆
        (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
        (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0b → k m0b) :
    sfWriteOptU64 hitsPtr 0#64 m0 k := by
  dsimp only [sfWriteOptU64]
  by_cases hh : hitsPtr = 0#64
  · rw [ite_eq_left hh] at hmFull ⊢
    exact hk m0 hdisj0 (fun _ => Iff.rfl) (by rw [ite_eq_left hh]; fperm hmFull)
  · rw [ite_eq_right hh] at hmFull ⊢
    let F_init : Mem 64 → Prop := if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp
    obtain ⟨m1, m2, hu, hd, hm1, ⟨old, hm2⟩⟩ := sep_iff.mp (by fperm hmFull :
      ((bytes filePtr bs ⋆ region slabPtr slabN ⋆ F_init) ⋆
        fun mx => ∃ old : BitVec 64, cell64 hitsPtr old mx) m0)
    refine ⟨old, Eq m1, by fperm (sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩), fun m0b hm0b => ?_⟩
    obtain ⟨m2', m1', hu', hd', hm2', h1'⟩ := sep_iff.mp hm0b; subst h1'
    have hDom : ∀ j, j ∈ m0b ↔ j ∈ m0 := fun j => by
      rw [← hu', ← hu, ExtHashMap.union_eq, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, or_comm]
      exact or_congr Iff.rfl
        (dt_fixedDom_region hitsPtr 8 m2' m2
          (cell_to_region (b := 8) (show cell hitsPtr 0#64 m2' from hm2'))
          (cell_to_region (b := 8) (show cell hitsPtr old m2 from hm2)) j)
    have hd0b : m0b.inter ro.mem = ∅ := by
      apply ExtHashMap.ext_getElem?; intro j
      rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
      by_cases hkr : j ∈ ro.mem
      · rw [ite_eq_left hkr]
        have hnot0 : j ∉ m0 := fun hj => by
          have h0 : j ∈ m0.inter ro.mem := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hj, hkr⟩
          rw [hdisj0] at h0; exact ExtHashMap.not_mem_empty h0
        exact ExtHashMap.getElem?_eq_none fun hj => hnot0 ((hDom j).mp hj)
      · rw [ite_eq_right hkr]
    exact hk m0b hd0b hDom (by
      rw [ite_eq_right hh]; have h1 := sep_iff.mpr ⟨m2', m1, hu', hd', hm2', hm1⟩
      dsimp only [F_init] at h1; fperm h1)

private theorem dt_slab_body_props {filePtr slabPtr hitsPtr : BitVec 64}
    {bs : List UInt8} {slabN : Nat} {m0 m0b : Mem 64}
    (hge4096 : 4096 ≤ slabN) (hFit : slabPtr.toNat + slabN < 2 ^ 64)
    (hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600)
    (hDom0b : ∀ k, k ∈ m0b ↔ k ∈ m0)
    (hm0b : (bytes filePtr bs ⋆ region slabPtr slabN ⋆
      (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0b) :
    ∀ q : BitVec 64,
      (slabPtr + 1600#64).toNat ≤ q.toNat →
      q.toNat < (slabPtr + 1600#64).toNat + (slabN - 1600) →
      q ∈ m0 ∧ (∀ mF, bytes filePtr bs mF → q ∉ mF) ∧
      (∀ mK, ((if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
        (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) mK → q ∉ mK) := by
  let F_init : Mem 64 → Prop := if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp
  let F_keep0 : Mem 64 → Prop := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆ F_init
  have hSp0 : region slabPtr slabN =
      (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (slabN - 1600)) :=
    (region_merge_eq (by omega) (by omega)).symm
  have hFixedKeep0 : ∀ m1 m2, F_keep0 m1 → F_keep0 m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 :=
    dt_fixedDom_sep (dt_fixedDom_ifCell64 hitsPtr 0#64) (by
      dsimp only [F_init]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh]; exact dt_fixedDom_cell64 hitsPtr 0#64
      · rw [ite_eq_right hh]; exact dt_fixedDom_emp)
  intro q hqLo hqHi
  have hm0bSp : (region (slabPtr + 1600#64) (slabN - 1600) ⋆
      (bytes filePtr bs ⋆ (F_keep0 ⋆ region slabPtr 1600))) m0b := by
    rw [hSp0] at hm0b; dsimp only [F_keep0, F_init]; fperm hm0b
  obtain ⟨mSB, mOther, huSB, hdSB, hSB, hOther⟩ := sep_iff.mp hm0bSp
  obtain ⟨mFb, mOther2, huFb, _, hFb, hOther2⟩ := sep_iff.mp hOther
  obtain ⟨mKb, _, huKb, _, hKb, _⟩ := sep_iff.mp hOther2
  have hqSB : q ∈ mSB := (UnivAddDeclIndWpBase.region_mem_iff hSB q).mpr
    ⟨q.toNat - (slabPtr + 1600#64).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega⟩
  have hqM0 : q ∈ m0 := (hDom0b q).mp (by
    rw [← huSB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hqSB)
  have hqNotOther : q ∉ mOther := fun hIn => by
    have hi : q ∈ mSB.inter mOther := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hqSB, hIn⟩
    rw [hdSB] at hi; exact ExtHashMap.not_mem_empty hi
  refine ⟨hqM0, fun mF hmF hIn => hqNotOther ?_, fun mK hmK hIn => hqNotOther ?_⟩
  · rw [← huFb, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inl ((dt_fixedDom_bytes filePtr bs mF mFb hmF hFb q).mp hIn)
  · rw [← huFb, ← huKb, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    exact Or.inr (Or.inl ((hFixedKeep0 mK mKb hmK hKb q).mp hIn))

private theorem dt_arena_buf_zero_dom {ro : RoState} {ab : BitVec 64}
    {a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64} {e0 e1 : BitVec 32}
    {m0 m3 m4 mAb3 mRest3 : Mem 64}
    (hu3 : mAb3.union mRest3 = m3)
    (hAb3 : (cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
      lkSfModeVSpecMem (ab + 16#64) b0 b1 b2 b3 b4 b5 b6 b7 e0 e1) mAb3)
    (hdisj3 : m3.inter ro.mem = ∅) (hDom3 : ∀ k, k ∈ m3 ↔ k ∈ m0)
    (hm4 : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
      Eq mRest3) m4) :
    (∀ k, k ∈ m4 ↔ k ∈ m0) ∧ m4.inter ro.mem = ∅ := by
  have hDom4 : ∀ k, k ∈ m4 ↔ k ∈ m0 := by
    obtain ⟨mAb4, _, hu4, _, hAb4, hEq4⟩ := sep_iff.mp hm4
    subst hEq4
    intro k; rw [← hDom3 k, ← hu4, ← hu3, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    exact or_congr (dt_fixedDom_region ab 88 mAb4 mAb3 (dt_arenaBuf_to_region88 hAb4)
      (dt_arenaBuf_any_to_region88 hAb3) k) Iff.rfl
  have hdisj4 : m4.inter ro.mem = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hkr : k ∈ ro.mem
    · rw [ite_eq_left hkr]
      have hnot3 : k ∉ m3 := fun hk => by
        have h0 : k ∈ m3.inter ro.mem := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk, hkr⟩
        rw [hdisj3] at h0; exact ExtHashMap.not_mem_empty h0
      exact ExtHashMap.getElem?_eq_none fun hk => hnot3 ((hDom3 k).mpr ((hDom4 k).mp hk))
    · rw [ite_eq_right hkr]
  exact ⟨hDom4, hdisj4⟩

private theorem dt_mv_kissat_tl : ∀ totalLen rest, univDecU64 mv_kissat = some (totalLen, rest) →
    totalLen ≤ mv_kissat.length := by
  intro totalLen rest hu
  by_cases hle : totalLen ≤ mv_kissat.length; · exact hle
  exfalso
  obtain ⟨mvM0, hdec0, _⟩ := univDecodeModeVBlobPure_mv_kissat
  unfold univDecodeModeVBlobPure at hdec0
  simp only [Bind.bind, Option.bind, hu] at hdec0
  rw [ite_eq_left (by simp; omega)] at hdec0; cases hdec0

private theorem dt_arr_out_of_mOutBase {G : List RegionEntry → Prop} {st5 : DecodeSt}
    {declsPtr filePtr ab : BitVec 64} {dPtrs : List (BitVec 64)} {tokD : Option Nat}
    {declsM : List LkDecl} {bs : List UInt8} {abCap : Nat}
    {F_init : Mem 64 → Prop} {mOutBase : Mem 64}
    (hdLen : dPtrs.length = declsM.length)
    (hmOut6 : (optRawArray64 (lkDecodeModelV2NoMdGeom G) st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      region (ab + 88#64) (abCap - 88) ⋆ F_init) mOutBase) :
    BitVec.ofNat 64 declsM.length ≠ 0#64 →
    declsPtr ≠ 0#64 ∧ ∃ Ra, (array64 declsPtr dPtrs ⋆ Ra) mOutBase := by
  intro hne
  have hlenPos : dPtrs.length ≠ 0 := fun h0 => by
    have : declsM.length = 0 := hdLen.symm.trans h0
    rw [this] at hne; exact hne rfl
  obtain ⟨mArr, mR, huA, hdA, hO, hR⟩ := sep_iff.mp (by fperm hmOut6 :
    (optRawArray64 (lkDecodeModelV2NoMdGeom G) st5 declsPtr dPtrs tokD ⋆
      (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        region (ab + 88#64) (abCap - 88) ⋆ F_init)) mOutBase)
  unfold optRawArray64 at hO; rw [ite_eq_right hlenPos] at hO
  cases tokD with
  | none => exact False.elim hO
  | some dCap =>
    have hneD : declsPtr ≠ 0#64 := hO.1
    have hmA : ((array64 declsPtr dPtrs ⋆
        (lkDecodeModelV2NoMdGeom G).rawSlack declsPtr (dPtrs.length * 8) dCap) ⋆
        Eq mR) mOutBase := sep_iff.mpr ⟨mArr, mR, huA, hdA, hO.2.2, rfl⟩
    exact ⟨hneD, _, by fperm hmA⟩

private theorem dt_disj_symm {m1 m2 : Mem 64} (h : m1.inter m2 = ∅) : m2.inter m1 = ∅ := by
  apply ext_getElem?; intro k
  have hk : (m1.inter m2)[k]? = none := by rw [h]; exact getElem?_empty
  rw [inter_eq, getElem?_inter] at hk; rw [inter_eq, getElem?_inter, getElem?_empty]
  by_cases hr : k ∈ m1
  · rw [ite_eq_left hr]; cases hm0k : m2[k]? with
    | none => rfl
    | some _ =>
      rw [ite_eq_left (mem_iff_isSome_getElem?.mpr (by simp [hm0k]))] at hk
      obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hr)
      rw [hb] at hk; cases hk
  · rw [ite_eq_right hr]

private theorem dt_null_file_ptr {ro : RoState} {slabPtr hitsPtr mvPtr mvLenPtr : BitVec 64}
    {slabLen : Nat} {bs : List UInt8} {m0 : Mem 64}
    (hSlabFit : slabLen < 2 ^ 64)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenLd : loadVal (roLoadMem ro.mem m0) i64 mvLenPtr = some 2018#64)
    (hdisj0 : m0.inter ro.mem = ∅)
    (hReg : (bytes 0#64 bs ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0) :
    lkSfV2CheckSingleFileStd3Spec
      (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro)
      (lkSfCheckArenaNativeSpec
        (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
        (lkSfV2RunArenaDecodedSpec ro
          (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False))
        lkRtDestroySpec)
      (slabPtr, BitVec.ofNat 64 slabLen, 0#64, BitVec.ofNat 64 bs.length, hitsPtr, ()) m0
      (fun _ m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
        outs.size = 1 ∧ outs[0]!.length = 8)
      (fun _ _ _ _ => False) := by
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
    lkSfV2BuiltinMvLenRoSpec]
  refine ⟨mvLenPtr, 2018#64, hMvLenAddr, hMvLenLd, ?_⟩
  rw [ite_eq_left (by decide : (2018#64 : BitVec 64) ≠ 0#64)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
  refine ⟨mvPtr, hMvAddr, ?_⟩
  have hmNull : (emp ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (bytes 0#64 bs ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
    rw [hSlabTn, emp_sep]; by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
    · rw [ite_eq_right hh, ite_eq_right hh]
      have h1 := sep_mono (P := cell64 hitsPtr 0#64)
        (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
        (by fperm hReg)
      fperm h1
  refine lkSfV2ArenaStage1RoDisj hdisj0 hmNull
    (fun _ _ Rh _ hm' => dt_mk_out (hits := 0#64) (Rh := bytes 0#64 bs ⋆ Rh) (by fperm hm'))
    fun ab abCap st0 m4 _ habNe hge88 hnwAb _ habLive0 hm4 => ?_
  have habOffNe : ab + 8#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  refine ⟨habNe, habOffNe, Or.inl rfl, 0#64, 0#64,
    lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
      (bytes 0#64 bs ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp),
    by rw [sep_emp] at hm4; fperm hm4, fun m5 hm5 => ?_⟩
  dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
  exact lkSfV2FreeAbRtDestroy (rc := 13#32)
    (Q := fun _ m' => ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
        (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8)
    (F_keep := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
      (bytes 0#64 bs ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp))
    (R_drop := emp) habLive0
    (by unfold FullWpDecode.sfModeVSpecMem at hm5; unfold lkSfModeVSpecMem; rw [sep_emp]
        fperm hm5)
    fun _ m' Rh hm' => dt_mk_out (hits := 0#64) (Rh := bytes 0#64 bs ⋆ Rh) (by fperm hm')

/-! ## 2. Headline Arch-Free Total Memory Safety
  (`v2AlignCheckSingleFileStd3_noMData_totalMemSafe`) -/

public section

/-- **Headline Arch-Free Total Memory Safety (`v2AlignCheckSingleFileStd3_noMData_totalMemSafe`):**
proves complete `ArenaSpecLiftNoWrap` total memory safety (`0` leaks, `XPost := False`, writing an
`8`-byte `hits` output buffer) for `lk_sf_v2_check_single_file_std3` across ALL inputs in
`lkSfV2SingleFileStd3NoMDataDom slabLen maxArena` (100% of malformed streams + 100% of
`.mdata`-free LKSF streams including `bs_kissat*`) with **ZERO** memory-safety hooks! -/
theorem v2AlignCheckSingleFileStd3_noMData_totalMemSafe
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64)
    (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3NoMDataDom slabLen maxArena)
      (fun _ obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8)
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  intro ins hdom inBufs scrBufs hin hscr _ hnwScr m0 hm hdisjRo
  obtain ⟨hStdDom, hNo13All⟩ := lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom hdom
  obtain ⟨hA, _, hsz⟩ := lkSfV2SingleFileStd3Dom_implies_arenaDom hStdDom
  have hNo13 : sfLksfNoTag13 ins[0]! = true := by
    rw [getElem!_pos ins 0 (by omega)]
    exact hNo13All (ins[0]'(by omega)) (Array.getElem?_eq_getElem (by omega))
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    unfold nativeArenaDom NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at hA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    have hTot := hA.2
    cases ins with
    | mk l =>
      rcases l with _ | ⟨bs, _ | _⟩ <;> try (cases hsz)
      dsimp only [Array.toList] at hTot
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hTot
      change bs.length < 2 ^ 64; omega
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  subst hfb; subst hsb; subst hhb
  have hSlabNoWrap : slabPtr.toNat + slabLen < 2 ^ 64 := by
    have h1 := hnwScr (slabPtr, List.replicate slabLen 0) List.mem_cons_self
    simpa [List.length_replicate] using h1
  let G_slab : List RegionEntry → Prop := fun regs =>
    ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600
  have hG_slab : ∀ r1 r2, SameRegionsGeom r1 r2 → G_slab r1 → G_slab r2 := by
    rintro r1 r2 ⟨hlen, hEq⟩ h1 r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi1 : i < r1.length := hlen ▸ hi
    have ⟨_, hb, hc⟩ := hEq i hi1 hi
    have h0 := h1 (r1[i]'hi1) (List.getElem_mem hi1)
    exact ⟨hb.trans h0.1, hc.trans h0.2⟩
  have ⟨hStdFull, hStdShort⟩ := v2AlignAdPost_has_single_file_std3 hG_slab (fun k => k ∈ m0) ro
    Ψ_ad hxb hL1 hL1Ro hShortNm hGd hStInit hStDest hHkInit
  have hArgs : nativeArgs [(filePtr, ins[0]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfV2SingleFileStd3Abi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs,
      List.length_replicate]; rfl
  rw [hArgs]
  have hdisj0 : m0.inter ro.mem = ∅ := dt_disj_symm hdisjRo
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hReg : (bytes filePtr ins[0]! ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0 := by
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have h1 : (bytes filePtr ins[0]! ⋆ (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    fperm h1
  have hMkOut : ∀ (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8 :=
    fun _ _ _ hm' => dt_mk_out hm'
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  have hLoadRoCell : ∀ {p v : BitVec 64} {mX : Mem 64},
      (∃ Rro, (cell64 p v ⋆ Rro) ro.mem) → mX.inter ro.mem = ∅ →
      loadVal (roLoadMem ro.mem mX) i64 p = some v :=
    fun ⟨_, hmRo⟩ hdisj => loadVal_roLoadMem_of_ro hdisj (loadVal_cell64 hmRo)
  have hMvLenLd : loadVal (roLoadMem ro.mem m0) i64 mvLenPtr = some 2018#64 :=
    hLoadRoCell hMvLenMem hdisj0
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0
    exact hStdShort _ _ _ _ (dt_null_file_ptr hSlabFit hMvAddr hMvLenAddr hMvLenLd hdisj0 hReg)
  · apply hStdFull
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec]
    refine ⟨mvLenPtr, 2018#64, hMvLenAddr, hMvLenLd, ?_⟩
    rw [ite_eq_left (by decide : (2018#64 : BitVec 64) ≠ 0#64)]
    dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨mvPtr, hMvAddr, ?_⟩
    let F_init : Mem 64 → Prop := if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp
    have hmFull : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        F_init) m0 := by
      rw [hSlabTn]; dsimp only [F_init]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    dsimp only [lkSfCheckArenaNativeSpec]
    refine dt_writeOptU64_init hdisj0 hmFull fun m0b hdisj0b hDom0b hm0b => ?_
    by_cases hBad : slabPtr = 0#64 ∨ (BitVec.ofNat 64 slabLen).ult 4096#64 = true
    · rw [ite_eq_left hBad]
      exact hMkOut m0b 0#64 (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat)
        (by fperm hm0b)
    rw [ite_eq_right hBad]; have ⟨hslabNe, hultF⟩ := not_or.mp hBad
    have hge4096 : 4096 ≤ (BitVec.ofNat 64 slabLen).toNat := by
      have hf : (BitVec.ofNat 64 slabLen).ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf; omega
    have hsubLen : (BitVec.ofNat 64 slabLen - 1600#64).toNat =
        (BitVec.ofNat 64 slabLen).toNat - 1600 := by
      rw [BitVec.toNat_sub_of_le (by change 1600 ≤ (BitVec.ofNat 64 slabLen).toNat; omega)]; rfl
    have hFitRt1600 : slabPtr.toNat + 1600 < 2 ^ 64 := by omega
    have hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600 := by
      rw [BitVec.toNat_add, show (1600#64 : BitVec 64).toNat = 1600 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let F_keep0 := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆ F_init
    let Rbufs := bytes filePtr ins[0]! ⋆ F_keep0
    have hSp0 : region slabPtr (BitVec.ofNat 64 slabLen).toNat =
        (region slabPtr 1600 ⋆
          region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600)) :=
      (region_merge_eq (by omega) (by have := (BitVec.ofNat 64 slabLen).isLt; omega)).symm
    have hSlabBodyProps :=
      dt_slab_body_props hge4096 (by rw [hSlabTn]; exact hSlabNoWrap) hBase1600 hDom0b hm0b
    have hmInit : (lkRtSlot slabPtr ⋆
        (region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆ Rbufs)) m0b := by
      rw [hSp0] at hm0b
      exact sep_mono (fun _ hr => region_to_lkRtSlot hr)
        (by dsimp only [Rbufs, F_keep0]; fperm hm0b)
    refine ⟨hDom0b, hdisj0b, _, hmInit, fun m1 hm1 hdisj1 hDom1 => ?_⟩
    let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
    refine ⟨hDom1, hdisj1, [], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
      by rw [hsubLen]; fperm hm1, fun ok m2 hres hdisj2 hDom2 => ?_⟩
    rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨[], AllocMap.empty, rm0,
        region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆ Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 =>
        hMkOut m3 0#64 (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
          region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆
          bytes filePtr ins[0]!) (by dsimp only [Rbufs, F_keep0, F_init] at hm3; fperm hm3)⟩
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      refine ⟨hDom2, hdisj2, _, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal hdisj3 hDom3 => ?_⟩
      dsimp only at hmal ⊢
      rcases hmal with ⟨rfl, _, hm3⟩ |
        ⟨regs3, abCap, hGeom3, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
      · rw [ite_eq_left rfl]
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
          [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
             base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 slabLen - 1600#64).toNat,
             live := AllocMap.empty }], AllocMap.empty, rm0, Rbufs, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 =>
          hMkOut m4 0#64 (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
            bytes filePtr ins[0]!) (by dsimp only [Rbufs, F_keep0, F_init] at hm4; fperm hm4)⟩
      · rw [ite_eq_right habNe]; have hge88' : 88 ≤ abCap := hge88
        have hG3 : G_slab regs3 := hG_slab _ _ hGeom3 (fun r hr => by
          simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact ⟨rfl, hsubLen⟩)
        have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
          (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
        obtain ⟨mAb3, mRest3, hu3, hd3, hAb3, hRest3⟩ := sep_iff.mp (by
          fperm [FullWpPlain.sfArenaBufMem, FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] hm3Ab :
            ((cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
              lkSfModeVSpecMem (ab + 16#64) b0 b1 b2 b3 b4 b5 b6 b7 e0 e1) ⋆
            (region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
              (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs)) m3)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Eq mRest3,
          by have t := sep_iff.mpr ⟨mAb3, mRest3, hu3, hd3, hAb3, rfl⟩; fperm t, fun m4 hm4 => ?_⟩
        obtain ⟨hDom4, hdisj4⟩ := dt_arena_buf_zero_dom hu3 hAb3 hdisj3 hDom3 (by fperm hm4)
        have hm4Full := sep_mono_r (fun _ h => h ▸ hRest3) (by fperm hm4 : ((cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#32 0#32) ⋆ Eq mRest3) m4)
        let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
        have hInv4 : (lkV2NoMdGeomInv G_slab slabPtr st0 bagEmpty ⋆ bytes filePtr ins[0]! ⋆
            cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
            (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
              0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)) m4 := by
          have t0 := sep_mono (fun _ h => lkDecodeInv_of_single_raw h) (by fperm hm4Full :
            ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) ⋆
              (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
               lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
               region (ab + 88#64) (abCap - 88))) m4)
          have t1 := lkDecodeInv_with_noMdGeom hG_slab t0 v2NoMdHeap_empty
            (by fperm hm4Full : (MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              _) m4)
            hG3
          have hSl : region (ab + 88#64) (abCap - 88) = lkDecodeModel.rawSlack ab 88 abCap := rfl
          rw [hSl] at t1; dsimp only [Rbufs] at t1
          unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at t1; fperm t1
        have habOff8 : ab + 8#64 ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
        have habOff16 : ab + 16#64 ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
            Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
        refine ⟨hDom4, hdisj4, hslabNe, hfp0, habNe, habOff8, ins[0]!, st0, bagEmpty, 0#64, 0#64,
          FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
          hBsFit, rfl, hNo13, hInv4, ?_, ?_⟩
        · intro drc stE exE mE hdrc hprE hmE _ _
          dsimp only; rw [ite_eq_left hdrc]
          have habE : lkDecodeModel.rawLive stE ab 88 abCap :=
            hprE.2 ab 88 abCap ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩
          have hmEDec := (lkV2NoMdGeomInv_to_decodeInv (rt := slabPtr) (st := stE)
            (roots := bagAdd exE bagEmpty) (m := mE)
            (R := bytes filePtr ins[0]! ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
              FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)
            (by dsimp only [lkDecodeModelV2NoMdGeom] at hmE; fperm hmE)).1
          exact lkSfV2FreeAbRtDestroy (rc := drc)
            (Q := fun _ m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
                (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8)
            (F_keep := F_keep0) (R_drop := bytes filePtr ins[0]!) habE
            (by fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel] hmEDec)
            fun _ mEnd Rh hmEnd => hMkOut mEnd 0#64 Rh (by
              dsimp only [F_keep0, F_init] at hmEnd; fperm hmEnd)
        · intro st5 ex5 declsPtr dPtrs tokD declsM m5 hpr5 _ hdLen hmax hden5 hm5 hdisj5 hDom5
          dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
            ite_eq_left hMvNe]
          have hab5 : lkDecodeModel.rawLive st5 ab 88 abCap :=
            hpr5.2 ab 88 abCap ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩
          obtain ⟨Rmv, hmMvRo⟩ := hMvMem
          have hMvLen8 : 8 ≤ mv_kissat.length := by rw [mv_kissat_length_eq]; decide
          have hMvFit : mv_kissat.length < 2 ^ 64 := by rw [mv_kissat_length_eq]; decide
          have hMvTl : ∀ totalLen rest, univDecU64 mv_kissat = some (totalLen, rest) →
              32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ mv_kissat.length :=
            fun totalLen rest hu _ _ => dt_mv_kissat_tl totalLen rest hu
          refine ⟨hDom5, hdisj5, Or.inr ⟨hslabNe, hMvNe, habOff16, hdisj5, mv_kissat, st5,
            bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty), 0#32,
            optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
              bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
              cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
            Rmv, hMvLen8, hMvFit, sfLkmvNoTag13_mv_kissat, hMvTl, hmMvRo,
            by dsimp only [lkDecodeModelV2NoMdGeom] at hm5 ⊢; fperm hm5, ?_, ?_⟩⟩
          · intro mrc stE exE mE hmrc hprE hmE _ hDomE
            refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmE, ?_⟩
            rw [ite_eq_left hmrc]
            exact dt_mv_err_teardown (tokD := tokD) (mrc := mrc)
              (Q := fun _ m' => ∃ outs : NativeOutputs,
                ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr,
                  List.replicate 8 0)]
                  (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8)
              hslabNe habNe hge88' hnwAb hFitRt1600 hBase1600 hdLen hmax
              hSlabBodyProps (hprE.2 ab 88 abCap hab5) hprE hDomE
              (by dsimp only [G_slab] at hmE; fperm [lkDecodeModelV2NoMdGeom] hmE)
              fun _ mEnd Rh hmEnd => hMkOut mEnd 0#64 Rh (by
                try dsimp only [F_keep0, F_init] at hmEnd
                fperm hmEnd)
          · intro st6 ex6 rsl ev roH pm cw csH pins np pes (pinCap : Nat) mvM m6 hpr6 hdecMv
              ⟨hnp1, hnpLe, hPinsNe, hPesL, hPinLive6, hMvDen6⟩ hm6 hdisj6 hDom6
            obtain ⟨mvM0, hdec0, _, _, hroNone, hpmNone, hcwNone, _, _, _, _, _, _⟩ :=
              univDecodeModeVBlobPure_mv_kissat
            rw [hdec0] at hdecMv; cases hdecMv
            have hro0 : roH = 0#64 := by have h := hMvDen6.2.2.1; rw [hroNone] at h; exact h
            have hpm0 : pm = 0#64 := by have h := hMvDen6.2.2.2.1; rw [hpmNone] at h; exact h
            have hcw0 : cw = 0#64 := by have h := hMvDen6.2.2.2.2.1; rw [hcwNone] at h; exact h
            subst hro0; subst hpm0; subst hcw0
            refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6, ?_⟩
            rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
            refine ⟨pExec, hExAddr, ?_⟩
            have hab6 : lkDecodeModel.rawLive st6 ab 88 abCap := hpr6.2 ab 88 abCap hab5
            have ⟨htz6, hInv6, hCl6⟩ := dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv
              (G := G_slab) (rt := slabPtr) (st := st6)
              (roots := bagAdd ex6 (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                  (bagAdd (bagOfOpt csH) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                    (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))))))))))
              (m := m6)
              (F := FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np
                1#32 0#32 ⋆ univPinArrayMem pins pes ⋆
                region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
                optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
                bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)
              (by fperm [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] hm6)
            have hSp6 := dt_mv_ok_ext_support (tokD := tokD) (pinCap := pinCap) hge88' hnwAb
              hFitRt1600 hBase1600 hPesL hSlabBodyProps hab6 hPinLive6
              (fun p sz cap h => hpr6.2 p sz cap h) hDom6
              (by dsimp only [G_slab] at htz6; fperm htz6)
              (by dsimp only [G_slab] at hm6; fperm [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] hm6)
            obtain ⟨mOutBase, mRem6, hu6, hd6, hmOut6, hmRem6⟩ := sep_iff.mp (by
              dsimp only [F_keep0] at htz6
              fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel,
                lkDecodeRawSlack] htz6 :
              ((optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
                bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                region (ab + 88#64) (abCap - 88) ⋆ F_init) ⋆
               (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆
                lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
                univPinArrayMem pins pes ⋆
                region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
                (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64))) m6)
            have hCntVal6 : loadVal (roLoadMem ro.mem m6) i64 cntPtr = some 1#64 :=
              hLoadRoCell hCntMem hdisj6
            let rest6 := bagAdd ex6 (bagAdd ex5 (bagOfNzList dPtrs))
            have hInv6' : v2HeapInv st6.1
                (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest6) :=
              v2HeapInv_weaken (fun q => by
                dsimp only [rest6, sfModeVRootsBag, bagAdd, bagOfOpt, bagEmpty]; omega) hInv6
            have hCl6' : LkMpzAllocClosedOn st6.1
                (rcSupp (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest6)) :=
              dt_mpzClosed_anti (fun q hq => by
                dsimp only [rcSupp, rest6, sfModeVRootsBag, bagAdd, bagOfOpt,
                  bagEmpty] at hq ⊢; omega) hCl6
            have hLenP6 : dPtrs.length = (BitVec.ofNat 64 declsM.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hdLen
            have hArrOut6 := dt_arr_out_of_mOutBase hdLen hmOut6
            have hDecls6 : ∀ (i : Nat) (hi : i < dPtrs.length),
                dPtrs[i]'hi ≠ 0#64 ∧
                  LiveDeclIn st6.1 (dPtrs[i]'hi) (declsM[i]'(hdLen.symm ▸ hi)) := by
              intro i hi
              have hd5 := hden5 i (hdLen.symm ▸ hi)
              exact hpr6.1 (dPtrs[i]'hi) (.decl (declsM[i]'(hdLen.symm ▸ hi))) (by
                dsimp only [bagAdd]; have := dt_bagOfNzList_pos
                  (List.getElem_mem hi) hd5.1; omega) hd5
            have hDeclsInRest6 : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest6 q := fun q hq => by
              dsimp only [rest6, bagAdd]; omega
            have hCsD6 : csH ≠ 0#64 →
                ∃ shE : LkExpr, lkDecodeModel.den (st6.1, AllocMap.empty) csH (.expr shE) := by
              intro hne; have hcs := hMvDen6.2.2.2.2.2.1
              cases hc : mvM.csHead with
              | none => rw [hc] at hcs; exact absurd hcs hne
              | some shE => rw [hc] at hcs; exact ⟨shE, hcs.2⟩
            have hSpOut6 : ∀ q c, st6.2 q = some c → q = pins ∨ q ∈ mOutBase := fun q c hq => by
              rcases hSp6 q c hq with rfl | rfl | ⟨hneD, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (sep_mem_of_left (by fperm hmOut6 : (cell64 q declsPtr ⋆ _) mOutBase)
                  fun _ hc => dl_cell64_base hc)
              · exact Or.inr (sep_mem_of_left
                  (by fperm hmOut6 :
                    (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 q dPtrs tokD ⋆
                    (bytes filePtr ins[0]! ⋆ cell64 ab q ⋆
                      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                      region (ab + 88#64) (abCap - 88) ⋆ F_init)) mOutBase)
                  fun _ hO => dt_optRawArray64_base hneD hO)
            refine v2AlignCheckFileModeVWithJitSafe api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad
              hnd hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hTblAddr hCntAddr hCntVal6 hCbAddr
              hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hTblNe hCb hAdRo hAdOps
              hslabNe habOff16 hPinsNe hnp1 hnpLe hPesL hPinLive6.2.2.1 hPinLive6.2.2.2.2
              hPinLive6.1 hLenP6 hdLen.symm (by omega) hArrOut6 hDecls6 hDeclsInRest6
              hMvDen6 hCsD6 hInv6' hCl6' hSpOut6
              (by have h0 := sep_iff.mpr ⟨mOutBase, mRem6, hu6, hd6, rfl, hmRem6⟩
                  fperm h0)
              fun rc H7 ext7 ex7 hitsOut m7 _ hInv7 hKeep7 hFr7 hm7 =>
                dt_post_jit_teardown (rc := rc)
                  (Q := fun _ m' => ∃ outs : NativeOutputs,
                    ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0),
                      (hitsPtr, List.replicate 8 0)]
                      (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
                      outs.size = 1 ∧ outs[0]!.length = 8)
                  hslabNe habNe habOff16 hPinsNe hge88' hnwAb hnp1 hPesL
                  hdLen hmax hab6 hPinLive6 (fun p sz cap h => hpr6.2 p sz cap h) hKeep7 hmOut6
                  hInv7 hFr7 hm7 fun _ mEnd Rh hmEnd => hMkOut mEnd hitsOut Rh hmEnd

end

#assert_std3 v2AlignCheckSingleFileStd3_noMData_totalMemSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTop
