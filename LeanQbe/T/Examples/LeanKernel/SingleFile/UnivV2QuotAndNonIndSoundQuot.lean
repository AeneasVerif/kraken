/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2

/-!
# V2 Unconditional `hS3QuotSound` Discharge & `quotClosed` Top-Level Closure
(`SingleFile/UnivV2QuotAndNonIndSoundQuot`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Unconditional `.quotDecl` `hS3Sound` Discharge (`sfV2Leaf_hS3Sound_quot_uncond` &
   `sfV2Leaf_hS3Sound_all7_uncond`):**
   - Automatically derives `lkDecodeModel.rawLive st stRaw 216 (allocCap 216)` directly from
     `SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1` + `sfTcStateInitMem` + `w.liveDom`
     + `multiHeapInv_live_bounds`, discharging `lk_sf_v2_check_std3_decl` on `.quotDecl`
     (and combining with `sfV2Leaf_hS3Sound_nonQuot_discharged` across ALL `7/7` decl kinds!).
   - `sfV2Leaf_hGdSound_joint_discharged`: fuses `sfV2Leaf_hGdSound_discharged` with
     `lkSfV2DeclDepthNoMDataSpec` via `v2ObsEnvConj`, preserving BOTH `SfLiveEnvCore` AND
     `lkDecodeModel.inv` across `lk_sf_v2_decl_depth_no_mdata` with `0` extra hyps.
2. **Joint Safety + Soundness Loop Closure Eliminating `hS3QuotSound` Completely:**
   - `v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed`: takes the **EXACT** hypotheses of
     `UnivV2SoundStepLeafCloseTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed` **MINUS**
     `hS3QuotSound` (**ONLY `hAdSound` remaining, `0` extra hyps!**), proving
     `ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
       (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post`.
   - `v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed_declContains`: strengthened version
     proving `lkSfV2SingleFileStd3DeclContainsPost` (`SfStreamSoundDeclContainsCastB8 ds`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuot

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkExprMapMem lkExprPsetMem lkTcStateMem)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase (lkHeapObj_hdr_sep)
open UnivAddDeclCoreWpBase (sep_tighten_r multiHeapInv_det_split)
open UnivModeVTotalSafeRo (lkDecodeInv_split_mObj)
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileDeclLoop
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2IndObsBase
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates
open UnivV2CapstoneSoundStepCore UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseDet UnivV2SoundStepLeafCloseGates
open UnivV2SoundStepLeafCloseAddDeclBase UnivV2SoundStepLeafCloseAddDecl
open UnivV2SoundStepLeafCloseTop
open UnivV2QuotAndNonIndSoundDeclContains
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundQuot leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1
  lkSfV2AdPostFns lkSfV2AdPostPreDeclHooks lkSfV2AdPreFns

/-! ## 0. Private Helpers: `rawLive` Recovery, `LkDecodeTcStateData → sfTcStateInitMem`, &
Same-Memory `envD → lkEnvLiveMem` Sync -/

private theorem q_heapObj_mem_base {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hm : o.atPtr p m) : p ∈ m := by
  obtain ⟨F, hFh⟩ := lkHeapObj_hdr_sep (F := emp) (by rwa [sep_emp])
  exact sep_mem_of_left hFh fun _ h => cell64_mem_base h

private theorem q_heapObj_mem_mpzBuf {p mpD : BitVec 64} {lcap : Nat} {o : LkHeapObj}
    {m : Mem 64} (hm : o.atPtr p m) (hmb : o.pay.mpzBuf? = some (mpD, lcap))
    (hwf : o.pay.Wf o.hdr o.cap) (hlpos : 0 < lcap) : mpD ∈ m := by
  cases hp : o.pay with
  | mpz ma ms md ls lc =>
    rw [hp] at hmb hwf
    dsimp only [LkObjPayload.mpzBuf?] at hmb
    by_cases hmd : md = 0#64
    · rw [ite_eq_left hmd] at hmb; cases hmb
    · rw [ite_eq_right hmd] at hmb; injection hmb with hEq; injection hEq with h1 h2
      subst h1 h2
      dsimp only [LkHeapObj.atPtr] at hm; rw [hp] at hm
      dsimp only [LkObjPayload.atPtr] at hm; rw [ite_eq_right hmd] at hm
      dsimp only [LkObjPayload.Wf] at hwf
      have hfit := hwf.2.2.2.2 hmd
      have hArr : (array64 md ls ⋆ region (md + BitVec.ofNat 64 (ls.length * 8))
          (lc - ls.length * 8) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
           cell (t := i32) (p + 12#64) ms ⋆ cell64 (p + 16#64) md ⋆
           region (p + 24#64) (o.cap - 24))) m := by fperm hm
      have hReg : (region md lc ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
           cell (t := i32) (p + 12#64) ms ⋆ cell64 (p + 16#64) md ⋆
           region (p + 24#64) (o.cap - 24))) m := by
        have h1 := sep_mono (P := array64 md ls) (P' := region md (ls.length * 8))
          (fun _ ha => by
            have := array64_to_region (by omega : 8 * ls.length ≤ 2 ^ 64) ha
            rwa [Nat.mul_comm] at this) (by fperm hArr)
        have h2 := sf_region_merge (a := md) (n₁ := ls.length * 8) (n₂ := lc - ls.length * 8)
          (by omega) (by fperm h1)
        rw [show ls.length * 8 + (lc - ls.length * 8) = lc by omega] at h2; fperm h2
      exact sep_mem_of_left hReg fun _ hr => region_mem_base hlpos hr
  | ctor _ _ | array _ | sarray _ _ | string _ _ _ _ | closure _ _ _ | thunk _ _ | task _ _
  | ref _ | external _ _ | promise _ =>
    rw [hp] at hmb; cases hmb

private theorem q_heapObjsMem_mem_of_lookup {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hnd : addrs.Nodup) (hmem : p ∈ addrs) (ho : H p = some o)
    (hm : lkHeapObjsMem H addrs m) : ∃ F, (o.atPtr p ⋆ F) m := by
  rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hm; exact ⟨_, hm⟩

private theorem q_own_stRaw_to_rawLive {rt envPtr stRaw : BitVec 64} {st : DecodeSt}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ F) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m) :
    lkDecodeModel.rawLive st stRaw 216 (allocCap 216) := by
  obtain ⟨mInv, mRest, hu0, hd0, ⟨w, _, _, _, hwmem⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ F)) m)
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn (216#64, stRaw) List.mem_cons_self
  have hMhW : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mRest)) m := by
    have t : (w.mem ⋆ Eq mRest) m := sep_iff.mpr ⟨mInv, mRest, hu0, hd0, hwmem, rfl⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  obtain ⟨_, hMhW0, _⟩ := sep_tighten_r hMhW
  obtain ⟨_, hMhA0, _⟩ := sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hMhW0 hMhA0
  have hlvW : w.live stRaw = some (allocCap 216) := by rwa [hlvEq]
  have hMhOnly : ∃ mMh, MultiHeapInv rt w.regs w.live mMh := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hMhW; exact ⟨m1, h1⟩
  obtain ⟨mMh, hmMh⟩ := hMhOnly
  obtain ⟨hstNe, _, hge16, _, hfit⟩ := multiHeapInv_live_bounds hmMh hlvW
  have hStInRest : stRaw ∈ mRest :=
    sep_mem_of_left hRest fun _ hTc => by
      obtain ⟨_, hCell⟩ := sfTcStateInitMem_header hTc
      exact sep_mem_of_left (by fperm hCell : (cell64 stRaw rt ⋆ _) _) fun _ hc =>
        cell64_mem_base hc
  have hNotInInv : stRaw ∉ mInv := fun hIn => by
    have hInter := mem_inter_iff.mpr ⟨hIn, hStInRest⟩
    rw [← inter_eq, hd0] at hInter; exact Std.ExtHashMap.not_mem_empty hInter
  have hDom := (w.liveDom stRaw).mp ⟨allocCap 216, hlvW⟩
  have hRaw : ∃ c, st.2 stRaw = some c := by
    rcases hDom with hInA | hInQ | ⟨hCapPos, hEqDs⟩ | hInRaw | ⟨c, hPop⟩ |
        ⟨q, o, lcap, hqo, hmb⟩
    · exfalso; obtain ⟨o, ho⟩ := (w.domH stRaw).mpr hInA
      unfold LkDecodeZoneData.mem at hwmem
      have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty []))
          mInv := by fperm hwmem
      exact hNotInInv (sep_mem_of_left hObjs fun _ hO =>
        let ⟨_, hAt⟩ := q_heapObjsMem_mem_of_lookup w.nd hInA ho hO
        sep_mem_of_left hAt fun _ ha => q_heapObj_mem_base ha)
    · cases hInQ
    · exfalso; subst hEqDs
      obtain ⟨_, _, hCapLe, hCapFit, hLenEq⟩ := w.capPos hCapPos
      unfold LkDecodeZoneData.mem at hwmem
      have hDs : (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) mInv := by fperm hwmem
      exact hNotInInv (sep_mem_of_left hDs fun _ hD => by
        unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
        simp only [List.nil_append] at hD
        simp only [List.length_nil, Nat.zero_add] at hLenEq
        exact sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
    · exact hInRaw
    · cases hPop
    · exfalso
      rcases hqo with hqH | hqQ
      · have hqA : q ∈ w.addrs := (w.domH q).mp ⟨o, hqH⟩
        have hwfO := w.objWf q o (Or.inl hqH)
        have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2.2 stRaw lcap hmb).2.2).2.2.1
        unfold LkDecodeZoneData.mem at hwmem
        have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
            (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty []))
            mInv := by fperm hwmem
        exact hNotInInv (sep_mem_of_left hObjs fun _ hO =>
          let ⟨_, hAt⟩ := q_heapObjsMem_mem_of_lookup w.nd hqA hqH hO
          sep_mem_of_left hAt fun _ ha =>
            q_heapObj_mem_mpzBuf ha hmb hwfO.2.2.2.2.2.1 (by omega))
      · cases hqQ
  obtain ⟨c, hc⟩ := hRaw
  have hcEq : c = allocCap 216 := Option.some.inj ((w.rawInLive stRaw c hc).symm.trans hlvW)
  subst hcEq
  exact ⟨hc, hstNe, by decide, hge16, hfit⟩

private theorem q_exprMapData_split {d : LkDecodeExprMapData} {st : DecodeSt} {mp : BitVec 64}
    {m : Mem 64} (hm : d.mem st mp m) : ∃ F : Mem 64 → Prop,
      (lkExprMapMem mp d.es d.cap d.len ⋆ F) m := by
  unfold LkDecodeExprMapData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact hm.2.2⟩
  · rw [ite_eq_right hes] at hm
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some a => rw [htk] at hm; exact ⟨_, by fperm hm.2.2.2⟩

private theorem q_exprPsetData_split {d : LkDecodeExprPsetData} {st : DecodeSt} {sp : BitVec 64}
    {m : Mem 64} (hm : d.mem st sp m) : ∃ F : Mem 64 → Prop,
      (lkExprPsetMem sp d.es d.cap d.len ⋆ F) m := by
  unfold LkDecodeExprPsetData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact hm.2.2⟩
  · rw [ite_eq_right hes] at hm
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some a => rw [htk] at hm; exact ⟨_, by fperm hm.2.2.2⟩

private theorem q_tcDataMem_to_initMem {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (hm : td.mem st stRaw rt pool envPtr m) :
    ∃ F : Mem 64 → Prop, (sfTcStateInitMem stRaw rt pool envPtr ⋆ F) m := by
  unfold LkDecodeTcStateData.mem at hm
  have h0 := sep_mono (P := td.c0.mem st (stRaw + 40#64)) (fun _ h => q_exprMapData_split h)
    (by fperm hm)
  obtain ⟨F0, hm0⟩ := sep_ex_l.mp h0
  have h1 := sep_mono (P := td.c1.mem st (stRaw + 64#64)) (fun _ h => q_exprMapData_split h)
    (by fperm hm0)
  obtain ⟨F1, hm1⟩ := sep_ex_l.mp h1
  have h2 := sep_mono (P := td.c2.mem st (stRaw + 88#64)) (fun _ h => q_exprMapData_split h)
    (by fperm hm1)
  obtain ⟨F2, hm2⟩ := sep_ex_l.mp h2
  have h3 := sep_mono (P := td.c3.mem st (stRaw + 112#64)) (fun _ h => q_exprMapData_split h)
    (by fperm hm2)
  obtain ⟨F3, hm3⟩ := sep_ex_l.mp h3
  have h4 := sep_mono (P := td.c4.mem st (stRaw + 136#64)) (fun _ h => q_exprMapData_split h)
    (by fperm hm3)
  obtain ⟨F4, hm4⟩ := sep_ex_l.mp h4
  have h5 := sep_mono (P := td.s0.mem st (stRaw + 160#64)) (fun _ h => q_exprPsetData_split h)
    (by fperm hm4)
  obtain ⟨F5, hm5⟩ := sep_ex_l.mp h5
  have h6 := sep_mono (P := td.s1.mem st (stRaw + 184#64)) (fun _ h => q_exprPsetData_split h)
    (by fperm hm5)
  obtain ⟨F6, hm6⟩ := sep_ex_l.mp h6
  refine ⟨F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6, ?_⟩
  have hTc : (lkTcStateMem stRaw rt pool envPtr td.ngPfx td.ngIdx
      td.c0.es td.c0.cap td.c0.len td.c1.es td.c1.cap td.c1.len
      td.c2.es td.c2.cap td.c2.len td.c3.es td.c3.cap td.c3.len
      td.c4.es td.c4.cap td.c4.len td.s0.es td.s0.cap td.s0.len
      td.s1.es td.s1.cap td.s1.len td.envVer ⋆
      (F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6)) m := by
    unfold lkTcStateMem; fperm hm6
  refine sep_mono (fun m' hm' => ⟨td.ngPfx, td.ngIdx, td.c0.es, td.c0.cap, td.c0.len,
    td.c1.es, td.c1.cap, td.c1.len, td.c2.es, td.c2.cap, td.c2.len,
    td.c3.es, td.c3.cap, td.c3.len, td.c4.es, td.c4.cap, td.c4.len,
    td.s0.es, td.s0.cap, td.s0.len, td.s1.es, td.s1.cap, td.s1.len, td.envVer,
    LkHeapMap.empty, [], List.nodup_nil,
    (fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩),
    (fun _ _ h => nomatch h), by simp only [lkHeapObjsMem, sep_emp]; exact hm'⟩) hTc

private theorem q_slots_det_mem :
    ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
      {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m →
      (lkEnvEntriesMem base s2 ⋆ R2) m → s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | base, a :: as, b :: bs, R1, R2, m, hl, h1, h2 => by
    simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2
    have e0 : b0 = a0 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    have e1 : b1 = a1 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    have e2 : b2 = a2 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    have e3 : b3 = a3 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    subst e0 e1 e2 e3
    exact congrArg _ (q_slots_det_mem (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

private theorem q_reconcile_decode_to_liveEnvCore {rt envPtr : BitVec 64} {st : DecodeSt}
    {roots : Bag} {envD : LkDecodeEnvData} {Hsem : LkHeapMap} {lkenv : LkEnv}
    {Pdec Psem : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv st envPtr envD)
    (hDec : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆ Pdec) m)
    (hSem : (LkLiveHeapInvCore rt Hsem ⋆ lkEnvLiveMem Hsem envPtr lkenv ⋆ Psem) m) :
    ∃ F : Mem 64 → Prop, (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆ Pdec ⋆ F) m := by
  obtain ⟨_, mObjD, hRoD, _, _, _, hmSpD, _⟩ :=
    lkDecodeInv_split_mObj (by fperm hDec : (lkDecodeModel.inv rt st _ ⋆ _) m)
  obtain ⟨mCS, mES, huS, hdS, hCS, hES⟩ := sep_iff.mp (by fperm hSem :
    (LkLiveHeapInvCore rt Hsem ⋆ (lkEnvLiveMem Hsem envPtr lkenv ⋆ Psem)) m)
  obtain ⟨liveS, hAtS⟩ := lkLiveHeapInvCore_iff_at.mp hCS
  obtain ⟨_, _, mObjS, hRoS, hmSpS, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mCS, mES, huS, hdS, hAtS, hES⟩)
  have hRoDC : LkCoreObjsRo st.1 mObjD := by
    rcases hRoD with ⟨addrs, hnd, hdom, hwf, _, hobjs⟩; exact ⟨addrs, hnd, hdom, hwf, hobjs⟩
  obtain ⟨hRefS, hTrE⟩ := lkEnvData_sync_of_lkEnvLiveMem hDec hSem
  have hRefSt : LkEnvDataReflectsLkEnv st.1 envD lkenv :=
    fun nm ci hE => hRefS nm ci (hTrE nm ci hE)
  obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    hqi', htl', hsl', hcne', hsnd', hcmp', hmEL⟩, hPL⟩ := sep_iff.mp (by fperm hSem :
    (lkEnvLiveMem Hsem envPtr lkenv ⋆ (LkLiveHeapInvCore rt Hsem ⋆ Psem)) m)
  have hZAtR := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, hPL⟩
  obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp (by fperm hDec :
    (envD.mem st envPtr ⋆ (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ Pdec)) m)
  have hFullD : ∃ RF, (lkEnvFullMem envPtr envD.es envD.cap envD.len envD.tombs envD.qi envD.tl
      envD.ver 0#64 envD.upGen ⋆ RF) m := by
    unfold LkDecodeEnvData.mem at hED
    by_cases hes : envD.es = 0#64
    · rw [ite_eq_left hes] at hED; rw [hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED
      cases htk : envD.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some a => rw [htk] at hED; have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
                  exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have hqiEq : envD.qi = qi' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hZAtR
    have e1 := loadVal_cell (t := i32) (by decide) (by fperm hRF :
      (cell (t := i32) (envPtr + 32#64) envD.qi ⋆ _) m)
    have e2 := loadVal_cell (t := i32) (by decide) (by fperm hZAtR :
      (cell (t := i32) (envPtr + 32#64) qi' ⋆ _) m)
    rw [e1] at e2; exact Option.some.inj e2
  have htlEq : envD.tl = tl' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hZAtR
    have e1 := loadVal_cell (t := i32) (by decide) (by fperm hRF :
      (cell (t := i32) (envPtr + 36#64) envD.tl ⋆ _) m)
    have e2 := loadVal_cell (t := i32) (by decide) (by fperm hZAtR :
      (cell (t := i32) (envPtr + 36#64) tl' ⋆ _) m)
    rw [e1] at e2; exact Option.some.inj e2
  have hSlEq : slots' = envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    unfold LkDecodeEnvData.mem at hED
    by_cases hes : envD.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hEs0 : es' = 0#64 := by
        unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hZAtR
        rw [hes] at hRF
        have e1 := loadVal_cell64 (by fperm hRF : (cell64 envPtr 0#64 ⋆ _) m)
        have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es' ⋆ _) m)
        rw [e1] at e2; exact (Option.some.inj e2).symm
      have hCap0 : cap' = 0#64 := Classical.byContradiction fun hne => hcne' hne hEs0
      rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hCap0]; rfl), hED.1]; rfl
    · rw [ite_eq_right hes] at hED
      cases htk : envD.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some a =>
        rw [htk] at hED
        have hFmD := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
        have hEsEq : envD.es = es' := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
          have e1 := loadVal_cell64 (by fperm hFmD : (cell64 envPtr envD.es ⋆ _) m)
          have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es' ⋆ _) m)
          rw [e1] at e2; exact Option.some.inj e2
        have hCapEq : envD.cap = cap' := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
          have e1 := loadVal_cell64 (by fperm hFmD : (cell64 (envPtr + 8#64) envD.cap ⋆ _) m)
          have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 (envPtr + 8#64) cap' ⋆ _) m)
          rw [e1] at e2; exact Option.some.inj e2
        by_cases hCapZ : cap' = 0#64
        · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hCapZ]; rfl),
            List.eq_nil_of_length_eq_zero (l := envD.slots)
              (by rw [hED.1, hCapEq, hCapZ]; rfl)]; rfl
        · rw [ite_eq_right hCapZ] at hZAtR; rw [hEsEq] at hFmD
          exact q_slots_det_mem (by rw [hED.1, hCapEq, hsl']) (by fperm hFmD) (by fperm hZAtR)
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ envD.slots.map (fun s : LkEnvSlot =>
          (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal)),
        (ent.state &&& 3#64) = 1#64 ∧ LiveNameIn st.1 ent.name nm ∧
        ent.hash = nm.hash ∧ LiveCInfoIn st.1 ent.cinfo ci := by
    intro nm ci hfind
    obtain ⟨ent, hentMem, hstE, hnmS, _, hciS⟩ := hcmp' nm ci hfind
    rw [hSlEq] at hentMem
    obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hentMem
    have hes : envD.es ≠ 0#64 := fun h0 => by
      rw [(hEnv.2.1 h0).2.2.2.1] at hsMem; cases hsMem
    obtain ⟨nm0, ci0, hnm0, hhash0, hci0, hcn0⟩ :=
      (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hsMem hstE
    have hnmEq := sameMem_name_det hRoDC hRoS (by fperm hmSpD) (by fperm hmSpS) hnm0 hnmS
    have hciEq : ci0 = ci := by
      subst hnmEq
      exact Option.some.inj ((hRefSt nm0 ci0 ⟨s, hsMem, hstE, hnm0, hci0, hcn0⟩).symm.trans hfind)
    subst hnmEq hciEq
    exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hsMem, hstE, hnm0, hhash0, hci0⟩
  have hSlToEnt : ∀ base (ss : List LkEnvSlot),
      lkEnvSlots base ss =
        lkEnvEntriesMem base (ss.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) := by
    intro base ss; induction ss generalizing base with
    | nil => rfl
    | cons a as ih => simp only [lkEnvSlots, lkEnvEntriesMem, List.map_cons, ih]; rfl
  have hEnvMem : ∃ Fsl, (lkEnvLiveMem st.1 envPtr lkenv ⋆ Fsl) mED := by
    unfold LkDecodeEnvData.mem at hED
    by_cases hes : envD.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hCap0 : envD.cap = 0#64 := (hEnv.2.1 hes).1
      refine ⟨emp, ?_⟩; rw [sep_emp]
      refine ⟨hEnv.1, envD.es, envD.cap, envD.len, envD.tombs, envD.ver, envD.upGen,
        envD.qi, envD.tl, [], by rw [hqiEq]; exact hqi', by rw [htlEq]; exact htl',
        by simp [hCap0], fun hc => absurd hCap0 hc, (fun _ h _ => by cases h),
        (by simpa [hED.1] using hCmp), ?_⟩
      rw [ite_eq_left hCap0, hes]; unfold lkEnvFullMem at hED; fperm hED.2.2
    · rw [ite_eq_right hes] at hED
      cases htk : envD.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some aSz =>
        rw [htk] at hED
        have hCapNe : envD.cap ≠ 0#64 := fun h0 => by
          have := (hEnv.2.2 hes).1; rw [h0] at this; exact Nat.lt_irrefl 0 this
        refine ⟨lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz, ?_⟩
        have hMemE' : ((lkEnvStructMem envPtr envD.es envD.cap envD.len envD.tombs envD.qi
            envD.tl ⋆ cell64 (envPtr + 40#64) envD.ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
            cell64 (envPtr + 56#64) envD.upGen ⋆
            (if envD.cap = 0#64 then emp
             else lkEnvEntriesMem envD.es
               (envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩))) ⋆
            lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz) mED := by
          rw [ite_eq_right hCapNe, ← hSlToEnt]; unfold lkEnvFullMem at hED; fperm hED.2.2
        refine sep_mono (fun _ hx => ⟨hEnv.1, envD.es, envD.cap, envD.len, envD.tombs,
          envD.ver, envD.upGen, envD.qi, envD.tl,
          envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩,
          by rw [hqiEq]; exact hqi', by rw [htlEq]; exact htl',
          by simp [hED.1], fun _ => hes, fun ent hent hstE => ?_, hCmp, hx⟩) hMemE'
        obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hent
        obtain ⟨nm0, ci0, hnm0, hhash0, hci0, hcn0⟩ :=
          (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hsMem hstE
        exact ⟨nm0, ci0, hnm0, hhash0, hci0, hcn0,
          hRefSt nm0 ci0 ⟨s, hsMem, hstE, hnm0, hci0, hcn0⟩⟩
  obtain ⟨Fsl, hEnvM⟩ := hEnvMem
  obtain ⟨mInv, mP, huI, hdI, hInv, hP⟩ := sep_iff.mp hRD
  obtain ⟨Fds, hCore⟩ := lkDecodeInv_to_liveHeapInvCore hInv
  refine ⟨Fds ⋆ Fsl, ?_⟩
  have t : ((lkEnvLiveMem st.1 envPtr lkenv ⋆ Fsl) ⋆
      ((LkLiveHeapInvCore rt st.1 ⋆ Fds) ⋆ Pdec)) m :=
    sep_iff.mpr ⟨mED, mRD, huD, hdD, hEnvM, sep_iff.mpr ⟨mInv, mP, huI, hdI, hCore, hP⟩⟩
  dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm t

private theorem q_array64_split_at {base : BitVec 64} {xs : List (BitVec 64)} {idx : Nat}
    {m : Mem 64} (hfit : xs.length * 8 < 2 ^ 64) (hle : idx ≤ xs.length)
    (hm : array64 base xs m) :
    (array64 base (xs.take idx) ⋆ SfDeclsArrayMem base idx (xs.drop idx)) m := by
  have hsp : xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
  rw [hsp, array64_append] at hm
  have htl : (xs.take idx).length = idx := List.length_take_of_le hle
  rw [htl] at hm
  have hmul : BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (idx * 8) := by rw [Nat.mul_comm]
  rw [hmul] at hm
  exact sep_mono_r (fun _ ha => ⟨by rw [List.length_drop]; omega, ha⟩) hm

private theorem q_v2t_bagOfNzList_pos {xs : List (BitVec 64)} {q : BitVec 64}
    (hm : q ∈ xs) (hne : q ≠ 0#64) : 0 < bagOfNzList xs q := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [bagOfNzList, bagAdd, ite_eq_right hne, bagSingle, ite_true]; omega
    · by_cases hx : x = 0#64
      · simp only [bagOfNzList, hx, ite_true]; exact ih htl
      · simp only [bagOfNzList, hx, ite_false, bagAdd]; have := ih htl; omega

private def qPreDHNames : List Sym := by_elab
  let fns := Env.AddDecl.lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    lkSfV2NbRoAccessor_fns ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]
  return Lean.toExpr (fns.map Fn.name)

private theorem q_preDHNames_eq : lkSfV2AdPostPreDeclHooks.map Fn.name = qPreDHNames := by
  t_kernel_rfl

private theorem q_decodeInv_mheap_malloc_exact {rt sz : BitVec 64} {st0 : DecodeSt}
    {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hpos : 0 < sz.toNat) (hm : (lkDecodeModel.inv rt st0 roots ⋆ R) m)
    (hoom : ∀ st1 m1, lkDecodeModel.PreservesRoots st0 st1 roots →
      (lkDecodeModel.inv rt st1 roots ⋆ R) m1 → Q (0#64, ()) m1)
    (hok : ∀ p st1 m1, p ≠ 0#64 → lkDecodeModel.PreservesRoots st0 st1 roots →
      lkDecodeModel.rawLive st1 p sz.toNat (allocCap sz.toNat) →
      (∀ q szq tk, lkDecodeModel.rawLive st0 q szq tk → q ≠ p) →
      sfScratchOwn rt sz p m1 →
      (lkDecodeModel.inv rt st1 roots ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ R) m1 →
      Q (p, ()) m1) :
    c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  obtain ⟨mInv0, mR0, hu0, hd0, hInv0, hR0⟩ := sep_iff.mp hm
  obtain ⟨Fds0, hCore0⟩ := lkDecodeInv_to_liveHeapInvCore hInv0
  have hmCore0 : (LkLiveHeapInvCore rt st0.1 ⋆ (Fds0 ⋆ R)) m := by
    have t : ((LkLiveHeapInvCore rt st0.1 ⋆ Fds0) ⋆ R) m :=
      sep_iff.mpr ⟨mInv0, mR0, hu0, hd0, hCore0, hR0⟩
    fperm t
  have hMal0 : c0MheapMallocSpec (rt, sz, ()) m
      (fun (p, ()) m1 =>
        (p = 0#64 → Q (0#64, ()) m1) ∧
        (p ≠ 0#64 → ∃ st1 tokS,
          lkDecodeModel.PreservesRoots st0 st1 roots ∧
          lkDecodeModel.rawLive st1 p sz.toNat tokS ∧
          (∀ q szq tk, lkDecodeModel.rawLive st0 q szq tk → q ≠ p) ∧
          (lkDecodeModel.inv rt st1 roots ⋆ region p sz.toNat ⋆
            lkDecodeModel.rawSlack p sz.toNat tokS ⋆ R) m1))
      (fun _ _ _ _ => False) :=
    lkDecodeInv_mheap_malloc ⟨hpos, st0, roots, R, hm,
      fun st1 m1 hp1 hm1 => ⟨fun _ => hoom st1 m1 hp1 hm1, fun hne => absurd rfl hne⟩,
      fun p st1 tokS m1 hpNe hp1 hLv hFr hm1 =>
        ⟨fun h0 => absurd h0 hpNe, fun _ => ⟨st1, tokS, hp1, hLv, hFr, hm1⟩⟩⟩
  refine hMh.mal_mono _ _ _ _ _ _
    (hMh.mal_pres (kept := []) hpos hmCore0 (fun _ h => by cases h) hMal0)
    fun ⟨p, ⟨⟩⟩ m1 ⟨⟨hZ, hNZ⟩, hOwn⟩ => ?_
  by_cases hp : p = 0#64
  · subst hp; exact hZ rfl
  · obtain ⟨st1, tokS, hp1, hLv, hFr, hm1⟩ := hNZ hp
    obtain ⟨_, hOwnP, _, _⟩ := hOwn hp
    have hTokEq : tokS = allocCap sz.toNat := by
      obtain ⟨mI1, mRest1, hu1, hd1, ⟨w1, _, _, _, hw1⟩, _⟩ := sep_iff.mp (by fperm hm1 :
        (lkDecodeModel.inv rt st1 roots ⋆ _) m1)
      have hMh1 : (MultiHeapInv rt w1.regs w1.live ⋆
          (lkRtMetaMem rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
           lkHeapObjsMem st1.1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mRest1)) m1 := by
        have t : (w1.mem ⋆ Eq mRest1) m1 := sep_iff.mpr ⟨mI1, mRest1, hu1, hd1, hw1, rfl⟩
        unfold LkDecodeZoneData.mem at t; fperm t
      obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwnP
      obtain ⟨_, hMh1a, _⟩ := sep_tighten_r hMh1
      obtain ⟨_, hMhAa, _⟩ := sep_tighten_r hmA
      obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hMh1a hMhAa
      have hlvW1 : w1.live p = some tokS := w1.rawInLive p tokS hLv.1
      rw [hlvEq] at hlvW1; exact Option.some.inj (hlvW1.symm.trans hlvA)
    subst hTokEq
    have hSlToPad : ∀ mS, lkDecodeModel.rawSlack p sz.toNat (allocCap sz.toNat) mS →
        sfScratchPad sz p mS := fun _ hS => by
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
      refine ⟨hLv.2.2.1, by have := hLv.2.2.2.2; omega, ?_⟩
      rwa [show BitVec.ofNat 64 sz.toNat = sz from BitVec.eq_of_toNat_eq (by simp)] at hS
    have hm1' := sep_mono (P := lkDecodeModel.rawSlack p sz.toNat (allocCap sz.toNat))
      hSlToPad (by fperm hm1)
    exact hok p st1 m1 hp hp1 hLv hFr hOwnP (by fperm hm1')

public section

/-! ## 1. Unconditional `.quotDecl` & All-`7/7` `hS3Sound` + Joint `hGdSound` Discharges -/

/-- **Unconditional `.quotDecl` `hS3Sound` Discharge (`sfV2Leaf_hS3Sound_quot_uncond`):**
discharges `lk_sf_v2_check_std3_decl` on `.quotDecl` directly over
`SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
RoFrame ⋆ F1` + `SfScratchOwned`, deriving `lkDecodeModel.rawLive st stRaw 216 (allocCap 216)`
automatically from `hOwn1` + `w.liveDom` + `multiHeapInv_live_bounds` (`0` extra hyps!). -/
theorem sfV2Leaf_hS3Sound_quot_uncond (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H1 : LkHeapMap)
    (declPtr : BitVec 64) (Roots : BitVec 64 → Prop)
    (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32])
    (hDecl1 : LiveDeclIn H1 declPtr .quotDecl)
    (hm1 : (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1)
    (hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1)
    (hDecSep : ∃ (st : DecodeSt) (roots : Bag) (envD : LkDecodeEnvData) (Frest : Mem 64 → Prop),
      sfSafeEnvInv st envPtr envD ∧
      (∀ q, Roots q → 0 < bagAdd envD.bag roots q) ∧
      LkHeapLeOn (HeapReach H1 Roots) H1 st.1 ∧
      (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest) m1)
    (hPre1 : lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
      [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
      (fun (s3, ()) m2 =>
        Q1 (s3, ()) m2 ∧
        (s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
            LkDeclStd3GateOk H2 envD .quotDecl ∧
            LkEnvDataReflectsLkEnv H2 envD lkenv ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr .quotDecl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
      (fun _ _ _ _ => False) := by
  obtain ⟨st, roots, envD, Frest, hEnv, hRootsIn, hLe, hmDec⟩ := hDecSep
  have hStRaw := q_own_stRaw_to_rawLive (by fperm hmDec) hOwn1
  exact sfV2Leaf_hS3Sound_all7_discharged ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
    rt envPtr stRaw lkenv H1 declPtr .quotDecl Roots RoFrame F1 m1 Q1 hDecl1 hm1 hOwn1
    (fun _ => ⟨st, roots, envD, Frest, hEnv, hRootsIn, hStRaw, hLe, hmDec⟩) hPre1

/-- **ALL-`7/7` Declaration Kinds Unconditionally Discharged (`sfV2Leaf_hS3Sound_all7_uncond`):**
combines `sfV2Leaf_hS3Sound_quot_uncond` (`.quotDecl`) with `sfV2Leaf_hS3Sound_nonQuot_discharged`
(all `6` non-`.quotDecl` declaration kinds)! -/
theorem sfV2Leaf_hS3Sound_all7_uncond (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H1 : LkHeapMap)
    (declPtr : BitVec 64) (decl : LkDecl) (Roots : BitVec 64 → Prop)
    (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32])
    (hDecl1 : LiveDeclIn H1 declPtr decl)
    (hm1 : (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1)
    (hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1)
    (hQuotDec : decl = .quotDecl →
      ∃ (st : DecodeSt) (roots : Bag) (envD : LkDecodeEnvData) (Frest : Mem 64 → Prop),
        sfSafeEnvInv st envPtr envD ∧
        (∀ q, Roots q → 0 < bagAdd envD.bag roots q) ∧
        LkHeapLeOn (HeapReach H1 Roots) H1 st.1 ∧
        (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆
          sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest) m1)
    (hPre1 : lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
      [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
      (fun (s3, ()) m2 =>
        Q1 (s3, ()) m2 ∧
        (s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
            LkDeclStd3GateOk H2 envD decl ∧
            LkEnvDataReflectsLkEnv H2 envD lkenv ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
      (fun _ _ _ _ => False) := by
  by_cases hq : decl = .quotDecl
  · subst hq
    exact sfV2Leaf_hS3Sound_quot_uncond ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
      rt envPtr stRaw lkenv H1 declPtr Roots RoFrame F1 m1 Q1 hDecl1 hm1 hOwn1 (hQuotDec rfl) hPre1
  · exact sfV2Leaf_hS3Sound_nonQuot_discharged ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
      rt envPtr stRaw lkenv H1 declPtr decl Roots RoFrame F1 m1 Q1 hq hDecl1 hm1 hOwn1 hPre1

/-- **Joint `hGdSound` Discharge (`sfV2Leaf_hGdSound_joint_discharged`):**
fuses `sfV2Leaf_hGdSound_discharged` with `lkSfV2DeclDepthNoMDataSpec` via `v2ObsEnvConj` so that
BOTH `SfLiveEnvCore ⋆ sfTcStateInitMem ⋆ RoFrame ⋆ F0` AND `(lkDecodeModel.inv rt st roots ⋆ R_dec)`
are preserved simultaneously into `m1` (`0` extra hyps!). -/
theorem sfV2Leaf_hGdSound_joint_discharged (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw : BitVec 64} {lkenv : LkEnv} {st : DecodeSt} {roots : Bag}
    {declPtr : BitVec 64} {decl : LkDecl}
    {RoFrame F0 Rdec : Mem 64 → Prop} {m0 : Mem 64} {Q0 : Post [i32]}
    (hDecl0 : LiveDeclIn st.1 declPtr decl)
    (hm0 : (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0)
    (hmDec0 : (lkDecodeModel.inv rt st roots ⋆ Rdec) m0)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m0)
    (hPre0 : lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
      [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
      (fun (gd, ()) m1 =>
        Q0 (gd, ()) m1 ∧
        (gd ≠ 2#32 → gd ≠ 0#32 →
          LkDeclGuardOk 64 decl ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆
            sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m1 ∧
          (lkDecodeModel.inv rt st roots ⋆ Rdec) m1 ∧
          SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1))
      (fun _ _ _ _ => False) := by
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hHasGd := h5.1
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hNin : "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name := fun hm => by
    rw [q_preDHNames_eq] at hm
    have ht := List.contains_iff_mem.mpr hm
    have hf : qPreDHNames.contains "lk_sf_v2_decl_depth_no_mdata" = false := by decide
    rw [ht] at hf; cases hf
  have hHasCore : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has
      "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec := fun xs mx Qx Xx hs => by
    rw [foldFnEnv_eq_of_not_mem hNin]
    exact hxb _ _ _ xs mx Qx Xx _ (hGdCore xs mx Qx Xx hs)
  have hC0 := hHasGd (rt, declPtr, 64#64, ()) m0 Q0 (fun _ _ _ _ => False) hPre0
  have hFlat0 : (LkLiveHeapInvCore rt st.1 ⋆
      (lkEnvLiveMem st.1 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
        RoFrame ⋆ F0)) m0 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm0; fperm hm0
  obtain ⟨mC0, mR0, hu0, hd0, hCore0, hRest0⟩ := sep_iff.mp hFlat0
  obtain ⟨live0, hAt0⟩ := lkLiveHeapInvCore_iff_at.mp hCore0
  have hmAt0 : (LkLiveHeapInvCoreAt rt st.1 live0 ⋆
      (lkEnvLiveMem st.1 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
        RoFrame ⋆ F0)) m0 := sep_iff.mpr ⟨mC0, mR0, hu0, hd0, hAt0, hRest0⟩
  have hC1 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
      [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
      (fun (gd, ()) m1 =>
        gd ≠ 2#32 → gd ≠ 0#32 →
          LkDeclGuardOk 64 decl ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆
            sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m1 ∧
          SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1)
      (fun _ _ _ _ => False) := by
    apply hHasCore; dsimp only [lkSfV2DeclDepthNoMDataCoreSpec]
    by_cases hbad : rt = 0#64 ∨ declPtr = 0#64 ∨ (64#64 : BitVec 64) = 0#64
    · rw [ite_eq_left hbad]; intro _ h0; exact absurd rfl h0
    · rw [ite_eq_right hbad]
      refine ⟨st.1, live0, decl,
        lkEnvLiveMem st.1 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0,
        hDecl0, hmAt0, fun gd m1 hrc hok hmAt1 hne2 hne0 => ?_⟩
      have hgd1 : gd = 1#32 := by
        rcases hrc with rfl | rfl | rfl
        · exact absurd rfl hne0
        · rfl
        · exact absurd rfl hne2
      have hm1Core : (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆
          sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m1 := by
        have h1 := sep_mono (P' := LkLiveHeapInvCore rt st.1)
          (fun _ h => lkLiveHeapInvCore_iff_at.mpr ⟨live0, h⟩) hmAt1
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm h1
      exact ⟨hok hgd1, hm1Core, lkLiveHeapInvCoreAt_preserves_scratch hmAt0 hmAt1 hOwn0⟩
  have hC2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
      [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
      (fun (gd, ()) m1 => gd ≠ 2#32 → gd ≠ 0#32 → (lkDecodeModel.inv rt st roots ⋆ Rdec) m1)
      (fun _ _ _ _ => False) := by
    apply hHasGd; dsimp only [lkSfV2DeclDepthNoMDataSpec]
    by_cases hbad : rt = 0#64 ∨ declPtr = 0#64 ∨ (64#64 : BitVec 64) = 0#64
    · rw [ite_eq_left hbad]; intro _ h0; exact absurd rfl h0
    · rw [ite_eq_right hbad]
      exact ⟨st, roots, decl, Rdec, hDecl0, hmDec0, fun _ _ _ _ hm1 _ _ => hm1⟩
  exact hMonoDH _ _ _ _ _ _ _ _
    (fun ⟨gd, ⟨⟩⟩ m1 ⟨⟨hq, h1⟩, h2⟩ =>
      ⟨hq, fun hne2 hne0 =>
        let ⟨hG, hm1C, hO1⟩ := h1 hne2 hne0
        ⟨hG, hm1C, h2 hne2 hne0, hO1⟩⟩)
    (hConjDH (hConjDH hC0 hC1) hC2)

end

/-! ## 2. Joint Safety + Soundness Single-Step, Loop, `checkDeclsHooks`, & `checkFileFromEmpty` -/

private theorem q_ctxOps_init {rt : BitVec 64} {H : LkHeapMap} {P K : Mem 64 → Prop}
    {ctxRaw opsRaw st hooks pChk pES pIP pDE pAI : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32} {m2 m3 mRm : Mem 64}
    (hLoc : SfHeapCoreLocal rt K)
    (hP : ((LkLiveHeapInvCore rt H ⋆ P) ⋆ (region ctxRaw 40 ⋆ region opsRaw 56)) m2)
    (hm2 : ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRm) m2)
    (hm3 : ((lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRm) m3)
    (hK : K m2) :
    ((LkLiveHeapInvCore rt H ⋆ P) ⋆ (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)) m3 ∧ K m3 :=
  sep_sameDom_replace_coreLocal hLoc
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h)
    hP hm2 hm3 hK

private theorem q_checkDeclHooks_joint_step (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {rt stRaw envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {st : DecodeSt} {roots : Bag} {envD : LkDecodeEnvData}
    {Roots : BitVec 64 → Prop} {RoFrame F0 Frest : Mem 64 → Prop}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hEnv : sfSafeEnvInv st envPtr envD)
    (hRootsIn : ∀ q, Roots q → 0 < bagAdd envD.bag roots q)
    (hDecl0 : LiveDeclIn st.1 declPtr decl)
    (hInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env st.1 m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m)
    (hDec : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest) m)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m)
    (hRootDecl : Roots declPtr)
    (hAdSound : ∀ (H2 : LkHeapMap) (envD2 : LkDecodeEnvData)
        (ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
        (F2 : Mem 64 → Prop) (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD2 decl →
      LkEnvDataReflectsLkEnv H2 envD2 lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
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
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hPre : lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
      c0MheapMallocSpec c0MheapFreeSpec
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, stRaw, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    sfV2CapstoneDeclOutSpec ro Ψ Γ0 (rt, 0#64, stRaw, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m' ∧
            env.LE env' ∧ DeclPost decl lkenv' env'))
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hMonoDH : v2ObsEnvPostMono ΓpreDH := h5.2.2.2.2.2.1
  let S_gd_out : Spec [i64, i64, i64] [i32] :=
    fun xs mx Qx _ => ΓpreDH "lk_sf_v2_decl_depth_no_mdata" [i64, i64, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False)
  let S_s3_out : Spec [i64, i64, i64, i64] [i32] :=
    fun xs mx Qx _ => ΓpreDH "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False)
  let S_ad_out : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
    fun xs mx Qx _ => ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False)
  have hGdM : SpecMono S_gd_out := fun xs mx Q1 Q2 _ _ h hi => hMonoDH _ _ _ xs mx Q1 Q2 _ hi h
  have hS3M : SpecMono S_s3_out := fun xs mx Q1 Q2 _ _ h hi => hMonoDH _ _ _ xs mx Q1 Q2 _ hi h
  have hAdM : SpecMono S_ad_out := fun xs mx Q1 Q2 _ _ h hi => hMonoDH _ _ _ xs mx Q1 Q2 _ hi h
  have hMh := sfMHeapFrameOk_real rt
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ hxb ?_
  refine lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ hGdM hS3M hMh.mal_mono hMh.free_mono hAdM
    (fun xs mx Qx Xx h => foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ xs mx Qx _ Xx h)
    (fun xs mx Qx Xx h => foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ xs mx Qx _ Xx h)
    h5.2.2.1 h5.2.2.2.1
    (fun xs mx Qx Xx h => foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ xs mx Qx _ Xx h)
    (rt, 0#64, stRaw, declPtr, 1#32, hooks, ()) m _ (fun _ _ _ _ => False) ?_
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
        SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F') m' ∧
        SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m' ∧
        env.LE env' ∧ DeclPost decl lkenv' env')
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfV2CheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ stRaw = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩; refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    have hStM : (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) st.1 envPtr lkenv ⋆ RoFrame ⋆ F0)) m := by
      fperm hMem
    obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
    obtain ⟨Rs, hRs⟩ := sfTcStateInitMem_header hS
    have h16 : (cell64 (stRaw + 16#64) envPtr ⋆
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ Rs ⋆ Eq mR)) m := by
      have t : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
          cell64 (stRaw + 16#64) envPtr ⋆ Rs) ⋆ Eq mR) m :=
        sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      fperm t
    have h1 := loadVal_cell64 (by rw [sep_assoc] at hm0; exact hm0)
    have h2 := loadVal_cell64 h16; rw [h1] at h2; exact Option.some.inj h2
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  refine lkCps_mono hGdM
    (sfV2Leaf_hGdSound_joint_discharged (roots := bagAdd envD.bag roots)
      (Rdec := envD.mem st envPtr ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest)
      ro Ψ hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0
      hDecl0 hMem (by fperm hDec) hOwn0 hbr)
    fun ⟨gd, ⟨⟩⟩ m0a ⟨h0a, hGdOk⟩ => ?_
  dsimp only at h0a ⊢
  by_cases hg2 : gd = 2#32; · rw [ite_eq_left hg2] at h0a ⊢; exact hErr 15#32 m0a (by decide) h0a
  rw [ite_eq_right hg2] at h0a ⊢
  by_cases hg0 : gd = 0#32; · rw [ite_eq_left hg0] at h0a ⊢; exact hErr 13#32 m0a (by decide) h0a
  rw [ite_eq_right hg0] at h0a ⊢
  obtain ⟨hGuard, hMem1, hDec1, hOwn1⟩ := hGdOk hg2 hg0
  refine lkCps_mono hS3M
    (sfV2Leaf_hS3Sound_all7_uncond ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
      rt envPtr stRaw lkenv st.1 declPtr decl Roots RoFrame F0 m0a _
      hDecl0 hMem1 hOwn1
      (fun _ => ⟨st, roots, envD, Frest, hEnv, hRootsIn, LkHeapLeOn.refl _ st.1, by fperm hDec1⟩)
      h0a)
    fun ⟨s3, ⟨⟩⟩ m0b ⟨h0b, hS3Ok⟩ => ?_
  dsimp only at h0b ⊢
  by_cases hs2 : s3 = 2#32; · rw [ite_eq_left hs2] at h0b ⊢; exact hErr 15#32 m0b (by decide) h0b
  rw [ite_eq_right hs2] at h0b ⊢
  by_cases hs0 : s3 = 0#32; · rw [ite_eq_left hs0] at h0b ⊢; exact hErr 13#32 m0b (by decide) h0b
  rw [ite_eq_right hs0] at h0b ⊢
  obtain ⟨H2, envD2, F2, hGate, hRef, _, hDecl2, hMem2, hOwn2⟩ := hS3Ok hs2 hs0
  have hSup : SfSupportedDecl decl := lkDeclStd3GateOk_to_sfSupportedDecl hGate
  have hmCore2 : (LkLiveHeapInvCore rt H2 ⋆
      (lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
        RoFrame ⋆ F2)) m0b := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hMem2; fperm hMem2
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore2 hOwn2 h0b)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64; · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwnC1 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m1 := by
    intro bp hbp; rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnCx1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapInvCore rt H2 ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
       RoFrame ⋆ F2)) m1 := by fperm hm1a
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 hOwnC1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  obtain ⟨hm2All, hOwnOp2, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept2 : List (BitVec 64 × BitVec 64) := [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)]
  have hOwnK2All : SfScratchOwned (sfScratchOwn rt) kept2 m2 := by
    intro bp hbp; rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp2
    · exact hOwnK2 bp hmem
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hRo, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hRo, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  obtain ⟨hP3, hOwn3⟩ := q_ctxOps_init
    (P := lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F2)
    (sfScratchOwned_local hMh.own_local kept2)
    (by fperm hm2All) hm2Eq hm3 hOwnK2All
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
    ctxRaw opsRaw RoFrame
  have hExt3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 := by
    have t1 : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        (LkLiveHeapInvCore rt H2 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F2)) m3 := by fperm hP3
    have t2 := sep_mono
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw stRaw hooks mR fu lE pC m)
      (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H2 envPtr lkenv m3 :=
    ⟨lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F2, by
      dsimp only [lkConcreteHeapDen]; fperm hExt3⟩
  have hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  refine lkCps_mono hAdM
    (hAdSound H2 envD2 ctxRaw opsRaw pChk pES pIP pDE pAI F2 m3 _
      hRo hGuard hGate hRef hSup hDecl2 hRootDecl hInv3 hOwn3 hExt3 (hk3 m3 hm3Rm))
    fun ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩ => ?_
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf4, htr4, hfr4, hle4, hDp4, _, hOwn4,
      hAll4⟩ := hOut4 rfl
    have hOwnOp4 : sfScratchOwn rt 56#64 opsRaw m4 := hOwn4 (56#64, opsRaw) List.mem_cons_self
    have hOwnK4 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 :=
      fun bp hbp => hOwn4 bp (List.mem_cons_of_mem _ hbp)
    have hFlat4 : (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
         lkEnvLiveMem H4 envPtr lkenv' ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
         RoFrame ⋆ F4)) m4 := by
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw stRaw hooks mR fu lE pC m) ⋆
          (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
           sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F4)) m4 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen, ExtFrame, SfDeclStepExtFrame] at hAll4
        fperm hAll4
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      fperm t2
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hFlat4 hOwnOp4 hOwnK4
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hOwnCx5 : sfScratchOwn rt 40#64 ctxRaw m5 := hOwn5 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK5 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m5 :=
      fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp)
    have hm5' : (LkLiveHeapInvCore rt H4 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
          RoFrame ⋆ F4)) m5 := by fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hm5' hOwnCx5 hOwnK5
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨hq6, hm6, hOwn6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 :=
      sfLiveEnvMem_iff_core.mpr ⟨sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F4, by
        fperm hCore6⟩
    have hInv6 : SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H4 m6 :=
      ⟨hwf4, htr4, hfr4, Spec.VEnv.le_trans hInv.2.2.2.1 hle4,
        sfLiveEnvMem_to_heapInv hLive6, hLive6⟩
    exact ⟨hq6, fun _ =>
      ⟨budSub', bud', oc', lkenv', env', H4, F4, hInv6, hCore6, hOwn6, hle4, hDp4⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 h6 => hErr rc m6 hrc h6

private theorem q_declLoop_joint (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {needRoots : Bag} {rt envRaw stRaw declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPostMono : ∀ d lke1 lke2 e1 e2, e1.LE e2 → EnvFreshAligned lke2 e2 →
      DeclPost d lke1 e1 → DeclPost d lke2 e2)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64)
    (hfit8 : dPtrs.length * 8 < 2 ^ 64)
    (hStepSafe : SfDeclStepTotalSafe
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
      (fun _ => True) sfSafeEnvInv sfSafeTcInv needRoots rt hooks HookInv KeepRawHook)
    (hAdSound : ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envRaw stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envRaw lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envRaw lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    ∀ (remP : List (BitVec 64)) (idx : Nat) (st : DecodeSt) (ex restRoots hBag : Bag)
      (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv : LkEnv) (env : Spec.VEnv) (F_rest : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      dPtrs.drop idx = remP → idx ≤ dPtrs.length → (hdLen : dPtrs.length = ds.length) →
      (∀ d ∈ ds, SfSupportedDecl d) →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
      (∀ q, 0 < needRoots q → 0 < restRoots q) →
      (∀ (j : Nat) (hj : j < ds.length),
        lkDecodeModel.denDecl st (dPtrs[j]'(hdLen ▸ hj)) (ds[j]'hj) ∧
        0 < restRoots (dPtrs[j]'(hdLen ▸ hj))) →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env st.1 m →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m →
      (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd ex restRoots)))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        HookInv st hBag ⋆ array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ F_rest) m →
      (∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
        (envDataF : LkDecodeEnvData) (tcDataF : LkDecodeTcStateData) (mF : Mem 64),
        LkDecodePreservesOn st stF restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
            ∀ mA, (array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ F_rest) mA → q ∈ mA) →
        sfSafeEnvInv stF envRaw envDataF → sfSafeTcInv stF stRaw envRaw tcDataF →
        (lkDecodeModel.inv rt stF
            (bagAdd exF (bagAdd envDataF.bag (bagAdd tcDataF.bag (bagAdd hBagF restRoots)))) ⋆
          envDataF.mem stF envRaw ⋆ tcDataF.mem stF stRaw rt 0#64 envRaw ⋆
          HookInv stF hBagF ⋆ array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ F_rest) mF →
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
            (∀ d ∈ ds.drop idx, DeclPost d lkenv' env')) →
        Q (rc, ()) mF) →
      lkSfDeclLoopSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0) rt 0#64 stRaw declsPtr hooks idx remP m
        Q := by
  intro remP
  induction remP with
  | nil =>
    intro idx st ex restRoots hBag envData tcData budSub bud oc lkenv env F_rest m Q
      hDrop hIdxLe hdLen _ hEnv hTc _ _ hInv _ hm hQ
    dsimp only [lkSfDeclLoopSpec]
    have hEqLen : idx = ds.length := by
      have h0 : (dPtrs.drop idx).length = 0 := by rw [hDrop]; rfl
      rw [List.length_drop] at h0; omega
    have hBagEq : bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd ex restRoots))) =
        bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBagEq] at hm
    refine hQ 0#32 st ex hBag envData tcData m (LkDecodePreservesOn.refl _ _ _) hEnv hTc hm
      (fun _ => ⟨budSub, bud, oc, lkenv, env, hInv.1, hInv.2.1, hInv.2.2.1, Spec.VEnv.le_refl _,
        fun hF => sfDeclLoopInvCastB_consistent_bounded hInv hF,
        fun d hd => by rw [List.drop_eq_nil_of_le (by omega)] at hd; cases hd⟩)
  | cons p ps ih =>
    intro idx st ex restRoots hBag envData tcData budSub bud oc lkenv env F_rest m Q
      hDrop hIdxLe hdLen hAll hEnv hTc hNeed hDen hInv hOwn hm hQ
    have hIdxLt : idx < ds.length := by
      have h0 : (dPtrs.drop idx).length = ps.length + 1 := by rw [hDrop]; rfl
      rw [List.length_drop] at h0; omega
    have hPeq : dPtrs[idx]'(by omega) = p := by
      have h1 := List.drop_eq_getElem_cons (l := dPtrs) (i := idx) (by omega)
      rw [hDrop] at h1; exact (List.cons.inj h1).1.symm
    have hPsEq : dPtrs.drop (idx + 1) = ps := by
      have h1 := List.drop_eq_getElem_cons (l := dPtrs) (i := idx) (by omega)
      rw [hDrop] at h1; exact (List.cons.inj h1).2.symm
    let d := ds[idx]'hIdxLt
    have hDropD : ds.drop idx = d :: ds.drop (idx + 1) := List.drop_eq_getElem_cons hIdxLt
    have ⟨hDenP, hRootP⟩ := hDen idx hIdxLt
    rw [hPeq] at hDenP hRootP
    have hArrSp : (array64 declsPtr (dPtrs.take idx) ⋆
        cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
        (lkDecodeModel.inv rt st
          (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd ex restRoots)))) ⋆
         envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
         HookInv st hBag ⋆ sfScratchPad 216#64 stRaw ⋆ F_rest)) m := by
      have h1 := sep_mono (P := array64 declsPtr dPtrs)
        (P' := array64 declsPtr (dPtrs.take idx) ⋆ SfDeclsArrayMem declsPtr idx (dPtrs.drop idx))
        (fun _ ha => q_array64_split_at (idx := idx) hfit8 hIdxLe ha) (by fperm hm)
      rw [hDrop] at h1
      have h2 := sep_mono (P := SfDeclsArrayMem declsPtr idx (p :: ps))
        (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
          SfDeclsArrayMem declsPtr (idx + 1) ps)
        (fun _ ha => sfDeclsArrayMem_cons_split ha) (by fperm h1)
      fperm h2
    dsimp only [lkSfDeclLoopSpec]
    refine ⟨⟨_, by fperm hArrSp⟩, ?_⟩
    have hStep0 := hStepSafe envRaw stRaw p d st (bagAdd ex restRoots) hBag envData tcData
      (array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ F_rest) m
      hrtNe henvNe hstNe (hAll d (List.getElem_mem hIdxLt)) trivial hEnv hTc
      (fun q hq => by dsimp only [bagAdd]; have := hNeed q hq; omega)
      hDenP (by dsimp only [bagAdd]; omega) (by fperm hm)
    let RoFrame : Mem 64 → Prop :=
      SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ sfScratchPad 216#64 stRaw
    obtain ⟨Ftc, hTcSplit⟩ := sep_ex_l.mp (sep_mono (P := tcData.mem st stRaw rt 0#64 envRaw)
      (fun _ h => q_tcDataMem_to_initMem h) (by fperm hArrSp))
    have hDecM : (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd ex restRoots)))) ⋆
        envData.mem st envRaw ⋆ sfTcStateInitMem stRaw rt 0#64 envRaw ⋆ RoFrame ⋆
        (Ftc ⋆ HookInv st hBag ⋆ array64 declsPtr (dPtrs.take idx) ⋆
         cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_rest)) m := by
      dsimp only [RoFrame]; fperm hTcSplit
    obtain ⟨Fsem, hFsem⟩ := hInv.2.2.2.2.2
    have hSemM : (LkLiveHeapInvCore rt st.1 ⋆ lkEnvLiveMem st.1 envRaw lkenv ⋆ Fsem) m := by
      dsimp only [lkConcreteHeapDen] at hFsem; fperm hFsem
    obtain ⟨Frec, hCoreM⟩ := q_reconcile_decode_to_liveEnvCore hEnv (by fperm hDecM) hSemM
    let Roots : BitVec 64 → Prop := fun q => q ∈ p :: ps
    have hRootsIn : ∀ q, Roots q →
        0 < bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd ex restRoots))) q := by
      intro q hq
      have hInD : q ∈ dPtrs.drop idx := by rw [hDrop]; exact hq
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem (List.mem_of_mem_drop hInD)
      have hrj := (hDen j (by omega)).2
      rw [hqj] at hrj; dsimp only [bagAdd]; omega
    have hStepJ := q_checkDeclHooks_joint_step (DeclPost := DeclPost) (Roots := Roots) ro Ψ
      hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hEnv hRootsIn hDenP.2 hInv
      (by fperm hCoreM) hDecM hOwn List.mem_cons_self
      (fun H2 envD2 cx op a b c d' e F2 m3 Q3 =>
        hAdSound budSub bud oc lkenv env H2 envD2 p cx op a b c d' e d Roots RoFrame F2 m3 Q3)
      hStep0
    refine sfV2CapstoneDeclOutSpec_mono ro Ψ hxb _ _ _ _ _ _ hStepJ
      fun ⟨rc, ⟨⟩⟩ m1 ⟨hSafe1, hSnd1⟩ => ?_
    obtain ⟨st1, ex1, hBag1, envData1, tcData1, hp1, hEnv1, hTc1, hm1⟩ := hSafe1
    have hp1R : LkDecodePreservesOn st st1 restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
          ∀ mA, (array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ F_rest) mA → q ∈ mA) :=
      hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) (fun _ h => h)
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]
      have hB1 : bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag
          (bagAdd hBag1 (bagAdd ex restRoots)))) =
          bagAdd (bagAdd ex1 ex) (bagAdd envData1.bag (bagAdd tcData1.bag
            (bagAdd hBag1 restRoots))) := by funext q; dsimp only [bagAdd]; omega
      rw [hB1] at hm1
      exact hQ rc st1 (bagAdd ex1 ex) hBag1 envData1 tcData1 m1 hp1R hEnv1 hTc1
        (by fperm hm1) (fun h0 => absurd h0 hrc)
    · rw [ite_eq_right hrc]
      have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
      obtain ⟨budSub1, bud1, oc1, lkenv1, env1, H1, F1, hInv1, hCore1, hOwn1, hLe01, hDp1⟩ :=
        hSnd1 hrc0
      have hB1' : bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag
          (bagAdd hBag1 (bagAdd ex restRoots)))) =
          bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd hBag1
            (bagAdd (bagAdd ex1 ex) restRoots))) := by funext q; dsimp only [bagAdd]; omega
      rw [hB1'] at hm1
      have hSem1 : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envRaw lkenv1 ⋆
          (sfTcStateInitMem stRaw rt 0#64 envRaw ⋆ RoFrame ⋆ F1)) m1 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hCore1; fperm hCore1
      obtain ⟨Frec1, hCore1St⟩ := q_reconcile_decode_to_liveEnvCore hEnv1 (by fperm hm1) hSem1
      have hLive1St : SfLiveEnvMem (lkConcreteHeapDen rt) st1.1 envRaw lkenv1 m1 :=
        sfLiveEnvMem_iff_core.mpr ⟨_, by fperm hCore1St⟩
      have hInv1St : SfDeclLoopInvCastB rt envRaw budSub1 bud1 oc1 lkenv1 env1 st1.1 m1 :=
        ⟨hInv1.1, hInv1.2.1, hInv1.2.2.1, hInv1.2.2.2.1,
          sfLiveEnvMem_to_heapInv hLive1St, hLive1St⟩
      refine ih (idx + 1) st1 (bagAdd ex1 ex) restRoots hBag1 envData1 tcData1
        budSub1 bud1 oc1 lkenv1 env1 F_rest m1 Q hPsEq (by omega) hdLen hAll hEnv1 hTc1 hNeed
        (fun j hj => let ⟨hdj, hrj⟩ := hDen j hj; ⟨hp1R.1 _ _ hrj hdj, hrj⟩)
        hInv1St hOwn1 (by fperm hm1)
        fun rcF stF exF hBagF envDataF tcDataF mF hpF hEnvF hTcF hmF hSndF => ?_
      refine hQ rcF stF exF hBagF envDataF tcDataF mF (hp1R.trans hpF) hEnvF hTcF hmF fun h0 => ?_
      obtain ⟨bsF, bF, ocF, lkeF, eF, hwfF, htrF, halF, hle1F, hconsF, hPostTail⟩ := hSndF h0
      refine ⟨bsF, bF, ocF, lkeF, eF, hwfF, htrF, halF, Spec.VEnv.le_trans hLe01 hle1F, hconsF, ?_⟩
      intro x hx; rw [hDropD] at hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hPostMono d lkenv1 lkeF env1 eF hle1F halF hDp1
      · exact hPostTail x htl

private theorem q_envData_mem_es_base {st : DecodeSt} {envRaw : BitVec 64}
    {envD : LkDecodeEnvData} {mE : Mem 64} (hes : envD.es ≠ 0#64) (hE : envD.mem st envRaw mE) :
    envD.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hes] at hE
  cases htk : envD.tokEs with
  | none => rw [htk] at hE; exact False.elim hE
  | some aSz =>
    rw [htk] at hE; rcases hE with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots envD.es envD.slots ⋆
        lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw envD.es envD.cap envD.len envD.tombs envD.qi
          envD.tl envD.ver 0#64 envD.upGen) mE := by fperm hsp
    refine sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots envD.es envD.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region envD.es envD.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem q_envData_mem_env_base {st : DecodeSt} {envRaw : BitVec 64}
    {envD : LkDecodeEnvData} {mE : Mem 64} (hE : envD.mem st envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hE; by_cases hes : envD.es = 0#64
  · rw [ite_eq_left hes] at hE
    exact region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hE.2.2)
  · rw [ite_eq_right hes] at hE
    cases htk : envD.tokEs with
    | none => rw [htk] at hE; exact False.elim hE
    | some aSz =>
      rw [htk] at hE
      exact sep_mem_of_left (by fperm hE.2.2 :
        (lkEnvFullMem envRaw envD.es envD.cap envD.len envD.tombs
          envD.qi envD.tl envD.ver 0#64 envD.upGen ⋆ _) mE)
        fun _ hf => region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hf)

private theorem q_sep_tighten_l {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mA, (Eq mA ⋆ B) m ∧ A mA :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mA, sep_iff.mpr ⟨mA, mB, hu, hd, rfl, hB⟩, hA⟩

private theorem q_checkDeclsHooks_joint (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {needRoots : Bag} {rt envRaw declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots hBag : Bag} {F_outer : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post [i32]}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPostMono : ∀ d lke1 lke2 e1 e2, e1.LE e2 → EnvFreshAligned lke2 e2 →
      DeclPost d lke1 e1 → DeclPost d lke2 e2)
    (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hStepSafe : SfDeclStepTotalSafe
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
      (fun _ => True) sfSafeEnvInv sfSafeTcInv needRoots rt hooks HookInv KeepRawHook)
    (hAdSound : ∀ (stRaw : BitVec 64) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envRaw stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envRaw lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envRaw lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots)) ⋆
      LkDecodeEnvData.empty.mem st0 envRaw ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
        (envDataF : LkDecodeEnvData) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd envDataF.bag (bagAdd hBagF restRoots))) ⋆
        envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF →
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) ∧
          (∀ d ∈ ds, DeclPost d lkenv' env')) →
      Q (rc, ()) mF) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0)
      (rt, 0#64, envRaw, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False) := by
  have hfit8 : dPtrs.length * 8 < 2 ^ 64 := by omega
  have hdsToNat : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨Popt, hmArr0, hPackOpt⟩ := optRawArray64_to_array64
    (by fperm hm0 : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
      (lkDecodeModel.inv rt st0 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots)) ⋆
       LkDecodeEnvData.empty.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ F_outer)) m0)
  have hNotNullDecl : ¬ (BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64) := by
    rintro ⟨hndNe, rfl⟩
    have hpos : 0 < dPtrs.length := Classical.byContradiction fun h0 =>
      hndNe (by rw [show ds.length = 0 by omega])
    obtain ⟨_, _, hlv0, _⟩ := optRawArray64_unpack_pos hpos (by fperm hm0 :
      (optRawArray64 lkDecodeModel st0 0#64 dPtrs tokD ⋆
        (lkDecodeModel.inv rt st0 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots)) ⋆
         LkDecodeEnvData.empty.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ F_outer)) m0)
    exact hlv0 rfl
  have hOptMem : ∀ mX, (array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mX →
      ∀ q, ((declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) → q ∈ mX := by
    intro mX hmX q hq
    rcases hq with ⟨hne0, rfl⟩ | hO
    · have hpos : 0 < dPtrs.length := Classical.byContradiction fun h0 => by
        have hm0' : (optRawArray64 lkDecodeModel st0 q dPtrs tokD ⋆
            (lkDecodeModel.inv rt st0 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots)) ⋆
             LkDecodeEnvData.empty.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ F_outer)) m0 := by fperm hm0
        obtain ⟨mO, _, _, _, hOpt0, _⟩ := sep_iff.mp hm0'
        unfold optRawArray64 at hOpt0; rw [ite_eq_left (by omega)] at hOpt0
        exact hne0 hOpt0.1
      exact sep_mem_of_left (by fperm hmX : (array64 q dPtrs ⋆ (Popt ⋆ F_outer)) mX)
        fun _ ha => array64_mem_base hpos ha
    · exact sep_mem_of_left (by fperm hmX : (F_outer ⋆ (array64 declsPtr dPtrs ⋆ Popt)) mX) hO
  have hRetOpt : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
      (envDataF : LkDecodeEnvData) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd envDataF.bag (bagAdd hBagF restRoots))) ⋆
        envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mF →
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) ∧
          (∀ d ∈ ds, DeclPost d lkenv' env')) →
      Q (rc, ()) mF := by
    intro rc stF exF hBagF envDataF mF hpF hmF hSndF
    have hmOpt := hPackOpt stF dPtrs
      (lkDecodeModel.inv rt stF _ ⋆ envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆ F_outer) mF
      rfl (fun t hlv => hpF.2 declsPtr (dPtrs.length * 8) t
        (Or.inr (Or.inr (Or.inl ⟨hlv.2.1, rfl⟩))) hlv) (by fperm hmF)
    exact hQ rc stF exF hBagF envDataF mF hpF (by fperm hmOpt) hSndF
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, henvNe⟩)]
  obtain ⟨R0, hup0⟩ := LkDecodeEnvData.empty.upEnv_zero (by fperm hm0 :
    (LkDecodeEnvData.empty.mem st0 envRaw ⋆ _) m0)
  refine ⟨0#64, R0, hup0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64), ite_eq_right hNotNullDecl]
  refine q_decodeInv_mheap_malloc_exact (sz := 216#64) (by decide) (by fperm hmArr0)
    (fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mH, hmO1, hH0⟩ := q_sep_tighten_l (by fperm hmO : (HookInv st0 hBag ⋆ _) mO)
      have hH' := hHookLoc hH0 (LkDecodePreservesOn.of_preservesRoots
        (hpO.mono fun _ hq => bagAdd_pos_right hq))
      have hmOE := LkDecodeEnvData.empty.preserve (fun sz tk _ hl => hpO.2 _ sz tk hl)
        (by fperm hmO1 : (LkDecodeEnvData.empty.mem st0 envRaw ⋆ _) mO)
      have hmO2 : (lkDecodeModel.inv rt stO
            (bagAdd bagEmpty (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots))) ⋆
          LkDecodeEnvData.empty.mem stO envRaw ⋆ HookInv stO hBag ⋆
          array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mO := by
        rw [bagAdd_empty_left]
        have t := sep_mono (P := Eq mH) (P' := HookInv stO hBag) (fun _ h => h ▸ hH')
          (by fperm hmOE)
        fperm t
      exact hRetOpt 15#32 stO bagEmpty hBag LkDecodeEnvData.empty mO
        (LkDecodePreservesOn.of_preservesRoots
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))) hmO2
        (fun h => absurd h (by decide)))
    (fun stRaw st1 m1 hstNe hp1 hStLive hStFresh _ hm1 => ?_)
  dsimp only; rw [ite_eq_right hstNe]
  rw [show (216#64 : BitVec 64).toNat = 216 from rfl] at hStLive hm1
  have hPadToSl : ∀ mS, sfScratchPad 216#64 stRaw mS →
      lkDecodeModel.rawSlack stRaw 216 (allocCap 216) mS := fun _ hS => hS.2.2
  have h1Env := LkDecodeEnvData.empty.preserve (fun sz tk _ hl => hp1.2 _ sz tk hl)
    (by fperm hm1 : (LkDecodeEnvData.empty.mem st0 envRaw ⋆ _) m1)
  obtain ⟨mH1, h1H, hH1⟩ := q_sep_tighten_l (by fperm h1Env : (HookInv st0 hBag ⋆ _) m1)
  have hH1' := hHookLoc hH1 (LkDecodePreservesOn.of_preservesRoots
    (hp1.mono fun _ hq => bagAdd_pos_right hq))
  have hm1' : (lkDecodeModel.inv rt st1 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots))
      ⋆ region stRaw 216 ⋆ (LkDecodeEnvData.empty.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
        sfScratchPad 216#64 stRaw ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) m1 := by
    have t := sep_mono (P := Eq mH1) (P' := HookInv st1 hBag) (fun _ h => h ▸ hH1') (by fperm h1H)
    fperm t
  obtain ⟨Fver, hVerEq⟩ := LkDecodeEnvData.empty.ver_eq (st := st1) (envRaw := envRaw)
  have hEnvVer : (LkDecodeEnvData.empty.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
      sfScratchPad 216#64 stRaw ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) =
      (cell64 (envRaw + 40#64) LkDecodeEnvData.empty.ver ⋆ (Fver ⋆ HookInv st1 hBag ⋆
        sfScratchPad 216#64 stRaw ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) := by
    rw [hVerEq]; funext x; apply propext; constructor <;> intro hx <;> fperm hx
  have hFreeSt : ∀ (rc : BitVec 32) (stT : DecodeSt) (exT hBagT : Bag)
      (envDataT : LkDecodeEnvData) (mT : Mem 64),
      LkDecodePreservesOn st1 stT restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
        region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆
        envDataT.mem stT envRaw ⋆ HookInv stT hBagT ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mT →
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) ∧
          (∀ d ∈ ds, DeclPost d lkenv' env')) →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mF => Q (rc, ()) mF) mT := by
    intro rc stT exT hBagT envDataT mT hpT hmT hSndT
    have hStLiveT := hpT.2 stRaw 216 (allocCap 216) (Or.inr (Or.inl rfl)) hStLive
    obtain ⟨mHT, hmTH, hHT⟩ := q_sep_tighten_l (by fperm hmT : (HookInv stT hBagT ⋆ _) mT)
    have hStNeEnv : envDataT.es ≠ 0#64 → envDataT.es ≠ stRaw := fun hes => by
      symm
      exact sep_disjoint_mem_ne (by fperm hmT : (region stRaw 216 ⋆ (envDataT.mem stT envRaw ⋆ _))
        mT) (fun _ hr => region_mem_base (by decide) hr)
        (fun _ hR => sep_mem_of_left hR fun _ hE => q_envData_mem_es_base hes hE)
    have hStNeH : ∀ q, q ∈ mHT → q ≠ stRaw := fun q hq => by
      symm
      have hsep : (region stRaw 216 ⋆ (Eq mHT ⋆
          (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
           sfScratchPad 216#64 stRaw ⋆ envDataT.mem stT envRaw ⋆
           array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer))) mT := by fperm hmTH
      exact sep_disjoint_mem_ne hsep (fun _ hr => region_mem_base (by decide) hr)
        (fun _ hR => sep_mem_of_left hR fun _ heq => heq ▸ hq)
    refine lkDecodeInv_mheap_free ⟨stT, bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots)),
      216, allocCap 216, envDataT.mem stT envRaw ⋆ Eq mHT ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer,
      hStLiveT, by
        have t := sep_mono (P := sfScratchPad 216#64 stRaw) hPadToSl (by fperm hmTH)
        fperm t, fun stF mF hpF hmF => ?_⟩
    have hmFE := envDataT.preserve (fun sz tk hes hl => hpF.2 _ sz tk (hStNeEnv hes) hl)
      (by fperm hmF : (envDataT.mem stT envRaw ⋆ _) mF)
    have hHT' := hHookLoc hHT
      ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd,
       fun q sz tk hqm hl => hpF.2 q sz tk (hStNeH q hqm) hl⟩
    have hmF' : (lkDecodeModel.inv rt stF
          (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
        envDataT.mem stF envRaw ⋆ HookInv stF hBagT ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mF := by
      have t := sep_mono (P := Eq mHT) (P' := HookInv stF hBagT) (fun _ h => h ▸ hHT')
        (by fperm hmFE)
      fperm t
    have hp01 : LkDecodePreservesOn st0 st1 restRoots (fun _ => True) :=
      LkDecodePreservesOn.of_preservesRoots
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
    have hpAll : LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
      refine ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
          (hpT.1 q v hq (hp01.1 q v hq hd)), fun q sz tk hk hl => ?_⟩
      have hneSt : q ≠ stRaw := hStFresh q sz tk hl
      have hk' : q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO := by
        rcases hk with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      exact hpF.2 q sz tk hneSt (hpT.2 q sz tk hk' (hp1.2 q sz tk hl))
    exact hRetOpt rc stF exT hBagT envDataT mF hpAll hmF' hSndT
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps]
  refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := LkDecodeEnvData.empty.ver)
    (roots := bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots))
    (Or.inr ⟨_, hEnvVer⟩) hm1'
    (fun stO exO mO hpO hmO => by
      rw [ite_eq_left rfl]
      obtain ⟨mHO, hmOH, hHO⟩ := q_sep_tighten_l (by fperm hmO : (HookInv st1 hBag ⋆ _) mO)
      have hHO' := hHookLoc hHO (LkDecodePreservesOn.of_preservesRoots
        (hpO.mono fun _ hq => bagAdd_pos_right hq))
      have hmOE := LkDecodeEnvData.empty.preserve (fun sz tk _ hl => hpO.2 _ sz tk hl)
        (by fperm hmOH : (LkDecodeEnvData.empty.mem st1 envRaw ⋆ _) mO)
      have hmO2 : (lkDecodeModel.inv rt stO
            (bagAdd exO (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots))) ⋆
          region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆
          LkDecodeEnvData.empty.mem stO envRaw ⋆ HookInv stO hBag ⋆
          array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mO := by
        have t := sep_mono (P := Eq mHO) (P' := HookInv stO hBag) (fun _ h => h ▸ hHO')
          (by fperm hmOE)
        fperm t
      exact hFreeSt 15#32 stO exO hBag LkDecodeEnvData.empty mO
        (LkDecodePreservesOn.of_preservesRoots
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))) hmO2
        (fun h => absurd h (by decide)))
    (fun nm st2 m2 hp2 hNmDen hm2 => by
      rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      refine ⟨dPtrs, hdLen.trans hdsToNat.symm, by rw [hdsToNat]; omega, ?_⟩
      let tc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw LkDecodeEnvData.empty.ver)
      have hTc0Bag : bagAdd (bagSingle nm)
            (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots)) =
          bagAdd LkDecodeEnvData.empty.bag
            (bagAdd tc0.bag (bagAdd hBag (bagAdd bagEmpty restRoots))) := by
        rw [LkDecodeTcStateData.init_bag, bagAdd_empty_left]
        funext q; dsimp only [bagAdd]; omega
      rw [hTc0Bag] at hm2
      have hm2Tc := sep_mono (P := lkTcStateMem stRaw rt 0#64 envRaw nm 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag envRaw LkDecodeEnvData.empty.ver))
        (fun _ h => LkDecodeTcStateData.init_mem st2 h) (by fperm hm2)
      obtain ⟨mH2, hm2H, hH2⟩ := q_sep_tighten_l (by fperm hm2Tc : (HookInv st1 hBag ⋆ _) m2)
      have hH2' := hHookLoc hH2 (LkDecodePreservesOn.of_preservesRoots
        (hp2.mono fun _ hq => bagAdd_pos_right hq))
      have hm2E := LkDecodeEnvData.empty.preserve (fun sz tk _ hl => hp2.2 _ sz tk hl)
        (by fperm hm2H : (LkDecodeEnvData.empty.mem st1 envRaw ⋆ _) m2)
      have hmLoop0 : (lkDecodeModel.inv rt st2
            (bagAdd LkDecodeEnvData.empty.bag
              (bagAdd tc0.bag (bagAdd hBag (bagAdd bagEmpty restRoots)))) ⋆
          LkDecodeEnvData.empty.mem st2 envRaw ⋆ tc0.mem st2 stRaw rt 0#64 envRaw ⋆
          HookInv st2 hBag ⋆ array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆
          (Popt ⋆ F_outer)) m2 := by
        have t := sep_mono (P := Eq mH2) (P' := HookInv st2 hBag) (fun _ h => h ▸ hH2')
          (by fperm hm2E)
        fperm t
      have hp02 : lkDecodeModel.PreservesRoots st0 st2 restRoots :=
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
          (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hOwn2 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2 := by
        intro bp hbp; rcases List.mem_singleton.mp hbp with rfl
        have hLv2 := hp2.2 stRaw 216 (allocCap 216) hStLive
        obtain ⟨mI2, mR2, hu2, hd2, ⟨w2, _, _, _, hw2⟩, _⟩ := sep_iff.mp (by fperm hmLoop0 :
          (lkDecodeModel.inv rt st2 _ ⋆ _) m2)
        have hMh2 : (MultiHeapInv rt w2.regs w2.live ⋆
            (lkRtMetaMem rt w2.rm ⋆ lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes ⋆
             lkHeapObjsMem st2.1 w2.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mR2)) m2 := by
          have t : (w2.mem ⋆ Eq mR2) m2 := sep_iff.mpr ⟨mI2, mR2, hu2, hd2, hw2, rfl⟩
          unfold LkDecodeZoneData.mem at t; fperm t
        exact ⟨w2.regs, w2.live, _, hMh2, w2.rawInLive stRaw _ hLv2.1⟩
      have hEmptyInv : SfDeclLoopInvCastB rt envRaw VBudget.empty VBudget.empty
          (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty st2.1 m2 := by
        obtain ⟨mI2, mR2, hu2, hd2, hI2, hR2⟩ := sep_iff.mp (by fperm hmLoop0 :
          (lkDecodeModel.inv rt st2 _ ⋆ (LkDecodeEnvData.empty.mem st2 envRaw ⋆ _)) m2)
        obtain ⟨Fds2, hCore2⟩ := lkDecodeInv_to_liveHeapInvCore hI2
        have hmE2 : (LkLiveHeapInvCore rt st2.1 ⋆ lkEnvLiveMem st2.1 envRaw {} ⋆
            (Fds2 ⋆ tc0.mem st2 stRaw rt 0#64 envRaw ⋆ HookInv st2 hBag ⋆
             array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ Popt ⋆ F_outer)) m2 := by
          have hEmptyEnv : ∀ mE, LkDecodeEnvData.empty.mem st2 envRaw mE →
              lkEnvLiveMem st2.1 envRaw {} mE := fun mE hE => by
            unfold LkDecodeEnvData.mem at hE; simp only [LkDecodeEnvData.empty] at hE
            refine ⟨henvNe, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 256#32, 0#32, [],
              by decide, rfl, rfl, (fun h => absurd rfl h), (fun _ h => by cases h),
              (fun _ _ h => by simp [LkEnv.find?] at h), ?_⟩
            rw [ite_eq_left rfl]; unfold lkEnvFullMem at hE; fperm hE.2.2
          have t0 : ((LkLiveHeapInvCore rt st2.1 ⋆ Fds2) ⋆
              (LkDecodeEnvData.empty.mem st2 envRaw ⋆
                (tc0.mem st2 stRaw rt 0#64 envRaw ⋆ HookInv st2 hBag ⋆
                 array64 declsPtr dPtrs ⋆ sfScratchPad 216#64 stRaw ⋆ (Popt ⋆ F_outer)))) m2 :=
            sep_iff.mpr ⟨mI2, mR2, hu2, hd2, hCore2, by fperm hR2⟩
          have t1 := sep_mono (P := LkDecodeEnvData.empty.mem st2 envRaw) hEmptyEnv (by fperm t0)
          fperm t1
        exact sfDeclLoopInvCastB_empty hmE2
      refine q_declLoop_joint (DeclPost := DeclPost) (needRoots := needRoots) ro Ψ
        hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hPostMono hrtNe henvNe hstNe hfit8
        hStepSafe (hAdSound stRaw) dPtrs 0 st2 bagEmpty restRoots hBag LkDecodeEnvData.empty tc0
        VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty
        (Popt ⋆ F_outer) m2 _ (by simp) (Nat.zero_le _) hdLen hAll
        (sfSafeEnvInv_empty st2 envRaw henvNe) (sfSafeTcInv_init st2 stRaw envRaw nm hstNe henvNe
          hNmDen) hNeed (fun j hj => let ⟨hdj, hrj⟩ := hDen j hj; ⟨hp02.1 _ _ hrj hdj, hrj⟩)
        hEmptyInv hOwn2 hmLoop0
        fun rc st3 ex3 hBag3 envData3 tcData3 m3 hp3 _ _ hm3 hSnd3 => ?_
      obtain ⟨mH3, hm3H, hH3⟩ := q_sep_tighten_l (by fperm hm3 : (HookInv st3 hBag3 ⋆ _) m3)
      have hbag3 : bagAdd ex3 (bagAdd envData3.bag (bagAdd tcData3.bag (bagAdd hBag3 restRoots))) =
          bagAdd tcData3.bag (bagAdd ex3 (bagAdd envData3.bag (bagAdd hBag3 restRoots))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag3] at hm3H
      let Ftc := envData3.mem st3 envRaw ⋆ Eq mH3 ⋆
        sfScratchPad 216#64 stRaw ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer
      refine lkTcStateDestroyExt_decode_any (st0 := st3)
        (rest := bagAdd ex3 (bagAdd envData3.bag (bagAdd hBag3 restRoots))) (F := Ftc)
        (by dsimp only [Ftc]; fperm hm3H) fun st4 ex4 m4 hp4 hm4 => ?_
      have hEnv3In : envData3.es ≠ 0#64 → ∀ mX, Ftc mX → envData3.es ∈ mX := fun hes mX hmX =>
        sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
          (envData3.mem st3 envRaw ⋆ (Eq mH3 ⋆ sfScratchPad 216#64 stRaw ⋆
            array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX)
          fun _ hE => q_envData_mem_es_base hes hE
      have hm4E := envData3.preserve (fun sz tk hes hl =>
          hp4.2 envData3.es sz tk (Or.inr (hEnv3In hes)) hl)
        (by dsimp only [Ftc] at hm4; fperm hm4 : (envData3.mem st3 envRaw ⋆ _) m4)
      have hH3' := hHookLoc hH3
        ⟨fun q v hq hd => hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd,
         fun q sz tk hqm hl =>
           hp4.2 q sz tk (Or.inr fun mX hmX =>
             sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
               (Eq mH3 ⋆ (envData3.mem st3 envRaw ⋆ sfScratchPad 216#64 stRaw ⋆
                 array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX)
               fun _ heq => heq ▸ hqm) hl⟩
      have hm4' : (lkDecodeModel.inv rt st4 (bagAdd (bagAdd ex4 ex3)
            (bagAdd envData3.bag (bagAdd hBag3 restRoots))) ⋆
          region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆
          envData3.mem st4 envRaw ⋆ HookInv st4 hBag3 ⋆
          array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) m4 := by
        rw [← bagAdd_assoc] at hm4E
        have t := sep_mono (P := Eq mH3) (P' := HookInv st4 hBag3) (fun _ h => h ▸ hH3')
          (by fperm hm4E)
        fperm t
      let KR : BitVec 64 → Prop := fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
        (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO
      have hp14 : LkDecodePreservesOn st1 st4 restRoots KR := by
        have hp12' : LkDecodePreservesOn st1 st2 restRoots KR :=
          LkDecodePreservesOn.of_preservesRoots
            (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        have hp23' : LkDecodePreservesOn st2 st3 restRoots KR :=
          hp3.mono (fun _ h => h) fun q hq => by
            rcases hq with hE | hS | hH | hD | hO
            · exact Or.inl hE
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr (Or.inl hH))
            · exact Or.inr (Or.inr (Or.inr fun mA hmA => sep_mem_of_left (by fperm hmA :
                ((array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) ⋆ sfScratchPad 216#64 stRaw) mA)
                fun mY hmY => hOptMem mY hmY q (Or.inl hD)))
            · exact Or.inr (Or.inr (Or.inr fun mA hmA => sep_mem_of_left (by fperm hmA :
                ((array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) ⋆ sfScratchPad 216#64 stRaw) mA)
                fun mY hmY => hOptMem mY hmY q (Or.inr hO)))
        have hp34' : LkDecodePreservesOn st3 st4 restRoots KR :=
          hp4.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
            fun q hq => by
              rcases hq with hEq | hSt | hH | hD | hO
              · subst hEq; exact Or.inr fun mX hmX => sep_mem_of_left
                  (by dsimp only [Ftc] at hmX; fperm hmX : (envData3.mem st3 q ⋆
                    (Eq mH3 ⋆ sfScratchPad 216#64 stRaw ⋆ array64 declsPtr dPtrs ⋆
                      Popt ⋆ F_outer)) mX) fun _ hE => q_envData_mem_env_base hE
              · exact Or.inl hSt
              · exact Or.inr fun mX hmX => sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                  (Eq mH3 ⋆ (envData3.mem st3 envRaw ⋆ sfScratchPad 216#64 stRaw ⋆
                    array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX) fun _ heq =>
                  heq ▸ hHookMem st3 hBag3 mH3 q hH3 hH
              · exact Or.inr fun mX hmX => sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                  ((array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) ⋆ (envData3.mem st3 envRaw ⋆ Eq mH3 ⋆
                    sfScratchPad 216#64 stRaw)) mX) fun mY hmY => hOptMem mY hmY q (Or.inl hD)
              · exact Or.inr fun mX hmX => sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                  ((array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) ⋆ (envData3.mem st3 envRaw ⋆ Eq mH3 ⋆
                    sfScratchPad 216#64 stRaw)) mX) fun mY hmY => hOptMem mY hmY q (Or.inr hO)
        exact hp12'.trans (hp23'.trans hp34')
      exact hFreeSt rc st4 (bagAdd ex4 ex3) hBag3 envData3 m4 hp14 hm4'
        (by simpa [List.drop_zero] using hSnd3))

private theorem q_region64_to_env {env : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region env 64 ⋆ R) m) :
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64),
      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m := by
  have s1 := sf_region_split (a := env) (n₁ := 32) (n₂ := 32) (by decide) hm
  have s2 := sf_region_split (a := env + 32#64) (n₁ := 4) (n₂ := 28) (by decide) (m := m)
    (by fperm s1)
  have s3 := sf_region_split (a := env + 36#64) (n₁ := 4) (n₂ := 24) (by decide) (m := m)
    (by simp only [BitVec.add_assoc] at s2; fperm s2)
  obtain ⟨qi, hq⟩ := sep_ex_l.mp (sep_mono (P := region (env + 32#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by simp only [BitVec.add_assoc] at s3; fperm s3))
  obtain ⟨tl, ht⟩ := sep_ex_l.mp (sep_mono (P := region (env + 36#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm hq))
  obtain ⟨a, ha, ham⟩ := sf_region_split_u64s (base := env) (n := 4) (m := m) (by decide)
    (by fperm ht)
  rcases a with _ | ⟨es, _ | ⟨cap, _ | ⟨len, _ | ⟨tombs, _ | _⟩⟩⟩⟩ <;> try (simp at ha)
  obtain ⟨b, hb, hbm⟩ := sf_region_split_u64s (base := env + 40#64) (n := 3) (m := m) (by decide)
    (by fperm ham)
  rcases b with _ | ⟨ver, _ | ⟨upEnv, _ | ⟨upGen, _ | _⟩⟩⟩ <;> try (simp at hb)
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem; simp only [array64, sep_emp, BitVec.add_assoc] at hbm ⊢
  fperm hbm

public section

/-- **Joint Safety + Soundness `lkSfCheckFileFromEmptySpec` Closure (ZERO `hS3QuotSound`!):**
executes `lk_sf_v2_check_file_from_empty` with `sfV2CapstoneDeclOutSpec ro Ψ Γ0` directly over
`hStepSafe` + `hAdSound`, discharging `.quotDecl` `hS3Sound` unconditionally across ALL `7/7`
declaration kinds AND preserving an arbitrary monotone `DeclPost d lkenv' env'` for every
`d ∈ ds`! -/
theorem sfV2Leaf_checkFileFromEmpty_joint (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {needRoots : Bag} {rt declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots hBag : Bag} {F_outer : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post [i32]}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPostMono : ∀ d lke1 lke2 e1 e2, e1.LE e2 → EnvFreshAligned lke2 e2 →
      DeclPost d lke1 e1 → DeclPost d lke2 e2)
    (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hStepSafe : SfDeclStepTotalSafe
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
      (fun _ => True) sfSafeEnvInv sfSafeTcInv needRoots rt hooks HookInv KeepRawHook)
    (hAdSound : ∀ (envRaw stRaw : BitVec 64) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envRaw stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envRaw lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envRaw lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 (bagAdd hBag restRoots) ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd hBagF restRoots)) ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF →
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) ∧
          (∀ d ∈ ds, DeclPost d lkenv' env')) →
      Q (rc, ()) mF) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0))
      (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps, TypeChecker.EngineWpState.lkCps]
  rw [ite_eq_right hrtNe]
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, bagAdd hBag restRoots,
    HookInv st0 hBag ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer,
    by fperm hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mHO, hmOH, hHO⟩ := q_sep_tighten_l (by fperm hmO : (HookInv st0 hBag ⋆ _) mO)
      have hHO' := hHookLoc hHO (LkDecodePreservesOn.of_preservesRoots hpO)
      have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
        (by fperm hmOH : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) mO)
      have hmO2 : (lkDecodeModel.inv rt stO (bagAdd bagEmpty (bagAdd hBag restRoots)) ⋆
          HookInv stO hBag ⋆ optRawArray64 lkDecodeModel stO declsPtr dPtrs tokD ⋆ F_outer) mO := by
        rw [bagAdd_empty_left]
        have t := sep_mono (P := Eq mHO) (P' := HookInv stO hBag) (fun _ h => h ▸ hHO')
          (by fperm hmOOpt)
        fperm t
      exact hQ 15#32 stO bagEmpty hBag mO
        (LkDecodePreservesOn.of_preservesRoots (hpO.mono fun _ hq => bagAdd_pos_right hq)) hmO2
        (fun h => absurd h (by decide)),
    fun envRaw st1 tokE m1 henvNe hp1 hEnvLive hEnvFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right henvNe]
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hEnvLive hm1
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hm1E⟩ :=
    q_region64_to_env (env := envRaw) (m := m1) (by fperm hm1)
  refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, _, by fperm hm1E, fun m2 hm2 => ?_⟩
  have hm2Env := sep_mono
    (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
    (fun _ h => LkDecodeEnvData.empty_mem st1 h) hm2
  obtain ⟨mH1, hm2H, hH1⟩ := q_sep_tighten_l (by fperm hm2Env : (HookInv st0 hBag ⋆ _) m2)
  have hH1' := hHookLoc hH1 (LkDecodePreservesOn.of_preservesRoots hp1)
  have hm2Opt := optRawArray64_preserve (fun t hl => hp1.2 _ _ t hl)
    (by fperm hm2H : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) m2)
  have hm2' : (lkDecodeModel.inv rt st1 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots))
      ⋆ LkDecodeEnvData.empty.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
      optRawArray64 lkDecodeModel st1 declsPtr dPtrs tokD ⋆
      (lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) m2 := by
    have hbag0 : LkDecodeEnvData.empty.bag = bagEmpty := rfl
    rw [hbag0, bagAdd_empty_left]
    have t := sep_mono (P := Eq mH1) (P' := HookInv st1 hBag) (fun _ h => h ▸ hH1')
      (by fperm hm2Opt)
    fperm t
  refine q_checkDeclsHooks_joint (DeclPost := DeclPost) (needRoots := needRoots) ro Ψ
    hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hPostMono hHookLoc hHookMem hrtNe henvNe
    hNeed hStepSafe (hAdSound envRaw) hdLen hmax hAll
    (fun i hi => let ⟨hd0, hr0⟩ := hDen i hi; ⟨hp1.1 _ _ (bagAdd_pos_right hr0) hd0, hr0⟩) hm2'
    fun rc st3 ex3 hBag3 envData3 m3 hp3 hm3 hSnd3 => ?_
  obtain ⟨mH3, hm3H, hH3⟩ := q_sep_tighten_l (by fperm hm3 : (HookInv st3 hBag3 ⋆ _) m3)
  have hbag3 : bagAdd ex3 (bagAdd envData3.bag (bagAdd hBag3 restRoots)) =
      bagAdd envData3.bag (bagAdd ex3 (bagAdd hBag3 restRoots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag3] at hm3H
  let Fenv := Eq mH3 ⋆ optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
    lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer
  refine lkEnvDestroyExt_decode_any (st0 := st3) (rest := bagAdd ex3 (bagAdd hBag3 restRoots))
    (F := Fenv) (by dsimp only [Fenv]; fperm hm3H) fun st4 ex4 m4 hp4 hm4 => ?_
  have hEnvLive4 : lkDecodeModel.rawLive st4 envRaw 64 tokE :=
    hp4.2 envRaw 64 tokE (Or.inl rfl) (hp3.2 envRaw 64 tokE (Or.inl rfl) hEnvLive)
  have hH3' := hHookLoc hH3
    ⟨fun q v hq hd => hp4.1 q v (bagAdd_pos_right hq) hd,
     fun q sz tk hqm hl => hp4.2 q sz tk (Or.inr fun _ hF =>
       sep_mem_of_left (by dsimp only [Fenv] at hF; fperm hF :
         (Eq mH3 ⋆ (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
           lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) _)
         fun _ he => he ▸ hqm) hl⟩
  have hDeclNotEnv : declsPtr ≠ 0#64 → declsPtr ≠ envRaw := fun hne heq => by
    obtain ⟨mA, mB, _, hdAB, hA, hB⟩ := sep_iff.mp (by dsimp only [Fenv] at hm4; fperm hm4 :
      (region envRaw 64 ⋆ (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆ _)) m4)
    have h1m : envRaw ∈ mA := region_mem_base (by decide) hA
    have h2m : envRaw ∈ mB :=
      sep_mem_of_left hB fun _ hO => heq ▸ lkSfV2OptRawArray64MemBase hne hO
    have := mem_inter_iff.mpr ⟨h1m, h2m⟩
    rw [← inter_eq, hdAB] at this; exact Std.ExtHashMap.not_mem_empty this
  have hEnvNeH : ∀ q, q ∈ mH3 → q ≠ envRaw := fun q hqm heq => by
    subst heq
    obtain ⟨mA, mB, _, hdAB, hA, hB⟩ := sep_iff.mp (by dsimp only [Fenv] at hm4; fperm hm4 :
      (region q 64 ⋆ (Eq mH3 ⋆ _)) m4)
    have h1m : q ∈ mA := region_mem_base (by decide) hA
    have h2m : q ∈ mB := sep_mem_of_left hB fun _ he => he ▸ hqm
    have := mem_inter_iff.mpr ⟨h1m, h2m⟩
    rw [← inter_eq, hdAB] at this; exact Std.ExtHashMap.not_mem_empty this
  have hOpt4 := optRawArray64_preserve
    (fun t hl => hp4.2 declsPtr (dPtrs.length * 8) t (Or.inr fun _ hF =>
      sep_mem_of_left (by dsimp only [Fenv] at hF; fperm hF :
        (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
          (Eq mH3 ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) _)
        fun _ hO => lkSfV2OptRawArray64MemBase hl.2.1 hO) hl)
    (by dsimp only [Fenv] at hm4; fperm hm4 :
      (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆ _) m4)
  refine lkDecodeInv_mheap_free ⟨st4, bagAdd (bagAdd ex4 ex3) (bagAdd hBag3 restRoots), 64, tokE,
    Eq mH3 ⋆ optRawArray64 lkDecodeModel st4 declsPtr dPtrs tokD ⋆ F_outer, hEnvLive4,
    by rw [← bagAdd_assoc] at hOpt4; fperm hOpt4, fun st5 m5 hp5 hm5 => ?_⟩
  have hH3'' := hHookLoc hH3'
    ⟨fun q v hq hd => hp5.1 q v (bagAdd_pos_right hq) hd,
     fun q sz tk hqm hl => hp5.2 q sz tk (hEnvNeH q hqm) hl⟩
  have hOpt5 := optRawArray64_preserve
    (fun t hl => hp5.2 declsPtr (dPtrs.length * 8) t (hDeclNotEnv hl.2.1) hl)
    (by fperm hm5 : (optRawArray64 lkDecodeModel st4 declsPtr dPtrs tokD ⋆ _) m5)
  have hm5' : (lkDecodeModel.inv rt st5 (bagAdd (bagAdd ex4 ex3) (bagAdd hBag3 restRoots)) ⋆
      HookInv st5 hBag3 ⋆ optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ F_outer) m5 := by
    have t := sep_mono (P := Eq mH3) (P' := HookInv st5 hBag3) (fun _ h => h ▸ hH3'')
      (by fperm hOpt5)
    fperm t
  have hp05 : LkDecodePreservesOn st0 st5 restRoots
      (fun q => KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
    refine ⟨fun q v hq hd => ?_, fun q sz tk hk hl => ?_⟩
    · have h1 := hp1.1 q v (bagAdd_pos_right hq) hd
      have h3 := hp3.1 q v hq h1
      have h4 := hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) h3
      exact hp5.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) h4
    · have hneE : q ≠ envRaw := hEnvFresh q sz tk hl
      have hl1 := hp1.2 q sz tk hl
      have hk3 : q = envRaw ∨ KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, (lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer) mO → q ∈ mO := by
        rcases hk with hK | hD | hO
        · exact Or.inr (Or.inl hK)
        · exact Or.inr (Or.inr (Or.inl hD))
        · exact Or.inr (Or.inr (Or.inr fun _ hmO => sep_mem_of_left (by fperm hmO :
            (F_outer ⋆ lkDecodeModel.rawSlack envRaw 64 tokE) _) hO))
      have hl3 := hp3.2 q sz tk hk3 hl1
      have hk4 : q = envRaw ∨ ∀ mF, Fenv mF → q ∈ mF := Or.inr fun mF hmF => by
        rcases hk with hK | ⟨hne, rfl⟩ | hO
        · exact sep_mem_of_left (by dsimp only [Fenv] at hmF; fperm hmF : (Eq mH3 ⋆ _) mF)
            fun _ he => he ▸ hHookMem st3 hBag3 mH3 q hH3 hK
        · exact sep_mem_of_left (by dsimp only [Fenv] at hmF; fperm hmF :
            (optRawArray64 lkDecodeModel st3 q dPtrs tokD ⋆ _) mF)
            fun _ hO => lkSfV2OptRawArray64MemBase hne hO
        · exact sep_mem_of_left (by dsimp only [Fenv] at hmF; fperm hmF : (F_outer ⋆ _) mF) hO
      exact hp5.2 q sz tk hneE (hp4.2 q sz tk hk4 hl3)
  exact hQ rc st5 (bagAdd ex4 ex3) hBag3 m5 hp05 hm5' hSnd3

end

#assert_std3 sfV2Leaf_hS3Sound_quot_uncond
#assert_std3 sfV2Leaf_hS3Sound_all7_uncond
#assert_std3 sfV2Leaf_hGdSound_joint_discharged
#assert_std3 sfV2Leaf_checkFileFromEmpty_joint

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuot
