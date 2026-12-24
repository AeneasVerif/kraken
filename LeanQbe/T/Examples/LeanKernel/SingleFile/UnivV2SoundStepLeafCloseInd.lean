/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Sound Step Leaf Close — Compiled `V2IndObs` Callee Bundle Discharges
(`SingleFile/UnivV2SoundStepLeafCloseInd`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Compiled Value-Preserving Finishers on `sfCanonΓL1 lkSfRtLiveMod ro` (`3/3`, `0` Hyps!):**
   - `sfCanonΓL1_has_v2Obs_ctorValSetUnsafe` (`v2ObsCtorValSetUnsafeSpec`),
   - `sfCanonΓL1_has_v2Obs_inductValFinish` (`v2ObsInductValFinishSpec`),
   - `sfCanonΓL1_has_v2Obs_recValFinish` (`v2ObsRecValFinishSpec`),
   proved by conjoining MR 178's compiled `v2_*_of_compiled` with `lk_*_ext_wp` via `v2ObsEnvConj`
   on `sfCanonΓL1 lkSfRtLiveMod ro` + `sameMem_cval_det` / `sameMem_list_det`!
2. **Complete `13/13` Compiled `V2IndObsPosHelperCallees` Discharge (`0` Extern Hyps!):**
   - `v2Obs_posHelperCallees_of_canon`: proves ALL `13/13` obligations of
     `V2IndObsPosHelperCallees (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)` directly from
     compiled `sfCanonΓL1 lkSfRtLiveMod ro`, `sfMpzBoundLeCompiledEnv`, and `sfV2IndPreFns`
     (`lk_v2_ind_has_occ` BOTH specs + `lk_v2_ind_is_valid_app` BOTH specs)!
3. **Compiled `21/22` `V2IndObsStage4Callees` Discharge (`v2Obs_stage4Callees_of_addAl`):**
   - Discharges ALL `21/22` L1 + `sfV2IndPreFns` obligations of `V2IndObsStage4Callees` (including
     compiled `lk_v2_ind_declare_ind_ctors`, `lk_v2_ind_add_const`, `v2ObsInductValFinishSpec`,
     and `v2ObsCtorValSetUnsafeSpec`!) from real compiled C0 WPs, leaving ONLY table-aligned
     `lk_env_add_const`!
4. **Compiled Stage-4 Extraction Wrapper (`v2Obs_ad_add_inductive_extract_leafClosed`):**
   plugs `v2Obs_stage4Callees_of_addAl` (`21/22` compiled!) directly into MR 187's
   `v2Obs_ad_add_inductive_extract_compiled_discharged` (while `v2Obs_posHelperCallees_of_canon`
   and all `3/3` compiled value-preserving finishers are exported above for downstream composition).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
  Runtime.ProofsLeanObjDec
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel2
open Env.Spec Env.Decl Env.ProofsEnv Env.ProofsDeclCtors Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Kernel SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2
open FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivAddDeclLeafTotalSafeBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivTcFullCicBase
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors (lkListConsExtSpec)
open UnivTcCicEnvWpBridges (lkExprEqvExtSpec)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerCompiledEnv)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcWhnfDeepWpBase (rcSupp rcAdd1 lkInDeg)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_extra
  sfMpzBoundLe_lift_asm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivGEnvIndBase (GEnvIndState)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundRec UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeTop UnivV2SimpleIndExtractTop
open UnivV2CapstoneWireIndBase UnivV2CapstoneWireInd UnivV2CapstoneWireIndFin3
open UnivV2CapstoneWireIndLast2Lctx UnivV2CapstoneWireIndLast2
open UnivV2CapstoneWireInd2Ctors UnivV2CapstoneWireInd2Builders UnivV2CapstoneWireInd2Lctx
open UnivV2CapstoneWireInd2EnvMut UnivV2CapstoneWireInd2AlgExpr UnivV2CapstoneWireInd2
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Walk UnivV2IndObsStage3Main
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Base UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepInd
open UnivV2SoundStepLeafCloseDet
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SoundStepLeafCloseInd leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Helpers: `sfCanonΓL1` Conjunction, `H.erase o`, & `sfV2IndPreEnv` Lifts -/

private theorem lc_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private theorem lc_sfCanonΓL1_postMono (ro : RoState) :
    v2ObsEnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; generalize lkSfRtLiveMod.fns = fns
  exact v2Obs_foldFnEnv_postMono (fun _ _ _ _ _ _ _ _ _ h => False.elim h) fns

private theorem lc_sfCanonΓL1_conj (ro : RoState) :
    v2ObsEnvConj (sfCanonΓL1 lkSfRtLiveMod ro) := by
  have hwf : ∀ f ∈ lkSfRtLiveMod.fns, f.Wf := lkSfRtLive_fns_wf
  have hall : v2ObsEnvAll (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1
    revert hwf; generalize lkSfRtLiveMod.fns = fns; intro hwf
    exact v2Obs_foldFnEnv_all
      (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun {ι} hI _ _ _ _ _ _ _ h => False.elim (h (@Classical.choice ι hI)))
      (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun {ι} hI _ _ _ _ _ _ _ h => False.elim (h (@Classical.choice ι hI))) fns hwf
  intro f as bs xs m Q₁ Q₂ X
  exact v2ObsEnvAll_to_conj (lc_sfCanonΓL1_postMono ro) hall

private theorem lc_cval_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H LkPersistMap.empty S)
    {p : BitVec 64} {cv : LkConstantVal} (hp : S p)
    (h : cv.Realizes H LkPersistMap.empty p) : cv.Realizes H' LkPersistMap.empty p := by
  rcases cv with ⟨nm, lps, ty⟩; rcases h with ⟨nmp, lpp, typ, hc, hnm, hlps, hty⟩
  have hnS : S nmp := hcl p nmp hp (Or.inl ⟨0, [nmp, lpp, typ], [], hc, by simp⟩)
  have hlS : S lpp := hcl p lpp hp (Or.inl ⟨0, [nmp, lpp, typ], [], hc, by simp⟩)
  have htS : S typ := hcl p typ hp (Or.inl ⟨0, [nmp, lpp, typ], [], hc, by simp⟩)
  exact ⟨nmp, lpp, typ, lkTwoZoneCtor_monoOn hm hp hc,
    lkName_realizes_monoOn hm hcl hnS hnm,
    lkListRealizes_monoOn hm hcl (fun _ _ hS hn => lkName_realizes_monoOn hm hcl hS hn) hlS hlps,
    lkExpr_realizes_monoOn hm hcl htS hty⟩

private theorem lc_recRule_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H LkPersistMap.empty S)
    {p : BitVec 64} {rr : LkRecursorRule} (hp : S p)
    (h : rr.Realizes H LkPersistMap.empty p) : rr.Realizes H' LkPersistMap.empty p := by
  rcases rr with ⟨cn, nf, rhs⟩; rcases h with ⟨cnp, nfp, rhsp, hc, hcn, hnf, hrhs⟩
  have h1 : S cnp := hcl p cnp hp (Or.inl ⟨0, [cnp, nfp, rhsp], [], hc, by simp⟩)
  have h2 : S nfp := hcl p nfp hp (Or.inl ⟨0, [cnp, nfp, rhsp], [], hc, by simp⟩)
  have h3 : S rhsp := hcl p rhsp hp (Or.inl ⟨0, [cnp, nfp, rhsp], [], hc, by simp⟩)
  exact ⟨cnp, nfp, rhsp, lkTwoZoneCtor_monoOn hm hp hc,
    lkName_realizes_monoOn hm hcl h1 hcn,
    lkNatTwoZone_monoOn hm h2 hnf,
    lkExpr_realizes_monoOn hm hcl h3 hrhs⟩

private theorem lc_twoZoneExt_to_coreObjsRo {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (mObj : Mem 64) (Robj : Mem 64 → Prop),
      LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ Robj) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  dsimp only [LkZoneCoreData.mem] at hmW
  have h1 : (lkHeapObjsMem H w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F)) m := by fperm hmW
  obtain ⟨mObj, mRest, hu, hd, hObjs, _⟩ := sep_iff.mp h1
  have hRo : LkCoreObjsRo H mObj :=
    ⟨w.addrs, w.nd, w.domH, fun p o ho =>
      let hw := w.objWf p o (Or.inl ho)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hcs p o ho⟩, hObjs⟩
  exact ⟨mObj, Eq mRest, hRo, sep_iff.mpr ⟨mObj, mRest, hu, hd, rfl, rfl⟩⟩

private theorem lc_twoZoneExt_ctor_cells {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (o : LkHeapObj) (R : Mem 64 → Prop),
      H p = some o ∧ o.pay = .ctor objs sc ∧
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
          (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ R) m := by
  obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_extract_lt hc
  obtain ⟨mObj, Robj, hRo, hmObj⟩ := lc_twoZoneExt_to_coreObjsRo hcs hm
  obtain ⟨Fo, hFo⟩ := core_obj_sep hRo ho hmObj
  dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo; dsimp only [LkObjPayload.atPtr] at hFo
  exact ⟨o, Fo, ho, hpay, by fperm hFo⟩

private theorem lc_bytes_singleton_eq_cell (p : BitVec 64) (u : UInt8) :
    bytes p [u] = cell (t := i8) p u.toBitVec := by
  rw [LeanQbe.T.FC.cell_i8_eq_bytes]; congr 1
  show [u] = Int.toBytes 1 (BitVec.setWidth 8 u.toBitVec).toInt
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h u.toBitVec]; congr 1
  cases u with | ofBitVec b => exact congrArg UInt8.ofBitVec (by simp)

private theorem lc_bytes2_eq_cells (p : BitVec 64) (u0 u1 : UInt8) :
    bytes p [u0, u1] = (cell (t := i8) p u0.toBitVec ⋆ cell (t := i8) (p + 1#64) u1.toBitVec) := by
  have hsp : bytes p [u0, u1] = (bytes p [u0] ⋆ bytes (p + 1#64) [u1]) :=
    Mem.At_append_sep [u0] [u1] p (by simp)
  rw [hsp, lc_bytes_singleton_eq_cell, lc_bytes_singleton_eq_cell]

private theorem lc_bytes7_eq_cells (p : BitVec 64) (u0 u1 u2 u3 u4 u5 u6 : UInt8) :
    bytes p [u0, u1, u2, u3, u4, u5, u6] =
    (cell (t := i8) p u0.toBitVec ⋆ cell (t := i8) (p + 1#64) u1.toBitVec ⋆
     cell (t := i8) (p + 2#64) u2.toBitVec ⋆ cell (t := i8) (p + 3#64) u3.toBitVec ⋆
     cell (t := i8) (p + 4#64) u4.toBitVec ⋆ cell (t := i8) (p + 5#64) u5.toBitVec ⋆
     cell (t := i8) (p + 6#64) u6.toBitVec) := by
  have s1 : bytes p [u0, u1, u2, u3, u4, u5, u6] =
      (bytes p [u0] ⋆ bytes (p + 1#64) [u1, u2, u3, u4, u5, u6]) :=
    Mem.At_append_sep [u0] [u1, u2, u3, u4, u5, u6] p (by simp)
  have s2 : bytes (p + 1#64) [u1, u2, u3, u4, u5, u6] =
      (bytes (p + 1#64) [u1] ⋆ bytes (p + 2#64) [u2, u3, u4, u5, u6]) := by
    have h : bytes (p + 1#64) [u1, u2, u3, u4, u5, u6] =
        (bytes (p + 1#64) [u1] ⋆ bytes (p + 1#64 + 1#64) [u2, u3, u4, u5, u6]) :=
      Mem.At_append_sep [u1] [u2, u3, u4, u5, u6] (p + 1#64) (by simp)
    rwa [show p + 1#64 + 1#64 = p + 2#64 by rw [BitVec.add_assoc]; rfl] at h
  have s3 : bytes (p + 2#64) [u2, u3, u4, u5, u6] =
      (bytes (p + 2#64) [u2] ⋆ bytes (p + 3#64) [u3, u4, u5, u6]) := by
    have h : bytes (p + 2#64) [u2, u3, u4, u5, u6] =
        (bytes (p + 2#64) [u2] ⋆ bytes (p + 2#64 + 1#64) [u3, u4, u5, u6]) :=
      Mem.At_append_sep [u2] [u3, u4, u5, u6] (p + 2#64) (by simp)
    rwa [show p + 2#64 + 1#64 = p + 3#64 by rw [BitVec.add_assoc]; rfl] at h
  have s4 : bytes (p + 3#64) [u3, u4, u5, u6] =
      (bytes (p + 3#64) [u3] ⋆ bytes (p + 4#64) [u4, u5, u6]) := by
    have h : bytes (p + 3#64) [u3, u4, u5, u6] =
        (bytes (p + 3#64) [u3] ⋆ bytes (p + 3#64 + 1#64) [u4, u5, u6]) :=
      Mem.At_append_sep [u3] [u4, u5, u6] (p + 3#64) (by simp)
    rwa [show p + 3#64 + 1#64 = p + 4#64 by rw [BitVec.add_assoc]; rfl] at h
  have s5 : bytes (p + 4#64) [u4, u5, u6] =
      (bytes (p + 4#64) [u4] ⋆ bytes (p + 5#64) [u5, u6]) := by
    have h : bytes (p + 4#64) [u4, u5, u6] =
        (bytes (p + 4#64) [u4] ⋆ bytes (p + 4#64 + 1#64) [u5, u6]) :=
      Mem.At_append_sep [u4] [u5, u6] (p + 4#64) (by simp)
    rwa [show p + 4#64 + 1#64 = p + 5#64 by rw [BitVec.add_assoc]; rfl] at h
  have s6 : bytes (p + 5#64) [u5, u6] =
      (bytes (p + 5#64) [u5] ⋆ bytes (p + 6#64) [u6]) := by
    have h : bytes (p + 5#64) [u5, u6] =
        (bytes (p + 5#64) [u5] ⋆ bytes (p + 5#64 + 1#64) [u6]) :=
      Mem.At_append_sep [u5] [u6] (p + 5#64) (by simp)
    rwa [show p + 5#64 + 1#64 = p + 6#64 by rw [BitVec.add_assoc]; rfl] at h
  rw [s1, s2, s3, s4, s5, s6, lc_bytes_singleton_eq_cell, lc_bytes_singleton_eq_cell,
    lc_bytes_singleton_eq_cell, lc_bytes_singleton_eq_cell, lc_bytes_singleton_eq_cell,
    lc_bytes_singleton_eq_cell, lc_bytes_singleton_eq_cell]; ac_rfl

private theorem lc_lkInDeg_pos_of_child {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p q : BitVec 64} {eo : LkHeapObj},
      p ∈ addrs → H p = some eo → q ∈ eo.pay.children → 0 < lkInDeg H addrs q
  | [], _, _, _, hp, _, _ => by cases hp
  | a :: ps, p, q, eo, hp, hHo, hq => by
    dsimp only [lkInDeg]
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [hHo]; dsimp only; have hpos : 0 < eo.pay.children.count q := List.count_pos_iff.mpr hq
      omega
    · have ih := lc_lkInDeg_pos_of_child hmem hHo hq; omega

/-- For an `rc = 1` object `o` in `v2HeapInv H (bagAdd (v2BagOfOptPtr o) Rrest)`, `o` is NEVER
reachable from any pointer `x` that is either a child of `o` or has `0 < Rrest x`! -/
private theorem lc_rc1_not_reachable {H : LkHeapMap} {Rrest : Bag} {o x : BitVec 64}
    {eo : LkHeapObj} (ho0 : o ≠ 0#64) (hHo : H o = some eo) (hRc1 : eo.hdr.rc = 1#32)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr o) Rrest))
    (hx : x ∈ eo.pay.children ∨ 0 < Rrest x) :
    ∀ q, HeapReach H (fun y => y = x) q → q ≠ o := by
  intro q hq hEq; subst q
  obtain ⟨addrs, hndA, hdomA, hrcA⟩ := hInv.1.2.2.2.2.2.2.1
  rcases hrcA o eo hHo with hst | ⟨hleRc, _, _⟩
  · rw [hRc1] at hst; exact absurd hst (by decide)
  · have hBagO : 1 ≤ bagAdd (v2BagOfOptPtr o) Rrest o := by
      simp only [bagAdd, v2BagOfOptPtr, ite_eq_right ho0, bagSingle, ↓reduceIte]; omega
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [hRc1, h1] at hleRc
    cases hq with
    | root hEq' =>
      subst hEq'
      rcases hx with hCh | hPosR
      · have hoMem : o ∈ addrs := (hdomA o).mp ⟨eo, hHo⟩
        have hPosI := lc_lkInDeg_pos_of_child hoMem hHo hCh
        omega
      · have : 2 ≤ bagAdd (v2BagOfOptPtr o) Rrest o := by
          simp only [bagAdd, v2BagOfOptPtr, ite_eq_right ho0, bagSingle, ↓reduceIte]; omega
        omega
    | @step y _ _ hxy =>
      have hPosI : 0 < lkInDeg H addrs o := by
        rcases hxy with ⟨_, objs, _, hcy, hmem⟩ | ⟨elems, hay, hmem⟩
        · obtain ⟨_, _, oy, hoy, _, _, hpy⟩ := liveCtor_extract_lt hcy
          exact lc_lkInDeg_pos_of_child ((hdomA y).mp ⟨oy, hoy⟩) hoy (by rw [hpy]; exact hmem)
        · rcases hay.2.2 with ⟨oy, _, hoy, _, hpy⟩ | ⟨_, _, _, hp, _⟩
          · exact lc_lkInDeg_pos_of_child ((hdomA y).mp ⟨oy, hoy⟩) hoy
              (by rw [hpy]; exact hmem)
          · cases hp
      omega

private theorem lc_mem_cancel_left {a b1 b2 m : Mem 64}
    (hu1 : a.union b1 = m) (hd1 : a.inter b1 = ∅)
    (hu2 : a.union b2 = m) (hd2 : a.inter b2 = ∅) : b1 = b2 := by
  apply ExtHashMap.ext_getElem?; intro k
  have h1 := congrArg (·[k]?) hu1
  have h2 := congrArg (·[k]?) hu2
  have hi1 := congrArg (·[k]?) hd1
  have hi2 := congrArg (·[k]?) hd2
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at h1 h2
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hi1 hi2
  cases ha : a[k]? with
  | none =>
    simp only [ha, Option.or_none] at h1 h2
    exact h1.trans h2.symm
  | some _ =>
    have hb1 : k ∉ b1 := fun hm => by simp [hm, ha] at hi1
    have hb2 : k ∉ b2 := fun hm => by simp [hm, ha] at hi2
    rw [ExtHashMap.getElem?_eq_none hb1, ExtHashMap.getElem?_eq_none hb2]

/-- Builds `LkCoreObjsRo (H.erase o)` inside `m'` whenever `m'` shares `mRest` (containing
`lkHeapObjsMem H (w.addrs.erase o)`) with `m`! -/
private theorem lc_objsRo_erase_o_in_m' {rt o : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {eo : LkHeapObj} {P1 P2 F : Mem 64 → Prop} {m m' mRest : Mem 64}
    (hcs : ∀ q oq, H q = some oq → LkObjCsSzWf oq)
    (hHo : H o = some eo)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hSplitO : ∀ mO, eo.atPtr o mO → ∃ F1, (P1 ⋆ F1) mO)
    (hSingP1 : ∀ a b, P1 a → P1 b → a = b)
    (hm1 : (P1 ⋆ Eq mRest) m) (hm2 : (P2 ⋆ Eq mRest) m') :
    let Hno : LkHeapMap := fun q => if q = o then none else H q
    ∃ mObjNo RobjNo, LkCoreObjsRo Hno mObjNo ∧ (Eq mObjNo ⋆ RobjNo) m' := by
  intro Hno
  rcases sep_pure_l.mp hm with ⟨_, hmW0⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hmW0 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  dsimp only [LkZoneCoreData.mem] at hmW
  have hoMem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
  rw [lkHeapObjsMem_split_mem H w.nd hoMem hHo] at hmW
  have hcongr : lkHeapObjsMem H (w.addrs.erase o) = lkHeapObjsMem Hno (w.addrs.erase o) :=
    lkHeapObjsMem_congr (w.addrs.erase o) fun q hq => by
      simp [Hno, ne_of_mem_erase_nodup w.nd hq]
  rw [hcongr] at hmW
  have hmO : (eo.atPtr o ⋆ (lkHeapObjsMem Hno (w.addrs.erase o) ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F))) m := by fperm hmW
  obtain ⟨mO, mTail0, huO, hdO, hEO, hTail0⟩ := sep_iff.mp hmO
  obtain ⟨F1, hP1O⟩ := hSplitO mO hEO
  have hP1All : (P1 ⋆ (F1 ⋆ lkHeapObjsMem Hno (w.addrs.erase o) ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F))) m := by
    have t : ((P1 ⋆ F1) ⋆ (lkHeapObjsMem Hno (w.addrs.erase o) ⋆ _)) m :=
      sep_iff.mpr ⟨mO, mTail0, huO, hdO, hP1O, hTail0⟩
    fperm t
  obtain ⟨mP1a, mRa, hua, hda, hP1a, hRa⟩ := sep_iff.mp hP1All
  obtain ⟨mP1b, mRb, hub, hdb, hP1b, rfl⟩ := sep_iff.mp hm1
  have hEqP : mP1a = mP1b := hSingP1 _ _ hP1a hP1b
  subst hEqP
  have hEqR : mRa = mRest := lc_mem_cancel_left hua hda hub hdb
  subst hEqR
  have hNoIn : (lkHeapObjsMem Hno (w.addrs.erase o) ⋆
      (F1 ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F)) mRa := by fperm hRa
  obtain ⟨mObjNo, mT, huNo, hdNo, hObjsNo, _⟩ := sep_iff.mp hNoIn
  have hRoNo : LkCoreObjsRo Hno mObjNo := by
    refine ⟨w.addrs.erase o, w.nd.erase o, fun q => ?_, fun q oq hq => ?_, hObjsNo⟩
    · constructor
      · rintro ⟨oq, hq⟩
        by_cases hqo : q = o
        · simp [Hno, hqo] at hq
        · simp only [Hno, hqo, ↓reduceIte] at hq
          exact (List.mem_erase_of_ne hqo).mpr ((w.domH q).mp ⟨oq, hq⟩)
      · intro hmem
        have hne := ne_of_mem_erase_nodup w.nd hmem
        obtain ⟨oq, hoq⟩ := (w.domH q).mpr (List.mem_of_mem_erase hmem)
        exact ⟨oq, by simp [Hno, hne, hoq]⟩
    · by_cases hqo : q = o
      · simp [Hno, hqo] at hq
      · simp only [Hno, hqo, ↓reduceIte] at hq
        have hw := w.objWf q oq (Or.inl hq)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hcs q oq hq⟩
  obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hm2
  have hmNo' : (Eq mObjNo ⋆ (P2 ⋆ Eq mT)) m' := by
    have t : (P2 ⋆ (Eq mObjNo ⋆ Eq mT)) m' :=
      sep_iff.mpr ⟨mP2, mRa, hu2, hd2, hP2, sep_iff.mpr ⟨mObjNo, mT, huNo, hdNo, rfl, rfl⟩⟩
    fperm t
  exact ⟨mObjNo, P2 ⋆ Eq mT, hRoNo, hmNo'⟩

private theorem lc_isSing_cell {t : Ty} {a : BitVec 64} {v : Val t} :
    ∀ m1 m2 : Mem 64, cell (t := t) a v m1 → cell (t := t) a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem lc_isSing_cell64 {a v : BitVec 64} :
    ∀ m1 m2 : Mem 64, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem lc_isSing_sep {A B : Mem 64 → Prop}
    (hA : ∀ m1 m2, A m1 → A m2 → m1 = m2) (hB : ∀ m1 m2, B m1 → B m2 → m1 = m2) :
    ∀ m1 m2, (A ⋆ B) m1 → (A ⋆ B) m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, hA _ _ ha1 ha2, hB _ _ hb1 hb2]

private theorem lc_core_decl_sub_rt {l1 l2 : List Fn}
    (h1 : List.Sublist l1 lkCoreFullMod.fns) (h2 : List.Sublist l2 Env.Decl.lkDecl_fns) :
    List.Sublist (l1 ++ l2) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (h1.append h2).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))))

private theorem lc_sfCanonΓL1_has_ctorValSetUnsafe_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_set_unsafe" lkCtorValSetUnsafeSpec := by
  have h1 : List.Sublist [lk_ctor_set_uint8] Runtime.LeanObj.lkObj_fns :=
    (by t_kernel_rfl : Runtime.LeanObj.lkObj_fns.filter (·.name == "lk_ctor_set_uint8") =
      [lk_ctor_set_uint8]) ▸ List.filter_sublist
  have h2 : List.Sublist [lk_ctor_val_set_unsafe] Env.Decl.lkDecl_fns :=
    (by t_kernel_rfl : Env.Decl.lkDecl_fns.filter (·.name == "lk_ctor_val_set_unsafe") =
      [lk_ctor_val_set_unsafe]) ▸ List.filter_sublist
  have hC : List.Sublist [lk_ctor_set_uint8] lkCoreFullMod.fns := by
    simpa using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) h1
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_set_uint8]) (f := lk_ctor_val_set_unsafe)
    (lc_core_decl_sub_rt hC h2)
    (by t_kernel_rfl) lk_ctor_val_set_unsafe_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_ctor_val_set_unsafe_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs

private theorem lc_sfCanonΓL1_has_inductValFinish_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_finish" lkInductValFinishExtSpec := by
  have h1 : List.Sublist [lk_dec, lk_ctor_set, lk_ctor_set_uint8] Runtime.LeanObj.lkObj_fns :=
    (by t_kernel_rfl : Runtime.LeanObj.lkObj_fns.filter (fun f => f.name == "lk_dec" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8") =
      [lk_dec, lk_ctor_set, lk_ctor_set_uint8]) ▸ List.filter_sublist
  have h2 : List.Sublist [lk_induct_val_finish] Env.Decl.lkDecl_fns :=
    (by t_kernel_rfl : Env.Decl.lkDecl_fns.filter (·.name == "lk_induct_val_finish") =
      [lk_induct_val_finish]) ▸ List.filter_sublist
  have hC : List.Sublist [lk_dec, lk_ctor_set, lk_ctor_set_uint8] lkCoreFullMod.fns := by
    simpa using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) h1
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_induct_val_finish) (lc_core_decl_sub_rt hC h2)
    (by t_kernel_rfl) lk_induct_val_finish_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_induct_val_finish_ext_wp _
        (sfCanonΓL1_has_dec_ext_core ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs

private theorem lc_sfCanonΓL1_has_recValFinish_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_finish" lkRecValFinishExtSpec := by
  have h1 : List.Sublist [lk_dec, lk_ctor_set, lk_ctor_set_uint8] Runtime.LeanObj.lkObj_fns :=
    (by t_kernel_rfl : Runtime.LeanObj.lkObj_fns.filter (fun f => f.name == "lk_dec" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint8") =
      [lk_dec, lk_ctor_set, lk_ctor_set_uint8]) ▸ List.filter_sublist
  have h2 : List.Sublist [lk_rec_val_finish] Env.Decl.lkDecl_fns :=
    (by t_kernel_rfl : Env.Decl.lkDecl_fns.filter (·.name == "lk_rec_val_finish") =
      [lk_rec_val_finish]) ▸ List.filter_sublist
  have hC : List.Sublist [lk_dec, lk_ctor_set, lk_ctor_set_uint8] lkCoreFullMod.fns := by
    simpa using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) h1
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_ctor_set, lk_ctor_set_uint8])
    (f := lk_rec_val_finish) (lc_core_decl_sub_rt hC h2)
    (by t_kernel_rfl) lk_rec_val_finish_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_rec_val_finish_ext_wp _
        (sfCanonΓL1_has_dec_ext_core ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs

/-! ## 1. Compiled Value-Preserving Finishers (`3/3` on `sfCanonΓL1`, `0` Hyps!) -/

public section

/-- **Compiled `lk_ctor_val_set_unsafe` (`v2ObsCtorValSetUnsafeSpec`)** directly on
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` extra hypotheses!). -/
theorem sfCanonΓL1_has_v2Obs_ctorValSetUnsafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_set_unsafe" v2ObsCtorValSetUnsafeSpec := by
  have hBase := v2_ctorValSetUnsafe_of_compiled ro hnd
  have hCore := lc_sfCanonΓL1_has_ctorValSetUnsafe_core ro hnd
  rintro ⟨o, isu, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, cv, F, hoOk, hInv, hFr, hm, hQ⟩
  by_cases ho0 : o = 0#64
  · subst ho0
    exact hBase (0#64, isu, ()) m Q X ⟨rt, H, ext, R, F, Or.inl rfl, hInv, hFr, hm,
      fun H' m' hle hInv' _ hm' => hQ H' m' hle hInv' (fun h => absurd rfl h) hm'⟩
  · rcases hoOk with rfl | ⟨hCv, eo, hHo, hRc1⟩
    · exact absurd rfl ho0
    have hCall1 := hBase (o, isu, ()) m (fun (r, ()) m' =>
        r = o ∧ ∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
          v2HeapInv H' (bagAdd (v2BagOfOptPtr o) R) ∧
          (∃ cv', LkConstructorVal.Realizes H' LkPersistMap.empty cv' o) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') (fun _ _ _ _ => False)
      ⟨rt, H, ext, R, F, Or.inr ⟨cv, hCv, eo, hHo, hRc1⟩, hInv, hFr, hm,
        fun H' m' hle hInv' hCv' hm' => ⟨rfl, H', hle, hInv', hCv' ho0, hm'⟩⟩
    rcases cv with ⟨cval, indN, cidx, np, nf, oldIu⟩
    rcases hCv with ⟨cvp, ip, cip, npp, nfp, hc, hcvR, _, _, _, _⟩
    obtain ⟨o0, R0, ho0Eq, hpay0, hmCells⟩ := lc_twoZoneExt_ctor_cells hInv.1.2.2.2.2.2.1 hm hc
    have hEoPay : eo.pay = .ctor [cvp, ip, cip, npp, nfp] [if oldIu then 1 else 0] := by
      rw [hHo, Option.some.injEq] at ho0Eq; subst ho0Eq; exact hpay0
    let P1 : Mem 64 → Prop := cell (t := i8) (o + 48#64) (if oldIu then 1 else 0 : UInt8).toBitVec
    let P2 : Mem 64 → Prop := cell (t := i8) (o + 48#64) (if isu ≠ 0#32 then 1#8 else 0#8)
    have hByte48 : (P1 ⋆ (LeanObjHdr.bytesRep.atPtr o o0.hdr ⋆
        array64 (o + 8#64) [cvp, ip, cip, npp, nfp] ⋆
        region (o + BitVec.ofNat 64 (8 + 5 * 8 + 1)) (o0.cap - (8 + 5 * 8 + 1)) ⋆ R0)) m := by
      simp only [List.length_cons, List.length_nil] at hmCells
      rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide, lc_bytes_singleton_eq_cell] at hmCells
      dsimp only [P1]; fperm hmCells
    obtain ⟨mByte, mRest, hu, hd, hBm, hR0m⟩ := sep_iff.mp hByte48
    have hm1 : (P1 ⋆ Eq mRest) m := sep_iff.mpr ⟨mByte, mRest, hu, hd, hBm, rfl⟩
    have hCall2 : sfCanonΓL1 lkSfRtLiveMod ro "lk_ctor_val_set_unsafe" [i64, i32] [i64]
        (o, isu, ()) m (fun _ m' => (P2 ⋆ Eq mRest) m') (fun _ _ _ _ => False) := by
      apply hCore; dsimp only [lkCtorValSetUnsafeSpec]; rw [ite_eq_right ho0]
      exact ⟨_, Eq mRest, hm1, fun m' hm' => hm'⟩
    have hRes := lc_sfCanonΓL1_postMono ro _ _ _ _ _ _ Q _ (fun r m' hPair => by
        rcases r with ⟨r, ⟨⟩⟩
        rcases hPair with ⟨⟨hro, H', hle, hInv', ⟨cv', hCv'⟩, hm'⟩, hm2⟩
        subst r
        rcases hCv' with ⟨cvp', ip', cip', npp', nfp', hc', hcvR', h1', h2', h3', h4'⟩
        obtain ⟨mObj', Robj', hRo', hmObj'⟩ := lc_twoZoneExt_to_coreObjsRo hInv'.1.2.2.2.2.2.1 hm'
        obtain ⟨_, _, _, _, hmCells'⟩ := lc_twoZoneExt_ctor_cells hInv'.1.2.2.2.2.2.1 hm' hc'
        have hcvpEq : cvp' = cvp := by
          obtain ⟨R1', h1⟩ : ∃ R1', (cell64 (o + 8#64) cvp' ⋆ R1') m' := by
            simp only [array64] at hmCells'; exact ⟨_, by fperm hmCells'⟩
          obtain ⟨R2', h2⟩ : ∃ R2', (cell64 (o + 8#64) cvp ⋆ R2') m' := by
            obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hm2
            obtain ⟨RF, hRF⟩ : ∃ RF, (cell64 (o + 8#64) cvp ⋆ RF) mRest := by
              simp only [array64] at hR0m; exact ⟨_, by fperm hR0m⟩
            have t : (P2 ⋆ (cell64 (o + 8#64) cvp ⋆ RF)) m' :=
              sep_iff.mpr ⟨mP2, mRest, hu2, hd2, hP2, hRF⟩
            exact ⟨_, by fperm t⟩
          exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
        subst hcvpEq
        have hNoO := lc_rc1_not_reachable (x := cvp') ho0 hHo hRc1 hInv
          (Or.inl (by rw [hEoPay]; simp [LkObjPayload.children]))
        let Hno : LkHeapMap := fun q => if q = o then none else H q
        have hLeNo : LkHeapLeOn (HeapReach H (fun x => x = cvp')) H Hno := fun q oq hq hoq =>
          ⟨oq, by simp [Hno, hNoO q hq, hoq], rfl, rfl, rfl, rfl⟩
        have hcvNo : cval.Realizes Hno LkPersistMap.empty cvp' :=
          lc_cval_monoOn hLeNo.to_lkHeapMonoOn (heapClosed_reach H _) (TwoZoneReach.root rfl) hcvR
        obtain ⟨mObjNo, RobjNo, hRoNo, hmObjNo⟩ :=
          lc_objsRo_erase_o_in_m' (P1 := P1) (P2 := P2) hInv.1.2.2.2.2.2.1 hHo hm (fun mO hO => by
            unfold LkHeapObj.atPtr at hO; rw [hEoPay] at hO; unfold LkObjPayload.atPtr at hO
            simp only [List.length_cons, List.length_nil] at hO
            rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide,
              lc_bytes_singleton_eq_cell] at hO
            exact ⟨_, by dsimp only [P1]; fperm hO⟩)
          lc_isSing_cell hm1 hm2
        exact hQ H' m' hle hInv'
          (fun _ => ⟨cv', sameMem_cval_det hRo' hRoNo hmObj' hmObjNo hcvR' hcvNo,
            ⟨cvp', ip', cip', npp', nfp', hc', hcvR', h1', h2', h3', h4'⟩⟩) hm')
      (lc_sfCanonΓL1_conj ro hCall1 hCall2)
    exact lc_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ X hRes

/-- **Compiled `lk_induct_val_finish` (`v2ObsInductValFinishSpec`)** directly on
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` extra hypotheses!). -/
theorem sfCanonΓL1_has_v2Obs_inductValFinish (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_finish" v2ObsInductValFinishSpec := by
  have hBase := v2_inductValFinish_of_compiled ro hnd
  have hCore := lc_sfCanonΓL1_has_inductValFinish_ext ro hnd
  rintro ⟨rt, o, nnP, flags, ⟨⟩⟩ m Q X ⟨H, ext, R, nn, iv, F, hoOk, hInv, hFr, hNn, hm, hQ⟩
  by_cases ho0 : o = 0#64
  · subst ho0
    have hCall1 := hBase (rt, 0#64, nnP, flags, ()) m (fun (r, ()) m' =>
        ∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
          v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') (fun _ _ _ _ => False)
      ⟨H, ext, R, nn, F, Or.inl rfl, hInv, hFr, hNn, hm,
        fun r H' m' hle hInv' _ hm' => ⟨H', hle, hInv', hm'⟩⟩
    have hInv0 : v2HeapInv H (rcAdd1 R nnP) := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64) (rcAdd1 R nnP) = rcAdd1 R nnP := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv
    have hCall2 : sfCanonΓL1 lkSfRtLiveMod ro "lk_induct_val_finish" [i64, i64, i64, i32] [i64]
        (rt, 0#64, nnP, flags, ()) m (fun (r, ()) _ => r = 0#64) (fun _ _ _ _ => False) := by
      apply hCore; dsimp only [lkInductValFinishExtSpec]; rw [ite_eq_left rfl]
      exact v2HeapInv_dec hFr hInv0 hm fun _ _ _ _ _ _ _ => rfl
    have hRes := lc_sfCanonΓL1_postMono ro _ _ _ _ _ _ _ _ (fun r m' hPair => by
        rcases r with ⟨r, ⟨⟩⟩; rcases hPair with ⟨⟨H', hle, hInv', hm'⟩, hr0⟩
        subst hr0; exact hQ 0#64 H' m' hle hInv' (fun h => absurd rfl h) hm')
      (lc_sfCanonΓL1_conj ro hCall1 hCall2)
    exact lc_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ X hRes
  · rcases hoOk with rfl | ⟨hIv, eo, hHo, hRc1⟩
    · exact absurd rfl ho0
    have hCall1 := hBase (rt, o, nnP, flags, ()) m (fun (r, ()) m' =>
        ∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
          v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) ∧
          (r ≠ 0#64 → ∃ iv', LkInductiveVal.Realizes H' LkPersistMap.empty iv' r) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') (fun _ _ _ _ => False)
      ⟨H, ext, R, nn, F, Or.inr ⟨iv, hIv, eo, hHo, hRc1⟩, hInv, hFr, hNn, hm,
        fun r H' m' hle hInv' hIv' hm' => ⟨H', hle, hInv', hIv', hm'⟩⟩
    rcases iv with ⟨cval, np, ni, allN, ctorsN, oldNn, ir, iu, imp, ik, hp, he, hleF, irefl⟩
    rcases hIv with ⟨_, cvp, npp, nip, ap, cp, oldNnp, hc, hcvR, _, _, _, _, _⟩
    obtain ⟨o0, R0, ho0Eq, hpay0, hmCells⟩ := lc_twoZoneExt_ctor_cells hInv.1.2.2.2.2.2.1 hm hc
    have hEoPay : eo.pay = .ctor [cvp, npp, nip, ap, cp, oldNnp]
        [if ir then 1 else 0, if iu then 1 else 0, if imp then 1 else 0, if ik then 1 else 0,
         if hp then 1 else 0, if he then 1 else 0, if hleF then 1 else 0] := by
      rw [hHo, Option.some.injEq] at ho0Eq; subst ho0Eq; exact hpay0
    let P1 : Mem 64 → Prop :=
      cell64 (o + 48#64) oldNnp ⋆
      cell (t := i8) (o + 56#64) (if ir then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 57#64) (if iu then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 58#64) (if imp then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 59#64) (if ik then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 60#64) (if hp then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 61#64) (if he then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 62#64) (if hleF then 1 else 0 : UInt8).toBitVec
    let P2 : Mem 64 → Prop :=
      cell64 (o + 48#64) nnP ⋆
      cell (t := i8) (o + 56#64) ((flags &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 57#64) (((flags >>> 1#32) &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 58#64) (((flags >>> 2#32) &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 59#64) (((flags >>> 3#32) &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 60#64) (((flags >>> 4#32) &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 61#64) (((flags >>> 5#32) &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 62#64) (((flags >>> 6#32) &&& 1#32).setWidth 8)
    have ha6 : ∀ a b c d e f : BitVec 64, array64 (o + 8#64) [a, b, c, d, e, f] =
        (cell64 (o + 8#64) a ⋆ cell64 (o + 16#64) b ⋆ cell64 (o + 24#64) c ⋆
         cell64 (o + 32#64) d ⋆ cell64 (o + 40#64) e ⋆ cell64 (o + 48#64) f) :=
      fun a b c d e f => by
      simp only [array64, sep_emp,
        show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
        show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
        show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
        show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
        show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hP1All : (P1 ⋆ (LeanObjHdr.bytesRep.atPtr o o0.hdr ⋆
        cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
        cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) cp ⋆
        region (o + BitVec.ofNat 64 (8 + 6 * 8 + 7)) (o0.cap - (8 + 6 * 8 + 7)) ⋆ R0)) m := by
      simp only [List.length_cons, List.length_nil] at hmCells
      rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6, lc_bytes7_eq_cells,
        show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
        show o + 56#64 + 2#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
        show o + 56#64 + 3#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
        show o + 56#64 + 4#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
        show o + 56#64 + 5#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
        show o + 56#64 + 6#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl] at hmCells
      dsimp only [P1]; fperm hmCells
    obtain ⟨mP1, mRest, hu, hd, hP1m, hR0m⟩ := sep_iff.mp hP1All
    have hm1 : (P1 ⋆ Eq mRest) m := sep_iff.mpr ⟨mP1, mRest, hu, hd, hP1m, rfl⟩
    have hCall2 : sfCanonΓL1 lkSfRtLiveMod ro "lk_induct_val_finish" [i64, i64, i64, i32] [i64]
        (rt, o, nnP, flags, ()) m (fun (r, ()) m' => r = o ∧ (P2 ⋆ Eq mRest) m')
        (fun _ _ _ _ => False) := by
      apply hCore; dsimp only [lkInductValFinishExtSpec]; rw [ite_eq_right ho0]
      exact ⟨_, _, _, _, _, _, _, _, Eq mRest, by dsimp only [P1] at hm1; fperm hm1,
        fun m' hm' => ⟨rfl, by dsimp only [P2]; fperm hm'⟩⟩
    have hRes := lc_sfCanonΓL1_postMono ro _ _ _ _ _ _ Q _ (fun r m' hPair => by
        rcases r with ⟨r, ⟨⟩⟩
        rcases hPair with ⟨⟨H', hle, hInv', hIv', hm'⟩, ⟨hro, hm2⟩⟩
        subst r
        obtain ⟨iv', hIv'⟩ := hIv' ho0
        rcases hIv' with ⟨hrfl', cvp', npp', nip', ap', cp', nnp', hc', hcvR', h1', h2', h3',
          h4', h5'⟩
        obtain ⟨mObj', Robj', hRo', hmObj'⟩ := lc_twoZoneExt_to_coreObjsRo hInv'.1.2.2.2.2.2.1 hm'
        obtain ⟨_, _, _, _, hmCells'⟩ := lc_twoZoneExt_ctor_cells hInv'.1.2.2.2.2.2.1 hm' hc'
        have hcvpEq : cvp' = cvp := by
          obtain ⟨R1', h1⟩ : ∃ R1', (cell64 (o + 8#64) cvp' ⋆ R1') m' := by
            simp only [array64] at hmCells'; exact ⟨_, by fperm hmCells'⟩
          obtain ⟨R2', h2⟩ : ∃ R2', (cell64 (o + 8#64) cvp ⋆ R2') m' := by
            obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hm2
            obtain ⟨RF, hRF⟩ : ∃ RF, (cell64 (o + 8#64) cvp ⋆ RF) mRest := ⟨_, by fperm hR0m⟩
            exact ⟨_, by fperm (sep_iff.mpr ⟨mP2, mRest, hu2, hd2, hP2, hRF⟩ :
              (P2 ⋆ (cell64 (o + 8#64) cvp ⋆ RF)) m')⟩
          exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
        subst hcvpEq
        have hNoO := lc_rc1_not_reachable (x := cvp') ho0 hHo hRc1 hInv
          (Or.inl (by rw [hEoPay]; simp [LkObjPayload.children]))
        let Hno : LkHeapMap := fun q => if q = o then none else H q
        have hLeNo : LkHeapLeOn (HeapReach H (fun x => x = cvp')) H Hno := fun q oq hq hoq =>
          ⟨oq, by simp [Hno, hNoO q hq, hoq], rfl, rfl, rfl, rfl⟩
        have hcvNo : cval.Realizes Hno LkPersistMap.empty cvp' :=
          lc_cval_monoOn hLeNo.to_lkHeapMonoOn (heapClosed_reach H _) (TwoZoneReach.root rfl) hcvR
        have hSingP1 : ∀ a b, P1 a → P1 b → a = b :=
          lc_isSing_sep (lc_isSing_sep (lc_isSing_sep (lc_isSing_sep (lc_isSing_sep
            (lc_isSing_sep (lc_isSing_sep lc_isSing_cell64 lc_isSing_cell) lc_isSing_cell)
            lc_isSing_cell) lc_isSing_cell) lc_isSing_cell) lc_isSing_cell) lc_isSing_cell
        obtain ⟨mObjNo, RobjNo, hRoNo, hmObjNo⟩ :=
          lc_objsRo_erase_o_in_m' (P1 := P1) (P2 := P2) hInv.1.2.2.2.2.2.1 hHo hm (fun mO hO => by
            unfold LkHeapObj.atPtr at hO; rw [hEoPay] at hO; unfold LkObjPayload.atPtr at hO
            simp only [List.length_cons, List.length_nil] at hO
            rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6, lc_bytes7_eq_cells,
              show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
              show o + 56#64 + 2#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
              show o + 56#64 + 3#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
              show o + 56#64 + 4#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
              show o + 56#64 + 5#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
              show o + 56#64 + 6#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl] at hO
            exact ⟨_, by dsimp only [P1]; fperm hO⟩)
          hSingP1 hm1 hm2
        exact hQ o H' m' hle hInv'
          (fun _ => ⟨iv', sameMem_cval_det hRo' hRoNo hmObj' hmObjNo hcvR' hcvNo,
            ⟨hrfl', cvp', npp', nip', ap', cp', nnp', hc', hcvR', h1', h2', h3', h4', h5'⟩⟩) hm')
      (lc_sfCanonΓL1_conj ro hCall1 hCall2)
    exact lc_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ X hRes

/-- **Compiled `lk_rec_val_finish` (`v2ObsRecValFinishSpec`)** directly on
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` extra hypotheses!). -/
theorem sfCanonΓL1_has_v2Obs_recValFinish (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_finish" v2ObsRecValFinishSpec := by
  have hBase := v2_recValFinish_of_compiled ro hnd
  have hCore := lc_sfCanonΓL1_has_recValFinish_ext ro hnd
  rintro ⟨rt, o, nminP, rulesP, flags, ⟨⟩⟩ m Q X
    ⟨H, ext, R, nmin, rv, rulesV, F, hoOk, hInv, hFr, hNm, hRules, hm, hQ⟩
  by_cases ho0 : o = 0#64
  · subst ho0
    have hCall1 := hBase (rt, 0#64, nminP, rulesP, flags, ()) m (fun (r, ()) m' =>
        ∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
          v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') (fun _ _ _ _ => False)
      ⟨H, ext, R, nmin, rulesV, F, Or.inl rfl, hInv, hFr, hNm, hRules, hm,
        fun r H' m' hle hInv' _ hm' => ⟨H', hle, hInv', hm'⟩⟩
    have hInv0 : v2HeapInv H (rcAdd1 (rcAdd1 R rulesP) nminP) := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64) (rcAdd1 (rcAdd1 R nminP) rulesP) =
          rcAdd1 (rcAdd1 R rulesP) nminP := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty, rcAdd1]
        split <;> split <;> omega
      exact hEq ▸ hInv
    have hCall2 : sfCanonΓL1 lkSfRtLiveMod ro "lk_rec_val_finish" [i64, i64, i64, i64, i32] [i64]
        (rt, 0#64, nminP, rulesP, flags, ()) m (fun (r, ()) _ => r = 0#64)
        (fun _ _ _ _ => False) := by
      apply hCore; dsimp only [lkRecValFinishExtSpec]; rw [ite_eq_left rfl]
      exact v2HeapInv_dec hFr hInv0 hm fun _ _ m1 _ _ hInv1 hm1 =>
        v2HeapInv_dec hFr hInv1 hm1 fun _ _ _ _ _ _ _ => rfl
    have hRes := lc_sfCanonΓL1_postMono ro _ _ _ _ _ _ _ _ (fun r m' hPair => by
        rcases r with ⟨r, ⟨⟩⟩; rcases hPair with ⟨⟨H', hle, hInv', hm'⟩, hr0⟩
        subst hr0; exact hQ 0#64 H' m' hle hInv' (fun h => absurd rfl h) hm')
      (lc_sfCanonΓL1_conj ro hCall1 hCall2)
    exact lc_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ X hRes
  · rcases hoOk with rfl | ⟨hRv, hAr, eo, hHo, hRc1⟩
    · exact absurd rfl ho0
    have hCall1 := hBase (rt, o, nminP, rulesP, flags, ()) m (fun (r, ()) m' =>
        ∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
          v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) ∧
          (r ≠ 0#64 → ∃ rv', LkRecursorVal.Realizes H' LkPersistMap.empty rv' r ∧
            rv'.numParams + rv'.numMotives + rv'.numMinors + rv'.numIndices < 2 ^ 64) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') (fun _ _ _ _ => False)
      ⟨H, ext, R, nmin, rulesV, F, Or.inr ⟨rv, hRv, hAr, eo, hHo, hRc1⟩, hInv, hFr, hNm, hRules,
        hm, fun r H' m' hle hInv' hRv' hm' => ⟨H', hle, hInv', hRv', hm'⟩⟩
    rcases rv with ⟨cval, allN, np, ni, nm, oldNmin, oldRl, oldK, oldIu⟩
    rcases hRv with ⟨cvp, ap, npp, nip, nmp, oldMp, oldRp, hc, hcvR, _, _, _, _, _, _⟩
    obtain ⟨o0, R0, ho0Eq, hpay0, hmCells⟩ := lc_twoZoneExt_ctor_cells hInv.1.2.2.2.2.2.1 hm hc
    have hEoPay : eo.pay = .ctor [cvp, ap, npp, nip, nmp, oldMp, oldRp]
        [if oldK then 1 else 0, if oldIu then 1 else 0] := by
      rw [hHo, Option.some.injEq] at ho0Eq; subst ho0Eq; exact hpay0
    let P1 : Mem 64 → Prop :=
      cell64 (o + 48#64) oldMp ⋆ cell64 (o + 56#64) oldRp ⋆
      cell (t := i8) (o + 64#64) (if oldK then 1 else 0 : UInt8).toBitVec ⋆
      cell (t := i8) (o + 65#64) (if oldIu then 1 else 0 : UInt8).toBitVec
    let P2 : Mem 64 → Prop :=
      cell64 (o + 48#64) nminP ⋆ cell64 (o + 56#64) rulesP ⋆
      cell (t := i8) (o + 64#64) ((flags &&& 1#32).setWidth 8) ⋆
      cell (t := i8) (o + 65#64) (((flags >>> 1#32) &&& 1#32).setWidth 8)
    have ha7 : ∀ a b c d e f g : BitVec 64, array64 (o + 8#64) [a, b, c, d, e, f, g] =
        (cell64 (o + 8#64) a ⋆ cell64 (o + 16#64) b ⋆ cell64 (o + 24#64) c ⋆
         cell64 (o + 32#64) d ⋆ cell64 (o + 40#64) e ⋆ cell64 (o + 48#64) f ⋆
         cell64 (o + 56#64) g) := fun a b c d e f g => by
      simp only [array64, sep_emp,
        show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
        show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
        show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
        show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
        show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl,
        show o + 48#64 + 8 = o + 56#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hP1All : (P1 ⋆ (LeanObjHdr.bytesRep.atPtr o o0.hdr ⋆
        cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) ap ⋆ cell64 (o + 24#64) npp ⋆
        cell64 (o + 32#64) nip ⋆ cell64 (o + 40#64) nmp ⋆
        region (o + BitVec.ofNat 64 (8 + 7 * 8 + 2)) (o0.cap - (8 + 7 * 8 + 2)) ⋆ R0)) m := by
      simp only [List.length_cons, List.length_nil] at hmCells
      rw [show BitVec.ofNat 64 (8 + 7 * 8) = 64#64 by decide, ha7, lc_bytes2_eq_cells,
        show o + 64#64 + 1#64 = o + 65#64 by rw [BitVec.add_assoc]; rfl] at hmCells
      dsimp only [P1]; fperm hmCells
    obtain ⟨mP1, mRest, hu, hd, hP1m, hR0m⟩ := sep_iff.mp hP1All
    have hm1 : (P1 ⋆ Eq mRest) m := sep_iff.mpr ⟨mP1, mRest, hu, hd, hP1m, rfl⟩
    have hCall2 : sfCanonΓL1 lkSfRtLiveMod ro "lk_rec_val_finish" [i64, i64, i64, i64, i32] [i64]
        (rt, o, nminP, rulesP, flags, ()) m (fun (r, ()) m' => r = o ∧ (P2 ⋆ Eq mRest) m')
        (fun _ _ _ _ => False) := by
      apply hCore; dsimp only [lkRecValFinishExtSpec]; rw [ite_eq_right ho0]
      exact ⟨_, _, _, _, Eq mRest, by dsimp only [P1] at hm1; fperm hm1,
        fun m' hm' => ⟨rfl, by dsimp only [P2]; fperm hm'⟩⟩
    have hRes := lc_sfCanonΓL1_postMono ro _ _ _ _ _ _ Q _ (fun r m' hPair => by
        rcases r with ⟨r, ⟨⟩⟩
        rcases hPair with ⟨⟨H', hle, hInv', hRv', hm'⟩, ⟨hro, hm2⟩⟩
        subst r
        obtain ⟨rv', hRv', hAr'⟩ := hRv' ho0
        rcases hRv' with ⟨cvp', ap', npp', nip', nmp', minp', rp', hc', hcvR', hallR', hnpR', hniR',
          hnmR', hminR', hrulR'⟩
        obtain ⟨mObj', Robj', hRo', hmObj'⟩ := lc_twoZoneExt_to_coreObjsRo hInv'.1.2.2.2.2.2.1 hm'
        obtain ⟨_, _, _, _, hmCells'⟩ := lc_twoZoneExt_ctor_cells hInv'.1.2.2.2.2.2.1 hm' hc'
        have hcvpEq : cvp' = cvp := by
          obtain ⟨R1', h1⟩ : ∃ R1', (cell64 (o + 8#64) cvp' ⋆ R1') m' := by
            simp only [array64] at hmCells'; exact ⟨_, by fperm hmCells'⟩
          obtain ⟨R2', h2⟩ : ∃ R2', (cell64 (o + 8#64) cvp ⋆ R2') m' := by
            obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hm2
            obtain ⟨RF, hRF⟩ : ∃ RF, (cell64 (o + 8#64) cvp ⋆ RF) mRest := ⟨_, by fperm hR0m⟩
            exact ⟨_, by fperm (sep_iff.mpr ⟨mP2, mRest, hu2, hd2, hP2, hRF⟩ :
              (P2 ⋆ (cell64 (o + 8#64) cvp ⋆ RF)) m')⟩
          exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
        have hrpEq : rp' = rulesP := by
          obtain ⟨R1', h1⟩ : ∃ R1', (cell64 (o + 56#64) rp' ⋆ R1') m' := by
            rw [ha7] at hmCells'; exact ⟨_, by fperm hmCells'⟩
          obtain ⟨R2', h2⟩ : ∃ R2', (cell64 (o + 56#64) rulesP ⋆ R2') m' := by
            dsimp only [P2] at hm2; exact ⟨_, by fperm hm2⟩
          exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
        have hkEq : rv'.k = ((flags &&& 1#32) ≠ 0#32) := by
          obtain ⟨R1', h1⟩ : ∃ R1',
              (cell (t := i8) (o + 64#64) (if rv'.k then 1 else 0 : UInt8).toBitVec ⋆ R1') m' := by
            simp only [List.length_cons, List.length_nil] at hmCells'
            rw [show BitVec.ofNat 64 (8 + 7 * 8) = 64#64 by decide, lc_bytes2_eq_cells] at hmCells'
            exact ⟨_, by fperm hmCells'⟩
          obtain ⟨R2', h2⟩ : ∃ R2',
              (cell (t := i8) (o + 64#64) ((flags &&& 1#32).setWidth 8) ⋆ R2') m' := by
            dsimp only [P2] at hm2; exact ⟨_, by fperm hm2⟩
          have hByteEq : (if rv'.k then 1 else 0 : UInt8).toBitVec = (flags &&& 1#32).setWidth 8 :=
            Option.some.inj ((loadVal_cell (t := i8) (by decide) h1).symm.trans
              (loadVal_cell (t := i8) (by decide) h2))
          cases hk : rv'.k <;> rw [hk] at hByteEq
          · simp only [Bool.false_eq_true, ↓reduceIte] at hByteEq
            have h0 : (flags &&& 1#32) = 0#32 := by
              apply BitVec.eq_of_toNat_eq
              have hn := congrArg BitVec.toNat hByteEq
              simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
                show (1#32 : BitVec 32).toNat = 1 from rfl,
                show (0 : UInt8).toBitVec.toNat = 0 from rfl] at hn ⊢
              have hlt : flags.toNat &&& 1 < 2 :=
                Nat.and_lt_two_pow (n := 1) flags.toNat (by decide)
              rw [Nat.mod_eq_of_lt (by omega)] at hn; exact hn.symm
            simp [h0]
          · simp only [↓reduceIte] at hByteEq
            have hne : (flags &&& 1#32) ≠ 0#32 := fun h0 => by
              rw [h0] at hByteEq; exact absurd hByteEq (by decide)
            simp [hne]
        subst hcvpEq hrpEq
        have hNoO1 := lc_rc1_not_reachable (x := cvp') ho0 hHo hRc1 hInv
          (Or.inl (by rw [hEoPay]; simp [LkObjPayload.children]))
        have hNoO2 := lc_rc1_not_reachable (x := rp') ho0 hHo hRc1 hInv
          (Or.inr (by simp [rcAdd1]))
        let Hno : LkHeapMap := fun q => if q = o then none else H q
        have hLeNo1 : LkHeapLeOn (HeapReach H (fun x => x = cvp')) H Hno := fun q oq hq hoq =>
          ⟨oq, by simp [Hno, hNoO1 q hq, hoq], rfl, rfl, rfl, rfl⟩
        have hLeNo2 : LkHeapLeOn (HeapReach H (fun x => x = rp')) H Hno := fun q oq hq hoq =>
          ⟨oq, by simp [Hno, hNoO2 q hq, hoq], rfl, rfl, rfl, rfl⟩
        have hcvNo : cval.Realizes Hno LkPersistMap.empty cvp' :=
          lc_cval_monoOn hLeNo1.to_lkHeapMonoOn (heapClosed_reach H _) (TwoZoneReach.root rfl) hcvR
        have hRulesNo : LkListRealizes Hno LkPersistMap.empty
            (LkRecursorRule.Realizes Hno LkPersistMap.empty) rulesV rp' :=
          lkListRealizes_monoOn hLeNo2.to_lkHeapMonoOn (heapClosed_reach H _)
            (fun _ _ hS hr => lc_recRule_monoOn hLeNo2.to_lkHeapMonoOn (heapClosed_reach H _) hS hr)
            (TwoZoneReach.root rfl) hRules
        have hSingP1 : ∀ a b, P1 a → P1 b → a = b :=
          lc_isSing_sep (lc_isSing_sep (lc_isSing_sep lc_isSing_cell64 lc_isSing_cell64)
            lc_isSing_cell) lc_isSing_cell
        obtain ⟨mObjNo, RobjNo, hRoNo, hmObjNo⟩ :=
          lc_objsRo_erase_o_in_m' (P1 := P1) (P2 := P2) hInv.1.2.2.2.2.2.1 hHo hm (fun mO hO => by
            unfold LkHeapObj.atPtr at hO; rw [hEoPay] at hO; unfold LkObjPayload.atPtr at hO
            simp only [List.length_cons, List.length_nil] at hO
            rw [show BitVec.ofNat 64 (8 + 7 * 8) = 64#64 by decide, ha7, lc_bytes2_eq_cells,
              show o + 64#64 + 1#64 = o + 65#64 by rw [BitVec.add_assoc]; rfl] at hO
            exact ⟨_, by dsimp only [P1]; fperm hO⟩)
          hSingP1 hm1 hm2
        have hRulesEq : rv'.rules = rulesV :=
          sameMem_list_det hRo' hRoNo hmObj' hmObjNo (fun _ a b ha hb => by
            rcases a with ⟨an1, af1, ar1⟩; rcases b with ⟨an2, af2, ar2⟩
            rcases ha with ⟨p1, p2, p3, hca, ha1, ha2, ha3⟩
            rcases hb with ⟨q1, q2, q3, hcb, hb1, hb2, hb3⟩
            obtain ⟨_, hOsR, _⟩ := sameMem_ctor_eq hRo' hRoNo hmObj' hmObjNo hca hcb
            injection hOsR with x1 xtl1; injection xtl1 with x2 xtl2; injection xtl2 with x3 _
            subst x1 x2 x3
            rw [sameMem_name_det hRo' hRoNo hmObj' hmObjNo ha1 hb1,
              sameMem_nat_det hRo' hRoNo hmObj' hmObjNo ha2 hb2,
              sameMem_expr_det hRo' hRoNo hmObj' hmObjNo ha3 hb3]) hrulR' hRulesNo
        exact hQ o H' m' hle hInv'
          (fun _ => ⟨rv', sameMem_cval_det hRo' hRoNo hmObj' hmObjNo hcvR' hcvNo,
            hRulesEq, hkEq, ⟨cvp', ap', npp', nip', nmp', minp', rp', hc', hcvR', hallR', hnpR',
              hniR', hnmR', hminR', hrulR'⟩, hAr'⟩) hm')
      (lc_sfCanonΓL1_conj ro hCall1 hCall2)
    exact lc_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ X hRes

end

/-! ## 2. Private `sfV2IndCanonPreEnv` Lifting & Callee-Restriction Helpers -/

private theorem lc_l1_to_base {ro : RoState} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) : (sfV2IndL1L2Base ro).Has nm S := by
  intro xs m Q X hs
  have h0 := hHas xs m Q X hs
  have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
      nm as bs xs m Q X (fun _ _ _ _ => False) h0
    have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
  exact Or.inl hBoth

private theorem lc_lift_base_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
  fun xs m Q X hs =>
    sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X (hHas xs m Q X hs)

private theorem lc_lift_l1_to_preBase (ro : RoState) {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has nm S :=
  fun xs m Q X hs =>
    sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (lc_l1_to_base hHas xs m Q X hs)

private theorem lc_preEnv_has_of_split {ro : RoState} {Γbase : Env} (hx : EnvXFree Γbase)
    {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hsp : sfV2IndPreFns = pre ++ f :: post)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro sfBotCodeSpec Γbase pre) f.body xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (sfV2IndPreEnv ro sfBotCodeSpec Γbase).Has f.name S := by
  have hnd31 : (sfV2IndPreFns.map Fn.name).Nodup := by
    have hnd := lkSfV2SimpleInd_names_nodup
    rw [sfV2Ind_split32_eq, List.map_append, List.nodup_append] at hnd; exact hnd.1
  have hnp : f.name ∉ post.map Fn.name := by
    rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd31
    exact (List.nodup_cons.mp hnd31.2.1).1
  unfold sfV2IndPreEnv; rw [hsp]
  exact foldFnEnv_has_of_funcWp_split (f := f) hx hnp hwp hxf

private theorem lc_sfCanonΓL1_has_reachL1_sig (ro : RoState) {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hSig : (sfTcReachL1Fns.map Fn.sig).contains (nm, as, bs) = true)
    (hHas : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S := by
  intro xs m Q X hs
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf (hHas xs m Q X hs)

private theorem lc_sfCanonΓL1_has_expr_eqv_v2 (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" v2ExprEqvSpec := by
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_expr_eqv", [i64, i64, i64, i64], [i32]) = true := by t_kernel_rfl
  have hHeap := lc_sfCanonΓL1_has_reachL1_sig ro hSig
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hExprEqvHeap)
  exact fun xs m Q X hs => hHeap xs m Q X (v2_exprEqv_of_heap hs)

private theorem lc_sfLowerExtraSpecs_nodup (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have h : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec", "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str"
      , "lk_expr_mk_const", "lk_expr_mk_app", "lk_list_cons", "lk_mk_const_str1"
      , "lk_mk_const_str2", "lk_level_mk_succ", "lk_expr_mk_sort", "lk_nat_sub"
      , "lk_expr_instantiate_lparams", "lk_expr_eq_core", "lk_expr_eqv", "lk_hmap_insert"
      , "lk_level_check_with_vis", "lk_level_check_structural", "lk_str_lit_to_ctor"
      , "lk_expr_map_find", "lk_expr_map_insert", "lk_expr_pset_contains_ordered"
      , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar", "lk_lctx_is_let_fvar"
      , "lk_lctx_get_let_value", "lk_lctx_whnf_fvar", "lk_sf_env_is_quot_init"
      , "lk_sf_env_find_local", "lk_env_find_rt", "lk_tc_check_level", "lk_tc_is_nat_succ"
      , "lk_tc_is_delta", "lk_apply_rev_args", "lk_tc_unfold_definition_core"
      , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_cpp0_try_reduce_accel"
      , "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [h]; decide

private theorem lc_sfCanonΓL1_has_expr_eqv_ext (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvExtSpec := by
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_expr_eqv", [i64, i64, i64, i64], [i32]) = true := by t_kernel_rfl
  exact lc_sfCanonΓL1_has_reachL1_sig ro hSig
    (sfMpzBoundLe_lift_asm (fun xs m Q X hs =>
      Or.inl (Or.inl (Or.inr
        (Env.Sat.has_of_noExit_false
          (e := { name := "lk_expr_eqv", as := [i64, i64, i64, i64], rs := [i32],
                  spec := lkExprEqvExtSpec })
          (Env.Sat.ofTable_self (lc_sfLowerExtraSpecs_nodup sfBotCodeSpec))
          (by
            dsimp only [sfLowerExtraSpecs]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
          rfl xs m Q X hs)))))

private theorem lc_sfCanonΓL1_has_list_cons_gen {α : Type}
    (ElemReal : LkHeapMap → BitVec 64 → α → Prop)
    (hMono : ∀ {H H' : LkHeapMap} {p : BitVec 64} {a : α},
      H ⊆_heap H' → ElemReal H p a → ElemReal H' p a)
    (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" (v2ListConsSpec ElemReal) := by
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_list_cons", [i64, i64, i64], [i64]) = true := by t_kernel_rfl
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" lkListConsExtSpec :=
    lc_sfCanonΓL1_has_reachL1_sig ro hSig
      (sfMpzBoundLe_lift_asm (fun xs m Q X hs =>
        Or.inl (Or.inl (Or.inr
          (Env.Sat.has_of_noExit_false
            (e := { name := "lk_list_cons", as := [i64, i64, i64], rs := [i64],
                    spec := lkListConsExtSpec })
            (Env.Sat.ofTable_self (lc_sfLowerExtraSpecs_nodup sfBotCodeSpec))
            (by
              dsimp only [sfLowerExtraSpecs]
              repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
            rfl xs m Q X hs)))))
  exact fun xs m Q X hs => hExt xs m Q X (v2_listCons_of_ext (ElemReal := ElemReal)
    (fun hle h => hMono hle h) hs)

private theorem lc_hasOccSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free", "lk_obj_tag",
        "lk_ctor_get", "lk_name_eq"] : List Sym),
      ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndHasOccSpec Γ1 xs m Q X → v2IndHasOccSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free",
      "lk_obj_tag", "lk_ctor_get", "lk_name_eq"] : List Sym) →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have cG1 : ∀ {fn as r xs m K}, fn ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free",
      "lk_obj_tag", "lk_ctor_get", "lk_name_eq"] : List Sym) →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hLp : ∀ {pool indN stk Q1 Q2 k sp m}, (∀ r m', Q1 r m' → Q2 r m') →
      v2IndHasOccLoop Γ1 pool indN stk Q1 k sp m →
      v2IndHasOccLoop Γ2 pool indN stk Q2 k sp m := by
    intro pool indN stk Q1 Q2 k
    induction k with
    | zero => intro sp m hQ ⟨h1, h2⟩; exact ⟨h1, hQ _ _ h2⟩
    | succ n ih =>
      intro sp m hQ h; dsimp only [v2IndHasOccLoop] at h ⊢
      by_cases hu : (0#64 : BitVec 64).ult sp = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun cur m0 h0 => ?_
        by_cases hc0 : cur = 0#64
        · rw [ite_eq_left hc0] at h0 ⊢; exact ih hQ h0
        · rw [ite_eq_right hc0] at h0 ⊢
          refine v2Call1_mono (cG1 (by decide) h0) fun sc m1 h1 => ?_
          by_cases hsc : sc ≠ 0#32
          · rw [ite_eq_left hsc] at h1 ⊢; exact ih hQ h1
          · rw [ite_eq_right hsc] at h1 ⊢
            refine v2Call1_mono (cG1 (by decide) h1) fun tag m2 h2 => ?_
            by_cases h4 : tag = 4#32
            · rw [ite_eq_left h4] at h2 ⊢
              refine v2Call1_mono (cG1 (by decide) h2) fun cn m3 h3 =>
                v2Call1_mono (cG1 (by decide) h3) fun eq m4 h4' => ?_
              by_cases heq : eq ≠ 0#32
              · rw [ite_eq_left heq] at h4' ⊢; exact hQ _ _ h4'
              · rw [ite_eq_right heq] at h4' ⊢; exact ih hQ h4'
            · rw [ite_eq_right h4] at h2 ⊢
              by_cases h5 : tag = 5#32
              · rw [ite_eq_left h5] at h2 ⊢
                by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
                · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                · rw [ite_eq_right ho] at h2 ⊢
                  exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                    v2Wr64_mono h3 fun _ h4' =>
                      v2Call1_mono (cG1 (by decide) h4') fun _ _ h5' =>
                        v2Wr64_mono h5' fun _ h6 => ih hQ h6
              · rw [ite_eq_right h5] at h2 ⊢
                by_cases h67 : tag = 6#32 ∨ tag = 7#32
                · rw [ite_eq_left h67] at h2 ⊢
                  by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
                  · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                  · rw [ite_eq_right ho] at h2 ⊢
                    exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                      v2Wr64_mono h3 fun _ h4' =>
                        v2Call1_mono (cG1 (by decide) h4') fun _ _ h5' =>
                          v2Wr64_mono h5' fun _ h6 => ih hQ h6
                · rw [ite_eq_right h67] at h2 ⊢
                  by_cases h8 : tag = 8#32
                  · rw [ite_eq_left h8] at h2 ⊢
                    by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = true
                    · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                    · rw [ite_eq_right ho] at h2 ⊢
                      exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                        v2Wr64_mono h3 fun _ h4' =>
                          v2Call1_mono (cG1 (by decide) h4') fun _ _ h5' =>
                            v2Wr64_mono h5' fun _ h6 =>
                              v2Call1_mono (cG1 (by decide) h6) fun _ _ h7 =>
                                v2Wr64_mono h7 fun _ h8' => ih hQ h8'
                  · rw [ite_eq_right h8] at h2 ⊢
                    by_cases h10 : tag = 10#32
                    · rw [ite_eq_left h10] at h2 ⊢
                      by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true
                      · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                      · rw [ite_eq_right ho] at h2 ⊢
                        exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                          v2Wr64_mono h3 fun _ h4' => ih hQ h4'
                    · rw [ite_eq_right h10] at h2 ⊢
                      by_cases h11 : tag = 11#32
                      · rw [ite_eq_left h11] at h2 ⊢
                        by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true
                        · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                        · rw [ite_eq_right ho] at h2 ⊢
                          exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                            v2Wr64_mono h3 fun _ h4' => ih hQ h4'
                      · rw [ite_eq_right h11] at h2 ⊢; exact ih hQ h2
      · rw [ite_eq_right hu] at h ⊢; exact hQ _ _ h
  rintro ⟨rt, pool, indN, e, ⟨⟩⟩ m Q _ h; dsimp only [v2IndHasOccSpec] at h ⊢
  by_cases he : e = 0#64
  · rw [ite_eq_left he] at h ⊢; exact h
  · rw [ite_eq_right he] at h ⊢
    refine v2Call1_mono (cG1 (by decide) h) fun sc m1 h1 => ?_
    by_cases hsc : sc ≠ 0#32
    · rw [ite_eq_left hsc] at h1 ⊢; exact h1
    · rw [ite_eq_right hsc] at h1 ⊢
      refine v2Call1_mono (cG1 (by decide) h1) fun raw m2 h2 => ?_
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact h2
      · rw [ite_eq_right hr] at h2 ⊢
        refine v2Wr64_mono h2 fun m3 ⟨k, hk⟩ => ⟨k, hLp (fun res m4 h4 => cG (by decide) h4) hk⟩

private theorem lc_isValidAppSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_eqv",
        "lk_v2_ind_has_occ"] : List Sym),
      ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndIsValidAppSpec Γ1 xs m Q X → v2IndIsValidAppSpec Γ2 xs m Q X := by
  have cG1 : ∀ {fn as r xs m K}, fn ∈ (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get",
      "lk_expr_eqv", "lk_v2_ind_has_occ"] : List Sym) →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hUnw : ∀ {st onD1 onD2 onF k cur cnt m}, (∀ c n m', onD1 c n m' → onD2 c n m') →
      v2IndValidAppUnwind Γ1 st onD1 onF k cur cnt m →
      v2IndValidAppUnwind Γ2 st onD2 onF k cur cnt m := by
    intro st onD1 onD2 onF k; induction k with
    | zero =>
      intro cur cnt m hD h; dsimp only [v2IndValidAppUnwind] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        exact v2Call1_mono (cG1 (by decide) h1) fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ _ _ hd⟩
    | succ n ih =>
      intro cur cnt m hD h; dsimp only [v2IndValidAppUnwind] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (cG1 (by decide) h1) fun tag m2 h2 => ?_
        by_cases ht : tag ≠ 5#32
        · rw [ite_eq_left ht] at h2 ⊢; exact hD _ _ _ h2
        · rw [ite_eq_right ht] at h2 ⊢
          by_cases hge : ¬ (cnt.ult 32#64 = true)
          · rw [ite_eq_left hge] at h2 ⊢; exact h2
          · rw [ite_eq_right hge] at h2 ⊢
            exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
              v2Wr64_mono h3 fun _ h4 =>
                v2Call1_mono (cG1 (by decide) h4) fun _ _ h5 => ih hD h5
  have hPar : ∀ {st onD1 onD2 onR k i m}, (∀ i' m', onD1 i' m' → onD2 i' m') →
      v2IndValidAppParams Γ1 st onD1 onR k i m →
      v2IndValidAppParams Γ2 st onD2 onR k i m := by
    intro st onD1 onD2 onR k; induction k with
    | zero =>
      intro i m hD h; dsimp only [v2IndValidAppParams] at h ⊢
      exact v2Rd64_mono h fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ _ hd⟩
    | succ n ih =>
      intro i m hD h; dsimp only [v2IndValidAppParams] at h ⊢
      refine v2Rd64_mono h fun np m1 h1 => ?_
      by_cases hu : i.ult np = true
      · rw [ite_eq_left hu] at h1 ⊢
        refine v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
          v2Rd64_mono h3 fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
            v2Call1_mono (cG1 (by decide) h5) fun heq m2 h6 => ?_
        by_cases h2' : heq = 2#32
        · rw [ite_eq_left h2'] at h6 ⊢; exact h6
        · rw [ite_eq_right h2'] at h6 ⊢
          by_cases h0' : heq = 0#32
          · rw [ite_eq_left h0'] at h6 ⊢; exact h6
          · rw [ite_eq_right h0'] at h6 ⊢; exact ih hD h6
      · rw [ite_eq_right hu] at h1 ⊢; exact hD _ _ h1
  have hIdxs : ∀ {st cnt out Q k i m},
      v2IndValidAppIdxs Γ1 st cnt out Q k i m →
      v2IndValidAppIdxs Γ2 st cnt out Q k i m := by
    intro st cnt out Q k; induction k with
    | zero => intro i m h; exact h
    | succ n ih =>
      intro i m h; dsimp only [v2IndValidAppIdxs] at h ⊢
      by_cases hu : i.ult cnt = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
          v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
            v2Call1_mono (cG1 (by decide) h4) fun ho m1 h5 => ?_
        by_cases h2' : ho = 2#32
        · rw [ite_eq_left h2'] at h5 ⊢; exact h5
        · rw [ite_eq_right h2'] at h5 ⊢
          by_cases h0' : ho ≠ 0#32
          · rw [ite_eq_left h0'] at h5 ⊢; exact h5
          · rw [ite_eq_right h0'] at h5 ⊢
            by_cases hout : out = 0#64
            · rw [ite_eq_left hout] at h5 ⊢; exact ih h5
            · rw [ite_eq_right hout] at h5 ⊢
              exact v2Rd64_mono h5 fun _ _ h6 => v2Rd64_mono h6 fun _ _ h7 =>
                v2Wr64_mono h7 fun _ h8 => ih h8
      · rw [ite_eq_right hu] at h ⊢; exact h
  rintro ⟨st, t, out, ⟨⟩⟩ m Q _ h; dsimp only [v2IndIsValidAppSpec] at h ⊢
  refine v2Rd64_mono h fun np0 _ h0 => v2Rd64_mono h0 fun ni0 _ ⟨k1, hk1⟩ => ⟨k1, ?_⟩
  refine hUnw (fun cur cnt m1 h1 => ?_) hk1
  by_cases hc : cnt ≠ np0 + ni0
  · rw [ite_eq_left hc] at h1 ⊢; exact h1
  · rw [ite_eq_right hc] at h1 ⊢
    rcases h1 with ⟨k2, hk2⟩; refine ⟨k2, ?_⟩
    -- `v2IndValidAppRev` does not call any Γ function, only memory reads/writes!
    have hRev : ∀ {k lo hi m2} {K1 K2 : Mem 64 → Prop}, (∀ m', K1 m' → K2 m') →
        v2IndValidAppRev st K1 k lo hi m2 → v2IndValidAppRev st K2 k lo hi m2 := by
      intro k; induction k with
      | zero => intro lo hi m2 K1 K2 hK ⟨h1, h2⟩; exact ⟨h1, hK _ h2⟩
      | succ n ih =>
        intro lo hi m2 K1 K2 hK h; dsimp only [v2IndValidAppRev] at h ⊢
        by_cases hu : (lo + 1#64).ult hi = true
        · rw [ite_eq_left hu] at h ⊢
          exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
            v2Wr64_mono h2 fun _ h3 => v2Wr64_mono h3 fun _ h4 => ih hK h4
        · rw [ite_eq_right hu] at h ⊢; exact hK _ h
    refine hRev (fun m2 h2 =>
      v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
        v2Call1_mono (cG1 (by decide) h5) fun heq m3 h6 => ?_) hk2
    by_cases h2' : heq = 2#32
    · rw [ite_eq_left h2'] at h6 ⊢; exact h6
    · rw [ite_eq_right h2'] at h6 ⊢
      by_cases h0' : heq = 0#32
      · rw [ite_eq_left h0'] at h6 ⊢; exact h6
      · rw [ite_eq_right h0'] at h6 ⊢
        rcases h6 with ⟨k3, hk3⟩
        exact ⟨k3, hPar (fun _ _ ⟨k4, hk4⟩ => ⟨k4, hIdxs hk4⟩) hk3⟩

private theorem lc_addConstSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ as bs xs m P E,
      Γ1 "lk_env_add_const" as bs xs m P E → Γ2 "lk_env_add_const" as bs xs m P E) :
    ∀ xs m Q X, v2IndAddConstSpec Γ1 xs m Q X → v2IndAddConstSpec Γ2 xs m Q X := by
  rintro ⟨st, ci, nm, ⟨⟩⟩ m Q _ h; dsimp only [v2IndAddConstSpec] at h ⊢
  refine v2Rd64_mono h fun na _ h0 => ?_
  by_cases hu : ¬ (na.ult 68#64 = true)
  · rw [ite_eq_left hu] at h0 ⊢; exact h0
  · rw [ite_eq_right hu] at h0 ⊢
    exact v2Rd64_mono h0 fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
      let ⟨P, hP, hK⟩ := h3; ⟨P, hAg _ _ _ _ _ _ hP, hK⟩

private def indDeclIndCallees : List Sym :=
  ["lk_inc", "lk_dec", "lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_ctor_decl_name",
   "lk_ctor_decl_type", "lk_list_nil", "lk_list_cons", "lk_box", "lk_cval_mk",
   "lk_induct_val_mk", "lk_induct_val_finish", "lk_cinfo_mk_induct",
   "lk_ctor_val_mk", "lk_ctor_val_set_unsafe", "lk_cinfo_mk_ctor", "lk_v2_ind_add_const"]

private theorem lc_v2Call0_mono {Γ : Env} {fn : Sym} {as : List Ty} {xs : Tup Val as}
    {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Call0 Γ fn as xs K1 m) (hk : ∀ m', K1 m' → K2 m') :
    v2Call0 Γ fn as xs K2 m :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun r m' hp => hk m' (h2 r m' hp)⟩

private theorem lc_declIndCtorsSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ indDeclIndCallees, ∀ as bs xs m P E,
      Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndDeclareIndCtorsSpec Γ1 xs m Q X →
      v2IndDeclareIndCtorsSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ indDeclIndCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have cG1 : ∀ {fn as r xs m K}, fn ∈ indDeclIndCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have cG0 : ∀ {fn as xs m K}, fn ∈ indDeclIndCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hAr : ∀ {onD1 onD2 k t ar m}, (∀ ar' m', onD1 ar' m' → onD2 ar' m') →
      v2IndCtorArityLoop Γ1 onD1 k t ar m →
      v2IndCtorArityLoop Γ2 onD2 k t ar m := by
    intro onD1 onD2 k; induction k with
    | zero =>
      intro t ar m hD h; dsimp only [v2IndCtorArityLoop] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc _ h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        exact v2Call1_mono (cG1 (by decide) h1) fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ _ hd⟩
    | succ n ih =>
      intro t ar m hD h; dsimp only [v2IndCtorArityLoop] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc _ h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (cG1 (by decide) h1) fun tag _ h2 => ?_
        by_cases ht : tag ≠ 7#32
        · rw [ite_eq_left ht] at h2 ⊢; exact hD _ _ h2
        · rw [ite_eq_right ht] at h2 ⊢
          exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 => ih hD h3
  have hOne : ∀ {st rt cs cidx cn ct ar Q onD1 onD2 m}, (∀ tl m', onD1 tl m' → onD2 tl m') →
      v2IndDeclOneCtor Γ1 st rt cs cidx cn ct ar Q onD1 m →
      v2IndDeclOneCtor Γ2 st rt cs cidx cn ct ar Q onD2 m := by
    intro st rt cs cidx cn ct ar Q onD1 onD2 m hD h; dsimp only [v2IndDeclOneCtor] at h ⊢
    refine v2Rd64_mono h fun np m6 h6 => ?_
    by_cases hlt : ar.ult np = true
    · rw [ite_eq_left hlt] at h6 ⊢; exact h6
    · rw [ite_eq_right hlt] at h6 ⊢
      refine lc_v2Call0_mono (cG0 (by decide) h6) fun _ h7 =>
        v2Rd64_mono h7 fun _ _ h8 => lc_v2Call0_mono (cG0 (by decide) h8) fun _ h9 =>
          lc_v2Call0_mono (cG0 (by decide) h9) fun _ h10 =>
            v2Rd64_mono h10 fun _ _ h11 => v2Call1_mono (cG1 (by decide) h11) fun cv _ h12 => ?_
      by_cases hcv : cv = 0#64
      · rw [ite_eq_left hcv] at h12 ⊢; exact h12
      · rw [ite_eq_right hcv] at h12 ⊢
        refine v2Rd64_mono h12 fun _ _ h13 => lc_v2Call0_mono (cG0 (by decide) h13) fun _ h14 =>
          v2Rd64_mono h14 fun _ _ h15 => v2Call1_mono (cG1 (by decide) h15) fun _ _ h16 =>
            v2Rd64_mono h16 fun _ _ h17 => v2Call1_mono (cG1 (by decide) h17) fun _ _ h18 =>
              v2Rd64_mono h18 fun _ _ h19 => v2Call1_mono (cG1 (by decide) h19) fun _ _ h20 =>
                v2Call1_mono (cG1 (by decide) h20) fun _ _ h21 =>
                  v2Call1_mono (cG1 (by decide) h21) fun cv1 _ h22 => ?_
        by_cases hcv1 : cv1 = 0#64
        · rw [ite_eq_left hcv1] at h22 ⊢; exact h22
        · rw [ite_eq_right hcv1] at h22 ⊢
          refine v2Call1_mono (cG1 (by decide) h22) fun cci _ h23 => ?_
          by_cases hci : cci = 0#64
          · rw [ite_eq_left hci] at h23 ⊢; exact h23
          · rw [ite_eq_right hci] at h23 ⊢
            refine v2Call1_mono (cG1 (by decide) h23) fun rc _ h24 =>
              v2Call_mono (cG (by decide) h24) fun _ _ h25 => ?_
            by_cases ha : rc ≠ 0#32
            · rw [ite_eq_left ha] at h25 ⊢; exact h25
            · rw [ite_eq_right ha] at h25 ⊢
              exact v2Call1_mono (cG1 (by decide) h25) hD
  have hCtors : ∀ {st rt Q k cs cidx m},
      v2IndDeclareCtorsLoop Γ1 st rt Q k cs cidx m →
      v2IndDeclareCtorsLoop Γ2 st rt Q k cs cidx m := by
    intro st rt Q k; induction k with
    | zero =>
      intro cs cidx m h; dsimp only [v2IndDeclareCtorsLoop] at h ⊢
      exact v2Call1_mono (cG1 (by decide) h) fun _ _ ⟨hn, hd⟩ => ⟨hn, hd⟩
    | succ n ih =>
      intro cs cidx m h; dsimp only [v2IndDeclareCtorsLoop] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc _ h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (cG1 (by decide) h1) fun _ _ h2 =>
          v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
            v2Call1_mono (cG1 (by decide) h3) fun _ _ ⟨ka, h4⟩ => ⟨ka, ?_⟩
        exact hAr (fun _ _ h5 => hOne (fun _ _ h6 => ih h6) h5) h4
  have hTail : ∀ {st rt all Q cnList m},
      v2IndDeclIndTail Γ1 st rt all Q cnList m → v2IndDeclIndTail Γ2 st rt all Q cnList m := by
    intro st rt all Q cnList m h; dsimp only [v2IndDeclIndTail] at h ⊢
    refine v2Rd64_mono h fun _ _ h1 => lc_v2Call0_mono (cG0 (by decide) h1) fun _ h2 =>
      v2Rd64_mono h2 fun _ _ h3 => lc_v2Call0_mono (cG0 (by decide) h3) fun _ h4 =>
        v2Rd64_mono h4 fun _ _ h5 => lc_v2Call0_mono (cG0 (by decide) h5) fun _ h6 =>
          v2Rd64_mono h6 fun _ _ h7 => v2Rd64_mono h7 fun _ _ h8 =>
            v2Rd64_mono h8 fun _ _ h9 => v2Call1_mono (cG1 (by decide) h9) fun cv _ h10 => ?_
    by_cases hcv : cv = 0#64
    · rw [ite_eq_left hcv] at h10 ⊢
      exact v2Call_mono (cG (by decide) h10) fun _ _ h11 => cG (by decide) h11
    · rw [ite_eq_right hcv] at h10 ⊢
      refine v2Rd32_mono h10 fun _ _ h11 => v2Rd32_mono h11 fun _ _ h12 =>
        v2Rd32_mono h12 fun _ _ h13 => v2Rd32_mono h13 fun _ _ h14 =>
          v2Rd32_mono h14 fun _ _ h15 => v2Rd32_mono h15 fun _ _ h16 =>
            v2Rd64_mono h16 fun _ _ h17 => v2Call1_mono (cG1 (by decide) h17) fun _ _ h18 =>
              v2Rd64_mono h18 fun _ _ h19 => v2Call1_mono (cG1 (by decide) h19) fun _ _ h20 =>
                v2Call1_mono (cG1 (by decide) h20) fun _ _ h21 =>
                  v2Call1_mono (cG1 (by decide) h21) fun _ _ h22 =>
                    v2Call1_mono (cG1 (by decide) h22) fun iv _ h23 => ?_
      by_cases hiv : iv = 0#64
      · rw [ite_eq_left hiv] at h23 ⊢; exact h23
      · rw [ite_eq_right hiv] at h23 ⊢
        refine v2Call1_mono (cG1 (by decide) h23) fun ci _ h24 => ?_
        by_cases hci : ci = 0#64
        · rw [ite_eq_left hci] at h24 ⊢; exact h24
        · rw [ite_eq_right hci] at h24 ⊢
          refine v2Rd64_mono h24 fun _ _ h25 =>
            v2Call1_mono (cG1 (by decide) h25) fun arc _ h26 =>
              v2Call_mono (cG (by decide) h26) fun _ _ h27 => ?_
          by_cases ha : arc ≠ 0#32
          · rw [ite_eq_left ha] at h27 ⊢; exact h27
          · rw [ite_eq_right ha] at h27 ⊢
            exact v2Rd64_mono h27 fun _ _ ⟨kc, h28⟩ => ⟨kc, hCtors h28⟩
  have hBuild : ∀ {st rt all onD1 onD2 onO k idx lst m},
      (∀ l m', onD1 l m' → onD2 l m') →
      v2IndBuildCnListLoop Γ1 st rt all onD1 onO k idx lst m →
      v2IndBuildCnListLoop Γ2 st rt all onD2 onO k idx lst m := by
    intro st rt all onD1 onD2 onO k; induction k with
    | zero => intro idx lst m hD ⟨h1, h2⟩; exact ⟨h1, hD _ _ h2⟩
    | succ n ih =>
      intro idx lst m hD h; dsimp only [v2IndBuildCnListLoop] at h ⊢
      by_cases hu : (0#64 : BitVec 64).ult idx = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun _ _ h1 => lc_v2Call0_mono (cG0 (by decide) h1) fun _ h2 =>
          v2Call1_mono (cG1 (by decide) h2) fun nl _ h3 => ?_
        by_cases hnl : nl = 0#64
        · rw [ite_eq_left hnl] at h3 ⊢; exact cG (by decide) h3
        · rw [ite_eq_right hnl] at h3 ⊢; exact ih hD h3
      · rw [ite_eq_right hu] at h ⊢; exact hD _ _ h
  rintro ⟨st, ⟨⟩⟩ m Q _ h; dsimp only [v2IndDeclareIndCtorsSpec] at h ⊢
  refine v2Rd64_mono h fun rt _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
    lc_v2Call0_mono (cG0 (by decide) h2) fun _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
      v2Call1_mono (cG1 (by decide) h4) fun _ _ h5 =>
        v2Call1_mono (cG1 (by decide) h5) fun all _ h6 => ?_
  by_cases ha : all = 0#64
  · rw [ite_eq_left ha] at h6 ⊢; exact h6
  · rw [ite_eq_right ha] at h6 ⊢
    exact v2Call1_mono (cG1 (by decide) h6) fun _ _ h7 =>
      v2Rd64_mono h7 fun _ _ ⟨kb, h8⟩ => ⟨kb, hBuild (fun _ _ => hTail) h8⟩

/-! ## 3. Compiled `13/13` `V2IndObsPosHelperCallees` & `21/22` `V2IndObsStage4Callees` -/

public section

/-- **Complete `13/13` Compiled `V2IndObsPosHelperCallees` Discharge
(`v2Obs_posHelperCallees_of_canon`, `0` Extern Hyps!):**
discharges ALL `13` obligations of `V2IndObsPosHelperCallees (sfV2IndCanonPreEnv ...)` directly
from real compiled `sfCanonΓL1 lkSfRtLiveMod ro`, `sfMpzBoundLeCompiledEnv`, and `sfV2IndPreFns`
(`lk_v2_ind_has_occ` BOTH specs + `lk_v2_ind_is_valid_app` BOTH specs)! -/
theorem v2Obs_posHelperCallees_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    V2IndObsPosHelperCallees (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hGet := sfCanonΓL1_has_v2_getters ro hnd
  have hx0 : EnvXFree (sfV2IndL1L2Base ro) := sfV2IndL1L2Base_xFree ro
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => lc_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 (lc_lift_l1_to_preBase ro h)
  -- `lk_v2_ind_has_occ` safe (`lkV2IndHasOccSpec`) & sound (`v2IndHasOccSpec`):
  let pOcc := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n]
  let sufOcc := [lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
    lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
    lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpOcc : sfV2IndPreFns = pOcc ++ lk_v2_ind_has_occ :: sufOcc := rfl
  let pVal := pOcc ++ [lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer,
    lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for]
  let sufVal := [lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpVal : sfV2IndPreFns = pVal ++ lk_v2_ind_is_valid_app :: sufVal := by
    dsimp only [sfV2IndPreFns, pVal, pOcc, sufVal, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hOccSafe : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    (v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
      hSemA).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOccSound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_has_occ"
      (v2IndHasOccSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    have hPre : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_has_occ"
        (v2IndHasOccSpec (foldFnEnv ro sfBotCodeSpec Γ2 pOcc)) :=
      lc_preEnv_has_of_split hx2 hSpOcc (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_has_occ_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    have hAg : ∀ g ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free", "lk_obj_tag",
        "lk_ctor_get", "lk_name_eq"] : List Sym),
        ∀ as bs xs m P E,
          sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
          foldFnEnv ro sfBotCodeSpec Γ2 pOcc g as bs xs m P E := by
      intro g hg as bs xs m P E h
      have hnin : g ∉ (lk_v2_ind_has_occ :: sufOcc).map Fn.name := by
        have hNames : (lk_v2_ind_has_occ :: sufOcc).map Fn.name =
            ["lk_v2_ind_has_occ", "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
             "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq", "lk_v2_ind_mk_local_for",
             "lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
             "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type",
             "lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
             "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hNames]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpOcc, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    exact fun xs m Q X hs => hPre xs m Q X (lc_hasOccSpec_restrict hAg xs m Q X hs)
  have hValSafe : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := by
    have hL1InPVal : ∀ {g as bs} {S : Spec as bs},
        (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
        (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_eqv"] : List Sym).contains g =
          true →
        (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pVal).Has g S := by
      intro g as bs S hG hIn xs m Q X hs
      have hnin : g ∉ pVal.map Fn.name := by
        have hN : pVal.map Fn.name =
            ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc",
             "lk_sf_v2_free_tc", "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str",
             "lk_v2_ind_mk_short_name", "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams",
             "lk_v2_ind_check_no_mvar_fvar", "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
             "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
             "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq", "lk_v2_ind_mk_local_for"] := rfl
        rw [hN]
        have hm := List.contains_iff_mem.mp hIn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide
      rw [foldFnEnv_eq_of_not_mem hnin]
      exact hx0 _ _ _ _ _ _ _ _ (lc_l1_to_base hG xs m Q X hs)
    have hOccInPVal : (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pVal).Has
        "lk_v2_ind_has_occ" lkV2IndHasOccSpec := by
      intro xs m Q X hs
      have h1 : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
          "lk_v2_ind_has_occ" lkV2IndHasOccSpec := by
        refine lc_preEnv_has_of_split hx0 hSpOcc (fun xs' m' Q' hs' =>
          UnivV2SimpleIndSafeBase.lk_v2_ind_has_occ_wp _
            (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
                exact hx0 _ _ _ _ _ _ _ _ (lc_l1_to_base hGet.1 a b c d e))
            (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
                exact hx0 _ _ _ _ _ _ _ _
                  (lc_l1_to_base (sfCanonΓL1_has_mheap_malloc ro hnd) a b c d e))
            (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
                exact hx0 _ _ _ _ _ _ _ _
                  (lc_l1_to_base (sfCanonΓL1_has_mheap_free ro hnd) a b c d e))
            (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
                exact hx0 _ _ _ _ _ _ _ _
                  (lc_l1_to_base (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) a b c d e))
            (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
                exact hx0 _ _ _ _ _ _ _ _
                  (lc_l1_to_base (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) a b c d e))
            (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
                exact hx0 _ _ _ _ _ _ _ _ (lc_l1_to_base
                  (lc_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl)
                    (sfMpzBoundLe_lift_asm
                      (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hRtCore.nameEq_has))
                  a b c d e))
            xs' m' Q' _ hs') (fun _ _ _ _ _ h => h)
      have h2 := h1 xs m Q X hs
      unfold sfV2IndPreEnv at h2
      rw [hSpVal, foldFnEnv_append _ _ hx0, foldFnEnv_eq_of_not_mem (by
        have hN : (lk_v2_ind_is_valid_app :: sufVal).map Fn.name =
            ["lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
             "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type",
             "lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
             "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hN]; decide)] at h2
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X h2
    refine lc_lift_base_to_canon deps api hL2Sub ro hL1Le hB128
      (lc_preEnv_has_of_split hx0 hSpVal (fun xs m Q hs =>
        UnivV2SimpleIndSafePos.lk_v2_ind_is_valid_app_wp _
          (hL1InPVal hGet.1 (by decide))
          (hL1InPVal (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (by decide))
          (hL1InPVal (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (by decide))
          (hL1InPVal (lc_sfCanonΓL1_has_expr_eqv_v2 ro) (by decide))
          hOccInPVal xs m Q hs) (fun _ _ _ _ _ h => h))
  have hValSound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_is_valid_app"
      (v2IndIsValidAppSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    have hPre : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_valid_app"
        (v2IndIsValidAppSpec (foldFnEnv ro sfBotCodeSpec Γ2 pVal)) :=
      lc_preEnv_has_of_split hx2 hSpVal (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_is_valid_app_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    have hAg : ∀ g ∈ (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_eqv",
        "lk_v2_ind_has_occ"] : List Sym),
        ∀ as bs xs m P E,
          sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
          foldFnEnv ro sfBotCodeSpec Γ2 pVal g as bs xs m P E := by
      intro g hg as bs xs m P E h
      have hnin : g ∉ (lk_v2_ind_is_valid_app :: sufVal).map Fn.name := by
        have hN : (lk_v2_ind_is_valid_app :: sufVal).map Fn.name =
            ["lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
             "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type",
             "lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
             "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hN]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpVal, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    exact fun xs m Q X hs => hPre xs m Q X (lc_isValidAppSpec_restrict hAg xs m Q X hs)
  exact ⟨sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM,
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA,
    hOccSound, hOccSafe, hValSound, hValSafe,
    liftL1 hGet.1,
    liftL1 (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd),
    liftL1 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd),
    liftL1 (sfCanonΓL1_has_name_eq_ro ro hnd),
    liftL1 (lc_sfCanonΓL1_has_expr_eqv_ext ro),
    liftL1 (sfCanonΓL1_has_mheap_malloc ro hnd),
    liftL1 (sfCanonΓL1_has_mheap_free ro hnd)⟩

/-- **Compiled `21/22` `V2IndObsStage4Callees` Discharge (`v2Obs_stage4Callees_of_addAl`):**
discharges ALL `21` L1 + `sfV2IndPreFns` obligations of `V2IndObsStage4Callees` (including
compiled `lk_v2_ind_declare_ind_ctors`, `lk_v2_ind_add_const`, `v2ObsInductValFinishSpec`,
and `v2ObsCtorValSetUnsafeSpec`!) directly from real compiled C0 WPs on `sfV2IndCanonPreEnv`,
leaving ONLY table-aligned `lk_env_add_const`! -/
theorem v2Obs_stage4Callees_of_addAl
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hAddAl : ∀ {envRaw ciPtr H ext R ci envData lkenvC F m},
      rt ≠ 0#64 → sfSafeEnvInv (H, ext) envRaw envData → v2EnvRecArityOk (H, ext) envData →
      (∀ rv, ci = .recInfo rv →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) →
      LiveCInfoIn H ciPtr ci → HeapReach H (rcSupp R) ciPtr →
      v2HeapInv H (bagAdd envData.bag R) →
      v2EnvExtSplit ext envRaw envData F →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m →
      V2IndObsEnvTableAligned m envData lkenvC →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_env_add_const" [i64, i64, i64, i64] i32 (rt, pool, envRaw, ciPtr, ())
        (fun arc m' => ∃ H' ext' envData',
          H ⊆_heap H' ∧
          (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
          (∀ q c, ext' q = some c →
            (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
            ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) ∧
          sfSafeEnvInv (H', ext') envRaw envData' ∧ v2EnvRecArityOk (H', ext') envData' ∧
          v2HeapInv H' (bagAdd envData'.bag R) ∧
          LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' ∧
          (arc = 0#32 → V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci))) m) :
    V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hGet := sfCanonΓL1_has_v2_getters ro hnd
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => lc_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 (lc_lift_l1_to_preBase ro h)
  -- `lk_v2_ind_add_const` (`v2IndAddConstSpec`):
  let pAddC := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ [lk_v2_ind_destroy]
  let sufAddC := [lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors,
    lk_v2_ind_declare_ind_ctors] ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpAddC : sfV2IndPreFns = pAddC ++ lk_v2_ind_add_const :: sufAddC := by
    dsimp only [sfV2IndPreFns, pAddC, sufAddC, lkSfV2IndCheckSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hAddCSound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_add_const"
      (v2IndAddConstSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    have hPre : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_add_const"
        (v2IndAddConstSpec (foldFnEnv ro sfBotCodeSpec Γ2 pAddC)) :=
      lc_preEnv_has_of_split hx2 hSpAddC (fun xs m Q hs =>
        UnivV2SimpleIndSoundChecks.lk_v2_ind_add_const_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    have hAg : ∀ as bs xs m P E,
        sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_env_add_const" as bs xs m P E →
        foldFnEnv ro sfBotCodeSpec Γ2 pAddC "lk_env_add_const" as bs xs m P E := by
      intro as bs xs m P E h
      have hnin : ("lk_env_add_const" : Sym) ∉ (lk_v2_ind_add_const :: sufAddC).map Fn.name := by
        have hN : (lk_v2_ind_add_const :: sufAddC).map Fn.name =
            ["lk_v2_ind_add_const", "lk_v2_ind_check_type", "lk_v2_ind_check_flags_and_elim",
             "lk_v2_ind_check_ctors", "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor",
             "lk_v2_ind_build_rule", "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hN]; decide
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpAddC, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    exact fun xs m Q X hs => hPre xs m Q X (lc_addConstSpec_restrict hAg xs m Q X hs)
  -- `lk_v2_ind_declare_ind_ctors` (`v2IndDeclareIndCtorsSpec`):
  let pDeclI := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++
    [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
     lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors]
  let sufDeclI := lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpDeclI : sfV2IndPreFns = pDeclI ++ lk_v2_ind_declare_ind_ctors :: sufDeclI := by
    dsimp only [sfV2IndPreFns, pDeclI, sufDeclI, lkSfV2IndCheckSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hDeclISound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_declare_ind_ctors"
      (v2IndDeclareIndCtorsSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    have hPre : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
        "lk_v2_ind_declare_ind_ctors"
        (v2IndDeclareIndCtorsSpec (foldFnEnv ro sfBotCodeSpec Γ2 pDeclI)) :=
      lc_preEnv_has_of_split hx2 hSpDeclI (fun xs m Q hs =>
        UnivV2SimpleIndSoundCtors.lk_v2_ind_declare_ind_ctors_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    have hDisj : (indDeclIndCallees.all fun g =>
        !(["lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
           "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] : List Sym).contains g) = true := by
      dsimp only [indDeclIndCallees]; decide
    have hAg : ∀ g ∈ indDeclIndCallees, ∀ as bs xs m P E,
        sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
        foldFnEnv ro sfBotCodeSpec Γ2 pDeclI g as bs xs m P E := by
      intro g hg as bs xs m P E h
      have hnin : g ∉ (lk_v2_ind_declare_ind_ctors :: sufDeclI).map Fn.name := by
        have hN : (lk_v2_ind_declare_ind_ctors :: sufDeclI).map Fn.name =
            ["lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hN]
        have hc := List.all_eq_true.mp hDisj g hg; simp only [Bool.not_eq_true'] at hc
        intro hm; have ht := List.contains_iff_mem.mpr hm; rw [ht] at hc; cases hc
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpDeclI, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    exact fun xs m Q X hs => hPre xs m Q X (lc_declIndCtorsSpec_restrict hAg xs m Q X hs)
  exact ⟨sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM,
    sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA,
    hDeclISound, hAddCSound,
    liftL1 (sfCanonΓL1_has_inc ro hnd),
    liftL1 (sfCanonΓL1_has_dec_ext_core ro hnd),
    liftL1 hGet.1,
    liftL1 (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd),
    liftL1 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd),
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 (FullWpL1Env.sfCanonΓL1_has_list_nil ro hnd),
    liftL1 (lc_sfCanonΓL1_has_list_cons_gen (fun H p nm => LiveNameIn H p nm)
      (fun hle h => liveNameIn_mono hle h) ro),
    liftL1 (UnivLeafQuotSafeBuild.sfCanonΓL1_has_box ro hnd),
    liftL1 (sfCanonΓL1_has_v2_cval_mk ro hnd),
    liftL1 (sfCanonΓL1_has_v2_induct_val_mk ro hnd),
    liftL1 (sfCanonΓL1_has_v2Obs_inductValFinish ro hnd),
    liftL1 (sfCanonΓL1_has_v2_cinfo_mk_induct ro hnd),
    liftL1 (sfCanonΓL1_has_v2_ctor_val_mk ro hnd),
    liftL1 (sfCanonΓL1_has_v2Obs_ctorValSetUnsafe ro hnd),
    liftL1 (sfCanonΓL1_has_v2_cinfo_mk_ctor ro hnd),
    hAddAl⟩

/-- **Compiled Stage-4 Extraction Wrapper (`v2Obs_ad_add_inductive_extract_leafClosed`):**
plugs `v2Obs_stage4Callees_of_addAl` (`21/22` compiled!) directly into MR 187's
`v2Obs_ad_add_inductive_extract_compiled_discharged` (`v2Obs_posHelperCallees_of_canon` is exported
separately above). -/
theorem v2Obs_ad_add_inductive_extract_leafClosed
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hS1Cal : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage1Callees (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv rt pool
          lps okInd okV invH lctxOk (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0))
    (hFull2 : V2IndObsStage2FullSpec (fun k => k ≤ 8) budSub env lkenv rt pool declV
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hAddAl4 : ∀ {envRaw ciPtr H ext R ci envData lkenvC F m},
      rt ≠ 0#64 → sfSafeEnvInv (H, ext) envRaw envData → v2EnvRecArityOk (H, ext) envData →
      (∀ rv, ci = .recInfo rv →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) →
      LiveCInfoIn H ciPtr ci → HeapReach H (rcSupp R) ciPtr →
      v2HeapInv H (bagAdd envData.bag R) →
      v2EnvExtSplit ext envRaw envData F →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m →
      V2IndObsEnvTableAligned m envData lkenvC →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_env_add_const" [i64, i64, i64, i64] i32 (rt, pool, envRaw, ciPtr, ())
        (fun arc m' => ∃ H' ext' envData',
          H ⊆_heap H' ∧
          (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
          (∀ q c, ext' q = some c →
            (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
            ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) ∧
          sfSafeEnvInv (H', ext') envRaw envData' ∧ v2EnvRecArityOk (H', ext') envData' ∧
          v2HeapInv H' (bagAdd envData'.bag R) ∧
          LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' ∧
          (arc = 0#32 → V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci))) m)
    (hS3Cal : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      (∃ (Frame : Type) (okV : List LkName → Prop)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage3ClosedCallees (fun k => k ≤ 8) budSub env lkenv rt pool lps lkIt params
          indices resLvl okInd okV isKB hasLEB invHInd lctxOkInd
          (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
      (∀ us, us.length = lps.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = lps.length → ls2.length = lps.length →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
      (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
        v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
          params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
        ∀ us, us.length = lps.length → okInd us →
          ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (isRecB = false →
        (∀ us, us.length = lps.length → okInd us →
          lps = [] ∨
          (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
           VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0)
             params.reverse indices)) ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ ls1 : List VLevel, ls1.length = lps.length → (∀ l ∈ ls1, l.WF lps.length) →
            okInd (ls1.map (VLevel.eval v)) →
            (resLvl.inst ls1).eval v = 0 ∨
            ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
             (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))))
    (hS5Cal : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
            vd okInd lkenv')) X :=
  v2Obs_ad_add_inductive_extract_compiled_discharged deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA S htr hFresh hS1Cal hFull2
    (v2Obs_stage4Callees_of_addAl deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA hAddAl4)
    hS3Cal hS5Cal hEntry hPre

end

#assert_std3 sfCanonΓL1_has_v2Obs_ctorValSetUnsafe
#assert_std3 sfCanonΓL1_has_v2Obs_inductValFinish
#assert_std3 sfCanonΓL1_has_v2Obs_recValFinish
#assert_std3 v2Obs_posHelperCallees_of_canon
#assert_std3 v2Obs_stage4Callees_of_addAl
#assert_std3 v2Obs_ad_add_inductive_extract_leafClosed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
