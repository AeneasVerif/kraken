/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live-Hook (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat Aligned Non-Inductive `hAdSound`
(`SingleFile/UnivV2KissatMvNonIndSound`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Fuses MR 194 (`UnivV2KissatSoundCbLive`), MR 195 (`UnivV2QuotAndNonIndSoundDeclContains`), our
unconditional `quotInit = false` `.quotDecl` soundness (`UnivV2KissatMvNonIndQuotInit`), and our
live Mode-V Kissat two-zone lifting (`UnivV2KissatMvNonIndZone`) to prove:
1. **`sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm`**: constructively discharges
   `sfEnvAddDecl0Spec` for `axDecl`, `defnDecl`, and `thmDecl` directly from `v2AdMvKissatRunMem`
   + `v2AdMvKissat_4adapters_Γ1b_uncond` + `TcSoundOpsBCast` +
   `sfV2KissatMv_zoneEnvCore_to_storeConst0Spec` with **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**!
2. **`sfV2KissatMv_hAdSound_nonInd_discharged`**: discharges ALL `4` non-inductive declaration
   kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH `quotInit = false` AND
   `quotInit = true`!) with **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**, **ZERO `hCb`**,
   **ZERO `hJitExec`**, **ZERO `hQuotInitFalse`**, **ZERO global pin assumptions**, full
   **declaration containment** (`LkEnvContainsDecl ∧ VEnvContainsDecl`), AND live 12-pin
   `mv_kissat_cic` `lk_tc_accel_dispatch` soundness!
3. **`sfV2KissatMv_hAdSound_nonInd_discharged_std3`**: clean projection matching
   `sfV2Leaf_addDecl_nonInd_sound`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndAddDecl

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsNameLevelCtors (lkStringMemAt)
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding lkCps SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn modeVBlobDen_preserve_of_den)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclOwned (KeepMetaOnFrame)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk (sfLeanCheckConstantValRealSpec_castB_sound_zone
  sfLeanCheckValHasTypeRealSpec_castB_sound_zone)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg lkEnvLiveMemVerCov)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  liveNameIn_mask_iff heapReach_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2EnvExtSplit v2TcClearCachesSpec)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem v2AdMvKissat_4adapters_Γ1b_uncond)
open UnivV2Std3GateWpTop (LkDeclStd3GateOk)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_keepMetaOnFrame_ctxSt)
open UnivV2QuotAndNonIndSoundPlainAddDecl (sfV2Plain_lkCheckNameSpec_of_align
  sfV2Plain_sfExprCheckStructuralGenSpec_of_align sfV2Plain_sfDecRealSpec_of_align)
open UnivV2KissatMvNonIndZone
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfL1WpEnv sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndAddDecl leaked arch imports: {arch.toList}"

/-! ## 1. Low-Level Two-Zone Mode-V Helpers (`v2AdMvKissatRunMem` Preservation & Dec) -/

private theorem kms_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem kms_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem kms_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem kms_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem kms_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  refine kms_expVoid_enter ?_
  dsimp only [lkExpectOkRcSpec]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem kms_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem kms_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact kms_sep_mem_of_left (by fperm hmCs :
    ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem kms_liveCtor_objTag {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (htag : tag < 2 ^ 32) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
  obtain ⟨hdr, _, ht, _, _, hm⟩ := liveCtor_sep hinv hc
  refine ⟨hdr, _, by fperm hm, ?_⟩
  have htw : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag]
  rwa [htw]

private theorem kms_liveCtor_fieldCell {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) :
    ∃ R : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨_, _, _, _, _, hm⟩ := liveCtor_sep hinv hc
  have hA := univ_array64_cell_at (xs := objs) (i := i) hi (by omega) (by fperm hm)
  have hEq : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  rw [hEq] at hA; exact ⟨_, hA⟩

private theorem kms_liveCtor_fieldGet {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkFieldGetSpec i (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, hR⟩ := kms_liveCtor_fieldCell hinv hc i hi; exact ⟨objs[i]'hi, R, hR, hQ⟩

private theorem kms_liveCtor_ctorGet0 {rt p x : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {xs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (x :: xs) sc)
    (hQ : Q (x, ()) m) : lkCtorGetSpec (p, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, hR⟩ := kms_liveCtor_fieldCell hinv hc 0 (by simp)
  exact ⟨x, R, by simpa using hR, hQ⟩

private theorem kms_liveCtor_scalarU8 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b0 : UInt8} {tl : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (b0 :: tl))
    (hQ : Q (b0.toBitVec.setWidth 32, ()) m) :
    lkScalarU8GetSpec (objs.length * 8) (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hB : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (b0 :: tl) =
      (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b0.toBitVec ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + 1#64) tl) := by
    have hsp := bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b0] tl 1 rfl
      (by simp only [List.cons_append, List.nil_append]; omega)
    rw [show ([b0] : List UInt8) ++ tl = b0 :: tl from rfl] at hsp; rw [hsp]; congr 1
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]
    cases b0 with | ofBitVec v => simp
  rw [hB] at hmC; exact ⟨b0.toBitVec, _, by fperm hmC, hQ⟩

private theorem kms_liveExpr_hdr_data {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
        cell64 (e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8)) eV.data ⋆ F) m := by
  have hgo : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc → tag ≤ 11 →
      sc.take 8 = Int.toBytes 8 eV.data.toInt → 8 ≤ sc.length →
      e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
        hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
          cell64 (e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8)) eV.data ⋆ F) m := by
    intro tag objs sc hc htagLe htake hlen8
    obtain ⟨hdr, R0, htg, hoth, hfit, hmC⟩ := liveCtor_sep hinv hc
    have hsp := bytes_append_split (e + BitVec.ofNat 64 (8 + objs.length * 8))
      (sc.take 8) (sc.drop 8) 8 (by simp [hlen8]) (by rw [List.take_append_drop]; omega)
    rw [List.take_append_drop, htake] at hsp
    have hcell : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) (Int.toBytes 8 eV.data.toInt) =
        cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eV.data := rfl
    rw [hcell] at hsp; rw [hsp] at hmC
    have hcsGe : 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat := by
      rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨_, hinvS⟩ := hinv
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hinvS
        have hcs := (hwf e o ho).2.2.2.2.2.2.1; dsimp only [LkObjCsSzWf] at hcs; rw [hpay] at hcs
        have hEqO : o.hdr = hdr := by
          obtain ⟨Fo, hFo⟩ := lkLiveHeapInv_obj_sep ⟨_, hinvS⟩ ho
          obtain ⟨Fh, hFh⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep hFo
          exact upHdrAt_det ⟨Fh, hFh⟩ ⟨_, by fperm hmC⟩
        rw [← hEqO]
        have hcsEq := (hcs objs sc rfl).1
        have hothE : o.hdr.other.toNat = objs.length := by rw [hEqO]; exact hoth
        omega
      · cases hp
    exact ⟨hc.1, hc.2.1, hdr, array64 (e + 8#64) objs ⋆
      bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) (sc.drop 8) ⋆ R0,
      by omega, hcsGe, by rw [hoth]; fperm hmC⟩
  have hsb : ∀ d : BitVec 64, scalarToBytes i64 d = Int.toBytes 8 d.toInt := fun d => by
    change Int.toBytes 8 (BitVec.setWidth 64 d).toInt = Int.toBytes 8 d.toInt
    rw [BitVec.setWidth_eq]
  have htk : ∀ (d : BitVec 64) (tl : List UInt8),
      (scalarToBytes i64 d ++ tl).take 8 = Int.toBytes 8 d.toInt := fun d tl => by
    rw [hsb, List.take_append_of_le_length (by rw [Int.toBytes_length]; decide),
      List.take_of_length_le (by rw [Int.toBytes_length]; decide)]
  have hlenS : ∀ (d : BitVec 64) (tl : List UInt8), 8 ≤ (scalarToBytes i64 d ++ tl).length :=
    fun d tl => by rw [hsb, List.length_append, Int.toBytes_length]; omega
  cases eV with
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | sort _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | const _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | app _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | lit _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])

private theorem kms_checkNoMf {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, _, htagLe, hcs, hF⟩ := kms_liveExpr_hdr_data hinv he
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hQ _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 : hdr.tag.toNat < 256 := hdr.tag.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  have hOff : e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8) =
      e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt; wnf; omega
  rw [hOff] at hF; exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem kms_checkNoLb {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, _, _, hcs, hF⟩ := kms_liveExpr_hdr_data hinv he
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht0 :
      hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht0]; exact hQ _
  rw [ite_eq_right ht0, ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  have hOff : e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8) =
      e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt; wnf; omega
  rw [hOff] at hF; exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem kms_liveName_to_upNameAt {rt p : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m) :
    ∀ {nm : LkName}, HeapReach H (rcSupp R_bag) p → LiveNameIn H p nm → UpNameAt m p nm := by
  intro nm; induction nm generalizing p with
  | anonymous => intro _ h; rw [LiveNameIn, LkName.Realizes] at h; subst h; simp [UpNameAt]
  | str pre bs ih =>
    intro hR ⟨pp, sp, hc, hpre, hbs⟩
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hR (Or.inl ⟨1, [pp, sp], _, hc, List.mem_cons_self⟩)
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := kms_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := kms_liveCtor_fieldCell hinv hc 1 (by simp)
    have hhash : UpCell64 m (p + 24#64) (LkName.str pre bs).hash := by
      have hsb : scalarToBytes i64 (LkName.str pre bs).hash =
          Int.toBytes 8 (LkName.str pre bs).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre bs).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.str pre bs).hash) =
          cell64 (p + 24#64) (LkName.str pre bs).hash := by rw [hsb]; rfl
      rw [show ([pp, sp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hstr : lkStringMemAt sp bs m := by
      rcases hbs with ⟨_, _, hszLt, ⟨o, sz, arrCap, ulen, ho, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
      · obtain ⟨_, hFs⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hFs; rw [hpay] at hFs
        dsimp only [LkObjPayload.atPtr] at hFs
        have hspB := bytes_append_split (sp + 32#64) bs [0] bs.length rfl
          (by simp only [List.length_append, List.length_singleton]; omega)
        rw [hspB] at hFs; exact ⟨hszLt, _, by fperm hFs⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, sp, ⟨R0, by simpa using hR0⟩, ⟨R1, by simpa using hR1⟩, hhash, ih hppR hpre, hstr⟩
  | num pre k ih =>
    intro hR ⟨pp, kp, hc, hpre, hk⟩
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hR (Or.inl ⟨2, [pp, kp], _, hc, List.mem_cons_self⟩)
    have hkpR : HeapReach H (rcSupp R_bag) kp := TwoZoneReach.step hR
      (Or.inl ⟨2, [pp, kp], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := kms_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := kms_liveCtor_fieldCell hinv hc 1 (by simp)
    have hhash : UpCell64 m (p + 24#64) (LkName.num pre k).hash := by
      have hsb : scalarToBytes i64 (LkName.num pre k).hash =
          Int.toBytes 8 (LkName.num pre k).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre k).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.num pre k).hash) =
          cell64 (p + 24#64) (LkName.num pre k).hash := by rw [hsb]; rfl
      rw [show ([pp, kp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hnat : UpNatAt m kp k := by
      unfold UpNatAt
      rcases hk with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
          hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
      · rw [ite_eq_left hle]
      · rw [ite_eq_right (by omega)]
        have hlt := hInv.2.2 kp eo mpA mpS mpD limbs lcap hkpR ho hpay
        have hwf := hInv.1.1 kp eo ho
        obtain ⟨_, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
        dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
        have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlt; omega)]
        rw [hmpSEq] at hF
        have hArr : ∀ (base : BitVec 64) (ls : List (BitVec 64)) (Fa : Mem 64 → Prop),
            (array64 base ls ⋆ Fa) m → ∀ i (hi : i < ls.length),
              UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (ls[i]'hi) := by
          intro base ls; induction ls generalizing base with
          | nil => intro _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
          | cons x xs ihA =>
            intro Fa hma i hi; rw [array64_cons] at hma
            cases i with
            | zero => exact ⟨_, by simpa using (by fperm hma : (cell64 base x ⋆ _) m)⟩
            | succ i' =>
              have h1 := ihA (base + 8#64) (cell64 base x ⋆ Fa) (by fperm hma) i'
                (Nat.lt_of_succ_lt_succ hi)
              have hEq : base + BitVec.ofNat 64 ((i' + 1) * 8) =
                  base + 8#64 + BitVec.ofNat 64 (i' * 8) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
              rwa [hEq]
        refine ⟨hwf.1, hwf.2, limbs, mpD, hpos,
          Nat.lt_trans hlt (by unfold lkMaxMpzLimbs; decide), htop, hval,
          ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, hArr mpD limbs _ (by fperm hF)⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, kp, ⟨R0, by simpa using hR0⟩, ⟨R1, by simpa using hR1⟩, hhash, ih hppR hpre, hnat⟩

private theorem kms_checkDupUnivParams {rt lp : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} {Q : Post [i32]} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m)
    {lps : List LkName} (hlpR : HeapReach H (rcSupp R_bag) lp) (hlp : LiveLpsIn H lp lps)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckDupUnivParamsSpec (0#64, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hgo : ∀ (cur : BitVec 64) (xs : List LkName),
      HeapReach H (rcSupp R_bag) cur → LiveLpsIn H cur xs →
      cur ≠ 0#64 ∧ lkUpNameListAt m xs cur := by
    intro cur xs; induction xs generalizing cur with
    | nil =>
      intro _ h; rw [LiveLpsIn, LkListRealizes] at h; subst h
      exact ⟨by decide, by simp [lkUpNameListAt, isTaggedScalar]⟩
    | cons a as ih =>
      intro hcR h; rcases h with ⟨ap, tl, hc, ha, htl⟩
      have haR : HeapReach H (rcSupp R_bag) ap :=
        TwoZoneReach.step hcR (Or.inl ⟨1, [ap, tl], [], hc, List.mem_cons_self⟩)
      have htlR : HeapReach H (rcSupp R_bag) tl := TwoZoneReach.step hcR
        (Or.inl ⟨1, [ap, tl], [], hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      obtain ⟨_, htlU⟩ := ih tl htlR htl
      obtain ⟨R0, hR0⟩ := kms_liveCtor_fieldCell hinv hc 0 (by simp)
      obtain ⟨R1, hR1⟩ := kms_liveCtor_fieldCell hinv hc 1 (by simp)
      exact ⟨hc.1, hc.2.1, ap, tl, R0, R1, by simpa using hR0, by simpa using hR1,
        kms_liveName_to_upNameAt hInv hinv haR ha, htlU⟩
  obtain ⟨hne, hUp⟩ := hgo lp lps hlpR hlp
  dsimp only [lkCheckDupUnivParamsSpec]; rw [ite_eq_right hne]
  exact ⟨lps, hUp, hQ _⟩

private theorem kms_run_extFramed {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple}
    {R_env : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData}
    {le errSlot : BitVec 32}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hMvTc : sfSafeTcInv (H, ext) blk mvEnv mvTc)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hExtEq : ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
      rawOuter) (v2TcCacheBufs td)))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64) :
    LkExtFramed ext
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
       lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
       array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer) := by
  intro q c hqc mAll hmAll
  rw [hExtEq] at hqc
  have hU : ∀ {A B : AllocMap}, allocMapUnion A B q = some c → A q = some c ∨ B q = some c := by
    intro A B h; unfold allocMapUnion at h; cases hA : A q with
    | some ca => simp only [hA, Option.some.injEq] at h; exact Or.inl (by rw [h])
    | none => rw [hA] at h; exact Or.inr h
  rcases hU hqc with hBase | hRest1
  · rcases hRawOrig q c hBase with rfl | hInE
    · exact kms_sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => td.mem_base hT
    · exact kms_sep_mem_of_left (by fperm hmAll :
        (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mAll) fun _ hE => hInE H _ hE
  · rcases hU hRest1 with hMvOuter | hTdBuf
    · rcases hU hMvOuter with hMvBuf | hOut
      · exact kms_sep_mem_of_left (by fperm hmAll :
          (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mAll)
          fun _ hM => kms_tcCacheBufs_framed hMvTc q c hMvBuf _ hM
      · exact kms_sep_mem_of_left (by fperm hmAll : (F_outer ⋆
        _) mAll) fun _ hO => hFrO q c hOut _ hO
    · exact kms_sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => kms_tcCacheBufs_framed hTc q c hTdBuf _ hT

private theorem kms_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH p : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad p) rest rawBase rawOuter
      F_outer H ext ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (r : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H' ext ex
        mvEnv td mvTc le errSlot m' → Q (r, ()) m') :
    lkCps sfDecRealSpec (rt, p, ()) Q m := by
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
    hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
    hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  let Rtot := bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))
  have hInv1 : v2HeapInv H (rcAdd1 Rtot p) := v2HeapInv_weaken (fun q => by
    dsimp only [Rtot, rcAdd1, bagAdd, rcFull]; split <;> omega) hInv
  have hFr := kms_run_extFramed (ro := ro) (rt := rt) (pChk := pChk) (pES := pES) (pIP := pIP)
    (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins)
    (np := np) (rsl := rsl) (ev := ev) (csH := csH) (pes := pes) (le := le)
    (errSlot := errSlot) (blk := blk) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
    hTc hMvTc hFrO hExtEq hRawOrig
    hits misses rej t0 t1 t2 t3 t4 t5 t6 u8 u9 u10 u11 u12
    nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv
  refine kms_spec_to_lkCps (S := sfDecRealSpec)
    (sfV2Plain_sfDecRealSpec_of_align (Q := Q) hnd hInv1 hFr (by fperm hm)
      fun rc H' m' hle hI' hm' => ?_)
  have hleTd : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd] at hq ⊢; omega
  have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd] at hq ⊢; omega
  have hleRst : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd] at hq ⊢; omega
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd, rcFull] at hq ⊢; omega
  have hleMask : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') := by
    intro q oM hq hHq
    have hqR := heapReach_mask_iff.mp hq
    unfold lkHeapMaskTwoZone at hHq; cases h0 : H q with
    | none => rw [h0] at hHq; cases hHq
    | some o =>
      rw [h0] at hHq; simp only [Option.map_some, Option.some.injEq] at hHq; subst hHq
      obtain ⟨o', ho', hp, ht, ho2, hcs⟩ := hleEnv q o hqR h0
      refine ⟨UnivMpzBoundLeReach.lkMaskNonTwoZoneObj o',
        by unfold lkHeapMaskTwoZone; rw [ho']; rfl, ?_, ?_, ?_, ?_⟩ <;>
        (cases hpo : o.pay <;>
          simp [UnivMpzBoundLeReach.lkMaskNonTwoZoneObj, hp, hpo, ht, ho2, hcs])
  have hpTd : LkDecodePreservesOn (H, ext) (H', ext) td.bag (fun _ => True) :=
    ⟨fun q v hq hv => lkDecodeDenNz_mono_on hleTd (heapClosed_reach _ _) (TwoZoneReach.root hq) hv,
     fun _ _ _ _ hl => hl⟩
  have hpMv : LkDecodePreservesOn (H, ext) (H', ext) mvTc.bag (fun _ => True) :=
    ⟨fun q v hq hv => lkDecodeDenNz_mono_on hleMv (heapClosed_reach _ _) (TwoZoneReach.root hq) hv,
     fun _ _ _ _ hl => hl⟩
  have hDenMv' : ModeVBlobDen lkDecodeModel (H',
    AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM :=
    modeVBlobDen_preserve_of_den hDenMv
      (fun q v hq hv => lkDecodeDenNz_mono_on hleRst (heapClosed_reach _ _)
        (TwoZoneReach.root hq) hv) hRoots
  have hCsD' : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H',
    AllocMap.empty) csH (.expr shE) :=
    fun hne =>
      let ⟨shE, hsh⟩ := hCsD hne
      have hCsIn : 0 < rest csH := hRoots csH (by
        unfold UnivArenaTotalSafetyWpLoop.sfModeVRootsBag bagAdd bagOfOpt bagSingle
        rw [ite_eq_right hne]; simp only [↓reduceIte]; omega)
      ⟨shE, lkDecodeDenNz_mono_on hleRst (heapClosed_reach _ _) (TwoZoneReach.root hCsIn) hsh⟩
  have hAllocCl' : LkMpzAllocClosedOn H' (rcSupp rest) :=
    UnivV2AccelTcPlugRo.lkMpzAllocClosedOn_mono hleRst hAllocCl
  have hmTd := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (P' := td.mem (H', ext) stRaw rt 0#64 envRaw)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hm')
  have hmMv := sep_mono (P := mvTc.mem (H, ext) blk rt 0#64 mvEnv)
    (P' := mvTc.mem (H', ext) blk rt 0#64 mvEnv)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hmTd)
  have hmEnv := sep_mono (P := lkEnvLiveMemVerCov H R_env envRaw envVer lkenv)
    (P' := lkEnvLiveMemVerCov H' R_env envRaw envVer lkenv)
    (fun _ hE => UnivTcCicUnifiedWpBase.lkEnvLiveMemVerCov_mono_on hInv.1.2.1
      (fun q hq => hInv.1.2.2.2.2.2.2.2 q (by
        dsimp only [rcSupp, bagAdd, rcFull, rcAdd1] at hq ⊢; split <;> omega)) hleEnv hE)
    (by fperm hmMv)
  exact hQ rc H' m' hleMask
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr,
     sfSafeTcInv_preserve hTc hpTd, sfSafeTcInv_preserve hMvTc hpMv,
     hTdVer, hTdNg, hMvNg, hFrO, hEnvSub, hAllocCl', hDenMv', hCsD', hRoots, hI',
     hExtEq, hDisjRE, hDisjRC, hDisjEC, hRawOrig,
     hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, by fperm hmEnv⟩

private theorem kms_mask_liveCtor {H H' : LkHeapMap} {R : BitVec 64 → Prop} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) R)
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
    (hR : HeapReach H R p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨hp0, hns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hpe, _⟩⟩
  · have hmO : lkHeapMaskTwoZone H p = some o := by
      unfold lkHeapMaskTwoZone; rw [ho]; simp [UnivMpzBoundLeReach.lkMaskNonTwoZoneObj, hpay]
    obtain ⟨o', ho', hp', ht', ho2', _⟩ := hle p o (heapReach_mask_iff.mpr hR) hmO
    unfold lkHeapMaskTwoZone at ho'; cases hH' : H' p with
    | none => rw [hH'] at ho'; cases ho'
    | some o1 =>
      rw [hH'] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
      rw [hpay] at hp'
      cases hpo1 : o1.pay <;>
        simp [UnivMpzBoundLeReach.lkMaskNonTwoZoneObj, hpo1] at hp' ht' ho2'
      rcases hp' with ⟨rfl, rfl⟩
      exact ⟨hp0, hns, Or.inl ⟨o1, hH', by rw [ht', ht], by rw [ho2', hoth], hpo1⟩⟩
  · cases hpe

private theorem kms_mask_liveExpr {H H' : LkHeapMap} {R : BitVec 64 → Prop} {p : BitVec 64}
    {e : LkExpr}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) R)
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
    (hR : HeapReach H R p) (he : LiveExprIn H p e) : LiveExprIn H' p e :=
  liveExprIn_mask_iff.mp (liveExprIn_mono_on hle (heapClosed_reach _ _)
    (heapReach_mask_iff.mpr hR) (liveExprIn_mask_iff.mpr he))

private theorem kms_mask_liveLps {H H' : LkHeapMap} {R : BitVec 64 → Prop} {p : BitVec 64}
    {lps : List LkName}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) R)
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
    (hR : HeapReach H R p) (hl : LiveLpsIn H p lps) : LiveLpsIn H' p lps :=
  liveLpsIn_mask_iff.mp (liveLpsIn_mono_on hle (heapClosed_reach _ _)
    (heapReach_mask_iff.mpr hR) (liveLpsIn_mask_iff.mpr hl))

private theorem kms_mask_reach {H H' : LkHeapMap} {R : BitVec 64 → Prop} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) R)
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
    (hR : HeapReach H R p) : HeapReach H' R p :=
  heapReach_mask_iff.mp (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle
    (fun _ hq => TwoZoneReach.root hq) p (heapReach_mask_iff.mpr hR))

private theorem kms_mask_trans {H0 H1 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (h1 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) R)
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h2 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) R)
      (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) R)
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  LkHeapLeOn.trans h1 fun p o hp ho =>
    h2 p o (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) h1
      (fun _ hq => TwoZoneReach.root hq) p hp) ho

private theorem kms_zone_denExpr {rt opsRaw envPtr p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {e : LkExpr} {m : Mem 64}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsRaw H0 Roots ExtFrame kept m envPtr lkenv)
    (hR : HeapReach H0 Roots p) (he : LiveExprIn H0 p e) :
    ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsRaw m H ∧ LiveExprIn H p e := by
  rcases hEnv with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, _, hSep⟩
  obtain ⟨mA, mB, huA, hdA, ⟨_, _, _, _, _, _, _, _, _, _, _, hmA⟩, hRest⟩ := sep_iff.mp
    (by fperm hSep : (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
        addrs.addIndFn addrs.tcCtx eb pd ⋆ ExtFrame ⋆ F)) m)
  have hZ : (SfZoneCore rt H raw ⋆
      (cell (t := i32) (opsRaw + 48#64) eb ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
        cell64 opsRaw addrs.checkFn ⋆ cell64 (opsRaw + 8#64) addrs.ensureSortFn ⋆
        cell64 (opsRaw + 16#64) addrs.isPropFn ⋆ cell64 (opsRaw + 24#64) addrs.isDefEqFn ⋆
        cell64 (opsRaw + 32#64) addrs.addIndFn ⋆ cell64 (opsRaw + 40#64) addrs.tcCtx ⋆
        cell (t := i32) (opsRaw + 52#64) pd ⋆ ExtFrame ⋆ F))) m := by
    have t := sep_iff.mpr ⟨mA, mB, huA, hdA, hmA, hRest⟩
    unfold lkAddDeclTcOpsMem at t; fperm t
  obtain ⟨m1, m2, hu1, hd1, hZ1, hZ2⟩ := sep_iff.mp hZ
  obtain ⟨Fds, hCore⟩ := sfZoneCore_to_liveHeapInvCore hZ1
  obtain ⟨m2a, m2b, hu2, hd2, hCell, _⟩ := sep_iff.mp hZ2
  have hFinal : ((LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsRaw + 48#64) eb) ⋆
      (Fds ⋆ Eq m2b)) m := by
    have t : ((LkLiveHeapInvCore rt H ⋆ Fds) ⋆
        (cell (t := i32) (opsRaw + 48#64) eb ⋆ Eq m2b)) m :=
      sep_iff.mpr ⟨m1, m2, hu1, hd1, hCore, sep_iff.mpr ⟨m2a, m2b, hu2, hd2, hCell, rfl⟩⟩
    fperm t
  exact ⟨H, ⟨eb, Fds ⋆ Eq m2b, hFinal⟩, liveExprIn_mono_on hLe (heapClosed_reach _ _) hR he⟩

private theorem kms_zone_err_zero_stable {rt opsRaw envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {oe : BitVec 32}
    {m mw mO : Mem 64}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsRaw H0 Roots ExtFrame kept m envPtr lkenv)
    (hmO : (cell (t := i32) (opsRaw + 48#64) oe ⋆ Eq mO) m)
    (hmw : (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆ Eq mO) mw) :
    sfOpsDenEnvFramedZone rt addrs opsRaw H0 Roots ExtFrame kept mw envPtr lkenv := by
  rcases hEnv with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKept, hSep⟩
  have h1 : (cell (t := i32) (opsRaw + 48#64) eb ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsRaw addrs.checkFn ⋆ cell64 (opsRaw + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsRaw + 16#64) addrs.isPropFn ⋆ cell64 (opsRaw + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsRaw + 32#64) addrs.addIndFn ⋆ cell64 (opsRaw + 40#64) addrs.tcCtx ⋆
       cell (t := i32) (opsRaw + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by
    unfold lkAddDeclTcOpsMem at hSep; fperm hSep
  have hEqEb : oe = eb := Option.some.inj
    ((loadVal_cell (by decide) hmO).symm.trans (loadVal_cell (by decide) h1))
  subst hEqEb
  obtain ⟨m1, m2, hu1, hd1, hCell1, hRest1⟩ := sep_iff.mp h1
  obtain ⟨m1', m2', hu2, hd2, hCell2, rfl⟩ := sep_iff.mp hmO
  have hCellEq : m1 = m1' := hCell1.symm.trans hCell2
  subst hCellEq
  have hm2Eq : m2 = mO := by
    apply ExtHashMap.ext_getElem?; intro k
    have hU := congrArg (·[k]?) (hu1.trans hu2.symm)
    have hI1 := congrArg (·[k]?) hd1; have hI2 := congrArg (·[k]?) hd2
    simp only [ExtHashMap.union_eq, ExtHashMap.inter_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hU hI1 hI2
    cases hm1k : m1[k]? with
    | none => simpa [hm1k] using hU
    | some _ =>
      rw [hm1k] at hI1 hI2
      have hnm1 : k ∉ m2 := fun h => by rw [ite_eq_left h] at hI1; cases hI1
      have hnm2 : k ∉ mO := fun h => by rw [ite_eq_left h] at hI2; cases hI2
      rw [ExtHashMap.getElem?_eq_none hnm1, ExtHashMap.getElem?_eq_none hnm2]
  subst hm2Eq
  have hNew := sep_mono_r (fun _ h => h ▸ hRest1) hmw
  exact ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hKept,
    by unfold lkAddDeclTcOpsMem; fperm hNew⟩

private theorem kms_run_errCell
    {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
      nbTbl pins np rsl ev csH : BitVec 64} {lkenv : LkEnv}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {R_env R_ad rest : Bag}
    {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap}
    {ex : Bag} {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∃ R, (cell (t := i32) (opsRaw + 48#64) errSlot ⋆ R) m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hm⟩
  obtain ⟨mL, mR, hu1, hd1, hL, _⟩ := sep_iff.mp hm
  obtain ⟨mLL, mOps, hu2, hd2, _, hOps⟩ := sep_iff.mp hL
  unfold lkAddDeclTcOpsMem at hOps
  have hC : (cell (t := i32) (opsRaw + 48#64) errSlot ⋆
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32)) mOps := by
    fperm hOps
  have hAll : ((Eq mLL ⋆ (cell (t := i32) (opsRaw + 48#64) errSlot ⋆
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32))) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mL, mR, hu1, hd1, sep_iff.mpr ⟨mLL, mOps, hu2, hd2, rfl, hC⟩, rfl⟩
  exact ⟨Eq mLL ⋆ Eq mR ⋆
    (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
     cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
     cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32), by fperm hAll⟩

/-! ## 2. Live Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `checkConstantVal0` & `checkValHasType0` -/

private theorem kms_checkConstantVal0_step
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH cvPtr : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {cv : LkConstantVal}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpESNe : pES ≠ 0#64)
    (hEnvEd : sfSafeEnvInv (H, ext) envRaw ed)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hEdAtM : ∃ R_ed, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
      R_ed) m)
    (hcv : cv.Realizes H LkPersistMap.empty cvPtr)
    (hcvR : HeapReach H (rcSupp R_env) cvPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
        (mvEnv' : BitVec 64) (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H' ext' ex'
        mvEnv' td' mvTc' le errOut m' → Q (ok, err, ()) m') :
    sfLeanCheckConstantValRealSpec Ψ_ad lkCheckNameSpec
      (rt, 0#64, envRaw, cvPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hAd := v2AdMvKissat_4adapters_Γ1b_uncond (rt := rt) (blk := blk) (envRaw := envRaw)
    (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk)
    (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec)
    (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (lkenv := lkenv) (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest)
    (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad Γbase hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc
    hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
    hMkLit hB hCb0 hCb hΨAd
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H (rcSupp R_env) np0 :=
    TwoZoneReach.step hcvR (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H (rcSupp R_env) lp := TwoZoneReach.step hcvR
    (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (rcSupp R_env) tp := TwoZoneReach.step hcvR
    (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
    hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
    hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  have hRun0 : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m :=
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
     hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
     hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hpChkNe, hpESNe⟩)]
  refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  obtain ⟨R_ed, hEdM⟩ := hEdAtM
  have hInvEd : v2HeapInv H (bagAdd ed.bag R_env) := v2HeapInv_weaken (fun q => by
    have h2 := hEdBag q
    dsimp only [bagAdd, rcFull] at *; omega) hInv
  refine kms_spec_to_lkCps (sfV2Plain_lkCheckNameSpec_of_align hEnvEd hnm hRnp hInvEd
    hEdM fun e1 => ?_)
  refine kms_expectOk_enter
    (fun he1 => hQ false e1 H ext ex mvEnv td mvTc errSlot m (LkHeapLeOn.refl _ _) hRun0) fun _ =>
      ?_
  have hInvRe : v2HeapInv H R_env := v2HeapInv_weaken (fun q => by
    dsimp only [bagAdd, rcFull]; omega) hInv
  refine kms_spec_to_lkCps (kms_checkDupUnivParams hInvRe hinv0 hRlp hlps fun e2 => ?_)
  refine kms_expectOk_enter
    (fun he2 => hQ false e2 H ext ex mvEnv td mvTc errSlot m (LkHeapLeOn.refl _ _) hRun0) fun _ =>
      ?_
  refine kms_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hrtNe
    hInv.1.2.2.2.2.2.1 hty (by fperm hm) fun e3s m1 hm1 => ?_)
  have hRun1 : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m1 :=
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
     hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
     hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, by fperm hm1⟩
  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hInv.1.2.2.2.2.2.1
  refine kms_expectOk_enter
    (fun he3s => hQ false e3s H ext ex mvEnv td mvTc errSlot m1 (LkHeapLeOn.refl _ _) hRun1)
    fun _ => ?_
  refine kms_spec_to_lkCps (kms_checkNoMf hinv1 hty fun e3 => ?_)
  refine kms_expectOk_enter
    (fun he3 => hQ false e3 H ext ex mvEnv td mvTc errSlot m1 (LkHeapLeOn.refl _ _) hRun1)
    fun _ => ?_
  refine kms_spec_to_lkCps (kms_checkNoLb hinv1 hty fun e4 => ?_)
  refine kms_expectOk_enter
    (fun he4 => hQ false e4 H ext ex mvEnv td mvTc errSlot m1 (LkHeapLeOn.refl _ _) hRun1)
    fun _ => ?_
  -- Call `check(ty, lps)`:
  refine kms_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le 0#32 mw1 :=
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
     hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
     hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  have hRtpF : HeapReach H (rcSupp (rcFull R_env R_ad)) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at *; omega) hRtp
  refine hAd.1 hty hRtpF hlps hRlp hRun1w
    fun sortE H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m2 hle1 hSortRes hRun2 => ?_
  obtain ⟨Re1, hRe1⟩ := kms_run_errCell hRun2
  refine ⟨err1, Re1, hRe1, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ sortE = 0#64
  · rw [ite_eq_left hb1]
    by_cases hs1 : sortE ≠ 0#64
    · rw [ite_eq_left hs1]; rw [ite_eq_right hs1] at hRun2
      refine kms_run_dec_step hnd hRun2 fun _ H2 m3 hle2 hRun3 => ?_
      dsimp only; simp only [↓reduceIte]
      exact hQ false _ H2 ext1 ex1 mvEnv1 td1 mvTc1 err1 m3 (kms_mask_trans hle1 hle2) hRun3
    · rw [ite_eq_right hs1]; have hs0 : sortE = 0#64 := Classical.not_not.mp hs1; subst hs0
      rw [ite_eq_left rfl] at hRun2; dsimp only; simp only [↓reduceIte]
      exact hQ false _ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m2 hle1 hRun2
  rw [ite_eq_right hb1]; dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortE ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun2
  obtain ⟨sV, hsV⟩ := hSortRes hsNe
  have hty1 := kms_mask_liveExpr hle1 hRtp hty
  have hRtp1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad sortE))) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at *; omega)
      (kms_mask_reach hle1 hRtp)
  have hRsort1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad sortE))) sortE :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp only [↓reduceIte]; omega)
  -- Call `ensure_sort(sortE, ty)`:
  refine kms_expVal_enter ?_
  rcases hRun2 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36,
    c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55,
    c56, c57, c58, c59, c60, c61, hm2⟩
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad sortE) rest rawBase
      rawOuter F_outer H1 ext1 ex1 mvEnv1 td1 mvTc1 le 0#32 mw2 :=
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
     c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39,
     c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58,
     c59, c60, c61, by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  refine hAd.2.1 hsV hRsort1 (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
    fun ens H2 ext2 ex2 mvEnv2 td2 mvTc2 err2 m3 hle2 _ hRun3 => ?_
  have hle02 := kms_mask_trans hle1 hle2
  obtain ⟨Re2, hRe2⟩ := kms_run_errCell hRun3
  refine ⟨err2, Re2, hRe2, ?_⟩
  have hDropSort : ∀ (okF : Bool) (errF : BitVec 32) {Hx : LkHeapMap} {mx : Mem 64},
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone Hx) →
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad sortE) rest rawBase rawOuter
        F_outer Hx ext2 ex2 mvEnv2 td2 mvTc2 le err2 mx →
      lkCps sfDecRealSpec (rt, sortE, ()) (fun _ m' => Q (okF, errF, ()) m') mx := by
    intro okF errF Hx mx hlex hRx
    exact kms_run_dec_step hnd hRx fun _ Hy my hley hRy =>
      hQ okF errF Hy ext2 ex2 mvEnv2 td2 mvTc2 err2 my (kms_mask_trans hlex hley) hRy
  by_cases hb2 : err2 ≠ 0#32 ∨ ens = 0#64
  · rw [ite_eq_left hb2]
    by_cases he2' : ens ≠ 0#64
    · rw [ite_eq_left he2']; rw [ite_eq_right he2'] at hRun3
      refine kms_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 => ?_
      dsimp only; simp only [↓reduceIte]
      exact hDropSort false _ (kms_mask_trans hle02 hle3) hRun4
    · rw [ite_eq_right he2']; have he0 : ens = 0#64 := Classical.not_not.mp he2'; subst he0
      rw [ite_eq_left rfl] at hRun3; dsimp only; simp only [↓reduceIte]
      exact hDropSort false _ hle02 hRun3
  · rw [ite_eq_right hb2]; have heNe : ens ≠ 0#64 := fun h => hb2 (Or.inr h)
    rw [ite_eq_right heNe] at hRun3; dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
    refine kms_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 =>
      hDropSort true 0#32 (kms_mask_trans hle02 hle3) hRun4

private theorem kms_checkValHasType0_step
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH cvPtr valPtr : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {cv : LkConstantVal} {val : LkExpr}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpDENe : pDE ≠ 0#64)
    (hcv : cv.Realizes H LkPersistMap.empty cvPtr) (hcvR : HeapReach H (rcSupp R_env) cvPtr)
    (hval : LiveExprIn H valPtr val) (hvalR : HeapReach H (rcSupp R_env) valPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag)
        (mvEnv' : BitVec 64) (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H' ext' ex'
        mvEnv' td' mvTc' le errOut m' → Q (ok, err, ()) m') :
    sfLeanCheckValHasTypeRealSpec Ψ_ad (rt, envRaw, cvPtr, valPtr, 1#32, opsRaw, ())
      m Q (fun _ _ _ _ => False) := by
  have hAd := v2AdMvKissat_4adapters_Γ1b_uncond (rt := rt) (blk := blk) (envRaw := envRaw)
    (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk)
    (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec)
    (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (lkenv := lkenv) (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest)
    (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad Γbase hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc
    hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
    hMkLit hB hCb0 hCb hΨAd
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (rcSupp R_env) lp := TwoZoneReach.step hcvR
    (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (rcSupp R_env) tp := TwoZoneReach.step hcvR
    (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
    hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
    hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hpChkNe, hpDENe⟩)]
  refine kms_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hrtNe
    hInv.1.2.2.2.2.2.1 hval (by fperm hm) fun e0s m1 hm1 => ?_)
  have hRun1 : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m1 :=
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
     hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
     hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, by fperm hm1⟩
  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hInv.1.2.2.2.2.2.1
  refine kms_expectOk_enter
    (fun _ => hQ false e0s H ext ex mvEnv td mvTc errSlot m1 (LkHeapLeOn.refl _ _) hRun1)
    fun _ => ?_
  refine kms_spec_to_lkCps (kms_checkNoMf hinv1 hval fun e1 => ?_)
  refine kms_expectOk_enter
    (fun _ => hQ false e1 H ext ex mvEnv td mvTc errSlot m1 (LkHeapLeOn.refl _ _) hRun1)
    fun _ => ?_
  refine kms_spec_to_lkCps (kms_checkNoLb hinv1 hval fun e2 => ?_)
  refine kms_expectOk_enter
    (fun _ => hQ false e2 H ext ex mvEnv td mvTc errSlot m1 (LkHeapLeOn.refl _ _) hRun1)
    fun _ => ?_
  refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  -- Call `check(val, lps)`:
  refine kms_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le 0#32 mw1 :=
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
     hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
     hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  have hRvalF : HeapReach H (rcSupp (rcFull R_env R_ad)) valPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at *; omega) hvalR
  refine hAd.1 hval hRvalF hlps hRlp hRun1w
    fun valTy H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m2 hle1 hValRes hRun2 => ?_
  obtain ⟨Re1, hRe1⟩ := kms_run_errCell hRun2
  refine ⟨err1, Re1, hRe1, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      refine kms_run_dec_step hnd hRun2 fun _ H2 m3 hle2 hRun3 => ?_
      dsimp only; simp only [↓reduceIte]
      exact hQ false _ H2 ext1 ex1 mvEnv1 td1 mvTc1 err1 m3 (kms_mask_trans hle1 hle2) hRun3
    · rw [ite_eq_right hv1]; have hv0 : valTy = 0#64 := Classical.not_not.mp hv1; subst hv0
      rw [ite_eq_left rfl] at hRun2; dsimp only; simp only [↓reduceIte]
      exact hQ false _ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m2 hle1 hRun2
  rw [ite_eq_right hb1]; dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨vtV, hvtV⟩ := hValRes hvNe
  have hty1 := kms_mask_liveExpr hle1 hRtp hty
  have hRtp1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad valTy))) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at *; omega)
      (kms_mask_reach hle1 hRtp)
  have hRvt1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad valTy))) valTy :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp only [↓reduceIte]; omega)
  -- Call `is_def_eq(valTy, ty)`:
  refine kms_expBool_enter ?_
  rcases hRun2 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36,
    c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55,
    c56, c57, c58, c59, c60, c61, hm2⟩
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad valTy) rest rawBase
      rawOuter F_outer H1 ext1 ex1 mvEnv1 td1 mvTc1 le 0#32 mw2 :=
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
     c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39,
     c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58,
     c59, c60, c61, by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  refine hAd.2.2.2 hvtV hRvt1 hty1 hRtp1 hRun2w
    fun eqR H2 ext2 ex2 mvEnv2 td2 mvTc2 err2 m3 _ hle2 hRun3 => ?_
  have hle02 := kms_mask_trans hle1 hle2
  obtain ⟨Re2, hRe2⟩ := kms_run_errCell hRun3
  refine ⟨err2, Re2, hRe2, ?_⟩
  by_cases he2' : err2 ≠ 0#32
  · rw [ite_eq_left he2']; dsimp only; simp only [↓reduceIte]
    exact kms_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 =>
      hQ false _ H3 ext2 ex2 mvEnv2 td2 mvTc2 err2 m4 (kms_mask_trans hle02 hle3) hRun4
  · rw [ite_eq_right he2']; dsimp only
    by_cases hEq0 : eqR = 0#32
    · subst hEq0; simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte]
      exact kms_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 =>
        hQ false _ H3 ext2 ex2 mvEnv2 td2 mvTc2 err2 m4 (kms_mask_trans hle02 hle3) hRun4
    · simp only [ne_eq, hEq0, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
      exact kms_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 =>
        hQ true 0#32 H3 ext2 ex2 mvEnv2 td2 mvTc2 err2 m4 (kms_mask_trans hle02 hle3) hRun4
private theorem kms_run_err_zero_swap {ro : RoState} {rt blk envPtr envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_out : Mem 64 → Prop}
    {H1 : LkHeapMap} {ext1 : AllocMap} {ex1 : Bag} {mvEnv1 : BitVec 64}
    {td1 mvTc1 : LkDecodeTcStateData} {errO1 : BitVec 32} {m1 mOP mwP : Mem 64}
    (hRun1 : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE
      pAI pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      F_out H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 errO1 m1)
    (hmOP : (cell (t := i32) (opsRaw + 48#64) errO1 ⋆ Eq mOP) m1)
    (hmwPO : (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆ Eq mOP) mwP) :
    v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 0#32 mwP := by
  rcases hRun1 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35,
    c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53,
    c54, c55, c56, c57, c58, c59, c60, c61, hm1⟩
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36,
    c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54,
    c55, c56, c57, c58, c59, c60, c61, ?_⟩
  have hOrig : (cell (t := i32) (opsRaw + 48#64) errO1 ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
       td1.mem (H1, ext1) stRaw rt 0#64 envPtr ⋆ mvTc1.mem (H1, ext1) blk rt 0#64 mvEnv1 ⋆
       lkEnvLiveMemVerCov H1 R_env envPtr envVer lkenv ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 c37 c38 c39 ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) c40 c41 c42 c43 c44 c45 c46 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec c47 c48 c49 c50 c51 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) c52 c53 c54 c55 c56 c57 c58 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64)
         (blk + 624#64) 0#64 0#64 0#64 c59 c60 c61 ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
       array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))
      m1 := by unfold lkAddDeclTcOpsMem at hm1; fperm hm1
  obtain ⟨m1a, m2a, hu1a, hd1a, hCa, hRa⟩ := sep_iff.mp hOrig
  obtain ⟨m1b, m2b, hu1b, hd1b, hCb', rfl⟩ := sep_iff.mp hmOP
  have hCe : m1a = m1b := hCa.symm.trans hCb'; subst hCe
  have hRe : m2a = mOP := by
    apply ExtHashMap.ext_getElem?; intro k
    have hU := congrArg (·[k]?) (hu1a.trans hu1b.symm)
    have hI1 := congrArg (·[k]?) hd1a; have hI2 := congrArg (·[k]?) hd1b
    simp only [ExtHashMap.union_eq, ExtHashMap.inter_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hU hI1 hI2
    cases hk : m1a[k]? with
    | none => simpa [hk] using hU
    | some _ =>
      rw [hk] at hI1 hI2
      have h1 : k ∉ m2a := fun h => by rw [ite_eq_left h] at hI1; cases hI1
      have h2 : k ∉ mOP := fun h => by rw [ite_eq_left h] at hI2; cases hI2
      rw [ExtHashMap.getElem?_eq_none h1, ExtHashMap.getElem?_eq_none h2]
  subst hRe
  have hNew := sep_mono_r (fun _ h => h ▸ hRa) hmwPO
  unfold lkAddDeclTcOpsMem; fperm hNew


public section

/-! ## 3. Live Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `sfEnvAddDecl0Spec` (`ax`/`defn`/`thm`) -/

/-- **Live Mode-V Kissat (`hooks = blk + 400#64 ≠ 0#64`) Aligned `sfEnvAddDecl0Spec`
(`sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm`):**
constructively discharges `sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
(fun _ _ => True) (fun _ _ _ _ => False)` for ALL `3` TC-checked non-inductive declaration kinds
(`axDecl`, `defnDecl`, `thmDecl`) directly from `v2AdMvKissatRunMem` +
`v2AdMvKissat_4adapters_Γ1b_uncond` + `TcSoundOpsBCast` +
`sfV2KissatMv_zoneEnvCore_to_storeConst0Spec`! -/
theorem sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γbase) (hΨm : CodeSpecMono Ψ_ad)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH declPtr : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {decl : LkDecl} {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {okVal : List Nat → Prop}
    {m3 : Mem 64}
    (addrs : LkTcCallbackAddrs)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpESNe : pES ≠ 0#64)
    (hpDENe : pDE ≠ 0#64)
    (hKind : (∃ av, decl = .axDecl av) ∨ (∃ dv, decl = .defnDecl dv) ∨ (∃ tv, decl = .thmDecl tv))
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hEnvEd : sfSafeEnvInv (H2, ext) envPtr ed)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hDecl : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hTcOps : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
      addrs Ψ_ad lkenv envPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3) :
    sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  let F_out : Mem 64 → Prop :=
    (if ed.cap = 0#64 then emp
     else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
       (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
    (blk + 400#64) ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw opsRaw RoFrame
  have hup0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3 := fun _ => by
    obtain ⟨R_ed, hEdM⟩ := hEdAtM
    exact ed.upEnv_zero (by fperm hEdM)
  refine ⟨hup0, ?_⟩
  have hinv0 : LkLiveHeapInv rt H2 m3 := by
    rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hm⟩
    exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  have hrtNe : rt ≠ 0#64 := hRun.2.2.1
  have henvNe : envPtr ≠ 0#64 := hRun.2.2.2.1
  have hAd := v2AdMvKissat_4adapters_Γ1b_uncond (rt := rt) (blk := blk) (envRaw := envPtr)
    (envVer := ed.ver) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk)
    (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec)
    (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (lkenv := lkenv) (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest)
    (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_out)
    api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad Γbase hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc
    hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
    hMkLit hB hCb0 hCb hΨAd
  refine kms_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rcases hKind with ⟨av, rfl⟩ | ⟨dv, rfl⟩ | ⟨tv, rfl⟩
  · -- `axDecl`
    rcases hDecl with ⟨vp, hc0, cvp, hc1, hcv⟩
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hc0.1⟩⟩)]
    refine kms_spec_to_lkCps (kms_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
    refine kms_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine kms_spec_to_lkCps (kms_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine kms_spec_to_lkCps (kms_liveCtor_ctorGet0 hinv0 hc1 ?_)
    refine kms_spec_to_lkCps (kms_liveCtor_scalarU8 hinv0 hc1 ?_)
    rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
    have hRvp : HeapReach H2 (rcSupp R_env) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (rcSupp R_env) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
      (TwoZoneReach.root hRootDecl) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    have hCv0 := kms_checkConstantVal0_step (Q := fun _ _ => True) api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad
      Γbase hnd hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr
      hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hB hCb0 hCb
      hΨAd hopsNe hpChkNe hpESNe hEnvEd hEdBag hEdAtM hcv hRcv hRun fun _ _ _ _ _ _ _ _ _ _ _ _ =>
        trivial
    have hCvZ := sfLeanCheckConstantValRealSpec_castB_sound_zone hnd okVal hKmF hOpsAl hcv hRcvR
      hTcOps hLvlB hZone3 hCv0
    refine kms_expVoid_enter (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic
      _ _ _ _ _ _ hCvZ ?_)
    rintro ⟨ok1, err1, ⟨⟩⟩ m1 ⟨_, _, hres1⟩
    cases ok1
    · simp only [↓reduceIte]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨_, _, _, hEnv1, _⟩ := hres1 rfl
      exact kms_spec_to_lkCps (sfV2KissatMv_zoneEnvCore_to_storeConst0Spec (ci := .axInfo av) hrtNe
        ⟨vp, hc0, cvp, hc1, hcv⟩ hRootDecl hEnv1)
  · -- `defnDecl`
    rcases hDecl with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhi, hall⟩
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hc0.1⟩⟩)]
    refine kms_spec_to_lkCps (kms_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    refine kms_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine kms_spec_to_lkCps (kms_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    refine kms_spec_to_lkCps (kms_liveCtor_ctorGet0 hinv0 hc1 ?_)
    refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
    refine kms_spec_to_lkCps (kms_liveCtor_scalarU8 hinv0 hc1 ?_)
    rw [hGate.1]; simp only [LkDefSafety.toU8,
      show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hRvp : HeapReach H2 (rcSupp R_env) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (rcSupp R_env) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H2 (rcSupp R_env) valp := TwoZoneReach.step hRvp
      (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRvpR : HeapReach H2 Roots vp :=
      TwoZoneReach.step (TwoZoneReach.root hRootDecl) (Or.inl ⟨1, [vp], [], hc0,
        List.mem_cons_self⟩)
    have hRcvR : HeapReach H2 Roots cvp :=
      TwoZoneReach.step hRvpR (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    have hRvalR : HeapReach H2 Roots valp := TwoZoneReach.step hRvpR
      (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    let Qrun1 : Post [.bool, i32] := fun _ m1 =>
      ∃ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1,
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H2) (rcSupp R_env))
          (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H1) ∧
        v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
          H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 err1 m1
    have hCv0 := kms_checkConstantVal0_step (Q := Qrun1) api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad
      Γbase hnd hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr
      hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hB hCb0 hCb
      hΨAd hopsNe hpChkNe hpESNe hEnvEd hEdBag hEdAtM hcv hRcv hRun
      fun _ _ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 _ hle1 hRun1 =>
        ⟨H1, ext1, ex1, mvEnv1, td1, mvTc1, err1, hle1, hRun1⟩
    have hCvZ := sfLeanCheckConstantValRealSpec_castB_sound_zone hnd okVal hKmF hOpsAl hcv hRcvR
      hTcOps (fun us hl hok => (hLvlB us hl hok).1) hZone3 hCv0
    refine kms_expVoid_enter (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic
      _ _ _ _ _ _ hCvZ ?_)
    rintro ⟨ok1, err1, ⟨⟩⟩ m1 ⟨⟨H1, ext1, ex1, mvEnv1, td1, mvTc1, errO1, hle1, hRun1⟩, _, hres1⟩
    cases ok1
    · simp only [↓reduceIte]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨_, hnd1, _, hEnv1, ty', u, htrTy, _, _, hHasTy⟩ := hres1 rfl
      rcases hcv with ⟨np0, lp0, tp0, hcCv, hnm0, hlps0, hty0⟩
      have hcv1 : dv.toConstantVal.Realizes H1 LkPersistMap.empty cvp :=
        ⟨np0, lp0, tp0, kms_mask_liveCtor hle1 hRcv hcCv,
         liveNameIn_mask_iff.mp (liveNameIn_mono_on hle1 (heapClosed_reach _ _)
           (heapReach_mask_iff.mpr (TwoZoneReach.step hRcv
             (Or.inl ⟨0, [np0, lp0, tp0], [], hcCv, List.mem_cons_self⟩)))
           (liveNameIn_mask_iff.mpr hnm0)),
         kms_mask_liveLps hle1 (TwoZoneReach.step hRcv
           (Or.inl ⟨0, [np0, lp0, tp0], [], hcCv,
             List.mem_cons_of_mem _ List.mem_cons_self⟩)) hlps0,
         kms_mask_liveExpr hle1 (TwoZoneReach.step hRcv
           (Or.inl ⟨0, [np0, lp0, tp0], [], hcCv,
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)) hty0⟩
      have hV0 := kms_checkValHasType0_step (Q := fun _ _ => True) api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad
        Γbase hnd hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr
        hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hB hCb0 hCb
        hΨAd hopsNe hpChkNe hpDENe hcv1 (kms_mask_reach hle1 hRcv)
        (kms_mask_liveExpr hle1 hRval hval) (kms_mask_reach hle1 hRval) hRun1
        fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      have hVZ := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := 0#64) hnd okVal hKmF
        hOpsAl ⟨np0, lp0, tp0, hcCv, hnm0, hlps0, hty0⟩ hRcvR hTcOps hnd1 htrTy hHasTy
        (fun us hl hok => (hLvlB us hl hok).2) hEnv1 (kms_zone_denExpr hEnv1 hRvalR hval) hV0
      refine kms_expVoid_enter (sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVZ ?_)
      rintro ⟨ok2, err2, ⟨⟩⟩ m2 ⟨_, _, hres2⟩
      cases ok2
      · simp only [↓reduceIte]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hEnv2, _⟩ := hres2 rfl
        exact kms_spec_to_lkCps (sfV2KissatMv_zoneEnvCore_to_storeConst0Spec (ci := .defnInfo dv)
          hrtNe ⟨vp, hc0, cvp, valp, hp, ap, hc1, ⟨np0, lp0, tp0, hcCv, hnm0, hlps0, hty0⟩, hval,
            hhi, hall⟩ hRootDecl hEnv2)
  · -- `thmDecl`
    rcases hDecl with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hc0.1⟩⟩)]
    refine kms_spec_to_lkCps (kms_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
      show (2#32 : BitVec 32) ≠ 0#32 by decide,
      show (2#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte]
    refine kms_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine kms_spec_to_lkCps (kms_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hopsNe]
    have hIpCell : ∃ R, (cell64 (opsRaw + 16#64) pIP ⋆ R) m3 := by
      rcases hZone3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSep⟩
      rw [hAddrs.2.2.1] at hSep; unfold lkAddDeclTcOpsMem at hSep; exact ⟨_, by fperm hSep⟩
    obtain ⟨Rip, hRip⟩ := hIpCell
    refine ⟨pIP, Rip, hRip, ?_⟩
    by_cases hip0 : pIP = 0#64
    · rw [ite_eq_left hip0]; trivial
    rw [ite_eq_right hip0]
    refine kms_spec_to_lkCps (kms_liveCtor_ctorGet0 hinv0 hc1 ?_)
    rcases tv with ⟨⟨nm, lps, ty⟩, val, all⟩
    rcases hcv with ⟨np0, lp0, tp0, hcvC, hnm0, hlps0, hty0⟩
    refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
    refine kms_spec_to_lkCps (kms_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
    have hRvp : HeapReach H2 (rcSupp R_env) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (rcSupp R_env) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H2 (rcSupp R_env) valp := TwoZoneReach.step hRvp
      (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRtp : HeapReach H2 (rcSupp R_env) tp0 := TwoZoneReach.step hRcv
      (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    have hRvpR : HeapReach H2 Roots vp :=
      TwoZoneReach.step (TwoZoneReach.root hRootDecl) (Or.inl ⟨2, [vp], [], hc0,
        List.mem_cons_self⟩)
    have hRcvR : HeapReach H2 Roots cvp :=
      TwoZoneReach.step hRvpR (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
    have hRvalR : HeapReach H2 Roots valp := TwoZoneReach.step hRvpR
      (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRtpR : HeapReach H2 Roots tp0 := TwoZoneReach.step hRcvR
      (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    let Qrun1 : Post [.bool, i32] := fun _ m1 =>
      ∃ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1,
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H2) (rcSupp R_env))
          (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H1) ∧
        v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
          H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 err1 m1
    have hCv0 := kms_checkConstantVal0_step (cv := ⟨nm, lps, ty⟩) (Q := Qrun1) api ro Ψ_inner
      Ψ_tc Ψ1b Ψ_ad Γbase hnd hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3
      hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit
      hB hCb0 hCb hΨAd hopsNe hpChkNe hpESNe hEnvEd hEdBag hEdAtM
      ⟨np0, lp0, tp0, hcvC, hnm0, hlps0, hty0⟩ hRcv hRun
      fun _ _ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 _ hle1 hRun1 =>
        ⟨H1, ext1, ex1, mvEnv1, td1, mvTc1, err1, hle1, hRun1⟩
    have hCvZ := sfLeanCheckConstantValRealSpec_castB_sound_zone hnd okVal hKmF hOpsAl
      ⟨np0, lp0, tp0, hcvC, hnm0, hlps0, hty0⟩ hRcvR hTcOps (fun us hl hok => (hLvlB us hl hok).1)
      hZone3 hCv0
    refine kms_expVoid_enter (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic
      _ _ _ _ _ _ hCvZ ?_)
    rintro ⟨ok1, err1, ⟨⟩⟩ m1 ⟨⟨H1, ext1, ex1, mvEnv1, td1, mvTc1, errO1, hle1, hRun1⟩, _, hres1⟩
    cases ok1
    · simp only [↓reduceIte]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨_, hnd1, hLcTy, hEnv1, ty', u, htrTy, _, _, hHasTy⟩ := hres1 rfl
      -- Call `is_prop(ty)`:
      refine kms_expBool_enter ?_
      have hm1_ex : ∃ R, ((cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 40#64) ctxRaw) ⋆
          cell (t := i32) (opsRaw + 48#64) errO1 ⋆ R) m1 := by
        rcases hRun1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, hm1⟩
        unfold lkAddDeclTcOpsMem at hm1; exact ⟨_, by fperm hm1⟩
      obtain ⟨R1p, hm1p⟩ := hm1_ex
      obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame
        (P := cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 40#64) ctxRaw)
        (fun a b ha hb => by
          obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
          obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
          rw [← hua, ← hub, ha1.symm.trans hb1, ha2.symm.trans hb2]) hm1p
      refine ⟨pIP, ctxRaw, errO1, Eq mRP, by simpa only [sep_assoc] using hmPT,
        fun mwP hmwP => ?_⟩
      obtain ⟨_, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
      have hEnvW := kms_zone_err_zero_stable hEnv1 hmOP hmwPO
      have hRun1w := kms_run_err_zero_swap hRun1 hmOP hmwPO
      have hRtp1 : HeapReach H1 (rcSupp (rcFull R_env R_ad)) tp0 :=
        heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at *; omega)
          (kms_mask_reach hle1 hRtp)
      have hCallRun := hAd.2.2.1 (safety := 1#32) (kms_mask_liveExpr hle1 hRtp hty0) hRtp1 hRun1w
        (Q := fun (rP, ()) m2 =>
          ∃ H3 ext3 ex3 mvEnv3 td3 mvTc3 err3,
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env))
              (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H3) ∧
            v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
              F_out H3 ext3 ex3 mvEnv3 td3 mvTc3 0#32 err3 m2)
        fun _ H3 ext3 ex3 mvEnv3 td3 mvTc3 err3 _ _ hle2 hRun2 =>
          ⟨H3, ext3, ex3, mvEnv3, td3, mvTc3, err3, hle2, hRun2⟩
      have hCallBoth := hTcOps.is_prop_cast hEnvW (kms_zone_denExpr hEnvW hRtpR hty0) hLcTy htrTy
        hHasTy (hAddrs.2.2.1 ▸ hAddrs.2.2.2.2.2 ▸ hCallRun)
      refine hΨm _ _ _ _ _ _ _ (hAddrs.2.2.1 ▸ hAddrs.2.2.2.2.2 ▸ hCallBoth) ?_
      rintro ⟨rP, ⟨⟩⟩ m2 ⟨⟨H3, ext3, ex3, mvEnv3, td3, mvTc3, err3, hle2, hRun2⟩, hSP'⟩
      obtain ⟨Re3, hRe3⟩ := kms_run_errCell hRun2
      refine ⟨err3, Re3, hRe3, ?_⟩
      by_cases he3 : err3 ≠ 0#32
      · rw [ite_eq_left he3]; dsimp only; simp only [↓reduceIte]
      rw [ite_eq_right he3]; have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30
      by_cases hrP : rP = 0#32
      · subst hrP; dsimp only
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte]
      dsimp only
      simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hPropTy, hEnv2, _⟩ := hSP' ⟨Re3, hRe3⟩ hrP
      have hle02 := kms_mask_trans hle1 hle2
      have hcv2 : LkConstantVal.Realizes H3 LkPersistMap.empty ⟨nm, lps, ty⟩ cvp :=
        ⟨np0, lp0, tp0, kms_mask_liveCtor hle02 hRcv hcvC,
         liveNameIn_mask_iff.mp (liveNameIn_mono_on hle02 (heapClosed_reach _ _)
           (heapReach_mask_iff.mpr (TwoZoneReach.step hRcv
             (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC, List.mem_cons_self⟩)))
           (liveNameIn_mask_iff.mpr hnm0)),
         kms_mask_liveLps hle02 (TwoZoneReach.step hRcv
           (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC, List.mem_cons_of_mem _ List.mem_cons_self⟩))
           hlps0,
         kms_mask_liveExpr hle02 hRtp hty0⟩
      have hV0 := kms_checkValHasType0_step (Q := fun _ _ => True) api ro Ψ_inner Ψ_tc Ψ1b Ψ_ad
        Γbase hnd hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr
        hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hB hCb0 hCb
        hΨAd hopsNe hpChkNe hpDENe hcv2 (kms_mask_reach hle02 hRcv)
        (kms_mask_liveExpr hle02 hRval hval) (kms_mask_reach hle02 hRval) hRun2
        fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      have hVZ := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := 0#64) (u := .zero) hnd
        okVal hKmF hOpsAl ⟨np0, lp0, tp0, hcvC, hnm0, hlps0, hty0⟩ hRcvR hTcOps hnd1 htrTy
        (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
        (fun us hl hok => (hLvlB us hl hok).2) hEnv2 (kms_zone_denExpr hEnv2 hRvalR hval) hV0
      refine kms_expVoid_enter (sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVZ ?_)
      rintro ⟨ok2, err2, ⟨⟩⟩ m4 ⟨_, _, hres2⟩
      cases ok2
      · simp only [↓reduceIte]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hEnv3, _⟩ := hres2 rfl
        exact kms_spec_to_lkCps (sfV2KissatMv_zoneEnvCore_to_storeConst0Spec
          (ci := .thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) hrtNe
          ⟨vp, hc0, cvp, valp, ap, hc1, ⟨np0, lp0, tp0, hcvC, hnm0, hlps0, hty0⟩, hval, hall⟩
          hRootDecl hEnv3)

end

#assert_std3 sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndAddDecl
