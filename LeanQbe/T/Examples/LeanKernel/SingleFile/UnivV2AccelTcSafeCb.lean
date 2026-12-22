/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Unified Accelerator Callback & Live `lk_tc_accel_dispatch` Total Safety
(`SingleFile/UnivV2AccelTcSafeCb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for:

1. **V2 Mode-V Callback (`lkSfV2ModeVCb_total_safe`)** over `SfV2AccelCtxInv` supporting BOTH
   `CoreVM` AND any verified `JitWpX64` safe executor.
2. **V2 4-Arg NativeBin Callback (`lkSfV2NativeBinCb_total_safe`)** on `[bvSolveVerifiedBin]`
   over `SfV2AccelCtxInv` (`nbCtx = nbTrig + 56#64`) reusing MR 116 + MR 119 + Kissat!
3. **Unified `lk_sf_v2_accel_cb` (`lkSfV2AccelCb_total_safe`)** composing 4-arg NB → 5-arg NB →
   Mode-V/JIT inside `sfV2AccelCbEnv ro Ψ Γbase` over `SfV2AccelCtxInv`.
4. **Live-Hook `lk_cpp0_try_reduce_accel_gated` & `lk_tc_accel_dispatch` over `SfV2AccelExtInv`:**
   - `SfV2MemSafeAccelReachExtEnvOk`, `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok`,
     `lkTcAccelDispatch_v2_reachExtEnv_ok`, AND direct MR 128 `SfMemSafeAccelReachExtOk` bridge
     `sfMemSafeAccelReachExtOk_v2Ext_of_cb`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp (lkTcAccelDispatchSpec lk_tc_accel_dispatch_wpRoInd)
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Decode Kernel KernelV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinWp
open NativeBinMulti KissatWitness UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase FullWpL2Plain
open UnivSafeAddIndGlueProofGate (SfDeqAfterChkSafe)
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBuilders UnivSafeSnapPrepBase
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeGate2 UnivModeVRootedCbSafeGate4
open UnivModeVRootedCbSafeKissat UnivModeVRootedCbSafeTop
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec lkSfVerifyEnvPinnedRealSpec_mono)
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivMpzBoundLeBase UnivMpzBoundLePart3a
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeCbCoreVm
open UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeCbModes UnivV2AccelTcSafeCbGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeCb leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem cb_subMem_of_sep {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ m1, P m1 := let ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp h; ⟨m1, h1⟩

private theorem cb_cell64_det {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem cb_cell64_disj {a b v1 v2 : BitVec 64} {m : Mem 64}
    (h : ∃ R, (cell64 a v1 ⋆ cell64 b v2 ⋆ R) m) :
    ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  obtain ⟨R, hm⟩ := h
  intro i hi j hj heq
  obtain ⟨m1, m23, _, hd123, h1, h23⟩ := sep_iff.mp (by fperm hm :
    (cell64 a v1 ⋆ (cell64 b v2 ⋆ R)) m)
  obtain ⟨m2, _, hu23, _, h2, _⟩ := sep_iff.mp h23
  change (Int.toBytes 8 (toBits i64 v1).toInt).At a = m1 at h1
  change (Int.toBytes 8 (toBits i64 v2).toInt).At b = m2 at h2
  subst h1 h2
  have h1m : a + BitVec.ofNat 64 i ∈ (Int.toBytes 8 (toBits i64 v1).toInt).At a :=
    (mem_At_iff _ _ _).mpr ⟨i, by rw [Int.toBytes_length]; exact hi, rfl⟩
  have h2m : b + BitVec.ofNat 64 j ∈ (Int.toBytes 8 (toBits i64 v2).toInt).At b :=
    (mem_At_iff _ _ _).mpr ⟨j, by rw [Int.toBytes_length]; exact hj, rfl⟩
  rw [← heq] at h2m
  have h23m : a + BitVec.ofNat 64 i ∈ m23 := by
    rw [← hu23, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h2m
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd123 _)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1m, h23m⟩)

private theorem cb_array64_get : ∀ {xs : List (BitVec 64)} {p : BitVec 64} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length), i * 8 < 2 ^ 64 → (array64 p xs ⋆ R) m →
    ∃ R', (cell64 (p + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ R') m
  | [], _, _, _, _, hi, _, _ => nomatch hi
  | _ :: _, _, 0, _, _, _, _, hm => by
    simp only [array64, BitVec.ofNat_eq_ofNat, BitVec.zero_mul, BitVec.add_zero] at hm ⊢
    exact ⟨_, by fperm hm⟩
  | _ :: xs, p, k + 1, _, _, hi, hfit, hm => by
    simp only [array64] at hm
    obtain ⟨R', h'⟩ := cb_array64_get (xs := xs) (p := p + 8#64) (i := k)
      (Nat.lt_of_succ_lt_succ hi) (by omega) (by fperm hm)
    have hEq : p + 8#64 + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (k + 1) * 8#64 := by
      have hk : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
      rw [hk, BitVec.add_mul, BitVec.one_mul]; bv_omega
    rw [hEq] at h'; exact ⟨R', h'⟩

private theorem cb_nb_tableMem_unpack1 {ro : RoState} {tbl : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ R) m) :
    ∃ (ent : NativeBinEntryVal) (trigBs : List UInt8),
      ro.codeAddr bvSolveVerifiedBin.fn = some ent.fnPtr ∧
      ent.maxWork = BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap ∧
      ent.outLen = 0#64 ∧
      (cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
       cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs ⋆ R) m ∧
      ∀ (R' : Mem 64 → Prop) (m' : Mem 64),
        (cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
         cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
         cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
         bytes ent.trigPtr trigBs ⋆ R') m' →
        (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ R') m' := by
  obtain ⟨mT, mR, hu, hd, ⟨hLenLe, entries, hEntL, hEntOk, hmT⟩, hR⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨hAddr, hMaxW, hOut0, hTrigL, hTrigLt⟩ := hEntOk 0 (by decide) (by simp)
  have hUnp : (cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
      cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
      cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
      bytes ent.trigPtr trigBs ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mT, mR, hu, hd, hmT, hR⟩
    simp only [List.map, lkSfNativeBinTableMem, SfNativeBinTrigsMem, lkSfNativeBinEntryMem,
      sep_emp, BitVec.zero_mul, BitVec.add_zero] at h0 ⊢
    framecalc using h0
  refine ⟨ent, trigBs, hAddr, hMaxW, hOut0, hUnp, fun R' m' hm' => ?_⟩
  have hRe : ((lkSfNativeBinTableMem tbl [ent] ⋆ SfNativeBinTrigsMem [(ent, trigBs)]) ⋆ R') m' := by
    simp only [lkSfNativeBinTableMem, SfNativeBinTrigsMem, lkSfNativeBinEntryMem, sep_emp,
      BitVec.zero_mul, BitVec.add_zero] at hm' ⊢
    framecalc using hm'
  exact sep_mono (P := lkSfNativeBinTableMem tbl [ent] ⋆ SfNativeBinTrigsMem [(ent, trigBs)])
    (P' := SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl)
    (fun _ hx => ⟨hLenLe, [(ent, trigBs)], rfl, fun i hi _ => by
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; exact ⟨hAddr, hMaxW, hOut0, hTrigL, hTrigLt⟩, hx⟩) hRe

private theorem cb_sfPropOom_wctx {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ R) m)
    (hK : ∀ m', (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
      uc pi cpi cenv cver ⋆ R) m' → K m') :
    sfPropOomToWctx wctx 15#32 m K := by
  refine sfPropOomToWctx_from_zero hm fun m' hm' => ?_
  simp only [↓reduceIte] at hm'; exact hK m' hm'

private theorem cb_den_app_not_scalar {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {f a : LkExpr} {R : Mem 64 → Prop} {m : Mem 64}
    (_hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hden : lkDecodeModel.den st p (.expr (.app f a))) : isTaggedScalar p = false :=
  (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hden.2).2.1

private theorem cb_bagOfEnvSlots_cinfo_pos : ∀ {ss : List LkEnvSlot} {s : LkEnvSlot},
    s ∈ ss → (s.state &&& 3#64) = 1#64 → 0 < bagOfEnvSlots ss s.cinfo
  | [], _, h, _ => nomatch h
  | x :: xs, s, hmem, hu => by
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [ite_eq_left hu]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos s.cinfo))
    · have ih := cb_bagOfEnvSlots_cinfo_pos htl hu
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right ih)
      · rw [ite_eq_right hx]; exact ih

private theorem cb_liveCInfoIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci <;> (rcases h with ⟨_, hc, _⟩; exact hc.1)

private theorem cb_fp_mono {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq) :
    SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec
      (lkCinfoCValFieldSpec 1) (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq) := by
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨ et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
    dsimp only [lkObjTagSpec] at h ⊢; by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht4] at h2 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hu1] at h3 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h3 fun ⟨nm, ⟨⟩⟩ m4 h4 => ?_
  refine scCps_mono lkEnvFindCleanCinfoSpec_mono h4 fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hci] at h5 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases hl1 : lps ≠ 1#64; · rw [ite_eq_left hl1] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right hl1] at h6 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
  refine scCps_mono lkScFastAppLitEqRoSpec_mono h7 fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hfe] at h8 ⊢
  by_cases hrt0 : rt0 = 0#64; · rw [ite_eq_left hrt0] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hrt0] at h8 ⊢
  exact scCps_mono hEqM h8 fun ⟨eq, ⟨⟩⟩ m9 h9 => hi _ _ h9

public section

/-- Preservation of `sfEnvDepthOk` across any heap step preserving `envData.bag`
(and `qi`/`upGen` updates). -/
theorem sfV2EnvDepthOk_preserve {st st' : DecodeSt} {envP : BitVec 64}
    {envData : LkDecodeEnvData}
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hDep : sfEnvDepthOk st envData) (hwf' : LkHeapWf st'.1)
    (hPres : ∀ q v, 0 < envData.bag q → lkDecodeModel.den st q v → lkDecodeModel.den st' q v) :
    sfEnvDepthOk st' envData := by
  intro hes s hs hu ci hci'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
  obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd s hs hu
  have hBagC : 0 < envData.bag s.cinfo := by
    unfold LkDecodeEnvData.bag; exact cb_bagOfEnvSlots_cinfo_pos hs hu
  have hci0' : LiveCInfoIn st'.1 s.cinfo ci0 :=
    (hPres s.cinfo (.cinfo ci0) hBagC ⟨cb_liveCInfoIn_ne_zero hci0, hci0⟩).2
  rw [liveCInfoIn_func hwf' hci' hci0']
  exact hDep hes s hs hu ci0 hci0

private theorem cb_env_depth_of_eq {st : DecodeSt} {envData envData' : LkDecodeEnvData}
    (hDep : sfEnvDepthOk st envData)
    (hEq : envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) :
    sfEnvDepthOk st envData' := by
  rcases hEq with rfl | ⟨_, _, rfl⟩ <;> exact hDep

private theorem cb_env_mvTc_mono_mem {st' st'' : DecodeSt} {envP tcSt rt mvEnv : BitVec 64}
    {envData1 : LkDecodeEnvData} {mvTc' : LkDecodeTcStateData} {R : Mem 64 → Prop} {m : Mem 64}
    (hgl : ∀ q sz tk, lkDecodeModel.rawLive st' q sz tk → lkDecodeModel.rawLive st'' q sz tk)
    (hm : (envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv ⋆ R) m) :
    (envData1.mem st'' envP ⋆ mvTc'.mem st'' tcSt rt 0#64 mvEnv ⋆ R) m := by
  have h1 : (envData1.mem st'' envP ⋆ (mvTc'.mem st' tcSt rt 0#64 mvEnv ⋆ R)) m :=
    sep_mono (P := envData1.mem st' envP) (fun _ h => envMem_mono_gl hgl h) (by fperm hm)
  have h2 : (mvTc'.mem st'' tcSt rt 0#64 mvEnv ⋆ (envData1.mem st'' envP ⋆ R)) m :=
    sep_mono (P := mvTc'.mem st' tcSt rt 0#64 mvEnv) (fun _ h => tcMem_mono_gl hgl h) (by fperm h1)
  fperm h2

private theorem cb_nb_codeSpec_mono (ro : RoState) :
    ∀ p a b xs m0 P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') →
      lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m0 P1 E1 →
      lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m0 P2 E2 := by
  intro p a b xs m0 P1 P2 E1 E2 hP _ h
  rcases h with ⟨bin, hmem, ha, hb, haddr, hwp⟩
  refine ⟨bin, hmem, ha, hb, haddr, ?_⟩
  subst ha hb; rcases xs with ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩
  rcases hwp with ⟨b0, b1, wc, hw, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm0, hk⟩
  exact ⟨b0, b1, wc, hw, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm0,
    fun m' hm' => hP _ m' (hk m' hm')⟩

private theorem cb_natFromU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt0, n0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n0.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨a, b, c, d, hm0, hk⟩
    exact ⟨a, b, c, d, hm0, fun p m' ho => hi _ _ (hk p m' ho)⟩

private theorem cb_decExprMkApp_mono : SpecMono lkDecExprMkAppSpec := by
  rintro ⟨rt0, f0, a0, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨st0, rs, fE, aE, outV, R, hRel, hf, ha, hm0, hoom, hok⟩ hi
  exact ⟨st0, rs, fE, aE, outV, R, hRel, hf, ha, hm0,
    fun st' ex' m' hp hm' => hi _ _ (hoom st' ex' m' hp hm'),
    fun res st' m' hr hp hd hm' => hi _ _ (hok res st' m' hr hp hd hm')⟩

private theorem cb_modeV_postCheckProof
    {ro : RoState} {bins : List VerifiedNativeBin} {Ψ : CodeSpecEnv}
    {rt wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi kind' t1 : BitVec 32}
    {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pN iN sL fu pf u8 u9 u10 u11 u12 mvEnv' : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData envData1 : LkDecodeEnvData} {mvTc' : LkDecodeTcStateData}
    {st st' : DecodeSt} {roots ex' : Bag} {F_nb F : Mem 64 → Prop}
    {progNat inBufNat : Nat} {prfOk : BitVec 32} {werr' : BitVec 32}
    {m4 : Mem 64} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64) (hpm0 : pm ≠ 0#64)
    (hroNz : kind' = 2#32 → roH ≠ 0#64) (hbg1 : envData1.bag = envData.bag)
    (hSlot1 : mctx + 64#64 ≠ 0#64) (hSlot2 : mctx + 72#64 ≠ 0#64)
    (hJitExec : ∀ (pN' iN' sL' : BitVec 64) (nP nI : Nat) (stJ : DecodeSt) (rootsJ : Bag)
        (F_exec : Mem 64 → Prop) (m0 : Mem 64) (K : Post [i32]),
      rt ≠ 0#64 → lkDecodeModel.den stJ pN' (.nat nP) → lkDecodeModel.den stJ iN' (.nat nI) →
      (lkDecodeModel.inv rt stJ rootsJ ⋆
       cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F_exec) m0 →
      (∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st1 : DecodeSt) (ex1 : Bag) (m1 : Mem 64),
        LkDecodePreservesOn stJ st1 rootsJ (fun _ => True) →
        (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st1 rcN (.nat nR)) →
        (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st1 bufN (.nat nB)) →
        (lkDecodeModel.inv rt st1
            (bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
              (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) rootsJ))) ⋆
         cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F_exec) m1 →
        K (ret, ()) m1) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN', iN', sL', mctx + 64#64, mctx + 72#64, ()) m0 K (fun _ _ _ _ => False))
    (hDen0 : ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM)
    (hRoots0 : SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords roots)
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1)
    (hEnvDep1 : sfEnvDepthOk st envData1)
    (hprR' : LkDecodePreservesOn st st' (bagAdd envData1.bag roots)
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨
          ∀ mF, (lkSfHookCfgMem hkCfg rsl ev pins np ⋆ univPinArrayMem pins pes ⋆ F_nb ⋆ F) mF →
            q ∈ mF))
    (hEnvS' : UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData1)
    (hMvSafe' : UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt mvEnv' mvTc')
    (hPrfOk : prfOk ≠ 0#32 →
      werr' = 0#32 ∧
      lkDecodeModel.den st' pN (.nat progNat) ∧
      lkDecodeModel.den st' iN (.nat inBufNat))
    (hRepackCtx : ∀ (t0' : BitVec 32) (t2' t3' t4' t5' t6' u8' u9' mvEnvX : BitVec 64)
        (mvTcX : LkDecodeTcStateData) (stX : DecodeSt) (R_rest : Mem 64 → Prop) (mX : Mem 64),
      (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den stX q v) →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv stX tcSt mvEnvX mvTcX →
      (mvTcX.mem stX tcSt rt 0#64 mvEnvX ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       lkSfWpTriggerMem mvTrig t0' t1 t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8' u9' u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ R_rest) mX →
      (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots stX mvTcX.bag ⋆
       R_rest) mX)
    (hRetZero : ∀ (werrX : BitVec 32) (envDX : LkDecodeEnvData) (stX : DecodeSt)
        (exX hBagX : Bag) (mX : Mem 64),
      LkDecodePreservesOn st stX roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv stX envP envDX ∧
        sfEnvDepthOk stX envDX ∧ envDX.bag = envData.bag) →
      (lkDecodeModel.inv rt stX
          (bagAdd exX (bagAdd (if envP = 0#64 then bagEmpty else envDX.bag)
            (bagAdd hBagX roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werrX
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envDX.mem stX envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots stX hBagX ⋆ F) mX →
      Q (0#64, ()) mX)
    (hOut : ∀ (rawR : BitVec 64) (werrX : BitVec 32) (envDX : LkDecodeEnvData)
        (stX : DecodeSt) (exX hBagX : Bag) (mX : Mem 64),
      LkDecodePreservesOn st stX roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv stX envP envDX ∧
        sfEnvDepthOk stX envDX ∧ envDX.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den stX rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werrX ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt stX
          (bagAdd exX (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envDX.bag) (bagAdd hBagX roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werrX
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envDX.mem stX envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots stX hBagX ⋆ F) mX →
      Q (rawR, ()) mX)
    (hm4 : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
        uc pi cpi cenv cver ⋆
      envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
      lkSfWpTriggerMem mvTrig kind' t1 pN iN sL fu pf ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      (lkSfHookCfgMem hkCfg rsl ev pins np ⋆ univPinArrayMem pins pes ⋆ F_nb ⋆ F)) m4) :
    (if prfOk = 0#32 then Q (0#64, ()) m4 else
      lkCps (lkSfModeVRunJitSpec Ψ lkDecReachSpec lkDecMkResOkSpec lkDecMkProdSpec)
        (rt, wctx, mctx, kind', ()) Q m4) := by
  have hpr' : LkDecodePreservesOn st st' roots
      (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hprR'.mono (fun _ h => bagAdd_pos_right h) fun q hq => by
      rcases hq with rfl | rfl | ⟨hne, rfl⟩ | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr fun _ hmPg => sep_mem_of_left (by fperm hmPg :
          (F ⋆ (lkSfHookCfgMem hkCfg rsl ev pins np ⋆ univPinArrayMem pins pes ⋆ F_nb)) _) hF))
  have hwf4 : LkHeapWf st'.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m4) (by framecalc using hm4)).2.2.1
  have hEnvDep' : sfEnvDepthOk st' envData1 :=
    sfV2EnvDepthOk_preserve hEnvStep1 hEnvDep1 hwf4
      (fun q v hq hd => hprR'.1 q v (bagAdd_pos_left hq) hd)
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := hRepackCtx kind' pN iN sL fu pf u8 u9 mvEnv' mvTc' st'
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData1.mem st' envP ⋆ F) m4 hpr'.1 hMvSafe'
      (by framecalc using hm4)
    exact hRetZero werr' envData1 st' ex' mvTc'.bag m4 hpr' (fun _ => ⟨hEnvS', hEnvDep', hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hpDen', hiDen'⟩ := hPrfOk hco
  have hDen' : ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDen0 hpr'.1 hRoots0.1
  have hPmOpt : ∃ pE : LkExpr, lkDecodeModel.den st' pm (.expr pE) ∧ 0 < roots pm ∧
      lkDataIsGround pE.data = true := by
    cases hpm : mvM.prodMkHead with
    | none => have h0 := hDen'.2.2.2.1; rw [hpm] at h0; exact absurd h0 hpm0
    | some pE =>
      have h1 := hDen'.2.2.2.1; rw [hpm] at h1
      have hrtP : 0 < roots pm := hRoots0.1 pm (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hpm0]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos _)))))
      exact ⟨pE, h1.2, hrtP, hMvMeta.2.2.2 pE hpm⟩
  obtain ⟨pE, hpEDen, hpERoot, hpEGnd⟩ := hPmOpt
  have hRoOpt : ∃ rE : LkExpr, kind' = 2#32 →
      lkDecodeModel.den st' roH (.expr rE) ∧ 0 < roots roH ∧ lkDataIsGround rE.data = true := by
    cases hro : mvM.resOkHead with
    | none =>
      exact ⟨.sort .zero, fun hk2 => by
        have h0 := hDen'.2.2.1; rw [hro] at h0; exact absurd h0 (hroNz hk2)⟩
    | some rE =>
      refine ⟨rE, fun hk2 => ?_⟩
      have h1 := hDen'.2.2.1; rw [hro] at h1
      have hrtR : 0 < roots roH := hRoots0.1 roH (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero (hroNz hk2)]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))))
      exact ⟨h1.2, hrtR, hMvMeta.2.2.1 rE hro⟩
  obtain ⟨rE, hrEInfo⟩ := hRoOpt
  have hmJit : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
      cell64 (mctx + 16#64) mvTrig ⋆ cell64 (mctx + 24#64) roH ⋆ cell64 (mctx + 32#64) pm ⋆
      cell64 (mctx + 56#64) pExec ⋆ cell64 (mctx + 64#64) u8 ⋆ cell64 (mctx + 72#64) u9 ⋆
      cell64 (mvTrig + 8#64) pN ⋆ cell64 (mvTrig + 16#64) iN ⋆ cell64 (mvTrig + 24#64) sL ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
       lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       cell (t := i32) mvTrig kind' ⋆ cell (t := i32) (mvTrig + 4#64) t1 ⋆
       cell64 (mvTrig + 32#64) fu ⋆ cell64 (mvTrig + 40#64) pf ⋆
       cell64 mctx tcSt ⋆ cell64 (mctx + 8#64) hkCfg ⋆ cell64 (mctx + 40#64) cw ⋆
       cell64 (mctx + 48#64) cs ⋆ cell64 (mctx + 80#64) u10 ⋆ cell64 (mctx + 88#64) u11 ⋆
       cell64 (mctx + 96#64) u12 ⋆ univPinArrayMem pins pes ⋆ F_nb ⋆ F)) m4 := by
    unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm4; framecalc using hm4
  refine lkSfV2ModeVRunJit_total_safe hrt0 hSlot1 hSlot2
    (fun m0 K hm0 hK => hJitExec pN iN sL progNat inBufNat st' _ _ m0 K
      hrt0 hpDen' hiDen' hm0 hK)
    (fun hk2 => let ⟨h1, h2, h3⟩ := hrEInfo hk2
      ⟨h1, bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h2)), h3⟩)
    hpEDen (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hpERoot))) hpEGnd hmJit
    fun res st'' ex'' m5 hp'' hRes hm5 => ?_
  have hwf'' : LkHeapWf st''.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m5) (by framecalc using hm5)).2.2.1
  have hEnvS'' : UnivDeclStepTotalSafeBase.sfSafeEnvInv st'' envP envData1 :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnvS'
      (hp''.mono (K1 := fun _ => True) (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        fun _ _ => trivial) hwf''
  have hEnvDep'' : sfEnvDepthOk st'' envData1 :=
    sfV2EnvDepthOk_preserve hEnvS' hEnvDep' hwf''
      (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd)
  have hMvSafe'' : UnivSafeAddIndGlueBase.sfSafeMvTcInv st'' tcSt mvEnv' mvTc' :=
    UnivSafeAddIndGlueBase.sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvSafe'
      (hp''.mono (K1 := fun _ => True)
        (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) fun _ _ => trivial)
  have h2 := cb_env_mvTc_mono_mem (fun q sz tk hl => hp''.2 q sz tk trivial hl)
    (by framecalc using hm5 :
      (envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ _) m5)
  have hpTot : LkDecodePreservesOn st st'' roots
      (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hpr'.trans (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
      fun _ _ => trivial)
  have hmBody5 := hRepackCtx kind' pN iN sL fu pf 0#64 0#64 mvEnv' mvTc' st''
    (lkDecodeModel.inv rt st''
        (bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
          (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))))) ⋆
     TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
       uc pi cpi cenv cver ⋆
     envData1.mem st'' envP ⋆ F) m5 hpTot.1 hMvSafe''
    (by unfold lkSfModeVCtxMem lkSfWpTriggerMem; framecalc using h2)
  have hba : bagAdd ex'' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) =
      bagAdd (bagAdd ex'' ex') (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
        (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) := by funext q; simp only [bagAdd]; omega
  rw [hba] at hmBody5
  by_cases hres0 : res = 0#64
  · rw [ite_eq_left hres0]; subst hres0; rw [ite_eq_left rfl, bagAdd_empty_left] at hmBody5
    refine ⟨hRetZero werr' envData1 st'' (bagAdd ex'' ex') mvTc'.bag m5 hpTot
        (fun _ => ⟨hEnvS'', hEnvDep'', hbg1⟩)
        (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmBody5),
      cb_sfPropOom_wctx
        (envP := envP) (wcE := wcE) (wcC := wcC) (wcL := wcL) (dcE := dcE) (dcC := dcC)
        (dcL := dcL) (fuel0 := fuel0) (cenv := cenv) (cver := cver) (uc := uc) (pi := pi)
        (cpi := cpi)
        (R := lkDecodeModel.inv rt st'' (bagAdd (bagAdd ex'' ex') (bagAdd envData1.bag
            (bagAdd mvTc'.bag roots))) ⋆ envData1.mem st'' envP ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st'' mvTc'.bag ⋆ F)
        (by rw [hwerr0'] at hmBody5; framecalc using hmBody5) fun m6 hm6 =>
        hRetZero 1#32 envData1 st'' (bagAdd ex'' ex') mvTc'.bag m6 hpTot
          (fun _ => ⟨hEnvS'', hEnvDep'', hbg1⟩)
          (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hm6)⟩
  · rw [ite_eq_right hres0]
    exact hOut res werr' envData1 st'' (bagAdd ex'' ex') mvTc'.bag m5 hpTot
      (fun _ => ⟨hEnvS'', hEnvDep'', hbg1⟩) hRes (fun hne => absurd hwerr0' hne)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmBody5)

private theorem cb_nb_afterStd3 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool}
    {ro : RoState} {S_eq : Spec [i64, i64, i64, i64] [i32]}
    {rt wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {nbMrd nbFl nbRsv b0N b1N aHwpP : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots hBag : Bag} {F_mv F : Mem 64 → Prop}
    {idx workCap n0 n1 : Nat} {b0 b1 : ByteArray} {headE0 sbaE zbaE : LkExpr}
    {aHwpE : LkExpr} {m2 : Mem 64} {Q : Post [i64]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hnb0 : nbCtx ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hTcSt : tcSt ≠ 0#64) (hNbTr : nbTrig ≠ 0#64) (hSingH : singH ≠ 0#64)
    (hBagEq0 : hBag = mvTc.bag) (hNpLe : np.toNat ≤ 256) (hPesL : pes.length = np.toNat)
    (hidx : idx < [bvSolveVerifiedBin].length) (hidxSh : idx < shWords.length)
    (hsh0v : shWords[idx]'hidxSh ≠ 0#64) (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ ([bvSolveVerifiedBin][idx]'hidx).maxWorkCap)
    (hEnvStep0 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hEnvDep0 : sfEnvDepthOk st envData)
    (hEnvMv0 : UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvSafe0 : UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc)
    (hDen0 : ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM)
    (hHead0 : lkDecodeModel.den st u64H (.expr headE0))
    (hHeadG0 : lkDataIsGround headE0.data = true)
    (hSba0 : lkDecodeModel.den st sbaH (.expr sbaE))
    (hZba0 : lkDecodeModel.den st zbaH (.expr zbaE))
    (hShD0 : ∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE, lkDecodeModel.den st sh (.expr shE))
    (hRoots0 : SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords roots)
    (hb0Den : lkDecodeModel.den st b0N (.nat n0))
    (hb1Den : lkDecodeModel.den st b1N (.nat n1))
    (haHwpDen : lkDecodeModel.den st aHwpP (.expr aHwpE))
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hRPrf : HeapReach st.1 (fun q => 0 < roots q) aHwpP)
    (hEnc0 : NatBytes.encodeBytesU8 b0.data.toList = n0)
    (hEnc1 : NatBytes.encodeBytesU8 b1.data.toList = n1)
    (hRepackCtx : ∀ (a0 a1 a2 a3 a4 a5 a6 mvEnvX : BitVec 64) (mvTcX : LkDecodeTcStateData)
        (stX : DecodeSt) (R_rest : Mem 64 → Prop) (mX : Mem 64),
      (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den stX q v) →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv stX tcSt mvEnvX mvTcX →
      (mvTcX.mem stX tcSt rt 0#64 mvEnvX ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
         (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ R_rest) mX →
      (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
        stX mvTcX.bag ⋆ R_rest) mX)
    (hPackCur : ∀ (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (envDX : LkDecodeEnvData) (mX : Mem 64),
      envDX.bag = envData.bag →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envDX → sfEnvDepthOk st envDX →
      (lkDecodeModel.inv rt st (bagAdd envDX.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envDX.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
         (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ F) mX →
      Q (0#64, ()) mX)
    (hRetZero : ∀ (werrX : BitVec 32) (envDX : LkDecodeEnvData) (stX : DecodeSt)
        (exX hBagX : Bag) (mX : Mem 64),
      LkDecodePreservesOn st stX roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv stX envP envDX ∧
        sfEnvDepthOk stX envDX ∧ envDX.bag = envData.bag) →
      (lkDecodeModel.inv rt stX
          (bagAdd exX (bagAdd (if envP = 0#64 then bagEmpty else envDX.bag)
            (bagAdd hBagX roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werrX
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envDX.mem stX envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          stX hBagX ⋆ F) mX →
      Q (0#64, ()) mX)
    (hOut : ∀ (rawR : BitVec 64) (werrX : BitVec 32) (envDX : LkDecodeEnvData)
        (stX : DecodeSt) (exX hBagX : Bag) (mX : Mem 64),
      LkDecodePreservesOn st stX roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv stX envP envDX ∧
        sfEnvDepthOk stX envDX ∧ envDX.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (b0' b1' : ByteArray) (wc' : Nat),
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0' b1' wc' rc ∧
        lkDecodeModel.den stX rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werrX ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt stX
          (bagAdd exX (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envDX.bag) (bagAdd hBagX roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werrX
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envDX.mem stX envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          stX hBagX ⋆ F) mX →
      Q (rawR, ()) mX)
    (hm2 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      envData.mem st envP ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
        lkSfNativeBinTrigMem nbTrig (BitVec.ofNat 64 idx) b0N b1N (BitVec.ofNat 64 b0.size)
          (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
          (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
          nbMrd nbFl nbRsv ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
        univPinArrayMem pins pes ⋆ F_mv ⋆ F)) m2) :
    ∃ (pins' numPins' : BitVec 64) (R1 : Mem 64 → Prop),
      (cell64 (nbCtx + 8#64) pins' ⋆ cell64 (nbCtx + 16#64) numPins' ⋆ R1) m2 ∧
      lkCps lkSfVerifyEnvPinnedRealSpec (rt, envP, pins', numPins', ()) (fun (pinOk, ()) m3 =>
        if pinOk = 0#32 then Q (0#64, ()) m3
        else lkCps (lkSfV2NbCheckProofSpec
            (lkSfNbMkExpectedTypeSpec
              (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec
                lkExprMkAppReachSpec)
              (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
                lkExprMkAppReachSpec)
              lkIncSpec lkDecReachSpec lkExprMkAppReachSpec)
            (lkSfV2NbVerifyExpTySpec
              (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
                (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
              (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
              c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
              core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec))
          (rt, wctx, nbCtx, ()) (fun (prfOk, ()) m4 =>
            if prfOk = 0#32 then Q (0#64, ()) m4
            else lkCps (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
              lkSfNbAllocCopyBufRealSpec
              (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
              lkSfNbMkU64ExprRealSpec) (rt, wctx, nbCtx, ()) Q m4) m3) m2 := by
  refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; framecalc using hm2, ?_⟩
  refine lkSfVerifyEnvPinned_snapEnv_total_safe hNpLe hPesL hDen0.2.2.2.2.2.2 hEnvMv0
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
      lkSfNativeBinTrigMem nbTrig (BitVec.ofNat 64 idx) b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
        (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
        nbMrd nbFl nbRsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆ F_mv ⋆ F)
    (by framecalc using hm2) fun pinOk envData1 m3 hEnvEq1 hm3 => ?_
  have hbg1 : envData1.bag = envData.bag := by rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1 := by
    rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> exact hEnvStep0
  have hEnvDep1 : sfEnvDepthOk st envData1 := cb_env_depth_of_eq hEnvDep0 hEnvEq1
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    exact hPackCur _ _ _ _ _ _ _ envData1 m3 hbg1 hEnvStep1 hEnvDep1
      (by rw [hbg1]; framecalc using hm3)
  rw [ite_eq_right hpo]
  have hShMem : shWords[idx]'hidxSh ∈ shWords := List.getElem_mem hidxSh
  obtain ⟨shE0, hShDen0⟩ := hShD0 _ hShMem hsh0v
  have hShR0 : 0 < roots (shWords[idx]'hidxSh) := hRoots0.2.2.2.2 _ hShMem hsh0v
  have h1Eq : (BitVec.ofNat 64 [bvSolveVerifiedBin].length).toNat = 1 := rfl
  refine lkSfV2NbCheckProofSpec_total_safe core hDeqPost hEqSafe
    (wcE := wcE) (wcC := wcC) (wcL := wcL) (dcE := dcE) (dcC := dcC) (dcL := dcL)
    (fuel0 := fuel0) (cenv := cenv) (cver := cver) (uc := uc) (pi := pi) (cpi := cpi)
    (pins := pins) (np := np) (tbl := tbl) (u64H := u64H) (mrd := nbMrd) (fl := nbFl)
    (rsv := nbRsv) (b0Sz := BitVec.ofNat 64 b0.size) (b1Sz := BitVec.ofNat 64 b1.size)
    (wc := BitVec.ofNat 64 workCap)
    hidxSh (by simp at hidx; omega) hrt0 hw0 hnb0 henv0 hTcSt hNbTr hSingH
    (by rw [h1Eq]; decide) (by rw [h1Eq]; decide) (by rw [h1Eq]; simp at hidx; omega)
    hEnvStep1 hMvSafe0
    (fun _ => ⟨hShDen0.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hShR0))⟩)
    hSba0.2 (TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hRoots0.2.1)))
    hZba0.2 (TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hRoots0.2.2.1)))
    hb0Den.2 hb1Den.2 haHwpDen.2 hRB0 hRB1
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRPrf)
    (F := SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F)
    (by rw [hbg1, ← hBagEq0]; framecalc using hm3)
    fun prfOk werr' st' ex' mvTc' mvEnv' m4 hprR' hEnvS' hMvSafe' hPrfOk hm4 => ?_
  dsimp only
  have hpr' : LkDecodePreservesOn st st' roots
      (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hprR'.1.mono (fun _ h => bagAdd_pos_right h) fun q hq => by
      rcases hq with rfl | rfl | ⟨_, rfl⟩ | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr fun _ hmPg => sep_mem_of_left (by fperm hmPg :
          (F ⋆ (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
            univPinArrayMem pins pes ⋆ F_mv)) _) hF))
  have hwf4 : LkHeapWf st'.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m4) (by framecalc using hm4)).2.2.1
  have hEnvDep' : sfEnvDepthOk st' envData1 :=
    sfV2EnvDepthOk_preserve hEnvStep1 hEnvDep1 hwf4
      (fun q v hq hd => hprR'.1.1 q v (bagAdd_pos_left hq) hd)
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := hRepackCtx _ _ _ _ _ _ _ mvEnv' mvTc' st'
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData1.mem st' envP ⋆ F) m4 hpr'.1 hMvSafe'
      (by framecalc using hm4)
    exact hRetZero werr' envData1 st' ex' mvTc'.bag m4 hpr' (fun _ => ⟨hEnvS', hEnvDep', hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hb0Den', hb1Den'⟩ := hPrfOk hco
  have hHead' : lkDecodeModel.den st' u64H (.expr headE0) :=
    hpr'.1 u64H (.expr headE0) hRoots0.2.2.2.1 hHead0
  have hidx0 : idx = 0 := by simp at hidx; omega
  subst hidx0
  obtain ⟨ent, trigBs, hFnAddr, _, _, hmTblUnp, hTblRepack⟩ :=
    cb_nb_tableMem_unpack1
      (by fperm hm4 : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ _) m4)
  have hwpKissat : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      b0 b1 (zeroByteArray workCap) := bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  obtain ⟨rcK, hSlabIndep⟩ := bvSolve_universal_alignedSlabIndep_uncond b0 b1 workCap hfit
  have hmRun : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
      cell64 (tbl + BitVec.ofNat 64 0 * 40#64 + 16#64) ent.fnPtr ⋆
      cell64 (nbCtx + 40#64) nbTrig ⋆ cell64 (nbCtx + 24#64) tbl ⋆
      cell64 (nbCtx + 72#64) u64H ⋆ cell64 nbTrig (BitVec.ofNat 64 0) ⋆
      cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
      cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
       cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
       cell64 (nbCtx + 32#64) (BitVec.ofNat 64 [bvSolveVerifiedBin].length) ⋆
       cell64 (nbCtx + 48#64) singH ⋆ cell64 (nbCtx + 56#64) sbaH ⋆
       cell64 (nbCtx + 64#64) zbaH ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
       cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
       cell64 (nbTrig + 48#64) aHwpP ⋆ cell64 tbl ent.trigPtr ⋆
       cell64 (tbl + 8#64) ent.trigLen ⋆ cell64 (tbl + 24#64) ent.maxWork ⋆
       cell64 (tbl + 32#64) ent.outLen ⋆ bytes ent.trigPtr trigBs ⋆
       array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F)) m4 := by
    unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmTblUnp; framecalc using hmTblUnp
  refine lkSfNbRunBin_decode_mem_total_safe (bins := [bvSolveVerifiedBin]) (List.mem_cons_self)
    hFnAddr hfit hwLe hwpKissat hb0Den' hb1Den' hEnc0 hEnc1 hHead'
    (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hRoots0.2.2.2.1))) hmRun
    (fun st'' ex'' v0' v1' m5 hp'' hm5 => by
      have hwf'' : LkHeapWf st''.1 :=
        (lkDecodeInv_to_twoZoneExt_rc (m := m5) (by framecalc using hm5)).2.2.1
      have hEnvS'' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnvS'
        (hp''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ _ => trivial) hwf''
      have hMvSafe'' := UnivSafeAddIndGlueBase.sfSafeMvTcInv_preserve (KeepRaw := fun _ => True)
        hMvSafe' (hp''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
          fun _ _ => trivial)
      have h2 := cb_env_mvTc_mono_mem (fun q sz tk hl => hp''.2 q sz tk trivial hl)
        (by framecalc using hm5 :
          (envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ _) m5)
      have h3 := hTblRepack (mvTc'.mem st'' tcSt rt 0#64 mvEnv' ⋆ envData1.mem st'' envP ⋆
        lkDecodeModel.inv rt st''
            (bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        lkSfNativeBinTrigMem nbTrig (BitVec.ofNat 64 0) b0N b1N v0' v1'
          (BitVec.ofNat 64 workCap) aHwpP ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
          (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
          nbMrd nbFl nbRsv ⋆
        array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F) m5
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; framecalc using h2)
      have hpTot := hpr'.trans (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right h))) fun _ _ => trivial)
      have hmBody5 := hRepackCtx (BitVec.ofNat 64 0) b0N b1N v0' v1' (BitVec.ofNat 64 workCap)
        aHwpP mvEnv' mvTc' st'' (lkDecodeModel.inv rt st''
          (bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        envData1.mem st'' envP ⋆ F) m5 hpTot.1 hMvSafe'' (by framecalc using h3)
      have hba : bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) =
          bagAdd (bagAdd ex'' ex') (bagAdd envData1.bag (bagAdd mvTc'.bag roots)) := by
        funext q; simp only [bagAdd]; omega
      rw [hba, hwerr0'] at hmBody5
      exact cb_sfPropOom_wctx
        (R := lkDecodeModel.inv rt st'' (bagAdd (bagAdd ex'' ex') (bagAdd envData1.bag
            (bagAdd mvTc'.bag roots))) ⋆ envData1.mem st'' envP ⋆
          SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig
            nbCtx pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM
            shWords roots st'' mvTc'.bag ⋆ F)
        (by framecalc using hmBody5) fun m6 hm6 =>
        hRetZero 1#32 envData1 st'' (bagAdd ex'' ex') mvTc'.bag m6 hpTot
          (fun _ => ⟨hEnvS'', sfV2EnvDepthOk_preserve hEnvS' hEnvDep' hwf''
            (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd), hbg1⟩)
          (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hm6))
    fun outE st'' m5 hout0 hp'' houtDen hm5 => by
      have hwf'' : LkHeapWf st''.1 :=
        (lkDecodeInv_to_twoZoneExt_rc (m := m5) (by framecalc using hm5)).2.2.1
      have hEnvS'' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnvS'
        (hp''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ _ => trivial) hwf''
      have hMvSafe'' := UnivSafeAddIndGlueBase.sfSafeMvTcInv_preserve (KeepRaw := fun _ => True)
        hMvSafe' (hp''.mono (K1 := fun _ => True)
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
          fun _ _ => trivial)
      have h2 := cb_env_mvTc_mono_mem (fun q sz tk hl => hp''.2 q sz tk trivial hl)
        (by framecalc using hm5 :
          (envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ _) m5)
      have h3 := hTblRepack (mvTc'.mem st'' tcSt rt 0#64 mvEnv' ⋆ envData1.mem st'' envP ⋆
        lkDecodeModel.inv rt st''
            (bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        lkSfNativeBinTrigMem nbTrig (BitVec.ofNat 64 0) b0N b1N (BitVec.ofNat 64 b0.size)
          (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
          (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
          nbMrd nbFl nbRsv ⋆
        array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F) m5
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; framecalc using h2)
      have hpTot := hpr'.trans (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right h))) fun _ _ => trivial)
      have hns := cb_den_app_not_scalar (m := m5) (by framecalc using hm5) houtDen
      have hgnd : lkDataIsGround (LkExpr.app headE0 (.lit (.natVal
          (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
            b0 b1 workCap hwpKissat).toNat))).data = true :=
        lkDataIsGround_app hHeadG0 (lkDataIsGround_lit _)
      have hmBody5 := hRepackCtx (BitVec.ofNat 64 0) b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP mvEnv' mvTc' st''
        (lkDecodeModel.inv rt st''
          (bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        envData1.mem st'' envP ⋆ F) m5 hpTot.1 hMvSafe'' (by framecalc using h3)
      have hba : bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag
            (bagAdd mvTc'.bag roots))) =
          bagAdd ex' (bagAdd (if outE = 0#64 then bagEmpty else bagSingle outE)
            (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) := by
        rw [ite_eq_right hout0]; funext q; simp only [bagAdd]; omega
      rw [hba] at hmBody5
      exact hOut outE werr' envData1 st'' ex' mvTc'.bag m5 hpTot
        (fun _ => ⟨hEnvS'', sfV2EnvDepthOk_preserve hEnvS' hEnvDep' hwf''
          (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd), hbg1⟩)
        (Or.inr ⟨_, _, b0, b1, workCap, hSlabIndep, houtDen, hns, hgnd⟩)
        (fun hne => absurd hwerr0' hne)
        (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmBody5)

/-! ## 1. Complete V2 Mode-V Callback (`lkSfV2ModeVCb_total_safe`) over `SfV2AccelCtxInv` -/

/-- **Complete V2 Mode-V Callback Total Memory Safety (`lkSfV2ModeVCb_total_safe`):**
proves total memory safety of compiled `lk_sf_v2_mode_v_cb` in
`foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns` over `SfV2AccelCtxInv`, reusing MR 119's
`lkRoRecognizeWpTrigger_mObj_rooted_total_safe`, `lkSfCheckExprStd3_decode_total_safe`,
`lkSfVerifyEnvPinned_snapEnv_total_safe`, plus `lkSfV2ModeVCheckProofSpec_total_safe` and
parametric `lkSfV2ModeVRunJit_total_safe` (supporting BOTH `CoreVM` AND verified `JitWpX64`!). -/
theorem lkSfV2ModeVCb_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool}
    (ro : RoState) (bins : List VerifiedNativeBin) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hΨM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2)
    {S_eq : Spec [i64, i64, i64, i64] [i32]}
    {rt wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hEqM : ScSpecMono S_eq) (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerRootedSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtSpec)
    (hChk : Γbase.Has "lk_tc_check" core.S_tcCheck)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" core.S_tcIsDefEq)
    (hInc : Γbase.Has "lk_inc" lkIncSpec)
    (hDec : Γbase.Has "lk_dec" lkDecReachSpec)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64ReachSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppReachSpec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec)
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec)
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec)
    (hSlot1 : mctx + 64#64 ≠ 0#64) (hSlot2 : mctx + 72#64 ≠ 0#64)
    (hJitExec : ∀ (pN iN sL : BitVec 64) (nP nI : Nat) (stJ : DecodeSt) (rootsJ : Bag)
        (F_exec : Mem 64 → Prop) (m0 : Mem 64) (K : Post [i32]),
      rt ≠ 0#64 → lkDecodeModel.den stJ pN (.nat nP) → lkDecodeModel.den stJ iN (.nat nI) →
      (lkDecodeModel.inv rt stJ rootsJ ⋆
       cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F_exec) m0 →
      (∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn stJ st' rootsJ (fun _ => True) →
        (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st' rcN (.nat nR)) →
        (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st' bufN (.nat nB)) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
              (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) rootsJ))) ⋆
         cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F_exec) m' →
        K (ret, ()) m') →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN, iN, sL, mctx + 64#64, mctx + 72#64, ()) m0 K (fun _ _ _ _ => False))
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → mctx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hERoot : 0 < roots e)
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
             rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns "lk_sf_v2_mode_v_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, mctx, ()) m Q (fun _ _ _ _ => False) := by
  apply sfV2AccelCbEnv_has_mode_v_cb ro Ψ Γbase hxb hΨM lkRoRecognizeWpTriggerRootedSpec_mono
    lkSfCheckExprStd3RoSpec_mono lkSfVerifyEnvPinnedRealSpec_mono (cb_fp_mono hEqM)
    lkTcStateClearCachesExtSpec_mono lkTcDestroyExtSpec_mono core.hChkM core.hDeqM
    lkDecReachSpec_mono lkNatFromU64ReachSpec_mono lkCpp0MkNatLitExprReachSpec_mono
    lkExprMkAppReachSpec_mono hRec hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hInc hDec
    hIsSc hNat hApp hNil hMkLit hMkRes hMkProd
  dsimp only [lkSfModeVCbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envD' : LkDecodeEnvData) (st' : DecodeSt)
      (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
        sfEnvDepthOk st' envD' ∧ envD'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag) (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag' ⋆ F) m' →
      Q (0#64, ()) m' := fun werr' envD' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envD' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ mctx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hmc0, he0⟩ := not_or.mp h02
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  obtain ⟨hEnvStep0, hEnvDep0⟩ := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvMv0 : UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData := by
    obtain ⟨mE, hmE⟩ := cb_subMem_of_sep (by fperm hm : (envData.mem st envP ⋆ _) m)
    exact (sfSnapEnvInv_of_step_depth hmE hEnvStep0 hEnvDep0).2
  have hUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨mE0, mO0, huE0, hdE0, hE0, hO0⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆ _) m)
    obtain ⟨Re, hmU⟩ := envData.upEnv_zero (R := emp) (by rwa [sep_emp])
    have hC := sep_iff.mpr ⟨mE0, mO0, huE0, hdE0, hmU, hO0⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hC; exact ⟨_, by framecalc using hC⟩
  obtain ⟨R0, hmEnv0⟩ := hUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hmEnv0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  obtain ⟨mCtx, mRest, huC, hdC, hCtx, hRest⟩ := sep_iff.mp (by fperm hm :
    (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag ⋆ _) m)
  rcases hCtx with ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL,
    hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec, hDen0, hU64D0, hSbaD0, hZbaD0,
    hShD0, hRoots0, mvTc, mvEnv, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq0, hMvSafe0, hmCtx⟩
  let F_nb := lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
      sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableMem ro bins tbl ⋆ array64 singH shWords
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F_nb ⋆ F) m := by
    have h1 := sep_iff.mpr ⟨mCtx, mRest, huC, hdC, hmCtx, hRest⟩
    dsimp only [F_nb]; framecalc using h1
  have hNp0 : np ≠ 0#64 := fun h => by subst h; simp at hNp1
  have hNpNotGt : ¬ (256#64 : BitVec 64).ult np = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [show (256#64 : BitVec 64).toNat = 256 from rfl]
    omega
  refine ⟨tcSt, hkCfg, mvTrig, roH, pm, cw, cs, pExec, u8, u9, u10, u11, u12, _,
    by framecalc using hmUnp, ?_⟩
  have hRepackCtx : ∀ (t0' : BitVec 32) (t2' t3' t4' t5' t6' u8' u9' mvEnv' : BitVec 64)
      (mvTc' : LkDecodeTcStateData) (st' : DecodeSt) (R_out : Mem 64 → Prop) (mX : Mem 64),
      (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den st' q v) →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt mvEnv' mvTc' →
      (mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       lkSfWpTriggerMem mvTrig t0' t1 t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8' u9' u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ R_out) mX →
      (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' mvTc'.bag ⋆
       R_out) mX := by
    intro t0' t2' t3' t4' t5' t6' u8' u9' mvEnv' mvTc' st' R_out mX hpr' hMv' hmX
    have hDen' : ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM :=
      modeVBlobDen_preserve_of_den hDen0 hpr' hRoots0.1
    have hU64' : ∃ headE : LkExpr, lkDecodeModel.den st' u64H (.expr headE) ∧
        lkDataIsGround headE.data = true :=
      let ⟨hE, hD, hG⟩ := hU64D0; ⟨hE, hpr' u64H (.expr hE) hRoots0.2.2.2.1 hD, hG⟩
    have hSba' : ∃ sbaE : LkExpr, lkDecodeModel.den st' sbaH (.expr sbaE) :=
      let ⟨hE, hD⟩ := hSbaD0; ⟨hE, hpr' sbaH (.expr hE) hRoots0.2.1 hD⟩
    have hZba' : ∃ zbaE : LkExpr, lkDecodeModel.den st' zbaH (.expr zbaE) :=
      let ⟨hE, hD⟩ := hZbaD0; ⟨hE, hpr' zbaH (.expr hE) hRoots0.2.2.1 hD⟩
    have hSh' : ∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den st' sh (.expr shE) :=
      fun sh hmem hne =>
        let ⟨hE, hD⟩ := hShD0 sh hmem hne
        ⟨hE, hpr' sh (.expr hE) (hRoots0.2.2.2.2 sh hmem hne) hD⟩
    refine sep_mono (P := mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0' t1 t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8' u9' u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableMem ro bins tbl ⋆
      array64 singH shWords ⋆ univPinArrayMem pins pes) (fun _ h =>
      ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL, hTbl,
       hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec, hDen', hU64', hSba', hZba', hSh',
       hRoots0, mvTc', mvEnv', t0', t1, t2', t3', t4', t5', t6', u8', u9', u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hMv', h⟩)
      (by dsimp only [F_nb] at hmX; framecalc using hmX)
  have hPackCur : ∀ (t0' : BitVec 32) (t2' t3' t4' t5' t6' : BitVec 64) (envD' : LkDecodeEnvData)
      (mX : Mem 64), envD'.bag = envData.bag →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envD' → sfEnvDepthOk st envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envD'.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       lkSfWpTriggerMem mvTrig t0' t1 t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ F) mX → Q (0#64, ()) mX := by
    intro t0' t2' t3' t4' t5' t6' envD' mX hbg' hES' hDep' hmX
    have hP := hRepackCtx t0' t2' t3' t4' t5' t6' u8 u9 mvEnv mvTc st
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envD'.mem st envP ⋆ F) mX (fun _ _ _ hd => hd) hMvSafe0 (by framecalc using hmX)
    exact hRetZero 0#32 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hES', hDep', hbg'⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left, hBagEq0]
          rw [hBagEq0] at hP; framecalc using hP)
  by_cases hbad : tcSt = 0#64 ∨ hkCfg = 0#64 ∨ mvTrig = 0#64 ∨ pExec = 0#64 ∨ pm = 0#64
  · rw [ite_eq_left hbad]
    exact hPackCur t0 t2 t3 t4 t5 t6 envData m rfl hEnvStep0 hEnvDep0 hmUnp
  rw [ite_eq_right hbad]
  have hpm0 : pm ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr h))))
  refine ⟨rsl, ev, _, by unfold lkSfHookCfgMem at hmUnp; framecalc using hmUnp, ?_⟩
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hmUnp :
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfHookCfgMem hkCfg rsl ev pins np ⋆ lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ F)) m)
  obtain ⟨eE, heDen, heDep⟩ := hE hrt0 hw0 hmc0 he0 henv0
  have hRslOpt : ∃ rslNm : LkName,
      rsl = 0#64 ∨ (lkDecodeModel.denName st rsl rslNm ∧ (lkNameToRo rslNm).depth ≤ 64) := by
    cases hr : mvM.rslWpName with
    | none => have h0 := hDen0.1; rw [hr] at h0; exact ⟨.anonymous, Or.inl h0⟩
    | some nm => have h1 := hDen0.1; rw [hr] at h1; exact ⟨nm, Or.inr ⟨h1.2, hMvMeta.1 nm hr⟩⟩
  have hEvOpt : ∃ evNm : LkName,
      ev = 0#64 ∨ (lkDecodeModel.denName st ev evNm ∧ (lkNameToRo evNm).depth ≤ 64) := by
    cases hv : mvM.evalWpName with
    | none => have h0 := hDen0.2.1; rw [hv] at h0; exact ⟨.anonymous, Or.inl h0⟩
    | some nm => have h1 := hDen0.2.1; rw [hv] at h1; exact ⟨nm, Or.inr ⟨h1.2, hMvMeta.2.1 nm hv⟩⟩
  obtain ⟨rslNm, hRslN⟩ := hRslOpt; obtain ⟨evNm, hEvN⟩ := hEvOpt
  refine lkRoRecognizeWpTrigger_mObj_rooted_total_safe hMvTr hRo heDen
    (TwoZoneReach.root (R := fun q => 0 < roots q) hERoot) heDep hRslN hEvN
    (F := MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F_nb ⋆ F)
    (by framecalc using hmSp) fun trRc kind' pN iN sL fu pf m1 htrOk hm1 => ?_
  dsimp only
  have hRep1 : ∀ (regs' : List RegionEntry) (mX : Mem 64),
      (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObj ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       lkSfWpTriggerMem mvTrig kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ F) mX →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
       lkSfWpTriggerMem mvTrig kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ F) mX := fun regs' mX hmX => by
    have h := hRepack regs'
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfHookCfgMem hkCfg rsl ev pins np ⋆ lkSfWpTriggerMem mvTrig kind' t1 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       univPinArrayMem pins pes ⋆ F_nb ⋆ F) mX (by framecalc using hmX)
    framecalc using h
  by_cases hrc : trRc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvStep0 hEnvDep0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hrc]
  obtain ⟨tr, pfE, _, hpLive, hRPn, hiLive, hRIn, _, _, hpfLive, hpfEq, hpfDep, hRPf⟩ :=
    htrOk (Classical.not_not.mp hrc)
  refine ⟨kind', _, by unfold lkSfWpTriggerMem at hm1; framecalc using hm1, ?_⟩
  by_cases hkBad : kind' ≠ 2#32 ∧ kind' ≠ 3#32
  · rw [ite_eq_left hkBad]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvStep0 hEnvDep0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hkBad]
  have hRoCell : ∃ Rr1, (if kind' = 2#32 then cell64 (mctx + 24#64) roH ⋆ Rr1 else Rr1) m1 := by
    by_cases h2 : kind' = 2#32
    · unfold lkSfModeVCtxMem at hm1; exact ⟨_, by rw [ite_eq_left h2]; framecalc using hm1⟩
    · exact ⟨fun _ => True, by rw [ite_eq_right h2]; trivial⟩
  obtain ⟨Rr1, hmRr1⟩ := hRoCell
  refine ⟨roH, Rr1, hmRr1, ?_⟩
  by_cases hroZ : kind' = 2#32 ∧ roH = 0#64
  · rw [ite_eq_left hroZ]
    exact hPackCur kind' pN iN sL fu pf envData m1 rfl hEnvStep0 hEnvDep0
      (hRep1 w.regs m1 (by framecalc using hm1))
  rw [ite_eq_right hroZ]
  have hroNz : kind' = 2#32 → roH ≠ 0#64 := fun hk2 hr0 => hroZ ⟨hk2, hr0⟩
  dsimp only [lkCps, lkSfModeVCbGatesSpec]
  refine ⟨envP, hkCfg, mvTrig, pf, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem lkSfWpTriggerMem at hm1
    framecalc using hm1, ?_⟩
  refine lkSfCheckExprStd3_mObj_total_safe hEnvMv0 hRo (lkDecodeObjsRo_roExpr hRo hpfLive) hpfDep
    (F := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig kind' t1 pN iN sL fu pf ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      univPinArrayMem pins pes ⋆ F_nb ⋆ F)
    (by framecalc using hm1) fun stdOk regs1 m2 hm2 => ?_
  have hm2Inv := hRep1 regs1 m2 (by framecalc using hm2); dsimp only
  by_cases hso : stdOk = 0#32
  · rw [ite_eq_left hso]
    exact hPackCur kind' pN iN sL fu pf envData m2 rfl hEnvStep0 hEnvDep0 hm2Inv
  rw [ite_eq_right hso]
  refine ⟨pins, np, _, by unfold lkSfHookCfgMem at hm2Inv; framecalc using hm2Inv, ?_⟩
  refine lkSfVerifyEnvPinned_snapEnv_total_safe hNpLe hPesL hDen0.2.2.2.2.2.2 hEnvMv0
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig kind' t1 pN iN sL fu pf ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆ F_nb ⋆ F)
    (by framecalc using hm2Inv) fun pinOk envData1 m3 hEnvEq1 hm3 => ?_
  have hbg1 : envData1.bag = envData.bag := by rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1 := by
    rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> exact hEnvStep0
  have hEnvDep1 : sfEnvDepthOk st envData1 := cb_env_depth_of_eq hEnvDep0 hEnvEq1
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    exact hPackCur kind' pN iN sL fu pf envData1 m3 hbg1 hEnvStep1 hEnvDep1
      (by rw [hbg1]; framecalc using hm3)
  rw [ite_eq_right hpo]
  have hCwInfo : ∃ cwE : LkExpr, cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData1.bag (bagAdd mvTc.bag roots) q) cw := by
    cases hcw : mvM.csWithinHead with
    | none => exact ⟨.sort .zero, fun hne => by
      have h0 := hDen0.2.2.2.2.1; rw [hcw] at h0; exact absurd h0 hne⟩
    | some eCw =>
      refine ⟨eCw, fun hne => ?_⟩
      have h1 := hDen0.2.2.2.2.1; rw [hcw] at h1
      have hrt : 0 < roots cw := hRoots0.1 cw (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hne]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_left (bagSingle_pos _))))))
      exact ⟨h1.2.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hrt))⟩
  have hCsInfo : ∃ csE : LkExpr, cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData1.bag (bagAdd mvTc.bag roots) q) cs := by
    cases hcs : mvM.csHead with
    | none => exact ⟨.sort .zero, fun hne => by
      have h0 := hDen0.2.2.2.2.2.1; rw [hcs] at h0; exact absurd h0 hne⟩
    | some eCs =>
      refine ⟨eCs, fun hne => ?_⟩
      have h1 := hDen0.2.2.2.2.2.1; rw [hcs] at h1
      have hrt : 0 < roots cs := hRoots0.1 cs (by
        unfold sfModeVRootsBag; rw [bagOfOpt_ne_zero hne]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))))))
      exact ⟨h1.2.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hrt))⟩
  obtain ⟨cwE, hCwR⟩ := hCwInfo; obtain ⟨csE, hCsR⟩ := hCsInfo
  dsimp only [lkCps, lkSfModeVExecSpec]
  refine lkSfV2ModeVCheckProofSpec_total_safe core hDeqPost hEqSafe
    (wcE := wcE) (wcC := wcC) (wcL := wcL) (dcE := dcE) (dcC := dcC) (dcL := dcL)
    (fuel0 := fuel0) (cenv := cenv) (cver := cver) (uc := uc) (pi := pi) (cpi := cpi)
    (k32 := kind') (p32 := t1) (sL := sL) (fu := fu)
    (hkCfg := hkCfg) (roH := roH) (pm := pm) (pExec := pExec)
    (u8 := u8) (u9 := u9) (u10 := u10) (u11 := u11) (u12 := u12)
    hrt0 hw0 hmc0 henv0 hTcSt hMvTr
    hEnvStep1 hMvSafe0 hCwR hCsR hpLive hiLive hpfLive hRPn hRIn
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRPf)
    (F := lkSfHookCfgMem hkCfg rsl ev pins np ⋆ univPinArrayMem pins pes ⋆ F_nb ⋆ F)
    (by rw [hbg1, ← hBagEq0]; framecalc using hm3)
    fun prfOk werr' st' ex' mvTc' mvEnv' m4 hprR' hEnvS' hMvSafe' hPrfOk hm4 =>
      cb_modeV_postCheckProof hrt0 henv0 hpm0 hroNz hbg1 hSlot1 hSlot2 hJitExec hDen0 hRoots0
        hMvMeta hEnvStep1 hEnvDep1
        (hprR'.1.mono (fun _ h => h) fun q hq => by
          rcases hq with h | h | ⟨_, h⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h)))
        hEnvS' hMvSafe' hPrfOk hRepackCtx hRetZero hOut hm4

/-! ## 2. Complete V2 4-Arg NativeBin Callback (`lkSfV2NativeBinCb_total_safe`) -/

/-- **Complete V2 4-Arg NativeBin Callback Total Memory Safety (`lkSfV2NativeBinCb_total_safe`):**
proves total memory safety of compiled `lk_sf_v2_native_bin_cb` on `[bvSolveVerifiedBin]` in
`foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns` over `SfV2AccelCtxInv` (`nbCtx = nbTrig + 56#64`,
faithful to `KernelV2.lean:1705,1719`), reusing MR 116 + MR 119 + Kissat's unconditional
`bvSolve_universal_qbe3WpSingleton` & `bvSolve_universal_alignedSlabIndep_uncond`! -/
theorem lkSfV2NativeBinCb_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool}
    (ro : RoState) (Γbase : Env) (hxb : EnvXFree Γbase)
    {S_eq : Spec [i64, i64, i64, i64] [i32]}
    {rt wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hNbAdj : nbCtx = nbTrig + 56#64)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hEqM : ScSpecMono S_eq) (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtSpec)
    (hChk : Γbase.Has "lk_tc_check" core.S_tcCheck)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" core.S_tcIsDefEq)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64ReachSpec)
    (hNatRb : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecReachSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppReachSpec)
    (hAppRb : Γbase.Has "lk_expr_mk_app" lkDecExprMkAppSpec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec)
    (hMkLitRb : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → nbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hERoot : 0 < roots e)
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
             pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
             st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (b0 b1 : ByteArray) (workCap : Nat),
         NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
         lkDecodeModel.den st' rawR (.expr outE) ∧
         isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γbase lkSfV2CbPreAccel_fns
      "lk_sf_v2_native_bin_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, nbCtx, ()) m Q (fun _ _ _ _ => False) := by
  have hΨM := cb_nb_codeSpec_mono ro
  have hNatRbM := cb_natFromU64_mono
  have hAppRbM := cb_decExprMkApp_mono
  apply sfV2AccelCbEnv_has_native_bin_cb ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γbase
    hxb hΨM lkSfCheckExprStd3RoSpec_mono lkSfVerifyEnvPinnedRealSpec_mono (cb_fp_mono hEqM)
    lkTcStateClearCachesExtSpec_mono lkTcDestroyExtSpec_mono core.hChkM core.hDeqM
    lkDecReachSpec_mono lkNatFromU64ReachSpec_mono lkCpp0MkNatLitExprReachSpec_mono
    lkExprMkAppReachSpec_mono hNatRbM lkDecMkNatLitSpec_mono hAppRbM
    hIp hTg hGt hGd hEn hNu hSl hSc hIsSc hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hNat hNatRb hInc hDec hApp hAppRb hNil hMkLit hMkLitRb
  dsimp only [lkSfV2NativeBinCbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envD' : LkDecodeEnvData) (st' : DecodeSt)
      (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
        sfEnvDepthOk st' envD' ∧ envD'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag) (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' → Q (0#64, ()) m' := fun werr' envD' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envD' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hnb0, he0⟩ := not_or.mp h02
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  obtain ⟨hEnvStep0, hEnvDep0⟩ := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvMv0 : UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData := by
    obtain ⟨mE, hmE⟩ := cb_subMem_of_sep (by fperm hm : (envData.mem st envP ⋆ _) m)
    exact (sfSnapEnvInv_of_step_depth hmE hEnvStep0 hEnvDep0).2
  have hUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨mE0, mO0, huE0, hdE0, hE0, hO0⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆ _) m)
    obtain ⟨Re, hmU⟩ := envData.upEnv_zero (R := emp) (by rwa [sep_emp])
    have hC := sep_iff.mpr ⟨mE0, mO0, huE0, hdE0, hmU, hO0⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hC; exact ⟨_, by framecalc using hC⟩
  obtain ⟨R0, hmEnv0⟩ := hUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hmEnv0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  obtain ⟨mCtx, mRest, huC, hdC, hCtx, hRest⟩ := sep_iff.mp (by fperm hm :
    (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
      st hBag ⋆ _) m)
  rcases hCtx with ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL,
    hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec, hDen0, ⟨headE0, hHead0, hHeadG0⟩,
    ⟨sbaE0, hSba0⟩, ⟨zbaE0, hZba0⟩, hShD0, hRoots0, mvTc, mvEnv, t0, t1, t2, t3, t4, t5, t6,
    u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq0,
    hMvSafe0, hmCtx⟩
  let F_mv := lkSfHookCfgMem hkCfg rsl ev pins np ⋆ lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
        nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
      univPinArrayMem pins pes ⋆ F_mv ⋆ F) m := by
    have h1 := sep_iff.mpr ⟨mCtx, mRest, huC, hdC, hmCtx, hRest⟩
    dsimp only [F_mv]; framecalc using h1
  have hNp0 : np ≠ 0#64 := fun h => by subst h; simp at hNp1
  refine ⟨tcSt, pins, np, tbl, BitVec.ofNat 64 [bvSolveVerifiedBin].length, nbTrig, singH,
    sbaH, zbaH, u64H, nbMrd, nbFl, nbRsv, _, by framecalc using hmUnp, ?_⟩
  by_cases hbadNb : tcSt = 0#64 ∨ pins = 0#64 ∨ np = 0#64 ∨ tbl = 0#64 ∨
      BitVec.ofNat 64 [bvSolveVerifiedBin].length = 0#64 ∨
      (1024#64 : BitVec 64).ult (BitVec.ofNat 64 [bvSolveVerifiedBin].length) = true ∨
      nbTrig = 0#64 ∨ singH = 0#64 ∨ sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64
  · exfalso
    rcases hbadNb with h | h | h | h | h | h | h | h | h | h | h
    · exact hTcSt h
    · exact hPins h
    · exact hNp0 h
    · exact hTbl h
    · exact absurd h (by simp [List.length])
    · exact absurd h (by simp [List.length])
    · exact hNbTr h
    · exact hSingH h
    · exact hSba h
    · exact hZba h
    · exact hU64 h
  rw [ite_eq_right hbadNb]
  have hRepackCtx : ∀ (a0 a1 a2 a3 a4 a5 a6 mvEnv' : BitVec 64) (mvTc' : LkDecodeTcStateData)
      (st' : DecodeSt) (R_out : Mem 64 → Prop) (mX : Mem 64),
      (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den st' q v) →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt mvEnv' mvTc' →
      (mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
         nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ R_out) mX →
      (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
        st' mvTc'.bag ⋆ R_out) mX := by
    intro a0 a1 a2 a3 a4 a5 a6 mvEnv' mvTc' st' R_out mX hpr' hMv' hmX
    have hDen' := modeVBlobDen_preserve_of_den hDen0 hpr' hRoots0.1
    refine sep_mono (P := mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
        nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 singH shWords ⋆ univPinArrayMem pins pes) (fun _ h =>
      ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL, hTbl,
       hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec, hDen',
       ⟨headE0, hpr' u64H (.expr headE0) hRoots0.2.2.2.1 hHead0, hHeadG0⟩,
       ⟨sbaE0, hpr' sbaH (.expr sbaE0) hRoots0.2.1 hSba0⟩,
       ⟨zbaE0, hpr' zbaH (.expr zbaE0) hRoots0.2.2.1 hZba0⟩,
       fun sh hmem hne => let ⟨hE, hD⟩ := hShD0 sh hmem hne
         ⟨hE, hpr' sh (.expr hE) (hRoots0.2.2.2.2 sh hmem hne) hD⟩,
       hRoots0, mvTc', mvEnv', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       a0, a1, a2, a3, a4, a5, a6, nbMrd, nbFl, nbRsv, rfl, hMv', h⟩)
      (by dsimp only [F_mv] at hmX; framecalc using hmX)
  have hPackCur : ∀ (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (envD' : LkDecodeEnvData) (mX : Mem 64),
      envD'.bag = envData.bag →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envD' → sfEnvDepthOk st envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envD'.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfNativeBinTrigMem nbTrig a0 a1 a2 a3 a4 a5 a6 ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
         nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ F) mX → Q (0#64, ()) mX := by
    intro a0 a1 a2 a3 a4 a5 a6 envD' mX hbg' hES' hDep' hmX
    have hP := hRepackCtx a0 a1 a2 a3 a4 a5 a6 mvEnv mvTc st
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envD'.mem st envP ⋆ F) mX (fun _ _ _ hd => hd) hMvSafe0 (by framecalc using hmX)
    exact hRetZero 0#32 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hES', hDep', hbg'⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left, hBagEq0]
          rw [hBagEq0] at hP; framecalc using hP)
  -- Borrow `cell64 nbCtx tcSt` (`= cell64 (nbTrig + 56#64) tcSt`) as the 8th word for MR 119's
  -- `lkSfNbRecognizeTrigger_decode_rooted_total_safe`, then recover `t7 = tcSt` via
  -- `lkSfNbRecognizeTriggerRealSpec_pres_cell64`!
  have hm8 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 nbTrig [nb0, nb1, nb2, nb3, nb4, nb5, nb6, tcSt] ⋆
      (cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆ cell64 (nbCtx + 24#64) tbl ⋆
       cell64 (nbCtx + 32#64) (BitVec.ofNat 64 [bvSolveVerifiedBin].length) ⋆
       cell64 (nbCtx + 40#64) nbTrig ⋆ cell64 (nbCtx + 48#64) singH ⋆
       cell64 (nbCtx + 56#64) sbaH ⋆ cell64 (nbCtx + 64#64) zbaH ⋆
       cell64 (nbCtx + 72#64) u64H ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
       cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F)) m := by
    unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hmUnp
    simp only [array64, sep_emp, BitVec.add_assoc]
    rw [show (8 : BitVec 64) + 8 = 16#64 by decide,
      show (8 : BitVec 64) + 16#64 = 24#64 by decide,
      show (8 : BitVec 64) + 24#64 = 32#64 by decide,
      show (8 : BitVec 64) + 32#64 = 40#64 by decide,
      show (8 : BitVec 64) + 40#64 = 48#64 by decide,
      show (8 : BitVec 64) + 48#64 = 56#64 by decide,
      show (8 : BitVec 64) = 8#64 from rfl, ← hNbAdj]
    framecalc using hmUnp
  have hmT7 : (cell64 nbTrig nb0 ⋆ cell64 (nbTrig + 8#64) nb1 ⋆ cell64 (nbTrig + 16#64) nb2 ⋆
      cell64 (nbTrig + 24#64) nb3 ⋆ cell64 (nbTrig + 32#64) nb4 ⋆ cell64 (nbTrig + 40#64) nb5 ⋆
      cell64 (nbTrig + 48#64) nb6 ⋆ cell64 (nbTrig + 56#64) tcSt ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
       cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆ cell64 (nbCtx + 24#64) tbl ⋆
       cell64 (nbCtx + 32#64) (BitVec.ofNat 64 [bvSolveVerifiedBin].length) ⋆
       cell64 (nbCtx + 40#64) nbTrig ⋆ cell64 (nbCtx + 48#64) singH ⋆
       cell64 (nbCtx + 56#64) sbaH ⋆ cell64 (nbCtx + 64#64) zbaH ⋆
       cell64 (nbCtx + 72#64) u64H ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
       cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F)) m := by
    unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hmUnp
    rw [hNbAdj] at hmUnp; framecalc using hmUnp
  obtain ⟨eE, heDen, heDep⟩ := hE hrt0 hw0 hnb0 he0 henv0
  let Q_afterRec : Post [i32] := fun (ok, ()) m1 =>
    if ok = 0#32 then Q (0#64, ()) m1
    else ∃ (nEnt1 singH1 idx shVal : BitVec 64) (Rs1 : Mem 64 → Prop),
      (cell64 (nbCtx + 32#64) nEnt1 ⋆ cell64 (nbCtx + 48#64) singH1 ⋆ cell64 nbTrig idx ⋆
       (if idx.ult nEnt1 = true then cell64 (singH1 + idx * 8#64) shVal else emp) ⋆ Rs1) m1 ∧
      if idx.ult nEnt1 = false ∨ shVal = 0#64 then Q (0#64, ()) m1
      else lkCps (lkSfNbCbGatesSpec lkSfCheckExprStd3RoSpec lkSfVerifyEnvPinnedRealSpec
        (lkSfV2NbCheckProofSpec
          (lkSfNbMkExpectedTypeSpec
            (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
            (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
              lkExprMkAppReachSpec)
            lkIncSpec lkDecReachSpec lkExprMkAppReachSpec)
          (lkSfV2NbVerifyExpTySpec
            (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
              (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
            (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
            c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
            core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec))
        (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
          lkSfNbAllocCopyBufRealSpec
          (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
          lkSfNbMkU64ExprRealSpec)) (rt, wctx, nbCtx, ()) Q m1
  refine lkCps_mono (lkSfNbRecognizeTriggerRealSpec_mono ro)
    (lkSfNbRecognizeTriggerRealSpec_pres_cell64 (p := nbTrig + 56#64) (pv := tcSt)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      (cb_cell64_disj (m := m) ⟨_, by framecalc using hmT7⟩)
      ⟨_, by framecalc using hmT7⟩
      (lkSfNbRecognizeTrigger_decode_rooted_total_safe
        (Q := fun r m' => (∃ Rp', (cell64 (nbTrig + 56#64) tcSt ⋆ Rp') m') → Q_afterRec r m')
        (by rfl) heDen (TwoZoneReach.root (R := fun q => 0 < roots q) hERoot) heDep hm8
        (fun trW' m1 htrL' hm1 hCell => by
          rcases trW' with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
            ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at htrL')
          simp only [array64, sep_emp, BitVec.add_assoc] at hm1
          rw [show (8 : BitVec 64) + 8 = 16#64 by decide,
            show (8 : BitVec 64) + 16#64 = 24#64 by decide,
            show (8 : BitVec 64) + 24#64 = 32#64 by decide,
            show (8 : BitVec 64) + 32#64 = 40#64 by decide,
            show (8 : BitVec 64) + 40#64 = 48#64 by decide,
            show (8 : BitVec 64) + 48#64 = 56#64 by decide,
            show (8 : BitVec 64) = 8#64 from rfl] at hm1
          obtain ⟨Rp1, hmp1⟩ := hCell
          have hw7C : ∃ R7, (cell64 (nbTrig + 56#64) w7 ⋆ R7) m1 := ⟨_, by framecalc using hm1⟩
          obtain ⟨R7, h7⟩ := hw7C
          have hw7Eq : w7 = tcSt := cb_cell64_det h7 hmp1
          subst w7; dsimp only [Q_afterRec]; rw [ite_eq_left rfl]
          exact hPackCur w0 w1 w2 w3 w4 w5 w6 envData m1 rfl hEnvStep0 hEnvDep0 (by
            unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem; rw [hNbAdj]; framecalc using hm1))
        fun idx hidx b0N b1N aHwpP t7 b0 b1 workCap n0 n1 aHwpE m1
            hfit hwLe hb0Den hb1Den hRB0 hRB1 hEnc0 hEnc1 haHwpDen hRPrf hPrfDep hm1 hCell => by
          simp only [array64, sep_emp, BitVec.add_assoc] at hm1
          rw [show (8 : BitVec 64) + 8 = 16#64 by decide,
            show (8 : BitVec 64) + 16#64 = 24#64 by decide,
            show (8 : BitVec 64) + 24#64 = 32#64 by decide,
            show (8 : BitVec 64) + 32#64 = 40#64 by decide,
            show (8 : BitVec 64) + 40#64 = 48#64 by decide,
            show (8 : BitVec 64) + 48#64 = 56#64 by decide,
            show (8 : BitVec 64) = 8#64 from rfl] at hm1
          obtain ⟨Rp1, hmp1⟩ := hCell
          have ht7C : ∃ R7, (cell64 (nbTrig + 56#64) t7 ⋆ R7) m1 := ⟨_, by framecalc using hm1⟩
          obtain ⟨R7, h7⟩ := ht7C
          have ht7Eq : t7 = tcSt := cb_cell64_det h7 hmp1
          subst t7
          have hm1U : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
              TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
                uc pi cpi cenv cver ⋆
              envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
              lkSfNativeBinTrigMem nbTrig (BitVec.ofNat 64 idx) b0N b1N (BitVec.ofNat 64 b0.size)
                (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
              lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64
                [bvSolveVerifiedBin].length)
                nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
              SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
              univPinArrayMem pins pes ⋆ F_mv ⋆ F) m1 := by
            unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem; rw [hNbAdj]; framecalc using hm1
          dsimp only [Q_afterRec]; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
          have hidxSh : idx < shWords.length := hShL.symm ▸ hidx
          have hidxUlt : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 [bvSolveVerifiedBin].length) =
            true := by
            have h0 : idx = 0 := by simp at hidx; omega
            subst h0; decide
          have hShFlat : ∃ Rs1,
            (cell64 (nbCtx + 32#64) (BitVec.ofNat 64 [bvSolveVerifiedBin].length) ⋆
              cell64 (nbCtx + 48#64) singH ⋆ cell64 nbTrig (BitVec.ofNat 64 idx) ⋆
              (if (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 [bvSolveVerifiedBin].length) = true
               then cell64 (singH + BitVec.ofNat 64 idx * 8#64) (shWords[idx]'hidxSh) else emp) ⋆
              Rs1) m1 := by
            rw [ite_eq_left hidxUlt]
            obtain ⟨mSh, mO1, huSh, hdSh, hShM, hO1⟩ := sep_iff.mp (by fperm hm1U :
              (array64 singH shWords ⋆ _) m1)
            obtain ⟨Rsh, hmSh⟩ := cb_array64_get hidxSh (by simp at hidx; omega) (R := emp)
              (by rwa [sep_emp])
            have hC := sep_iff.mpr ⟨mSh, mO1, huSh, hdSh, hmSh, hO1⟩
            unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hC; exact ⟨_, by framecalc using hC⟩
          obtain ⟨Rs1, hm1F⟩ := hShFlat
          refine ⟨BitVec.ofNat 64 [bvSolveVerifiedBin].length, singH, BitVec.ofNat 64 idx,
            shWords[idx]'hidxSh, Rs1, hm1F, ?_⟩
          by_cases hsh0v : shWords[idx]'hidxSh = 0#64
          · rw [ite_eq_left (Or.inr hsh0v)]
            exact hPackCur _ _ _ _ _ _ _ envData m1 rfl hEnvStep0 hEnvDep0 hm1U
          have hNotFail : ¬ ((BitVec.ofNat 64 idx).ult
              (BitVec.ofNat 64 [bvSolveVerifiedBin].length) = false ∨
              shWords[idx]'hidxSh = 0#64) := by
            rintro (h | h)
            · rw [hidxUlt] at h; cases h
            · exact hsh0v h
          rw [ite_eq_right hNotFail]
          dsimp only [lkCps, lkSfNbCbGatesSpec]
          have hGatesPre : ∃ R0, (cell64 wctx envP ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
              cell64 (nbTrig + 48#64) aHwpP ⋆ R0) m1 := by
            have hm1U' := hm1U
            unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem at hm1U'
            unfold lkSfNativeBinTrigMem at hm1U'
            exact ⟨_, by framecalc using hm1U'⟩
          obtain ⟨R0, hR0⟩ := hGatesPre
          refine ⟨envP, nbTrig, aHwpP, R0, hR0, ?_⟩
          refine lkSfCheckExprStd3_decode_total_safe hEnvMv0
            (fun mObj hRo => lkDecodeObjsRo_roExpr hRo haHwpDen.2) hPrfDep
            (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
                uc pi cpi cenv cver ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
              lkSfNativeBinTrigMem nbTrig (BitVec.ofNat 64 idx) b0N b1N (BitVec.ofNat 64 b0.size)
                (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
              lkSfNativeBinCtxMem nbCtx tcSt pins np tbl
                (BitVec.ofNat 64 [bvSolveVerifiedBin].length) nbTrig singH sbaH zbaH u64H
                nbMrd nbFl nbRsv ⋆
              SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
              univPinArrayMem pins pes ⋆ F_mv ⋆ F)
            (by framecalc using hm1U) fun stdOk m2 hm2 => ?_
          dsimp only
          by_cases hso : stdOk = 0#32
          · rw [ite_eq_left hso]
            exact hPackCur _ _ _ _ _ _ _ envData m2 rfl hEnvStep0 hEnvDep0 (by framecalc using hm2)
          rw [ite_eq_right hso]
          exact cb_nb_afterStd3 core hDeqPost hEqSafe hrt0 hw0 hnb0 henv0 hTcSt hNbTr hSingH
            hBagEq0 hNpLe hPesL hidx hidxSh hsh0v hfit hwLe hEnvStep0 hEnvDep0 hEnvMv0 hMvSafe0
            hDen0 hHead0 hHeadG0 hSba0 hZba0 hShD0 hRoots0 hb0Den hb1Den haHwpDen hRB0 hRB1 hRPrf
            hEnc0 hEnc1 hRepackCtx hPackCur hRetZero hOut hm2))
    fun ⟨r, ⟨⟩⟩ _ ⟨h1, h2⟩ => h1 h2

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfV2EnvDepthOk_preserve
#assert_std3 lkSfV2ModeVCb_total_safe
#assert_std3 lkSfV2NativeBinCb_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCb
