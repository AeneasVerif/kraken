/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCoreVm
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbLifts
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCoreVm
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBuilders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Mode-V & 4-Arg NativeBin Callback Total Memory Safety
(`SingleFile/UnivV2AccelTcSafeCbModes`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for:

1. **Parametric V2 Mode-V `run_jit` (`lkSfV2ModeVRunJit_total_safe`,
   `lkSfV2ModeVRunJit_corevm_total_safe`, `lkSfV2ModeVRunJit_of_jitExecSafe`):**
   - Supports BOTH `lk_sf_corevm_exec_cb` (via `lkSfCoreVmExecCb_total_safe` or
     `sfV2JitExecSafe_corevm`) AND any verified `JitWpX64` safe executor!
2. **V2 Pass-1 `(64, 128)` Proof Gates (`lkSfV2ModeVCheckProofSpec_total_safe`,
   `lkSfV2NbVerifyExpTySpec_total_safe`, `lkSfV2NbCheckProofSpec_total_safe`):**
   - Shared `v2_proofGatePostExp_total_safe` over `SfTcCoreTotalSafe` + `SfDeqAfterChkSafe`!
3. **Complete V2 Mode-V Callback (`lkSfV2ModeVCb_total_safe`):**
   - Reuses MR 119's `lkRoRecognizeWpTrigger_mObj_rooted_total_safe`,
     `lkSfCheckExprStd3_decode_total_safe`, `lkSfVerifyEnvPinned_snapEnv_total_safe`, over
     `SfV2AccelCtxInv`!
4. **Complete V2 4-Arg NativeBin Callback (`lkSfV2NativeBinCb_total_safe`):**
   - Reuses MR 116 + MR 119's `lkSfNbRecognizeTrigger_decode_rooted_total_safe`,
     `lkSfNbRunBin_decode_mem_total_safe`, and Kissat's unconditional
     `bvSolve_universal_qbe3WpSingleton` + `bvSolve_universal_alignedSlabIndep_uncond` over
     `SfV2AccelCtxInv` (`nbCtx = nbTrig + 56#64` matching `KernelV2.lean:1705,1719`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbModes

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp (lkWhnfCtxMem)
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Decode Kernel KernelV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinWp
open KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase (LkDecodePreservesOn)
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
open UnivModeVRootedCbSafeKissat
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeCbCoreVm
open UnivV2AccelTcSafeCbLifts
open scoped LeanQbe.T.FC
attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeCbModes leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers (Disjoint Cell Preservation & Bag Utilities) -/

private theorem cm_subMem_of_sep {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ m1, P m1 := let ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp h; ⟨m1, h1⟩

private theorem cm_den_app_not_scalar {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {f a : LkExpr} {R : Mem 64 → Prop} {m : Mem 64}
    (_hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hden : lkDecodeModel.den st p (.expr (.app f a))) : isTaggedScalar p = false :=
  (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hden.2).2.1

private theorem cm_dec_opt_reach {rt x : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hm : (lkDecodeModel.inv rt st
      (bagAdd (if x = 0#64 then bagEmpty else bagSingle x) roots) ⋆ F) m)
    (hK : ∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K m') :
    (if x ≠ 0#64 then lkCps lkDecReachSpec (rt, x, ()) (fun _ => K) m else K m) := by
  by_cases hx : x ≠ 0#64
  · rw [ite_eq_left hx]; rw [ite_eq_right hx] at hm
    refine ⟨st, roots, F, by fperm hm, fun _ st' ex' m' hp _ hm' => ?_⟩
    exact hK st' ex' m' ⟨hp.1, fun q sz tk _ hl => hp.2 q sz tk hl⟩ hm'
  · rw [ite_eq_right hx]
    have hx0 : x = 0#64 := Classical.not_not.mp hx
    rw [ite_eq_left hx0, bagAdd_empty_left] at hm
    exact hK st bagEmpty m (LkDecodePreservesOn.refl _ _ _) (by rw [bagAdd_empty_left]; exact hm)

private theorem cm_array64_get : ∀ {xs : List (BitVec 64)} {p : BitVec 64} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length),
    i * 8 < 2 ^ 64 → (array64 p xs ⋆ R) m →
    ∃ R', (cell64 (p + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ R') m
  | [], _, _, _, _, hi, _, _ => nomatch hi
  | x :: xs, p, 0, R, m, _, _, hm => by
    simp only [array64, BitVec.ofNat_eq_ofNat, BitVec.zero_mul, BitVec.add_zero] at hm ⊢
    exact ⟨_, by fperm hm⟩
  | x :: xs, p, k + 1, R, m, hi, hfit, hm => by
    simp only [array64] at hm
    obtain ⟨R', h'⟩ := cm_array64_get (xs := xs) (p := p + 8#64) (i := k)
      (Nat.lt_of_succ_lt_succ hi) (by omega) (by fperm hm)
    have hEq : p + 8#64 + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (k + 1) * 8#64 := by
      have hk : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
      rw [hk, BitVec.add_mul, BitVec.one_mul]; bv_omega
    rw [hEq] at h'; exact ⟨R', h'⟩

private theorem cm_cell64_bytes_eq (a v : BitVec 64) :
    cell64 a v = Eq ((Int.toBytes 8 (toBits i64 v).toInt).At a) := by
  funext m; rfl

private theorem cm_cell64_disj_addrs {a b v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v1 ⋆ cell64 b v2 ⋆ R) m) :
    ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro i hi j hj heq
  obtain ⟨m1, m23, _, hd123, h1, h23⟩ := sep_iff.mp (by fperm hm :
    (cell64 a v1 ⋆ (cell64 b v2 ⋆ R)) m)
  obtain ⟨m2, _, hu23, _, h2, _⟩ := sep_iff.mp h23
  rw [cm_cell64_bytes_eq] at h1 h2; subst h1 h2
  have h1m : a + BitVec.ofNat 64 i ∈ (Int.toBytes 8 (toBits i64 v1).toInt).At a :=
    (mem_At_iff _ _ _).mpr ⟨i, by rw [Int.toBytes_length]; exact hi, rfl⟩
  have h2m : b + BitVec.ofNat 64 j ∈ (Int.toBytes 8 (toBits i64 v2).toInt).At b :=
    (mem_At_iff _ _ _).mpr ⟨j, by rw [Int.toBytes_length]; exact hj, rfl⟩
  rw [← heq] at h2m
  have h23m : a + BitVec.ofNat 64 i ∈ m23 := by
    rw [← hu23, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h2m
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd123 _)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1m, h23m⟩)

private def cm_erase_list (m : Mem 64) : List (BitVec 64) → Mem 64
  | [] => m
  | k :: ks => (cm_erase_list m ks).erase k

private theorem cm_getElem?_erase_list (m : Mem 64) (ks : List (BitVec 64)) (q : BitVec 64) :
    (cm_erase_list m ks)[q]? = if q ∈ ks then none else m[q]? := by
  induction ks with
  | nil => simp [cm_erase_list]
  | cons k ks ih =>
    simp only [cm_erase_list, Std.ExtHashMap.getElem?_erase, List.mem_cons]
    by_cases hqk : k = q
    · subst hqk; simp
    · have hbe : (k == q) = false := beq_false_of_ne hqk
      rw [hbe]; simp [Ne.symm hqk, ih]

private theorem cm_cell64_inside_disj {a old p pv : BitVec 64} {R Rp : Mem 64 → Prop} {m : Mem 64}
    (hdisj : ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hp : (cell64 p pv ⋆ Rp) m) (ha : (cell64 a old ⋆ R) m) :
    (cell64 a old ⋆ fun mR => R mR ∧ ∃ Rp0, (cell64 p pv ⋆ Rp0) mR) m := by
  obtain ⟨ma, mR, hu, hd, hma, hmR⟩ := sep_iff.mp ha
  obtain ⟨mp, mRp, hup, hdp, hmp, _⟩ := sep_iff.mp hp
  have hMpKeys : ∀ q, q ∈ mp ↔ q ∈ (List.range 8).map (fun i => p + BitVec.ofNat 64 i) := by
    intro q; rw [cm_cell64_bytes_eq] at hmp; rw [← hmp, mem_At_iff, List.mem_map]
    have hl : (Int.toBytes 8 (toBits i64 pv).toInt).length = 8 := Int.toBytes_length _ _
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by rw [hl]; exact List.mem_range.mp hi, rfl⟩
  have hNotA : ∀ q, q ∈ mp → q ∉ ma := by
    intro q hqp hqa; rw [cm_cell64_bytes_eq] at hmp hma
    rw [← hmp] at hqp; rw [← hma] at hqa
    have hl1 : (Int.toBytes 8 (toBits i64 pv).toInt).length = 8 := Int.toBytes_length _ _
    have hl2 : (Int.toBytes 8 (toBits i64 old).toInt).length = 8 := Int.toBytes_length _ _
    obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hqp
    obtain ⟨i, hi, hqi⟩ := (mem_At_iff _ _ _).mp hqa
    exact hdisj i (by omega) j (by omega) hqi.symm
  let ks : List (BitVec 64) := (List.range 8).map (fun i => p + BitVec.ofNat 64 i)
  let mRest : Mem 64 := cm_erase_list mR ks
  have hSub : ∀ q, q ∈ mp → mR[q]? = mp[q]? := fun q hq => by
    have hqNotRp : q ∉ mRp := fun h =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdp q)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hq, h⟩)
    have hm1 : m[q]? = mp[q]? := by
      rw [← hup, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hqNotRp]; cases mp[q]? <;> rfl
    have hm2 : m[q]? = mR[q]? := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
      cases hmRq : mR[q]?
      · simp [Std.ExtHashMap.getElem?_eq_none (hNotA q hq)]
      · rfl
    exact hm2.symm.trans hm1
  have hDisjPR : mp ∩ mRest = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro q hq
    rw [Std.ExtHashMap.mem_inter_iff] at hq
    have h1 : mRest[q]? = none := by
      dsimp only [mRest]; rw [cm_getElem?_erase_list, ite_eq_left ((hMpKeys q).mp hq.1)]
    exact (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hq.2 |> fun hs => by rw [h1] at hs; cases hs)
  have hUnPR : mp ∪ mRest = mR := by
    apply Std.ExtHashMap.ext_getElem?; intro q
    rw [Std.ExtHashMap.getElem?_union]
    by_cases hq : q ∈ mp
    · have hqNotR : q ∉ mRest := fun h =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hDisjPR q)
          (by rw [Std.ExtHashMap.mem_inter_iff]; exact ⟨hq, h⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hqNotR]; cases h : mp[q]? <;> simp [hSub q hq, h]
    · have hRestEq : mRest[q]? = mR[q]? := by
        dsimp only [mRest]; rw [cm_getElem?_erase_list, ite_eq_right (fun hk =>
          hq ((hMpKeys q).mpr hk))]
      rw [Std.ExtHashMap.getElem?_eq_none hq, hRestEq]; cases mR[q]? <;> rfl
  exact sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR, Eq mRest,
    sep_iff.mpr ⟨mp, mRest, hUnPR, hDisjPR, hmp, rfl⟩⟩

private theorem cm_cell64_from_R' {P : Mem 64 → Prop} {p pv : BitVec 64} {R : Mem 64 → Prop}
    {m' : Mem 64} (h : (P ⋆ fun mR => R mR ∧ ∃ Rp0, (cell64 p pv ⋆ Rp0) mR) m') :
    (P ⋆ R) m' ∧ ∃ Rp', (cell64 p pv ⋆ Rp') m' := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2, Rp0, h2p⟩ := sep_iff.mp h
  refine ⟨sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩, ?_⟩
  have h0 : (P ⋆ (cell64 p pv ⋆ Rp0)) m' := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2p⟩
  exact ⟨_, by fperm h0⟩

private theorem cm_extNat_pres_cell64 {e a p pv : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hd : ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hp : ∃ Rp, (cell64 p pv ⋆ Rp) m)
    (h : lkCps lkRoExtractNatLitSpec (e, a, ()) Q m) :
    lkCps lkRoExtractNatLitSpec (e, a, ())
      (fun r m' => Q r m' ∧ ∃ Rp', (cell64 p pv ⋆ Rp') m') m := by
  obtain ⟨Rp, hmp⟩ := hp
  rcases h with ⟨h0, hq⟩ | ⟨hd0, R, h1, h2, h3, h4, hq⟩ | ⟨h1, h2, R, a1, a2, a3, a4, a5, hq⟩ |
    ⟨h1, h2, h3, R, a1, a2, a3, a4, a5, a6, a7, hq⟩ |
    ⟨eH, lit, lH, nO, old, R, a1, a2, a3, a4, hm0, a5, a6, hq⟩ |
    ⟨mr, eH, lit, R, a1, a2, a3, a4, a5, a6, a7, hq⟩ |
    ⟨mr, eH, lit, lH, R, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hq⟩ |
    ⟨mr, eH, lit, lH, nO, old, R, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hm0, hq⟩
  · exact Or.inl ⟨h0, hq, Rp, hmp⟩
  · exact Or.inr (Or.inl ⟨hd0, R, h1, h2, h3, h4, hq, Rp, hmp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, R, a1, a2, a3, a4, a5, hq, Rp, hmp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, R, a1, a2, a3, a4, a5, a6, a7, hq, Rp, hmp⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eH, lit, lH, nO, old,
      fun mx => R mx ∧ ∀ mx',
        (cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆ cell64 (lit + 8#64) nO ⋆
          Eq mx) mx' → ∃ Rp0, (cell64 p pv ⋆ Rp0) mx',
      a1, a2, a3, a4, ?_, a5, a6, fun m' hm' => ?_⟩))))
    · have hm' := cm_cell64_inside_disj hd hmp (by fperm hm0 :
        (cell64 a old ⋆ (cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆
          cell64 (lit + 8#64) nO ⋆ R)) m)
      obtain ⟨ma, m2, hu, hdj, hma, hm2, Rp0, h2p⟩ := sep_iff.mp hm'
      obtain ⟨mC, mR0, hu2, hd2, hmC, hmR0⟩ := sep_iff.mp (by fperm hm2 :
        ((cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆ cell64 (lit + 8#64) nO) ⋆ R) m2)
      have h0 : (cell64 a old ⋆ ((cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆
          cell64 (lit + 8#64) nO) ⋆ fun mx => R mx ∧ ∀ mx',
          (cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆ cell64 (lit + 8#64) nO ⋆
            Eq mx) mx' → ∃ Rp0, (cell64 p pv ⋆ Rp0) mx')) m :=
        sep_iff.mpr ⟨ma, m2, hu, hdj, hma,
          sep_iff.mpr ⟨mC, mR0, hu2, hd2, hmC, hmR0, fun mx' hmx' => by
            obtain ⟨mC', mR', hu', hd', hmC', hmR'⟩ := sep_iff.mp (by fperm hmx' :
              ((cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆ cell64 (lit + 8#64) nO) ⋆
                Eq mR0) mx')
            subst hmR'
            have hEqC : mC' = mC := by
              obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp (by fperm hmC :
                (cell64 e eH ⋆ (cell64 (e + 8#64) lit ⋆ (cell64 lit lH ⋆
                  cell64 (lit + 8#64) nO))) mC)
              obtain ⟨a2, b2, hu2', _, ha2, hb2⟩ := sep_iff.mp (by fperm hmC' :
                (cell64 e eH ⋆ (cell64 (e + 8#64) lit ⋆ (cell64 lit lH ⋆
                  cell64 (lit + 8#64) nO))) mC')
              obtain ⟨c1, d1, huc1, _, hc1, hd1⟩ := sep_iff.mp hb1
              obtain ⟨c2, d2, huc2, _, hc2, hd2⟩ := sep_iff.mp hb2
              obtain ⟨e1, f1, hue1, _, he1, hf1⟩ := sep_iff.mp hd1
              obtain ⟨e2, f2, hue2, _, he2, hf2⟩ := sep_iff.mp hd2
              rw [cm_cell64_bytes_eq] at ha1 ha2 hc1 hc2 he1 he2 hf1 hf2
              rw [← hu1, ← hu2', ← huc1, ← huc2, ← hue1, ← hue2,
                ha1.symm.trans ha2, hc1.symm.trans hc2, he1.symm.trans he2, hf1.symm.trans hf2]
            rw [← hu', hEqC, hu2]; exact ⟨Rp0, h2p⟩⟩⟩
      fperm h0
    · obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp (by fperm hm' :
        (cell64 a nO ⋆ ((cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆
          cell64 (lit + 8#64) nO) ⋆ fun mx => R mx ∧ ∀ mx',
          (cell64 e eH ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lH ⋆ cell64 (lit + 8#64) nO ⋆
            Eq mx) mx' → ∃ Rp0, (cell64 p pv ⋆ Rp0) mx')) m')
      obtain ⟨mC', mR', hu2', hd2', hmC', hmR', hRp'⟩ := sep_iff.mp hm2'
      obtain ⟨Rp0, h2p⟩ := hRp' m2' (by
        have h0 := sep_iff.mpr ⟨mC', mR', hu2', hd2', hmC', rfl⟩; fperm h0)
      refine ⟨hq m' (sep_mono (P := fun mx => R mx ∧ _) (fun _ hx => hx.1) (by fperm hm') |>
        fun h => by fperm h), ?_⟩
      have hComb : (cell64 a nO ⋆ (cell64 p pv ⋆ Rp0)) m' :=
        sep_iff.mpr ⟨m1', m2', hu', hd', hm1', h2p⟩
      exact ⟨_, by fperm hComb⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mr, eH, lit, R, a1, a2, a3, a4, a5, a6, a7, hq, Rp, hmp⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mr, eH, lit, lH, R, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hq, Rp, hmp⟩))))))
  · have hm' := cm_cell64_inside_disj hd hmp (by fperm hm0 : (cell64 a old ⋆ (Eq mr ⋆ R)) m)
    obtain ⟨ma, m2, hu, hdj, hma, hm2, Rp0, h2p⟩ := sep_iff.mp hm'
    obtain ⟨mr0, mR0, hu2, hd2, hmr0, hmR0⟩ := sep_iff.mp hm2; subst hmr0
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mr, eH, lit, lH, nO, old, Eq mR0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_,
        fun m' hm' => ?_⟩))))))
    · have h0 := sep_iff.mpr ⟨ma, m2, hu, hdj, hma,
        sep_iff.mpr ⟨mr, mR0, hu2, hd2, rfl, rfl⟩⟩; fperm h0
    · obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp (by fperm hm' :
        (cell64 a nO ⋆ (Eq mr ⋆ Eq mR0)) m')
      obtain ⟨ma', mb', hub', hdb', hma', hmb'⟩ := sep_iff.mp hm2'; subst hma' hmb'
      have hm2Eq : m2' = m2 := by rw [← hub', hu2]
      refine ⟨hq m' (sep_mono (P := Eq mR0) (fun _ hx => hx ▸ hmR0) (by fperm hm') |>
        fun h => by fperm h), ?_⟩
      have hComb : (cell64 a nO ⋆ (cell64 p pv ⋆ Rp0)) m' :=
        sep_iff.mpr ⟨m1', m2', hu', hd', hm1', hm2Eq ▸ h2p⟩
      exact ⟨_, by fperm hComb⟩

private theorem cm_natU64_pres_cell64 {o a p pv : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hd : ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hp : ∃ Rp, (cell64 p pv ⋆ Rp) m)
    (h : lkCps lkRoNatToU64Spec (o, a, ()) Q m) :
    lkCps lkRoNatToU64Spec (o, a, ())
      (fun r m' => Q r m' ∧ ∃ Rp', (cell64 p pv ⋆ Rp') m') m := by
  obtain ⟨Rp, hmp⟩ := hp
  rcases h with ⟨old, R, h1, hm0, hq⟩ | ⟨hdr, mpA, mpD, v, old, R, h1, h2, hm0, h3, h4, h5, h6,
    h7⟩ |
    ⟨mr, n, old, R, hrn, hm0, hlt, hge⟩
  · have hm' := cm_cell64_inside_disj hd hmp hm0
    exact Or.inl ⟨old, _, h1, hm', fun m' hm1 =>
      let ⟨hA, hB⟩ := cm_cell64_from_R' hm1; ⟨hq m' hA, hB⟩⟩
  · have hm' := cm_cell64_inside_disj hd hmp (by fperm hm0 :
      (cell64 a old ⋆ ((lkMpzCell o hdr mpA 1#32 mpD ⋆ cell64 mpD v) ⋆ R)) m)
    obtain ⟨ma, m2, hu, hdj, hma, hm2, Rp0, h2p⟩ := sep_iff.mp hm'
    obtain ⟨mC, mR0, hu2, hd2, hmC, hmR0⟩ := sep_iff.mp hm2
    refine Or.inr (Or.inl ⟨hdr, mpA, mpD, v, old, Eq mR0, h1, h2, ?_, h3, h4, h5, h6, ?_⟩)
    · have h0 := sep_iff.mpr ⟨ma, m2, hu, hdj, hma, sep_iff.mpr ⟨mC, mR0, hu2, hd2, hmC, rfl⟩⟩
      fperm h0
    · by_cases hv : v.ule 0x7FFFFFFFFFFFFFFF#64
      · rw [ite_eq_left hv] at h7 ⊢; exact ⟨h7, Rp, hmp⟩
      · rw [ite_eq_right hv] at h7 ⊢; intro m' hm1
        obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp (by fperm hm1 :
          (cell64 a v ⋆ ((lkMpzCell o hdr mpA 1#32 mpD ⋆ cell64 mpD v) ⋆ Eq mR0)) m')
        obtain ⟨mC', mR', hu2', hd2', hmC', hmR'⟩ := sep_iff.mp hm2'; subst hmR'
        have hEqC : mC' = mC := by
          obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hmC
          obtain ⟨a2, b2, hu2'', _, ha2, hb2⟩ := sep_iff.mp hmC'
          rw [cm_cell64_bytes_eq] at hb1 hb2
          unfold lkMpzCell at ha1 ha2
          obtain ⟨x1, y1, hux1, _, hx1, hy1⟩ := sep_iff.mp (by fperm ha1 :
            (cell64 o hdr ⋆ (cell (t := i32) (o + 8#64) mpA ⋆
              (cell (t := i32) (o + 12#64) 1#32 ⋆ cell64 (o + 16#64) mpD))) a1)
          obtain ⟨x2, y2, hux2, _, hx2, hy2⟩ := sep_iff.mp (by fperm ha2 :
            (cell64 o hdr ⋆ (cell (t := i32) (o + 8#64) mpA ⋆
              (cell (t := i32) (o + 12#64) 1#32 ⋆ cell64 (o + 16#64) mpD))) a2)
          obtain ⟨p1, q1, hup1, _, hp1, hq1⟩ := sep_iff.mp hy1
          obtain ⟨p2, q2, hup2, _, hp2, hq2⟩ := sep_iff.mp hy2
          obtain ⟨r1, s1, hur1, _, hr1, hs1⟩ := sep_iff.mp hq1
          obtain ⟨r2, s2, hur2, _, hr2, hs2⟩ := sep_iff.mp hq2
          rw [cm_cell64_bytes_eq] at hx1 hx2 hs1 hs2
          have hpEq : p1 = p2 := by unfold cell at hp1 hp2; exact hp1.symm.trans hp2
          have hrEq : r1 = r2 := by unfold cell at hr1 hr2; exact hr1.symm.trans hr2
          rw [← hu1, ← hu2'', ← hux1, ← hux2, ← hup1, ← hup2, ← hur1, ← hur2,
            hx1.symm.trans hx2, hpEq, hrEq, hs1.symm.trans hs2, hb1.symm.trans hb2]
        have hm2Eq : m2' = m2 := by rw [← hu2', hEqC, hu2]
        refine ⟨h7 m' (sep_mono (P := Eq mR0) (fun _ hx => hx ▸ hmR0) (by fperm hm1) |>
          fun h => by fperm h), ?_⟩
        have hComb : (cell64 a v ⋆ (cell64 p pv ⋆ Rp0)) m' :=
          sep_iff.mpr ⟨m1', m2', hu', hd', hm1', hm2Eq ▸ h2p⟩
        exact ⟨_, by fperm hComb⟩
  · have hm' := cm_cell64_inside_disj hd hmp (by fperm hm0 : (cell64 a old ⋆ (Eq mr ⋆ R)) m)
    obtain ⟨ma, m2, hu, hdj, hma, hm2, Rp0, h2p⟩ := sep_iff.mp hm'
    obtain ⟨mr0, mR0, hu2, hd2, hmr0, hmR0⟩ := sep_iff.mp hm2; subst hmr0
    refine Or.inr (Or.inr ⟨mr, n, old, Eq mR0, hrn, ?_, fun hn m' hm1 => ?_,
      fun hn => ⟨hge hn, Rp, hmp⟩⟩)
    · have h0 := sep_iff.mpr ⟨ma, m2, hu, hdj, hma, sep_iff.mpr ⟨mr, mR0, hu2, hd2, rfl, rfl⟩⟩
      fperm h0
    · obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp (by fperm hm1 :
        (cell64 a (BitVec.ofNat 64 n) ⋆ (Eq mr ⋆ Eq mR0)) m')
      obtain ⟨mr', mR', hu2', _, hmr', hmR'⟩ := sep_iff.mp hm2'; subst hmr' hmR'
      have hm2Eq : m2' = m2 := by rw [← hu2', hu2]
      refine ⟨hlt hn m' (sep_mono (P := Eq mR0) (fun _ hx => hx ▸ hmR0) (by fperm hm1) |>
        fun h => by fperm h), ?_⟩
      have hComb : (cell64 a (BitVec.ofNat 64 n) ⋆ (cell64 p pv ⋆ Rp0)) m' :=
        sep_iff.mpr ⟨m1', m2', hu', hd', hm1', hm2Eq ▸ h2p⟩
      exact ⟨_, by fperm hComb⟩

private theorem cm_sbLen_pres_cell64 {o a p pv : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hd : ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hp : ∃ Rp, (cell64 p pv ⋆ Rp) m)
    (h : lkCps lkRoSizedBytesLenSpec (o, a, ()) Q m) :
    lkCps lkRoSizedBytesLenSpec (o, a, ())
      (fun r m' => Q r m' ∧ ∃ Rp', (cell64 p pv ⋆ Rp') m') m := by
  obtain ⟨Rp, hmp⟩ := hp
  rcases h with ⟨mr, n, old, R, hrn, hm0, hok, hfail⟩
  have hm' := cm_cell64_inside_disj hd hmp (by fperm hm0 : (cell64 a old ⋆ (Eq mr ⋆ R)) m)
  obtain ⟨ma, m2, hu, hdj, hma, hm2, Rp0, h2p⟩ := sep_iff.mp hm'
  obtain ⟨mr0, mR0, hu2, hd2, hmr0, hmR0⟩ := sep_iff.mp hm2; subst hmr0
  have hStep : ∀ (v' : BitVec 64) (m' : Mem 64),
      (Eq mr ⋆ cell64 a v' ⋆ Eq mR0) m' →
      (Eq mr ⋆ cell64 a v' ⋆ R) m' ∧ ∃ Rp', (cell64 p pv ⋆ Rp') m' := fun v' m' hm1 => by
    obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp (by fperm hm1 :
      (cell64 a v' ⋆ (Eq mr ⋆ Eq mR0)) m')
    obtain ⟨mr', mR', hu2', _, hmr', hmR'⟩ := sep_iff.mp hm2'; subst hmr' hmR'
    have hm2Eq : m2' = m2 := by rw [← hu2', hu2]
    refine ⟨sep_mono (P := Eq mR0) (fun _ hx => hx ▸ hmR0) (by fperm hm1) |> fun h => by fperm h,
      ?_⟩
    have hComb : (cell64 a v' ⋆ (cell64 p pv ⋆ Rp0)) m' :=
      sep_iff.mpr ⟨m1', m2', hu', hd', hm1', hm2Eq ▸ h2p⟩
    exact ⟨_, by fperm hComb⟩
  refine ⟨mr, n, old, Eq mR0, hrn, ?_,
    fun bl m' h1 h2 hm1 => let ⟨hA, hB⟩ := hStep _ m' hm1; ⟨hok bl m' h1 h2 hA, hB⟩,
    fun v' m' hm1 => let ⟨hA, hB⟩ := hStep v' m' hm1; ⟨hfail v' m' hA, hB⟩⟩
  have h0 := sep_iff.mpr ⟨ma, m2, hu, hdj, hma, sep_iff.mpr ⟨mr, mR0, hu2, hd2, rfl, rfl⟩⟩
  fperm h0

private theorem cm_roIsPtr_pres {e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkCps lkRoIsPtrSpec (e, ()) Q m) :
    lkCps lkRoIsPtrSpec (e, ()) (fun r m' => Q r m' ∧ m' = m) m := by
  dsimp only [lkRoIsPtrSpec, lkCps] at h ⊢
  by_cases hc : (e != 0#64 && (e &&& 1#64) == 0#64) = true
  · rw [ite_eq_left hc] at h ⊢; exact ⟨h, rfl⟩
  · rw [ite_eq_right hc] at h ⊢; exact ⟨h, rfl⟩

private theorem cm_roObjTag_pres {e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkCps lkRoObjTagSpec (e, ()) Q m) :
    lkCps lkRoObjTagSpec (e, ()) (fun r m' => Q r m' ∧ m' = m) m := by
  dsimp only [lkRoObjTagSpec, lkCps] at h ⊢
  rcases h with ⟨a, hq⟩ | ⟨a, hq⟩ | ⟨h1, R, a1, a2, a3, hq⟩
  · exact Or.inl ⟨a, hq, rfl⟩
  · exact Or.inr (Or.inl ⟨a, hq, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, R, a1, a2, a3, hq, rfl⟩)

private theorem cm_roCtorGet_pres {e : BitVec 64} {i : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (h : lkCps lkRoCtorGetSpec (e, i, ()) Q m) :
    lkCps lkRoCtorGetSpec (e, i, ()) (fun r m' => Q r m' ∧ m' = m) m := by
  dsimp only [lkRoCtorGetSpec, lkCps] at h ⊢
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, hq, rfl⟩

private theorem cm_roGnd_pres {e : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkCps lkRoExprIsGroundSpec (e, ()) Q m) :
    lkCps lkRoExprIsGroundSpec (e, ()) (fun r m' => Q r m' ∧ m' = m) m := by
  dsimp only [lkRoExprIsGroundSpec, lkCps] at h ⊢
  rcases h with ⟨a, hq⟩ | ⟨h1, R, a1, a2, a3, a4, hq⟩ | ⟨h1, d, R, a1, a2, a3, a4, hq⟩
  · exact Or.inl ⟨a, hq, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, R, a1, a2, a3, a4, hq, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, d, R, a1, a2, a3, a4, hq, rfl⟩)

private theorem cm_roIsPtr_mono : SpecMono lkRoIsPtrSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h0 hi
  dsimp only [lkRoIsPtrSpec] at h0 ⊢
  by_cases hc : (e != 0#64 && (e &&& 1#64) == 0#64) = true
  · rw [ite_eq_left hc] at h0 ⊢; exact hi _ _ h0
  · rw [ite_eq_right hc] at h0 ⊢; exact hi _ _ h0

private theorem cm_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h0 hi
  dsimp only [lkRoObjTagSpec] at h0 ⊢
  rcases h0 with ⟨a, q⟩ | ⟨a, q⟩ | ⟨a, b, c, d, f, q⟩
  · exact Or.inl ⟨a, hi _ _ q⟩
  · exact Or.inr (Or.inl ⟨a, hi _ _ q⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, d, f, hi _ _ q⟩)

private theorem cm_roCtorGet_mono : SpecMono lkRoCtorGetSpec := by
  rintro ⟨e, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, q⟩ hi; exact ⟨v, R, hm, hi _ _ q⟩

private theorem cm_roGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h0 hi
  dsimp only [lkRoExprIsGroundSpec] at h0 ⊢
  rcases h0 with ⟨a, q⟩ | ⟨h1, R, a1, a2, a3, a4, q⟩ | ⟨h1, d, R, a1, a2, a3, a4, q⟩
  · exact Or.inl ⟨a, hi _ _ q⟩
  · exact Or.inr (Or.inl ⟨h1, R, a1, a2, a3, a4, hi _ _ q⟩)
  · exact Or.inr (Or.inr ⟨h1, d, R, a1, a2, a3, a4, hi _ _ q⟩)

private theorem cm_strEq_pres {ro : RoState} {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [i32]} (h : lkCps (lkSfNbStrEqSliceRealSpec ro) xs Q m) :
    lkCps (lkSfNbStrEqSliceRealSpec ro) xs (fun r m' => Q r m' ∧ m' = m) m := by
  rcases xs with ⟨sO, ptr, len, ⟨⟩⟩
  dsimp only [lkSfNbStrEqSliceRealSpec, lkSfNbStrEqSliceSpec, lkCps] at h ⊢
  by_cases hm : len = 0xFFFFFFFFFFFFFFFF#64; · rw [ite_eq_left hm] at h ⊢; exact ⟨h, rfl⟩
  rw [ite_eq_right hm] at h ⊢
  refine lkCps_mono cm_roIsPtr_mono (cm_roIsPtr_pres h) fun ⟨ip, ⟨⟩⟩ m1 ⟨h1, hm1⟩ => ?_
  rcases hm1 with rfl; dsimp only at h1 ⊢
  by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact ⟨h1, rfl⟩
  rw [ite_eq_right hip] at h1 ⊢
  refine lkCps_mono cm_roObjTag_mono (cm_roObjTag_pres h1) fun ⟨tg, ⟨⟩⟩ m2 ⟨h2, hm2⟩ => ?_
  rcases hm2 with rfl; dsimp only at h2 ⊢
  by_cases htg : tg ≠ 249#32; · rw [ite_eq_left htg] at h2 ⊢; exact ⟨h2, rfl⟩
  rw [ite_eq_right htg] at h2 ⊢; rcases h2 with ⟨sz, R0, hm0, hbr⟩; refine ⟨sz, R0, hm0, ?_⟩
  by_cases hsz : sz ≠ len + 1#64; · rw [ite_eq_left hsz] at hbr ⊢; exact ⟨hbr, rfl⟩
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨bsS, bsP, Rs, Rp, h1, h2, h3, h4, hq⟩
  exact ⟨bsS, bsP, Rs, Rp, h1, h2, h3, h4, hq, rfl⟩

private theorem cm_roNameEqLoop_pres {ro : RoState} (s : BitVec 64) :
    ∀ (rem : Nat) (nm pos : BitVec 64) (m : Mem 64) (K : Post [i32]),
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s rem nm pos m K →
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s rem nm pos m
        (fun r m' => K r m' ∧ m' = m)
  | 0, _, _, _, _, h => ⟨h, rfl⟩
  | rem + 1, nm, pos, m, K, h => by
    dsimp only [lkSfNbRoNameEqLoopSpec] at h ⊢
    refine lkCps_mono cm_roIsPtr_mono (cm_roIsPtr_pres h) fun ⟨ip, ⟨⟩⟩ m1 ⟨h1, hm1⟩ => ?_
    subst m1; dsimp only at h1 ⊢
    by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact ⟨h1, rfl⟩
    rw [ite_eq_right hip] at h1 ⊢
    refine lkCps_mono cm_roObjTag_mono (cm_roObjTag_pres h1) fun ⟨tg, ⟨⟩⟩ m2 ⟨h2, hm2⟩ => ?_
    subst m2; dsimp only at h2 ⊢
    by_cases htg : tg ≠ 1#32; · rw [ite_eq_left htg] at h2 ⊢; exact ⟨h2, rfl⟩
    rw [ite_eq_right htg] at h2 ⊢
    rcases h2 with ⟨bs, Rfs, hfs1, hfs2, hmfs, h3⟩
    refine ⟨bs, Rfs, hfs1, hfs2, hmfs, ?_⟩; dsimp only at h3 ⊢
    by_cases hsl : pos - BitVec.ofNat 64 (findSegStartPure bs pos.toNat) = 0#64
    · rw [ite_eq_left hsl] at h3 ⊢; exact ⟨h3, rfl⟩
    rw [ite_eq_right hsl] at h3 ⊢
    refine lkCps_mono cm_roCtorGet_mono (cm_roCtorGet_pres h3) fun ⟨segO, ⟨⟩⟩ m4 ⟨h4, hm4⟩ => ?_
    subst m4; dsimp only at h4 ⊢
    refine lkCps_mono (lkSfNbStrEqSliceRealSpec_mono ro) (cm_strEq_pres h4)
      fun ⟨eq, ⟨⟩⟩ m5 ⟨h5, hm5⟩ => ?_; subst m5; dsimp only at h5 ⊢
    by_cases heq : eq = 0#32; · rw [ite_eq_left heq] at h5 ⊢; exact ⟨h5, rfl⟩
    rw [ite_eq_right heq] at h5 ⊢
    refine lkCps_mono cm_roCtorGet_mono (cm_roCtorGet_pres h5) fun ⟨pre, ⟨⟩⟩ m6 ⟨h6, hm6⟩ => ?_
    subst m6; dsimp only at h6 ⊢
    by_cases hst : BitVec.ofNat 64 (findSegStartPure bs pos.toNat) = 0#64
    · rw [ite_eq_left hst] at h6 ⊢; exact ⟨h6, rfl⟩
    rw [ite_eq_right hst] at h6 ⊢
    by_cases hp' : BitVec.ofNat 64 (findSegStartPure bs pos.toNat) - 1#64 = 0#64
    · rw [ite_eq_left hp'] at h6 ⊢; exact ⟨h6, rfl⟩
    rw [ite_eq_right hp'] at h6 ⊢
    exact cm_roNameEqLoop_pres s rem pre _ m K h6

private theorem cm_tableFindLoop_pres {ro : RoState} (tbl nEnt nm : BitVec 64) :
    ∀ (idx : Nat) (es : List NativeBinEntryVal) (m : Mem 64) (K : Post [i64]),
      lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl nEnt nm idx es m K →
      lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl nEnt nm idx es m
        (fun r m' => K r m' ∧ m' = m)
  | _, [], _, _, h => ⟨h, rfl⟩
  | idx, e :: es, m, K, ⟨hEnt, hbr⟩ => by
    refine ⟨hEnt, ?_⟩
    by_cases hfn : e.fnPtr ≠ 0#64 ∧ e.outLen = 0#64
    · rw [ite_eq_left hfn] at hbr ⊢
      have hDot : lkCps (lkSfNbRoNameEqDottedRealSpec ro) (nm, e.trigPtr, e.trigLen, ())
          (fun r m' => (if r.1 ≠ 0#32 then K (BitVec.ofNat 64 idx, ()) m'
            else lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl nEnt nm
              (idx + 1) es m' K) ∧ m' = m) m := by
        dsimp only [lkSfNbRoNameEqDottedRealSpec, lkSfNbRoNameEqDottedSpec, lkCps] at hbr ⊢
        by_cases hbad : e.trigPtr = 0#64 ∨ e.trigLen = 0#64
        · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr, rfl⟩
        · rw [ite_eq_right hbad] at hbr ⊢
          exact cm_roNameEqLoop_pres e.trigPtr 64 nm e.trigLen m _ hbr
      refine lkCps_mono (lkSfNbRoNameEqDottedRealSpec_mono ro) hDot fun ⟨ok, ⟨⟩⟩ m' ⟨hk, hmeq⟩ => ?_
      subst m'; dsimp only at hk ⊢
      by_cases hok : ok ≠ 0#32
      · rw [ite_eq_left hok] at hk ⊢; exact ⟨hk, rfl⟩
      · rw [ite_eq_right hok] at hk ⊢; exact cm_tableFindLoop_pres tbl nEnt nm (idx + 1) es m K hk
    · rw [ite_eq_right hfn] at hbr ⊢
      exact cm_tableFindLoop_pres tbl nEnt nm (idx + 1) es m K hbr

public section

/-- **Disjoint-Cell Frame Preservation for `lkSfNbRecognizeTriggerRealSpec`:**
proves that `lk_sf_nb_recognize_trigger` preserves ANY `cell64 p pv` disjoint from the 56-byte
`LkSfNativeBinTrig` (`out + 0 .. out + 48`), letting MR 119's 8-word
`lkSfNbRecognizeTrigger_decode_rooted_total_safe` plug directly into `KernelV2.lean`'s 56-byte
`nbTrig` immediately preceding `nbCtx` (`nbCtx = nbTrig + 56#64`)! -/
theorem lkSfNbRecognizeTriggerRealSpec_pres_cell64 {ro : RoState} {e tbl nEnt out p pv : BitVec 64}
    {m : Mem 64} {Q : Post [i32]}
    (hd0 : ∀ i < 8, ∀ j < 8, out + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hd8 : ∀ i < 8, ∀ j < 8, out + 8#64 + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hd16 : ∀ i < 8, ∀ j < 8, out + 16#64 + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hd24 : ∀ i < 8, ∀ j < 8, out + 24#64 + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hd32 : ∀ i < 8, ∀ j < 8, out + 32#64 + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hd40 : ∀ i < 8, ∀ j < 8, out + 40#64 + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hd48 : ∀ i < 8, ∀ j < 8, out + 48#64 + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j)
    (hp : ∃ Rp, (cell64 p pv ⋆ Rp) m)
    (h : lkCps (lkSfNbRecognizeTriggerRealSpec ro) (e, tbl, nEnt, out, ()) Q m) :
    lkCps (lkSfNbRecognizeTriggerRealSpec ro) (e, tbl, nEnt, out, ())
      (fun r m' => Q r m' ∧ ∃ Rp', (cell64 p pv ⋆ Rp') m') m := by
  have hIpM := cm_roIsPtr_mono
  have hTgM := cm_roObjTag_mono
  have hGtM := cm_roCtorGet_mono
  have hGdM := cm_roGnd_mono
  have hExtM : SpecMono lkRoExtractNatLitSpec := by
    rintro ⟨e0, a0, ⟨⟩⟩ m0 Q1 Q2 _ _ h0 hi
    dsimp only [lkRoExtractNatLitSpec] at h0 ⊢
    rcases h0 with ⟨a, q⟩ | ⟨a, b, c, d, f, g, q⟩ | ⟨a, b, c, d, f, g, i, j, q⟩ |
      ⟨a, b, c, d, f, g, i, j, k, l, m1, q⟩ | ⟨a, b, c, d, f, g, i, j, k, l, hm, n1, n2, q⟩ |
      ⟨a, b, c, d, f, g, i, j, k, l, n1, q⟩ | ⟨a, b, c, d, f, g, i, j, k, l, n1, n2, n3, n4, n5,
        q⟩ |
      ⟨a, b, c, d, f, g, i, j, k, l, n1, n2, n3, n4, n5, n6, n7, hm, q⟩
    · exact Or.inl ⟨a, hi _ _ q⟩
    · exact Or.inr (Or.inl ⟨a, b, c, d, f, g, hi _ _ q⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, d, f, g, i, j, hi _ _ q⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, d, f, g, i, j, k, l, m1, hi _ _ q⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, c, d, f, g, i, j, k, l, hm, n1, n2, fun m' hm' => hi _ _ (q m' hm')⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, c, d, f, g, i, j, k, l, n1, hi _ _ q⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, c, d, f, g, i, j, k, l, n1, n2, n3, n4, n5, hi _ _ q⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a, b, c, d, f, g, i, j, k, l, n1, n2, n3, n4, n5, n6, n7, hm,
          fun m' hm' => hi _ _ (q m' hm')⟩))))))
  have hNuM : SpecMono lkRoNatToU64Spec := by
    rintro ⟨o0, a0, ⟨⟩⟩ m0 Q1 Q2 _ _ h0 hi
    dsimp only [lkRoNatToU64Spec] at h0 ⊢
    rcases h0 with ⟨a, b, c, d, q⟩ | ⟨a, b, c, v, g, i, j, k, l, n1, n2, n3, n4, q⟩ |
      ⟨a, b, c, d, f, g, q1, q2⟩
    · exact Or.inl ⟨a, b, c, d, fun m' hm' => hi _ _ (q m' hm')⟩
    · refine Or.inr (Or.inl ⟨a, b, c, v, g, i, j, k, l, n1, n2, n3, n4, ?_⟩)
      by_cases hv : v.ule 0x7FFFFFFFFFFFFFFF#64
      · rw [ite_eq_left hv] at q ⊢; exact hi _ _ q
      · rw [ite_eq_right hv] at q ⊢; exact fun m' hm' => hi _ _ (q m' hm')
    · exact Or.inr (Or.inr ⟨a, b, c, d, f, g,
        fun hn m' hm' => hi _ _ (q1 hn m' hm'), fun hn => hi _ _ (q2 hn)⟩)
  have hSlM : SpecMono lkRoSizedBytesLenSpec := by
    rintro ⟨o0, a0, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨a, b, c, d, f, g, q1, q2⟩ hi
    exact ⟨a, b, c, d, f, g, fun bl m' h1 h2 hm' => hi _ _ (q1 bl m' h1 h2 hm'),
      fun v' m' hm' => hi _ _ (q2 v' m' hm')⟩
  dsimp only [lkSfNbRecognizeTriggerRealSpec, lkSfNbRecognizeTriggerSpec, lkCps] at h ⊢
  refine lkCps_mono hIpM (cm_roIsPtr_pres h) fun ⟨ip0, ⟨⟩⟩ m1 ⟨h1, hm1⟩ => ?_; subst m1
  by_cases c1 : ip0 = 0#32; · rw [ite_eq_left c1] at h1 ⊢; exact ⟨h1, hp⟩
  rw [ite_eq_right c1] at h1 ⊢
  refine lkCps_mono hTgM (cm_roObjTag_pres h1) fun ⟨tg0, ⟨⟩⟩ m2 ⟨h2, hm2⟩ => ?_; subst m2
  by_cases c2 : tg0 ≠ 5#32; · rw [ite_eq_left c2] at h2 ⊢; exact ⟨h2, hp⟩
  rw [ite_eq_right c2] at h2 ⊢
  refine lkCps_mono hGdM (cm_roGnd_pres h2) fun ⟨gd0, ⟨⟩⟩ m3 ⟨h3, hm3⟩ => ?_; subst m3
  by_cases c3 : gd0 = 0#32; · rw [ite_eq_left c3] at h3 ⊢; exact ⟨h3, hp⟩
  rw [ite_eq_right c3] at h3 ⊢
  refine lkCps_mono hGtM (cm_roCtorGet_pres h3) fun ⟨aH, ⟨⟩⟩ m4 ⟨h4, hm4⟩ => ?_; subst m4
  refine lkCps_mono hGtM (cm_roCtorGet_pres h4) fun ⟨e1, ⟨⟩⟩ m5 ⟨h5, hm5⟩ => ?_; subst m5
  refine lkCps_mono hIpM (cm_roIsPtr_pres h5) fun ⟨ip1, ⟨⟩⟩ m6 ⟨h6, hm6⟩ => ?_; subst m6
  by_cases c6 : ip1 = 0#32; · rw [ite_eq_left c6] at h6 ⊢; exact ⟨h6, hp⟩
  rw [ite_eq_right c6] at h6 ⊢
  refine lkCps_mono hTgM (cm_roObjTag_pres h6) fun ⟨tg1, ⟨⟩⟩ m7 ⟨h7, hm7⟩ => ?_; subst m7
  by_cases c7 : tg1 ≠ 5#32; · rw [ite_eq_left c7] at h7 ⊢; exact ⟨h7, hp⟩
  rw [ite_eq_right c7] at h7 ⊢
  refine lkCps_mono hGtM (cm_roCtorGet_pres h7) fun ⟨aW, ⟨⟩⟩ m8 ⟨h8, hm8⟩ => ?_; subst m8
  refine lkCps_mono hGtM (cm_roCtorGet_pres h8) fun ⟨e2, ⟨⟩⟩ m9 ⟨h9, hm9⟩ => ?_; subst m9
  refine lkCps_mono hIpM (cm_roIsPtr_pres h9) fun ⟨ip2, ⟨⟩⟩ m10 ⟨h10, hm10⟩ => ?_; subst m10
  by_cases c10 : ip2 = 0#32; · rw [ite_eq_left c10] at h10 ⊢; exact ⟨h10, hp⟩
  rw [ite_eq_right c10] at h10 ⊢
  refine lkCps_mono hTgM (cm_roObjTag_pres h10) fun ⟨tg2, ⟨⟩⟩ m11 ⟨h11, hm11⟩ => ?_; subst m11
  by_cases c11 : tg2 ≠ 5#32; · rw [ite_eq_left c11] at h11 ⊢; exact ⟨h11, hp⟩
  rw [ite_eq_right c11] at h11 ⊢
  refine lkCps_mono hGtM (cm_roCtorGet_pres h11) fun ⟨aB1, ⟨⟩⟩ m12 ⟨h12, hm12⟩ => ?_; subst m12
  refine lkCps_mono hGtM (cm_roCtorGet_pres h12) fun ⟨e3, ⟨⟩⟩ m13 ⟨h13, hm13⟩ => ?_; subst m13
  refine lkCps_mono hIpM (cm_roIsPtr_pres h13) fun ⟨ip3, ⟨⟩⟩ m14 ⟨h14, hm14⟩ => ?_; subst m14
  by_cases c14 : ip3 = 0#32; · rw [ite_eq_left c14] at h14 ⊢; exact ⟨h14, hp⟩
  rw [ite_eq_right c14] at h14 ⊢
  refine lkCps_mono hTgM (cm_roObjTag_pres h14) fun ⟨tg3, ⟨⟩⟩ m15 ⟨h15, hm15⟩ => ?_; subst m15
  by_cases c15 : tg3 ≠ 5#32; · rw [ite_eq_left c15] at h15 ⊢; exact ⟨h15, hp⟩
  rw [ite_eq_right c15] at h15 ⊢
  refine lkCps_mono hGtM (cm_roCtorGet_pres h15) fun ⟨aB0, ⟨⟩⟩ m16 ⟨h16, hm16⟩ => ?_; subst m16
  refine lkCps_mono hGtM (cm_roCtorGet_pres h16) fun ⟨hd, ⟨⟩⟩ m17 ⟨h17, hm17⟩ => ?_; subst m17
  refine lkCps_mono hIpM (cm_roIsPtr_pres h17) fun ⟨ipH, ⟨⟩⟩ m18 ⟨h18, hm18⟩ => ?_; subst m18
  by_cases c18 : ipH = 0#32; · rw [ite_eq_left c18] at h18 ⊢; exact ⟨h18, hp⟩
  rw [ite_eq_right c18] at h18 ⊢
  refine lkCps_mono hTgM (cm_roObjTag_pres h18) fun ⟨tgH, ⟨⟩⟩ m19 ⟨h19, hm19⟩ => ?_; subst m19
  by_cases c19 : tgH ≠ 4#32; · rw [ite_eq_left c19] at h19 ⊢; exact ⟨h19, hp⟩
  rw [ite_eq_right c19] at h19 ⊢
  refine lkCps_mono hGtM (cm_roCtorGet_pres h19) fun ⟨us, ⟨⟩⟩ m20 ⟨h20, hm20⟩ => ?_; subst m20
  by_cases c20 : us ≠ 1#64; · rw [ite_eq_left c20] at h20 ⊢; exact ⟨h20, hp⟩
  rw [ite_eq_right c20] at h20 ⊢
  refine lkCps_mono hGtM (cm_roCtorGet_pres h20) fun ⟨hNm, ⟨⟩⟩ m21 ⟨h21, hm21⟩ => ?_; subst m21
  have hTf : lkCps (lkSfNbTableFindRealSpec ro) (tbl, nEnt, hNm, ())
      (fun (idx, ()) m22 =>
        (if idx.ult nEnt = false then Q (0#32, ()) m22
         else ∃ (oldI : BitVec 64) (Ro : Mem 64 → Prop), (cell64 out oldI ⋆ Ro) m22 ∧
           ∀ m23, (cell64 out idx ⋆ Ro) m23 →
             ∃ (mw : BitVec 64) (Rm : Mem 64 → Prop),
               (cell64 (tbl + idx * 40#64 + 24#64) mw ⋆ Rm) (roLoadMem ro.mem m23) ∧
               lkCps lkSfNbExtractArgsRealSpec (aB0, aB1, aW, aH, mw, out, ()) Q m23) ∧
        m22 = m) m := by
    rcases h21 with ⟨es, hlen, hfit, hlp⟩
    exact ⟨es, hlen, hfit, cm_tableFindLoop_pres tbl nEnt hNm 0 es m _ hlp⟩
  refine lkCps_mono (lkSfNbTableFindRealSpec_mono ro) hTf fun ⟨idx, ⟨⟩⟩ m22 ⟨h22, hm22⟩ => ?_
  subst m22; dsimp only at h22 ⊢
  by_cases c22 : idx.ult nEnt = false; · rw [ite_eq_left c22] at h22 ⊢; exact ⟨h22, hp⟩
  rw [ite_eq_right c22] at h22 ⊢
  rcases h22 with ⟨oldI, Ro, hmI, h23⟩
  obtain ⟨Rp, hmp⟩ := hp
  refine ⟨oldI, fun mx => Ro mx ∧ ∃ Rp0, (cell64 p pv ⋆ Rp0) mx,
    cm_cell64_inside_disj hd0 hmp hmI, fun m23 hm23 => ?_⟩
  obtain ⟨hm23R, hp23⟩ := cm_cell64_from_R' hm23
  rcases h23 m23 hm23R with ⟨mw, Rm, hmMw, hExt⟩
  refine ⟨mw, Rm, hmMw, ?_⟩
  dsimp only [lkSfNbExtractArgsRealSpec, lkSfNbExtractArgsSpec, lkCps] at hExt ⊢
  refine lkCps_mono hExtM (cm_extNat_pres_cell64 hd8 hp23 hExt) fun ⟨ok0, ⟨⟩⟩ m24 ⟨h24, hp24⟩ => ?_
  by_cases b0 : ok0 = 0#32; · rw [ite_eq_left b0] at h24 ⊢; exact ⟨h24, hp24⟩
  rw [ite_eq_right b0] at h24 ⊢
  refine lkCps_mono hExtM (cm_extNat_pres_cell64 hd16 hp24 h24) fun ⟨ok1, ⟨⟩⟩ m25 ⟨h25, hp25⟩ => ?_
  by_cases b1 : ok1 = 0#32; · rw [ite_eq_left b1] at h25 ⊢; exact ⟨h25, hp25⟩
  rw [ite_eq_right b1] at h25 ⊢
  refine lkCps_mono hExtM (cm_extNat_pres_cell64 hd40 hp25 h25) fun ⟨ok2, ⟨⟩⟩ m26 ⟨h26, hp26⟩ => ?_
  by_cases b2 : ok2 = 0#32; · rw [ite_eq_left b2] at h26 ⊢; exact ⟨h26, hp26⟩
  rw [ite_eq_right b2] at h26 ⊢
  rcases h26 with ⟨wNat, Rw, hmW, h27⟩
  obtain ⟨Rp26, hmp26⟩ := hp26
  refine ⟨wNat, fun mx => Rw mx ∧ ∃ Rp0, (cell64 p pv ⋆ Rp0) mx,
    cm_cell64_inside_disj hd40 hmp26 hmW, fun m27 hm27 => ?_⟩
  obtain ⟨hm27R, hp27⟩ := cm_cell64_from_R' hm27
  refine lkCps_mono hNuM (cm_natU64_pres_cell64 hd40 hp27 (h27 m27 hm27R))
    fun ⟨ok3, ⟨⟩⟩ m28 ⟨h28, hp28⟩ => ?_
  by_cases b3 : ok3 = 0#32; · rw [ite_eq_left b3] at h28 ⊢; exact ⟨h28, hp28⟩
  rw [ite_eq_right b3] at h28 ⊢; rcases h28 with ⟨wc, Rwc, hmWc, h28b⟩
  refine ⟨wc, Rwc, hmWc, ?_⟩
  by_cases bw : mw.ult wc = true; · rw [ite_eq_left bw] at h28b ⊢; exact ⟨h28b, hp28⟩
  rw [ite_eq_right bw] at h28b ⊢; rcases h28b with ⟨b0N, Rb0, hmb0, h29⟩
  refine ⟨b0N, Rb0, hmb0, lkCps_mono hSlM (cm_sbLen_pres_cell64 hd24 hp28 h29)
    fun ⟨ok4, ⟨⟩⟩ m29 ⟨h29b, hp29⟩ => ?_⟩
  by_cases b4 : ok4 = 0#32; · rw [ite_eq_left b4] at h29b ⊢; exact ⟨h29b, hp29⟩
  rw [ite_eq_right b4] at h29b ⊢; rcases h29b with ⟨b1N, Rb1, hmb1, h30⟩
  refine ⟨b1N, Rb1, hmb1, lkCps_mono hSlM (cm_sbLen_pres_cell64 hd32 hp29 h30)
    fun ⟨ok5, ⟨⟩⟩ m30 ⟨h30b, hp30⟩ => ?_⟩
  by_cases b5 : ok5 = 0#32; · rw [ite_eq_left b5] at h30b ⊢; exact ⟨h30b, hp30⟩
  rw [ite_eq_right b5] at h30b ⊢; rcases h30b with ⟨l0, l1, wc7, Rl7, hml7, h31⟩
  refine ⟨l0, l1, wc7, Rl7, hml7, ?_⟩
  by_cases hov : (0x1000000000#64 : BitVec 64).ult l0 = true ∨
      ((0x1000000000#64 : BitVec 64) - l0).ult l1 = true ∨
      ((0x1000000000#64 : BitVec 64) - l0 - l1).ult wc7 = true
  · rw [ite_eq_left hov] at h31 ⊢; exact ⟨h31, hp30⟩
  rw [ite_eq_right hov] at h31 ⊢
  refine lkCps_mono hIpM (cm_roIsPtr_pres h31) fun ⟨ipA, ⟨⟩⟩ m31 ⟨h31b, hm31⟩ => ?_; subst m31
  by_cases bA : ipA = 0#32; · rw [ite_eq_left bA] at h31b ⊢; exact ⟨h31b, hp30⟩
  rw [ite_eq_right bA] at h31b ⊢
  refine lkCps_mono hGdM (cm_roGnd_pres h31b) fun ⟨gdA, ⟨⟩⟩ m32 ⟨h32b, hm32⟩ => ?_; subst m32
  by_cases bG : gdA = 0#32; · rw [ite_eq_left bG] at h32b ⊢; exact ⟨h32b, hp30⟩
  rw [ite_eq_right bG] at h32b ⊢; rcases h32b with ⟨oldP, Rp3, hmP3, h33⟩
  obtain ⟨Rp30, hmp30⟩ := hp30
  refine ⟨oldP, fun mx => Rp3 mx ∧ ∃ Rp0, (cell64 p pv ⋆ Rp0) mx,
    cm_cell64_inside_disj hd48 hmp30 hmP3, fun m33 hm33 => ?_⟩
  obtain ⟨hm33R, hp33⟩ := cm_cell64_from_R' hm33
  exact ⟨h33 m33 hm33R, hp33⟩

/-! ## 1. Parametric V2 Mode-V `run_jit` (`CoreVM` + Verified `JitWpX64` Executors) -/

/-- **Parametric V2 Mode-V `run_jit` Total Memory Safety (`lkSfV2ModeVRunJit_total_safe`):**
proves `lkSfModeVRunJitSpec Ψ lkDecReachSpec lkDecMkResOkSpec lkDecMkProdSpec` for ANY verified
`jit_exec_fn` at `Ψ pExec` — supporting BOTH `lk_sf_corevm_exec_cb` (`CoreVM`) AND any verified
`JitWpX64` safe executor with ZERO `LkExtFramed` requirement! -/
theorem lkSfV2ModeVRunJit_total_safe {Ψ : CodeSpecEnv}
    {rt wctx cbCtx trBuf pN iN sL pExec a1 a2 rH pH : BitVec 64} {kind : BitVec 32}
    {rE pE : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hSlot1 : cbCtx + 64#64 ≠ 0#64) (hSlot2 : cbCtx + 72#64 ≠ 0#64)
    (hJitExec : ∀ (m0 : Mem 64) (K : Post [i32]),
      (lkDecodeModel.inv rt st roots ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
       (cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
        cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
        cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆ cell64 (trBuf + 24#64) sL ⋆ F)) m0 →
      (∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' roots (fun _ => True) →
        (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st' rcN (.nat nR)) →
        (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st' bufN (.nat nB)) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
              (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) roots))) ⋆
         cell64 (cbCtx + 64#64) rcN ⋆ cell64 (cbCtx + 72#64) bufN ⋆
         (cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
          cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
          cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆ cell64 (trBuf + 24#64) sL ⋆
            F)) m' →
        K (ret, ()) m') →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN, iN, sL, cbCtx + 64#64, cbCtx + 72#64, ()) m0 K (fun _ _ _ _ => False))
    (hrHDen : kind = 2#32 →
      lkDecodeModel.den st rH (.expr rE) ∧ 0 < roots rH ∧ lkDataIsGround rE.data = true)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hpGnd : lkDataIsGround pE.data = true)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
           cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
           cell64 (cbCtx + 64#64) a1 ⋆ cell64 (cbCtx + 72#64) a2 ⋆
           cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
           cell64 (trBuf + 24#64) sL ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res) roots)) ⋆
       cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
       cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
       cell64 (trBuf + 24#64) sL ⋆ F) m' →
      if res = 0#64 then
        Q (0#64, ()) m' ∧ (sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
      else Q (res, ()) m') :
    lkCps (lkSfModeVRunJitSpec Ψ lkDecReachSpec lkDecMkResOkSpec lkDecMkProdSpec)
      (rt, wctx, cbCtx, kind, ()) Q m := by
  have _ := hrt0; have _ := hSlot1; have _ := hSlot2
  refine ⟨trBuf, pN, iN, sL, pExec, a1, a2, _, by framecalc using hm, fun m1 hm1 => ?_⟩
  let F_exec : Mem 64 → Prop :=
    cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
    cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
    cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆ cell64 (trBuf + 24#64) sL ⋆ F
  refine hJitExec m1 _ (by framecalc using hm1)
    fun jOk rcN bufN st1 ex1 m2 hpr1 hRcD hBufD hm2 => ?_
  dsimp only; refine ⟨rcN, bufN, _, by framecalc using hm2, fun m3 hm3 => ?_⟩
  have hFailDrop : ∀ (kPost : Mem 64 → Prop) (mX : Mem 64),
      (∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ cell64 (cbCtx + 64#64) 0#64 ⋆
         cell64 (cbCtx + 72#64) 0#64 ⋆ F_exec) m' → kPost m') →
      (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
            (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) roots))) ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ F_exec) mX →
      (if rcN ≠ 0#64 then lkCps lkDecReachSpec (rt, rcN, ()) (fun _ mA =>
        if bufN ≠ 0#64 then lkCps lkDecReachSpec (rt, bufN, ()) (fun _ =>
          kPost) mA else kPost mA) mX
       else if bufN ≠ 0#64 then lkCps lkDecReachSpec (rt, bufN, ()) (fun _ => kPost) mX
       else kPost mX) := by
    intro kPost mX hkp hmX
    have hba : bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
          (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) roots)) =
        bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
          (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) (bagAdd ex1 roots)) := by
      funext q; simp only [bagAdd]; omega
    rw [hba] at hmX
    refine cm_dec_opt_reach (by framecalc using hmX) fun st2 ex2 mA hp2 hmA => ?_
    have hba2 : bagAdd ex2 (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN)
          (bagAdd ex1 roots)) =
        bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN)
          (bagAdd (bagAdd ex2 ex1) roots) := by funext q; simp only [bagAdd]; omega
    rw [hba2] at hmA
    refine cm_dec_opt_reach (by framecalc using hmA) fun st3 ex3 mB hp3 hmB => ?_
    have hba3 : bagAdd ex3 (bagAdd (bagAdd ex2 ex1) roots) =
        bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots := by funext q; simp only [bagAdd]; omega
    rw [hba3] at hmB
    exact hkp st3 (bagAdd ex3 (bagAdd ex2 ex1)) mB
      (hpr1.trans ((hp2.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right h)) fun _ h => h).trans
        (hp3.mono (fun _ h => bagAdd_pos_right h) fun _ h => h)))
      (by dsimp only [F_exec]; framecalc using hmB)
  by_cases hbad : jOk = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
  · rw [ite_eq_left hbad]
    exact hFailDrop (fun m' => Q (0#64, ()) m') m3
      (fun st' ex' m' hp' hm' =>
        (hOut 0#64 st' ex' m' hp' (Or.inl rfl)
          (by
            rw [ite_eq_left rfl, bagAdd_empty_left]; dsimp only [F_exec] at hm'
            framecalc using hm')).1)
      (by dsimp only [F_exec]; framecalc using hm3)
  · rw [ite_eq_right hbad]
    have ⟨_, hbd1⟩ := not_or.mp hbad; have ⟨hrc0, hbuf0⟩ := not_or.mp hbd1
    rcases hRcD with h | ⟨nR, hrcDen1⟩; · exact absurd h hrc0
    rcases hBufD with h | ⟨nB, hbufDen1⟩; · exact absurd h hbuf0
    rw [ite_eq_right hrc0, ite_eq_right hbuf0] at hm3
    have hba1 : bagAdd ex1 (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) =
        bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots)) := by
      funext q; simp only [bagAdd]; omega
    rw [hba1] at hm3
    have hpDen1 : lkDecodeModel.den st1 pH (.expr pE) := hpr1.1 pH (.expr pE) hpR hpDen
    by_cases hk2 : kind = 2#32
    · rw [ite_eq_left hk2]
      obtain ⟨hrDen, hrR, hrEGnd⟩ := hrHDen hk2
      have hrDen1 : lkDecodeModel.den st1 rH (.expr rE) := hpr1.1 rH (.expr rE) hrR hrDen
      refine ⟨rH, pH, _, by framecalc using hm3,
        lkDecMkResOk_decode_total_safe hrDen1 (bagAdd_pos_right hrR) hpDen1 (bagAdd_pos_right hpR)
          hrcDen1 hbufDen1 (by framecalc using hm3)
          (fun st2 ex2 m4 hp2 hm4 => by
            dsimp only; rw [ite_eq_left rfl]
            have hba2 : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
              funext q; simp only [bagAdd]; omega
            rw [hba2] at hm4
            exact (hOut 0#64 st2 (bagAdd ex2 ex1) m4
              (hpr1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) fun _ h => h)) (Or.inl rfl)
              (by rw [ite_eq_left rfl, bagAdd_empty_left]; framecalc using hm4)).2)
          (fun outE st2 m4 hout0 hp2 houtDen hm4 => by
            dsimp only; rw [ite_eq_right hout0]
            have hns := cm_den_app_not_scalar (m := m4) (by framecalc using hm4) houtDen
            have hgnd : lkDataIsGround (LkExpr.app rE (.app (.app pE (.lit (.natVal nR)))
                (.lit (.natVal nB)))).data = true :=
              lkDataIsGround_app hrEGnd
                (lkDataIsGround_app (lkDataIsGround_app hpGnd (lkDataIsGround_lit _))
                  (lkDataIsGround_lit _))
            have hba2 : bagAdd (bagSingle outE) (bagAdd ex1 roots) =
                bagAdd ex1 (bagAdd (bagSingle outE) roots) := by funext q; simp only [bagAdd]; omega
            rw [hba2] at hm4
            have h0 := hOut outE st2 ex1 m4
              (hpr1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) fun _ h => h))
              (Or.inr ⟨_, houtDen, hns, hgnd⟩)
              (by rw [ite_eq_right hout0]; framecalc using hm4)
            rwa [ite_eq_right hout0] at h0)⟩
    · rw [ite_eq_right hk2]
      refine ⟨pH, _, by framecalc using hm3,
        lkDecMkProd_decode_total_safe hpDen1 (bagAdd_pos_right hpR) hrcDen1 hbufDen1
          (by framecalc using hm3)
          (fun st2 ex2 m4 hp2 hm4 => by
            dsimp only; rw [ite_eq_left rfl]
            have hba2 : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
              funext q; simp only [bagAdd]; omega
            rw [hba2] at hm4
            exact (hOut 0#64 st2 (bagAdd ex2 ex1) m4
              (hpr1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) fun _ h => h)) (Or.inl rfl)
              (by rw [ite_eq_left rfl, bagAdd_empty_left]; framecalc using hm4)).2)
          (fun outE st2 m4 hout0 hp2 houtDen hm4 => by
            dsimp only; rw [ite_eq_right hout0]
            have hns := cm_den_app_not_scalar (m := m4) (by framecalc using hm4) houtDen
            have hgnd : lkDataIsGround (LkExpr.app (.app pE (.lit (.natVal nR)))
                (.lit (.natVal nB))).data = true :=
              lkDataIsGround_app (lkDataIsGround_app hpGnd (lkDataIsGround_lit _))
                (lkDataIsGround_lit _)
            have hba2 : bagAdd (bagSingle outE) (bagAdd ex1 roots) =
                bagAdd ex1 (bagAdd (bagSingle outE) roots) := by funext q; simp only [bagAdd]; omega
            rw [hba2] at hm4
            have h0 := hOut outE st2 ex1 m4
              (hpr1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) fun _ h => h))
              (Or.inr ⟨_, houtDen, hns, hgnd⟩)
              (by rw [ite_eq_right hout0]; framecalc using hm4)
            rwa [ite_eq_right hout0] at h0)⟩

/-- Direct CoreVM instantiation of `lkSfV2ModeVRunJit_total_safe` via `lkSfCoreVmExecCb_total_safe`
(ZERO `LkExtFramed` hypothesis!). -/
theorem lkSfV2ModeVRunJit_corevm_total_safe {L1Mod : Module} {ro : RoState}
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt wctx cbCtx trBuf pN iN sL pExec a1 a2 rH pH : BitVec 64} {kind : BitVec 32}
    {rE pE : LkExpr} {nProg nIn : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hSlot1 : cbCtx + 64#64 ≠ 0#64) (hSlot2 : cbCtx + 72#64 ≠ 0#64)
    (hExecAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hProg : lkDecodeModel.den st pN (.nat nProg)) (hIn : lkDecodeModel.den st iN (.nat nIn))
    (hrHDen : kind = 2#32 →
      lkDecodeModel.den st rH (.expr rE) ∧ 0 < roots rH ∧ lkDataIsGround rE.data = true)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hpGnd : lkDataIsGround pE.data = true)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
           cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
           cell64 (cbCtx + 64#64) a1 ⋆ cell64 (cbCtx + 72#64) a2 ⋆
           cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
           cell64 (trBuf + 24#64) sL ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res) roots)) ⋆
       cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
       cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
       cell64 (trBuf + 24#64) sL ⋆ F) m' →
      if res = 0#64 then
        Q (0#64, ()) m' ∧ (sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
      else Q (res, ()) m') :
    lkCps (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      lkDecReachSpec lkDecMkResOkSpec lkDecMkProdSpec) (rt, wctx, cbCtx, kind, ()) Q m := by
  refine lkSfV2ModeVRunJit_total_safe hrt0 hSlot1 hSlot2 (fun m0 K hm0 hK => ?_)
    hrHDen hpDen hpR hpGnd hm hOut
  refine ⟨rfl, rfl, hExecAddr,
    hL1Le _ _ _ _ _ _ _ (sfCanonΓL1_has_corevm_exec_cb ro hndRt _ m0 _ _ ?_)⟩
  let F_exec := cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
    cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
    cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆ cell64 (trBuf + 24#64) sL ⋆ F
  by_cases hsc : (16384#64 : BitVec 64).ult sL = true
  · have hcT : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
        (16384#64 : BitVec 64).ult sL = true := Or.inr (Or.inr (Or.inr hsc))
    refine lkSfCoreVmExecCb_total_safe (oR0 := 0#64) (oB0 := 0#64)
      (nProg := nProg) (nIn := nIn) (F := cell64 (cbCtx + 64#64) 0#64 ⋆
        cell64 (cbCtx + 72#64) 0#64 ⋆ F_exec)
      (fun _ _ _ h => absurd hsc h)
      (by rw [ite_eq_left hcT, sep_emp]; dsimp only [F_exec]; framecalc using hm0)
      fun ret rcN bufN st' ex' m' hpr h0 hnz => ?_
    by_cases hr0 : ret = 0#32
    · subst hr0; have hm' := h0 rfl; rw [ite_eq_left hcT, sep_emp] at hm'
      exact hK 0#32 0#64 0#64 st' ex' m' hpr (Or.inl rfl) (Or.inl rfl)
        (by
          simp only [↓reduceIte, bagAdd_empty_left]; dsimp only [F_exec] at hm'
          framecalc using hm')
    · obtain ⟨nR, nB, hrNe, hbNe, hdR, hdB, hm'⟩ := hnz hr0
      exfalso
      obtain ⟨m1, m2, _, hd12, hm1, hm2⟩ := sep_iff.mp (by
        dsimp only [F_exec] at hm'
        fperm hm' : (cell64 (cbCtx + 64#64) rcN ⋆ (cell64 (cbCtx + 64#64) 0#64 ⋆ _)) m')
      obtain ⟨m2a, _, hu2, _, hm2a, _⟩ := sep_iff.mp hm2
      have h1m : cbCtx + 64#64 ∈ m1 := cell64_mem_base hm1
      have h2m : cbCtx + 64#64 ∈ m2 := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl (cell64_mem_base hm2a)
      exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd12 _)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1m, h2m⟩)
  · have hcF : ¬ (rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
        (16384#64 : BitVec 64).ult sL = true) := by
      rintro (h | h | h | h); exact hrt0 h; exact hSlot1 h; exact hSlot2 h; exact hsc h
    refine lkSfCoreVmExecCb_total_safe (oR0 := 0#64) (oB0 := 0#64)
      (nProg := nProg) (nIn := nIn) (F := F_exec)
      (fun _ _ _ _ => ⟨hProg, hIn⟩)
      (by rw [ite_eq_right hcF]; dsimp only [F_exec]; framecalc using hm0)
      fun ret rcN bufN st' ex' m' hpr h0 hnz => ?_
    by_cases hr0 : ret = 0#32
    · subst hr0; have hm' := h0 rfl; rw [ite_eq_right hcF] at hm'
      exact hK 0#32 0#64 0#64 st' ex' m' hpr (Or.inl rfl) (Or.inl rfl)
        (by
          simp only [↓reduceIte, bagAdd_empty_left]; dsimp only [F_exec] at hm'
          framecalc using hm')
    · obtain ⟨nR, nB, hrNe, hbNe, hdR, hdB, hm'⟩ := hnz hr0
      exact hK ret rcN bufN st' ex' m' hpr (Or.inr ⟨nR, hdR⟩) (Or.inr ⟨nB, hdB⟩)
        (by
          rw [ite_eq_right hrNe, ite_eq_right hbNe]; dsimp only [F_exec] at hm'
          framecalc using hm')

/-- Direct `SfV2JitExecSafe` instantiation of `lkSfV2ModeVRunJit_total_safe` (plugs in
`sfV2JitExecSafe_corevm` OR any verified `JitWpX64` safe executor!). -/
theorem lkSfV2ModeVRunJit_of_jitExecSafe {Ψ : CodeSpecEnv}
    {rt wctx cbCtx trBuf pN iN sL pExec a1 a2 rH pH : BitVec 64} {kind : BitVec 32}
    {rE pE : LkExpr} {nProg nIn : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hSlot1 : cbCtx + 64#64 ≠ 0#64) (hSlot2 : cbCtx + 72#64 ≠ 0#64)
    (hJitSafe : SfV2JitExecSafe Ψ pExec rt)
    (hFr : LkExtFramed st.2
      (cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
       cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆ cell64 (trBuf + 24#64) sL ⋆ F))
    (hProg : lkDecodeModel.den st pN (.nat nProg)) (hIn : lkDecodeModel.den st iN (.nat nIn))
    (hrHDen : kind = 2#32 →
      lkDecodeModel.den st rH (.expr rE) ∧ 0 < roots rH ∧ lkDataIsGround rE.data = true)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hpGnd : lkDataIsGround pE.data = true)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
           cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
           cell64 (cbCtx + 64#64) a1 ⋆ cell64 (cbCtx + 72#64) a2 ⋆
           cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
           cell64 (trBuf + 24#64) sL ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res) roots)) ⋆
       cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
       cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) pExec ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
       cell64 (trBuf + 24#64) sL ⋆ F) m' →
      if res = 0#64 then
        Q (0#64, ()) m' ∧ (sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
      else Q (res, ()) m') :
    lkCps (lkSfModeVRunJitSpec Ψ lkDecReachSpec lkDecMkResOkSpec lkDecMkProdSpec)
      (rt, wctx, cbCtx, kind, ()) Q m :=
  lkSfV2ModeVRunJit_total_safe hrt0 hSlot1 hSlot2
    (fun m0 K hm0 hK =>
      hJitSafe pN iN sL (cbCtx + 64#64) (cbCtx + 72#64) nProg nIn st roots _ m0 K
        hrt0 hSlot1 hSlot2 hFr hProg hIn hm0 fun ret rcN bufN st' ex' m' hpr _ hR hB hm' =>
          hK ret rcN bufN st' ex' m' hpr.1 hR hB hm')
    hrHDen hpDen hpR hpGnd hm hOut

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfNbRecognizeTriggerRealSpec_pres_cell64
#assert_std3 lkSfV2ModeVRunJit_total_safe
#assert_std3 lkSfV2ModeVRunJit_corevm_total_safe
#assert_std3 lkSfV2ModeVRunJit_of_jitExecSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbModes
