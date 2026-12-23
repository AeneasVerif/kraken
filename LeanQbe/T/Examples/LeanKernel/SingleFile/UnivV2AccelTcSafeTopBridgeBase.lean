/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 TC Adapters MR 128 `SfL2BudgetApi` Bridge Helpers
(`SingleFile/UnivV2AccelTcSafeTopBridgeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) `14` bridge helper lemmas and
definitions feeding `UnivV2AccelTcSafeTopBridge`:

1. **Spatial / Framing Helpers (`sfV2AdBridge_tcMem_to_region120`,
   `sfV2AdBridge_writeOptU32_step`, `sfV2AdBridge_extFramed_pre`).**
2. **Extended Lifecycle Core WPs (`lkTcClearErrExtCoreSpec`/`_mono`/`lk_tc_clear_err_extCore_wp`,
   `lkTcDestroyExtCoreSpec`/`_mono`/`lk_tc_destroy_extCore_wp`, `sfV2AdBridge_tcInit_mono`,
   `sfV2AdBridge_extSem_has_lifecycle`).**
3. **Adapter Pre-Invariant & MR 128 Reach-Clean Entry (`SfV2AdPreInv`, `sfV2AdMkCfg`,
   `sfV2AdBridge_allocTc_to_reachCleanEx`).**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.FullCert Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open TypeChecker.EngineWpState2
  (lkTcStateFullCertEnv lkTcStateFullCertSpecs lkTcStateClosedSpecs
   lkTcStateFullCertMod_checkAcyclicTrie lkTcStateFullCertSpecs_sigs)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL2Plain FullWpL3Plain
open NativeBinCb (VerifiedNativeBin)
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivTcCicRuntimeWp (lkUnivRtCoreEnv lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 rcAdd1_self_pos LkRcInv LkHeapMpzWf
   heapReach_mono_root heapReach_of_heapLeOn)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcWhnfDeepWpDecOom (lkDecExtUncondSpec)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivTcFullAssemblyWpBase (sfAssemblyCoreCompiledEnv sfAssemblyCore_compiledCalleeEnv)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepMemSafeBase
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeTopBridgeBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Region & Framed-Memory Helpers -/

private theorem tb_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) :
    a ∈ m := by
  have h1 : m = (scalarToBytes i64 v).At a := hc.symm
  rw [h1, mem_At_iff, scalarToBytes_length i64 v]
  exact ⟨0, by decide, by simp⟩

private theorem tb_cell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2
  Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem tb_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  rw [← region_merge_eq hs hfit] at hm; fperm hm

public section

theorem sfV2AdBridge_tcMem_to_region120 {tc st lh ln lp : BitVec 64}
    {ds er : BitVec 32} {lps rd mrd fl : BitVec 64} {err pad : BitVec 32}
    {d1 d2 dn hooks nms : BitVec 64} {m : Mem 64}
    (hm : lkTypeCheckerMem tc st lh ln lp ds er lps rd mrd fl err pad d1 d2 dn hooks nms m) :
    region tc 120 m := by
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
    show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
    show (72#64 : BitVec 64) + 4#64 = 76#64 by decide,
    show (72#64 : BitVec 64) + 8#64 = 80#64 by decide,
    show (72#64 : BitVec 64) + 16#64 = 88#64 by decide,
    show (72#64 : BitVec 64) + 24#64 = 96#64 by decide] at hm
  have h8 : ∀ (a v : BitVec 64) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell64 a v ⋆ R) m0 → (region a 8 ⋆ R) m0 := fun _ _ _ _ h => sep_mono (fun _ =>
        cell64_to_region) h
  have h4 : ∀ (a : BitVec 64) (v : BitVec 32) {R : Mem 64 → Prop} {m0 : Mem 64},
      (cell (t := i32) a v ⋆ R) m0 → (region a 4 ⋆ R) m0 :=
    fun _ _ _ _ h => sep_mono (fun _ => cell_to_region) h
  have hmg : ∀ {n1 n2 n : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}, n1 + n2 = n → n ≤ 2 ^ 64 →
      (region tc n1 ⋆ region (tc + BitVec.ofNat 64 n1) n2 ⋆ R) m0 → (region tc n ⋆ R) m0 := by
    intro n1 n2 n R m0 hs hl h
    have h' : ((region tc n1 ⋆ region (tc + BitVec.ofNat 64 n1) n2) ⋆ R) m0 := by fperm h
    rw [region_merge_eq hs hl] at h'; exact h'
  have r0 := h8 tc st (by fperm hm); have r1 := h8 (tc + 8#64) lh (by fperm r0)
  have r2 := h8 (tc + 16#64) ln (by fperm r1); have r3 := h8 (tc + 24#64) lp (by fperm r2)
  have r4 := h4 (tc + 32#64) ds (by fperm r3); have r5 := h4 (tc + 36#64) er (by fperm r4)
  have r6 := h8 (tc + 40#64) lps (by fperm r5); have r7 := h8 (tc + 48#64) rd (by fperm r6)
  have r8 := h8 (tc + 56#64) mrd (by fperm r7); have r9 := h8 (tc + 64#64) fl (by fperm r8)
  have r10 := h4 (tc + 72#64) err (by fperm r9); have r11 := h4 (tc + 76#64) pad (by fperm r10)
  have r12 := h8 (tc + 80#64) d1 (by fperm r11); have r13 := h8 (tc + 88#64) d2 (by fperm r12)
  have r14 := h8 (tc + 96#64) dn (by fperm r13); have r15 := h8 (tc + 104#64) hooks (by fperm r14)
  have r16 := h8 (tc + 112#64) nms (by fperm r15)
  have m16 := hmg (n1 := 8) (n2 := 8) (n := 16) rfl (by decide) (by fperm r16)
  have m24 := hmg (n1 := 16) (n2 := 8) (n := 24) rfl (by decide) (by fperm m16)
  have m32 := hmg (n1 := 24) (n2 := 8) (n := 32) rfl (by decide) (by fperm m24)
  have m36 := hmg (n1 := 32) (n2 := 4) (n := 36) rfl (by decide) (by fperm m32)
  have m40 := hmg (n1 := 36) (n2 := 4) (n := 40) rfl (by decide) (by fperm m36)
  have m48 := hmg (n1 := 40) (n2 := 8) (n := 48) rfl (by decide) (by fperm m40)
  have m56 := hmg (n1 := 48) (n2 := 8) (n := 56) rfl (by decide) (by fperm m48)
  have m64 := hmg (n1 := 56) (n2 := 8) (n := 64) rfl (by decide) (by fperm m56)
  have m72 := hmg (n1 := 64) (n2 := 8) (n := 72) rfl (by decide) (by fperm m64)
  have m76 := hmg (n1 := 72) (n2 := 4) (n := 76) rfl (by decide) (by fperm m72)
  have m80 := hmg (n1 := 76) (n2 := 4) (n := 80) rfl (by decide) (by fperm m76)
  have m88 := hmg (n1 := 80) (n2 := 8) (n := 88) rfl (by decide) (by fperm m80)
  have m96 := hmg (n1 := 88) (n2 := 8) (n := 96) rfl (by decide) (by fperm m88)
  have m104 := hmg (n1 := 96) (n2 := 8) (n := 104) rfl (by decide) (by fperm m96)
  have m112 := hmg (n1 := 104) (n2 := 8) (n := 112) rfl (by decide) (by fperm m104)
  have m120 := hmg (n1 := 112) (n2 := 8) (n := 120) rfl (by decide) (by rw [sep_emp]; fperm m112)
  rwa [sep_emp] at m120


theorem sfV2AdBridge_writeOptU32_step {err : BitVec 32} {p : BitVec 64} {oldV : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hm : ((if p = 0#64 then emp else cell (t := i32) p oldV) ⋆ R) m)
    (hK : ∀ m', ((if p = 0#64 then emp else cell (t := i32) p err) ⋆ R) m' → K m') :
    sfWriteOptU32 p err m K := by
  dsimp only [sfWriteOptU32]
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hm ⊢; exact hK m (by rw [ite_eq_left hp]; exact hm)
  · rw [ite_eq_right hp] at hm ⊢
    exact ⟨oldV, R, hm, fun m' hm' => hK m' (by rw [ite_eq_right hp]; exact hm')⟩


theorem sfV2AdBridge_extFramed_pre {stRaw rt pool envP envVer : BitVec 64}
    {ngPfx ngIdx : BitVec 64} {H_real : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {cs : SfTcCaches} {rawBase A_ext A : AllocMap}
    {mEnv mExt mF : Mem 64} {R_rest : Mem 64 → Prop}
    (hRaw : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv)
    (hFrExt : LkExtFramed A_ext (Eq mExt))
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hFrA : LkExtFramed A (Eq mF)) :
    LkExtFramed (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A)
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆ R_rest) := by
  intro q c hq m0 hm0
  have hmemOf : ∀ {P Q : Mem 64 → Prop}, (P ⋆ Q) m0 → (∀ m1, P m1 → q ∈ m1) → q ∈ m0 := by
    intro P Q hsep hP
    obtain ⟨m1, m2, hU, _, h1, _⟩ := sep_iff.mp hsep
    rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hP m1 h1))
  unfold allocMapUnion at hq
  cases h1 : rawBase q with
  | some c1 =>
    rw [h1] at hq; cases hq
    rcases hRaw q c h1 with rfl | henv
    · exact hmemOf (by fperm hm0 : (cell64 q rt ⋆ _) m0) fun _ => tb_cell64_mem_base
    · exact hmemOf (by fperm hm0 : (Eq mEnv ⋆ _) m0) fun _ hx => hx ▸ henv
  | none =>
    rw [h1] at hq
    cases h2 : A_ext q with
    | some c2 =>
      rw [h2] at hq; cases hq
      exact hmemOf (by fperm hm0 : (Eq mExt ⋆ _) m0) fun m1 hx => hFrExt q c h2 m1 hx
    | none =>
      rw [h2] at hq
      cases h3 : cs.bufLive q with
      | some c3 =>
        rw [h3] at hq; cases hq
        exact hmemOf (by fperm hm0 : (cs.mem stRaw ⋆ _) m0)
          fun m1 hm1 => sfMemSafeCachesWf_extFramed hcsWf q c h3 m1 hm1
      | none =>
        rw [h3] at hq
        exact hmemOf (by fperm hm0 : (Eq mF ⋆ _) m0) fun m1 hx => hFrA q c hq m1 hx



/-! ## 1. `lkDecExtCoreSpec`-Backed `lk_tc_clear_err` & `lk_tc_destroy` L2 Lifters -/

/-- Exact `lk_tc_clear_err` spec backed by `lkDecExtCoreSpec` (`lkDecExtUncondSpec`). -/
@[expose] def lkTcClearErrExtCoreSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st rt : BitVec 64) (err pad : BitVec 32) (e1 e2 nm : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ lkKernelDiagMem (tc + 72#64) err pad e1 e2 nm ⋆ R) m ∧
      ∀ m1,
        (cell64 tc st ⋆ cell64 st rt ⋆ lkKernelDiagMem (tc + 72#64) 0#32 pad 0#64 0#64 0#64 ⋆
          R) m1 →
        let k2 (m3 : Mem 64) : Prop :=
          if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ()) (fun _ m4 => Q () m4) m3
          else Q () m3
        let k1 (m2 : Mem 64) : Prop :=
          if e2 ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, e2, ()) (fun _ m3 => k2 m3) m2
          else k2 m2
        if e1 ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, e1, ()) (fun _ m2 => k1 m2) m1
        else k1 m1

private theorem tb_decExtCore_mono : SpecMono lkDecExtCoreSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi

theorem lkTcClearErrExtCoreSpec_mono : SpecMono lkTcClearErrExtCoreSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩ hi
  refine ⟨st, rt, err, pad, e1, e2, nm, R, hm, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1; dsimp only at h1 ⊢
  have hk2 : ∀ m3,
      (if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ()) (fun _ m4 => Q1 () m4) m3
       else Q1 () m3) →
      (if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ()) (fun _ m4 => Q2 () m4) m3
       else Q2 () m3) := fun m3 h => by
    by_cases hnm : nm ≠ 0#64
    · rw [ite_eq_left hnm] at h ⊢; exact lkCps_mono tb_decExtCore_mono h fun _ _ hq => hi _ _ hq
    · rw [ite_eq_right hnm] at h ⊢; exact hi _ _ h
  have hk1 : ∀ m2,
      (if e2 ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, e2, ())
          (fun _ m3 => if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ())
            (fun _ m4 => Q1 () m4) m3 else Q1 () m3) m2
       else if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ()) (fun _ m4 => Q1 () m4) m2
            else Q1 () m2) →
      (if e2 ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, e2, ())
          (fun _ m3 => if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ())
            (fun _ m4 => Q2 () m4) m3 else Q2 () m3) m2
       else if nm ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, nm, ()) (fun _ m4 => Q2 () m4) m2
            else Q2 () m2) := fun m2 h => by
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h ⊢; exact lkCps_mono tb_decExtCore_mono h fun _ _ h3 => hk2 _ h3
    · rw [ite_eq_right he2] at h ⊢; exact hk2 _ h
  by_cases he1 : e1 ≠ 0#64
  · rw [ite_eq_left he1] at h1 ⊢; exact lkCps_mono tb_decExtCore_mono h1 fun _ _ h2 => hk1 _ h2
  · rw [ite_eq_right he1] at h1 ⊢; exact hk1 _ h1

theorem lk_tc_clear_err_extCore_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkTcClearErrExtCoreSpec xs m Q X → Func.wp Γ lk_tc_clear_err.body xs m Q X := by
  dsimp [lk_tc_clear_err]; rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩
  unfold lkKernelDiagMem at hm; unfold Func.wp lk_tc_clear_err_body
  by_cases he1 : e1 ≠ 0#64 <;> by_cases he2 : e2 ≠ 0#64 <;> by_cases hnm : nm ≠ 0#64
  · simp only [ite_eq_left he1, ite_eq_left he2, ite_eq_left hnm] at hk
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ m2 h2 => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecExtCoreSpec_mono h3 fun _ _ _ => by sym => fsteps
  · simp only [ite_eq_left he1, ite_eq_left he2, ite_eq_right hnm] at hk
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ m2 h2 => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        exact lkDecExtCoreSpec_mono h2 fun _ _ _ => by sym => fsteps
  · simp only [ite_eq_left he1, ite_eq_right he2, ite_eq_left hnm] at hk
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ m2 h2 => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        exact lkDecExtCoreSpec_mono h2 fun _ _ _ => by sym => fsteps
  · simp only [ite_eq_left he1, ite_eq_right he2, ite_eq_right hnm] at hk
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ _ _ => by
        sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_left he2, ite_eq_left hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ m2 h2 => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        exact lkDecExtCoreSpec_mono h2 fun _ _ _ => by sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_left he2, ite_eq_right hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ _ _ => by
        sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_right he2, ite_eq_left hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecExtCoreSpec_mono (hk _ (by unfold lkKernelDiagMem; framecalc)) fun _ _ _ => by
        sym => fsteps
  · simp only [ite_eq_right he1, ite_eq_right he2, ite_eq_right hnm] at hk
    have he10 : e1 = 0#64 := Decidable.of_not_not he1; subst he10
    have he20 : e2 = 0#64 := Decidable.of_not_not he2; subst he20
    have hnm0 : nm = 0#64 := Decidable.of_not_not hnm; subst hnm0
    sym => fsteps; ftactic => unfold lkKernelDiagMem; framecalc

/-- Exact `lk_tc_destroy` spec backed by `lkTcClearErrExtCoreSpec` + `lkLctxDestroySpec`. -/
@[expose] def lkTcDestroyExtCoreSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    lkCps lkTcClearErrExtCoreSpec (tc, ()) (fun () m1 =>
      ∃ (st rt : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 tc st ⋆ cell64 st rt ⋆ R1) m1 ∧
        lkCps lkLctxDestroySpec (rt, tc + 8#64, ()) (fun () m2 =>
          ∃ (olps ohooks : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (tc + 40#64) olps ⋆ cell64 (tc + 104#64) ohooks ⋆ R2) m2 ∧
            ∀ m3, (cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 104#64) 0#64 ⋆ R2) m3 →
              Q () m3) m1) m

private theorem tb_lctxDestroy_mono : SpecMono lkLctxDestroySpec := by
  rintro ⟨rt, lctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, ni, po, R, hm, hk⟩ hi
  exact ⟨hd, ni, po, R, hm, fun m1 hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => hi _ _ hq⟩

theorem lkTcDestroyExtCoreSpec_mono : SpecMono lkTcDestroyExtCoreSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  exact lkCps_mono lkTcClearErrExtCoreSpec_mono h fun () m1 ⟨st, rt, R1, hm1, hd⟩ =>
    ⟨st, rt, R1, hm1, lkCps_mono tb_lctxDestroy_mono hd fun () m2 ⟨ol, oh, R2, hm2, hk⟩ =>
      ⟨ol, oh, R2, hm2, fun m3 hm3 => hi _ _ (hk m3 hm3)⟩⟩

theorem lk_tc_destroy_extCore_wp (Γ : Env)
    (hClr : Γ.Has "lk_tc_clear_err" lkTcClearErrExtCoreSpec)
    (hLctxD : Γ.Has "lk_lctx_destroy" lkLctxDestroySpec) :
    ∀ xs m Q X, lkTcDestroyExtCoreSpec xs m Q X → Func.wp Γ lk_tc_destroy.body xs m Q X := by
  dsimp [lk_tc_destroy]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_destroy_body; dsimp only [lkTcDestroyExtCoreSpec] at h
  refine wp_call_m hClr lkTcClearErrExtCoreSpec_mono h fun () m1 ⟨st, rt, R1, hm1, hd⟩ => ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hLctxD tb_lctxDestroy_mono hd fun () m2 ⟨ol, oh, R2, hm2, hk⟩ => ?_
    sym => fsteps; ftactic => rename_i m3 hm3; framecalc using hm3

theorem sfV2AdBridge_tcInit_mono : SpecMono lkTcInitSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨p, R, hm, hk⟩ hi =>
    ⟨p, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem tb_sat_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem tb_univRtCoreSpecs_nodup : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
    change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
  have hdisj : ∀ nm ∈ lkCoreFullCertSpecs.map SpecEntry.name,
      nm ∉ lkUnivRtCoreExtraSpecs.map SpecEntry.name := by
    intro nm hmem hin
    rcases (by simpa [lkUnivRtCoreExtraSpecs] using hin :
      nm = "lk_nat_size_in_bytes" ∨ nm = "lk_nat_to_u64_sat") with rfl | rfl
    · exact absurd hmem (by decide)
    · exact absurd hmem (by decide)
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab =>
    hdisj a ha (hab ▸ hb)⟩

private theorem tb_tcStateFullCertSpecs_nodup :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

theorem sfV2AdBridge_extSem_has_lifecycle
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env} (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (h2step : minFloor + 2 * stepCost ≤ maxB) :
    let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀
    Γ2.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    Γ2.Has "c0_mheap_free" c0MheapFreeSpec ∧
    Γ2.Has "lk_inc" lkIncSpec ∧
    Γ2.Has "lk_tc_init" lkTcInitSpec ∧
    Γ2.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec := by
  have hAsm : Env.le (sfAssemblyCoreCompiledEnv Ψ) Γ₀ :=
    fun g a b xs m Q X h => hΓ₀ g a b xs m Q X (sfMpzBoundLe_lift_asm (S := fun xs' m' Q' X' =>
      sfAssemblyCoreCompiledEnv Ψ g a b xs' m' Q' X') (fun _ _ _ _ h' => h') xs m Q X h)
  have hCal := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLCore : ∀ {g as bs} {S : Spec as bs}, lkUnivRtCoreEnv.Has g S → Γ₀.Has g S :=
    fun {g _ _ _} h xs m Q X hs =>
      hAsm g _ _ xs m Q X (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h xs m Q X hs))))))
  have hLTc : ∀ {g as bs} {S : Spec as bs}, lkTcStateFullCertEnv.Has g S → Γ₀.Has g S :=
    fun {g _ _ _} h xs m Q X hs =>
      hAsm g _ _ xs m Q X (Or.inl (Or.inl (Or.inl (Or.inr (h xs m Q X hs)))))
  have hSatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self tb_univRtCoreSpecs_nodup
  obtain ⟨hU0, _⟩ := tb_sat_split hSatUniv
  obtain ⟨hU1, _⟩ := tb_sat_split hU0
  obtain ⟨hU2, _⟩ := tb_sat_split hU1
  obtain ⟨hU3, _⟩ := tb_sat_split hU2
  obtain ⟨hU4, _⟩ := tb_sat_split hU3
  obtain ⟨hU5, _⟩ := tb_sat_split hU4
  obtain ⟨hU6, _⟩ := tb_sat_split hU5
  obtain ⟨hU7, _⟩ := tb_sat_split hU6
  obtain ⟨hSatMh, _⟩ := tb_sat_split hU7
  have hSatTc : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self tb_tcStateFullCertSpecs_nodup
  obtain ⟨hT0, _⟩ := tb_sat_split hSatTc
  obtain ⟨hT1, _⟩ := tb_sat_split hT0
  obtain ⟨hT2, hSatLctx⟩ := tb_sat_split hT1
  have hLiftExt : ∀ {g as bs} {S : Spec as bs}, g ∉ lkSfTcEngineSccMod.fns.map Fn.name →
      S.XFree → Γ₀.Has g S →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has g S :=
    fun hnin hxf hg xs m Q X hs => by
      dsimp only [extendSemEnv]; rw [ite_eq_right hnin]
      exact hg xs m Q (fun _ _ _ _ => False) (hxf xs m Q X _ hs)
  have hMal0 : Γ₀.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hLCore (Env.Sat.has (e := e_c0_mheap_malloc) hSatMh (by
      dsimp only [multiHeapSpecs]; apply List.mem_append_right; dsimp only [mheapSpecs]; simp)
      (fun _ _ _ _ _ h => h))
  have hFree0 : Γ₀.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLCore (Env.Sat.has (e := e_c0_mheap_free) hSatMh (by
      dsimp only [multiHeapSpecs]; apply List.mem_append_right; dsimp only [mheapSpecs]; simp)
      (fun _ _ _ _ _ h => h))
  have hInc0 : Γ₀.Has "lk_inc" lkIncSpec :=
    fun xs m Q X hs => hAsm _ _ _ xs m Q X (hCal.hRtCore.inc_has xs m Q X hs)
  have hDec0 : Γ₀.Has "lk_dec" lkDecExtCoreSpec :=
    fun xs m Q X hs => hAsm _ _ _ xs m Q X (hCal.hDecExt xs m Q X hs)
  have hLctxI0 : Γ₀.Has "lk_lctx_init" lkLctxInitSpec :=
    hLTc (Env.Sat.has_of_noExit_false
      (e := ⟨"lk_lctx_init", [i64, i64], [], lkLctxInitSpec, false⟩)
      hSatLctx (by simp [lkLocalCtxOwnSpecs]) rfl)
  have hLctxD0 : Γ₀.Has "lk_lctx_destroy" lkLctxDestroySpec :=
    hLTc (Env.Sat.has_of_noExit_false
      (e := ⟨"lk_lctx_destroy", [i64, i64], [], lkLctxDestroySpec, false⟩)
      hSatLctx (by simp [lkLocalCtxOwnSpecs]) rfl)
  have h1le : minFloor + stepCost ≤ maxB := by omega
  have hMemL2 : ∀ {f : Fn}, f ∈ lkTcStateSrc_fns → (f.name != "lk_tc_set_err") = true →
      (f.name == "lk_tc_unfold_definition") = false → f ∈ lkSfTcEngineSccMod.fns := by
    intro f hf h1 h2
    have hown : f ∈ TypeChecker.Engine.lkTcEngineOwn_fns := by
      simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, hf]
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hown, h1⟩, ?_⟩)
    simp [h2]
  have hInitAt : (semAt Γ₀ (minFloor + stepCost)).Has "lk_tc_init" lkTcInitSpec :=
    fun xs m Q X hs => api.hstep Γ₀ (minFloor + stepCost) lk_tc_init
      (hMemL2 (by simp [lkTcStateSrc_fns]) rfl rfl)
      (by omega) (by omega) (by omega) xs m Q X (lk_tc_init_wp _ (fun x m' Q' X' h' =>
        api.hext Γ₀ (minFloor + stepCost - stepCost) "lk_lctx_init" [i64, i64] []
          (by decide) (by decide) x m' Q' X' (hLctxI0 x m' Q' X' h')) xs m Q X hs)
  have hClrErrAt : (semAt Γ₀ (minFloor + stepCost)).Has "lk_tc_clear_err" lkTcClearErrExtCoreSpec :=
    fun xs m Q X hs => api.hstep Γ₀ (minFloor + stepCost) lk_tc_clear_err
      (hMemL2 (by simp [lkTcStateSrc_fns]) rfl rfl)
      (by omega) (by omega) (by omega) xs m Q X (lk_tc_clear_err_extCore_wp _ (fun x m' Q' X' h' =>
        api.hext Γ₀ (minFloor + stepCost - stepCost) "lk_dec" [i64, i64] [i32]
          (by decide) (by decide) x m' Q' X' (hDec0 x m' Q' X' h')) xs m Q X hs)
  have hDestAt : (semAt Γ₀ (minFloor + 2 * stepCost)).Has "lk_tc_destroy" lkTcDestroyExtCoreSpec :=
    fun xs m Q X hs => api.hstep Γ₀ (minFloor + 2 * stepCost) lk_tc_destroy
      (hMemL2 (by simp [lkTcStateSrc_fns]) rfl rfl)
      (by omega) (by omega) (by omega) xs m Q X (lk_tc_destroy_extCore_wp _
        (fun x m' Q' X' h' => by
          have heq : minFloor + 2 * stepCost - stepCost = minFloor + stepCost := by omega
          rw [heq]; exact hClrErrAt x m' Q' X' h')
        (fun x m' Q' X' h' => api.hext Γ₀ (minFloor + 2 * stepCost - stepCost)
          "lk_lctx_destroy" [i64, i64] [] (by decide) (by decide) x m' Q' X'
            (hLctxD0 x m' Q' X' h'))
        xs m Q X hs)
  refine ⟨hLiftExt (by decide) (fun _ _ _ _ _ h => h) hMal0,
    hLiftExt (by decide) (fun _ _ _ _ _ h => h) hFree0,
    hLiftExt (by decide) (fun _ _ _ _ _ h => h) hInc0,
    fun xs m Q _ hs => ?_, fun xs m Q _ hs => ?_⟩
  · dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact api.hsem Γ₀ _ _ _ xs m Q (fun _ _ _ _ => False)
      (api.hbmono Γ₀ _ _ h1le _ _ _ xs m Q (fun _ _ _ _ => False)
        (hInitAt xs m Q (fun _ _ _ _ => False) hs))
  · dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact api.hsem Γ₀ _ _ _ xs m Q (fun _ _ _ _ => False)
      (api.hbmono Γ₀ _ _ h2step _ _ _ xs m Q (fun _ _ _ _ => False)
        (hDestAt xs m Q (fun _ _ _ _ => False) hs))

/-! ## 2. Pre-`alloc_tc` V2 Adapter State (`SfV2AdPreInv`, `0` New `structure`s!) -/

/-- Exact pre-`lk_sf_v2_alloc_tc` V2 adapter memory invariant over MR 128's
`SfTcMemSafeInvAtMemReachEx` architecture (synced `stRaw`, `LkSfV2Ctx`, `lkEnvLiveMemVerCov`,
caller `rawBase`, and arbitrary framed `extInv` such as `SfV2AccelExtInv`!). -/
@[expose] def SfV2AdPreInv (M : Nat) (rt pool envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64)
    (le pad : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envP ≠ 0#64 ∧ (M = 0 ∨ 2 ^ 64 ≤ M) ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  ∃ (mF mExt mEnv : Mem 64) (H_sub H_real : LkHeapMap) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    H = lkHeapMaskTwoZone H_sub ∧
    F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
    extInv H_real R_ext A_ext mExt ∧
    lkEnvLiveMemVerCov H_real R_env envP envVer lkenv mEnv ∧
    (∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) ∧
    LkHeapStrictSub H_sub H_real (rcSupp R_tot) ∧
    (∀ p, rawBase p = none ∨ A_ext p = none) ∧
    (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_base p = none ∨ A p = none) ∧
    LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
    (∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) ∧
    LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
    (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
    LkRcInv H_real R_tot ∧
    (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
    SfMemSafeCachesWf H_real R_pin cs ∧
    LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    (LkTwoZoneExtInv rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
     sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
     Eq mEnv ⋆ Eq mExt ⋆ Eq mF) m

private theorem tb_mkCfg_tc8Ne {tcRaw : BitVec 64} {tcCap : Nat}
    (h120 : 120 ≤ tcCap) (hfit : tcRaw.toNat + tcCap < 2 ^ 64) : tcRaw + 8#64 ≠ 0#64 := by
  intro h; have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1

private theorem tb_natMaxLt : (134217728#64 : BitVec 64).toNat < (lkMaxMpzLimbs - 1) * 8 := by
  unfold lkMaxMpzLimbs; decide

private theorem tb_rawBase_to_cfg {M : Nat} {rt pool envP envVer stRaw tcRaw hooks : BitVec 64}
    {safety : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat} {rawBase : AllocMap}
    {mEnv : Mem 64}
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRaw : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) :
    let cfg : SfTcMemSafeCfg :=
      { rt := rt, st := stRaw, tc := tcRaw, pool := pool, envP := envP, envVer := envVer,
        lkenv := lkenv, R_env := R_env, hooks := hooks, defSafety := safety,
        natMax := 134217728#64, M := M, tc8Ne := htc8, rtNe := hrtNe, envPNe := henvNe,
        natMaxLt := tb_natMaxLt, mGe := hmGe, recArityLt := hRecAr }
    RawBaseFramedIn cfg rawBase mEnv := by
  intro cfg q c hq
  rcases hRaw q c hq with rfl | henv
  · left; intro dyn ngPfx ngIdx m0 hm0
    obtain ⟨mC, mRest, hU, _, hC, _⟩ := sep_iff.mp
      (by unfold msTcFixedMem at hm0; fperm hm0 : (cell64 q rt ⋆ _) m0)
    rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (tb_cell64_mem_base hC))
  · exact Or.inr henv

/-- Canonical `SfTcMemSafeCfg` constructor for a freshly allocated V2 `LkTypeChecker` at `tcRaw`. -/
@[expose] def sfV2AdMkCfg (M : Nat) (rt pool envP envVer stRaw tcRaw hooks : BitVec 64)
    (safety : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) : SfTcMemSafeCfg :=
  { rt := rt, st := stRaw, tc := tcRaw, pool := pool, envP := envP, envVer := envVer,
    lkenv := lkenv, R_env := R_env, hooks := hooks, defSafety := safety,
    natMax := 134217728#64, M := M, tc8Ne := htc8, rtNe := hrtNe, envPNe := henvNe,
    natMaxLt := by unfold lkMaxMpzLimbs; decide, mGe := hmGe, recArityLt := hRecAr }

theorem sfV2AdBridge_allocTc_to_reachCleanEx
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hPre : (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (hOom : ∀ m', (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (mF0 mPack : Mem 64) (m' : Mem 64)
      (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
        htc8 hrtNe henvNe hmGe hRecAr
      tcRaw ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      rawBase tcRaw = none → A tcRaw = none →
      F mF0 → AllocFramedIn A mF0 → LkExtFramed A (Eq mF0) →
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack →
      SfTcMemSafeInvAtMemReachCleanEx cfg (rawBase.insert tcRaw tcCap) extInv H R A
        (Eq mPack) 0 128 m' →
      Q (tcRaw, ()) m') :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) c0MheapMallocSpec lkTcInitSpec
      (ctxRaw, envP, 0#64, safety, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mPre, mErr, huE, hdE, hPre0, hmErr⟩ := sep_iff.mp hPre
  rcases hPre0 with ⟨hCtxNe, hStNe, hrtNe, henvNe0, hmGe, hRecAr,
    mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hmF, hAF, hFrA, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
    hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  have hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m := by
    have h1 := sep_iff.mpr ⟨mPre, mErr, huE, hdE, hm0, hmErr⟩; fperm h1
  dsimp only [lkSfV2AllocTcSpec]
  rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hStNe]
  obtain ⟨⟨henvNe, _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hveq : ver = envVer := tb_cell64_det ⟨_, by fperm hmE⟩ hUpVer; subst ver
  obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
    (by fperm hmE : (cell64 (envP + 40#64) envVer ⋆ _) mEnv)
  have hmEnvSp : (cell64 (envP + 40#64) envVer ⋆ Eq mEnvRest) mEnv :=
    sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩
  have hComb := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmEnvSp) (by fperm hm : (Eq mEnv ⋆ _) m)
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _, by rw [ite_eq_right henvNe]; fperm hComb, ?_⟩
  have hMix : lkTcEnvVerTag envP envVer = lkSfMixEnvVer envP envVer := rfl
  simp only [hMix, ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨rt, _, by fperm hm, ?_⟩
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun tcRaw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, htcExtNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    obtain ⟨m1A, m1E, hu1, hd1, hm1A, hm1E⟩ := sep_iff.mp (by fperm hm1 :
      ((LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF) ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m1)
    exact hOom m1 (sep_iff.mpr ⟨m1A, m1E, hu1, hd1,
      ⟨hCtxNe, hStNe, hrtNe, henvNe0, hmGe, hRecAr,
       mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
       hHeq, hmF, hAF, hFrA, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm1A⟩, hm1E⟩)
  · dsimp only; rw [ite_eq_right htc0]
    have h120 : (120#64 : BitVec 64).toNat = 120 := rfl; rw [h120] at h120le
    have htc8 := tb_mkCfg_tc8Ne h120le hfitTc
    have hsp := tb_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
      (by omega) (by omega) (by fperm hm1 : (region tcRaw tcCap ⋆ _) m1)
    refine ⟨hooks, mrd, fuel, _, by unfold sfCtxMem at hsp; fperm hsp, ?_⟩
    obtain ⟨hmrdLo, hmrdHi⟩ := lkSfV2ClampMrd_bounds mrd
    obtain ⟨hflLo, hflHi⟩ := lkSfV2ClampFuel_bounds fuel
    have hmrdNe0 : lkSfV2ClampMrd mrd ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    have hflNe0 : lkSfV2ClampFuel fuel ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    dsimp only [lkCps, lkTcInitSpec]
    refine ⟨pool, _, by fperm hsp, fun m2 hm2 => ?_⟩
    rw [ite_eq_right hmrdNe0, ite_eq_right hflNe0] at hm2
    have hTcParts : rawBase tcRaw = none ∧ A_ext tcRaw = none ∧
        cs.bufLive tcRaw = none ∧ A tcRaw = none := by
      simp only [allocMapUnion_none_iff] at htcExtNone
      exact ⟨htcExtNone.1.1, htcExtNone.1.2.1, htcExtNone.1.2.2, htcExtNone.2⟩
    let cfg := sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
      htc8 hrtNe henvNe0 hmGe hRecAr
    let dyn0 : SfTcDyn :=
      { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
        maxRecD := lkSfV2ClampMrd mrd, fl := lkSfV2ClampFuel fuel, err := 0#32, pad := 0#32,
        d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hLocEq : (fun p => msLocRc dyn0 cs R_pin ngPfx p + R_ext p) =
        (fun p => (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) := by
      funext p; simp [msLocRc, diagRc, rcUnitOpt, dyn0]
    have hTotEq : (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull R_env R p) =
        (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
          rcFull R_env R p) := by
      funext p; rw [congrFun hLocEq p]
    have hAeq : allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
          (allocMapUnion A_ext cs.bufLive)) A =
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A).insert
          tcRaw tcCap := by
      funext q; by_cases hqt : q = tcRaw
      · subst hqt; simp [allocMapUnion, AllocMap.insert]
      · simp [allocMapUnion, AllocMap.insert, hqt]
    obtain ⟨mPack, m2Rest, huP, hdP, hmPack, hm2Rest⟩ := sep_iff.mp
      (by fperm hm2 : ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) ⋆ _) m2)
    have hmFSub : ∀ q, q ∈ mF → q ∈ mPack := fun q hq => by
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp (by fperm hmPack : (Eq mF ⋆ _) mPack)
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hq))
    have hAF' : AllocFramedIn A mPack := fun q c hqc =>
      let ⟨h1, h2, h3, h4⟩ := hAF q c hqc; ⟨h1, h2, fun i hi => hmFSub _ (h3 i hi), h4⟩
    have hFrA' : LkExtFramed A (Eq mPack) := fun q c hqc m0 hm0 =>
      hm0 ▸ hmFSub q (hFrA q c hqc mF rfl)
    have hdisjRE' : ∀ p, rawBase.insert tcRaw tcCap p = none ∨ A_ext p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hTcParts.2.1
      · rw [AllocMap.insert_ne _ hp]; exact hdisjRE p
    have hdisjRC' : ∀ p, rawBase.insert tcRaw tcCap p = none ∨ cs.bufLive p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hTcParts.2.2.1
      · rw [AllocMap.insert_ne _ hp]; exact hdisjRC p
    have hdisjBA' : ∀ p, allocMapUnion (rawBase.insert tcRaw tcCap)
          (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none := fun p => by
      by_cases hp : p = tcRaw
      · subst hp; exact Or.inr hTcParts.2.2.2
      · simp only [allocMapUnion_none_iff, AllocMap.insert_ne _ hp]
        rcases hdisjBA p with h1 | h2
        · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1
        · exact Or.inr h2
    have hRaw' : RawBaseFramedIn cfg (rawBase.insert tcRaw tcCap) mEnv :=
      rawBaseFramedIn_insert_tc (tb_rawBase_to_cfg htc8 hrtNe henvNe0 hmGe hRecAr hRaw)
    have hInvEx : SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tcRaw tcCap) extInv
        H_sub R A (Eq mPack) 0 128 m2 := by
      refine ⟨mPack, mExt, mEnv, H_real, dyn0, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, [],
        rfl, hAF', hFrA', hmExt, ⟨hmEnv, trivial, trivial⟩, hRaw', hTotEq ▸ hSub, hdisjRE',
        hdisjRC', hdisjEC,
        hdisjBA', hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hTotEq ▸ hrc, hTotEq ▸ hLive, hcsWf,
        hflHi, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
        LiveLctxChainMemSafe.nil, Or.inl rfl, hng, hngIdx, ?_⟩
      rw [hAeq]
      have hm2' := sep_iff.mpr ⟨mPack, m2Rest, huP, hdP, rfl, hm2Rest⟩
      unfold msTcFixedMem; dsimp only [cfg, dyn0]; fperm hm2'
    exact hOk tcRaw tcCap mF mPack m2 htc8 hrtNe henvNe0 hmGe hRecAr htc0 h120le hfitTc
      hTcParts.1 hTcParts.2.2.2 hmF hAF hFrA hmPack ⟨H_sub, hInvEx, hHeq⟩

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfV2AdBridge_tcMem_to_region120
#assert_std3 sfV2AdBridge_writeOptU32_step
#assert_std3 sfV2AdBridge_extFramed_pre
#assert_std3 lkTcClearErrExtCoreSpec
#assert_std3 lkTcClearErrExtCoreSpec_mono
#assert_std3 lk_tc_clear_err_extCore_wp
#assert_std3 lkTcDestroyExtCoreSpec
#assert_std3 lkTcDestroyExtCoreSpec_mono
#assert_std3 lk_tc_destroy_extCore_wp
#assert_std3 sfV2AdBridge_tcInit_mono
#assert_std3 sfV2AdBridge_extSem_has_lifecycle
#assert_std3 SfV2AdPreInv
#assert_std3 sfV2AdBridge_allocTc_to_reachCleanEx
#assert_std3 sfV2AdMkCfg

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
