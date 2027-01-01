/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotExtract
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotQuot
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Multi-Inductive + Accepted `Eq.{u}` & `.quotDecl` Zero-Hyp — Shard 4:
  Live-Hook Inductive, Accepted/Rejected `.quotDecl`, & Opaque/Mutual Rejection Closure
  (`SingleFile/UnivV2MultiIndQuotHooks`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Miq_checkDeclHooks_ind`**: connects `v2Miq_ad_add_inductive_extract` +
   `v2All5ZeroHyp_align_to_entryInv` + `dl_free_co_generic` directly into compiled LIVE Kissat
   Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `lk_sf_v2_check_decl_hooks` for ANY
   `v2MiqIndDecl hasNat hasEqRefl (.inductDecl lps np tys isU) = true`, preserving ALL loop
   invariants (`WFStd3CastB`, `TrEnvCastB`, `v2MiqLkEnvRel`, `EnvFreshAligned`, `env.LE`,
   `LkEnvContainsDecl ∧ VEnvContainsDecl`, `v2MiqNatInv`, `v2MiqNoEqReflInv`, AND
   `SfEnvLiveCore` across `c0_mheap_free` of `opsRaw`/`ctxRaw`)!
2. **`v2Miq_checkDeclHooks_quot`**: connects `lk_sf_v2_check_std3_decl` +
   `v2Miq_align_envAddQuot_sound_uncond` + `v2Miq_quotStep_canonicalize` + `dl_free_co_generic`
   directly into compiled LIVE Kissat Mode-V `lk_sf_v2_check_decl_hooks` for `.quotDecl`,
   covering BOTH genuine `rc = 0` acceptance (after canonical `Eq.{u}`), idempotent repeated
   `.quotDecl`, AND safe `rc ≠ 0` rejection (when canonical `Eq.{u}` is absent), while preserving
   ALL loop invariants including `SfEnvLiveCore`!
3. **`v2Miq_checkDeclHooks_reject_opaque_mutual`**: proves compiled LIVE Kissat Mode-V
   `lk_sf_v2_check_decl_hooks` safely rejects `.opaqueDecl _` and `.mutualDefnDecl _`
   (`rc = 0#32 → False`)!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2MultiIndQuotHooks leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotHooks

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.AddDecl Env.AddDeclProofs
  Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkEnvAddQuotPure)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddDeclIndWpBase (region_mem_iff SfLiveEnvCore)
open UnivAddIndTotalSafeBase (lkDecodeEnvData_preserve_on lkDecodeTcStateData_preserve_on)
open UnivDeclStepTotalSafeBase (sfSafeEnvInv_preserve sfSafeTcInv_preserve
  lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeAddDeclBase (lkLeanAddDeclExtSpec)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit v2EnvExtSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2SimpleIndSoundTop (sfV2IndCanonΓ)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch lkSfV2CheckDeclHooksSpec
  lk_sf_v2_check_decl_hooks_wp)
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsCodeSpecMono v2ObsCodeSpecAll)
open UnivV2IndObsHeader (v2Obs_cell_eq_of_sep)
open UnivV2IndObsWireBase (v2ObsWire_liveHeapInv_name_det v2ObsWire_liveHeapInv_cinfo_det)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks sfV2CapstoneDeclOutSpec
  sfV2CapstoneDeclOutSpec_of_preDeclHooks)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec v2DeclDepthNoMDataSpec_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2EnvAddDeclNonIndSpec
  v2AdPost_has_env_add_decl_v2)
open UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2CapstoneMemSafe (v2IndDispatch_of_wired86_Γ1b)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2GrandFusionStd3Gate (v2CheckStd3DeclSoundSpec v2CheckStd3DeclSoundSpec_mono
  sfV2Std3GateEnv_has_v2_check_std3_decl_sound)
open UnivV2GfNonIndCloseStep (gfNi_twoZone_to_sfEnvLiveCore)
open UnivV2KissatMvNonIndQuotCheck (qi_envMatches qi_envMatches_mono_on)
open UnivV2All5ZeroHypIndHdr (v2All5ZeroHyp_align_to_entryInv)
open UnivV2MultiIndQuotDom UnivV2MultiIndQuotExtract UnivV2MultiIndQuotQuot
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. Direct `SfEnvLiveCore` ↔ `qi_envMatches` / `LkEnvDataReflectsLkEnv` Sync & Free-CO -/

private theorem mq_slots_of_liveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {R F_s : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hInv : LkLiveHeapInv rt H m)
    (hmEd : (ed.mem (H, ext) envRaw ⋆ R) m)
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m) :
    qi_envMatches H ed lkenv ∧ LkEnvDataReflectsLkEnv H ed lkenv := by
  obtain ⟨F_wf, hWf⟩ := UnivAddDeclOwned.sfEnvLiveCore_to_liveHeap_envWf hCore
  have hLhS : LkLiveHeapInv rt H_s m := ⟨_, by fperm hWf⟩
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by fperm hWf :
    (UnivAddDeclOwned.lkEnvLiveMemWf H_s envRaw lkenv ⋆ (LkLiveHeapInvCore rt H_s ⋆ F_wf)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, _, _, _, hSnd', hCmp', _, hmEL0⟩
  have hmEL : (lkEnvFullMem envRaw es' cap' len' tm' qi' tl' ver' 0#64 ug' ⋆
      (if cap' = 0#64 then emp
       else lkEnvSlots es' slots' ⋆
            region (es' + BitVec.ofNat 64 (cap'.toNat * 32))
              (allocCap (cap'.toNat * 32) - cap'.toNat * 32)) ⋆ Eq mREL) m := by
    have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hmEd
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED; have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨R, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        exact ⟨_, by have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  unfold lkEnvFullMem lkEnvStructMem at hRF hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : ed.slots = slots' := by
    by_cases hc0 : ed.cap = 0#64
    · exact (List.eq_nil_of_length_eq_zero (by rw [hSlLen, hc0]; rfl)).trans
        (List.eq_nil_of_length_eq_zero (by rw [hsl', ← hCap, hc0]; rfl)).symm
    · have hc0' : cap' ≠ 0#64 := hCap ▸ hc0
      simp only [hc0, ↓reduceIte] at hRF; simp only [hc0', ↓reduceIte] at hmEL
      rw [← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop},
          s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m →
          s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1 h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h1) (by fperm h2)
            have e1 := eq64 (a := base + 8#64) (by fperm h1) (by fperm h2)
            have e2 := eq64 (a := base + 16#64) (by fperm h1) (by fperm h2)
            have e3 := eq64 (a := base + 24#64) (by fperm h1) (by fperm h2)
            subst e0 e1 e2 e3
            exact congrArg (List.cons _) (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  have hSndH : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    obtain ⟨nmS, ciS, hNmS, hHashS, hCiS, hCnS, hFindS⟩ := hSnd' ent (hSlEq ▸ hent) hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nmH, ciH, hNmH, _, hCiH, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hNmH
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hCiH
    subst hEqN; subst hEqC
    exact ⟨nmS, ciS, hNmH, hHashS, hCiH, hCnS, hFindS⟩
  have hCmpH : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨ent, hent, hu, hNmS, hHashS, hCiS⟩ := hCmp' nm ci hf
    have hentD : ent ∈ ed.slots := hSlEq.symm ▸ hent
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hentD; cases hentD
    obtain ⟨nmH, ciH, hNmH, _, hCiH, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hentD hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hNmH
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hCiH
    subst hEqN; subst hEqC
    exact ⟨ent, hentD, hu, hNmH, hHashS, hCiH⟩
  refine ⟨⟨hQi ▸ hqi', hTl ▸ htl', hSndH, hCmpH⟩, fun nm ci ⟨s, hs, hu, hnm, hci, _⟩ => ?_⟩
  obtain ⟨nmS, ciS, hNmS, _, hCiS, _, hFindS⟩ := hSnd' s (hSlEq ▸ hs) hu
  have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hnm
  have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hci
  subst hEqN; subst hEqC; exact hFindS

private theorem mq_reflects_mono {H H1 : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hWf1 : LkHeapWf H1) (hle : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1)
    (hOcc : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm0 ci0, LiveNameIn H s.name nm0 ∧ LiveCInfoIn H s.cinfo ci0 ∧ ci0.name = nm0)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv) : LkEnvDataReflectsLkEnv H1 ed lkenv := by
  intro nm ci ⟨s, hs, hu, hnm1, hci1, _⟩
  obtain ⟨nm0, ci0, hnm0, hci0, hcn0⟩ := hOcc s hs hu
  have hpos : 0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
    have go : ∀ (xs : List LkEnvSlot), s ∈ xs →
        0 < bagOfEnvSlots xs s.name ∧ 0 < bagOfEnvSlots xs s.cinfo := by
      intro xs; induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro h; rcases List.mem_cons.mp h with rfl | htl
        · unfold bagOfEnvSlots; rw [ite_eq_left hu]
          dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
        · obtain ⟨a, b⟩ := ih htl; unfold bagOfEnvSlots
          by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; dsimp only [bagAdd]; omega
          · rw [ite_eq_right hx]; exact ⟨a, b⟩
    exact go ed.slots hs
  have hnm0' := liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root hpos.1) hnm0
  have hci0' := liveCInfoIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root hpos.2) hci0
  rw [← liveNameIn_func hWf1 hnm0' hnm1, ← liveCInfoIn_func hWf1 hci0' hci1]
  exact hRef nm0 ci0 ⟨s, hs, hu, hnm0, hci0, hcn0⟩

private theorem mq_free_co_preserve_liveCore
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {P_lk : LkEnv → Prop}
    {H2 : LkHeapMap} {ext2 : AllocMap} {ex2 hBag2 rest_i : Bag}
    {ed2 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {le2 es2 rc : BitVec 32}
    {mH2 m4 : Mem 64}
    (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCtxE2 : ext2 ctxRaw = some cCap) (hOpsE2 : ext2 opsRaw = some oCap)
    (hEnv2 : v2AlignEnvInv (H2, ext2) envRaw ed2)
    (hTc2 : v2AlignTcInv (H2, ext2) stRaw envRaw td2)
    (hInv2 : v2HeapInv H2 (bagAdd ex2 (bagAdd ed2.bag (bagAdd td2.bag (bagAdd hBag2 rest_i)))))
    (hSp2 : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q ∈ mH2 ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hm4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m4)
    (hSnd4 : rc = 0#32 → ∃ (lkenv' : LkEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      P_lk lkenv' ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) :
    lkCps c0MheapFreeSpec (rt, opsRaw, ())
      (fun _ m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
        (fun _ m6 => rc = 0#32 → ∃ (lkenv' : LkEnv) (H6 : LkHeapMap) (F6 : Mem 64 → Prop),
          P_lk lkenv' ∧ (SfEnvLiveCore rt H6 envRaw lkenv' ⋆ F6) m6) m5) m4 := by
  have hSp2' : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q = ctxRaw ∨ q = opsRaw ∨ q ∈ mH2 := by
    intro q c hq
    rcases hSp2 q c hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
    · have hmReg4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
          (region ctxRaw cCap ⋆ region opsRaw oCap ⋆
            (ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆
              Eq mH2))) m4 := by
        have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32)
          (fun _ h => dl_ctx_to_region40 h) (by fperm hm4)
        have h2 := sep_mono
          (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32)
          (fun _ h => dl_ops_to_region56 h) (by fperm h1)
        have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
        rw [show 40 + (cCap - 40) = cCap by omega] at h3
        have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
        rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
      obtain ⟨mF4, _, _, _, hmF4, _⟩ := sep_iff.mp (by fperm hm4 :
        ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m4)
      have hqF4 : q ∈ mF4 := h8 mF4 hmF4
      obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF4
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF4
      rcases hqF4 with hqC | hqO
      · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hmReg4 : (region ctxRaw cCap ⋆ _) m4)
        have hqInC : q ∈ mC := by
          have h0 := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hC)
          rw [sep_emp] at h0; obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hCs' q).mpr ((region_mem_iff hCs q).mp hqC)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hCtxE2 hq ⟨mC, hC, hqInC⟩).1))))
      · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hmReg4 : (region opsRaw oCap ⋆ _) m4)
        have hqInO : q ∈ mO := by
          have h0 := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hO)
          rw [sep_emp] at h0; obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hOs' q).mpr ((region_mem_iff hOs q).mp hqO)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hOpsE2 hq ⟨mO, hO, hqInO⟩).1)))))
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; fperm hm4) fun m6 _ hEnv6 _ _ hm6 hrc0 => ?_
  obtain ⟨lkenv', H4, F4, hP, hCore4⟩ := hSnd4 hrc0
  have hLh4 : LkLiveHeapInv rt H2 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv2.1.2.2.2.2.2.1
  obtain ⟨⟨hQi', hTl', hSnd', hCmp'⟩, _⟩ := mq_slots_of_liveCore hEnv2 hLh4 (by fperm hm4) hCore4
  have hInv2E : v2HeapInv H2 (bagAdd ed2.bag (bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2
  have hm6' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ((ext2.erase opsRaw).erase ctxRaw) ⋆
      ed2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) envRaw ⋆
      (td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)) m6 := by
    rw [sep_emp] at hm6; fperm hm6
  obtain ⟨F6, hCore6⟩ := gfNi_twoZone_to_sfEnvLiveCore
    (F := td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    hEnv6 hInv2E hQi' hTl' hSnd' hCmp' hm6'
  exact ⟨lkenv', H2, F6, hP, hCore6⟩

/-! ## 2. Private PreDeclHooks, Safe Ind Dispatch, & Split-CO Helpers -/

private def mqStd3L1Callees : List SigEntry :=
  [ ("lk_sf_env_find_local", [i64, i64, i64], [i64]), ("lk_is_scalar", [i64], [i32])
  , ("lk_obj_tag", [i64], [i32]), ("lk_ctor_get", [i64, i32], [i64])
  , ("lk_ctor_get_uint8", [i64, i32], [i32]), ("lk_dec", [i64, i64], [i32])
  , ("lk_decl_kind", [i64], [i32]), ("lk_decl_is_unsafe_induct", [i64], [i32])
  , ("lk_decl_induct_types", [i64], [i64]), ("lk_indtype_name", [i64], [i64])
  , ("lk_indtype_ctors", [i64], [i64]), ("lk_ctor_decl_name", [i64], [i64])
  , ("lk_sc_name_is_str1", [i64, i64, i64, i64], [i32])
  , ("lk_sc_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32])
  , ("lk_sc_lvl_is_param", [i64, i64, i64], [i32]), ("lk_sc_expr_is_bvar", [i64, i64], [i32])
  , ("lk_sc_expr_is_sort_zero", [i64], [i32])
  , ("lk_sc_expr_is_const1_lvl", [i64, i64, i64, i64, i32, i64], [i32])
  , ("lk_sc_std_quot_tag", [i64], [i32]), ("lk_sc_check_canon_std3_axiom", [i64, i64], [i32]) ]

private theorem mq_preDeclHooks_has_std3_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64])) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ_ad Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ_ad Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hL1xFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  let preStd3 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns
  let ΓpreStd3 := foldFnEnv ro Ψ_ad Γ0 preStd3
  have hShortPre := hFoldPrev hxb hShortNm (by decide : "lk_v2_ind_mk_short_name" ∉
    preStd3.map Fn.name)
  have hS3 : (foldFnEnv ro Ψ_ad ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact hL1xFree _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; apply hShortPre xs m Q X
      dsimp only [ΓSG, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ mqStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : mqStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD : mqStd3L1Callees.all (fun s => !(preStd3.map Fn.name).contains s.1) = true := by
            decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]; rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree]
        rw [hEqG, foldFnEnv_eq_of_not_mem hninG] at hg
        exact hFoldPrev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hninP
          xs m P E (hL1xFree g a b xs m P _ E hg)
      · simp only [List.mem_singleton] at hmN; rcases hmN with ⟨rfl, rfl, rfl⟩
        exact hNmLe xs m P E hg
    have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
        f.Wf → f.callsOk allowed [] →
        (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
        ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
          ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
            extendFnEnv ro Ψ_ad Γ2 f g a b xs m P E := by
      intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
      by_cases hgf : g = f.name
      · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
        obtain ⟨rfl, rfl, hw⟩ := hg
        exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
      · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact absurd (congrArg Prod.fst hEq) hgf
        · exact hA g a b hIn xs m P _ hg
    let A0 := mqStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
    have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
    have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
    have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
    have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
    have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl_sound ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree, foldFnEnv_append ro sfBotCodeSpec hL1xFree]
    rw [hGateEq] at hGate
    exact h5 "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] List.mem_cons_self
      xs m Q X hGate
  have hSp : lkSfV2AdPostPreDeclHooks = preStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb] := rfl
  rw [hSp, foldFnEnv_append ro Ψ_ad hxb, foldFnEnv_append ro Ψ_ad hxb]
  exact hFoldPrev (fs := [lk_sf_v2_accel_cb]) (foldFnEnv_xFree _ _ _ _) hS3 (by decide)

private theorem mq_preDeclHooks_has_addDecl_v2 (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (v2EnvAddDeclNonIndSpec Ψ_ad) := by
  have hSp : lkSfV2AdPostPreDeclHooks =
      lkAddDecl_fns ++ (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
        lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hSp, foldFnEnv_append ro Ψ_ad hxb]
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem (by decide : "lk_env_add_decl" ∉
    (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
     lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]).map Fn.name)]
  exact foldFnEnv_xFree ro Ψ_ad Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _
    (v2AdPost_has_env_add_decl_v2 ro Ψ_ad hxb hL1 xs m Q X hs)

private theorem mq_preDeclHooks_has_addDecl_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {S_quot : Spec [i64, i64, i64] [i32]} (hQM : SpecMono S_quot)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_quot) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hBotM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hObjTagM : SpecMono lkObjTagSpec := fun _ _ _ _ _ _ h hi => lkCinfoKindSpec_mono h hi
  have hIndM : SpecMono (lkTcAddInductiveSpec Ψ) := by
    rintro ⟨rt, ops, env, decl, safety, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkTcAddInductiveSpec] at h ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hops] at h ⊢; rcases h with ⟨pA, RA, hmA, h2⟩; refine ⟨pA, RA, hmA, ?_⟩
    by_cases hp0 : pA = 0#64; · rw [ite_eq_left hp0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hp0] at h2 ⊢; rcases h2 with ⟨ctx, oe, RC, hmC, hkC⟩
    refine ⟨ctx, oe, RC, hmC, fun mw hmw => hΨm _ _ _ _ _ _ _ (hkC mw hmw) fun ⟨rc, ⟨⟩⟩ m2 h3 => ?_⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hrc] at h3 ⊢; rcases h3 with ⟨eb, Re, hme, h4'⟩; refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h4' ⊢; exact hi _ _ h4'
    rw [ite_eq_right heb] at h4' ⊢; exact hi _ _ h4'
  have hLDM : SpecMono (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono hObjTagM h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases h4 : k = 4#32
    · rw [ite_eq_left h4] at h1 ⊢
      by_cases h9 : decl ≠ 9#64
      · rw [ite_eq_left h9] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right h9] at h1 ⊢
      exact lkCps_mono hQM h1 fun ⟨rc, ⟨⟩⟩ m2 h2 =>
        lkCps_mono (fun ⟨_, rc0, ⟨⟩⟩ _ _ _ _ _ hx hxi => by
          dsimp only [lkExpectOkRcSpec] at hx ⊢
          by_cases hrc : rc0 ≠ 0#32
          · rw [ite_eq_left hrc] at hx ⊢; exact hxi _ _ hx
          · rw [ite_eq_right hrc] at hx ⊢; exact hxi _ _ hx) h2 hi
    rw [ite_eq_right h4] at h1 ⊢
    by_cases hsc : isTaggedScalar decl = true
    · repeat (split at h1 ⊢; · (rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1))
      rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
    · by_cases h0k : k = 0#32; · rw [ite_eq_left h0k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h0k] at h1 ⊢
      by_cases h1k : k = 1#32; · rw [ite_eq_left h1k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h1k] at h1 ⊢
      by_cases h2k : k = 2#32; · rw [ite_eq_left h2k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h2k] at h1 ⊢
      by_cases h3k : k = 3#32; · rw [ite_eq_left h3k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h3k] at h1 ⊢
      by_cases h5k : k = 5#32; · rw [ite_eq_left h5k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h5k] at h1 ⊢
      by_cases h6k : k = 6#32
      · rw [ite_eq_left h6k, ite_eq_right hsc] at h1 ⊢; exact hIndM _ _ _ _ _ _ h1 hi
      rw [ite_eq_right h6k, ite_eq_right hsc] at h1 ⊢; exact hi _ _ h1
  let pre10 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq]
  let mid8 : List Fn :=
    [lean__env_store_const, lean__check_constant_val, lean__check_val_has_type, lean__add_axiom,
     lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns =
      pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8 ++
      [lean__add_decl] ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let Γ10 := foldFnEnv ro Ψ Γ0 pre10
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  let Γ20 := foldFnEnv ro Ψ Γ12 mid8
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h; dsimp only [Γ11, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _
      (hIndM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ12, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ h⟩
  have hNotMemOf (s : Sym) (fs : List Fn)
      (h : (fs.map Fn.name).contains s = false) : s ∉ fs.map Fn.name := fun hm => by
    have ht : (fs.map Fn.name).contains s = true := List.contains_iff_mem.mpr hm
    rw [h] at ht; cases ht
  have hInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h
    have hEq : Γ20 = foldFnEnv ro Ψ Γ11 (lean__expect_ok_rc :: mid8) := rfl
    rw [hEq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ10 lean__add_decl_tc_add_inductive _ _ _ _ _ _ _ _
      (hInd11 xs m Q X h)
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ20]
    rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ11 lean__expect_ok_rc _ _ _ _ _ _ _ _ (hOk12 xs m Q X h)
  have hPre20Eq : Γ20 = foldFnEnv ro Ψ Γ0
      (pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8) := by
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]; rfl
  have hKind20 : Γ20.Has "lk_decl_kind" lkObjTagSpec := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has (sfCanonΓL1_has_decl_kind RoState.empty hndRt) xs m Q X h)
  have hQuot20 : Γ20.Has "lk_env_add_quot" S_quot := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has hQuot xs m Q X h)
  have hLd21 : Γ21.Has "lean__add_decl" (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    intro xs m Q X h; dsimp only [Γ21, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl,
      lean__add_decl_wp ro Γ20 Ψ hΨm S_quot _ _ _ _ _ hQM hBotM hBotM hBotM hBotM hBotM
      hKind20 hOk20 hQuot20 (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) hInd20 xs m Q _ (hLDM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
    intro xs m Q X h; dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left (by rfl)]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl"
        (lkLeanAddDeclSpec Ψ S_quot (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
      intro x' m' Q' X' h'
      rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
      exact extendFnEnv_xFree ro Ψ Γ20 lean__add_decl _ _ _ _ _ _ _ _ (hLd21 x' m' Q' X' h')
    exact ⟨rfl, rfl, lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLDM hLdSkip xs m Q _ h⟩
  have hSp : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hSp, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _ (hAdIn xs m Q X h)

private theorem mq_hmCells0_of_tz {rt envRaw stRaw : BitVec 64} {H_i : LkHeapMap}
    {ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m_i : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m_i := by
  obtain ⟨mT, mR, huT, hdT, hT0, hR0⟩ := sep_iff.mp (by fperm hm :
    (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
  obtain ⟨Ru, hmu⟩ := ed_i.upEnv_zero (by fperm hR0 : (ed_i.mem (H_i, ext_i) envRaw ⋆ _) mR)
  unfold LkDecodeTcStateData.mem at hT0
  exact ⟨_, by have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT0, hmu⟩; fperm h2⟩

private theorem mq_split_ctx_ops_m2 {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {H1 : LkHeapMap} {extCO ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mH_i m2 : Mem 64} (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap ≤ 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap ≤ 2 ^ 64)
    (hm2 : (region opsRaw oCap ⋆ region ctxRaw cCap ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m2) :
    ∃ c0 c1 c2 c3 c4 c5 o0 o1 o2 o3 o4 o5 o6 o7 mRest2,
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRest2) m2 ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
       td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
       region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mRest2 := by
  have hm2a := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
    (by omega) (by omega) (by fperm hm2 : (region ctxRaw cCap ⋆ _) m2)
  have hm2b := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
    (by omega) (by omega) (by fperm hm2a : (region opsRaw oCap ⋆ _) m2)
  obtain ⟨mC40, mRC40, huC40, hdC40, hC40, hRC40⟩ :=
    sep_iff.mp (by fperm hm2b : (region ctxRaw 40 ⋆ _) m2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hmC40⟩ := dl_region40_to_ctx hC40
  obtain ⟨mO56, mRO56, huO56, hdO56, hO56, hRO56⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mC40, mRC40, huC40, hdC40, hmC40, hRC40⟩) : (region opsRaw 56 ⋆ _) m2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmO56⟩ := dl_region56_to_ops hO56
  obtain ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, hRest2⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mO56, mRO56, huO56, hdO56, hmO56, hRO56⟩) :
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆
       (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
        td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m2)
  exact ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2,
    sep_iff.mpr ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, rfl⟩, hRest2⟩

private theorem mq_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hsub : ∀ q, S1 q → S2 q) (h : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, h1, h2, h3⟩ := h
  exact ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ hp => hp.2,
    fun p hp => let ⟨o, ho, hm, he⟩ := h2 p hp.1
      ⟨o, ho, hm, fun q hq => (he q hq).imp_right fun hq' => hq'.imp_right fun hs =>
        ⟨hs, TwoZoneReach.step hp.2 hq⟩⟩,
    fun q hq => (h3 q (hsub q hq)).imp_right fun hq' => hq'.imp_right fun hs =>
      ⟨hs, TwoZoneReach.root hq⟩⟩

private theorem mq_mv_ind_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    {rt blk envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {ext0 extSE : AllocMap} {mOut : Mem 64}
    {d : LkDecl} {H : LkHeapMap} {ext : AllocMap} {rest ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hAINe : pAI ≠ 0#64) (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hΨAI : ∀ xs m0 Q0 X0,
      sfV2SimpleIndEnv ro Ψ_ind
        (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
        "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hDeclNe : declPtr ≠ 0#64) (hDecl : LiveDeclIn H declPtr d) (hrootD : 0 < rest declPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (fun st hB mH =>
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
          st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
        (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c))
      rest (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
      H ext ex hBag ed td le errSlot m) :
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    UnivDeclStepTotalSafeAddDeclBase.lkTcAddInductiveExtSpec Ψ_ad
      (rt, opsRaw, 0#64, envRaw, declPtr, ()) m
      (fun (_ok, _err, ()) m' =>
        ∃ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
          (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32),
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
            rest F_out H' ext' ex' hBag' ed' td' le' es' m')
      (fun _ _ _ _ => False) := by
  intro HookInv F_out
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨hBlk, hCtxE, hOpsE, hSE⟩, hSp, hm⟩
  let F_co : Mem 64 → Prop :=
    Eq mH ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  let R0 : Bag := bagAdd ex (bagAdd hBag rest)
  have hSplit0 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_co) := by
    intro q c hq
    rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hOut
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hM⟩ : ∃ R, (Eq mH ⋆ R) mF := ⟨_, by dsimp only [F_co] at hmF; fperm hmF⟩
        exact sep_mem_of_left hM fun _ he => he ▸ hH))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hC⟩ : ∃ R, (cell64 q stRaw ⋆ R) mF :=
          ⟨_, by unfold lkSfCtxMem at hmF; fperm hmF⟩
        exact sep_mem_of_left hC fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hO⟩ : ∃ R, (cell64 q pChk ⋆ R) mF :=
          ⟨_, by unfold lkAddDeclTcOpsMem at hmF; fperm hmF⟩
        exact sep_mem_of_left hO fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hO⟩ : ∃ R, (F_out ⋆ R) mF := ⟨_, by dsimp only [F_co, F_out] at hmF; fperm hmF⟩
        exact sep_mem_of_left hO hOut))))
  have hFr0 : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_co) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSplit0 q c hq mx
      (by fperm hmx)
  have hInv0 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag R0)) :=
    v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hInv
  refine v2IndDispatch_of_wired86_Γ1b (Ψ := Ψ_ind) (Ψ1b := Ψ1b) (Ψ_ad := Ψ_ad)
    (F_rest := F_co) (R0 := R0) api ro hnd hB hΨAI
    hopsNe hops48 hAINe hrtNe hctxNe hEnv.1.1 hTc.1.1 hDeclNe hEnv.1 hTc.1 hEnv.2 hTc.2 hDecl
    (TwoZoneReach.root (by dsimp only [rcSupp, R0, bagAdd]; omega)) hInv0 hSplit0 hFr0
    (by dsimp only [F_co, F_out] at hm ⊢; fperm hm)
    fun _ _ H' ext' ed' td' errSlot' m1 hle1 hKeep hEnv1 hTc1 hAr1 hNg1 hInv1
      ⟨mF', hmF', hSp1, _, hm1⟩ => by
    have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' := hle1.anti fun _ =>
      heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
    have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' := hle1.anti fun _ =>
      heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
    have hKeepH : ∀ q c, q ∈ mH → ext q = some c → ext' q = some c := fun q c hq hqc => by
      obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hqc
      exact hKeep q c (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, hM⟩ : ∃ R, (Eq mH ⋆ R) mF := ⟨_, by dsimp only [F_co] at hF; fperm hF⟩
        exact sep_mem_of_left hM fun _ he => he ▸ hq)) ⟨h1, h2, h3⟩ hqc
    have hCtxE' : ext' ctxRaw = some cCap := by
      obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hCtxE
      exact hKeep ctxRaw cCap (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, hC⟩ : ∃ R, (cell64 ctxRaw stRaw ⋆ R) mF :=
          ⟨_, by unfold lkSfCtxMem at hF; fperm hF⟩
        exact sep_mem_of_left hC fun _ hc => dl_cell64_base hc)) ⟨h1, h2, h3⟩ hCtxE
    have hOpsE' : ext' opsRaw = some oCap := by
      obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hOpsE
      exact hKeep opsRaw oCap (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, hO⟩ : ∃ R, (cell64 opsRaw pChk ⋆ R) mF :=
          ⟨_, by unfold lkAddDeclTcOpsMem at hF; fperm hF⟩
        exact sep_mem_of_left hO fun _ hc => dl_cell64_base hc)) ⟨h1, h2, h3⟩ hOpsE
    have hSE' : ∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → ext' q = some c := by
      intro q c hq h0; have hqc := hSE q c hq h0
      obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hqc
      exact hKeep q c (hq.imp id Or.inl) ⟨h1, h2, h3⟩ hqc
    have hm1' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32 ⋆
        F_out) m1 := by
      have h0 := sep_mono (P := Eq mF') (fun _ he => he ▸ hmF') (by fperm hm1)
      dsimp only [F_co, F_out] at h0 ⊢; fperm h0
    have hmFReg : (region ctxRaw cCap ⋆ (region opsRaw oCap ⋆ Eq mH)) mF' := by
      have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32)
        (fun _ h => dl_ctx_to_region40 h) (by dsimp only [F_co] at hmF'; fperm hmF')
      have h2 := sep_mono
        (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32)
        (fun _ h => dl_ops_to_region56 h) (by fperm h1)
      have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
      rw [show 40 + (cCap - 40) = cCap by omega] at h3
      have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
      rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
    have hSp' : ∀ q c, ext' q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
        v2TcCacheBufs td' q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
        (∀ mF, F_out mF → q ∈ mF) := by
      intro q c hq
      rcases hSp1 q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hT | hF
      · exact absurd rfl h0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
      · have hqF : q ∈ mF' := hF mF' rfl
        obtain ⟨mC, mRest1, hu1, _, hC, hR1⟩ := sep_iff.mp hmFReg
        rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF
        rcases hqF with hqC | hqR1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (dl_live_in_region_eq (by fperm hm1 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
              _) m1) hCtxE' hq ⟨mC, hC, hqC⟩).1)))))
        · obtain ⟨mO, mH1, hu2, _, hO, hH1⟩ := sep_iff.mp hR1; subst hH1
          rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqR1
          rcases hqR1 with hqO | hqH
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (dl_live_in_region_eq (by fperm hm1 :
                (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ _) m1)
                hOpsE' hq ⟨mO, hO, hqO⟩).1))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqH))))
    exact ⟨H', ext', ex, hBag, ed', td', le, errSlot', hleR, hrtNe, hctxNe, hopsNe, hops48,
      ⟨hEnv1, hAr1⟩, ⟨hTc1, hNg1⟩,
      v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hInv1,
      mH, ⟨dl_mvBlkMem_mono hleH hKeepH hBlk, hCtxE', hOpsE', hSE'⟩, hSp', hm1'⟩

private theorem mq_build_run3_and_core3
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np_mv rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {ext_i ext_out : AllocMap}
    {mOut_i mH_i m3 : Mem 64} {lkenv : LkEnv}
    {H_i H1 : LkHeapMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    (hrt : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hOps48 : opsRaw + 48#64 ≠ 0#64)
    (hCtxNone : ext_i ctxRaw = none) (hOpsNone : (ext_i.insert ctxRaw cCap) opsRaw = none)
    (hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1)
    (hEnv1 : v2AlignEnvInv (H1, ext_i) envRaw ed_i)
    (hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i)
    (hInv1 : v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hBlk1 : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H1, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hMatch_i : qi_envMatches H_i ed_i lkenv)
    (hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3) :
    let extCO := (ext_i.insert ctxRaw cCap).insert opsRaw oCap
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
        st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3 ∧
    qi_envMatches H1 ed_i lkenv ∧
    (∃ F_l, (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m3) ∧
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, extCO) envRaw ⋆
      td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      Eq mH_i ⋆ F_out) m3 := by
  intro extCO HookInv F_out
  have hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c := fun q c hq => by
    have hqc : q ≠ ctxRaw := fun h => by rw [h, hCtxNone] at hq; cases hq
    have hqo : q ≠ opsRaw := fun h => by
      have h1 : (ext_i.insert ctxRaw cCap) q = some c := by rw [AllocMap.insert_ne _ hqc]; exact hq
      rw [h, hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc]; exact hq
  have hCtxE_CO : extCO ctxRaw = some cCap := by
    have hco : ctxRaw ≠ opsRaw := fun h => by
      have := hOpsNone; rw [← h, AllocMap.insert_self] at this; cases this
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hco, AllocMap.insert_self]
  have hOpsE_CO : extCO opsRaw = some oCap := AllocMap.insert_self _ _ _
  have hEnvCO : v2AlignEnvInv (H1, extCO) envRaw ed_i :=
    ⟨sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1.1
       (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1)
         fun q c _ h => hKeepCO q c h) hInv1.1.1,
     hEnv1.2⟩
  have hTcCO : v2AlignTcInv (H1, extCO) stRaw envRaw td_i :=
    ⟨sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1.1
       (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1)
         fun q c _ h => hKeepCO q c h),
     hTc1.2⟩
  have hSpCO : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH_i ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqo))))))
    by_cases hqc : q = ctxRaw; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqc)))))
    dsimp only [extCO] at hq; rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne', rfl⟩ | hT' | hF'
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne', rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hT')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF' mH_i rfl)))))
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) m3 := by
    have hE' := sep_mono (P := ed_i.mem (H1, ext_i) envRaw)
      (fun _ h => lkDecodeEnvData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hm3)
    have hT' := sep_mono (P := td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw)
      (fun _ h => lkDecodeTcStateData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hE')
    dsimp only [F_out]; fperm hT'
  have hMatch1 : qi_envMatches H1 ed_i lkenv := qi_envMatches_mono_on hleEd1 hMatch_i
  obtain ⟨F_c, hCore3⟩ := gfNi_twoZone_to_sfEnvLiveCore (ext := extCO)
    (R_bag := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))) hEnvCO
    (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1)
    hMatch1.1 hMatch1.2.1 hMatch1.2.2.1 hMatch1.2.2.2 (by fperm hm3')
  exact ⟨⟨hrt, hCtxNe, hOpsNe, hOps48, hEnvCO, hTcCO, hInv1, mH_i,
     ⟨dl_mvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBlk1,
      hCtxE_CO, hOpsE_CO, fun q c _ h => hKeepCO q c h⟩, hSpCO, hm3'⟩,
    hMatch1,
    (let ⟨F_l, hL⟩ := UnivAddDeclOwned.sfEnvLiveCore_to_liveHeap_env hCore3; ⟨F_l, by fperm hL⟩),
    by dsimp only [F_out] at hm3'; fperm hm3'⟩

/-! ## 3. Public `v2Miq_checkDeclHooks_ind`, `_quot`, & `_reject_opaque_mutual` -/

public section

/-- **Zero-Hyp Multi-Inductive Live-Hook `.inductDecl` Closure (`v2Miq_checkDeclHooks_ind`)**:
connects `v2Miq_ad_add_inductive_extract` + `v2All5ZeroHyp_align_to_entryInv` +
`mq_free_co_preserve_liveCore` directly into compiled LIVE Kissat Mode-V `lk_sf_v2_check_decl_hooks`
for ANY `v2MiqIndDecl hasNat hasEqRefl (.inductDecl lps np tys isU) = true`, preserving ALL loop
invariants (including `v2MiqLkEnvRel`, `v2MiqNatInv`, `v2MiqNoEqReflInv`, and `SfEnvLiveCore`
after freeing `opsRaw`/`ctxRaw`)! -/
theorem v2Miq_checkDeclHooks_ind
    {L1Mod L2PlainMod : Module} {semL2 semL2Plain : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) ∧
      (∀ xs mx Px Xx,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {hasNat hasEqRefl : Bool} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {isU : Bool} {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenvC : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {F_s : Mem 64 → Prop} {mOut_i mH_i m_i : Mem 64}
    (hInd : v2MiqIndDecl hasNat hasEqRefl (.inductDecl lps np tys isU) = true)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2MiqLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP (.inductDecl lps np tys isU)) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
        Eq mH_i) m_i) :
    let d : LkDecl := .inductDecl lps np tys isU
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m6 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H6 : LkHeapMap) (F6 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
          v2MiqLkEnvRel lkenv' lkenvC' ∧
          EnvFreshAligned lkenvC' env' ∧
          env.LE env' ∧
          LkEnvContainsDecl lkenvC' d ∧
          VEnvContainsDecl env' d ∧
          v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
          v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv' ∧
          (SfEnvLiveCore rt H6 envRaw lkenv' ⋆ F6) m6)
      (fun _ _ _ _ => False) := by
  intro d
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec :=
    mq_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    mq_preDeclHooks_has_addDecl_v2 ro Ψ_ad hxb hL1
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  have hInv_i : LkLiveHeapInv rt H_i m_i :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  obtain ⟨hMatch_i, hRef_i⟩ := mq_slots_of_liveCore hE hInv_i (by fperm hm) hCore
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := mq_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    mq_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, hne⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, d, td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b _ _ _ _ hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRest1 : LkHeapLeOn (HeapReach H_i (rcSupp rest_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H_i (rcSupp td_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i := dl_alignTc_heap_mono hleTd1 hT
  have hBlk1 := dl_mvBlkMem_mono hleH1 (fun _ _ _ h => h) hBlk
  have hInv1 :
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hDecl1 : LiveDeclIn H1 dP d :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hld
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    mq_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu => let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hMatch_i.2.2.1 s hs hu
        ⟨nm, ci, hn, hc, hcn⟩) hRef_i
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext_i ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m0b := by
    have h1 := sep_mono (P := td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, ext_i)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  refine lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC => ?_
  rcases hresC with ⟨rfl, _⟩ | ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]; intro h; exact absurd h (by decide)
  dsimp only; rw [ite_eq_right hCtxNe]; rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO => ?_
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, _, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext_i := by
      funext q; by_cases hq : q = ctxRaw <;> simp [extC, AllocMap.erase, hq, hCtxNone]
    have hFrFreeC : LkExtFramed ext_i (ed_i.mem (H1, ext_i) envRaw ⋆
        (td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext_i ctxRaw cCap) (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun _ _ h => absurd h (by decide)
  dsimp only; rw [ite_eq_right hOpsNe]; rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  let extCO := extC.insert opsRaw oCap
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  obtain ⟨hAINe, hΨAI_safe, hΨAI_canon⟩ := hAdRo hRoMatch
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2CO, hRest2⟩ :=
    mq_split_ctx_ops_m2 (ctxRaw := ctxRaw) (opsRaw := opsRaw) (by omega) (by omega) (by omega)
      (by omega) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRest2, hRoMatch, hm2CO, fun m3 hm3CO => ?_⟩
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ h => h ▸ hRest2) hm3CO; fperm t
  obtain ⟨hRun3, _, ⟨F_l, hCore3'⟩, hm3Ext⟩ := mq_build_run3_and_core3 hrt hCtxNe hOpsNe hOps48
    hCtxNone hOpsNone hleEd1 hEnv1 hTc1 hInv1 hBlk1 hSp hMatch_i hm3
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hSp3 : v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ (Eq mH_i ⋆ F_out)) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · subst hqo; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q pChk ⋆ R) mF :=
          ⟨_, by unfold lkAddDeclTcOpsMem at hmF; fperm hmF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    by_cases hqc : q = ctxRaw
    · subst hqc; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q stRaw ⋆ R) mF :=
          ⟨_, by unfold lkSfCtxMem at hmF; fperm hmF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    dsimp only [extCO, extC] at hq
    rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne', rfl⟩ | hT' | hF'
    · exact absurd rfl h0
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne', rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mH_i ⋆ R) mF := ⟨_, by fperm hmF⟩
        exact sep_mem_of_left h1 fun _ he => he ▸ hF' mH_i rfl))))
  have hSafeInd := mq_mv_ind_safe (extSE := ext_i) api ro Ψ_ind Ψ1b Ψ_ad hnd hB hAINe hc40 hcFit
    ho56 hoFit hΨAI_safe hne hDecl1 hrtD hRun3
  have hV2Full : v2HeapInv H1
      (bagAdd td_i.bag (bagAdd ed_i.bag (bagAdd ex_i (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1
  have hEntry3 := v2All5ZeroHyp_align_to_entryInv hrt hCtxNe hOps48
    hRun3.2.2.2.2.1 hRun3.2.2.2.2.2.1 hRef1 hDecl1
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hV2Full hSp3
    (by fperm hm3Ext) hCore3'
  have hExt3 := v2Miq_ad_add_inductive_extract (X := fun _ _ _ _ => False) deps apiPlain
    hL2Sub ro hL1RoMod hBP128 hL1Wf hSemM hSemA hTr hRel hFreshC hNatInv hNoRfInv hInd hEntry3
  let P_lk (lkenv' : LkEnv) : Prop :=
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' ∧
      v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lkenv'
  let Q1 : Post [i32] := fun (rc, ()) m4 => rc = 0#32 →
    ∃ (lkenv' : LkEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      P_lk lkenv' ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4
  have hSndInd : Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32]
      (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3 Q1 (fun _ _ _ _ => False) := by
    refine hΨAdM _ _ _ _ _ _ _ _ _ (hΨAI_canon _ m3 _ (fun _ _ _ _ => False) hExt3) ?_
      (fun _ _ _ _ hx => hx)
    rintro ⟨rc, ⟨⟩⟩ m4 hEx hrc0
    obtain ⟨bS', b', oc', lke', lkeC', e', H4, F4, h1, h2, h3, h4, h5, h6, h7, h8, h9, hCore4⟩ :=
      hEx hrc0
    exact ⟨lke', H4, F4, ⟨bS', b', oc', lkeC', e', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hCore4⟩
  refine hAdSafePre _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [v2EnvAddDeclNonIndSpec, lkCWrapVoidSpec, lkLeanAddDeclExtSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1, hne⟩⟩)]
  rcases hDecl1 with ⟨_, _, _, hcD, _, _, _⟩
  have hinv3 : LkLiveHeapInv rt H1 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3Ext) hInv1.1.2.2.2.2.2.1
  obtain ⟨_, _, oD, hoD, htD, _, _⟩ := UnivAddDeclLeafTotalSafeBase.liveCtor_extract_lt hcD
  obtain ⟨Fobj, hFobj⟩ := UnivHeapDen.lkLiveHeapInv_obj_sep hinv3 hoD
  obtain ⟨FhD, hFhD⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep hFobj
  dsimp only [lkObjTagSpec]; rw [hcD.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨oD.hdr, FhD, hFhD, ?_⟩
  have htag6 : oD.hdr.tag.setWidth 32 = 6#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, htD]; rfl
  rw [htag6]
  simp only [show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
    show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
    show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide, ↓reduceIte]
  dsimp only [UnivDeclStepTotalSafeAddDeclBase.lkTcAddInductiveExtSpec] at hSafeInd ⊢
  rw [ite_eq_right hOpsNe] at hSafeInd ⊢
  obtain ⟨indFn, Ri, hmi, hbr⟩ := hSafeInd
  have hIndEq : indFn = pAI := Option.some.inj ((loadVal_cell64 hmi).symm.trans
    (loadVal_cell64 (by unfold lkAddDeclTcOpsMem at hm3; fperm hm3)))
  rw [hIndEq] at hmi hbr; rw [ite_eq_right hAINe] at hbr
  obtain ⟨tcCtx, oldE, R1, hmR1, hCont⟩ := hbr
  have hCtxEq : tcCtx = ctxRaw := Option.some.inj
    ((loadVal_cell64 (by fperm hmR1 : (cell64 (opsRaw + 40#64) tcCtx ⋆
        (cell (t := i32) (opsRaw + 48#64) oldE ⋆ R1)) m3)).symm.trans
      (loadVal_cell64 (by unfold lkAddDeclTcOpsMem at hm3; fperm hm3)))
  rw [hCtxEq] at hmR1 hCont
  let P3 : Mem 64 → Prop :=
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32
  obtain ⟨mP, mR3, huP, hdP, hmP, _⟩ := sep_iff.mp (by
    dsimp only [P3]; unfold lkAddDeclTcOpsMem at hm3; fperm hm3 : (P3 ⋆ _) m3)
  have hm3Eq : (cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      Eq mR3) m3 := by
    have t : (P3 ⋆ Eq mR3) m3 := sep_iff.mpr ⟨mP, mR3, huP, hdP, hmP, rfl⟩
    dsimp only [P3] at t; fperm t
  refine ⟨pAI, Ri, hmi, ?_⟩; rw [ite_eq_right hAINe]
  refine ⟨ctxRaw, 0#32, Eq mR3, hm3Eq, fun mw hmw => ?_⟩
  have hmwEq : mw = m3 := by
    have hmw' : (P3 ⋆ Eq mR3) mw := by dsimp only [P3]; fperm hmw
    obtain ⟨mP', mR', hu', _, hmP', hmR'⟩ := sep_iff.mp hmw'; subst hmR'
    have hPe : mP' = mP := by
      obtain ⟨a1, b1, u1, _, ha1, hb1⟩ := sep_iff.mp hmP'
      obtain ⟨a2, b2, u2, _, ha2, hb2⟩ := sep_iff.mp hmP
      rw [← u1, ← u2, ha1.symm.trans ha2, hb1.symm.trans hb2]
    rw [← hu', hPe, huP]
  rw [hmwEq]
  have hmR1_0 : (cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      R1) m3 := by
    have hOld0 : oldE = 0#32 := v2Obs_cell_eq_of_sep (t := i32)
      (by fperm hmR1) (by unfold lkAddDeclTcOpsMem at hm3; fperm hm3) (by decide)
      fun x y hxy => by
        have h := congrArg (scalarFromBytes i32) hxy
        rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
    rw [hOld0] at hmR1; exact hmR1
  obtain ⟨Q0, hQ0, hK0⟩ := hCont m3 hmR1_0
  have hBothΨ : Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32]
      (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
      (fun r m4 => Q0 r m4 ∧ Q1 r m4) (fun _ _ _ _ => False) :=
    hΨAdM _ _ _ _ _ _ _ _ _
      (hΨAdA (Qs := fun b : Bool => if b then Q0 else Q1)
        (fun b => match b with | true => hQ0 | false => hSndInd))
      (fun _ _ h => ⟨h true, h false⟩) (fun _ _ _ _ hx => hx)
  refine ⟨fun r m4 => Q0 r m4 ∧ Q1 r m4, hBothΨ, fun rc m4 ⟨hq0, hSnd4⟩ => ?_⟩
  have hk0 := hK0 rc m4 hq0
  have hWrap : ∀ (rc' : BitVec 32) {H2 : LkHeapMap} {ext2 : AllocMap} {ex2 hBag2 : Bag}
      {ed2 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {le2 es2 : BitVec 32} {mH2 : Mem 64},
      ext2 ctxRaw = some cCap → ext2 opsRaw = some oCap →
      v2AlignEnvInv (H2, ext2) envRaw ed2 → v2AlignTcInv (H2, ext2) stRaw envRaw td2 →
      v2HeapInv H2 (bagAdd ex2 (bagAdd ed2.bag (bagAdd td2.bag (bagAdd hBag2 rest_i)))) →
      (∀ q c, ext2 q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
        v2TcCacheBufs td2 q = some c ∨ q ∈ mH2 ∨ q = ctxRaw ∨ q = opsRaw ∨
        (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
          q ∈ mF)) →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
        td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆
        (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m4 →
      (rc' = 0#32 → ∃ lke' H4 F4, P_lk lke' ∧ (SfEnvLiveCore rt H4 envRaw lke' ⋆ F4) m4) →
      lkCps c0MheapFreeSpec (rt, opsRaw, ())
        (fun _ m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
          (fun _ m6 => rc' = 0#32 →
            ∃ bS' b' oc' lke' lkeC' e' H6 F6,
              WFStd3CastB (fun k => k ≤ 8) bS' b' e' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) bS' b' e' oc' lkeC' ∧
              v2MiqLkEnvRel lke' lkeC' ∧ EnvFreshAligned lkeC' e' ∧ env.LE e' ∧
              LkEnvContainsDecl lkeC' d ∧ VEnvContainsDecl e' d ∧
              v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) bS' e' lke' ∧
              v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl d) lke' ∧
              (SfEnvLiveCore rt H6 envRaw lke' ⋆ F6) m6) m5) m4 :=
    fun rc' {_ _ _ _ _ _ _ _ _} hCE hOE hE2 hT2 hI2 hS2 hm4' hS4 =>
      lkCps_mono c0MheapFreeSpec_mono_d2
        (mq_free_co_preserve_liveCore (P_lk := P_lk) hCtxNe hOpsNe hc40 hcFit ho56 hoFit
          hCE hOE hE2 hT2 hI2 hS2 hm4' hS4)
        fun _ _ h5 => lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun _ _ h6 h0 => by
          obtain ⟨lke', H6, F6, ⟨bS', b', oc', lkeC', e', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩,
            hC6⟩ := h6 h0
          exact ⟨bS', b', oc', lke', lkeC', e', H6, F6, a1, a2, a3, a4, a5, a6, a7, a8, a9, hC6⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hk0 ⊢
    obtain ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩ := hk0
    rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hWrap rc hCtxE2 hOpsE2 hEnv2 hTc2 hInv2 hSp2 (by fperm hm4) (fun h0 => absurd h0 hrc)
  · rw [ite_eq_right hrc] at hk0 ⊢
    obtain ⟨eb, R2, hmeb, hbr2⟩ := hk0; refine ⟨eb, R2, hmeb, ?_⟩
    by_cases heb : eb ≠ 0#32
    · rw [ite_eq_left heb] at hbr2 ⊢
      obtain ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩ := hbr2
      rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hWrap eb hCtxE2 hOpsE2 hEnv2 hTc2 hInv2 hSp2 (by fperm hm4) (fun h0 => absurd h0 heb)
    · rw [ite_eq_right heb] at hbr2 ⊢
      obtain ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩ := hbr2
      rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
      rw [ite_eq_left (rfl : true = true)]
      exact hWrap 0#32 hCtxE2 hOpsE2 hEnv2 hTc2 hInv2 hSp2 (by fperm hm4)
        (fun _ => hSnd4 (Classical.not_not.mp hrc))

/-- **Zero-Hyp Accepted & Rejected Live-Hook `.quotDecl` Closure (`v2Miq_checkDeclHooks_quot`)**:
connects `lk_sf_v2_check_std3_decl` + `v2Miq_align_envAddQuot_sound_uncond` +
`v2Miq_quotStep_canonicalize` + `dl_free_co_generic` directly into compiled LIVE Kissat Mode-V
`lk_sf_v2_check_decl_hooks` for `.quotDecl`, handling BOTH genuine `rc = 0` acceptance (after
canonical `Eq.{u}`), idempotent repeat `.quotDecl`, AND safe `rc ≠ 0` rejection (when canonical
`Eq.{u}` is absent), preserving ALL loop invariants including `SfEnvLiveCore`! -/
theorem v2Miq_checkDeclHooks_quot
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {hasNat hasEqRefl : Bool} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenvC : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {F_s : Mem 64 → Prop} {mOut_i mH_i m_i : Mem 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2MiqLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP .quotDecl) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
        Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m6 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H6 : LkHeapMap) (F6 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
          v2MiqLkEnvRel lkenv' lkenvC' ∧
          EnvFreshAligned lkenvC' env' ∧
          env.LE env' ∧
          LkEnvContainsDecl lkenvC' .quotDecl ∧
          VEnvContainsDecl env' .quotDecl ∧
          v2MiqNatInv hasNat budSub' env' lkenv' ∧
          v2MiqNoEqReflInv hasEqRefl lkenv' ∧
          (SfEnvLiveCore rt H6 envRaw lkenv' ⋆ F6) m6)
      (fun _ _ _ _ => False) := by
  have hqPtr : dP = 9#64 := hld; subst hqPtr
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec :=
    mq_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  have hInv_i : LkLiveHeapInv rt H_i m_i :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  obtain ⟨hMatch_i, hRef_i⟩ := mq_slots_of_liveCore hE hInv_i (by fperm hm) hCore
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := mq_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨by decide, by decide⟩⟩)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨by decide, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq 9#64) :=
    mq_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))),
    .quotDecl,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, rfl, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, by decide⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, .quotDecl,
    td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, rfl, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b hS3Rc _ _ hGateOf hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := by
    rcases hS3Rc with h | h | h
    · exact absurd h hs3_0
    · exact h
    · exact absurd h hs3_2
  have hGate := hGateOf hs3_1
  have hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H_i (rcSupp td_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i := dl_alignTc_heap_mono hleTd1 hT
  have hBlk1 := dl_mvBlkMem_mono hleH1 (fun _ _ _ h => h) hBlk
  have hInv1 :
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    mq_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu => let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hMatch_i.2.2.1 s hs hu
        ⟨nm, ci, hn, hc, hcn⟩) hRef_i
  have hReflName : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"] := by
    obtain ⟨⟨iv0, hIvE, hIvC⟩, _⟩ := hGate
    intro iv hf
    have hf0 := hRef1 _ _ hIvE
    rw [hf0] at hf; injection hf with h1; injection h1 with h2; subst h2; exact hIvC.2.2.2.2.1
  have hReflCtor : ∀ cv, lkenv.find? (lkStrName2 "Eq" "refl") = some cv →
      ∀ rv, cv ≠ .recInfo rv := by
    obtain ⟨_, ⟨rcv0, hCvE, _⟩⟩ := hGate
    intro cv hf rv hEq; subst hEq
    have hf0 := hRef1 _ _ hCvE; rw [hf0] at hf; cases hf
  have hHasEqReflT : hasEqRefl = true := by
    cases hEqR : hasEqRefl with
    | true => rfl
    | false =>
      obtain ⟨_, ⟨rcv0, hCvE, _⟩⟩ := hGate
      have hf0 := hRef1 _ _ hCvE
      rw [hNoRfInv hEqR] at hf0; cases hf0
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext_i ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m0b := by
    have h1 := sep_mono (P := td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, ext_i)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  refine lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC => ?_
  rcases hresC with ⟨rfl, _⟩ | ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]; intro h; exact absurd h (by decide)
  dsimp only; rw [ite_eq_right hCtxNe]; rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO => ?_
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, _, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext_i := by
      funext q; by_cases hq : q = ctxRaw <;> simp [extC, AllocMap.erase, hq, hCtxNone]
    have hFrFreeC : LkExtFramed ext_i (ed_i.mem (H1, ext_i) envRaw ⋆
        (td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext_i ctxRaw cCap) (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun _ _ h => absurd h (by decide)
  dsimp only; rw [ite_eq_right hOpsNe]; rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  let extCO := extC.insert opsRaw oCap
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2CO, hRest2⟩ :=
    mq_split_ctx_ops_m2 (ctxRaw := ctxRaw) (opsRaw := opsRaw) (by omega) (by omega) (by omega)
      (by omega) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRest2, hRoMatch, hm2CO, fun m3 hm3CO => ?_⟩
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ h => h ▸ hRest2) hm3CO; fperm t
  obtain ⟨hRun3, hMatch3, _, hm3Ext⟩ := mq_build_run3_and_core3 hrt hCtxNe hOpsNe hOps48
    hCtxNone hOpsNone hleEd1 hEnv1 hTc1 hInv1 hBlk1 hSp hMatch_i hm3
  rcases hRun3 with ⟨_, _, _, _, hEnv3, hTc3, hInv3, mH3, ⟨_, hCtxE3, hOpsE3, _⟩, hSp3, hm3R⟩
  obtain ⟨mT3, mRT3, huT3, hdT3, hmT3, hmRT3⟩ := sep_iff.mp (by fperm hm3R :
    (td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, extCO) envRaw ⋆ Eq mH3 ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)))) m3)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  let F_ctx : Mem 64 → Prop :=
    Eq mT3 ⋆ Eq mH3 ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out
  have hSpQ : v2EnvExtSplit extCO envRaw ed_i F_ctx := by
    intro q c hq
    rcases hSp3 q c hq with rfl | rfl | ⟨hne', rfl⟩ | hT' | hH' | rfl | rfl | hO'
    · exact Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hT⟩ : ∃ R, (Eq mT3 ⋆ R) mF := ⟨_, by dsimp only [F_ctx] at hmF; fperm hmF⟩
        exact sep_mem_of_left hT fun _ he => he ▸ dl_tc_mem_base hmT3)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hne', rfl⟩)
    · exact Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hT⟩ : ∃ R, (Eq mT3 ⋆ R) mF := ⟨_, by dsimp only [F_ctx] at hmF; fperm hmF⟩
        exact sep_mem_of_left hT fun _ he => he ▸ dl_tc_cacheBufs_mem hTc3.1 hT' hmT3)
    · exact Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hM⟩ : ∃ R, (Eq mH3 ⋆ R) mF := ⟨_, by dsimp only [F_ctx] at hmF; fperm hmF⟩
        exact sep_mem_of_left hM fun _ he => he ▸ hH')
    · exact Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hC⟩ : ∃ R, (cell64 q stRaw ⋆ R) mF :=
          ⟨_, by dsimp only [F_ctx] at hmF; unfold lkSfCtxMem at hmF; fperm hmF⟩
        exact sep_mem_of_left hC fun _ hc => dl_cell64_base hc)
    · exact Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hO⟩ : ∃ R, (cell64 q pChk ⋆ R) mF :=
          ⟨_, by dsimp only [F_ctx] at hmF; unfold lkAddDeclTcOpsMem at hmF; fperm hmF⟩
        exact sep_mem_of_left hO fun _ hc => dl_cell64_base hc)
    · exact Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, hO⟩ : ∃ R, (F_out ⋆ R) mF := ⟨_, by dsimp only [F_ctx] at hmF; fperm hmF⟩
        exact sep_mem_of_left hO hO')
  have hm3EqT : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, extCO) envRaw ⋆
      F_ctx) m3 := by
    have h0 := sep_iff.mpr ⟨mT3, mRT3, huT3, hdT3, rfl, hmRT3⟩
    dsimp only [F_ctx, F_out]; fperm h0
  have hInv3Q :
      v2HeapInv H1 (bagAdd ed_i.bag (bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv3
  let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
    xs = (rt, 0#64, envRaw, ()) ∧ mx = m3 ∧
    ∀ (rc : BitVec 32) (H2 : LkHeapMap) (ext2 : AllocMap) (ed2 : LkDecodeEnvData) (m4 : Mem 64),
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
        H1 H2 →
      (∀ q c, (∀ mF, F_ctx mF → q ∈ mF) → extCO q = some c → ext2 q = some c) →
      (∀ q c, ext2 q = some c →
        (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨ ((ed_i.es ≠ 0#64 → q ≠ ed_i.es) ∧ extCO q = some c)) →
      v2EnvExtSplit ext2 envRaw ed2 F_ctx →
      v2AlignEnvInv (H2, ext2) envRaw ed2 →
      v2HeapInv H2 (bagAdd ed2.bag (bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      (rc = 0#32 → ∃ (lkenv' : LkEnv) (F_sl : Mem 64 → Prop),
        lkEnvAddQuotPure lkenv = .ok lkenv' ∧ qi_envMatches H2 ed2 lkenv' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envRaw lkenv' ⋆ F_ctx ⋆ F_sl) m4) →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆ F_ctx) m4 →
      Px (rc, ()) m4
  have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
    ⟨h1, h2, fun rc H2 ext2 ed2 m4 a1 a2 a3 a4 a5 a6 a7 a8 =>
      hi _ _ (hk rc H2 ext2 ed2 m4 a1 a2 a3 a4 a5 a6 a7 a8)⟩
  have hSqL1 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_q := by
    rintro _ _ Px Xx ⟨rfl, rfl, hk⟩
    have hXFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) := by
      unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
    exact hXFree _ _ _ _ _ _ _ Xx
      (v2Miq_align_envAddQuot_sound_uncond RoState.empty hnd hrt hEnv3 hMatch3 hInv3Q hSpQ
        hm3EqT hk)
  refine mq_preDeclHooks_has_addDecl_quot ro Ψ_ad hxb hΨm hL1 hSqM hSqL1 _ m3 _
    (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hEnv3.1.1, by decide⟩⟩)]
  dsimp only [lkObjTagSpec]
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide]
  refine ⟨rfl, rfl, fun rc H2 ext2 ed2 m4 hle12 hFk hNew hSp2Q hEnv2 hInv2Q hOk4 hm4Q => ?_⟩
  dsimp only [lkExpectOkRcSpec, lkCps]
  have hKeepCtx : ext2 ctxRaw = some cCap := hFk ctxRaw cCap (fun mF hmF => by
    obtain ⟨_, hC⟩ : ∃ R, (cell64 ctxRaw stRaw ⋆ R) mF :=
      ⟨_, by dsimp only [F_ctx] at hmF; unfold lkSfCtxMem at hmF; fperm hmF⟩
    exact sep_mem_of_left hC fun _ hc => dl_cell64_base hc) hCtxE3
  have hKeepOps : ext2 opsRaw = some oCap := hFk opsRaw oCap (fun mF hmF => by
    obtain ⟨_, hO⟩ : ∃ R, (cell64 opsRaw pChk ⋆ R) mF :=
      ⟨_, by dsimp only [F_ctx] at hmF; unfold lkAddDeclTcOpsMem at hmF; fperm hmF⟩
    exact sep_mem_of_left hO fun _ hc => dl_cell64_base hc) hOpsE3
  have hKeepTc : ∀ q c, q ∈ mT3 → extCO q = some c → ext2 q = some c :=
    fun q c hq hqc => hFk q c (fun mF hmF => by
      obtain ⟨_, hT⟩ : ∃ R, (Eq mT3 ⋆ R) mF := ⟨_, by dsimp only [F_ctx] at hmF; fperm hmF⟩
      exact sep_mem_of_left hT fun _ he => he ▸ hq) hqc
  have hleTd12 : LkHeapLeOn (HeapReach H1 (rcSupp td_i.bag)) H1 H2 := hle12.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hTc2 : v2AlignTcInv (H2, ext2) stRaw envRaw td_i :=
    ⟨sfSafeTcInv_preserve (KeepRaw := fun q => q ∈ mT3) hTc3.1
      (lkDecodePreservesOn_of_heapLeOn hleTd12 hKeepTc), hTc3.2⟩
  have hmT3_2 : td_i.mem (H2, ext2) stRaw rt 0#64 envRaw mT3 :=
    lkDecodeTcStateData_preserve_on (stA := (H1, extCO)) (stB := (H2, ext2)) hmT3
      fun q _ tk hmem hl => ⟨hKeepTc q tk hmem hl.1, hl.2⟩
  have hm4Td : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td_i.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH3 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) m4 := by
    have h1 := sep_mono (P := Eq mT3) (fun _ he => he ▸ hmT3_2)
      (by dsimp only [F_ctx] at hm4Q; fperm hm4Q)
    fperm h1
  have hInv2 :
      v2HeapInv H2 (bagAdd ex_i (bagAdd ed2.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2Q
  have hSp2 : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH3 ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    rcases hNew q c hq with ⟨hne2, rfl⟩ | ⟨hneOld, hq3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hne2, rfl⟩))
    · rcases hSp3 q c hq3 with h | h | ⟨h1, rfl⟩ | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd rfl (hneOld h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  let P_lk (lkenv' : LkEnv) : Prop :=
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' .quotDecl ∧
      VEnvContainsDecl env' .quotDecl ∧
      v2MiqNatInv hasNat budSub' env' lkenv' ∧
      v2MiqNoEqReflInv hasEqRefl lkenv'
  have hFreeWrap : ∀ (rc' : BitVec 32),
      (rc' = 0#32 → ∃ lke' H4 F4, P_lk lke' ∧ (SfEnvLiveCore rt H4 envRaw lke' ⋆ F4) m4) →
      lkCps c0MheapFreeSpec (rt, opsRaw, ())
        (fun _ m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
          (fun _ m6 => rc' = 0#32 →
            ∃ bS' b' oc' lke' lkeC' e' H6 F6,
              WFStd3CastB (fun k => k ≤ 8) bS' b' e' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) bS' b' e' oc' lkeC' ∧
              v2MiqLkEnvRel lke' lkeC' ∧ EnvFreshAligned lkeC' e' ∧ env.LE e' ∧
              LkEnvContainsDecl lkeC' .quotDecl ∧ VEnvContainsDecl e' .quotDecl ∧
              v2MiqNatInv hasNat bS' e' lke' ∧ v2MiqNoEqReflInv hasEqRefl lke' ∧
              (SfEnvLiveCore rt H6 envRaw lke' ⋆ F6) m6) m5) m4 := fun rc' hS4 =>
    lkCps_mono c0MheapFreeSpec_mono_d2
      (mq_free_co_preserve_liveCore (P_lk := P_lk) hCtxNe hOpsNe hc40 hcFit ho56 hoFit
        hKeepCtx hKeepOps hEnv2 hTc2 hInv2 hSp2 (by dsimp only [F_out] at hm4Td; fperm hm4Td) hS4)
      fun _ _ h5 => lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun _ _ h6 h0 => by
        obtain ⟨lke', H6, F6, ⟨bS', b', oc', lkeC', e', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩,
          hC6⟩ := h6 h0
        exact ⟨bS', b', oc', lke', lkeC', e', H6, F6, a1, a2, a3, a4, a5, a6, a7, a8, a9, hC6⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact hFreeWrap rc (fun h0 => absurd h0 hrc)
  · rw [ite_eq_right hrc]; rw [ite_eq_left (rfl : true = true)]
    have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    refine hFreeWrap 0#32 fun _ => ?_
    obtain ⟨lkenv', _, hqOk, hMatch4, _⟩ := hOk4 rfl
    obtain ⟨bS', b', oc', lkeC', e', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      v2Miq_quotStep_canonicalize hTr hRel hFreshC hNatInv hReflName hReflCtor hqOk
    have hNoRf' : v2MiqNoEqReflInv hasEqRefl lkenv' := fun hF => by rw [hHasEqReflT] at hF; cases hF
    obtain ⟨F4, hCore4⟩ := gfNi_twoZone_to_sfEnvLiveCore (F := F_ctx) hEnv2 hInv2Q
      hMatch4.1 hMatch4.2.1 hMatch4.2.2.1 hMatch4.2.2.2 hm4Q
    exact ⟨lkenv', H2, F4, ⟨bS', b', oc', lkeC', e', h1, h2, h3, h4, h5, h6, h7, h8,
      hNoRf'⟩, hCore4⟩

/-- **Zero-Hyp Opaque / Mutual Rejection (`v2Miq_checkDeclHooks_reject_opaque_mutual`)**:
proves on compiled LIVE Kissat Mode-V `lk_sf_v2_check_decl_hooks` that ANY `.opaqueDecl _` or
`.mutualDefnDecl _` is unconditionally rejected at `lk_sf_v2_check_std3_decl`
(`rc = 0#32 → False`)! -/
theorem v2Miq_checkDeclHooks_reject_opaque_mutual
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hM0 : v2ObsEnvPostMono Γ0)
    {rt blk envRaw stRaw dP : BitVec 64} {d : LkDecl}
    {H_i : LkHeapMap} {ext_i : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m_i : Mem 64}
    (hOpMut : (∃ ov, d = .opaqueDecl ov) ∨ (∃ vs, d = .mutualDefnDecl vs))
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP d) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆
        Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) _ => rc = 0#32 → False) (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec :=
    fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl" v2CheckStd3DeclSoundSpec :=
    mq_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide)
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad v2DeclDepthNoMDataSpec_mono
      v2CheckStd3DeclSoundSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := mq_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    mq_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, hne⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, d, td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 _ _ hS3Rc _ _ hGate _ _ _ _ => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := by
    rcases hS3Rc with h | h | h
    · exact absurd h hs3_0
    · exact h
    · exact absurd h hs3_2
  have hGt := hGate hs3_1
  rcases hOpMut with ⟨ov, rfl⟩ | ⟨vs, rfl⟩ <;> exact False.elim hGt

end

#assert_std3 v2Miq_checkDeclHooks_ind
#assert_std3 v2Miq_checkDeclHooks_quot
#assert_std3 v2Miq_checkDeclHooks_reject_opaque_mutual

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotHooks
