/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete Mapped `Mem 64` Phase-1 Executions (`Run` / `Core` / `PostGuards` / `CastB7`)
(`SingleFile/UnivAddIndCoreSoundWitnessExec2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` mocks, `0` `Env.override`
shadowing) concrete mapped `Mem 64` executions of all 4 Phase-1 headline theorems:

1. **`nvExec_addIndRun_phase1_sound`**: directly executes `sfInd_addIndRun_phase1_sound` on real
   mapped `nvMemRun` (`*(self + 176#64) = 0#64`) inside `lkIndPreK 40 nvExBotEnv nvExBotPsi nvExRo`
   with a concrete non-vacuous `SfIndRunStagesSound` (every `StInv k` and `IndStateFor` inhabited!),
   returning `(false, 2#32)`.
2. **`nvExec_addInductiveCore_phase1_sound`**: directly executes
   `sfInd_addInductiveCore_phase1_sound` on real mapped `1,624`-B `nvMemCore` (`1,600`-B
   `MultiHeapInv []` + real `decl'` with `hdr.tag = 6#8`, `rc = 2#32`, scalar `nparams = 1#64`, ALL
   pointers non-null!), passing all 4 structural guards and hitting real compiled `lk_ind_state_new`
   OOM (`(false, 1#32)`).
3. **`nvExec_postGuards_core_phase1_sound`**: directly executes
   `lkPhase1PostGuardsSpec_core_phase1_sound` on `nvMemCore` through `lean__add_inductive_core` →
   real compiled `lk_dec` (decrementing `decl'.hdr.rc` in-place from `2#32` to `1#32`!) →
   `lk_nested_state_destroy`, returning `rc = 1#32`.
4. **`nvExec_envAddInductive_core_phase1_sound_castB7`**: directly executes
   `lk_env_add_inductive_core_phase1_sound_castB7` on REAL compiled `lk_env_add_inductive.body`
   inside `609`-fn `lkAddDeclIndFullMod` (`0` mocks!) instantiated with `WFStd3CastB7`,
   `TrEnvCastB`, `EnvFreshAligned`, `LkIndPhase1NestedWrapFaithful`, and `SfIndCoreEntryFaithful`
   over real mapped `1,624`-B `nvMemCoreBadNp` (ALL pointers non-null, `hdr.tag = 6#8`, non-scalar
   `nparams = 2#64`), passing `rt/env/ops/decl ≠ 0`, `lk_is_scalar = 0`, `lk_decl_kind = 6`,
   `lk_decl_induct_nparams = 2#64`, and returning `rc = 2#32`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.Decl (lk_decl_kind lk_decl_induct_nparams)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs (lkIndObjVecNewSpec lkIndCoreCertSpecs
  lkIndCoreOwnSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2 (lkIndCheckLargeElimSpec lkIndInitElimLevelSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3 (lkIndInitKTargetSpec lkIndStateDestroySpec
  lkIndWpCertSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 (lkAddInductiveCoreSpec lkIndWp4CertEnv
  lkIndWp4CertSpecs lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs
  lkAddIndInitProjsEtaSpec lkAddIndIsRecSpec lkPrecheckDeclSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
  (lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs
   lkLocalCtxValidateCertSpecs lkLocalCtxCertSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5 (lkIndStateNewSpec lkAddIndCheckTypesSpec
  lkAddIndDeclareTypesSpec lkAddIndDeclareCtorsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6 (lkAddIndRunSpec lkAddIndChkCtorsSpec
  lkAddIndMkRecInfosSpec lkAddIndDeclRecsSpec lkAddIndChkRecsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7 (lkIndOwnNames lkIndSteps lkIndBaseEnv
  lkIndFullEnv lkIndDecl6_fns lkIndRem37_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested (lk_env_add_inductive lkIndNested_fns)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp (lkEnvAddInductiveSpec
  lkNestedStateDestroySpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2 (lkNestedStateNewSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3 (lkNestedRunSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4 (lkLeanEnvAddInductiveSpec)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5 (lkIndNestedAllSteps)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upHdrAt_det)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (multiHeapInv_det_split)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase (sfCell64_agree)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundRun
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndCoreSoundWitnessExec2 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete Mapped `Mem 64` Layouts (`nvMemRun`, `nvMemCore`, `nvMemCoreBadNp`) -/

/-- Concrete mapped `Mem 64` for `sfInd_addIndRun_phase1_sound` (`self = 0x5000#64`,
`*(self + 8) = 0x2000#64`, `*(self + 16) = 0x3000#64`, `*(self + 176) = 0#64`). -/
@[expose] def nvMemRun : Mem 64 :=
  ((bytes64 [0x2000#64, 0x3000#64]).At 0x5008#64) ∪ ((bytes64 [0#64]).At 0x50B0#64)

/-- Concrete disjoint `8`-B mapped `Mem 64` at `0x9000#64` inhabiting `StInv 1..13` (non-vacuous!).
-/
@[expose] def nvMemRunDone : Mem 64 :=
  (bytes64 [0x1000#64]).At 0x9000#64

/-- Concrete `LeanObjHdr` for an inductive declaration (`tag = 6#8`, `rc = 2#32` so `lk_dec`
decrements `rc` in-place from `2#32` to `1#32` without freeing!). -/
@[expose] def nvDeclHdr2 : LeanObjHdr :=
  { rc := 2#32, csSz := 0#16, other := 0#8, tag := 6#8 }

@[expose] def nvDeclHdr1 : LeanObjHdr := lkDecRc1 nvDeclHdr2

@[expose] def nvDeclBytes (hdr : LeanObjHdr) (npRaw : BitVec 64) : List UInt8 :=
  LeanObjHdr.toBytes hdr ++ bytes64 [0#64, npRaw]

/-- Concrete mapped `1,624`-B `Mem 64` for `sfInd_addInductiveCore_phase1_sound` and
`lkPhase1PostGuardsSpec_core_phase1_sound`: `1,600`-B `MultiHeapInv []` at `nvRtAddr` + real
`decl'` at `nvDeclAddr` (`tag = 6#8`, `rc = 2#32`, scalar `nparams = 1#64`). -/
@[expose] def nvMemCore : Mem 64 :=
  (nvRtBytes ++ nvDeclBytes nvDeclHdr2 1#64).At nvRtAddr

/-- Concrete mapped `1,624`-B `Mem 64` for `lk_env_add_inductive_core_phase1_sound_castB7`:
ALL pointers non-null, `hdr.tag = 6#8`, `rc = 2#32`, non-scalar `nparams = 2#64`. -/
@[expose] def nvMemCoreBadNp : Mem 64 :=
  (nvRtBytes ++ nvDeclBytes nvDeclHdr2 2#64).At nvRtAddr

/-- Spatial invariant matching `nvMemCore` / `nvMemCoreBadNp` (`MultiHeapInv []` + `lkRtMetaMem` +
`LeanObjHdr` at `nvDeclAddr` + `nparams` cell at `nvDeclAddr + 16#64`). -/
@[expose] def nvCoreMemPred (hdr : LeanObjHdr) (npRaw : BitVec 64) (m : Mem 64) : Prop :=
  (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
   lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                          liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
   LeanObjHdr.bytesRep.atPtr nvDeclAddr hdr ⋆
   cell64 (nvDeclAddr + 8#64) 0#64 ⋆
   cell64 (nvDeclAddr + 16#64) npRaw) m

end

/-! ## 2. Private Domain, Unwrap, & Faithful Contract Helpers -/

private theorem nvMemRun_no_0x5048 {v : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 (0x5000#64 + 72#64) v ⋆ R) nvMemRun) : False := by
  have hm := mem_of_cell64 h
  dsimp only [nvMemRun] at hm
  rw [Std.ExtHashMap.mem_union_iff] at hm
  rcases hm with h1 | h2
  · exact no_mem_At_of_range (by simp [bytes64_length]) (by simp [bytes64_length]) h1
  · exact no_mem_At_of_range (by simp [bytes64_length]) (by simp [bytes64_length]) h2

private theorem nvMemRunDone_no_cell64 {a v : BitVec 64} {R : Mem 64 → Prop}
    (hOut : a.toNat < 0x9000 ∨ 0x9008 ≤ a.toNat)
    (h : (cell64 a v ⋆ R) nvMemRunDone) : False :=
  no_mem_At_of_range (by simp [bytes64_length]; omega) (by simp [bytes64_length]) (mem_of_cell64 h)

private theorem nvMemRunDone_no_cell32 {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    (hOut : a.toNat < 0x9000 ∨ 0x9008 ≤ a.toNat)
    (h : (cell (t := i32) a v ⋆ R) nvMemRunDone) : False :=
  no_mem_At_of_range (by simp [bytes64_length]; omega) (by simp [bytes64_length]) (mem_of_cell32 h)

private theorem nvMemRunDone_no_mheap {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {R : Mem 64 → Prop}
    (hOut : rt.toNat < 0x9000 ∨ 0x9008 ≤ rt.toNat)
    (h : (MultiHeapInv rt regs live ⋆ R) nvMemRunDone) : False := by
  obtain ⟨m1, m2, hu, hd, ⟨st, _, _, _, hm1⟩, hR⟩ := sep_iff.mp h
  unfold mheapMem at hm1
  have hSep : ((cell64 rt (BitVec.ofNat 64 st.regs.length) ⋆
      cell64 (rt + 8#64) (BitVec.ofNat 64 st.active) ⋆
      array64 (rt + 16#64) st.heaps ⋆ array64 (rt + 528#64) st.bases ⋆
      array64 (rt + 1040#64) st.ends ⋆ regionsMem st.regs) ⋆ R) nvMemRunDone :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hR⟩
  have hC : (cell64 rt (BitVec.ofNat 64 st.regs.length) ⋆
      (cell64 (rt + 8#64) (BitVec.ofNat 64 st.active) ⋆
       array64 (rt + 16#64) st.heaps ⋆ array64 (rt + 528#64) st.bases ⋆
       array64 (rt + 1040#64) st.ends ⋆ regionsMem st.regs ⋆ R)) nvMemRunDone := by
    fperm hSep
  exact nvMemRunDone_no_cell64 hOut hC

private theorem array64_mem_range {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (hNoWrap : a.toNat + xs.length * 8 < 2 ^ 64)
    (hm : array64 a xs m) : ∀ p ∈ m, a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + xs.length * 8 := by
  induction xs generalizing a m with
  | nil =>
    rw [array64_nil] at hm
    have he : m = ∅ := emp_iff.mp hm
    subst he; intro p hp; exact False.elim (Std.ExtHashMap.not_mem_empty hp)
  | cons x rest ih =>
    rw [array64_cons] at hm
    obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
    intro p hp
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hp
    rcases hp with hp1 | hp2
    · change (Int.toBytes 8 x.toInt).At a = m1 at hm1
      rw [← hm1] at hp1
      obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hp1
      rw [Int.toBytes_length] at hi
      have hTo : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hNoWrap; omega
      rw [heq, hTo]; simp; omega
    · have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
        rw [BitVec.toNat_add]; simp at hNoWrap ⊢; omega
      have hSub := ih (a := a + 8#64) (by simp at hNoWrap; omega) hm2 p hp2
      simp; omega

private theorem nvCoreMemPred_mem_range {hdr : LeanObjHdr} {npRaw : BitVec 64} {m : Mem 64}
    (hm : nvCoreMemPred hdr npRaw m) : ∀ p ∈ m, 0x10000 ≤ p.toNat ∧ p.toNat < 0x10658 := by
  have sepRange : ∀ {P1 P2 : Mem 64 → Prop},
      (∀ m1, P1 m1 → ∀ p ∈ m1, 0x10000 ≤ p.toNat ∧ p.toNat < 0x10658) →
      (∀ m2, P2 m2 → ∀ p ∈ m2, 0x10000 ≤ p.toNat ∧ p.toNat < 0x10658) →
      ∀ mx, (P1 ⋆ P2) mx → ∀ p ∈ mx, 0x10000 ≤ p.toNat ∧ p.toNat < 0x10658 := by
    intro _ _ h1 h2 _ hS p hp
    obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hS
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hp
    rcases hp with hp1 | hp2; exact h1 m1 hm1 p hp1; exact h2 m2 hm2 p hp2
  have cellRange : ∀ (a v : BitVec 64), 0x10000 ≤ a.toNat → a.toNat + 8 ≤ 0x10658 →
      ∀ m0, cell64 a v m0 → ∀ p ∈ m0, 0x10000 ≤ p.toNat ∧ p.toNat < 0x10658 := by
    intro a v hlo hhi m0 hc p hp
    change (Int.toBytes 8 v.toInt).At a = m0 at hc
    rw [← hc] at hp
    obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hp; rw [Int.toBytes_length] at hi
    have hTo : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [heq, hTo]; omega
  unfold nvCoreMemPred at hm
  refine sepRange (sepRange (sepRange (sepRange (fun m1 h1 => ?_) (fun m2 h2 => ?_))
    (fun m3 h3 => ?_)) (cellRange (nvDeclAddr + 8#64) 0#64 (by decide) (by decide)))
    (cellRange (nvDeclAddr + 16#64) npRaw (by decide) (by decide)) m hm
  · obtain ⟨st, hwf, hregs, _, hm1⟩ := h1
    unfold mheapMem at hm1; rw [hregs] at hm1; dsimp only [regionsMem] at hm1; rw [sep_emp] at hm1
    refine sepRange (sepRange (sepRange (sepRange (cellRange nvRtAddr _ (by decide) (by decide))
      (cellRange (nvRtAddr + 8#64) _ (by decide) (by decide)))
      (fun ma ha p hp => by
        have hr := array64_mem_range (by rw [hwf.2.1]; decide) ha p hp
        rw [hwf.2.1] at hr; simp [nvRtAddr, mheapMaxRegions] at hr; omega))
      (fun ma ha p hp => by
        have hr := array64_mem_range (by rw [hwf.2.2.1]; decide) ha p hp
        rw [hwf.2.2.1] at hr; simp [nvRtAddr, mheapMaxRegions] at hr; omega))
      (fun ma ha p hp => by
        have hr := array64_mem_range (by rw [hwf.2.2.2.1]; decide) ha p hp
        rw [hwf.2.2.2.1] at hr; simp [nvRtAddr, mheapMaxRegions] at hr; omega) m1 hm1
  · unfold lkRtMetaMem at h2
    refine sepRange (sepRange (sepRange (sepRange (sepRange
      (cellRange (nvRtAddr + 1552#64) _ (by decide) (by decide))
      (cellRange (nvRtAddr + 1560#64) _ (by decide) (by decide)))
      (cellRange (nvRtAddr + 1568#64) _ (by decide) (by decide)))
      (cellRange (nvRtAddr + 1576#64) _ (by decide) (by decide)))
      (cellRange (nvRtAddr + 1584#64) _ (by decide) (by decide)))
      (cellRange (nvRtAddr + 1592#64) _ (by decide) (by decide)) m2 h2
  · intro p hp
    change (LeanObjHdr.toBytes hdr).At nvDeclAddr = m3 at h3
    rw [← h3] at hp
    obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hp; rw [LeanObjHdr.toBytes_length] at hi
    have hTo : (nvDeclAddr + BitVec.ofNat 64 i).toNat = nvDeclAddr.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [nvDeclAddr]; omega
    rw [heq, hTo]; simp [nvDeclAddr]; omega

private theorem nvMemCore_sep (hdr : LeanObjHdr) (npRaw : BitVec 64) :
    nvCoreMemPred hdr npRaw ((nvRtBytes ++ nvDeclBytes hdr npRaw).At nvRtAddr) := by
  have hD : (LeanObjHdr.bytesRep.atPtr nvDeclAddr hdr ⋆
      cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) npRaw)
      ((nvDeclBytes hdr npRaw).At nvDeclAddr) := by
    have h1 : LeanObjHdr.bytesRep.atPtr nvDeclAddr hdr ((LeanObjHdr.toBytes hdr).At nvDeclAddr) :=
      rfl
    have h2 := array64_2_at (nvDeclAddr + 8#64) 0#64 npRaw
    have h12 := at_append_sep (n1 := 8) (n2 := 16) (LeanObjHdr.toBytes_length hdr)
      (by simp [bytes64_length]) (by decide) h1 h2
    have e16 : nvDeclAddr + 8#64 + 8#64 = nvDeclAddr + 16#64 := rfl
    rw [e16] at h12; unfold nvDeclBytes; fperm h12
  have hAll := at_append_sep (n1 := 1600) (n2 := 24) nvRtBytes_len
    (by simp [nvDeclBytes, LeanObjHdr.toBytes_length, bytes64_length]) (by decide)
    nvRt_mheap_ok hD
  unfold nvCoreMemPred; fperm hAll

private theorem ofTable_elim_ex {tbl : List SpecEntry} {e : SpecEntry}
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (hnd : (tbl.map (·.name)).Nodup) (hm : e ∈ tbl)
    (ht : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => cases hm
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · rcases ht with ⟨_, hc⟩ | ⟨hne, _⟩; exact hc; exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases ht with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hm'))
      · exact ih hnd.2 hm' h2

private theorem ofTable_notin_ex {tbl : List SpecEntry} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hni : f ∉ tbl.map (·.name)) (ht : Env.ofTable tbl f as bs xs m Q X) : False := by
  induction tbl with
  | nil => exact ht
  | cons _ _ ih =>
    rcases ht with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, h2⟩
    · exact hni (by simp [h1])
    · exact ih (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

private theorem not_mem_of_sigs_ex {tbl : List SpecEntry} {fns : List Fn} {nm : Sym}
    (hsigs : tbl.map SpecEntry.sig = fns.map Fn.sig)
    (hany : (fns.any fun f => f.name == nm) = false) : nm ∉ tbl.map (·.name) := by
  have hmap : tbl.map (·.name) = fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) hsigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  rw [hmap]; intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  have ht : (fns.any fun g => g.name == f.name) = true := List.any_eq_true.mpr ⟨f, hf, by simp⟩
  rw [ht] at hany; cases hany

private theorem nodup_of_sigs_ex {M : LeanQbe.T.Module} {tbl : List SpecEntry}
    (hac : M.checkAcyclicTrie = true) (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hac
    (by have h := congrArg (List.map Prod.fst) hsigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem mem_coreCert_isScalar_ex :
    ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))))

private theorem mem_envCert_isScalar_ex :
    ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl)))))

private theorem mem_coreCert_dec_ex :
    ⟨"lk_dec", [i64, i64], [i32], lkDecCoreSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl))))

private theorem mem_envCert_dec_ex :
    ⟨"lk_dec", [i64, i64], [i32], lkDecCoreSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl)))))

private theorem mem_multiHeap_malloc_ex :
    ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩ ∈ multiHeapSpecs := by
  dsimp only [multiHeapSpecs]
  exact List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)

private theorem mem_coreCert_malloc_ex :
    ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ mem_multiHeap_malloc_ex)))

private theorem mem_envCert_malloc_ex :
    ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ mem_multiHeap_malloc_ex))))

private theorem mem_coreFull_of_coreCert {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkCoreFullCertSpecs := by
  dsimp only [lkCoreFullCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_coreFull_isScalar_ex :
    ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩ ∈ lkCoreFullCertSpecs :=
  mem_coreFull_of_coreCert mem_coreCert_isScalar_ex

private theorem mem_coreFull_dec_ex :
    ⟨"lk_dec", [i64, i64], [i32], lkDecCoreSpec, false⟩ ∈ lkCoreFullCertSpecs :=
  mem_coreFull_of_coreCert mem_coreCert_dec_ex

private theorem mem_coreFull_malloc_ex :
    ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩ ∈ lkCoreFullCertSpecs :=
  mem_coreFull_of_coreCert mem_coreCert_malloc_ex

private theorem mem_envCert_declKind_ex :
    ⟨"lk_decl_kind", [i64], [i32], lkObjTagSpec, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 110) rfl))))

private theorem mem_envCert_nparams_ex :
    ⟨"lk_decl_induct_nparams", [i64], [i64], lkFieldGetSpec 1, false⟩ ∈ lkEnvCertSpecs := by
  dsimp only [lkEnvCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 113) rfl))))

private theorem lkIndNestedPre23_unwrap_coreAndEnv {e : SpecEntry}
    (hni23 : e.name ∉ (lkIndNested_fns.take 23).map Fn.name)
    (hniOwn : e.name ∉ lkIndOwnNames)
    (hInW4 : e.name ∈ Env.InductiveWp4.lkIndWp4CertMod.fns.map Fn.name)
    (hCore : e ∈ lkCoreCertSpecs) (hEnv : e ∈ lkEnvCertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo e.name e.as e.rs xs m Q X) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hni23' : e.name ∉ ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps _).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; exact hni23
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ e.name e.as e.rs hni23'] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  have hB0 : ∃ Q2 : Post e.rs, lkFullBase0Env nvExBotEnv e.name e.as e.rs xs m Q2
      (fun _ _ _ _ => False) ∧ ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL1 with hb | hI
    · exact ⟨Q1, hb, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hI
      have hniI : e.name ∉ (lkIndSteps (nvExBotPsi nvExRo)).map (·.fn.name) := by
        have hEq : (lkIndSteps (nvExBotPsi nvExRo)).map (·.fn.name) = lkIndOwnNames := by
          change (lkIndSteps _).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; exact hniOwn
      rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniI] at hI
      dsimp only [lkIndBaseEnv] at hI
      rw [ite_eq_right hniOwn, ite_eq_left hInW4] at hI
      rcases hI with ⟨Q2, X2, hW4, hQ2, hX2⟩
      have hX2f : X2 = fun _ _ _ _ => False := by
        funext s a r m'; exact propext ⟨hX2 s a r m', False.elim⟩
      subst hX2f
      exact ⟨Q2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hW4))))), hQ2⟩
  obtain ⟨Q2, hb, hQ2⟩ := hB0
  refine ⟨Q2, ?_, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩
  rcases hb with hC | hF | hL | hQ | hA | hW | ⟨_, hBot⟩
  · exact ofTable_elim_ex
      (nodup_of_sigs_ex lkCoreFullCertMod_checkAcyclicTrie lkCoreFullCertSpecs_sigs)
      (mem_coreFull_of_coreCert hCore) hC
  · exact ofTable_elim_ex
      (nodup_of_sigs_ex lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
      (by dsimp only [lkStd3CleanFlagsCertSpecs]; exact List.mem_append_left _ hEnv) hF
  · exact ofTable_elim_ex
      (nodup_of_sigs_ex lkLocalCtxValidateCertMod_checkAcyclicTrie lkLocalCtxValidateCertSpecs_sigs)
      (by dsimp only [lkLocalCtxValidateCertSpecs, lkLocalCtxCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hCore)) hL
  · exact ofTable_elim_ex
      (nodup_of_sigs_ex lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertSpecs_sigs)
      (by dsimp only [lkQuotBuildCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hCore)) hQ
  · exact ofTable_elim_ex
      (nodup_of_sigs_ex lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
      (by dsimp only [lkAddDeclChecksCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ hEnv)) hA
  · exact ofTable_elim_ex
      (nodup_of_sigs_ex lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      (by dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hCore)))) hW
  · exact False.elim hBot

private theorem lkIndPreK_unwrap_objvec_new {k : Nat}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {rt : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lk_ind_objvec_new" [i64] [i64] (rt, ()) m Q X) :
    ∃ (Q' : Post [i64]) (X' : XPost), lkIndObjVecNewSpec (rt, ()) m Q' X' ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hniK : "lk_ind_objvec_new" ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    intro hm
    have hSub : ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) ⊆ lkIndOwnNames := by
      intro x hx
      have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
        change (lkIndSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [← hEq]
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (List.mem_of_mem_take hs)
    exact absurd (hSub hm) (by decide)
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_ind_objvec_new" [i64] [i64] hniK] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
  rcases h with ⟨Q1, X1, hW4, hQ1, _⟩
  have hnd := nodup_of_sigs_ex lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs
  have hmem : ⟨"lk_ind_objvec_new", [i64], [i64], lkIndObjVecNewSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
    dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 1) rfl))))
  exact ⟨Q1, X1, ofTable_elim_ex hnd hmem hW4, hQ1⟩

private theorem lkIndPre30_unwrap_is_rec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post [.bool, .bool, i32]} {X : XPost}
    (h : lkIndPreK 30 Γext Ψ ro "lean__add_inductive_fn__is_rec" [i64, i64] [.bool, .bool, i32]
      (rt, st, ()) m Q X) :
    ∃ Q' : Post [.bool, .bool, i32],
      lkAddIndIsRecSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 29 Γext Ψ ro) "lk_ind_has_ind_occ" [i64, i64] [i32])
        (rt, st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 30 = (lkIndSteps (Ψ ro)).take 29 ++
      [⟨Env.Inductive.lean__add_inductive_fn__is_rec, fun Γ =>
        lkAddIndIsRecSpec (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" [i64, i64] [i32])⟩] := rfl
  have hApp : ∀ (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep) (s : Env.InductiveWp5.EnvStep),
      Env.InductiveWp5.envFold Γ₀ (pre ++ [s]) =
        Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
          s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)) := by
    intro Γ₀ pre; induction pre generalizing Γ₀ with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; exact ih _ _
  dsimp only [lkIndPreK] at h
  rw [hsp, hApp] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at h
  exact h

private theorem lkIndPre41_has_state_new_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs m Q X}
    (h : lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro) xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK 41 Γext Ψ ro "lk_ind_state_new" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 41 = (lkIndSteps (Ψ ro)).take 13 ++
      ⟨Env.Inductive.lk_ind_state_new, lkIndStateNewSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 41).drop 14 := rfl
  have hApp : ∀ (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
      (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep),
      Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
        Env.InductiveWp5.envFold
          (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
            s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre))) post := by
    intro Γ₀ pre s post; induction pre generalizing Γ₀ with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have hni : "lk_ind_state_new" ∉ (((lkIndSteps (Ψ ro)).take 41).drop 14).map (·.fn.name) := by
    have hEq : (((lkIndSteps (Ψ ro)).take 41).drop 14).map (·.fn.name) =
        (((lkIndDecl6_fns ++ lkIndRem37_fns).take 41).drop 14).map Fn.name := by
      change (((lkIndSteps _).take 41).drop 14).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map, List.map_drop, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndPreK]; rw [hsp, hApp, Env.InductiveWp5.envFold_notin _ _ _ _ _ hni]
  dsimp only [Env.InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem lkIndPre13_has_malloc_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    (lkIndPreK 13 Γext Ψ ro).Has "c0_mheap_malloc" c0MheapMallocSpec := by
  intro xs m Q X hs
  have hni13 : "c0_mheap_malloc" ∉ ((lkIndSteps (Ψ ro)).take 13).map (·.fn.name) := by
    have hEq : ((lkIndSteps (Ψ ro)).take 13).map (·.fn.name) =
        ((lkIndDecl6_fns ++ lkIndRem37_fns).take 13).map Fn.name := by
      change ((lkIndSteps _).take 13).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ "c0_mheap_malloc" [i64, i64] [i64] hni13]
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  refine ⟨Q, fun _ _ _ _ => False, ?_, fun _ _ hx => hx, fun _ _ _ _ hf => False.elim hf⟩
  have hsat : lkIndWp4CertEnv.Sat lkIndWp4CertSpecs :=
    Env.Sat.ofTable_self (nodup_of_sigs_ex lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
  have hmem : ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
    dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem_coreCert_malloc_ex)))
  exact Env.Sat.has_of_noExit_false hsat hmem rfl xs m Q _ hs

private theorem lkIndPre13_unwrap_malloc_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {xs m Q X}
    (h : lkIndPreK 13 Γext Ψ ro "c0_mheap_malloc" [i64, i64] [i64] xs m Q X) :
    ∃ (Q' : Post [i64]) (X' : XPost), c0MheapMallocSpec xs m Q' X' ∧ ∀ r m', Q' r m' → Q r m' := by
  have hni13 : "c0_mheap_malloc" ∉ ((lkIndSteps (Ψ ro)).take 13).map (·.fn.name) := by
    have hEq : ((lkIndSteps (Ψ ro)).take 13).map (·.fn.name) =
        ((lkIndDecl6_fns ++ lkIndRem37_fns).take 13).map Fn.name := by
      change ((lkIndSteps _).take 13).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ "c0_mheap_malloc" [i64, i64] [i64] hni13] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
  rcases h with ⟨Q1, X1, hW4, hQ1, _⟩
  have hnd := nodup_of_sigs_ex lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs
  have hmem : ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩ ∈
      lkIndWp4CertSpecs := by
    dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem_coreCert_malloc_ex)))
  exact ⟨Q1, X1, ofTable_elim_ex hnd hmem hW4, hQ1⟩

private theorem lkIndNestedPre23_has_core_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {e : SpecEntry}
    (hni23 : e.name ∉ (lkIndNested_fns.take 23).map Fn.name)
    (hniNest : e.name ∉ lkIndNested_fns.map Fn.name)
    (hmem : e ∈ lkCoreFullCertSpecs) (hno : e.noExit = false)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (hs : e.spec xs m Q (fun _ _ _ _ => False)) :
    lkIndNestedPre23 Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hni23' : e.name ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; exact hni23
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ e.name e.as e.rs hni23']
  refine ⟨Q, ⟨hniNest, Or.inl (Or.inl ?_)⟩, fun _ _ hq => hq⟩
  have hsat : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
    Env.Sat.ofTable_self (nodup_of_sigs_ex lkCoreFullCertMod_checkAcyclicTrie
      lkCoreFullCertSpecs_sigs)
  exact Env.Sat.has_of_noExit_false hsat hmem hno xs m Q (fun _ _ _ _ => False) hs

private theorem lkIndNestedPre23_has_nestedDestroy_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (lkIndNestedPre23 Γext Ψ ro).Has "lk_nested_state_destroy" lkNestedStateDestroySpec := by
  intro xs m Q X hs
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      [] ++ ⟨Env.InductiveNested.lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1 := rfl
  have hni : "lk_nested_state_destroy" ∉
      (((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1).map (·.fn.name) := by
    have hEq : (((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1).map (·.fn.name) =
        ((lkIndNested_fns.take 23).drop 1).map Fn.name := by
      change (((lkIndNestedAllSteps _).take 23).drop 1).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map, List.map_drop, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]; rw [hsp]
  exact envFold_bind_at hni hs

private theorem lkIndNestedPre23_unwrap_nestedDestroy_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {xs m Q X}
    (h : lkIndNestedPre23 Γext Ψ ro "lk_nested_state_destroy" [i64, i32] [] xs m Q X) :
    ∃ Q' : Post [], lkNestedStateDestroySpec xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (Ψ ro)).take 23 =
      [] ++ ⟨Env.InductiveNested.lk_nested_state_destroy, fun _ => lkNestedStateDestroySpec⟩ ::
      ((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1 := rfl
  have hni : "lk_nested_state_destroy" ∉
      (((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1).map (·.fn.name) := by
    have hEq : (((lkIndNestedAllSteps (Ψ ro)).take 23).drop 1).map (·.fn.name) =
        ((lkIndNested_fns.take 23).drop 1).map Fn.name := by
      change (((lkIndNestedAllSteps _).take 23).drop 1).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map, List.map_drop, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h; rw [hsp] at h
  exact envFold_extract_at hni h

private theorem lkIndNestedPre23_has_declKind_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (lkIndNestedPre23 Γext Ψ ro).Has "lk_decl_kind" lkObjTagSpec := by
  intro xs m Q X hs
  have hni23 : "lk_decl_kind" ∉ ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" [i64] [i32] hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) = ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
      (lkIndSteps (Ψ ro)).tail := rfl
  have hniT : "lk_decl_kind" ∉ (lkIndSteps (Ψ ro)).tail.map (·.fn.name) := by
    have hEq : (lkIndSteps (Ψ ro)).tail.map (·.fn.name) = lkIndOwnNames.tail := by
      change (lkIndSteps (Ψ ro)).tail.map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change Env.InductiveWp5.envFold
    (Env.InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" [i64] [i32]
      lkObjTagSpec) (lkIndSteps (Ψ ro)).tail "lk_decl_kind" [i64] [i32] xs m Q
      (fun _ _ _ _ => False)
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_decl_kind" [i64] [i32] hniT]
  dsimp only [Env.InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

private theorem lkIndNestedPre23_has_nparams_ex {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} :
    (lkIndNestedPre23 Γext Ψ ro).Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) := by
  intro xs m Q X hs
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (Ψ ro)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps (Ψ ro)).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23]
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" [i64] [i64] hni23]
  refine ⟨Q, ⟨by decide, Or.inr ?_⟩, fun _ _ hq => hq⟩
  dsimp only [lkIndFullEnv]
  have hsp : lkIndSteps (Ψ ro) =
      [⟨lk_decl_kind, fun _ => lkObjTagSpec⟩,
       ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩] ++
      (lkIndSteps (Ψ ro)).drop 2 := rfl
  have hniD2 : "lk_decl_induct_nparams" ∉ ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) := by
    have hEq : ((lkIndSteps (Ψ ro)).drop 2).map (·.fn.name) = lkIndOwnNames.drop 2 := by
      change ((lkIndSteps (Ψ ro)).drop 2).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  rw [hsp]
  change Env.InductiveWp5.envFold
    (Env.InductiveWp5.envBind
      (Env.InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env Γext)) "lk_decl_kind" [i64] [i32]
        lkObjTagSpec)
      "lk_decl_induct_nparams" [i64] [i64] (lkFieldGetSpec 1))
    ((lkIndSteps (Ψ ro)).drop 2) "lk_decl_induct_nparams" [i64] [i64] xs m Q
    (fun _ _ _ _ => False)
  rw [Env.InductiveWp5.envFold_notin _ _ "lk_decl_induct_nparams" [i64] [i64] hniD2]
  dsimp only [Env.InductiveWp5.envBind]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, hs, fun _ _ hq => hq⟩

private theorem lkIndNestedPre23_unwrap_isScalar_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lk_is_scalar" [i64] [i32] xs m Q X) :
    Q (if isTaggedScalar xs.1 then 1#32 else 0#32, ()) m := by
  have hInW4 : "lk_is_scalar" ∈ Env.InductiveWp4.lkIndWp4CertMod.fns.map Fn.name := by
    have h0 : (Env.InductiveWp4.lkIndWp4CertMod.fns.any fun f =>
        f.name == "lk_is_scalar") = true := by
      t_kernel_rfl
    obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp h0
    exact List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩
  obtain ⟨Q', hS, hQ'⟩ := lkIndNestedPre23_unwrap_coreAndEnv
    (e := ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩)
    (by decide) (by decide) hInW4 mem_coreCert_isScalar_ex mem_envCert_isScalar_ex h
  exact hQ' _ _ hS

private theorem lkIndNestedPre23_unwrap_dec_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lk_dec" [i64, i64] [i32] xs m Q X) :
    ∃ Q' : Post [i32], lkDecCoreSpec xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hInW4 : "lk_dec" ∈ Env.InductiveWp4.lkIndWp4CertMod.fns.map Fn.name := by
    have h0 : (Env.InductiveWp4.lkIndWp4CertMod.fns.any fun f => f.name == "lk_dec") = true := by
      t_kernel_rfl
    obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp h0
    exact List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩
  exact lkIndNestedPre23_unwrap_coreAndEnv
    (e := ⟨"lk_dec", [i64, i64], [i32], lkDecCoreSpec, false⟩)
    (by decide) (by decide) hInW4 mem_coreCert_dec_ex mem_envCert_dec_ex h

private theorem lkIndNestedPre23_unwrap_malloc_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "c0_mheap_malloc"
      [i64, i64] [i64] xs m Q X) :
    ∃ Q' : Post [i64], c0MheapMallocSpec xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hInW4 : "c0_mheap_malloc" ∈ Env.InductiveWp4.lkIndWp4CertMod.fns.map Fn.name := by
    have h0 : (Env.InductiveWp4.lkIndWp4CertMod.fns.any fun f =>
        f.name == "c0_mheap_malloc") = true := by
      t_kernel_rfl
    obtain ⟨f, hf, hfn⟩ := List.any_eq_true.mp h0
    exact List.mem_map.mpr ⟨f, hf, beq_iff_eq.mp hfn⟩
  exact lkIndNestedPre23_unwrap_coreAndEnv
    (e := ⟨"c0_mheap_malloc", [i64, i64], [i64], c0MheapMallocSpec, false⟩)
    (by decide) (by decide) hInW4 mem_coreCert_malloc_ex mem_envCert_malloc_ex h

private theorem lkIndNestedPre23_unwrap_declKind_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lk_decl_kind" [i64] [i32] xs m Q X) :
    ∃ Q' : Post [i32], lkObjTagSpec xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lk_decl_kind" ∉
      ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps _).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_kind" [i64] [i32] hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · refine ⟨Q1, ?_, hQ1⟩
    rcases hb with hC | hF | hL | hQ | hA | hW | ⟨_, hBot⟩
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkCoreFullCertSpecs_sigs
        (by t_kernel_rfl)) hC)
    · dsimp only [lkStd3CleanFlagsCertEnv] at hF
      exact ofTable_elim_ex
        (nodup_of_sigs_ex lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_declKind_ex)
        hF
    · exact False.elim (ofTable_notin_ex
        (not_mem_of_sigs_ex lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkQuotBuildCertSpecs_sigs
        (by t_kernel_rfl)) hQ)
    · exact ofTable_elim_ex
        (nodup_of_sigs_ex lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_declKind_ex)) hA
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkIndWp4CertSpecs_sigs
        (by t_kernel_rfl)) hW)
    · exact False.elim hBot
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (nvExBotPsi nvExRo) = ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩ ::
        (lkIndSteps (nvExBotPsi nvExRo)).tail := rfl
    have hniT : "lk_decl_kind" ∉ (lkIndSteps (nvExBotPsi nvExRo)).tail.map (·.fn.name) := by
      have hEq : (lkIndSteps (nvExBotPsi nvExRo)).tail.map (·.fn.name) = lkIndOwnNames.tail := by
        change (lkIndSteps _).tail.map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; decide
    rw [hsp] at hI
    change Env.InductiveWp5.envFold
      (Env.InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env nvExBotEnv)) "lk_decl_kind" [i64]
        [i32] lkObjTagSpec) (lkIndSteps _).tail "lk_decl_kind" [i64] [i32] xs m Q1 _ at hI
    rw [Env.InductiveWp5.envFold_notin _ _ "lk_decl_kind" [i64] [i32] hniT] at hI
    dsimp only [Env.InductiveWp5.envBind] at hI; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hI
    rcases hI with ⟨Q2, hSpec, hQ2⟩
    exact ⟨Q2, hSpec, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

private theorem lkIndNestedPre23_unwrap_nparams_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lk_decl_induct_nparams"
      [i64] [i64] xs m Q X) :
    ∃ Q' : Post [i64], lkFieldGetSpec 1 xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lk_decl_induct_nparams" ∉
      ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps _).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_decl_induct_nparams" [i64] [i64] hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · refine ⟨Q1, ?_, hQ1⟩
    rcases hb with hC | hF | hL | hQ | hA | hW | ⟨_, hBot⟩
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkCoreFullCertSpecs_sigs
        (by t_kernel_rfl)) hC)
    · dsimp only [lkStd3CleanFlagsCertEnv] at hF
      exact ofTable_elim_ex
        (nodup_of_sigs_ex lkStd3CleanFlagsCertMod_checkAcyclicTrie lkStd3CleanFlagsCertSpecs_sigs)
        (by dsimp only [lkStd3CleanFlagsCertSpecs]
            exact List.mem_append_left _ mem_envCert_nparams_ex)
        hF
    · exact False.elim (ofTable_notin_ex
        (not_mem_of_sigs_ex lkLocalCtxValidateCertSpecs_sigs (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkQuotBuildCertSpecs_sigs
        (by t_kernel_rfl)) hQ)
    · exact ofTable_elim_ex
        (nodup_of_sigs_ex lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertSpecs_sigs)
        (by dsimp only [lkAddDeclChecksCertSpecs]
            exact List.mem_append_left _ (List.mem_append_left _ mem_envCert_nparams_ex)) hA
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkIndWp4CertSpecs_sigs
        (by t_kernel_rfl)) hW)
    · exact False.elim hBot
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (nvExBotPsi nvExRo) =
        [⟨lk_decl_kind, fun _ => lkObjTagSpec⟩,
         ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩] ++
        (lkIndSteps (nvExBotPsi nvExRo)).drop 2 := rfl
    have hniD2 : "lk_decl_induct_nparams" ∉
        ((lkIndSteps (nvExBotPsi nvExRo)).drop 2).map (·.fn.name) := by
      have hEq : ((lkIndSteps (nvExBotPsi nvExRo)).drop 2).map (·.fn.name) =
          lkIndOwnNames.drop 2 := by
        change ((lkIndSteps _).drop 2).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; decide
    rw [hsp] at hI
    change Env.InductiveWp5.envFold
      (Env.InductiveWp5.envBind
        (Env.InductiveWp5.envBind (lkIndBaseEnv (lkFullBase0Env nvExBotEnv)) "lk_decl_kind" [i64]
          [i32] lkObjTagSpec)
        "lk_decl_induct_nparams" [i64] [i64] (lkFieldGetSpec 1))
      ((lkIndSteps (nvExBotPsi nvExRo)).drop 2) "lk_decl_induct_nparams" [i64] [i64] xs m Q1
      (fun _ _ _ _ => False) at hI
    rw [Env.InductiveWp5.envFold_notin _ _ "lk_decl_induct_nparams" [i64] [i64] hniD2] at hI
    dsimp only [Env.InductiveWp5.envBind] at hI; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hI
    rcases hI with ⟨Q2, hSpec, hQ2⟩
    exact ⟨Q2, hSpec, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

private theorem lkIndNestedPre23_unwrap_precheck_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lean__precheck_decl"
      [i64, i64, i64] [.bool, i32] xs m Q X) :
    ∃ (S1 : Spec [i64, i64] [i32]) (S2 : Spec [i64, i64, i64] [i32])
      (S3 : Spec [i64, i64, i64] [.bool, i32]) (Q' : Post [.bool, i32]),
      lkPrecheckDeclSpec S1 S2 S3 xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hni23 : "lean__precheck_decl" ∉
      ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) := by
    have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) =
        (lkIndNested_fns.take 23).map Fn.name := by
      change ((lkIndNestedAllSteps _).take 23).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h
  rw [Env.InductiveNestedWp2.envFold_notin _ _ "lean__precheck_decl" [i64, i64, i64] [.bool, i32]
    hni23] at h
  rcases h with ⟨Q1, ⟨_, hL1⟩, hQ1⟩
  rcases hL1 with hb | hI
  · rcases hb with hC | hF | hL | hQ | hA | hW | ⟨_, hBot⟩
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkCoreFullCertSpecs_sigs
        (by t_kernel_rfl)) hC)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkStd3CleanFlagsCertSpecs_sigs
        (by t_kernel_rfl)) hF)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkLocalCtxValidateCertSpecs_sigs
        (by t_kernel_rfl)) hL)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkQuotBuildCertSpecs_sigs
        (by t_kernel_rfl)) hQ)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkAddDeclChecksCertSpecs_sigs
        (by t_kernel_rfl)) hA)
    · exact False.elim (ofTable_notin_ex (not_mem_of_sigs_ex lkIndWp4CertSpecs_sigs
        (by t_kernel_rfl)) hW)
    · exact False.elim hBot
  · dsimp only [lkIndFullEnv] at hI
    have hsp : lkIndSteps (nvExBotPsi nvExRo) = (lkIndSteps (nvExBotPsi nvExRo)).take 8 ++
        ⟨Env.Inductive.lean__precheck_decl, fun Γ =>
          lkPrecheckDeclSpec (Env.InductiveWp5.cSpec Γ "lk_expr_check_structural" [i64, i64] [i32])
            (Env.InductiveWp5.cSpec Γ "lk_ind_check_no_nested_aux" [i64, i64, i64] [i32])
            (Env.InductiveWp5.cSpec Γ "lean__check_uniform_ind_occs" [i64, i64, i64]
              [.bool, i32])⟩ ::
        (lkIndSteps (nvExBotPsi nvExRo)).drop 9 := rfl
    have hApp : ∀ (Γ₀ : Env) (pre : List Env.InductiveWp5.EnvStep)
        (s : Env.InductiveWp5.EnvStep) (post : List Env.InductiveWp5.EnvStep),
        Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
          Env.InductiveWp5.envFold
            (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre)
              s.fn.name s.fn.as s.fn.rs (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre))) post := by
      intro Γ₀ pre s post; induction pre generalizing Γ₀ with
      | nil => rfl
      | cons _ _ ih => exact ih _
    have hni9 : "lean__precheck_decl" ∉
        ((lkIndSteps (nvExBotPsi nvExRo)).drop 9).map (·.fn.name) := by
      have hEq : ((lkIndSteps (nvExBotPsi nvExRo)).drop 9).map (·.fn.name) =
          lkIndOwnNames.drop 9 := by
        change ((lkIndSteps _).drop 9).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
        rw [← List.map_map]; rfl
      rw [hEq]; decide
    rw [hsp, hApp, Env.InductiveWp5.envFold_notin _ _ _ _ _ hni9] at hI
    dsimp only [Env.InductiveWp5.envBind] at hI; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hI
    rcases hI with ⟨Q2, hSpec, hQ2⟩
    exact ⟨_, _, _, Q2, hSpec, fun r m' hq => hQ1 r m' (hQ2 r m' hq)⟩

private theorem lkIndNestedPre23_unwrap_nestedStateNew_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lk_nested_state_new"
      [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∃ Q' : Post [i64],
      lkNestedStateNewSpec
        (Env.InductiveNestedWp2.envFold (Env.InductiveNestedWp5.lkIndNestedBaseEnv
          (lkFullLayer1Env nvExBotEnv nvExBotPsi nvExRo))
          ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1))
        xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23 =
      (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1 ++
      ⟨Env.InductiveNested.lk_nested_state_new, lkNestedStateNewSpec⟩ ::
      ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 2 := rfl
  have hni : "lk_nested_state_new" ∉
      (((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 2).map (·.fn.name) := by
    have hEq : (((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 2).map (·.fn.name) =
        ((lkIndNested_fns.take 23).drop 2).map Fn.name := by
      change (((lkIndNestedAllSteps _).take 23).drop 2).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map, List.map_drop, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h; rw [hsp] at h
  exact envFold_extract_at hni h

private theorem lkIndNestedPre23_unwrap_nestedRun_ex {xs m Q X}
    (h : lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo "lean__elim_nested_inductive_fn__run"
      [i64, i64] [.bool, i64, i32] xs m Q X) :
    ∃ (Γ' : Env) (Q' : Post [.bool, i64, i32]),
      lkNestedRunSpec Γ' xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23 =
      (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 11 ++
      ⟨Env.InductiveNested.lean__elim_nested_inductive_fn__run, lkNestedRunSpec⟩ ::
      ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 12 := rfl
  have hni : "lean__elim_nested_inductive_fn__run" ∉
      (((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 12).map (·.fn.name) := by
    have hEq : (((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 12).map (·.fn.name) =
        ((lkIndNested_fns.take 23).drop 12).map Fn.name := by
      change (((lkIndNestedAllSteps _).take 23).drop 12).map
        (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
      rw [← List.map_map, List.map_drop, List.map_take]; rfl
    rw [hEq]; decide
  dsimp only [lkIndNestedPre23] at h; rw [hsp] at h
  obtain ⟨Q', hs, hQ'⟩ := envFold_extract_at hni h
  exact ⟨_, Q', hs, hQ'⟩

private theorem nvCoreEntry_inst {lkenv : LkEnv} {env : Spec.VEnv} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} (npRaw : BitVec 64) :
    let den : LkHeapDen :=
      { denEnv := fun m p _ => p = nvEnvAddr ∧
          (nvCoreMemPred nvDeclHdr2 npRaw m ∨ nvCoreMemPred nvDeclHdr1 npRaw m)
      , denLctx := fun _ _ _ => True, denLps := fun _ _ _ => True, denName := fun _ _ _ => True
      , denExpr := fun _ _ _ => True, denVExpr := fun _ _ _ => True }
    let DenDecl : Mem 64 → BitVec 64 → Prop :=
      fun m d => d = nvDeclAddr ∧
        (nvCoreMemPred nvDeclHdr2 npRaw m ∨ nvCoreMemPred nvDeclHdr1 npRaw m)
    let OwnDecl : BitVec 64 → BitVec 64 → Mem 64 → Prop :=
      fun st d m => st = 0#64 ∧ d = nvDeclAddr ∧ nvCoreMemPred nvDeclHdr2 npRaw m
    let IndStFor : BitVec 64 → Mem 64 → Prop :=
      fun self m => self = 0#64 ∧
        (nvCoreMemPred nvDeclHdr2 npRaw m ∨ nvCoreMemPred nvDeclHdr1 npRaw m)
    SfIndCoreEntryFaithful InBound7 VBudget.empty nvExBotEnv nvExBotPsi nvExRo den DenDecl OwnDecl
      IndStFor env lkenv nvRtAddr 0x2000#64 nvEnvAddr 0x4000#64 lps np tys := by
  intro den DenDecl OwnDecl IndStFor
  refine ⟨?_, ?_⟩
  · intro stWrap decl' m Q hDen hDecl hCp hNew
    rcases hNew with ⟨Q0, hNew0, hQ0⟩
    obtain ⟨Q1, hNewS, hQ1⟩ := lkIndPre41_unwrap_state_new hNew0
    dsimp only [lkIndStateNewSpec, Env.InductiveWp5.cMalloc, Env.InductiveWp5.cCall1,
      Env.InductiveWp5.cCall] at hNewS
    rcases hNewS with ⟨Qm, hMal, hQm⟩
    obtain ⟨Qm1, _, hMalS, hQm1⟩ := lkIndPre13_unwrap_malloc_ex hMal
    have hmMh : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆ fun _ => True) m := by
      rcases hDen.2 with hm2 | hm1
      · have h0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
            (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                    liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
             LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
             cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) npRaw)) m := by
          unfold nvCoreMemPred at hm2; fperm hm2
        obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h0
        exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
      · have h0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
            (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                    liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
             LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr1 ⋆
             cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) npRaw)) m := by
          unfold nvCoreMemPred at hm1; fperm hm1
        obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h0
        exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
    rcases hMalS with ⟨regs, live, R, hmR, hCont⟩
    obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hmMh
    obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hmR
    have hDet := multiHeapInv_det_split
      (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
      (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)
    have hNil : regs = [] := hDet.1.symm
    subst hNil
    have hNew' : lkIndStateNewSpec (lkIndPreK 13 nvExBotEnv nvExBotPsi nvExRo)
        (nvRtAddr, 0x2000#64, nvEnvAddr, decl', 0#64, 0x4000#64, ()) m
        (fun (self, ()) m' => Q (self, ()) m' ∧
          (self ≠ 0#64 → ∃ StInv,
            SfIndRunStagesSound InBound7 VBudget.empty nvExBotEnv nvExBotPsi nvExRo den OwnDecl
              IndStFor StInv env lkenv nvRtAddr 0x2000#64 nvEnvAddr stWrap decl' self lps np tys ∧
            StInv 0 m')) (fun _ _ _ _ => False) := by
      dsimp only [lkIndStateNewSpec, Env.InductiveWp5.cMalloc, Env.InductiveWp5.cCall1,
        Env.InductiveWp5.cCall]
      refine ⟨fun (s, ()) m' => s = 0#64 ∧ Q1 (0#64, ()) m',
        lkIndPre13_has_malloc_ex (nvRtAddr, 288#64, ()) m _ _
          ⟨[], live, R, hmR, fun p m' hres => ?_⟩,
        fun ⟨s, ⟨⟩⟩ m' ⟨hs, hq1⟩ => by
          subst s; rw [ite_eq_left rfl]; exact ⟨hQ0 _ _ (hQ1 _ _ hq1), fun hne => absurd rfl hne⟩⟩
      rcases hres with ⟨rfl, hOom, hm'⟩ | ⟨regs', cap, hGeom, _, _, _, _, _, _, _, _, hm'⟩
      · have h0 := hQm (0#64, ()) m' (hQm1 (0#64, ()) m' (hCont 0#64 m' (Or.inl ⟨rfl, hOom, hm'⟩)))
        rw [ite_eq_left rfl] at h0; exact ⟨rfl, h0⟩
      · obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm'
        obtain ⟨_, _, _, _, ⟨_, _, _, hstLive, _⟩, _⟩ := sep_iff.mp hm1
        have hNil' : regs' = [] := List.eq_nil_of_length_eq_zero hGeom.1
        subst hNil'
        have hEq := congrFun hstLive p
        simp [multiLive, AllocMap.empty, AllocMap.insert] at hEq
    exact ⟨_, lkIndPre41_has_state_new_ex hNew', fun _ _ hx => hx⟩
  · intro stWrap decl' self lkenv' m Q hInd hDen hCp hDest
    rcases hInd with ⟨rfl, _⟩
    dsimp only [lkIndStateDestroySpec] at hDest ⊢
    rw [ite_eq_left rfl] at hDest ⊢
    exact ⟨hDest, hDen, hCp⟩

private theorem nvWrap_inst {lkenv : LkEnv} {tys : List LkInductiveType} (npRaw : BitVec 64) :
    let den : LkHeapDen :=
      { denEnv := fun m p _ => p = nvEnvAddr ∧
          (nvCoreMemPred nvDeclHdr2 npRaw m ∨ nvCoreMemPred nvDeclHdr1 npRaw m)
      , denLctx := fun _ _ _ => True, denLps := fun _ _ _ => True, denName := fun _ _ _ => True
      , denExpr := fun _ _ _ => True, denVExpr := fun _ _ _ => True }
    let DenDecl : Mem 64 → BitVec 64 → Prop :=
      fun m d => d = nvDeclAddr ∧
        (nvCoreMemPred nvDeclHdr2 npRaw m ∨ nvCoreMemPred nvDeclHdr1 npRaw m)
    let NstFor : BitVec 64 → Mem 64 → Prop :=
      fun st m => st = 0#64 ∧
        (nvCoreMemPred nvDeclHdr2 npRaw m ∨ nvCoreMemPred nvDeclHdr1 npRaw m)
    let OwnDecl : BitVec 64 → BitVec 64 → Mem 64 → Prop :=
      fun st d m => st = 0#64 ∧ d = nvDeclAddr ∧ nvCoreMemPred nvDeclHdr2 npRaw m
    LkIndPhase1NestedWrapFaithful (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo) den DenDecl
      NstFor OwnDecl nvRtAddr 0x2000#64 nvEnvAddr nvDeclAddr 0x4000#64 lkenv tys := by
  intro den DenDecl NstFor OwnDecl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `is_scalar_pres`
    intro x m K hDen hDecl ⟨Q0, hc, hQ0⟩
    have hRes := hQ0 _ _ (lkIndNestedPre23_unwrap_isScalar_ex hc)
    refine ⟨fun (r, ()) m' => r = (if isTaggedScalar x then 1#32 else 0#32) ∧ m' = m,
      lkIndNestedPre23_has_core_ex (by decide) (by decide) mem_coreFull_isScalar_ex rfl
        (xs := (x, ())) (m := m) ⟨rfl, rfl⟩,
      fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst r; subst m'; exact ⟨hRes, hDen, hDecl⟩⟩
  · -- `decl_kind_pres`
    intro m K hDen hDecl ⟨Q0, hc, hQ0⟩
    obtain ⟨Q1, hTag, hQ1⟩ := lkIndNestedPre23_unwrap_declKind_ex hc
    refine ⟨fun (r, ()) m' => Q1 (r, ()) m' ∧ m' = m,
      lkIndNestedPre23_has_declKind_ex (nvDeclAddr, ()) m _ _ ?_,
      fun ⟨r, ⟨⟩⟩ m' ⟨hq1, hm'⟩ => by subst m'; exact ⟨hQ0 _ _ (hQ1 _ _ hq1), hDen, hDecl⟩⟩
    dsimp only [lkObjTagSpec] at hTag ⊢
    rw [ite_eq_right (by decide)] at hTag ⊢
    rcases hTag with ⟨hdr, R, hmH, hq1⟩; exact ⟨hdr, R, hmH, hq1, rfl⟩
  · -- `decl_nparams_pres`
    intro m K hDen hDecl ⟨Q0, hc, hQ0⟩
    obtain ⟨Q1, hFg, hQ1⟩ := lkIndNestedPre23_unwrap_nparams_ex hc
    refine ⟨fun (r, ()) m' => Q1 (r, ()) m' ∧ m' = m,
      lkIndNestedPre23_has_nparams_ex (nvDeclAddr, ()) m _ _ ?_,
      fun ⟨r, ⟨⟩⟩ m' ⟨hq1, hm'⟩ => by subst m'; exact ⟨hQ0 _ _ (hQ1 _ _ hq1), hDen, hDecl⟩⟩
    dsimp only [lkFieldGetSpec] at hFg ⊢
    rcases hFg with ⟨v, R, hmV, hq1⟩; exact ⟨v, R, hmV, hq1, rfl⟩
  · -- `precheck_pres`: `nvDeclAddr + 24#64 = 0x10658 ∉ m`!
    intro m K hDen hDecl ⟨Q0, hc, _⟩
    obtain ⟨S1, S2, S3, Q1, hPre, _⟩ := lkIndNestedPre23_unwrap_precheck_ex hc
    dsimp only [lkPrecheckDeclSpec, Env.QuotProofs.lkCps, lkObjTagSpec] at hPre
    rw [ite_eq_right (by decide)] at hPre
    rcases hPre with ⟨hdr, Rh, hmH, h1⟩
    have hTag6 : hdr.tag = 6#8 := by
      rcases hDen.2 with hm2 | hm1
      · have hEq := upHdrAt_det ⟨Rh, hmH⟩ ⟨_, by unfold nvCoreMemPred at hm2; fperm hm2⟩
        rw [hEq]; rfl
      · have hEq := upHdrAt_det ⟨Rh, hmH⟩ ⟨_, by unfold nvCoreMemPred at hm1; fperm hm1⟩
        rw [hEq]; rfl
    have hDk6 : ¬(hdr.tag.setWidth 32 ≠ 6#32) := by rw [hTag6]; decide
    rw [ite_eq_right hDk6] at h1
    dsimp only [lkFieldGetSpec] at h1
    rcases h1 with ⟨ts, Rts, hmTs, _⟩
    have hIn : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 2) ∈ m := mem_of_cell64 hmTs
    have hR : 0x10000 ≤ (nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 2)).toNat ∧
        (nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 2)).toNat < 0x10658 := by
      rcases hDen.2 with hm2 | hm1
      · exact nvCoreMemPred_mem_range hm2 _ hIn
      · exact nvCoreMemPred_mem_range hm1 _ hIn
    exact False.elim (by simp [nvDeclAddr] at hR)
  · -- `state_new_pres`: `lk_nested_state_new` ALWAYS returns `st = 0#64` on `nvCoreMemPred`!
    intro m K hDen hDecl ⟨Q0, hc, hQ0⟩
    obtain ⟨Q1, hSn, hQ1⟩ := lkIndNestedPre23_unwrap_nestedStateNew_ex hc
    let Γ1 := Env.InductiveNestedWp2.envFold (Env.InductiveNestedWp5.lkIndNestedBaseEnv
      (lkFullLayer1Env nvExBotEnv nvExBotPsi nvExRo))
      ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1)
    have h1To23 : ∀ {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {mx : Mem 64} {Qx : Post bs},
        nm ∉ (lkIndNested_fns.take 23).map Fn.name →
        (Γ1 nm as bs xs mx Qx (fun _ _ _ _ => False) ↔
          lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo nm as bs xs mx Qx
            (fun _ _ _ _ => False)) := by
      intro nm as bs xs mx Qx hni23
      have hni1 : nm ∉ ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1).map (·.fn.name) := by
        intro hm
        have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1).map (·.fn.name) =
            (lkIndNested_fns.take 1).map Fn.name := by
          change ((lkIndNestedAllSteps _).take 1).map
            (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq] at hm
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
        have hSub : f ∈ lkIndNested_fns.take 23 := by
          have h1 : lkIndNested_fns.take 23 = lkIndNested_fns.take 1 ++
              (lkIndNested_fns.take 23).drop 1 := rfl
          rw [h1]; exact List.mem_append_left _ hf
        exact hni23 (List.mem_map_of_mem hSub)
      have hni23' : nm ∉ ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) := by
        have hEq : ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).map (·.fn.name) =
            (lkIndNested_fns.take 23).map Fn.name := by
          change ((lkIndNestedAllSteps _).take 23).map
            (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; exact hni23
      dsimp only [Γ1, lkIndNestedPre23]
      rw [Env.InductiveNestedWp2.envFold_notin _ _ nm as bs hni1,
        Env.InductiveNestedWp2.envFold_notin _ _ nm as bs hni23']
    have hSn' : lkNestedStateNewSpec Γ1 (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ())
        m (fun (st, ()) m' => Q1 (st, ()) m' ∧
          (st ≠ 0#64 → den.denEnv m' nvEnvAddr lkenv ∧ NstFor st m'))
        (fun _ _ _ _ => False) := by
      dsimp only [lkNestedStateNewSpec, Env.InductiveNestedWp2.cCall1,
        Env.InductiveNestedWp2.cCall, Env.InductiveNestedWp2.cMalloc] at hSn ⊢
      rcases hSn with ⟨Qa, hNp1, hQa⟩
      obtain ⟨Qa1, hFg, hQa1⟩ := lkIndNestedPre23_unwrap_nparams_ex
        ((h1To23 (by decide)).mp hNp1)
      dsimp only [lkFieldGetSpec] at hFg
      rcases hFg with ⟨npV, Rnp, hmNp, hqa1⟩
      have hNpEq : npV = npRaw := by
        have h16 : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 1) = nvDeclAddr + 16#64 := rfl
        rw [h16] at hmNp
        rcases hDen.2 with hm2 | hm1
        · exact sfCell64_agree hmNp (by unfold nvCoreMemPred at hm2; fperm hm2)
        · exact sfCell64_agree hmNp (by unfold nvCoreMemPred at hm1; fperm hm1)
      subst npV
      have hScCall := hQa (npRaw, ()) m (hQa1 _ _ hqa1)
      rcases hScCall with ⟨Qb, hSc1, hQb⟩
      have hScRes := hQb _ _ (lkIndNestedPre23_unwrap_isScalar_ex ((h1To23 (by decide)).mp hSc1))
      refine ⟨fun (v, ()) m' => v = npRaw ∧ m' = m,
        (h1To23 (by decide)).mpr (lkIndNestedPre23_has_nparams_ex (nvDeclAddr, ()) m _ _
          ⟨npRaw, Rnp, hmNp, rfl, rfl⟩),
        fun ⟨v, ⟨⟩⟩ m' ⟨hv, hm'⟩ => ?_⟩
      subst v; subst m'
      refine ⟨fun (s, ()) m' => s = (if isTaggedScalar npRaw then 1#32 else 0#32) ∧ m' = m,
        (h1To23 (by decide)).mpr (lkIndNestedPre23_has_core_ex (by decide) (by decide)
          mem_coreFull_isScalar_ex rfl (xs := (npRaw, ())) (m := m) ⟨rfl, rfl⟩),
        fun ⟨s, ⟨⟩⟩ m' ⟨hs, hm'⟩ => ?_⟩
      subst s; subst m'
      dsimp only at hScRes ⊢
      by_cases hSc : (if isTaggedScalar npRaw = true then (1#32 : BitVec 32) else 0#32) = 0#32
      · rw [ite_eq_left hSc] at hScRes ⊢
        exact ⟨hScRes, fun hne => absurd rfl hne⟩
      · rw [ite_eq_right hSc] at hScRes ⊢
        rcases hScRes with ⟨Qm, hMal1, hQm⟩
        obtain ⟨Qm1, ⟨regs, live, R, hmR, hCont⟩, hQm1⟩ :=
          lkIndNestedPre23_unwrap_malloc_ex ((h1To23 (by decide)).mp hMal1)
        have hmMh : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆ fun _ => True) m := by
          rcases hDen.2 with hm2 | hm1
          · have h0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
                (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                        liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
                 LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
                 cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) npRaw)) m := by
              unfold nvCoreMemPred at hm2; fperm hm2
            obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h0
            exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
          · have h0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
                (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                        liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
                 LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr1 ⋆
                 cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) npRaw)) m := by
              unfold nvCoreMemPred at hm1; fperm hm1
            obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h0
            exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
        obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hmMh
        obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hmR
        have hDet := multiHeapInv_det_split
          (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
          (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)
        have hNil : regs = [] := hDet.1.symm
        subst hNil
        refine ⟨fun (st, ()) m' => st = 0#64 ∧ Q1 (0#64, ()) m',
          (h1To23 (by decide)).mpr (lkIndNestedPre23_has_core_ex (by decide) (by decide)
            mem_coreFull_malloc_ex rfl (xs := (nvRtAddr, 320#64, ())) (m := m)
            ⟨[], live, R, hmR, fun p m' hres => ?_⟩),
          fun ⟨st, ⟨⟩⟩ m' ⟨hst, hq1⟩ => by
            subst st; rw [ite_eq_left rfl]; exact ⟨hq1, fun hne => absurd rfl hne⟩⟩
        rcases hres with ⟨rfl, hOom, hm'⟩ | ⟨regs', cap, hGeom, _, _, _, _, _, _, _, _, hm'⟩
        · have h0 := hQm (0#64, ()) m' (hQm1 _ _ (hCont 0#64 m' (Or.inl ⟨rfl, hOom, hm'⟩)))
          rw [ite_eq_left rfl] at h0; exact ⟨rfl, h0⟩
        · obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm'
          obtain ⟨_, _, _, _, ⟨_, _, _, hstLive, _⟩, _⟩ := sep_iff.mp hm1
          have hNil' : regs' = [] := List.eq_nil_of_length_eq_zero hGeom.1
          subst hNil'
          have hEq := congrFun hstLive p
          simp [multiLive, AllocMap.empty, AllocMap.insert] at hEq
    have hsp1 : (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23 =
        (lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 1 ++
        ⟨Env.InductiveNested.lk_nested_state_new, lkNestedStateNewSpec⟩ ::
        ((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 2 := rfl
    have hni1 : "lk_nested_state_new" ∉
        (((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 2).map (·.fn.name) := by
      have hEq : (((lkIndNestedAllSteps (nvExBotPsi nvExRo)).take 23).drop 2).map (·.fn.name) =
          ((lkIndNested_fns.take 23).drop 2).map Fn.name := by
        change (((lkIndNestedAllSteps _).take 23).drop 2).map
          (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
        rw [← List.map_map, List.map_drop, List.map_take]; rfl
      rw [hEq]; decide
    refine ⟨fun (st, ()) m' => Q1 (st, ()) m' ∧
        (st ≠ 0#64 → den.denEnv m' nvEnvAddr lkenv ∧ NstFor st m'),
      ?_, fun ⟨st, ⟨⟩⟩ m' ⟨hq1, hst⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), hst⟩⟩
    dsimp only [lkIndNestedPre23]; rw [hsp1]
    exact envFold_bind_at hni1 hSn'
  · -- `elim_run_phase1`: `NstFor st m` pins `st = 0#64`; `0#64 + 208#64 = 0xD0 ∉ m`!
    intro st m K hDen hNst _ ⟨Q0, hc, _⟩
    rcases hNst with ⟨rfl, hm⟩
    obtain ⟨_, _, hRun, _⟩ := lkIndNestedPre23_unwrap_nestedRun_ex hc
    dsimp only [lkNestedRunSpec, Env.InductiveNestedWp2.mRd64] at hRun
    rcases hRun with ⟨_, _, hm0, _⟩
    have hIn : (0#64 : BitVec 64) + 208#64 ∈ m := mem_of_cell64 hm0
    have hR : 0x10000 ≤ ((0#64 : BitVec 64) + 208#64).toNat ∧
        ((0#64 : BitVec 64) + 208#64).toNat < 0x10658 := by
      rcases hm with hm2 | hm1
      · exact nvCoreMemPred_mem_range hm2 _ hIn
      · exact nvCoreMemPred_mem_range hm1 _ hIn
    exact False.elim ((by decide : ¬(0x10000 ≤ ((0#64 : BitVec 64) + 208#64).toNat ∧
        ((0#64 : BitVec 64) + 208#64).toNat < 0x10658)) hR)
  · -- `dec_pres`: `OwnDecl` pins `st = 0#64`, `decl' = nvDeclAddr`, `nvCoreMemPred hdr2`!
    intro lkenv' st decl' m K hDen hOwn ⟨Q0, hc, hQ0⟩
    rcases hOwn with ⟨rfl, rfl, hm2⟩
    obtain ⟨Q1, hDec, hQ1⟩ := lkIndNestedPre23_unwrap_dec_ex hc
    refine ⟨fun (r, ()) m' => Q1 (r, ()) m' ∧
        (nvCoreMemPred nvDeclHdr2 npRaw m' ∨ nvCoreMemPred nvDeclHdr1 npRaw m'),
      lkIndNestedPre23_has_core_ex (by decide) (by decide) mem_coreFull_dec_ex rfl
        (xs := (nvRtAddr, nvDeclAddr, ())) (m := m) ?_,
      fun ⟨r, ⟨⟩⟩ m' ⟨hq1, hm'⟩ => ⟨hQ0 _ _ (hQ1 _ _ hq1), ⟨rfl, hm'⟩, ⟨rfl, hm'⟩⟩⟩
    rcases hDec with hFull | hNf
    · -- `lkDecFullSpec`: `H_heap` is empty (since `MultiHeapInv []`), so only `H_persist` branch!
      have hNoHeap : ∀ {Hh : LkHeapMap} {Hp : LkPersistMap} {F : Mem 64 → Prop} {eo : LkHeapObj},
          (LkTwoZoneInv nvRtAddr Hh Hp ⋆ F) m → Hh nvDeclAddr = some eo → False := by
        intro Hh Hp F eo h2z hSome
        have hM1 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆ fun _ => True) m := by
          have h0 : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
              (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                      liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
               LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
               cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) npRaw)) m := by
            unfold nvCoreMemPred at hm2; fperm hm2
          obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h0
          exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
        obtain ⟨_, hCore⟩ := sep_pure_l.mp h2z
        have hHz : (LkHeapZoneInv nvRtAddr Hh ⋆ (LkPersistMem Hp ⋆ F)) m := by fperm hCore
        obtain ⟨mH1, mH2, huH, hdH, hHz1, _⟩ := sep_iff.mp hHz
        obtain ⟨regsH, liveH, rmH, addrsH, dsRestH, dsCapH, _, _, _, hDomH, _, _, _, _, _, _,
          hLiveH, hMemH⟩ := hHz1
        have hM2 : (MultiHeapInv nvRtAddr regsH liveH ⋆ fun _ => True) m := by
          have hStep : ((MultiHeapInv nvRtAddr regsH liveH ⋆ lkRtMetaMem nvRtAddr rmH ⋆
              lkDelStackMem rmH [] dsRestH dsCapH ⋆ lkHeapObjsMem Hh addrsH ⋆
              lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mH2) m :=
            sep_iff.mpr ⟨mH1, mH2, huH, hdH, hMemH.2, rfl⟩
          have hStep2 : (MultiHeapInv nvRtAddr regsH liveH ⋆
              (lkRtMetaMem nvRtAddr rmH ⋆ lkDelStackMem rmH [] dsRestH dsCapH ⋆
               lkHeapObjsMem Hh addrsH ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mH2)) m := by
            fperm hStep
          obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hStep2
          exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, trivial⟩
        obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hM1
        obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hM2
        have hDet := multiHeapInv_det_split
          (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
          (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)
        have hLiveSome : liveH nvDeclAddr = some eo.cap :=
          (hLiveH nvDeclAddr eo (Or.inl hSome)).2.2.2.2.1
        rw [← hDet.2.1] at hLiveSome; cases hLiveSome
      refine Or.inl ?_
      rcases hFull with hDecS | hUnc
      · refine Or.inl ?_
        rcases hDecS with ⟨Hh, Hp, F, h2z, hBr⟩
        refine ⟨Hh, Hp, F, h2z, ?_⟩
        rcases hBr with ⟨po, hpo, hq1⟩ | ⟨hKind, hCont⟩ | ⟨eo, _, _, hSome, _⟩
        · exact Or.inl ⟨po, hpo, hq1, Or.inl hm2⟩
        · rcases hKind with h0 | hsc | ⟨eo, hSome, _⟩
          · exact False.elim (absurd h0 (by decide))
          · exact False.elim (absurd hsc (by decide))
          · exact False.elim (hNoHeap h2z hSome)
        · exact False.elim (hNoHeap h2z hSome)
      · refine Or.inr ?_
        rcases hUnc with ⟨Hh, Hp, F, h2z, hBr⟩
        refine ⟨Hh, Hp, F, h2z, ?_⟩
        rcases hBr with ⟨po, hpo, hq1⟩ | ⟨hKind, _⟩ | ⟨eo, _, _, hSome, _⟩
        · exact Or.inl ⟨po, hpo, hq1, Or.inl hm2⟩
        · rcases hKind with h0 | hsc | ⟨eo, hSome, _⟩
          · exact False.elim (absurd h0 (by decide))
          · exact False.elim (absurd hsc (by decide))
          · exact False.elim (hNoHeap h2z hSome)
        · exact False.elim (hNoHeap h2z hSome)
    · -- `lkDecNonFreeSpec`: genuinely decrements `nvDeclHdr2 → nvDeclHdr1` in-place!
      refine Or.inr ?_
      dsimp only [lkDecNonFreeSpec] at hNf ⊢
      rw [ite_eq_right (by decide)] at hNf ⊢
      rcases hNf with ⟨hdr, Rh, hNotLast, hmH, hCont⟩
      have hHdrEq : hdr = nvDeclHdr2 :=
        upHdrAt_det ⟨Rh, hmH⟩ ⟨_, by unfold nvCoreMemPred at hm2; fperm hm2⟩
      subst hHdrEq
      have hm2' : (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
          (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
           lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                  liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
           cell64 (nvDeclAddr + 8#64) 0#64 ⋆
           cell64 (nvDeclAddr + 16#64) npRaw)) m := by unfold nvCoreMemPred at hm2; fperm hm2
      obtain ⟨m1, mR, hu1, hd1, hH1, hR1⟩ := sep_iff.mp hmH
      obtain ⟨m1', mR2, hu2, hd2, hH2, hR2⟩ := sep_iff.mp hm2'
      have hm1Eq : m1 = m1' := hH1.symm.trans hH2
      subst hm1Eq
      have hmREq : mR = mR2 := by
        apply Std.ExtHashMap.ext_getElem?; intro k
        by_cases hk : k ∈ m1
        · have hn1 : k ∉ mR := fun h => by
            have hi : k ∈ m1.inter mR := Std.ExtHashMap.mem_inter_iff.mpr ⟨hk, h⟩
            rw [hd1] at hi; exact Std.ExtHashMap.not_mem_empty hi
          have hn2 : k ∉ mR2 := fun h => by
            have hi : k ∈ m1.inter mR2 := Std.ExtHashMap.mem_inter_iff.mpr ⟨hk, h⟩
            rw [hd2] at hi; exact Std.ExtHashMap.not_mem_empty hi
          rw [Std.ExtHashMap.getElem?_eq_none hn1, Std.ExtHashMap.getElem?_eq_none hn2]
        · have huEq : m1.union mR = m1.union mR2 := hu1.trans hu2.symm
          have hg := congrArg (fun mp : Mem 64 => mp[k]?) huEq
          simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
            Std.ExtHashMap.getElem?_eq_none hk, Option.or_none] at hg
          exact hg
      subst hmREq
      refine ⟨nvDeclHdr2, Eq mR, hNotLast, sep_iff.mpr ⟨m1, mR, hu1, hd1, hH1, rfl⟩,
        fun m' hm' => ?_⟩
      obtain ⟨mh', mr', hu', hd', hHh', hEqr⟩ := sep_iff.mp hm'
      have hMr : mr' = mR := hEqr.symm
      subst hMr
      refine ⟨hCont m' (sep_iff.mpr ⟨mh', mr', hu', hd', hHh', hR1⟩), Or.inr ?_⟩
      have hCore1 : (LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr1 ⋆
          (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
           lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                  liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
           cell64 (nvDeclAddr + 8#64) 0#64 ⋆
           cell64 (nvDeclAddr + 16#64) npRaw)) m' :=
        sep_iff.mpr ⟨mh', mr', hu', hd', hHh', hR2⟩
      unfold nvCoreMemPred; fperm hCore1
  · -- `state_destroy_pres`: `NstFor st m` pins `st = 0#64`, so `lkNestedStateDestroySpec` is no-op!
    intro lkenv' st m K hDen hNst ⟨Q0, hc, hQ0⟩
    rcases hNst with ⟨rfl, _⟩
    obtain ⟨Q1, hDest, hQ1⟩ := lkIndNestedPre23_unwrap_nestedDestroy_ex hc
    dsimp only [lkNestedStateDestroySpec] at hDest
    rw [ite_eq_left rfl] at hDest
    refine ⟨fun () m' => Q1 () m' ∧ m' = m,
      lkIndNestedPre23_has_nestedDestroy_ex (0#64, 0#32, ()) m _ _
        (by dsimp only [lkNestedStateDestroySpec]; rw [ite_eq_left rfl]; exact ⟨hDest, rfl⟩),
      fun () m' ⟨hq1, hm'⟩ => by subst m'; exact ⟨hQ0 () m (hQ1 () m hq1), hDen⟩⟩

/-! ## 3. Public Headline Phase-1 Concrete Executions (`Run` / `Core` / `PostGuards` / `CastB7`) -/

public section

/-- **Genuine Mapped `Mem 64` Execution 5 (`nvExec_addIndRun_phase1_sound`)**:
directly executes `sfInd_addIndRun_phase1_sound` on real mapped `nvMemRun` (`*(self + 176) = 0`)
inside `lkIndPreK 40 nvExBotEnv nvExBotPsi nvExRo` with a concrete non-vacuous
`SfIndRunStagesSound` (every `StInv k` and `IndStateFor` inhabited!), returning `(false, 2#32)`. -/
theorem nvExec_addIndRun_phase1_sound
    {lkFalseType : LkInductiveType} {lkEnv1 : LkEnv}
    (hStep1 : LkIndPhase1RunFacts InBound7 VBudget.empty {} lkEnv1 Spec.VEnv.empty
      [] 0 [lkFalseType] vFalseDecl (fun _ => True) ∧
      LkInductHookSafe {} Spec.VEnv.empty [] 0 [lkFalseType] ∧
      (∀ vdC ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
        vdC.allDeclaredNames = vFalseDecl.allDeclaredNames → vFalseDecl = vdC)) :
    lkAddIndRunSpec (lkIndPreK 40 nvExBotEnv nvExBotPsi nvExRo) (nvRtAddr, 0x5000#64, ()) nvMemRun
      (fun (ok, err, ()) m' =>
        (ok = false ∧ err = 2#32 ∧ m' = nvMemRun) ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let den : LkHeapDen :=
    { denEnv := fun m p le => p = 0x3000#64 ∧ le = lkEnv1 ∧ m = nvMemRunDone
    , denLctx := fun _ _ _ => True, denLps := fun _ _ _ => True, denName := fun _ _ _ => True
    , denExpr := fun _ _ _ => True, denVExpr := fun _ _ _ => True }
  let CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun _ _ m => m = nvMemRunDone
  let IndStFor : BitVec 64 → Mem 64 → Prop :=
    fun s m => s = 0x5000#64 ∧ (m = nvMemRun ∨ m = nvMemRunDone)
  let StInv : Fin 14 → Mem 64 → Prop := fun i m => if i = 0 then m = nvMemRun else m = nvMemRunDone
  have hRunSep : (cell64 (0x5000#64 + 8#64) 0x2000#64 ⋆ cell64 (0x5000#64 + 16#64) 0x3000#64 ⋆
      cell64 (0x5000#64 + 176#64) 0#64) nvMemRun := by
    have h1 := array64_2_at 0x5008#64 0x2000#64 0x3000#64
    have h2 := cell64_at 0x50B0#64 0#64
    have hD : ∀ a, a ∈ ((bytes64 [0x2000#64, 0x3000#64]).At 0x5008#64) →
        a ∉ ((bytes64 [0#64]).At 0x50B0#64) := by
      intro a ha1 ha2
      obtain ⟨i1, hi1, he1⟩ := (mem_At_iff _ _ _).mp ha1
      obtain ⟨i2, hi2, he2⟩ := (mem_At_iff _ _ _).mp ha2
      simp only [bytes64_length, List.length_cons, List.length_nil] at hi1 hi2
      have hNat := congrArg BitVec.toNat (he1.symm.trans he2)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat; omega
    have hU := sep_iff.mpr ⟨_, _, Std.ExtHashMap.union_eq, inter_empty_of_disj hD, h1, h2⟩
    have e8 : (0x5000#64 : BitVec 64) + 8#64 = 0x5008#64 := rfl
    have e16 : (0x5000#64 : BitVec 64) + 16#64 = 0x5008#64 + 8#64 := rfl
    have e176 : (0x5000#64 : BitVec 64) + 176#64 = 0x50B0#64 := rfl
    unfold nvMemRun; rw [e8, e16, e176]; fperm hU
  have hStages : SfIndRunStagesSound InBound7 VBudget.empty nvExBotEnv nvExBotPsi nvExRo den
      CorePres IndStFor StInv Spec.VEnv.empty {} nvRtAddr 0x2000#64 0x3000#64 0#64 0#64 0x5000#64
      [] 0 [lkFalseType] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m lpsP Q hS ⟨R, hm⟩ _; dsimp only [StInv] at hS; rw [ite_eq_left rfl] at hS
      subst hS; exact False.elim (nvMemRun_no_0x5048 hm)
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, _, hm, _⟩, _⟩ := lkIndPre40_unwrap_run_methods.1 hC
      exact False.elim (nvMemRunDone_no_cell64 (by decide) hm)
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, _, _, _, _, _, rows, _, _, hCh⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.1 hC
      cases rows with
      | nil =>
        obtain ⟨⟨_, hm⟩, _⟩ := hCh
        exact False.elim (nvMemRunDone_no_cell64 (a := 0x5000#64 + 176#64) (by decide) hm)
      | cons _ _ =>
        obtain ⟨⟨_, hm⟩, _⟩ := hCh
        exact False.elim (nvMemRunDone_no_cell64 (a := 0x5000#64 + 168#64) (by decide)
          (by fperm hm))
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, hm, _⟩, _⟩ := lkIndPre40_unwrap_init_k_target hC
      exact False.elim (nvMemRunDone_no_cell64 (a := 0x5000#64) (by decide) (by fperm hm))
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, _, _, _, _, hm, _⟩, _⟩ := lkIndPre40_unwrap_check_large_elim hC
      exact False.elim (nvMemRunDone_no_cell32 (a := 0x5000#64 + 268#64) (by decide) (by fperm hm))
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, _, _, hm, _⟩, _⟩ := lkIndPre40_unwrap_init_elim_level hC
      exact False.elim (nvMemRunDone_no_cell32 (a := 0x5000#64 + 268#64) (by decide) (by fperm hm))
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, hObj, _⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.2.1 hC
      obtain ⟨_, _, ⟨_, _, _, hm, _⟩, _⟩ := lkIndPreK_unwrap_objvec_new hObj
      exact False.elim (nvMemRunDone_no_mheap (by decide) hm)
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, hRec, _⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.2.2.1 hC
      obtain ⟨_, ⟨_, _, its, _, _, hLoop⟩, _⟩ := lkIndPre30_unwrap_is_rec hRec
      cases its with
      | nil =>
        obtain ⟨⟨_, hm⟩, _⟩ := hLoop
        exact False.elim (nvMemRunDone_no_cell64 (a := 0x5000#64 + 168#64) (by decide)
          (by fperm hm))
      | cons _ _ =>
        obtain ⟨⟨_, hm⟩, _⟩ := hLoop
        exact False.elim (nvMemRunDone_no_cell64 (a := 0x5000#64 + 168#64) (by decide)
          (by fperm hm))
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨n, hLoop⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.2.2.2.1 hC
      cases n with
      | zero =>
        obtain ⟨_, _, hm, _⟩ := hLoop
        exact False.elim (nvMemRunDone_no_cell64 (by decide) hm)
      | succ _ =>
        obtain ⟨_, _, hm, _⟩ := hLoop
        exact False.elim (nvMemRunDone_no_cell64 (by decide) hm)
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, _, hm, _⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.2.2.2.2.1 hC
      exact False.elim (nvMemRunDone_no_cell64 (by decide) hm)
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, hObj, _⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.2.2.2.2.2.1 hC
      obtain ⟨_, _, ⟨_, _, _, hm, _⟩, _⟩ := lkIndPreK_unwrap_objvec_new hObj
      exact False.elim (nvMemRunDone_no_mheap (by decide) hm)
    · intro m Q hS hc; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      rcases hc with ⟨_, hC, _⟩
      obtain ⟨_, ⟨_, hObj, _⟩, _⟩ := lkIndPre40_unwrap_run_methods.2.2.2.2.2.2.2 hC
      obtain ⟨_, _, ⟨_, _, _, hm, _⟩, _⟩ := lkIndPreK_unwrap_objvec_new hObj
      exact False.elim (nvMemRunDone_no_mheap (by decide) hm)
    · intro m _ _ _ _ _ hS ⟨_, hm⟩ _ _ _ _
      dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      exact False.elim (nvMemRunDone_no_cell64 (by decide) hm)
    · intro m hS; dsimp only [StInv] at hS; rw [ite_eq_left rfl] at hS; subst hS
      refine ⟨fun p R hm => ?_, fun e R hm => ?_⟩
      · exact sfCell64_agree hm (by fperm hRunSep)
      · exact sfCell64_agree hm (by fperm hRunSep)
    · intro m hS; dsimp only [StInv] at hS; rw [ite_eq_right (by decide)] at hS; subst hS
      exact ⟨⟨rfl, Or.inr rfl⟩, lkEnv1, vFalseDecl, fun _ => True,
        ⟨rfl, rfl, rfl⟩, rfl, hStep1.1, hStep1.2.2⟩
  have hPre : lkAddIndRunSpec (lkIndPreK 40 nvExBotEnv nvExBotPsi nvExRo)
      (nvRtAddr, 0x5000#64, ()) nvMemRun
      (fun (ok, err, ()) m' => ok = false ∧ err = 2#32 ∧ m' = nvMemRun)
      (fun _ _ _ _ => False) := by
    dsimp only [lkAddIndRunSpec, Env.InductiveWp6.mRd64]
    refine ⟨0#64, _, by fperm hRunSep, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl⟩
  have hRes := sfInd_addIndRun_phase1_sound hStep1.2.1 hStages
    (by dsimp only [StInv]; rw [ite_eq_left rfl]) hPre
  dsimp only [lkAddIndRunSpec, Env.InductiveWp6.mRd64] at hRes ⊢
  rcases hRes with ⟨sz, Rsz, hmSz, h0⟩
  have hSz0 : sz = 0#64 := sfCell64_agree hmSz (by fperm hRunSep)
  subst hSz0
  refine ⟨0#64, Rsz, hmSz, ?_⟩
  rw [ite_eq_left rfl] at h0 ⊢
  exact ⟨h0.1, h0.2.1, fun h => by
    obtain ⟨_, lkenv', vd, okInd, _, _, hAdd, hDom, hWfb, hSh⟩ := h0.2.2 h
    exact ⟨lkenv', vd, okInd, hAdd, hDom, hWfb, hSh⟩⟩

/-- **Genuine Mapped `Mem 64` Execution 6 (`nvExec_addInductiveCore_phase1_sound`)**:
directly executes `sfInd_addInductiveCore_phase1_sound` on real mapped `1,624`-B `nvMemCore`
(`MultiHeapInv []` + `decl'` with `tag = 6#8`, `rc = 2#32`, scalar `nparams = 1#64`, ALL pointers
non-null!), passing all 4 structural guards and hitting real compiled `lk_ind_state_new` OOM
(`(false, 1#32)`). -/
theorem nvExec_addInductiveCore_phase1_sound
    {lkFalseType : LkInductiveType}
    (hHook : LkInductHookSafe {} Spec.VEnv.empty [] 0 [lkFalseType]) :
    Env.InductiveNestedWp2.cCall (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
      "lean__add_inductive_core" [i64, i64, i64, i64, i64, i64] [.bool, i32]
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0#64, 0x4000#64, ())
      (fun (okC, errC, ()) m' =>
        (okC = false ∧ errC = 1#32 ∧ nvCoreMemPred nvDeclHdr2 1#64 m') ∧
        (okC = false → errC ≠ 0#32) ∧
        (okC = true →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd)))
      nvMemCore := by
  have hEntry := nvCoreEntry_inst (lkenv := {}) (env := Spec.VEnv.empty) (lps := []) (np := 0)
    (tys := [lkFalseType]) 1#64
  have hCore := sfInd_addInductiveCore_phase1_sound hEntry
  have hm0 : nvCoreMemPred nvDeclHdr2 1#64 nvMemCore := nvMemCore_sep nvDeclHdr2 1#64
  have hPre : Env.InductiveNestedWp2.cCall (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
      "lean__add_inductive_core" [i64, i64, i64, i64, i64, i64] [.bool, i32]
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0#64, 0x4000#64, ())
      (fun (okC, errC, ()) m' => okC = false ∧ errC = 1#32 ∧ nvCoreMemPred nvDeclHdr2 1#64 m')
      nvMemCore := by
    refine ⟨_, lkIndNestedPre23_enter_add_inductive_core ?_, fun _ _ hx => hx⟩
    dsimp only [lkAddInductiveCoreSpec, Env.QuotProofs.lkCps]
    rw [ite_eq_right (by decide : ¬(nvEnvAddr = 0#64 ∨ 0x4000#64 = 0#64 ∨ nvDeclAddr = 0#64))]
    dsimp only [lkIsScalarSpec]
    have hNs : isTaggedScalar nvDeclAddr = false := by decide
    rw [hNs]; simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    dsimp only [lkObjTagSpec]; rw [hNs]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨nvDeclHdr2, _, by unfold nvCoreMemPred at hm0; fperm hm0, ?_⟩
    rw [ite_eq_right (by decide : ¬(nvDeclHdr2.tag.setWidth 32 ≠ 6#32))]
    dsimp only [lkFieldGetSpec]
    have h16 : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 1) = nvDeclAddr + 16#64 := rfl
    rw [h16]
    refine ⟨1#64, _, by unfold nvCoreMemPred at hm0; fperm hm0, ?_⟩
    dsimp only [Env.QuotProofs.lkCps, lkIsScalarSpec]
    rw [ite_eq_right (by decide : ¬((if isTaggedScalar 1#64 = true then 1#32 else 0#32) = 0#32))]
    refine ⟨fun (s, ()) m' => s = 0#64 ∧ nvCoreMemPred nvDeclHdr2 1#64 m',
      lkIndPre41_has_state_new_ex ?_,
      fun ⟨s, ⟨⟩⟩ m' ⟨hs, hm'⟩ => by subst s; rw [ite_eq_left rfl]; exact ⟨trivial, trivial, hm'⟩⟩
    dsimp only [lkIndStateNewSpec, Env.InductiveWp5.cMalloc, Env.InductiveWp5.cCall1,
      Env.InductiveWp5.cCall]
    have hm0' : (MultiHeapInv nvRtAddr [] AllocMap.empty ⋆
        (lkRtMetaMem nvRtAddr { delStack := 0#64, delLen := 0, delCap := 0,
                                liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆
         LeanObjHdr.bytesRep.atPtr nvDeclAddr nvDeclHdr2 ⋆
         cell64 (nvDeclAddr + 8#64) 0#64 ⋆ cell64 (nvDeclAddr + 16#64) 1#64)) nvMemCore := by
      unfold nvCoreMemPred at hm0; fperm hm0
    refine ⟨fun (s, ()) m' => s = 0#64 ∧ nvCoreMemPred nvDeclHdr2 1#64 m',
      lkIndPre13_has_malloc_ex (nvRtAddr, 288#64, ()) nvMemCore _ _
        (c0MheapMalloc_emptyRegs_oom hm0' fun m' hm' => ⟨rfl, by unfold nvCoreMemPred; fperm hm'⟩),
      fun ⟨s, ⟨⟩⟩ m' ⟨hs, hm'⟩ => by subst s; rw [ite_eq_left rfl]; exact ⟨rfl, hm'⟩⟩
  have hRes := hCore.core_ok_gen (stWrap := 0#64) ⟨rfl, Or.inl hm0⟩ ⟨rfl, Or.inl hm0⟩
    ⟨rfl, rfl, hm0⟩ hHook hPre
  exact Env.InductiveNestedWp2.cCall_mono hRes fun ⟨okC, errC, ⟨⟩⟩ m' ⟨hq, hErr, hOk⟩ =>
    ⟨hq, hErr, fun h => by
      obtain ⟨lkenv', vd, okInd, _, _, hAdd, hDom, hWfb, hSh⟩ := hOk h
      exact ⟨lkenv', vd, okInd, hAdd, hDom, hWfb, hSh⟩⟩

/-- **Genuine Mapped `Mem 64` Execution 7 (`nvExec_postGuards_core_phase1_sound`)**:
directly executes `lkPhase1PostGuardsSpec_core_phase1_sound` on `nvMemCore` through real compiled
`lean__add_inductive_core` → real compiled `lk_dec` (ACTUALLY decrementing `decl'.hdr.rc` in-place
from `2#32` to `1#32`, transitioning `nvCoreMemPred nvDeclHdr2 → nvCoreMemPred nvDeclHdr1`!) →
real compiled `lk_nested_state_destroy`, returning `rc = 1#32`. -/
theorem nvExec_postGuards_core_phase1_sound
    {lkFalseType : LkInductiveType}
    (hHook : LkInductHookSafe {} Spec.VEnv.empty [] 0 [lkFalseType]) :
    lkPhase1PostGuardsSpec (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
      nvRtAddr 0x2000#64 nvEnvAddr 0#64 nvDeclAddr 0x4000#64 nvMemCore
      (fun (rc, ()) m' =>
        (rc = 1#32 ∧ nvCoreMemPred nvDeclHdr1 1#64 m') ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd))) := by
  have hWrap := nvWrap_inst (lkenv := {}) (tys := [lkFalseType]) 1#64
  have hEntry := nvCoreEntry_inst (lkenv := {}) (env := Spec.VEnv.empty) (lps := []) (np := 0)
    (tys := [lkFalseType]) 1#64
  have hm0 : nvCoreMemPred nvDeclHdr2 1#64 nvMemCore := nvMemCore_sep nvDeclHdr2 1#64
  have hPost0 : lkPhase1PostGuardsSpec (lkIndNestedPre23 nvExBotEnv nvExBotPsi nvExRo)
      nvRtAddr 0x2000#64 nvEnvAddr 0#64 nvDeclAddr 0x4000#64 nvMemCore
      (fun (rc, ()) m' => rc = 1#32 ∧ nvCoreMemPred nvDeclHdr1 1#64 m') := by
    dsimp only [lkPhase1PostGuardsSpec]
    have hCoreCall := nvExec_addInductiveCore_phase1_sound hHook
    refine Env.InductiveNestedWp2.cCall_mono hCoreCall
      fun ⟨okC, errC, ⟨⟩⟩ m8 ⟨⟨hok, herr, hm8⟩, _, _⟩ => ?_
    subst okC; subst errC
    refine ⟨fun _ m9 => nvCoreMemPred nvDeclHdr1 1#64 m9,
      lkIndNestedPre23_has_core_ex (by decide) (by decide) mem_coreFull_dec_ex rfl
        (xs := (nvRtAddr, nvDeclAddr, ())) (m := m8) (Or.inr ?_),
      fun _ m9 hm9 => ?_⟩
    · dsimp only [lkDecNonFreeSpec]
      rw [ite_eq_right (by decide)]
      refine ⟨nvDeclHdr2, _, by decide, by unfold nvCoreMemPred at hm8; fperm hm8, fun m9 hm9 => ?_⟩
      dsimp only [nvDeclHdr1]; unfold nvCoreMemPred; fperm hm9
    · refine ⟨fun () m10 => nvCoreMemPred nvDeclHdr1 1#64 m10,
        lkIndNestedPre23_has_nestedDestroy_ex (0#64, 0#32, ()) m9 _ _
          (by dsimp only [lkNestedStateDestroySpec]; rw [ite_eq_left rfl]; exact hm9),
        fun () m10 hm10 => ⟨rfl, hm10⟩⟩
  have hRes := lkPhase1PostGuardsSpec_core_phase1_sound hWrap hEntry hHook
    ⟨rfl, Or.inl hm0⟩ ⟨rfl, Or.inl hm0⟩ ⟨rfl, rfl, hm0⟩ hPost0
  exact lkPhase1PostGuardsSpec_mono hRes fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hOk⟩ =>
    ⟨hq, fun h0 => by
      obtain ⟨lkenv', vd, okInd, _, hAdd, hDom, hWfb, hSh⟩ := hOk h0
      exact ⟨lkenv', vd, okInd, hAdd, hDom, hWfb, hSh⟩⟩

/-- **Genuine Mapped `Mem 64` Execution 8 (`nvExec_envAddInductive_core_phase1_sound_castB7`)**:
directly executes `lk_env_add_inductive_core_phase1_sound_castB7` on REAL compiled
`lk_env_add_inductive.body` inside `609`-fn `lkAddDeclIndFullMod` (`0` mocks!) with `WFStd3CastB7`,
`TrEnvCastB`, `EnvFreshAligned`, `LkIndPhase1NestedWrapFaithful`, and `SfIndCoreEntryFaithful` on
real mapped `1,624`-B `nvMemCoreBadNp` (ALL pointers non-null, `hdr.tag = 6#8`, non-scalar
`nparams = 2#64`), passing `rt/env/ops/decl ≠ 0`, `lk_is_scalar = 0`, `lk_decl_kind = 6`,
`lk_decl_induct_nparams = 2#64`, and returning `rc = 2#32`. -/
theorem nvExec_envAddInductive_core_phase1_sound_castB7
    {lkFalseType : LkInductiveType}
    (hNonNest : lkInductPhase1NonNested [lkFalseType] = true)
    (hHook : LkInductHookSafe {} Spec.VEnv.empty [] 0 [lkFalseType]) :
    Func.wpRoInd nvExRo (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo)
      (nvExBotPsi nvExRo) lk_env_add_inductive.body
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
      (fun (rc, ()) m' =>
        (rc = 2#32 ∧ m' = nvMemCoreBadNp) ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            let budSub7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
            let bud7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
            let oc' := fun I np0 ni nf nrecs curIdx =>
              False ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd) ∧
            WFStd3CastB7 budSub7' bud7' (vd.addInduct Spec.VEnv.empty) oc'))
      (fun _ _ _ _ => False) := by
  have hΨm : ∀ ro, CodeSpecMono (nvExBotPsi ro) := fun _ _ _ _ _ _ _ _ h _ => False.elim h
  have hcs : CodeSpec.Conforms nvExRo
      (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo) (nvExBotPsi nvExRo) :=
    fun _ _ h => by cases h
  have hWF0 : WFStd3CastB7 VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) :=
    .empty rfl (fun _ _ h => h)
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hWrap := nvWrap_inst (lkenv := {}) (tys := [lkFalseType]) 2#64
  have hEntry := nvCoreEntry_inst (lkenv := {}) (env := Spec.VEnv.empty) (lps := []) (np := 0)
    (tys := [lkFalseType]) 2#64
  have hm0 : nvCoreMemPred nvDeclHdr2 2#64 nvMemCoreBadNp := nvMemCore_sep nvDeclHdr2 2#64
  have hPre : lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo "lk_env_add_inductive"
      [i64, i64, i64, i64, i64] [i32]
      (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
      (fun (rc, ()) m' => rc = 2#32 ∧ m' = nvMemCoreBadNp) (fun _ _ _ _ => False) := by
    refine lkAddDeclIndFullEnv_enter_env_add_inductive ?_
    dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps]
    rw [ite_eq_right (by decide : nvRtAddr ≠ 0#64)]
    refine ⟨fun (ok, err, ()) m' => ok = false ∧ err = 2#32 ∧ m' = nvMemCoreBadNp,
      lkIndNestedPre24_enter_lean_env_add_inductive ?_,
      fun ⟨ok, err, ⟨⟩⟩ m' ⟨hok, herr, hm'⟩ => by subst ok; subst err; exact ⟨rfl, hm'⟩⟩
    dsimp only [lkLeanEnvAddInductiveSpec]
    rw [ite_eq_right (by decide : ¬(nvEnvAddr = 0#64 ∨ 0x4000#64 = 0#64 ∨ nvDeclAddr = 0#64))]
    have hNs : isTaggedScalar nvDeclAddr = false := by decide
    refine ⟨fun (r, ()) m1 => r = 0#32 ∧ m1 = nvMemCoreBadNp,
      lkIndNestedPre23_has_core_ex (by decide) (by decide) mem_coreFull_isScalar_ex rfl
        (xs := (nvDeclAddr, ())) (m := nvMemCoreBadNp) (by simp [lkIsScalarSpec, hNs]),
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => by
        subst r; subst m1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        refine ⟨fun (dk, ()) m2 => dk = 6#32 ∧ m2 = nvMemCoreBadNp,
          lkIndNestedPre23_has_declKind_ex (nvDeclAddr, ()) nvMemCoreBadNp _ _ (by
            dsimp only [lkObjTagSpec]; rw [hNs]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨nvDeclHdr2, _, by unfold nvCoreMemPred at hm0; fperm hm0, rfl, trivial⟩),
          fun ⟨dk, ⟨⟩⟩ m2 ⟨hdk, hm2⟩ => by
            subst dk; subst m2; simp only [not_true_eq_false, ↓reduceIte]
            refine ⟨fun (npv, ()) m3 => npv = 2#64 ∧ m3 = nvMemCoreBadNp,
              lkIndNestedPre23_has_nparams_ex (nvDeclAddr, ()) nvMemCoreBadNp _ _ (by
                dsimp only [lkFieldGetSpec]
                have h16 : nvDeclAddr + BitVec.ofNat 64 (8 + 8 * 1) = nvDeclAddr + 16#64 := rfl
                rw [h16]; exact ⟨2#64, _, by unfold nvCoreMemPred at hm0; fperm hm0, rfl, rfl⟩),
              fun ⟨npv, ⟨⟩⟩ m3 ⟨hnpv, hm3⟩ => by
                subst npv; subst m3
                refine ⟨fun (sc, ()) m4 => sc = 0#32 ∧ m4 = nvMemCoreBadNp,
                  lkIndNestedPre23_has_core_ex (by decide) (by decide) mem_coreFull_isScalar_ex rfl
                    (xs := (2#64, ())) (m := nvMemCoreBadNp)
                    (by dsimp only [lkIsScalarSpec]
                        rw [show isTaggedScalar 2#64 = false by decide]
                        exact ⟨rfl, rfl⟩),
                  fun ⟨sc, ⟨⟩⟩ m4 ⟨hsc, hm4⟩ => by
                    subst sc; subst m4; rw [ite_eq_left rfl]; exact ⟨trivial, trivial, rfl⟩⟩⟩⟩⟩
  have hWp := lk_env_add_inductive_core_phase1_sound_castB7 hΨm hcs hWF0 hTr0 envFreshAligned_empty
    hNonNest hHook hWrap hEntry ⟨rfl, Or.inl hm0⟩ ⟨rfl, Or.inl hm0⟩ hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl nvExRo) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ nvMemCoreBadNp hWp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hOk⟩
  refine ⟨hq, fun h0 => ?_⟩
  obtain ⟨lkenv', vd, okInd, _, hAdd, hDom, hWfb, hSh, _, hWf7', _⟩ := hOk h0
  exact ⟨lkenv', vd, okInd, hAdd, hDom, hWfb, hSh, hWf7'⟩

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 nvMemRun
#assert_std3 nvMemRunDone
#assert_std3 nvDeclHdr2
#assert_std3 nvDeclHdr1
#assert_std3 nvDeclBytes
#assert_std3 nvMemCore
#assert_std3 nvMemCoreBadNp
#assert_std3 nvCoreMemPred
#assert_std3 nvExec_addIndRun_phase1_sound
#assert_std3 nvExec_addInductiveCore_phase1_sound
#assert_std3 nvExec_postGuards_core_phase1_sound
#assert_std3 nvExec_envAddInductive_core_phase1_sound_castB7

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
