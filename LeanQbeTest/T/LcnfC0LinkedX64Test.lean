module

import LeanQbe.T.Amd64.LcnfC0FullCertX64
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.LeanLCNF.LcnfC0DemoProof
import LeanQbe.T.Logic.MemLemmas
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.LcnfC0SlabX64Common
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertCore
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.LeanLCNF.LcnfC0Demo
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.MainHints

/-!
# End-to-End SysV x86-64 Linked Certificate & Execution Suite (`demoNatStrLinkedMod`)

Links `demoNatStrProgMod` (`DemoNatStr.{addNat, addToStr, fmtSumTagged}`, `3` fns) onto the
pre-verified `80`-function `rtC0CoreCert` (`LcnfC0FullCertX64`) via `LcnfC0LinkKit`, checks
architecture isolation (`0` Arm64 imports), bridges `demoNatStrLinkedMod_moduleOk` to
`x64Target.Defined` + `x64Target.FnSpec`, and proves closed concrete x86-64 `Eventually`
(`step1 demoNatStrX64Cert.host.exe`, `XPost := False`) execution witnesses for all three
functions:

1. `addNat` on `nvBnMem` (`[2^64-1, 1] + [5, 2]` MPZs → `[4, 4]` MPZ via `lcnf_nat_slow` → R0).
2. `addToStr` on `nvDagMem` (`(boxNat 17, boxNat 25) → "42"` via `addNat` + `lcnf_nat_to_str`).
3. `fmtSumTagged` on `demoTagMem` (`("sum=", 17, 25) → "sum=42"` via `addToStr` +
   in-place `lcnf_string_append` + header RC load + `lcnf_dec_ref_cold`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfC0LinkedX64Test

open Kraken.X64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings Runtime.Proofs.Full Runtime.Proofs.Lib
open LeanQbeTest.T.Common.AxiomAudit LeanQbeTest.T.LcnfC0SlabX64Common

/-! ## 1. Architecture Isolation & Program Compilation + Linking -/

#eval show Lean.CoreM Unit from do
  checkNoForbiddenMods "LcnfC0LinkedX64Test" (← Lean.getEnv).allImportedModuleNames
    isForbiddenArmMod

#guard demoNatStrLinkedMod.fns.length == 83
#guard demoNatStrLinkedMod.externs.isEmpty
#guard demoNatStrLinkedMod.exits == ["lcnf_panic"]
#guard demoNatStrLinkedMod.checkAcyclic
#guard checkLegalSigAll x64LegalTarget demoNatStrLinkedMod.fns

linked_seg_cert! demoNatStrX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  demoNatStrProgMod (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms) (nX := 64)
  (chunkSize := 2) (maxDirs := 600)

/-- Full `83`-function SysV x86-64 linked certificate combining `rtC0CoreCert` (`80` fns) and
`demoNatStrX64ProgCert` (`3` fns) via `LcnfC0LinkKit.linkRtC0Cert`. -/
noncomputable def demoNatStrX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      demoNatStrLinkedMod [] rtExitSyms 64 (Nat.max 2048 2048) :=
  linkRtC0Cert rtC0CoreCert demoNatStrX64ProgCert (by t_kernel_rfl)

theorem demoNatStrX64Cert_bounds_len : demoNatStrX64Cert.bounds.length = 83 := by
  exact demoNatStrX64Cert.bounds_length.trans (by decide)

theorem demoNatStrX64Cert_bounds_le :
    demoNatStrX64Cert.bounds.all (fun p => Nat.ble p.2 2048) = true := by
  t_kernel_rfl

private theorem demoNatStrLinkedMod_x64_legalSig :
    LegalSigAll x64LegalTarget demoNatStrLinkedMod.fns :=
  linkLcnfWithRtC0_legalSigAll x64LegalTarget demoNatStrTfs (by t_kernel_rfl) (by decide)

/-! ## 2. Machine-Level `x64Target.Defined` + `x64Target.FnSpec` Bridges -/

private theorem mem_tf0 : demoNatStrTfs.tf_0.toFn ∈ (lcnfProgMod demoNatStrTfs).fns := by
  rw [demoNatStrProgMod_fns_eq]
  exact List.mem_cons_self

private theorem mem_tf1 : demoNatStrTfs.tf_1.toFn ∈ (lcnfProgMod demoNatStrTfs).fns := by
  rw [demoNatStrProgMod_fns_eq]
  simp

private theorem mem_tf2 : demoNatStrTfs.tf_2.toFn ∈ (lcnfProgMod demoNatStrTfs).fns := by
  rw [demoNatStrProgMod_fns_eq]
  simp

theorem demoNatStrX64_addNat_fnSpec :
    x64Target.Defined demoNatStrX64Cert.host "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat" ∧
    x64Target.FnSpec demoNatStrX64Cert.host "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat"
      addNatSpec (demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat") 64 := by
  have h := linkRtC0Cert_fnSpec_of_spec demoNatStrX64Cert demoNatStrEnv
    demoNatStrLinkedMod_checkAcyclic demoNatStrLinkedMod_x64_legalSig demoNatStrProgMod_wp
    mem_tf0 (fun _ _ _ _ _ h => demoNatStrEnv_addNat_noex h)
    (fun _ _ _ _ h => demoNatStrEnv_addNat h)
  exact h

theorem demoNatStrX64_addToStr_fnSpec :
    x64Target.Defined demoNatStrX64Cert.host "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr" ∧
    x64Target.FnSpec demoNatStrX64Cert.host "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr"
      addToStrSpec (demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr") 64 :=
  linkRtC0Cert_fnSpec_of_spec demoNatStrX64Cert demoNatStrEnv
    demoNatStrLinkedMod_checkAcyclic demoNatStrLinkedMod_x64_legalSig demoNatStrProgMod_wp
    mem_tf1 (fun _ _ _ _ _ h => demoNatStrEnv_addToStr_noex h)
    (fun _ _ _ _ h => demoNatStrEnv_addToStr h)

theorem demoNatStrX64_fmtSumTagged_fnSpec :
    x64Target.Defined demoNatStrX64Cert.host "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged" ∧
    x64Target.FnSpec demoNatStrX64Cert.host "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged"
      fmtSumTaggedSpec
      (demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged") 64 :=
  linkRtC0Cert_fnSpec_of_spec demoNatStrX64Cert demoNatStrEnv
    demoNatStrLinkedMod_checkAcyclic demoNatStrLinkedMod_x64_legalSig demoNatStrProgMod_wp
    mem_tf2 (fun _ _ _ _ _ h => demoNatStrEnv_fmtSumTagged_noex h)
    (fun _ _ _ _ h => demoNatStrEnv_fmtSumTagged h)

/-! ## 3. Closed Concrete x86-64 `Eventually` Execution Witnesses -/

private theorem demoTagMem_disjoint_x64InitMem {b : Nat} (hb : b ≤ 2048) :
    demoTagMem.inter (x64InitMem b 0x1234 []) = ∅ := by
  have hlen : ((nvRtBytes ++ nvDagBytes) ++ demoTagBytes).length = 33960 := by
    have h1 : (nvRtBytes ++ nvDagBytes).length = 33912 := by
      simp only [List.length_append, nvRtBytes, nvDagBytes, nvObjABytes, nvObjBBytes,
        nvObjCBytes, nvObjPBytes, nvObjUBytes, bytes64_length, List.length_cons, List.length_nil,
        List.length_replicate, nvHdrWords, nvRtState, initRtC0State, nvWorkCap, nvRem,
        rtExtraSlots, rtGlobalSlots, rtNumClasses, nvObjA, nvObjB, nvObjC, nvObjP, nvObjU]
    have h2 : demoTagBytes.length = 48 := by decide
    rw [List.length_append, h1, h2]
  exact mem_At_disjoint_x64InitMem (by decide) (by decide) hlen hb

private theorem natToDecimalBytes_42 : natToDecimalBytes 42 = [52, 50] := by
  rw [natToDecimalBytes, ite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_left (by decide)]
  decide

/-- Closed concrete x86-64 machine execution (`Eventually (step1 demoNatStrX64Cert.host.exe)`) of
Lean `LCNF` `DemoNatStr.addNat` adding 2-limb MPZs `[2^64-1, 1] + [5, 2]` on `nvBnMem`, returning
heap MPZ `natRep p (nvValNatA + nvValNatB) objs'` (`XPost := False`). -/
theorem demoNatStrX64_addNat_bignum_run :
    let b := demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat"
    let args : Tup Val [i64, i64, i64] := (nvBnRtBase, nvBnAddrNatA, nvBnAddrNatB, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvBnMem.union (x64InitState b [] args).dmem }
    letI : Host := demoNatStrX64Cert.host
    Eventually (step1 demoNatStrX64Cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (p : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
          (objs' : List LcnfObj) (obj : LcnfObj) (m' : Mem 64),
          st.data.regs.get64 .rax = p ∧
          (p &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = p ∧
          obj.tag = mpzTag ∧ obj.other = 0 ∧
          natRep p (nvValNatA + nvValNatB) objs' ∧
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆
            lcnfHeap objs') m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label! "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat"⟩ := by
  letI : Host := demoNatStrX64Cert.host
  let b := demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat"
  let args : Tup Val [i64, i64, i64] := (nvBnRtBase, nvBnAddrNatA, nvBnAddrNatB, ())
  let s0 : MachineData :=
    { x64InitState b [] args with dmem := nvBnMem.union (x64InitState b [] args).dmem }
  let Q : Post [i64] := fun (r, ()) m' =>
    ∃ (st' : RtC0State) (scrLimbs' : List (BitVec 64))
      (objs' : List LcnfObj) (obj : LcnfObj),
      (r &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = r ∧
      obj.tag = mpzTag ∧ obj.other = 0 ∧
      natRep r (nvValNatA + nvValNatB) objs' ∧
      (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m'
  have hb : b ≤ 2048 :=
    Nat.le_trans (demoNatStrX64Cert.bound_le_max "l_LeanQbe_T_LeanLCNF_DemoNatStr_addNat")
      (by decide)
  have hspec : addNatSpec args nvBnMem Q (fun _ _ _ _ => False) := by
    dsimp only [addNatSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨nvBnRtState, nvBnScr, nvBnScrLimbs, nvBnObjs, emp, nvBnRtWf_ok,
      by rw [sep_emp]; exact nvBnMem_ok, ?_⟩
    have hmem : (1#64 : BitVec 64).toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17] := by decide
    simp only [hmem, ↓reduceIte]
    refine ⟨nvValNatA, nvValNatB, nvBnNatA_rep_ok, Or.inr nvBnNatB_rep_ok, ?_, ?_⟩
    · dsimp only [natArithOk, natArithRes]
      have hcap : nvBnScrLimbs.length = 32 := List.length_replicate
      rw [hcap]
      refine ⟨by decide, by decide, fun _ => Or.inr (by decide)⟩
    · intro res st' scrLimbs' objs' m' _ _ _ hpost hm'
      rw [sep_emp] at hm'
      have hrep : natRep res (nvValNatA + nvValNatB) objs' := by
        simpa [natArithPost, natArithRes] using hpost.1
      have hbig : ¬(nvValNatA + nvValNatB < 2 ^ 63) := by decide
      have hrep' := hrep
      simp only [natRep, hbig, ↓reduceIte] at hrep'
      rcases hrep' with ⟨halign, obj, hobjMem, hobjAddr, _, htag, hoth, _⟩
      exact ⟨st', scrLimbs', objs', obj, halign, hobjMem, hobjAddr, htag, hoth, hrep, hm'⟩
  have hrun := x64_of_returns demoNatStrX64_addNat_fnSpec.2 hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvBnMem b args rfl) (slab_machine_rsp_ok nvBnMem b args)
    (slab_machine_dmem_entry b hb (nvBnMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨p, ⟨⟩⟩, m', ⟨st', scrLimbs', objs', obj, h1, h2, h3, h4, h5, h6, hinv⟩,
    hrets, hm'⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  rw [hsp] at hm'
  exact ⟨hpc, p, st', scrLimbs', objs', obj, m', x64Init.retsIn_singleton p st.data hrets,
    h1, h2, h3, h4, h5, h6, hinv, hm'⟩

/-- Closed concrete x86-64 machine execution (`Eventually (step1 demoNatStrX64Cert.host.exe)`) of
Lean `LCNF` `DemoNatStr.addToStr` (`boxNat 17`, `boxNat 25`) on `nvDagMem`, calling `addNat` +
`lcnf_nat_to_str` → `lcnf_alloc` and returning `"42"` (`[52, 50]`, `XPost := False`). -/
theorem demoNatStrX64_addToStr_42_run :
    let b := demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr"
    let args : Tup Val [i64, i64, i64] := (nvRtBase, boxNat 17, boxNat 25, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvDagMem.union (x64InitState b [] args).dmem }
    letI : Host := demoNatStrX64Cert.host
    Eventually (step1 demoNatStrX64Cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (s : BitVec 64) (st' : RtC0State) (m' : Mem 64),
          st.data.regs.get64 .rax = s ∧
          s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
          (rtC0Inv nvRtBase st' ⋆
            lcnfObjMem (mkStrObj s 1#32 3 [52, 50] 2) ⋆
            lcnfHeap nvDagObjs) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label! "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr"⟩ := by
  letI : Host := demoNatStrX64Cert.host
  let b := demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr"
  let args : Tup Val [i64, i64, i64] := (nvRtBase, boxNat 17, boxNat 25, ())
  let s0 : MachineData :=
    { x64InitState b [] args with dmem := nvDagMem.union (x64InitState b [] args).dmem }
  let Q : Post [i64] := fun (s, ()) m' =>
    s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
    ∃ st' : RtC0State,
      (rtC0Inv nvRtBase st' ⋆
        lcnfObjMem (mkStrObj s 1#32 3 [52, 50] 2) ⋆
        lcnfHeap nvDagObjs) m'
  have hb : b ≤ 2048 :=
    Nat.le_trans (demoNatStrX64Cert.bound_le_max "l_LeanQbe_T_LeanLCNF_DemoNatStr_addToStr")
      (by decide)
  have hspec : addToStrSpec args nvDagMem Q (fun _ _ _ _ => False) := by
    have hm : (rtC0Inv nvRtBase nvRtState ⋆ lcnfHeap nvDagObjs ⋆ emp) nvDagMem := by
      rw [sep_emp]
      exact nvDagMem_ok
    refine ⟨17, 25, rfl, rfl, by decide, nvRtState, nvDagObjs, emp,
      (fun o ho => demoTagObjs_heapRcInv.1 o (List.mem_cons_of_mem _ ho)), hm, ?_⟩
    rw [show (17 + 25 : Nat) = 42 by rfl, natToDecimalBytes_42]
    have hrem : strAllocBytes ([52, 50].length + 1) ≤ nvRtState.rem := by
      unfold RtC0State.rem
      simp only [nvRtState, initRtC0State, nvRtBase, nvWorkCap, nvRem]
      decide
    refine ⟨Or.inr hrem, fun s st' m' hs0 hs8 _ _ _ hm' => ?_⟩
    rw [sep_emp] at hm'
    exact ⟨hs0, hs8, st', hm'⟩
  have hrun := x64_of_returns demoNatStrX64_addToStr_fnSpec.2 hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvDagMem b args rfl) (slab_machine_rsp_ok nvDagMem b args)
    (slab_machine_dmem_entry b hb (nvDagMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨s, ⟨⟩⟩, m', ⟨hs0, hs8, st', hinv⟩, hrets, hm'⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  rw [hsp] at hm'
  exact ⟨hpc, s, st', m', x64Init.retsIn_singleton s st.data hrets, hs0, hs8, hinv, hm'⟩

/-- Closed concrete x86-64 machine execution (`Eventually (step1 demoNatStrX64Cert.host.exe)`) of
Lean `LCNF` `DemoNatStr.fmtSumTagged` (`"sum="`, `boxNat 17`, `boxNat 25`) on `demoTagMem`,
returning `demoTagAddr` holding `"sum=42"` (`XPost := False`). -/
theorem demoNatStrX64_fmtSumTagged_run :
    let b := demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged"
    let args : Tup Val [i64, i64, i64, i64] :=
      (nvRtBase, demoTagAddr, boxNat 17, boxNat 25, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := demoTagMem.union (x64InitState b [] args).dmem }
    letI : Host := demoNatStrX64Cert.host
    Eventually (step1 demoNatStrX64Cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        st.data.regs.get64 .rax = demoTagAddr ∧
        ∃ (st' : RtC0State) (objs' : List LcnfObj) (m' : Mem 64),
          mkStrObj demoTagAddr 1#32 16 [115, 117, 109, 61, 52, 50] 6 ∈ objs' ∧
          (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label! "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged"⟩ := by
  letI : Host := demoNatStrX64Cert.host
  let b := demoNatStrX64Cert.bound "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged"
  let args : Tup Val [i64, i64, i64, i64] :=
    (nvRtBase, demoTagAddr, boxNat 17, boxNat 25, ())
  let s0 : MachineData :=
    { x64InitState b [] args with dmem := demoTagMem.union (x64InitState b [] args).dmem }
  let Q : Post [i64] := fun (ret, ()) m' =>
    ret = demoTagAddr ∧
    ∃ (st' : RtC0State) (objs' : List LcnfObj),
      mkStrObj demoTagAddr 1#32 16 [115, 117, 109, 61, 52, 50] 6 ∈ objs' ∧
      (rtC0Inv nvRtBase st' ⋆ lcnfHeap objs') m'
  have hb : b ≤ 2048 :=
    Nat.le_trans (demoNatStrX64Cert.bound_le_max "l_LeanQbe_T_LeanLCNF_DemoNatStr_fmtSumTagged")
      (by decide)
  have hspec : fmtSumTaggedSpec args demoTagMem Q (fun _ _ _ _ => False) := by
    have hm : (rtC0Inv nvRtBase nvRtState ⋆ lcnfHeap demoTagObjs ⋆ emp) demoTagMem := by
      rw [sep_emp]
      exact demoTagMem_ok
    have hrem : strAllocBytes ((natToDecimalBytes (17 + 25)).length + 1) ≤ nvRtState.rem := by
      rw [show (17 + 25 : Nat) = 42 by rfl, natToDecimalBytes_42]
      unfold RtC0State.rem
      simp only [nvRtState, initRtC0State, nvRtBase, nvWorkCap, nvRem]
      decide
    have hcap : (strPayload demoTagObj ++ natToDecimalBytes (17 + 25)).length + 1 ≤
        demoTagObj.cap := by
      rw [show (17 + 25 : Nat) = 42 by rfl, natToDecimalBytes_42]
      decide
    have hwc : demoTagObjs.length + 1 ≤ nvRtState.workCap := by decide
    refine ⟨17, 25, demoTagObj, nvRtState, demoTagObjs, emp, rfl, rfl, by decide,
      List.mem_cons_self, rfl, demoTagObj_canon, rfl, hcap, demoTagObjs_heapRcInv, hwc,
      Or.inr hrem, hm, ?_⟩
    intro st' objs' m' _ _ rObj _ hrIn hm'
    rw [sep_emp] at hm'
    refine ⟨rfl, st', objs', ?_, hm'⟩
    have hPay : strPayload demoTagObj ++ natToDecimalBytes (17 + 25) =
        [115, 117, 109, 61, 52, 50] := by
      rw [show (17 + 25 : Nat) = 42 by rfl, natToDecimalBytes_42]
      decide
    have hLen : (demoTagObj.strLen + (natToDecimalBytes (17 + 25)).length) % 2 ^ 64 = 6 := by
      rw [show (17 + 25 : Nat) = 42 by rfl, natToDecimalBytes_42]
      decide
    have hrDef : rObj = mkStrObj demoTagAddr 1#32 16 [115, 117, 109, 61, 52, 50] 6 := by
      change mkStrObj demoTagAddr 1#32 demoTagObj.cap
          (strPayload demoTagObj ++ natToDecimalBytes (17 + 25))
          ((demoTagObj.strLen + (natToDecimalBytes (17 + 25)).length) % 2 ^ 64) =
        mkStrObj demoTagAddr 1#32 16 [115, 117, 109, 61, 52, 50] 6
      rw [hPay, hLen]
      rfl
    exact hrDef ▸ hrIn
  have hrun := x64_of_returns demoNatStrX64_fmtSumTagged_fnSpec.2 hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn demoTagMem b args rfl) (slab_machine_rsp_ok demoTagMem b args)
    (slab_machine_dmem_entry b hb (demoTagMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨ret, ⟨⟩⟩, m', ⟨hret, st', objs', hrIn, hinv⟩, hrets, hm'⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  have hrax := x64Init.retsIn_singleton ret st.data hrets
  rw [hret] at hrax
  rw [hsp] at hm'
  exact ⟨hpc, hrax, st', objs', m', hrIn, hinv, hm'⟩

/-! ## 4. Standard-Axiom Audit (`≤ std3`) -/

#assert_std3 demoNatStrLinkedMod_moduleOk
#assert_std3 demoNatStrX64Cert
#assert_std3 demoNatStrX64Cert_bounds_len
#assert_std3 demoNatStrX64Cert_bounds_le
#assert_std3 demoNatStrX64_addNat_fnSpec
#assert_std3 demoNatStrX64_addToStr_fnSpec
#assert_std3 demoNatStrX64_fmtSumTagged_fnSpec
#assert_std3 demoNatStrX64_addNat_bignum_run
#assert_std3 demoNatStrX64_addToStr_42_run
#assert_std3 demoNatStrX64_fmtSumTagged_run

end LeanQbeTest.T.LcnfC0LinkedX64Test
