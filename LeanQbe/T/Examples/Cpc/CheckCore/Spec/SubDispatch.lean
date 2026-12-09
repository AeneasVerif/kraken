/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatchPreds
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatchCcBvp
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-!
# Shared Sub-Checker Dispatcher & Extended Replay Specifications (`Cpc.CheckCore.Spec.SubDispatch`)

100% theorem-free `[P-Spec]`-pure FrameCalc `Spec` contracts (`≤ 12` conjuncts per `pre`/`post`,
`0` `Model`/`Proof` imports) for all 57 C0 functions across:
- `Cpc.CheckCore.Src.SubCcLfk` (`21` functions, re-exported from `SubDispatchCcBvp`)
- `Cpc.CheckCore.Src.SubBvpLrat` (`18` functions, re-exported from `SubDispatchCcBvp`)
- `Cpc.CheckCore.Src.SubAcCrpLia` (`18` functions defined here: `AC01`, `CRP1` `Bv64`+`Int`/`Real`,
  `LIA1` `Cutsat`, fail-closed `subArt` `0x0088` closing `S4-03`, `cpc_check_sub_dispatch`,
  `cpc_dispatch_rule`, `cpc_replay_one_step_ext`, `cpc_replay_loop_ext`,
  `cpc_check_phase1_core_bytes`, and `cpc_check_sundance_core_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

open Std.Sat
open Std.ExtHashMap
open Lean.Grind
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-! ## 1. FrameCalc `Spec` Contracts for `SubAcCrpLia` & `Entry` (18 Functions) -/

@[expose] def cpcAcOpSortOkSpec : Spec [i32, i64, i64, i64] [i64] :=
  fun (acOp, acFlags, sortSp, modeFlags, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (sortSp = 0#64 ∨ sortSp = 0x0000000100000000#64 ∨
         sortSp = 0x0000000200000000#64 ∨ (sortSp >>> 32) = 3#64) ∧
        ∀ σ : SmtSort,
          ((σ = .bool ∧ sortSp = 0#64) ∨
           (σ = .int ∧ sortSp = 0x0000000100000000#64) ∨
           (σ = .real ∧ sortSp = 0x0000000200000000#64) ∨
           (∃ w, σ = .bv w ∧ sortSp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w)) ∨
           (∃ u, σ = .usort u ∧ (sortSp >>> 32) = 5#64) ∨
           (∃ dt, σ = .dt dt ∧ (sortSp >>> 32) = 9#64)) →
          acOpSortOkB (UInt32.ofBitVec acOp) acFlags.toNat σ modeFlags = true) →
      Q (r, ()) m

@[expose] def cpcAcMatchRpnSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (workPtr, rpnPtr, nToks, vmapPtr, nvAndOp, targetTid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (rpnOff vmapOff : Nat) (toks : List (BitVec 32)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndOp &&& 0xFFFFFFFF#64).toNat
      let acOp := (nvAndOp >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000000 ∧ acOp < 2 ^ 16 ∧
      acOp ≠ NodeOp.dtTester.toUInt16.toNat ∧
      targetTid.toNat < d.nNodes ∧
      rpnPtr = certPtr + BitVec.ofNat 64 rpnOff ∧
      toks.length = nToks.toNat ∧
      rpnOff + 4 * toks.length ≤ cert.length ∧
      bytesOf (t := i32) toks = (cert.drop rpnOff).take (4 * toks.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          AcRpnMatchesDag d (UInt16.ofNat acOp) vmapTids toks targetTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcCheckSubAcSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubAcStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCrpConstMatchesSpec : Spec [i64, i64, i32, i64, i64] [i64] :=
  fun (in0Ptr, certPtr, tid, arg, prof, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < d.nNodes ∧
      arg.toNat < 2 ^ 56 ∧ prof.toNat ≤ 2 ∧
      (d.nodeSortExt tid.toNat =
        if prof.toNat = 0 then .bv 64 else if prof.toNat = 1 then .int else .real) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          CrpRpnMatchesDag d prof.toNat [] [(arg <<< 8) ||| 1#64] tid.toNat none) →
        Q (r, ()) m

@[expose] noncomputable def cpcCrpMatchRpnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rpnPtr, nInsts, vmapPtr, nvAndProf, targetPair, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (rpnOff vmapOff : Nat) (insts : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
      let prof := (nvAndProf >>> 32).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      let t1 := (BitVec.setWidth 32 targetPair).toNat
      let t2W := BitVec.setWidth 32 (targetPair >>> 32)
      let t2? : Option Nat := if t2W == 0xFFFFFFFF#32 then none else some t2W.toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      nVars ≤ 0x04000000 ∧ prof ≤ 2 ∧
      t1 < d.nNodes ∧ d.nodeSortExt t1 = wantSort ∧
      (∀ t2, t2? = some t2 → t2 < d.nNodes ∧ d.nodeSortExt t2 = wantSort) ∧
      rpnPtr = certPtr + BitVec.ofNat 64 rpnOff ∧
      insts.length = nInsts.toNat ∧
      rpnOff + 8 * insts.length ≤ cert.length ∧
      bytesOf (t := i64) insts = (cert.drop rpnOff).take (8 * insts.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          CrpRpnMatchesDag d prof vmapTids insts t1 t2?) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCrpLitMatchesSpec : Spec [i64, i32, i32, i64, i64, i64] [i64] :=
  fun (workPtr, litTid, matchFlags, itemPtr, vmapPtr, nvAndProf, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (itemOff vmapOff : Nat) (insts0 insts1 : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
      let prof := (nvAndProf >>> 32).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      let wantDiseq := (matchFlags &&& 1#32) != 0#32
      let isPair := ((matchFlags >>> 1) &&& 1#32) != 0#32
      let itemWs : List (BitVec 64) :=
        if isPair then
          (BitVec.ofNat 64 insts0.length :: insts0) ++ (BitVec.ofNat 64 insts1.length :: insts1)
        else
          BitVec.ofNat 64 insts0.length :: insts0
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      nVars ≤ 0x04000000 ∧ prof ≤ 2 ∧
      litTid.toNat < d.nNodes ∧
      1 ≤ insts0.length ∧ (isPair = true → 1 ≤ insts1.length) ∧
      itemPtr = certPtr + BitVec.ofNat 64 itemOff ∧
      itemOff + 8 * itemWs.length ≤ cert.length ∧
      bytesOf (t := i64) itemWs = (cert.drop itemOff).take (8 * itemWs.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagAtomMatchesCrpItem d prof vmapTids wantDiseq isPair litTid.toNat insts0 insts1) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCrpJustifyItemSpec : Spec [i64, i64, i32, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, isGoal, itemPtr, vmapPtr, nvAndProf, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (itemOff vmapOff : Nat) (insts0 insts1 : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
      let prof := (nvAndProf >>> 32).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      let isPair := isGoal == 1#32
      let itemWs : List (BitVec 64) :=
        if isPair then
          (BitVec.ofNat 64 insts0.length :: insts0) ++ (BitVec.ofNat 64 insts1.length :: insts1)
        else
          BitVec.ofNat 64 insts0.length :: insts0
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (isGoal = 0#32 ∨ isGoal = 1#32) ∧
      nVars ≤ 0x04000000 ∧ prof ≤ 2 ∧
      1 ≤ insts0.length ∧ (isPair = true → 1 ≤ insts1.length) ∧
      itemPtr = certPtr + BitVec.ofNat 64 itemOff ∧
      itemOff + 8 * itemWs.length ≤ cert.length ∧
      bytesOf (t := i64) itemWs = (cert.drop itemOff).take (8 * itemWs.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesCrpItem d prof vmapTids isPair isPair ft insts0 insts1)
            (fun ct => DagAtomMatchesCrpItem d prof vmapTids (!isPair) isPair ct insts0 insts1)) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCheckSubCrpSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcMatchLiaCutsatAtomSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, atomTid, negAndNv, vmapPtr, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff hypOff : Nat) (hypWs : List (BitVec 64)) (h : Cutsat.LiaHyp)
      (scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let neg := (negAndNv &&& 1#64) != 0#64
      let nVars := (negAndNv >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      1 ≤ nVars ∧ nVars ≤ 65536 ∧
      atomTid.toNat < d.nNodes ∧
      c.header.layout.auxOff ≤ vmapOff ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (2 + nVars) ≤ cert.length ∧
      hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      3 ≤ hypWs.length ∧
      hypOff + 8 * hypWs.length ≤ cert.length ∧
      bytesOf (t := i64) hypWs = (cert.drop hypOff).take (8 * hypWs.length) ∧
      Cutsat.parseHypsW hypWs nVars 0 1 = some ([h], hypWs.length) ∧
      scratchPtr.toNat ≥ workPtr.toNat ∧
      8 * (nVars + 1) + 64 ≤ scrLen ∧
      scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 nVars
          DagAtomImpliesCutsatHyp d vmapTids neg atomTid.toNat h) →
        Q (r, ()) m'

@[expose] def cpcJustifyLiaCutsatHypSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nVars, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff hypOff : Nat) (hypWs : List (BitVec 64)) (h : Cutsat.LiaHyp)
      (scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      1 ≤ nVars.toNat ∧ nVars.toNat ≤ 65536 ∧
      c.header.layout.auxOff ≤ vmapOff ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (2 + nVars.toNat) ≤ cert.length ∧
      hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      3 ≤ hypWs.length ∧
      hypOff + 8 * hypWs.length ≤ cert.length ∧
      bytesOf (t := i64) hypWs = (cert.drop hypOff).take (8 * hypWs.length) ∧
      Cutsat.parseHypsW hypWs nVars.toNat 0 1 = some ([h], hypWs.length) ∧
      scratchPtr = workPtr + BitVec.ofNat 64 wl.scratchOff ∧
      scrLen = workLen.toNat - wl.scratchOff ∧
      8 * (nVars.toNat + 1) + 64 ≤ scrLen ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl scrLen ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl scrLen ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 nVars.toNat
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesCutsatHyp d vmapTids false ft h)
            (fun ct => DagAtomImpliesCutsatHyp d vmapTids true ct h)) →
        Q (r, ()) m'

@[expose] def cpcCheckSubLiaCutsatSpec : Spec [i64, i64] [i64] :=
  fun (workPtr, stepPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubLiaCutsatStepOk 7#64 p c s premTerms) →
        Q (r, ()) m'

/-- Fail-closed `cpc_check_sub_art` contract (closes `S4-03`: always returns `0#64`, establishes
`RawSubArtStepOk := False` vacuously on `r = 1#64`). -/
@[expose] def cpcCheckSubArtSpec : Spec [i64, i64] [i64] :=
  fun (_workPtr, _stepPtr, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → False) →
      Q (r, ()) m

@[expose] noncomputable def cpcCheckSubDispatchSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepBase, pos, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubDispatchStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

/-- Mode-parameterized rule-dispatch contract for `cpc_dispatch_rule`, parameterized over rule
family `R : BitVec 64 → RawStepRulePred` so it composes with BOTH `cpc_replay_one_step` (`mode = 0`)
and `cpc_replay_one_step_ext` (`mode = 7`). -/
@[expose] def cpcDispatchRuleModeSpec (R : BitVec 64 → RawStepRulePred) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (s : StepRec) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagCtx (ModeWf modeFlags) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      c.steps[stepIdx.toNat]? = some s ∧
      RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c stepIdx.toNat pos.toNat ws ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m') →
        (r = 1#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' ∧
          ∀ opc premTerms,
            StepOp.ofUInt16? s.header.opc = some opc →
            opc ≠ .assume → opc ≠ .lemma → opc ≠ .push → opc ≠ .pop →
            rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
              s.prems.toList = some premTerms →
            R modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcReplayOneStepExtSpec (R : BitVec 64 → RawStepRulePred) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagCtx (ModeWf modeFlags) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c stepIdx.toNat pos.toNat ws ∧
      ReplayWorkInvExt modeFlags (R modeFlags) p c allNodes ws stepIdx.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (nextPos : BitVec 64) (m' : Mem 64),
        (nextPos = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m') →
        (nextPos ≠ 0#64 →
          ∃ ws' : CpcWork,
            RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
              p c (stepIdx.toNat + 1) nextPos.toNat ws' ∧
            ReplayWorkInvExt modeFlags (R modeFlags) p c allNodes ws' (stepIdx.toNat + 1) ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ F) m') →
        Q (nextPos, ()) m'

@[expose] def cpcReplayLoopExtSpec (R : BitVec 64 → RawStepRulePred) :
    Spec [i64, i64] [i64] :=
  fun (workPtr, modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (F : Mem 64 → Prop),
      RawDagCtx (ModeWf modeFlags) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 → RawProofOkExt modeFlags (R modeFlags) p c) →
        Q (r, ()) m'

@[expose] def cpcCheckPhase1CoreBytesSpec (R0 : RawStepRulePred) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (F : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            p.Wf ∧
            RawProofOk R0 p c) →
        Q (r, ()) m'

@[expose] def cpcCheckSundanceCoreBytesSpec (R7 : RawStepRulePred) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (F : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            Wire.DtDeclsWf p ∧
            RawProofOkExt 7#64 R7 p c) →
        Q (r, ()) m'

/-- 21-row specification table aligned 1-to-1 with `cpc_sub_cc_lfk_fns`. -/
@[expose] def subCcLfkSpecs : List SpecEntry :=
  [ ⟨"cpc_aux_rd32", [i64, i64], [i64], cpcAuxRd32Spec, true⟩
  , ⟨"cpc_aux_rd64", [i64, i64], [i64], cpcAuxRd64Spec, true⟩
  , ⟨"cpc_cert_aux_off", [i64], [i64], cpcCertAuxOffSpec, true⟩
  , ⟨"cpc_node_lit_base", [i64, i64, i32], [i64], cpcNodeLitBaseSpec, true⟩
  , ⟨"cpc_node_lit_bound", [i64, i64, i32], [i32], cpcNodeLitBoundSpec, true⟩
  , ⟨"cpc_sym_addr", [i64, i64, i32], [i64], cpcSymAddrSpec, true⟩
  , ⟨"cpc_eq_matches", [i64, i64, i32, i32, i32, i32], [i64], cpcEqMatchesSpec, true⟩
  , ⟨"cpc_lit_justifies_eq", [i64, i64, i32, i32, i32, i32], [i64], cpcLitJustifiesEqSpec, true⟩
  , ⟨"cpc_justify_eq", [i64, i64, i32, i32, i32], [i64], cpcJustifyEqSpec, true⟩
  , ⟨"cpc_check_sub_cc", [i64, i64], [i64], cpcCheckSubCcSpec, true⟩
  , ⟨"cpc_lin_mul_i64", [i64, i64], [i64], cpcLinMulI64Spec, true⟩
  , ⟨"cpc_lin_read_const", [i64, i64, i32, i64], [i64], cpcLinReadConstSpec, true⟩
  , ⟨"cpc_lin_accum_expr", [i64, i32, i64, i64, i64, i64], [i64], cpcLinAccumExprSpec, true⟩
  , ⟨"cpc_match_lfk_atom", [i64, i32, i64, i64, i64, i64], [i64], cpcMatchLfkAtomSpec, true⟩
  , ⟨"cpc_justify_lfk_hyp", [i64, i64, i64, i64, i64, i64], [i64], cpcJustifyLfkHypSpec, true⟩
  , ⟨"cpc_validate_vmap", [i64, i64, i64, i64, i64], [i64], cpcValidateVmapSpec, true⟩
  , ⟨"cpc_check_ord_edges", [i64, i64, i64, i64, i64, i64], [i64], cpcCheckOrdEdgesSpec, true⟩
  , ⟨"cpc_check_sub_lfk", [i64, i64, i64], [i64], cpcCheckSubLfkSpec, true⟩
  , ⟨"cpc_match_bb_path_bound", [i64, i64, i64, i64, i64], [i64], cpcMatchBbPathBoundSpec, true⟩
  , ⟨"cpc_check_bb_leaf", [i64, i64, i64, i64, i64, i64], [i64], cpcCheckBbLeafSpec, true⟩
  , ⟨"cpc_check_sub_lia_bb", [i64, i64], [i64], cpcCheckSubLiaBbSpec, true⟩
  ]

/-- 18-row specification table aligned 1-to-1 with `cpc_sub_bvp_lrat_fns`. -/
@[expose] def subBvpLratSpecs : List SpecEntry :=
  [ ⟨"cpc_bv_read_monom", [i64, i32, i64, i64, i64, i64], [i64], cpcBvReadMonomSpec, true⟩
  , ⟨"cpc_bv_accum_expr", [i64, i32, i64, i64, i64, i64], [i64], cpcBvAccumExprSpec, true⟩
  , ⟨"cpc_bv_neg_poly_acc", [i64, i64, i64, i64], [i64], cpcBvNegPolyAccSpec, true⟩
  , ⟨"cpc_bv_check_poly_match", [i64, i32, i64, i64, i64], [i64], cpcBvCheckPolyMatchSpec, true⟩
  , ⟨"cpc_bv_check_diff_eq", [i64, i64, i64, i64, i64], [i64], cpcBvCheckDiffEqSpec, true⟩
  , ⟨"cpc_bv_lit_matches_hyp", [i64, i32, i32, i64, i64, i64], [i64],
      cpcBvLitMatchesHypSpec, true⟩
  , ⟨"cpc_bv_justify_hyp", [i64, i64, i64, i64, i64], [i64], cpcBvJustifyHypSpec, true⟩
  , ⟨"cpc_bv_check_sop", [i64, i32, i64, i64, i64, i64], [i64], cpcBvCheckSopSpec, true⟩
  , ⟨"cpc_bv_match_goal_lit", [i64, i32, i32, i64, i64, i64], [i64],
      cpcBvMatchGoalLitSpec, true⟩
  , ⟨"cpc_bv_justify_goal", [i64, i64, i64, i64, i64], [i64], cpcBvJustifyGoalSpec, true⟩
  , ⟨"cpc_check_sub_bvp", [i64, i64], [i64], cpcCheckSubBvpSpec, true⟩
  , ⟨"cpc_lrat_is_ws", [i64], [i64], cpcLratIsWsSpec, true⟩
  , ⟨"cpc_lrat_skip_ws_comments", [i64, i64], [i64], cpcLratSkipWsCommentsSpec, true⟩
  , ⟨"cpc_lrat_parse_nat", [i64, i64, i64], [i64], cpcLratParseNatSpec, true⟩
  , ⟨"cpc_lrat_parse_clause", [i64, i64, i64, i64, i64, i64], [i64], cpcLratParseClauseSpec, true⟩
  , ⟨"cpc_lrat_lit_in_clause", [i64, i64, i64, i64, i32], [i64], cpcLratLitInClauseSpec, true⟩
  , ⟨"cpc_lrat_formula_entails_cl", [i64, i64, i64, i32], [i64],
      cpcLratFormulaEntailsClSpec, true⟩
  , ⟨"cpc_check_sub_lrat", [i64, i64], [i64], cpcCheckSubLratSpec, true⟩
  ]

/-- 16-row specification table aligned 1-to-1 with `cpc_sub_ac_crp_lia_fns`, parameterized by
`R : BitVec 64 → RawStepRulePred`. -/
@[expose] noncomputable def subAcCrpLiaSpecs (R : BitVec 64 → RawStepRulePred) : List SpecEntry :=
  [ ⟨"cpc_ac_op_sort_ok", [i32, i64, i64, i64], [i64], cpcAcOpSortOkSpec, true⟩
  , ⟨"cpc_ac_match_rpn", [i64, i64, i64, i64, i64, i32], [i64], cpcAcMatchRpnSpec, true⟩
  , ⟨"cpc_check_sub_ac", [i64, i64, i64], [i64], cpcCheckSubAcSpec, true⟩
  , ⟨"cpc_crp_const_matches", [i64, i64, i32, i64, i64], [i64], cpcCrpConstMatchesSpec, true⟩
  , ⟨"cpc_crp_match_rpn", [i64, i64, i64, i64, i64, i64], [i64], cpcCrpMatchRpnSpec, true⟩
  , ⟨"cpc_crp_lit_matches", [i64, i32, i32, i64, i64, i64], [i64], cpcCrpLitMatchesSpec, true⟩
  , ⟨"cpc_crp_justify_item", [i64, i64, i32, i64, i64, i64], [i64], cpcCrpJustifyItemSpec, true⟩
  , ⟨"cpc_check_sub_crp", [i64, i64, i64], [i64], cpcCheckSubCrpSpec, true⟩
  , ⟨"cpc_match_lia_cutsat_atom", [i64, i32, i64, i64, i64, i64], [i64],
      cpcMatchLiaCutsatAtomSpec, true⟩
  , ⟨"cpc_justify_lia_cutsat_hyp", [i64, i64, i64, i64, i64, i64], [i64],
      cpcJustifyLiaCutsatHypSpec, true⟩
  , ⟨"cpc_check_sub_lia_cutsat", [i64, i64], [i64], cpcCheckSubLiaCutsatSpec, true⟩
  , ⟨"cpc_check_sub_art", [i64, i64], [i64], cpcCheckSubArtSpec, true⟩
  , ⟨"cpc_check_sub_dispatch", [i64, i64, i64, i64], [i64], cpcCheckSubDispatchSpec, true⟩
  , ⟨"cpc_dispatch_rule", [i64, i64, i64, i32, i64], [i64], cpcDispatchRuleModeSpec R, true⟩
  , ⟨"cpc_replay_one_step_ext", [i64, i64, i64, i32, i64], [i64],
      cpcReplayOneStepExtSpec R, true⟩
  , ⟨"cpc_replay_loop_ext", [i64, i64], [i64], cpcReplayLoopExtSpec R, true⟩
  ]

/-- 2-row specification table aligned 1-to-1 with `Entry.cpc_core_entry_fns`. -/
@[expose] def coreEntrySpecs (R : BitVec 64 → RawStepRulePred) : List SpecEntry :=
  [ ⟨"cpc_check_phase1_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckPhase1CoreBytesSpec (R 0#64), true⟩
  , ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckSundanceCoreBytesSpec (R 7#64), true⟩
  ]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
