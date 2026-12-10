/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatchPreds
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray

/-!
# Shared CPC/Sundance Theory-of-Arrays Rule Specifications (`Cpc.CheckCore.Spec.RulesArray`)

100% theorem-free `[P-Spec]`-pure syntactic rule predicates and FrameCalc `Spec` contracts (`≤ 12`
conjuncts per `pre`/`post`, `0` `Model`/`Proof` imports) for all 14 functions in
`Cpc.CheckCore.Src.RulesArray`, covering all four `CPC1` Theory-of-Arrays step opcodes
(`0x00B0..0x00B3`: `arraysReadOverWrite`, `arraysReadOverWriteContra`, `arraysReadOverWrite1`
including `constArray` collapse and `select`/`store`/`constArray` congruence, and `arraysExt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

public section

/-! ## 1. Pure `DagView` Structural Descriptors for `0x00B0..0x00B3` -/

/-- `selTid` is a canonical `NodeOp.arraySelect` (`ArityCode.inline2`) node `select(arrTid, idxTid)`
in `d : DagView` (`PROB ‖ CERT.NODEX`). -/
@[expose] def DagIsSelectNode (d : DagView) (selTid arrTid idxTid : TermId) : Prop :=
  ∃ nr : NodeRec,
    selTid.toNat < d.nNodes ∧
    d.nodeRec? selTid.toNat = some nr ∧
    nr.ar = .inline2 ∧ nr.op = NodeOp.arraySelect.toUInt16 ∧
    nr.a0 = arrTid ∧ nr.a1 = idxTid

/-- `storeTid` is a canonical `NodeOp.arrayStore` (`ArityCode.pooled`, `a1 = 3`) node
`store(baseTid, idxTid, valTid)` in `d : DagView`. -/
@[expose] def DagIsStoreNode (d : DagView) (storeTid baseTid idxTid valTid : TermId) : Prop :=
  ∃ nr : NodeRec,
    storeTid.toNat < d.nNodes ∧
    d.nodeRec? storeTid.toNat = some nr ∧
    nr.ar = .pooled ∧ nr.op = NodeOp.arrayStore.toUInt16 ∧ nr.a1.toNat = 3 ∧
    (d.poolForNode storeTid.toNat)[nr.a0.toNat]? = some baseTid ∧
    (d.poolForNode storeTid.toNat)[nr.a0.toNat + 1]? = some idxTid ∧
    (d.poolForNode storeTid.toNat)[nr.a0.toNat + 2]? = some valTid

/-- `constTid` is a canonical `NodeOp.arrayConst` (`ArityCode.inline1`) node
`((as const ...) valTid)` in `d : DagView`. -/
@[expose] def DagIsConstArrayNode (d : DagView) (constTid valTid : TermId) : Prop :=
  ∃ nr : NodeRec,
    constTid.toNat < d.nNodes ∧
    d.nodeRec? constTid.toNat = some nr ∧
    nr.ar = .inline1 ∧ nr.op = NodeOp.arrayConst.toUInt16 ∧
    nr.a0 = valTid

/-- `diffTid` is a canonical `NodeOp.arrayDeqDiff` (`ArityCode.inline2`) Skolem witness node
`arrayDeqDiff(aTid, bTid)` in `d : DagView`. -/
@[expose] def DagIsDeqDiffNode (d : DagView) (diffTid aTid bTid : TermId) : Prop :=
  ∃ nr : NodeRec,
    diffTid.toNat < d.nNodes ∧
    d.nodeRec? diffTid.toNat = some nr ∧
    nr.ar = .inline2 ∧ nr.op = NodeOp.arrayDeqDiff.toUInt16 ∧
    nr.a0 = aTid ∧ nr.a1 = bTid

/-- Step-clause equality/disequality justification (`cpc_arr_justify_eq == 1`), extending
`DagClauseJustifies` (`cpc_justify_eq`) with top-level `IMPLIES(hyp, rhs)` conclusion unwrapping. -/
@[expose] def DagArrJustifiesEq (d : DagView) (premTerms : List TermId)
    (concl t1 t2 : TermId) (isDiseq : Bool) : Prop :=
  DagClauseJustifies d premTerms concl
    (fun ft => subLitJustifiesEqB d ft t1 t2 isDiseq = true)
    (fun ct => subLitJustifiesEqB d ct t1 t2 (!isDiseq) = true) ∨
  ∃ cnr : NodeRec,
    d.nodeRec? concl.toNat = some cnr ∧
    cnr.ar = .inline2 ∧
    cnr.op = NodeOp.implies.toUInt16 ∧
    (subLitJustifiesEqB d cnr.a0.toNat t1 t2 isDiseq = true ∨
     DagOrHasDisjunct d
       (fun ct => subLitJustifiesEqB d ct t1 t2 (!isDiseq) = true) cnr.a1.toNat)

/-- Syntactic or clause-justified term equality (`cpc_arr_eq_or_just == 1`). -/
@[expose] def DagArrEqOrJust (d : DagView) (premTerms : List TermId)
    (concl t1 t2 : TermId) : Prop :=
  t1 = t2 ∨ DagArrJustifiesEq d premTerms concl t1 t2 false

/-- Directional `0x00B2` (`arraysReadOverWrite1`) validity for oriented pair `(t1, t2)`:
ROW1 (`select(store(a, i, v), j) = v`), `constArray` read collapse (`select(const(v), i) = v`),
or `select` / `constArray` / `store` congruence at matching `sortId`. -/
@[expose] def DagArrRow1DirOk (d : DagView) (premTerms : List TermId)
    (concl t1 t2 : TermId) : Prop :=
  t1.toNat < d.nNodes ∧ t2.toNat < d.nNodes ∧
  DagArrJustifiesEq d premTerms concl t1 t2 true ∧
  ((∃ arr1 idx1 base stIdx : TermId,
      DagIsSelectNode d t1 arr1 idx1 ∧
      DagIsStoreNode d arr1 base stIdx t2 ∧
      DagArrEqOrJust d premTerms concl stIdx idx1) ∨
   (∃ arr1 idx1 : TermId,
      DagIsSelectNode d t1 arr1 idx1 ∧
      DagIsConstArrayNode d arr1 t2) ∨
   (∃ (arr1 idx1 arr2 idx2 : TermId) (an1 an2 : NodeRec),
      DagIsSelectNode d t1 arr1 idx1 ∧
      DagIsSelectNode d t2 arr2 idx2 ∧
      d.nodeRec? arr1.toNat = some an1 ∧
      d.nodeRec? arr2.toNat = some an2 ∧
      an1.sortId = an2.sortId ∧
      DagArrEqOrJust d premTerms concl arr1 arr2 ∧
      DagArrEqOrJust d premTerms concl idx1 idx2) ∨
   (∃ (cv1 cv2 : TermId) (n1 n2 : NodeRec),
      DagIsConstArrayNode d t1 cv1 ∧
      DagIsConstArrayNode d t2 cv2 ∧
      d.nodeRec? t1.toNat = some n1 ∧
      d.nodeRec? t2.toNat = some n2 ∧
      n1.sortId = n2.sortId ∧
      DagArrEqOrJust d premTerms concl cv1 cv2) ∨
   (∃ (b1 i1 v1 b2 i2 v2 : TermId) (n1 n2 : NodeRec),
      DagIsStoreNode d t1 b1 i1 v1 ∧
      DagIsStoreNode d t2 b2 i2 v2 ∧
      d.nodeRec? t1.toNat = some n1 ∧
      d.nodeRec? t2.toNat = some n2 ∧
      n1.sortId = n2.sortId ∧
      DagArrEqOrJust d premTerms concl b1 b2 ∧
      DagArrEqOrJust d premTerms concl i1 i2 ∧
      DagArrEqOrJust d premTerms concl v1 v2))

/-- Structural ROW2 select-pair match (`cpc_arr_match_row2_dir == 1`):
`wTid = select(store(baseTid, iTid, valTid), jTid)` and `rTid = select(baseTid, jTid)`. -/
@[expose] def DagArrMatchRow2Dir (d : DagView) (wTid rTid : TermId) : Prop :=
  ∃ (wnr snr : NodeRec) (baseTid iTid valTid : TermId),
    wTid.toNat < d.nNodes ∧ rTid.toNat < d.nNodes ∧
    d.nodeRec? wTid.toNat = some wnr ∧
    wnr.ar = .inline2 ∧ wnr.op = NodeOp.arraySelect.toUInt16 ∧
    wnr.a0.toNat < d.nNodes ∧
    d.nodeRec? wnr.a0.toNat = some snr ∧
    snr.ar = .pooled ∧ snr.op = NodeOp.arrayStore.toUInt16 ∧ snr.a1.toNat = 3 ∧
    (d.poolForNode wnr.a0.toNat)[snr.a0.toNat]? = some baseTid ∧
    (d.poolForNode wnr.a0.toNat)[snr.a0.toNat + 1]? = some iTid ∧
    (d.poolForNode wnr.a0.toNat)[snr.a0.toNat + 2]? = some valTid ∧
    DagIsSelectNode d rTid baseTid wnr.a1

/-- Full ROW2 / ROW-contra step validity (`0x00B0`, `0x00B1`, `cpc_arr_verify_row2 == 1`). -/
@[expose] def DagArrRow2Ok (d : DagView) (premTerms : List TermId)
    (concl selW selR : TermId) : Prop :=
  ∃ storeTid baseTid iTid jTid valTid : TermId,
    DagIsSelectNode d selW storeTid jTid ∧
    DagIsStoreNode d storeTid baseTid iTid valTid ∧
    DagIsSelectNode d selR baseTid jTid ∧
    DagArrJustifiesEq d premTerms concl iTid jTid true ∧
    DagArrJustifiesEq d premTerms concl selW selR true

/-- Full array extensionality step validity (`0x00B3`, `cpc_arr_verify_ext == 1`). -/
@[expose] def DagArrExtOk (d : DagView) (premTerms : List TermId)
    (concl saTid sbTid : TermId) : Prop :=
  ∃ aTid bTid kTid : TermId,
    DagIsSelectNode d saTid aTid kTid ∧
    DagIsSelectNode d sbTid bTid kTid ∧
    DagIsDeqDiffNode d kTid aTid bTid ∧
    DagArrJustifiesEq d premTerms concl aTid bTid true ∧
    DagArrJustifiesEq d premTerms concl saTid sbTid false

/-- Complete syntactic validity predicate for all four Theory-of-Arrays proof rules
(`0x00B0..0x00B3`) verified by `cpc_check_array`. -/
@[expose] def RawArrayStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    let opc := step.header.opc
    let concl := step.header.concl
    step.header.flags = stepFlagNone ∧
    concl.toNat < d.nNodes ∧
    ((opc = StepOp.arraysReadOverWrite1.toUInt16 ∧
        ∃ t1 t2 : TermId, DagArrRow1DirOk d premTerms concl t1 t2) ∨
     ((opc = StepOp.arraysReadOverWrite.toUInt16 ∨
       opc = StepOp.arraysReadOverWriteContra.toUInt16) ∧
        ∃ selW selR : TermId, DagArrRow2Ok d premTerms concl selW selR) ∨
     (opc = StepOp.arraysExt.toUInt16 ∧
        ∃ saTid sbTid : TermId, DagArrExtOk d premTerms concl saTid sbTid))

/-! ## 2. FrameCalc `Spec` Contracts for All 14 Functions in `Cpc.CheckCore.Src.RulesArray` -/

@[expose] def cpcArrOrHasLitSpec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, cur, t1, t2, isDiseq, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      cur.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagOrHasDisjunct ⟨p, c⟩
            (fun ct =>
              subLitJustifiesEqB ⟨p, c⟩ ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
                (isDiseq != 0#32) = true)
            cur.toNat) →
        Q (r, ()) m

@[expose] def cpcArrJustifyEqSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (workPtr, stepPtr, t1, t2, isDiseq, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagArrJustifiesEq ⟨p, c⟩ premTerms s.header.concl
            (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (isDiseq != 0#32)) →
        Q (r, ()) m

@[expose] def cpcArrEqOrJustSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (workPtr, stepPtr, t1, t2, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagArrEqOrJust ⟨p, c⟩ premTerms s.header.concl
            (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)) →
        Q (r, ()) m

@[expose] def cpcArrFindPosEqSpec : Spec [i64, i64, i32] [i32] :=
  fun (in0Ptr, certPtr, concl, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      concl.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 32, Q (r, ()) m

@[expose] def cpcArrVerifyRow1DirSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (workPtr, stepPtr, t1, t2, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagArrRow1DirOk ⟨p, c⟩ premTerms s.header.concl
            (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)) →
        Q (r, ()) m

@[expose] def cpcArrCheckRow1Spec : Spec [i64, i64, i32] [i64] :=
  fun (workPtr, stepPtr, concl, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      concl = s.header.concl.toBitVec ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          ∃ t1 t2 : TermId, DagArrRow1DirOk ⟨p, c⟩ premTerms s.header.concl t1 t2) →
        Q (r, ()) m

@[expose] def cpcArrMatchRow2DirSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, wTid, rTid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      wTid.toNat < p.nodes.size + c.nodesX.size ∧
      rTid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagArrMatchRow2Dir ⟨p, c⟩ (UInt32.ofBitVec wTid) (UInt32.ofBitVec rTid)) →
        Q (r, ()) m

@[expose] def cpcArrTryRow2LitSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, litTid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      litTid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

@[expose] def cpcArrFindRow2CandSpec : Spec [i64, i64, i32] [i64] :=
  fun (workPtr, stepPtr, concl, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      concl = s.header.concl.toBitVec ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

@[expose] def cpcArrVerifyRow2Spec : Spec [i64, i64, i32, i32] [i64] :=
  fun (workPtr, stepPtr, selW, selR, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagArrRow2Ok ⟨p, c⟩ premTerms s.header.concl
            (UInt32.ofBitVec selW) (UInt32.ofBitVec selR)) →
        Q (r, ()) m

@[expose] def cpcArrTryExtLitSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, litTid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      litTid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

@[expose] def cpcArrFindExtCandSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, concl, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      concl.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

@[expose] def cpcArrVerifyExtSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (workPtr, stepPtr, saTid, sbTid, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagArrExtOk ⟨p, c⟩ premTerms s.header.concl
            (UInt32.ofBitVec saTid) (UInt32.ofBitVec sbTid)) →
        Q (r, ()) m

@[expose] def cpcCheckArraySpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepBase, pos, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawArrayStepOk p c s premTerms) →
        Q (r, ()) m

/-- 14-row specification table aligned 1-to-1 with `cpc_rules_array_fns`. -/
@[expose] def rulesArraySpecs : List SpecEntry :=
  [ ⟨"cpc_arr_or_has_lit", [i64, i64, i32, i32, i32, i32], [i64], cpcArrOrHasLitSpec, true⟩
  , ⟨"cpc_arr_justify_eq", [i64, i64, i32, i32, i32], [i64], cpcArrJustifyEqSpec, true⟩
  , ⟨"cpc_arr_eq_or_just", [i64, i64, i32, i32], [i64], cpcArrEqOrJustSpec, true⟩
  , ⟨"cpc_arr_find_pos_eq", [i64, i64, i32], [i32], cpcArrFindPosEqSpec, true⟩
  , ⟨"cpc_arr_verify_row1_dir", [i64, i64, i32, i32], [i64], cpcArrVerifyRow1DirSpec, true⟩
  , ⟨"cpc_arr_check_row1", [i64, i64, i32], [i64], cpcArrCheckRow1Spec, true⟩
  , ⟨"cpc_arr_match_row2_dir", [i64, i64, i32, i32], [i64], cpcArrMatchRow2DirSpec, true⟩
  , ⟨"cpc_arr_try_row2_lit", [i64, i64, i32], [i64], cpcArrTryRow2LitSpec, true⟩
  , ⟨"cpc_arr_find_row2_cand", [i64, i64, i32], [i64], cpcArrFindRow2CandSpec, true⟩
  , ⟨"cpc_arr_verify_row2", [i64, i64, i32, i32], [i64], cpcArrVerifyRow2Spec, true⟩
  , ⟨"cpc_arr_try_ext_lit", [i64, i64, i32], [i64], cpcArrTryExtLitSpec, true⟩
  , ⟨"cpc_arr_find_ext_cand", [i64, i64, i32], [i64], cpcArrFindExtCandSpec, true⟩
  , ⟨"cpc_arr_verify_ext", [i64, i64, i32, i32], [i64], cpcArrVerifyExtSpec, true⟩
  , ⟨"cpc_check_array", [i64, i64, i64], [i64], cpcCheckArraySpec, true⟩
  ]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
