/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatchPreds
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program

/-!
# Shared `SubCcLfk` & `SubBvpLrat` Specifications (`Cpc.CheckCore.Spec.SubDispatchCcBvp`)

100% theorem-free `[P-Spec]`-pure FrameCalc `Spec` contracts (`≤ 12` conjuncts per `pre`/`post`,
`0` `Model`/`Proof` imports) for all 39 C0 functions across:
- `Cpc.CheckCore.Src.SubCcLfk` (`21` functions: `CC01`, `LFK1`/`ORD1`, `LIA` B&B)
- `Cpc.CheckCore.Src.SubBvpLrat` (`18` functions: `BVP1` 64-bit, `subLrat`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

open Std.Internal.Sat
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
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-! ## 1. FrameCalc `Spec` Contracts for `SubCcLfk` (21 Functions) -/

@[expose] def cpcAuxRd32Spec : Spec [i64, i64] [i64] :=
  fun (subBase, byteOff, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseByte : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 baseByte ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseByte + byteOff.toNat + 4 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (auxRd32 bs (baseByte + byteOff.toNat), ()) m

@[expose] def cpcAuxRd64Spec : Spec [i64, i64] [i64] :=
  fun (subBase, byteOff, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseByte : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 baseByte ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseByte + byteOff.toNat + 8 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (auxRd64 bs (baseByte + byteOff.toNat), ()) m

@[expose] def cpcCertAuxOffSpec : Spec [i64] [i64] :=
  fun (certPtr, ()) m Q _ =>
    ∃ (cert : List UInt8) (R : Mem 64 → Prop),
      RawCertFramed cert ∧
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      (bytes certPtr cert ⋆ R) m ∧
      Q (BitVec.ofNat 64 (certHdrAt cert).toWire.layout.auxOff, ()) m

@[expose] def cpcNodeLitBaseSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      Q (if nid.toNat < ph.nNodes.toNat then
           in0Ptr + BitVec.ofNat 64 ph.layout.litOff
         else
           certPtr + BitVec.ofNat 64 ch.layout.litXOff, ()) m

@[expose] def cpcNodeLitBoundSpec : Spec [i64, i64, i32] [i32] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      Q (if nid.toNat < ph.nNodes.toNat then ph.nLit.toBitVec else ch.nLitX.toBitVec, ()) m

@[expose] def cpcSymAddrSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, symId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      symId.toNat < rawSymBound true in0 cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      Q (if symId.toNat < ph.nSyms.toNat then
           in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.nSorts.toNat + symId.toNat))
         else
           certPtr + BitVec.ofNat 64
             (64 + 16 * (ch.nSortsX.toNat + (symId.toNat - ph.nSyms.toNat))), ()) m

@[expose] def cpcEqMatchesSpec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, t1, t2, wantOp, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      wantOp.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (UInt16.ofNat wantOp.toNat) then 1#64 else 0#64, ()) m

@[expose] def cpcLitJustifiesEqSpec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, t1, t2, isDiseq, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if subLitJustifiesEqB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (isDiseq != 0#32) then 1#64 else 0#64, ()) m

@[expose] def cpcJustifyEqSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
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
          let b := isDiseq != 0#32
          DagClauseJustifies ⟨p, c⟩ premTerms s.header.concl
            (fun ft =>
              subLitJustifiesEqB ⟨p, c⟩ ft (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) b = true)
            (fun ct =>
              subLitJustifiesEqB ⟨p, c⟩ ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (!b) =
                true)) →
        Q (r, ()) m

@[expose] def cpcCheckSubCcSpec : Spec [i64, i64] [i64] :=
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
        (r = 1#64 → RawSubCcStepOk p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcLinMulI64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((r &&& 1#64) = 1#64 →
        let pv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
        (-0x10000000000000 < pv) ∧ pv < 0x10000000000000 ∧
        (r >>> 1).toNat < 0x20000000000000 ∧
        pv = a.toInt * b.toInt) →
      Q (r, ()) m

@[expose] def cpcLinReadConstSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, tid, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      arithSort.toNat ≤ 1 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        ((r &&& 1#64) = 1#64 →
          let cv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
          (-0x10000000000000 < cv) ∧ cv < 0x10000000000000 ∧
          (r >>> 1).toNat < 0x20000000000000 ∧
          (if arithSort = 0#64 then
            d.nodeSortExt tid.toNat = .int ∧ ∀ ival, IsIntHom d ival → ival tid.toNat = cv
          else
            (d.nodeSortExt tid.toNat = .int ∧ ∀ ival, IsIntHom d ival → ival tid.toNat = cv) ∨
            (d.nodeSortExt tid.toNat = .real ∧
              ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
                IsRealHom d ival rval → rval tid.toNat = RealField.ofInt cv))) →
        Q (r, ()) m

@[expose] def cpcLinScaleConstSpec : Spec [i64, i64, i32, i64, i64] [i64] :=
  fun (in0Ptr, certPtr, tid, sc, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      arithSort.toNat ≤ 1 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        ((r &&& 1#64) = 1#64 →
          let pv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
          (-0x10000000000000 < pv) ∧ pv < 0x10000000000000 ∧
          (r >>> 1).toNat < 0x20000000000000 ∧
          (if arithSort = 0#64 then
            d.nodeSortExt tid.toNat = .int ∧
              ∀ ival, IsIntHom d ival → sc.toInt * ival tid.toNat = pv
          else
            (d.nodeSortExt tid.toNat = .int ∧
              ∀ ival, IsIntHom d ival → sc.toInt * ival tid.toNat = pv) ∨
            (d.nodeSortExt tid.toNat = .real ∧
              ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
                IsRealHom d ival rval →
                RealField.ofInt sc.toInt * rval tid.toNat = RealField.ofInt pv))) →
        Q (r, ()) m

@[expose] def cpcLinConstDenSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ (1 ≤ r.toNat ∧ r.toNat < 0x04000000)) →
        Q (r, ()) m

@[expose] def cpcLinExprLcmSpec : Spec [i64, i32, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, vmapPtr, nVarsBv, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let nVars := nVarsBv.toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧
      rootTid.toNat < d.nNodes ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      scratchPtr.toNat ≥ workPtr.toNat ∧
      scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ (1 ≤ r.toNat ∧ r.toNat < 0x04000000)) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region scratchPtr scrLen ⋆ F) m' →
        Q (r, ()) m'

/-- Dirty-trail coverage invariant for fast-mode `SubCcLfk`: whenever `ovf = 0`, every nonzero
variable slot `1 ≤ v < accWs.length` appears in `dirtyWs[0 ..< nDirty)`. -/
@[expose] def LfkDirtyCovers (accWs : List (BitVec 64)) (dirtyWs : List (BitVec 32))
    (nDirty ovf : Nat) : Prop :=
  ovf = 0 →
    ∀ v, 1 ≤ v → v < accWs.length → accWs.getD v 0#64 ≠ 0#64 →
      ∃ i < nDirty, (dirtyWs.getD i 0#32).toNat = v

/-- Spatial layout of the fast-mode `SubCcLfk` scratch buffer at `fscr`:
`fhdr[4]` (`32 B`), `dirty[256]` (`1024 B`), `ht[htCap]` (`4 * htCap B`),
`acc[nVars]` (`8 * nVars B`), and trailing stack `region` (`remBytes B`). -/
@[expose] def LfkFastScrAt (fscr : BitVec 64) (nVars htCap nDirty ovf remBytes : Nat)
    (dirtyWs htWs : List (BitVec 32)) (accWs : List (BitVec 64)) : Mem 64 → Prop :=
  let accOff := 1056 + 4 * htCap
  array (t := i64) fscr
    [BitVec.ofNat 64 nDirty, BitVec.ofNat 64 ovf,
     BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 accOff] ⋆
  array (t := i32) (fscr + 32#64) dirtyWs ⋆
  array (t := i32) (fscr + 1056#64) htWs ⋆
  array (t := i64) (fscr + BitVec.ofNat 64 accOff) accWs ⋆
  region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) remBytes

/-- Pure size and alignment bounds for `LfkFastScrAt`. -/
@[expose] def LfkFastScrWf (workPtr workLen fscr : BitVec 64)
    (nVars htCap nDirty ovf remBytes : Nat)
    (dirtyWs htWs : List (BitVec 32)) (accWs : List (BitVec 64)) : Prop :=
  16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧
  nDirty ≤ 256 ∧ ovf ≤ 1 ∧
  dirtyWs.length = 256 ∧ htWs.length = htCap ∧ accWs.length = nVars ∧
  fscr.toNat ≥ workPtr.toNat ∧
  fscr.toNat + (1056 + 4 * htCap + 8 * nVars) + remBytes = workPtr.toNat + workLen.toNat

/-- Clean (`nDirty = 0`, `ovf = 0`, all-zero `acc`) fast-mode scratch predicate, existentially
quantifying `dirtyWs` and `accWs` while fixing read-only `htWs` and layout `(htCap, remBytes)`. -/
@[expose] def LfkFastReady (fscr : BitVec 64) (nVars htCap remBytes : Nat)
    (htWs : List (BitVec 32)) : Mem 64 → Prop :=
  fun m => ∃ (dirtyWs : List (BitVec 32)) (accWs : List (BitVec 64)),
    dirtyWs.length = 256 ∧ accWs.length = nVars ∧
    (∀ i < nVars, accWs.getD i 0#64 = 0#64) ∧
    LfkFastScrAt fscr nVars htCap 0 0 remBytes dirtyWs htWs accWs m

/-- Pure layout bounds for `LfkFastReady`. -/
@[expose] def LfkFastReadyWf (workPtr workLen fscr : BitVec 64)
    (nVars htCap remBytes : Nat) (htWs : List (BitVec 32)) : Prop :=
  16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧
  htWs.length = htCap ∧ 64 ≤ remBytes ∧
  fscr.toNat ≥ workPtr.toNat ∧
  fscr.toNat + (1056 + 4 * htCap + 8 * nVars) + remBytes = workPtr.toNat + workLen.toNat

@[expose] def cpcLinAccumExprSlowSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff : Nat) (accWs : List (BitVec 64)) (remBytes : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := ((nvAndSort >>> 32) &&& 1#64).toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      rootTid.toNat < d.nNodes ∧
      (if arithSort = 0 then d.nodeSortExt rootTid.toNat = .int
       else d.nodeSortExt rootTid.toNat = .int ∨ d.nodeSortExt rootTid.toNat = .real) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      accWs.length = nVars ∧
      (∀ w ∈ accWs, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
      scratchPtr.toNat ≥ workPtr.toNat ∧
      scratchPtr.toNat + 8 * nVars + remBytes = workPtr.toNat + workLen.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        array (t := i64) scratchPtr accWs ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) remBytes ⋆ F) m ∧
      ∀ (r : BitVec 64) (accWs' : List (BitVec 64)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        accWs'.length = nVars →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          array (t := i64) scratchPtr accWs' ⋆
          region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) remBytes ⋆ F) m' →
        (r = 1#64 →
          (∀ w ∈ accWs', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          (if arithSort = 0 then
            ∀ ival, IsIntHom d ival →
              linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                (accWs'.map BitVec.toInt) =
                linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                  (accWs.map BitVec.toInt) + scale.toInt * ival rootTid.toNat
          else
            ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
              IsRealHom d ival rval →
              let nval (tid : Nat) : R :=
                if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
              linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                (accWs'.map BitVec.toInt) =
                linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                  (accWs.map BitVec.toInt) +
                  RealField.ofInt scale.toInt * nval rootTid.toNat)) →
        Q (r, ()) m'

@[expose] def cpcLinAccumExprFastSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff htCap nDirty ovf remBytes : Nat)
      (dirtyWs htWs : List (BitVec 32)) (accWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := ((nvAndSort >>> 32) &&& 1#64).toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      rootTid.toNat < d.nNodes ∧
      (if arithSort = 0 then d.nodeSortExt rootTid.toNat = .int
       else d.nodeSortExt rootTid.toNat = .int ∨ d.nodeSortExt rootTid.toNat = .real) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      LfkFastScrWf workPtr workLen scratchPtr nVars htCap nDirty ovf remBytes dirtyWs htWs accWs ∧
      LfkDirtyCovers accWs dirtyWs nDirty ovf ∧
      (∀ w ∈ accWs, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        LfkFastScrAt scratchPtr nVars htCap nDirty ovf remBytes dirtyWs htWs accWs ⋆ F) m ∧
      ∀ (r : BitVec 64) (nDirty' ovf' : Nat) (dirtyWs' : List (BitVec 32))
        (accWs' : List (BitVec 64)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        nDirty' ≤ 256 → ovf' ≤ 1 → dirtyWs'.length = 256 → accWs'.length = nVars →
        LfkDirtyCovers accWs' dirtyWs' nDirty' ovf' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          LfkFastScrAt scratchPtr nVars htCap nDirty' ovf' remBytes dirtyWs' htWs accWs' ⋆ F) m' →
        (r = 1#64 →
          (∀ w ∈ accWs', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          (if arithSort = 0 then
            ∀ ival, IsIntHom d ival →
              linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                (accWs'.map BitVec.toInt) =
                linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                  (accWs.map BitVec.toInt) + scale.toInt * ival rootTid.toNat
          else
            ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
              IsRealHom d ival rval →
              let nval (tid : Nat) : R :=
                if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
              linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                (accWs'.map BitVec.toInt) =
                linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                  (accWs.map BitVec.toInt) +
                  RealField.ofInt scale.toInt * nval rootTid.toNat)) →
        Q (r, ()) m'

@[expose] def cpcLinAccumExprSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m Q X =>
    if ((nvAndSort >>> 33) &&& 1#64) = 0#64 then
      cpcLinAccumExprSlowSpec (workPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m Q X
    else
      cpcLinAccumExprFastSpec (workPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m Q X

@[expose] def cpcMatchLfkAtomSlowSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (scrLen : Nat) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let neg := (negAndSort &&& 1#64) != 0#64
      let arithSort := ((negAndSort >>> 1) &&& 1#64).toNat
      let nVars := (negAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧
      atomTid.toNat < d.nNodes ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧
          R_hyp = bytes hypPtr hypBs ∧
          scratchPtr.toNat ≥ workPtr.toNat ∧
          8 * nVars + 64 ≤ scrLen ∧
          scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length ∧
          scratchPtr.toNat ≥ workPtr.toNat ∧
          8 * nVars + 64 ≤ scrLen ∧
          scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h) →
        Q (r, ()) m'

@[expose] def cpcMatchLfkAtomFastSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (htCap remBytes : Nat) (htWs : List (BitVec 32)) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let neg := (negAndSort &&& 1#64) != 0#64
      let arithSort := ((negAndSort >>> 1) &&& 1#64).toNat
      let nVars := (negAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧
      atomTid.toNat < d.nNodes ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      LfkFastReadyWf workPtr workLen scratchPtr nVars htCap remBytes htWs ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ LfkFastReady scratchPtr nVars htCap remBytes htWs ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          R_hyp ⋆ LfkFastReady scratchPtr nVars htCap remBytes htWs ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h) →
        Q (r, ()) m'

@[expose] def cpcMatchLfkAtomSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m Q X =>
    if ((negAndSort >>> 2) &&& 1#64) = 0#64 then
      cpcMatchLfkAtomSlowSpec (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m Q X
    else
      cpcMatchLfkAtomFastSpec (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m Q X

@[expose] def cpcJustifyLfkHypSlowSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (scrLen : Nat) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := ((nvAndSort >>> 32) &&& 1#64).toNat
      let auxOff := c.header.layout.auxOff
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      8 * nVars + 64 ≤ scrLen ∧
      scratchPtr.toNat ≥ workPtr.toNat + wl.scratchOff ∧
      scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        R_hyp ⋆ region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagLinHypJustified d premTerms s.header.concl arithSort vmapTids h) →
        Q (r, ()) m'

@[expose] def cpcJustifyLfkHypFastSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (htCap remBytes : Nat) (htWs : List (BitVec 32)) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := ((nvAndSort >>> 32) &&& 1#64).toNat
      let auxOff := c.header.layout.auxOff
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      LfkFastReadyWf workPtr workLen scratchPtr nVars htCap remBytes htWs ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        R_hyp ⋆ LfkFastReady scratchPtr nVars htCap remBytes htWs ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ LfkFastReady scratchPtr nVars htCap remBytes htWs ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagLinHypJustified d premTerms s.header.concl arithSort vmapTids h) →
        Q (r, ()) m'

@[expose] def cpcJustifyLfkHypSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q X =>
    if ((nvAndSort >>> 33) &&& 1#64) = 0#64 then
      cpcJustifyLfkHypSlowSpec (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q X
    else
      cpcJustifyLfkHypFastSpec (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q X

@[expose] def cpcValidateVmapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, vmapPtr, nVars, startIdx, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState) (vmapOff : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      startIdx.toNat ≤ nVars.toNat ∧ nVars.toNat ≤ 0x04000001 ∧ arithSort.toNat ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) startIdx.toNat
              (nVars.toNat - startIdx.toNat),
            vt.toNat < d.nNodes ∧
            (if arithSort = 0#64 then d.nodeSortExt vt.toNat = .int
             else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real)) →
        Q (r, ()) m

@[expose] def cpcCheckOrdEdgesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, ordPtr, vmapPtr, nvAndSort, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (ordOff vmapOff : Nat) (ordWs : List (BitVec 64)) (scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := (nvAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      let nEdges := (ordWs.getD 1 0#64).toNat
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 0x04000000 ∧ arithSort ≤ 1 ∧ nEdges ≤ 0x04000000 ∧
      ordPtr = certPtr + BitVec.ofNat 64 (auxOff + ordOff) ∧
      ordWs.length = 2 + 2 * nEdges ∧
      auxOff + ordOff + 8 * ordWs.length ≤ cert.length ∧
      bytesOf (t := i64) ordWs = (cert.drop (auxOff + ordOff)).take (8 * ordWs.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (nVars + 2) ≤ cert.length ∧
      scratchPtr = workPtr + BitVec.ofNat 64 wl.scratchOff ∧
      scrLen = workLen.toNat - wl.scratchOff ∧
      8 * (nVars + 1) + 128 ≤ scrLen ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl scrLen ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl scrLen ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 nVars
          ∀ e ∈ Linarith.decodeEdges ordWs 2 nEdges,
            e.u < nVars ∧ e.v < nVars ∧
            DagLinHypJustified d premTerms s.header.concl arithSort vmapTids
              ⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩) →
        Q (r, ()) m'

@[expose] def cpcCheckSubLfkSpec : Spec [i64, i64, i64] [i64] :=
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
        (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcMatchBbPathBoundSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pathPtr, depth, vmapPtr, nVars, hypPtr, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (vmapOff hypOff : Nat)
      (hypBs : List UInt8) (h : Linarith.LinHyp)
      (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool)) (F : Mem 64 → Prop),
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      pathPtr.toNat + 8 * pathWs.length < 2 ^ 64 ∧
      depth.toNat ≤ 32 ∧ 3 * depth.toNat ≤ pathWs.length ∧
      0 < nVars.toNat ∧ nVars.toNat ≤ 0x04000000 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧
      hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      hypOff + hypBs.length ≤ cert.length ∧
      hypBs = (cert.drop hypOff).take hypBs.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      path = ((List.range depth.toNat).map fun i =>
        ((pathWs.getD (3 * i) 0#64).toNat,
         (pathWs.getD (3 * i + 1) 0#64).toInt,
         (pathWs.getD (3 * i + 2) 0#64) != 0#64)) ∧
      (∀ d < depth.toNat,
        pathWs.getD (3 * d + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * d + 2) 0#64 = 1#64) ∧
      (bytes certPtr cert ⋆ array (t := i64) pathPtr pathWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 (nVars.toNat - 1)
          bbPathBoundMatchesHyp vmapTids path h) →
        Q (r, ()) m

@[expose] def cpcCheckBbLeafSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, nodePtr, pathPtr, depth, leafWork, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (nodeOff : Nat) (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool))
      (leafRem : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      nodePtr = certPtr + BitVec.ofNat 64 nodeOff ∧
      nodeOff + 24 ≤ cert.length ∧
      depth.toNat ≤ 32 ∧ pathWs.length = 96 ∧
      pathPtr.toNat + 768 ≤ leafWork.toNat ∧
      leafWork.toNat ≥ workPtr.toNat + wl.scratchOff ∧
      leafWork.toNat + leafRem = workPtr.toNat + workLen.toNat ∧
      path = ((List.range depth.toNat).map fun i =>
        ((pathWs.getD (3 * i) 0#64).toNat,
         (pathWs.getD (3 * i + 1) 0#64).toInt,
         (pathWs.getD (3 * i + 2) 0#64) != 0#64)) ∧
      (∀ di < depth.toNat,
        pathWs.getD (3 * di + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * di + 2) 0#64 = 1#64) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i64) pathPtr pathWs ⋆
        region leafWork leafRem ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i64) pathPtr pathWs ⋆
          region leafWork leafRem ⋆ F) m' →
        (r = 1#64 → RawBbSubtreeOk d premTerms s.header.concl path) →
        Q (r, ()) m'

@[expose] def cpcCheckSubLiaBbSpec : Spec [i64, i64] [i64] :=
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
        (r = 1#64 → RawSubLiaBbStepOk p c s premTerms) →
        Q (r, ()) m'

/-! ## 2. FrameCalc `Spec` Contracts for `SubBvpLrat` (18 Functions) -/

/-- Valid `BVP1` variable map (`≤ 16` variables of sort `.bv w`). -/
@[expose] def RawBvpVmapOk (d : DagView) (cert : List UInt8) (vmapOff nVars w : Nat) : Prop :=
  nVars ≤ 16 ∧
  vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
  ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
    vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .bv w

@[expose] def cpcBvReadMonomSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, vmapPtr, nVars, stkPtr, outPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff w : Nat) (o0 o1 o2 : BitVec 64) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars.toNat w ∧
      rootTid.toNat < d.nNodes ∧ d.nodeSortExt rootTid.toNat = .bv w ∧
      stkPtr.toNat + 256 < 2 ^ 64 ∧ outPtr.toNat + 24 < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region stkPtr 256 ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ F) m ∧
      ∀ (r cf m0 m1 : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region stkPtr 256 ⋆ array (t := i64) outPtr [cf, m0, m1] ⋆ F) m' →
        (r = 1#64 →
          monomValid m0 m1 ∧
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars.toNat
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            evalTerm (fun v => val (vmapTids.getD v 0).toNat) ⟨cf, m0, m1⟩ = val rootTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcBvAccumExprSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, sign, vmapPtr, nvAndCap, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff w : Nat) (t0 t1 t2 accLen : BitVec 64)
      (soaWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let nVars := (nvAndCap &&& 0xFFFFFFFF#64).toNat
      let cap := (nvAndCap >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      rootTid.toNat < d.nNodes ∧ d.nodeSortExt rootTid.toNat = .bv w ∧
      0 < cap ∧ cap < 2 ^ 30 ∧ soaWs.length = 3 * cap ∧ accLen.toNat ≤ cap ∧
      scratchPtr.toNat + 1024 + 24 * cap < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr 768 ⋆
        array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen] ⋆
        region (scratchPtr + 800#64) 224 ⋆
        array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ F) m ∧
      ∀ (r t0' t1' t2' accLen' : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
        soaWs'.length = 3 * cap →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region scratchPtr 768 ⋆
          array (t := i64) (scratchPtr + 768#64) [t0', t1', t2', accLen'] ⋆
          region (scratchPtr + 800#64) 224 ⋆
          array (t := i64) (scratchPtr + 1024#64) soaWs' ⋆ F) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          r = accLen' ∧ accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap ∧
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            let env := fun v => val (vmapTids.getD v 0).toNat
            evalPoly env (termsSlice soaWs' cap 0 r.toNat) =
              evalPoly env (termsSlice soaWs cap 0 accLen.toNat) +
                sign.truncate w * val rootTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcBvNegPolyAccSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (polyPtr, soaPtr, cap, accLen, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (polyOff : Nat)
      (polyWs soaWs : List (BitVec 64)) (poly : List BvTerm) (F : Mem 64 → Prop),
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      0 < cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      soaWs.length = 3 * cap.toNat ∧ accLen.toNat ≤ cap.toNat ∧
      soaPtr.toNat + 24 * cap.toNat < 2 ^ 64 ∧
      (bytes certPtr cert ⋆ array (t := i64) soaPtr soaWs ⋆ F) m ∧
      ∀ (r : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
        soaWs'.length = 3 * cap.toNat →
        (bytes certPtr cert ⋆ array (t := i64) soaPtr soaWs' ⋆ F) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
          ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            evalPoly env (termsSlice soaWs' cap.toNat 0 r.toNat) =
              evalPoly env (termsSlice soaWs cap.toNat 0 accLen.toNat) - evalPoly env poly) →
        Q (r, ()) m'

@[expose] def cpcBvCheckPolyMatchSpec : Spec [i64, i32, i64, i64, i64] [i64] :=
  fun (workPtr, tid, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧ d.nodeSortExt tid.toNat = .bv w ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tid.toNat = evalPoly (fun v => val (vmapTids.getD v 0).toNat) poly) →
        Q (r, ()) m'

@[expose] def cpcBvCheckDiffEqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, t1t2, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let t1 := (BitVec.setWidth 32 t1t2).toNat
      let t2 := (BitVec.setWidth 32 (t1t2 >>> 32)).toNat
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      t1 < d.nNodes ∧ t2 < d.nNodes ∧
      d.nodeSortExt t1 = .bv w ∧ d.nodeSortExt t2 = .bv w ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            val t1 - val t2 = evalPoly (fun v => val (vmapTids.getD v 0).toNat) poly) →
        Q (r, ()) m'

@[expose] def cpcBvLitMatchesHypSpec : Spec [i64, i32, i32, i64, i64, i64] [i64] :=
  fun (workPtr, tid, isNegInConcl, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧
      (isNegInConcl = 0#32 ∨ isNegInConcl = 1#32) ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagAtomImpliesBvpHyp d w vmapTids (isNegInConcl == 1#32) tid.toNat poly) →
        Q (r, ()) m'

@[expose] def cpcBvJustifyHypSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesBvpHyp d w vmapTids false ft poly)
            (fun ct => DagAtomImpliesBvpHyp d w vmapTids true ct poly)) →
        Q (r, ()) m'

@[expose] def cpcBvCheckSopSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, tid, vmapPtr, nvAndW, bpPtr, posAndCnt, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff bpOff endPos : Nat) (bpWs : List (BitVec 64))
      (prods : List (List BvTerm × List BvTerm)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      let startW := (posAndCnt &&& 0xFFFFFFFF#64).toNat
      let count := (posAndCnt >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧ d.nodeSortExt tid.toNat = .bv w ∧
      bpPtr = certPtr + BitVec.ofNat 64 bpOff ∧
      bpOff + 8 * bpWs.length ≤ cert.length ∧
      bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length) ∧
      parsePairsAt bpWs count startW = some (prods, endPos) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tid.toNat = evalSop (fun v => val (vmapTids.getD v 0).toNat) prods) →
        Q (r, ()) m'

@[expose] def cpcBvMatchGoalLitSpec : Spec [i64, i32, i32, i64, i64, i64] [i64] :=
  fun (workPtr, tid, isPremNeg, vmapPtr, nvAndW, bpPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff bpOff : Nat) (bpWs : List (BitVec 64)) (bp : BvPolyProb)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧ bp.width = w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧
      (isPremNeg = 0#32 ∨ isPremNeg = 1#32) ∧
      bpPtr = certPtr + BitVec.ofNat 64 bpOff ∧
      bpOff + 8 * bpWs.length ≤ cert.length ∧
      bpWs.length < 2 ^ 32 ∧
      bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length) ∧
      parseProbWords bpWs = some bp ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagAtomMatchesBvpGoal d w vmapTids (isPremNeg == 1#32) tid.toNat bp) →
        Q (r, ()) m'

@[expose] def cpcBvJustifyGoalSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndW, bpPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff bpOff : Nat) (bpWs : List (BitVec 64)) (bp : BvPolyProb)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      ValidWidth w ∧ bp.width = w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      bpPtr = certPtr + BitVec.ofNat 64 bpOff ∧
      bpOff + 8 * bpWs.length ≤ cert.length ∧
      bpWs.length < 2 ^ 32 ∧
      bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length) ∧
      parseProbWords bpWs = some bp ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesBvpGoal d w vmapTids true ft bp)
            (fun ct => DagAtomMatchesBvpGoal d w vmapTids false ct bp)) →
        Q (r, ()) m'

@[expose] def cpcCheckSubBvpSpec : Spec [i64, i64] [i64] :=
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
        (r = 1#64 → RawSubBvpStepOk p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcLratIsWsSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ =>
    Q (if b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13) then 1#64 else 0#64, ()) m

@[expose] def cpcLratSkipWsCommentsSpec : Spec [i64, i64] [i64] :=
  fun (ptr, endPtr, ()) m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat) (R : Mem 64 → Prop),
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      (bytes basePtr bs ⋆ R) m ∧
      ∀ j : Nat, i ≤ j → j ≤ bs.length →
        bs.drop j = skipWsComments (bs.drop i) →
        Q (basePtr + BitVec.ofNat 64 j, ()) m

@[expose] def cpcLratParseNatSpec : Spec [i64, i64, i64] [i64] :=
  fun (ptr, endPtr, outPtr, ()) m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat)
      (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      outPtr.toNat + 16 < 2 ^ 64 ∧
      (bytes basePtr bs ⋆ array (t := i64) outPtr [o0, o1] ⋆ R) m ∧
      ∀ (rc o0' o1' : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes basePtr bs ⋆ array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
        (rc = 1#64 →
          ∃ (v j : Nat), i < j ∧ j ≤ bs.length ∧ v < dimacsBound ∧
            o0' = BitVec.ofNat 64 v ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
            parseNat (bs.drop i) = some (v, bs.drop j)) →
        Q (rc, ()) m'

@[expose] def cpcLratParseClauseSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ptr, endPtr, mv, clBuf, clCap, outPtr, ()) m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat)
      (clWs : List (BitVec 64)) (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      clCap.toNat = clWs.length ∧ clBuf.toNat + 8 * clWs.length < 2 ^ 64 ∧
      outPtr.toNat + 16 < 2 ^ 64 ∧ mv.toNat < dimacsBound ∧
      (bytes basePtr bs ⋆ array (t := i64) clBuf clWs ⋆
        array (t := i64) outPtr [o0, o1] ⋆ R) m ∧
      ∀ (rc o0' o1' : BitVec 64) (clWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        clWs'.length = clWs.length →
        (bytes basePtr bs ⋆ array (t := i64) clBuf clWs' ⋆
          array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
        (rc = 1#64 →
          ∃ (n j : Nat) (cl : CNF.Clause Nat),
            i < j ∧ j ≤ bs.length ∧ n ≤ clWs'.length ∧
            o0' = BitVec.ofNat 64 n ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
            parseClause mv.toNat (bs.drop i) = some (cl, bs.drop j) ∧
            cl.literals = (clWs'.take n).map decodeLratClCode) →
        Q (rc, ()) m'

@[expose] def cpcLratLitInClauseSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (workPtr, lmPtr, nLits, clInfo, tid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (lmOff : Nat) (litMap : Array LitMapEntry)
      (clBuf nCl w2 : BitVec 64) (clWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      tid.toNat < d.nNodes ∧
      lmPtr = certPtr + BitVec.ofNat 64 (auxOff + lmOff) ∧
      auxOff + lmOff + 8 * nLits.toNat ≤ cert.length ∧
      decodeLitMap? c.aux lmOff nLits.toNat = some litMap ∧
      RawLitMapValid d litMap ∧
      nCl.toNat ≤ clWs.length ∧ clBuf.toNat + 8 * clWs.length < 2 ^ 64 ∧
      clInfo.toNat + 24 < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        array (t := i64) clInfo [clBuf, nCl, w2] ⋆
        array (t := i64) clBuf clWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagLitInDimacsClause d litMap ((clWs.take nCl.toNat).map decodeLratClCode) tid.toNat) →
        Q (r, ()) m

@[expose] def cpcLratFormulaEntailsClSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (workPtr, lmPtr, infoPtr, tid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (lmOff : Nat) (litMap : Array LitMapEntry)
      (clBuf nCl nLits : BitVec 64) (clWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      tid.toNat < d.nNodes ∧
      lmPtr = certPtr + BitVec.ofNat 64 (auxOff + lmOff) ∧
      auxOff + lmOff + 8 * nLits.toNat ≤ cert.length ∧
      decodeLitMap? c.aux lmOff nLits.toNat = some litMap ∧
      RawLitMapValid d litMap ∧
      nCl.toNat ≤ clWs.length ∧ clBuf.toNat + 8 * clWs.length < 2 ^ 64 ∧
      infoPtr.toNat + 24 < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆
        array (t := i64) clBuf clWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagFormulaEntailsClause d litMap
            ((clWs.take nCl.toNat).map decodeLratClCode) tid.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckSubLratSpec : Spec [i64, i64] [i64] :=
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
        (r = 1#64 → RawSubLratStepOk p c s premTerms) →
        Q (r, ()) m'

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
