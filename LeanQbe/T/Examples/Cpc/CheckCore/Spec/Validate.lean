/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate

/-!
# Shared CPC/Sundance Pass-1 Validator Specifications (`Cpc.CheckCore.Spec.Validate`)

100% theorem-free `[P-Spec]`-pure FrameCalc `Spec` contracts (`≤ 12` conjuncts per `pre`/`post`)
for all 42 functions of `cpcValidateMod`. All `*_xfree`, `specs_sigs`, `specs_nodup`, and `has_*`
theorems live in `Cpc.CheckCore.Proofs.SpecMeta`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-! ## 3. Per-Function FrameCalc Specifications (42 Functions in `cpcValidateMod.fns`) -/

@[expose] def cpcRdU8Spec : Spec [i64, i64] [i32] :=
  fun (subBase, byteOff, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseByte : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 baseByte ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseByte + byteOff.toNat < bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (bs.getD (baseByte + byteOff.toNat) 0).toNat, ()) m

@[expose] def cpcRdU32Spec : Spec [i64, i64] [i32] :=
  fun (subBase, wordIdx, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseWord : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 (4 * baseWord) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      4 * (baseWord + wordIdx.toNat) + 4 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (u32AtBytes bs (baseWord + wordIdx.toNat)), ()) m

@[expose] def cpcRdU64Spec : Spec [i64, i64] [i64] :=
  fun (subBase, qwordIdx, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (byteOff : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 byteOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      byteOff + 8 * qwordIdx.toNat + 8 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (u64AtByteOff bs byteOff qwordIdx.toNat, ()) m

@[expose] def cpcClearFactsSpec : Spec [i64, i32, i32] [] :=
  fun (factBase, lo, hi, ()) m Q _ =>
    ∃ (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      factBase.toNat + 4 * xs.length < 2 ^ 64 ∧
      lo.toNat ≤ hi.toNat ∧
      hi.toNat ≤ xs.length ∧
      hi.toNat < noneId.toNat ∧
      (array (t := i32) factBase xs ⋆ R) m ∧
      ∀ m', (array (t := i32) factBase (clearFactsRange xs lo.toNat hi.toNat) ⋆ R) m' →
        Q () m'

@[expose] def cpcZeroU32Spec : Spec [i64, i32] [] :=
  fun (arrBase, count, ()) m Q _ =>
    ∃ (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      arrBase.toNat + 4 * xs.length < 2 ^ 64 ∧
      count.toNat ≤ xs.length ∧
      count.toNat < noneId.toNat ∧
      (array (t := i32) arrBase xs ⋆ R) m ∧
      ∀ m', (array (t := i32) arrBase (zeroU32Prefix xs count.toNat) ⋆ R) m' →
        Q () m'

@[expose] def cpcCheckZeroBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (base, lo, hi, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      base.toNat + bs.length < 2 ^ 64 ∧
      lo.toNat ≤ hi.toNat ∧
      hi.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ k, lo.toNat ≤ k → k < hi.toNat → bs.getD k 0 = 0) →
        Q (r, ()) m

@[expose] def cpcProbHdrOkSpec : Spec [i64, i64] [i64] :=
  fun (in0Ptr, in0Len, ()) m Q _ =>
    ∃ (in0 : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramed in0 ∧
          (probHdrAt in0).toWire.nDt = 0) →
        Q (r, ()) m

@[expose] def cpcCheckStepFramingSpec : Spec [i64, i32, i32] [i64] :=
  fun (stepBase, nSteps, stepWords, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (stepOff : Nat) (R : Mem 64 → Prop),
      stepBase = base + BitVec.ofNat 64 stepOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      nSteps.toNat < noneId.toNat ∧
      stepOff + 4 * stepWords.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat) →
        Q (r, ()) m

@[expose] def cpcCertHdrOkSpec : Spec [i64, i64] [i64] :=
  fun (certPtr, certLen, ()) m Q _ =>
    ∃ (cert : List UInt8) (R : Mem 64 → Prop),
      certLen.toNat = cert.length ∧
      (bytes certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → certPtr.toNat + cert.length < 2 ^ 64 ∧ RawCertFramed cert) →
        Q (r, ()) m

@[expose] def cpcCheckOneSortSpec : Spec [i64, i32, i32] [i64] :=
  fun (sortBase, idx, baseId, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (sortOff : Nat) (R : Mem 64 → Prop),
      sortBase = base + BitVec.ofNat 64 sortOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + idx.toNat < noneId.toNat ∧
      sortOff + 16 * (idx.toNat + 1) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneSortOk (sortRecAt bs (sortOff + 16 * idx.toNat))
          (baseId.toNat + idx.toNat)) →
        Q (r, ()) m

@[expose] def cpcCheckSortTableSpec : Spec [i64, i32, i32] [i64] :=
  fun (sortBase, count, baseId, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (sortOff : Nat) (R : Mem 64 → Prop),
      sortBase = base + BitVec.ofNat 64 sortOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + count.toNat < noneId.toNat ∧
      sortOff + 16 * count.toNat ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawSortTableOk bs sortOff count.toNat baseId.toNat) →
        Q (r, ()) m

@[expose] def cpcSortPackSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, nSorts, sid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nSorts.toNat = (probHdrAt in0).toWire.nSorts.toNat ∧
      sid.toNat < rawSortBound isCert in0 cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawSortPack in0 cert nSorts.toNat sid.toNat, ()) m

@[expose] def cpcCheckPoolLtSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (poolBase, off, count, bound, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (poolWordOff : Nat) (R : Mem 64 → Prop),
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      count.toNat ≤ noneId.toNat ∧
      4 * (poolWordOff + off.toNat + count.toNat) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawPoolLt bs (poolWordOff + off.toNat) count.toNat bound.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckOneSymSpec : Spec [i64, i32, i32, i32, i64, i32] [i64] :=
  fun (symBase, idx, baseId, sortBound, poolBase, nPool, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (symOff poolWordOff : Nat) (R : Mem 64 → Prop),
      symBase = base + BitVec.ofNat 64 symOff ∧
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + idx.toNat < noneId.toNat ∧
      symOff + 16 * (idx.toNat + 1) ≤ bs.length ∧
      4 * (poolWordOff + nPool.toNat) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneSymOk bs poolWordOff nPool.toNat sortBound.toNat
          (baseId.toNat + idx.toNat) (symRecAt bs (symOff + 16 * idx.toNat))) →
        Q (r, ()) m

@[expose] def cpcCheckSymTableSpec : Spec [i64, i32, i32, i32, i64, i32] [i64] :=
  fun (symBase, count, baseId, sortBound, poolBase, nPool, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (symOff poolWordOff : Nat) (R : Mem 64 → Prop),
      symBase = base + BitVec.ofNat 64 symOff ∧
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseId.toNat + count.toNat < noneId.toNat ∧
      symOff + 16 * count.toNat ≤ bs.length ∧
      4 * (poolWordOff + nPool.toNat) ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawSymTableOk bs symOff count.toNat baseId.toNat
          sortBound.toNat poolWordOff nPool.toNat) →
        Q (r, ()) m

@[expose] def cpcNodeAddrSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat, ()) m

@[expose] def cpcNodeSpackSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      (rawNodeRec in0 cert nid.toNat).sort_id.toNat < rawSortBound isCert in0 cert ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawNodeSpack in0 cert nid.toNat, ()) m

@[expose] def cpcNodeNatLitSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let nr := rawNodeRec in0 cert nid.toNat
      let nCert := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat)
      let (_, _, _, _, nLit) := rawLocalPoolLit nCert in0 cert
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      nid.toNat < rawNodeBound isCert in0 cert ∧
      ((nr.op_ar >>> 16) = 4#32 → (nr.op_ar &&& 0xFFFF#32) = 0x0004#32 →
        nr.a1 = 1#32 → nr.a0.toNat + 1 ≤ nLit) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawNodeNatLitCode in0 cert nid.toNat, ()) m

@[expose] def cpcLocalPoolBaseSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, ()) m Q _ =>
    ∃ (isCert : Bool) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      (isCertW ≠ 0#32 → isCert = true) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      Q (rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert, ()) m

@[expose] def cpcOpChildAtSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (poolBase, ar, a0, a1, j, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (poolWordOff : Nat) (R : Mem 64 → Prop),
      poolBase = base + BitVec.ofNat 64 (4 * poolWordOff) ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      1 ≤ ar.toNat ∧ ar.toNat ≤ 3 ∧
      (ar = 3#32 → j.toNat < a1.toNat ∧ 4 * (poolWordOff + a0.toNat + a1.toNat) ≤ bs.length) ∧
      (bytes base bs ⋆ R) m ∧
      Q (rawOpChildAt bs poolWordOff ar a0 a1 j.toNat, ()) m

@[expose] def cpcCheckNodeLitSpec : Spec [i64, i32, i32, i64, i32, i32] [i64] :=
  fun (litBase, nLit, op, declSp, a0, a1, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (litOff : Nat) (R : Mem 64 → Prop),
      litBase = base + BitVec.ofNat 64 litOff ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      litOff + 8 * nLit.toNat ≤ bs.length ∧
      ((declSp >>> 32) = 3#64 → 1 ≤ (BitVec.setWidth 32 declSp).toNat) ∧
      (bytes base bs ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodeLitOk bs litOff nLit.toNat op declSp a0 a1) →
        Q (r, ()) m

@[expose] def cpcCheckSymAppArgsSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nodeArgsAddr, symArgsAddr, argCnt, ()) m Q _ =>
    ∃ (isCert symIsCert : Bool) (in0 cert : List UInt8)
      (nodeWordOff symWordOff : Nat) (R : Mem 64 → Prop),
      let nBs := if isCert then cert else in0
      let nPtr := if isCert then certPtr else in0Ptr
      let sBs := if symIsCert then cert else in0
      let sPtr := if symIsCert then certPtr else in0Ptr
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      (symIsCert = true → isCert = true) ∧
      nodeArgsAddr = nPtr + BitVec.ofNat 64 (4 * nodeWordOff) ∧
      symArgsAddr = sPtr + BitVec.ofNat 64 (4 * symWordOff) ∧
      argCnt.toNat < noneId.toNat ∧
      4 * (nodeWordOff + argCnt.toNat) ≤ nBs.length ∧
      4 * (symWordOff + argCnt.toNat) ≤ sBs.length ∧
      (∀ j < argCnt.toNat,
        let cid := u32AtBytes nBs (nodeWordOff + j)
        let domSid := u32AtBytes sBs (symWordOff + j)
        cid < rawNodeBound isCert in0 cert ∧
        (rawNodeRec in0 cert cid).sort_id.toNat < rawSortBound isCert in0 cert ∧
        domSid < rawSortBound isCert in0 cert) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ j < argCnt.toNat,
          let cid := u32AtBytes nBs (nodeWordOff + j)
          let domSid := u32AtBytes sBs (symWordOff + j)
          rawNodeSpack in0 cert cid =
            rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat domSid) →
        Q (r, ()) m

/-- Shared precondition for validated prefixes of the combined DAG up to `selfId`. -/
@[expose] def RawNodeCtxUpTo (isCert : Bool) (in0Ptr : BitVec 64) (in0 : List UInt8)
    (certPtr : BitVec 64) (cert : List UInt8) (selfId : Nat) : Prop :=
  let ph := (probHdrAt in0).toWire
  let ch := (certHdrAt cert).toWire
  RawDagFramed isCert in0Ptr in0 certPtr cert ∧
  RawSortTableOk in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
  RawSymTableOk in0 ph.layout.symOff ph.nSyms.toNat 0 ph.nSorts.toNat
    (ph.layout.poolOff / 4) ph.nPool.toNat ∧
  (if isCert then
    ph.nNodes.toNat ≤ selfId ∧
    selfId < ph.nNodes.toNat + ch.nNodesX.toNat ∧
    RawNodePrefixOk false in0 [] ph.nNodes.toNat ∧
    RawSortTableOk cert ch.layout.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
    RawSymTableOk cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
      (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat ∧
    RawNodePrefixOk true in0 cert (selfId - ph.nNodes.toNat)
  else
    selfId < ph.nNodes.toNat ∧
    RawNodePrefixOk false in0 [] selfId)

@[expose] def cpcCheckNodeSymSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let nr := rawNodeRec in0 cert selfId.toNat
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      nr.sort_id.toNat < rawSortBound isCert in0 cert ∧
      (nr.op_ar >>> 16 = 5#32 ∨ nr.op_ar >>> 16 = 6#32) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodeSymOk isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcAllChildrenSpackSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, wantSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ c ∈ rawOpChildren poolBs (poolOff / 4) nr,
          rawNodeSpack in0 cert c = wantSp) →
        Q (r, ()) m

@[expose] def cpcSumBvChildrenSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      let children := rawOpChildren poolBs (poolOff / 4) nr
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ tw,
        (tw ≠ 0#64 →
          2 ≤ children.length ∧
          (∀ c ∈ children, (rawNodeSpack in0 cert c >>> 32) = 3#64) ∧
          tw.toNat = (children.map fun c =>
            (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat).sum ∧
          1 ≤ tw.toNat ∧
          tw.toNat < maxBvWidth) →
        Q (tw, ()) m

@[expose] def cpcCheckOpCoreSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpCoreOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOpIntSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpIntOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOpBvSimpleSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpBvSimpleOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOpBvIdxSpec : Spec [i64, i64, i32, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, op, declSp, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
      let nr := rawNodeRec in0 cert selfId.toNat
      RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      RawOpFramedAt isCert in0 cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOpBvIdxOk in0 cert (rawOpChildren poolBs (poolOff / 4) nr) op declSp) →
        Q (r, ()) m

@[expose] def cpcCheckOneNodeSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, selfId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId.toNat ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawOneNodeOk isCert in0 cert selfId.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckNodeTableSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, isCertW, count, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      let isCert := isCertW != 0#32
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      RawDagFramed isCert in0Ptr in0 certPtr cert ∧
      RawSortTableOk in0 ph.layout.sortOff ph.nSorts.toNat 0 ∧
      RawSymTableOk in0 ph.layout.symOff ph.nSyms.toNat 0 ph.nSorts.toNat
        (ph.layout.poolOff / 4) ph.nPool.toNat ∧
      (if isCert then
        count.toNat = ch.nNodesX.toNat ∧
        RawNodePrefixOk false in0 [] ph.nNodes.toNat ∧
        RawSortTableOk cert ch.layout.sortXOff ch.nSortsX.toNat ph.nSorts.toNat ∧
        RawSymTableOk cert ch.layout.symXOff ch.nSymsX.toNat ph.nSyms.toNat
          (ph.nSorts.toNat + ch.nSortsX.toNat) (ch.layout.poolXOff / 4) ch.nPoolX.toNat
      else
        count.toNat = ph.nNodes.toNat) ∧
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawNodePrefixOk isCert in0 cert count.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckBoolIdsSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, idsBase, count, nNodes, ()) m Q _ =>
    ∃ (in0 : List UInt8) (idsWordOff : Nat) (R : Mem 64 → Prop),
      let ph := (probHdrAt in0).toWire
      RawDagFramed false in0Ptr in0 in0Ptr [] ∧
      (∀ i < ph.nNodes.toNat, (rawNodeRec in0 [] i).sort_id.toNat < ph.nSorts.toNat) ∧
      nNodes.toNat = ph.nNodes.toNat ∧
      idsBase = in0Ptr + BitVec.ofNat 64 (4 * idsWordOff) ∧
      count.toNat < noneId.toNat ∧
      4 * (idsWordOff + count.toNat) ≤ in0.length ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawBoolIdsOk in0 idsWordOff count.toNat nNodes.toNat) →
        Q (r, ()) m

/-- Public Pass-1 `PROB` validator contract connecting `cpc_validate_prob` directly to
`Wire.splitIn0`, `Wire.Prob.Wf`, and `Dag.Typing.DagView.Wf` (`DagView.ofProb`). -/
@[expose] def cpcValidateProbSpec : Spec [i64, i64] [i64] :=
  fun (in0Ptr, in0Len, ()) m Q _ =>
    ∃ (in0Bytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      (bytes in0Ptr in0Bytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0Bytes ⋆ R) m' →
        (r = 1#64 →
          in0Ptr.toNat + in0Bytes.length < 2 ^ 64 ∧
          RawProbValid in0Bytes ∧
          ∃ (p : Prob) (rom : List UInt8),
            splitIn0 in0Bytes = some (p, rom) ∧
            p.Wf ∧
            (DagView.ofProb p).Wf ∧
            (DagView.ofProb p).FullWf ∧
            (DagView.ofProb p).QuantifierFree) →
        Q (r, ()) m'

@[expose] def cpcValidateCertCoreSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, ()) m Q _ =>
    ∃ (in0Bytes certBytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      certLen.toNat = certBytes.length ∧
      in0Ptr.toNat + in0Bytes.length < 2 ^ 64 ∧
      RawProbValid in0Bytes ∧
      (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m' →
        (r = 1#64 →
          certPtr.toNat + certBytes.length < 2 ^ 64 ∧
          RawCertTablesValid in0Bytes certBytes ∧
          ∃ (p : Prob) (rom : List UInt8) (c : Cert)
            (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
            (allNodes : Array ValidNodeInfo),
            splitIn0 in0Bytes = some (p, rom) ∧
            decodeCert certBytes = some c ∧
            p.Wf ∧
            ({ prob := p, cert := c } : DagView).validateTables? =
              some (allSorts, allSyms, allNodes) ∧
            ({ prob := p, cert := c } : DagView).StrictBinders ∧
            ({ prob := p, cert := c } : DagView).QuantifierFree) →
        Q (r, ()) m'

/-- Public Pass-1 `PROB ‖ CERT` table validator contract (`0` writes, no `work` needed). -/
@[expose] def cpcValidateCertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, ()) m Q _ =>
    ∃ (in0Bytes certBytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      certLen.toNat = certBytes.length ∧
      (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆ R) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0Bytes = some (p, rom) ∧
            decodeCert certBytes = some c ∧
            p.Wf ∧
            ({ prob := p, cert := c } : DagView).validateTables?.isSome = true ∧
            ({ prob := p, cert := c } : DagView).StrictBinders ∧
            ({ prob := p, cert := c } : DagView).QuantifierFree) →
        Q (r, ()) m'

@[expose] def cpcValidStepOpcSpec : Spec [i32] [i64] :=
  fun (opc, ()) m Q _ =>
    Q (if rawValidStepOpc opc.toNat then 1#64 else 0#64, ()) m

@[expose] def cpcIsImpliesNodeSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, lhs, rhs, ()) m Q _ =>
    ∃ (p : Prob) (c : Cert) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (∃ rom, splitIn0 in0 = some (p, rom)) ∧
      decodeCert cert = some c ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if isImpliesNodeB p c (UInt32.ofBitVec tid)
           (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) then 1#64 else 0#64, ()) m

@[expose] def cpcCheckStepPremsSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (stepBase, pos, nPrem, stepIdx, factBase, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (stepWordOff : Nat)
      (factWords : List (BitVec 32)) (R : Mem 64 → Prop),
      stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) ∧
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      factBase.toNat + 4 * factWords.length < 2 ^ 64 ∧
      nPrem.toNat < noneId.toNat ∧
      stepIdx.toNat ≤ factWords.length ∧
      4 * (stepWordOff + pos.toNat + 4 + nPrem.toNat) ≤ cert.length ∧
      (bytes certPtr cert ⋆ array (t := i32) factBase factWords ⋆ R) m ∧
      ∀ r,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ j < nPrem.toNat,
          let pf := u32AtBytes cert (stepWordOff + pos.toNat + 4 + j)
          pf < stepIdx.toNat ∧ factWords.getD pf 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) →
        Q (r, ()) m

@[expose] def cpcValidateOneStepSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (R : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c allNodes stepIdx.toNat pos.toNat ws ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ R) m ∧
      ∀ (nextPos : BitVec 64) (m' : Mem 64),
        (nextPos = 0#64 → m' = m) →
        (nextPos ≠ 0#64 →
          ∃ ws' : CpcWork,
            RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
              p c allNodes (stepIdx.toNat + 1) nextPos.toNat ws' ∧
            RawOneStepTransition p c allNodes stepIdx.toNat ws ws' ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ R) m') →
        Q (nextPos, ()) m'

@[expose] def cpcCarveWorkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert) (R : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 → m' = m) →
        (r = 1#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

@[expose] def cpcValidateStepsSpec : Spec [i64] [i64] :=
  fun (workPtr, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            region workPtr workLen.toNat ⋆ R) m') →
        (r = 1#64 →
          validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true ∧
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

/-- Public Pass-1 `PROB ‖ CERT` + Arena Carve-Up validator contract connecting `cpc_validate_dag`
directly to `Wire.splitIn0`, `Wire.decodeCert`, `Wire.Prob.Wf`, `Dag.Typing.DagView.Wf`,
`Dag.Typing.DagView.FullWf`, `Dag.Typing.DagView.QuantifierFree`, and `CpcWorkReady`. -/
@[expose] def cpcValidateDagSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0Bytes certBytes : List UInt8) (R : Mem 64 → Prop),
      in0Len.toNat = in0Bytes.length ∧
      certLen.toNat = certBytes.length ∧
      (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆
            region workPtr workLen.toNat ⋆ R) m') →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0Bytes = some (p, rom) ∧
            decodeCert certBytes = some c ∧
            p.Wf ∧
            ({ prob := p, cert := c } : DagView).Wf ∧
            ({ prob := p, cert := c } : DagView).FullWf ∧
            ({ prob := p, cert := c } : DagView).QuantifierFree ∧
            (RawDagFramed true in0Ptr in0Bytes certPtr certBytes ∧
              RawCertTablesValid in0Bytes certBytes) ∧
            (bytes in0Ptr in0Bytes ⋆ bytes certPtr certBytes ⋆
              CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ R) m') →
        Q (r, ()) m'

/-! ## 4. Exit-Insensitivity (`XFree`) & Canonical 42-Row `SpecEntry` Table -/


/-- Canonical 42-row specification table aligned 1-to-1 with `cpcValidateMod.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"cpc_rd_u8", [i64, i64], [i32], cpcRdU8Spec, true⟩
  , ⟨"cpc_rd_u32", [i64, i64], [i32], cpcRdU32Spec, true⟩
  , ⟨"cpc_rd_u64", [i64, i64], [i64], cpcRdU64Spec, true⟩
  , ⟨"cpc_clear_facts", [i64, i32, i32], [], cpcClearFactsSpec, true⟩
  , ⟨"cpc_zero_u32", [i64, i32], [], cpcZeroU32Spec, true⟩
  , ⟨"cpc_check_zero_bytes", [i64, i64, i64], [i64], cpcCheckZeroBytesSpec, true⟩
  , ⟨"cpc_prob_hdr_ok", [i64, i64], [i64], cpcProbHdrOkSpec, true⟩
  , ⟨"cpc_check_step_framing", [i64, i32, i32], [i64], cpcCheckStepFramingSpec, true⟩
  , ⟨"cpc_cert_hdr_ok", [i64, i64], [i64], cpcCertHdrOkSpec, true⟩
  , ⟨"cpc_check_one_sort", [i64, i32, i32], [i64], cpcCheckOneSortSpec, true⟩
  , ⟨"cpc_check_sort_table", [i64, i32, i32], [i64], cpcCheckSortTableSpec, true⟩
  , ⟨"cpc_sort_pack", [i64, i64, i32, i32], [i64], cpcSortPackSpec, true⟩
  , ⟨"cpc_check_pool_lt", [i64, i32, i32, i32], [i64], cpcCheckPoolLtSpec, true⟩
  , ⟨"cpc_check_one_sym", [i64, i32, i32, i32, i64, i32], [i64], cpcCheckOneSymSpec, true⟩
  , ⟨"cpc_check_sym_table", [i64, i32, i32, i32, i64, i32], [i64], cpcCheckSymTableSpec, true⟩
  , ⟨"cpc_node_addr", [i64, i64, i32], [i64], cpcNodeAddrSpec, true⟩
  , ⟨"cpc_node_spack", [i64, i64, i32], [i64], cpcNodeSpackSpec, true⟩
  , ⟨"cpc_node_nat_lit", [i64, i64, i32], [i64], cpcNodeNatLitSpec, true⟩
  , ⟨"cpc_local_pool_base", [i64, i64, i32], [i64], cpcLocalPoolBaseSpec, true⟩
  , ⟨"cpc_op_child_at", [i64, i32, i32, i32, i32], [i32], cpcOpChildAtSpec, true⟩
  , ⟨"cpc_check_node_lit", [i64, i32, i32, i64, i32, i32], [i64], cpcCheckNodeLitSpec, true⟩
  , ⟨"cpc_check_sym_app_args", [i64, i64, i64, i64, i32], [i64], cpcCheckSymAppArgsSpec, true⟩
  , ⟨"cpc_check_node_sym", [i64, i64, i32, i32], [i64], cpcCheckNodeSymSpec, true⟩
  , ⟨"cpc_all_children_spack", [i64, i64, i32, i32, i64], [i64], cpcAllChildrenSpackSpec, true⟩
  , ⟨"cpc_sum_bv_children", [i64, i64, i32, i32], [i64], cpcSumBvChildrenSpec, true⟩
  , ⟨"cpc_check_op_core", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpCoreSpec, true⟩
  , ⟨"cpc_check_op_int", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpIntSpec, true⟩
  , ⟨"cpc_check_op_bv_simple", [i64, i64, i32, i32, i32, i64], [i64],
      cpcCheckOpBvSimpleSpec, true⟩
  , ⟨"cpc_check_op_bv_idx", [i64, i64, i32, i32, i32, i64], [i64], cpcCheckOpBvIdxSpec, true⟩
  , ⟨"cpc_check_one_node", [i64, i64, i32, i32], [i64], cpcCheckOneNodeSpec, true⟩
  , ⟨"cpc_check_node_table", [i64, i64, i32, i32], [i64], cpcCheckNodeTableSpec, true⟩
  , ⟨"cpc_check_bool_ids", [i64, i64, i32, i32], [i64], cpcCheckBoolIdsSpec, true⟩
  , ⟨"cpc_validate_prob", [i64, i64], [i64], cpcValidateProbSpec, true⟩
  , ⟨"cpc_validate_cert_core", [i64, i64, i64, i64], [i64], cpcValidateCertCoreSpec, true⟩
  , ⟨"cpc_validate_cert", [i64, i64, i64, i64], [i64], cpcValidateCertSpec, true⟩
  , ⟨"cpc_valid_step_opc", [i32], [i64], cpcValidStepOpcSpec, true⟩
  , ⟨"cpc_is_implies_node", [i64, i64, i32, i32, i32], [i64], cpcIsImpliesNodeSpec, true⟩
  , ⟨"cpc_check_step_prems", [i64, i64, i32, i32, i64], [i64], cpcCheckStepPremsSpec, true⟩
  , ⟨"cpc_validate_one_step", [i64, i64, i64, i32], [i64], cpcValidateOneStepSpec, true⟩
  , ⟨"cpc_carve_work", [i64, i64, i64, i64, i64, i64], [i64], cpcCarveWorkSpec, true⟩
  , ⟨"cpc_validate_steps", [i64], [i64], cpcValidateStepsSpec, true⟩
  , ⟨"cpc_validate_dag", [i64, i64, i64, i64, i64, i64], [i64], cpcValidateDagSpec, true⟩
  ]


end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
