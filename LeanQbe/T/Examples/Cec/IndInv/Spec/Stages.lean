/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.IndInv.Spec.Core

/-!
# Inductive-Invariant Checker Internal Sub-Stage Contracts (`Cec/IndInv/Spec/Stages.lean`)

Pure FrameCalc V2 contracts (`Spec`) for the `11` internal `ii_*` C0 functions of
`aigIndInvModule` (`ii_rd32` through `ii_emit_nxt_inv`).

Strictly pure (`0` theorems, `0` `meta import`, `0` `Src`/`Proofs` imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.IndInv

@[expose] public section

/-! ## 1. Byte Load, Init, Scan & Setup -/

/-- Contract for `ii_rd32(b, pos)`. -/
def iiRd32Spec : Spec [i64, i64] [i32] :=
  fun (bPtr, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      pos.toNat + 4 ≤ bs.length ∧
      bPtr.toNat + bs.length < 2 ^ 64 ∧
      (bytesMem bPtr bs ⋆ R) m ∧
      Q ((rd32Val bs pos.toNat).toBitVec, ()) m

/-- Contract for `ii_init(aig_ptr, aig_len, inv_ptr, inv_len, work_ptr, work_cap)`. -/
def iiInitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ()) m Q _ =>
    ∃ (workBs : List UInt8) (R : Mem 64 → Prop),
      workBs.length = workCap.toNat ∧
      (bytesMem workPtr workBs ⋆ R) m ∧
      ∀ (ret : BitVec 64) m',
        (ret = 0#64 →
          ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
            (bytesMem workPtr workBs' ⋆ R) m') →
        (ret ≠ 0#64 →
          let pad := iiPad64 workPtr
          pad + wcCtxBytesNat ≤ workCap.toNat ∧
          ret = workPtr + BitVec.ofNat 64 pad ∧
          ret.toNat % 8 = 0 ∧
          aigPtr.toNat + aigLen.toNat < 2 ^ 64 ∧
          invPtr.toNat + invLen.toNat < 2 ^ 64 ∧
          workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
          ∃ s : WcCtxState,
            s.aig_ptr = aigPtr ∧ s.aig_len = aigLen ∧ s.aig_pos = 0#64 ∧
            s.wit_ptr = invPtr ∧ s.wit_len = invLen ∧ s.wit_pos = 0#64 ∧
            s.work_ptr = ret ∧ s.work_cap = BitVec.ofNat 64 (workCap.toNat - pad) ∧
            (bytesMem workPtr (workBs.take pad) ⋆ wcCtxMem ret s ⋆
              region (ret + BitVec.ofNat 64 wcCtxBytesNat)
                (workCap.toNat - pad - wcCtxBytesNat) ⋆ R) m') →
        Q (ret, ()) m'

/-- Contract for `ii_scan_clause(cx, pos, len)`. -/
def iiScanClauseSpec : Spec [i64, i64, i32] [.bool] :=
  fun (cxPtr, pos, len, ()) m Q _ =>
    ∃ (s : WcCtxState) (invBs : List UInt8) (lrst : Array LatchReset) (R : Mem 64 → Prop),
      invBs.length = s.wit_len.toNat ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      pos.toNat + 4 * len.toNat ≤ invBs.length ∧
      lrst.size = s.L.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          ∃ cl : List UInt32,
            parseInvLitsAux invBs s.L.toNat len.toNat pos.toNat [] =
              some (cl, pos.toNat + 4 * len.toNat) ∧
            cl.length = len.toNat ∧
            clauseSatInit lrst cl = true) →
        Q (ok, ()) m

/-- Contract for `ii_scan_inv(cx, n_cl)`. -/
def iiScanInvSpec : Spec [i64, i32] [.bool, i64] :=
  fun (cxPtr, nCl, ()) m Q _ =>
    ∃ (s : WcCtxState) (invBs : List UInt8) (lrst : Array LatchReset) (R : Mem 64 → Prop),
      invBs.length = s.wit_len.toNat ∧
      16 ≤ invBs.length ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      lrst.size = s.L.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆ R) m ∧
      ∀ (ok : Bool) (tot : BitVec 64),
        (ok = true →
          ∃ cls : List (List UInt32),
            parseInvClausesAux invBs s.L.toNat nCl.toNat 16 [] = some (cls, invBs.length) ∧
            cls.length = nCl.toNat ∧
            tot.toNat = IndInv.totalLitsList cls ∧
            cls.all (clauseSatInit lrst) = true) →
        Q (ok, tot, ()) m

/-- Free bytes after the `CEC2` output-pair area up to `work_ptr + work_cap`. -/
def iiRestBytes (s : WcCtxState) (ix : IndInvCtxState) : Nat :=
  s.work_ptr.toNat + s.work_cap.toNat - (ix.out0.toNat + 8 * ix.n_out.toNat)

/-- Contract for `ii_setup(cx)`. -/
def iiSetupSpec : Spec [i64] [i64] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (invBs : List UInt8) (lrst : Array LatchReset) (R : Mem 64 → Prop),
      cxPtr = s.work_ptr ∧
      WcArenaPtrs s ∧
      s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      s.M.toNat = s.I.toNat + s.L.toNat + s.A.toNat ∧
      invBs.length = s.wit_len.toNat ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      lrst.size = s.L.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆
        region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m ∧
      ∀ (ret : BitVec 64) m',
        (ret = 0#64 →
          (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆
            region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m') →
        (ret ≠ 0#64 →
          ret = iiTail s ∧
          ∃ (ci : IndInv) (ix : IndInvCtxState) (gJ oJ : List (BitVec 32)),
            parseIndInv invBs s.L.toNat = some ci ∧
            ci.prop < s.n_bad.toNat ∧
            ci.clauses.all (clauseSatInit lrst) = true ∧
            ix.prop.toNat = ci.prop ∧
            ix.n_clauses.toNat = ci.clauses.length ∧
            ix.n_lits.toNat = ci.totalLits ∧
            ix.n_pi.toNat = s.I.toNat + s.L.toNat ∧
            ix.n_gates.toNat = s.A.toNat + s.C.toNat + 1 + ci.clauses.length + 2 * ci.totalLits ∧
            ix.n_out.toNat = 1 + ci.clauses.length ∧
            ix.n_out.toNat ≤ cecMaxOut ∧
            ix.n_pi.toNat + 1 + ix.n_gates.toNat < cecMaxNodes ∧
            IndInvTailPtrs s ix ∧
            gJ.length = 2 * ix.n_gates.toNat ∧
            oJ.length = 2 * ix.n_out.toNat ∧
            (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆
              indInvCtxMem (iiTail s) ix ⋆
              array (t := i32) (ix.gate0 - 20#64)
                (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
              array (t := i32) ix.gate0 gJ ⋆ array (t := i32) ix.out0 oJ ⋆
              region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆
              R) m') →
        Q (ret, ()) m'

/-! ## 2. Gate & Output Emitters -/

/-- Contract for `ii_copy_ands(cx, ix)`. -/
def iiCopyAndsSpec : Spec [i64, i64] [] :=
  fun (cxPtr, ixPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (ix : IndInvCtxState) (ands : Array (UInt32 × UInt32))
      (dst0 : List (BitVec 32)) (R : Mem 64 → Prop),
      ands.size = s.A.toNat ∧
      2 * s.A.toNat + 1 < 2 ^ 32 ∧
      dst0.length = 2 * s.A.toNat ∧
      (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ array (t := i32) s.ands (wcAndsFlat ands) ⋆
        array (t := i32) ix.gate0 dst0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ array (t := i32) s.ands (wcAndsFlat ands) ⋆
          array (t := i32) ix.gate0 (iiPairsFlat ands.toList) ⋆ R) m' →
        Q () m'

/-- Contract for `ii_emit_cur_clause(cx, dp, pos, len, nd)`. -/
def iiEmitCurClauseSpec : Spec [i64, i64, i64, i32, i32] [i32] :=
  fun (cxPtr, dp, pos, len, nd, ()) m Q _ =>
    ∃ (s : WcCtxState) (invBs : List UInt8) (cl : List UInt32) (dst0 : List (BitVec 32))
      (R : Mem 64 → Prop),
      invBs.length = s.wit_len.toNat ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      parseInvLitsAux invBs s.L.toNat len.toNat pos.toNat [] =
        some (cl, pos.toNat + 4 * len.toNat) ∧
      2 * (s.I.toNat + s.L.toNat + 1) < 2 ^ 32 ∧
      2 * (nd.toNat + len.toNat) < 2 ^ 32 ∧
      dst0.length = 2 * len.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆ array (t := i32) dp dst0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆
          array (t := i32) dp (iiPairsFlat (IndInv.curClauseGates s.I.toNat nd.toNat cl)) ⋆
          R) m' →
        Q ((IndInv.curClauseEnd nd.toNat cl.length).toBitVec, ()) m'

/-- Address of gate slot `nd - n_pi - 1` inside `ix.gate0`. -/
def iiGateAddr (ix : IndInvCtxState) (nd : Nat) : BitVec 64 :=
  ix.gate0 + BitVec.ofNat 64 (8 * (nd - ix.n_pi.toNat - 1))

/-- Contract for `ii_emit_cur_inv(cx, ix, nd0)`. -/
def iiEmitCurInvSpec : Spec [i64, i64, i32] [i32, i32] :=
  fun (cxPtr, ixPtr, nd0, ()) m Q _ =>
    ∃ (s : WcCtxState) (ix : IndInvCtxState) (invBs : List UInt8) (cls : List (List UInt32))
      (dst0 : List (BitVec 32)) (R : Mem 64 → Prop),
      let res := IndInv.curInvAux s.I.toNat nd0.toNat 1 cls
      invBs.length = s.wit_len.toNat ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      parseInvClausesAux invBs s.L.toNat ix.n_clauses.toNat 16 [] = some (cls, invBs.length) ∧
      ix.n_pi.toNat + 1 ≤ nd0.toNat ∧
      2 * (s.I.toNat + s.L.toNat + 1) < 2 ^ 32 ∧
      2 * (nd0.toNat + cls.length + IndInv.totalLitsList cls) < 2 ^ 32 ∧
      dst0.length = 2 * (cls.length + IndInv.totalLitsList cls) ∧
      (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ bytesMem s.wit_ptr invBs ⋆
        array (t := i32) (iiGateAddr ix nd0.toNat) dst0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ bytesMem s.wit_ptr invBs ⋆
          array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat res.1) ⋆ R) m' →
        Q (res.2.1.toBitVec, BitVec.ofNat 32 res.2.2, ()) m'

/-- Contract for `ii_emit_cons_bad(cx, ix, inv_cur, nd0)`. -/
def iiEmitConsBadSpec : Spec [i64, i64, i32, i32] [i32, i32] :=
  fun (cxPtr, ixPtr, invCur, nd0, ()) m Q _ =>
    ∃ (s : WcCtxState) (ix : IndInvCtxState) (cons bad : Array UInt32)
      (dst0 out0 : List (BitVec 32)) (R : Mem 64 → Prop),
      let gEnd := IndInv.consChainEnd nd0.toNat (UInt32.ofBitVec invCur) s.C.toNat
      cons.size = s.C.toNat ∧
      ix.prop.toNat < bad.size ∧
      ix.n_pi.toNat + 1 ≤ nd0.toNat ∧
      2 * (nd0.toNat + s.C.toNat + 1) < 2 ^ 32 ∧
      dst0.length = 2 * (s.C.toNat + 1) ∧
      out0.length = 2 ∧
      (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ array (t := i32) s.cons (wcU32List cons) ⋆
        array (t := i32) s.bad (wcU32List bad) ⋆
        array (t := i32) (iiGateAddr ix nd0.toNat) dst0 ⋆
        array (t := i32) ix.out0 out0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ array (t := i32) s.cons (wcU32List cons) ⋆
          array (t := i32) s.bad (wcU32List bad) ⋆
          array (t := i32) (iiGateAddr ix nd0.toNat)
            (iiPairsFlat (IndInv.consGates nd0.toNat (UInt32.ofBitVec invCur) cons ++
              [IndInv.badGate nd0.toNat (UInt32.ofBitVec invCur) cons
                (bad.getD ix.prop.toNat 0)])) ⋆
          array (t := i32) ix.out0
            (iiPairsFlat [(UInt32.ofNat (2 * (nd0.toNat + s.C.toNat)), 0)]) ⋆ R) m' →
        Q (gEnd.toBitVec, BitVec.ofNat 32 (nd0.toNat + s.C.toNat + 1), ()) m'

/-- Contract for `ii_emit_nxt_clause(cx, dp, pos, len, nd, guard)`. -/
def iiEmitNxtClauseSpec : Spec [i64, i64, i64, i32, i32, i32] [i32] :=
  fun (cxPtr, dp, pos, len, nd, guard, ()) m Q _ =>
    ∃ (s : WcCtxState) (invBs : List UInt8) (lnxt : Array UInt32) (cl : List UInt32)
      (dst0 : List (BitVec 32)) (R : Mem 64 → Prop),
      invBs.length = s.wit_len.toNat ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      lnxt.size = s.L.toNat ∧
      parseInvLitsAux invBs s.L.toNat len.toNat pos.toNat [] =
        some (cl, pos.toNat + 4 * len.toNat) ∧
      2 * (nd.toNat + len.toNat) < 2 ^ 32 ∧
      dst0.length = 2 * len.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆
        array (t := i32) s.lnxt (wcU32List lnxt) ⋆ array (t := i32) dp dst0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr invBs ⋆
          array (t := i32) s.lnxt (wcU32List lnxt) ⋆
          array (t := i32) dp
            (iiPairsFlat (IndInv.nxtClauseGates lnxt nd.toNat (UInt32.ofBitVec guard) cl)) ⋆
          R) m' →
        Q ((IndInv.nxtClauseEnd nd.toNat (UInt32.ofBitVec guard) cl.length).toBitVec, ()) m'

/-- Contract for `ii_emit_nxt_inv(cx, ix, guard, nd0)`. -/
def iiEmitNxtInvSpec : Spec [i64, i64, i32, i32] [] :=
  fun (cxPtr, ixPtr, guard, nd0, ()) m Q _ =>
    ∃ (s : WcCtxState) (ix : IndInvCtxState) (invBs : List UInt8) (lnxt : Array UInt32)
      (cls : List (List UInt32)) (dst0 out0 : List (BitVec 32)) (R : Mem 64 → Prop),
      let res := IndInv.nxtInvAux lnxt nd0.toNat (UInt32.ofBitVec guard) cls
      invBs.length = s.wit_len.toNat ∧
      s.wit_ptr.toNat + invBs.length < 2 ^ 64 ∧
      lnxt.size = s.L.toNat ∧
      parseInvClausesAux invBs s.L.toNat ix.n_clauses.toNat 16 [] = some (cls, invBs.length) ∧
      ix.n_pi.toNat + 1 ≤ nd0.toNat ∧
      2 * (nd0.toNat + IndInv.totalLitsList cls) < 2 ^ 32 ∧
      2 * (1 + cls.length) < 2 ^ 32 ∧
      dst0.length = 2 * IndInv.totalLitsList cls ∧
      out0.length = 2 * cls.length ∧
      (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ bytesMem s.wit_ptr invBs ⋆
        array (t := i32) s.lnxt (wcU32List lnxt) ⋆
        array (t := i32) (iiGateAddr ix nd0.toNat) dst0 ⋆
        array (t := i32) (ix.out0 + 8#64) out0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ indInvCtxMem ixPtr ix ⋆ bytesMem s.wit_ptr invBs ⋆
          array (t := i32) s.lnxt (wcU32List lnxt) ⋆
          array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat res.1) ⋆
          array (t := i32) (ix.out0 + 8#64) (iiPairsFlat res.2) ⋆ R) m' →
        Q () m'

end

end LeanQbe.T.Examples.Cec.IndInv.Spec
