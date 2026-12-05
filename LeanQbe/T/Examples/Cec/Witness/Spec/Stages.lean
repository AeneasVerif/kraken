/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Spec.Core

/-!
# Internal Sub-Stage Contracts (`Cec/Witness/Spec/Stages.lean`)

Pure FrameCalc V2 contracts (`Spec`) for all 15 internal C0 functions of `aigWitnessModule`
(`wc_init` through `wc_drain_frames`).

Strictly pure (`0` theorems, `0` `meta import`, `0` `Src`/`Proofs` imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)

@[expose] public section

/-! ## 1. Initialization, Header Parsing & Layout -/

/-- Contract for `wc_init(desc_ptr)`. -/
def wcInitSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : WitDescState) (workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      workBs.length = d.work_cap.toNat ∧
      (witDescMem descPtr d ⋆ bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (ret : BitVec 64) m',
        (ret = 0#64 →
          ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
            (witDescMem descPtr d ⋆ bytesMem d.work_ptr workBs' ⋆ R) m') →
        (ret ≠ 0#64 →
          ret = d.work_ptr ∧
          d.aig_ptr ≠ 0#64 ∧ d.wit_ptr ≠ 0#64 ∧ d.work_ptr ≠ 0#64 ∧
          d.work_ptr.toNat % 8 = 0 ∧ wcCtxBytesNat ≤ d.work_cap.toNat ∧
          d.aig_ptr.toNat + d.aig_len.toNat < 2 ^ 64 ∧
          d.wit_ptr.toNat + d.wit_len.toNat < 2 ^ 64 ∧
          d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 ∧
          ∃ s : WcCtxState,
            s.aig_ptr = d.aig_ptr ∧ s.aig_len = d.aig_len ∧ s.aig_pos = 0#64 ∧
            s.wit_ptr = d.wit_ptr ∧ s.wit_len = d.wit_len ∧ s.wit_pos = 0#64 ∧
            s.work_ptr = d.work_ptr ∧ s.work_cap = d.work_cap ∧
            (witDescMem descPtr d ⋆ wcCtxMem d.work_ptr s ⋆
              region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                (d.work_cap.toNat - wcCtxBytesNat) ⋆ R) m') →
        Q (ret, ()) m'

/-- Contract for `wc_parse_hdr(cx)`. -/
def wcParseHdrSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (aigBs : List UInt8) (R : Mem 64 → Prop),
      s.aig_len.toNat = aigBs.length ∧
      s.aig_ptr.toNat + s.aig_len.toNat < 2 ^ 64 ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) m',
        (ok = true →
          ∃ (hdr : AigerHdr19) (p1 : Nat),
            parseAigerHdr19 aigBs = some (hdr, p1) ∧
            s' = { s with
              M := BitVec.ofNat 32 hdr.M
              I := BitVec.ofNat 32 hdr.I
              L := BitVec.ofNat 32 hdr.L
              O := BitVec.ofNat 32 hdr.O
              A := BitVec.ofNat 32 hdr.A
              B := BitVec.ofNat 32 hdr.B
              C := BitVec.ofNat 32 hdr.C
              J := BitVec.ofNat 32 hdr.J
              F := BitVec.ofNat 32 hdr.F
              n_bad := BitVec.ofNat 32 (if hdr.B = 0 then hdr.O else hdr.B)
              aig_pos := BitVec.ofNat 64 p1 } ∧
            WcHdrMatch s' hdr ∧
            s'.aig_pos.toNat = p1) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_layout(cx)`. -/
def wcLayoutSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (R : Mem 64 → Prop),
      cxPtr = s.work_ptr ∧
      wcCtxBytesNat ≤ s.work_cap.toNat ∧
      s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      (wcCtxMem s.work_ptr s ⋆
        region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
          (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m ∧
      ∀ (ok : Bool) m',
        (ok = true →
          ∃ (s' : WcCtxState) (lnxt : List (BitVec 32)) (lrst : List UInt8)
            (bad cons ands : List (BitVec 32)) (val st : List UInt8),
            WcLayoutPreserves s' s ∧
            WcArenaPtrs s' ∧
            lnxt.length = s.L.toNat ∧ lrst.length = s.L.toNat ∧
            bad.length = s.n_bad.toNat ∧ cons.length = s.C.toNat ∧
            ands.length = 2 * s.A.toNat ∧ val.length = s.M.toNat + 1 ∧
            st.length = s.L.toNat ∧
            (wcArenaMem s' lnxt lrst bad cons ands val st ⋆ R) m') →
        (ok = false →
          (wcCtxMem s.work_ptr s ⋆
            region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
              (s.work_cap.toNat - wcCtxBytesNat) ⋆ R) m') →
        Q (ok, ()) m'

/-! ## 2. AIGER 1.9 Section Loaders -/

/-- Contract for `wc_load_latches(cx)`. -/
def wcLoadLatchesSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (aigBs : List UInt8) (lnxt0 : List (BitVec 32)) (lrst0 : List UInt8)
      (R : Mem 64 → Prop),
      s.aig_len.toNat = aigBs.length ∧
      s.aig_ptr.toNat + s.aig_len.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      s.M.toNat = s.I.toNat + s.L.toNat + s.A.toNat ∧
      lnxt0.length = s.L.toNat ∧ lrst0.length = s.L.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.aig_ptr aigBs ⋆
        array (t := i32) s.lnxt lnxt0 ⋆ bytesMem s.lrst lrst0 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) (lnxt1 : List (BitVec 32)) (lrst1 : List UInt8) m',
        lnxt1.length = s.L.toNat → lrst1.length = s.L.toNat →
        (ok = true →
          ∃ (ln : Array UInt32) (lr : Array LatchReset) (p2 : Nat),
            parseLatchesAux aigBs s.I.toNat s.M.toNat s.L.toNat 0 s.aig_pos.toNat #[] #[] =
              some (ln, lr, p2) ∧
            s' = { s with aig_pos := BitVec.ofNat 64 p2 } ∧
            s'.aig_pos.toNat = p2 ∧
            lnxt1 = wcU32List ln ∧
            lrst1 = wcRstBytes lr) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.aig_ptr aigBs ⋆
          array (t := i32) s.lnxt lnxt1 ⋆ bytesMem s.lrst lrst1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_load_lits(cx, dst_ptr, cnt)`. -/
def wcLoadLitsSpec : Spec [i64, i64, i32] [.bool] :=
  fun (cxPtr, dstPtr, cnt, ()) m Q _ =>
    ∃ (s : WcCtxState) (aigBs : List UInt8) (dst0 : List (BitVec 32)) (R : Mem 64 → Prop),
      s.aig_len.toNat = aigBs.length ∧
      s.aig_ptr.toNat + s.aig_len.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      dst0.length = cnt.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.aig_ptr aigBs ⋆
        array (t := i32) dstPtr dst0 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) (dst1 : List (BitVec 32)) m',
        dst1.length = cnt.toNat →
        (ok = true →
          ∃ (arr : Array UInt32) (pNext : Nat),
            parseLitSecAux aigBs s.M.toNat cnt.toNat s.aig_pos.toNat #[] =
              some (arr, pNext) ∧
            s' = { s with aig_pos := BitVec.ofNat 64 pNext } ∧
            s'.aig_pos.toNat = pNext ∧
            dst1 = wcU32List arr) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.aig_ptr aigBs ⋆
          array (t := i32) dstPtr dst1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_skip_jf(cx)`. -/
def wcSkipJfSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (aigBs : List UInt8) (R : Mem 64 → Prop),
      s.aig_len.toNat = aigBs.length ∧
      s.aig_ptr.toNat + s.aig_len.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) m',
        (ok = true →
          ∃ (jSizes : Array Nat) (justice : Array (Array UInt32)) (fair : Array UInt32)
            (p6 p7 p8 : Nat),
            parseJusticeSizesAux aigBs s.J.toNat s.aig_pos.toNat #[] = some (jSizes, p6) ∧
            parseJusticeLitsAux aigBs s.M.toNat jSizes 0 p6 #[] = some (justice, p7) ∧
            parseLitSecAux aigBs s.M.toNat s.F.toNat p7 #[] = some (fair, p8) ∧
            s' = { s with aig_pos := BitVec.ofNat 64 p8 } ∧
            s'.aig_pos.toNat = p8) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_load_ands(cx)`. -/
def wcLoadAndsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (aigBs : List UInt8) (ands0 : List (BitVec 32)) (R : Mem 64 → Prop),
      s.aig_len.toNat = aigBs.length ∧
      s.aig_ptr.toNat + s.aig_len.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      s.M.toNat = s.I.toNat + s.L.toNat + s.A.toNat ∧
      ands0.length = 2 * s.A.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.aig_ptr aigBs ⋆
        array (t := i32) s.ands ands0 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) (ands1 : List (BitVec 32)) m',
        ands1.length = 2 * s.A.toNat →
        (ok = true →
          ∃ (ands : Array (UInt32 × UInt32)) (p9 : Nat),
            parseAigAndsAux aigBs s.I.toNat s.L.toNat s.A.toNat 0 s.aig_pos.toNat #[] =
              some (ands, p9) ∧
            s' = { s with aig_pos := BitVec.ofNat 64 p9 } ∧
            s'.aig_pos.toNat = p9 ∧
            ands1 = wcAndsFlat ands) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.aig_ptr aigBs ⋆
          array (t := i32) s.ands ands1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_load_aiger(cx)`. -/
def wcLoadAigerSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (hdr : AigerHdr19) (aigBs : List UInt8)
      (lnxt0 : List (BitVec 32)) (lrst0 : List UInt8)
      (bad0 cons0 ands0 : List (BitVec 32)) (val0 st0 : List UInt8)
      (R : Mem 64 → Prop),
      cxPtr = s.work_ptr ∧
      s.aig_len.toNat = aigBs.length ∧
      s.aig_ptr.toNat + s.aig_len.toNat < 2 ^ 64 ∧
      parseAigerHdr19 aigBs = some (hdr, s.aig_pos.toNat) ∧
      WcHdrMatch s hdr ∧
      lnxt0.length = s.L.toNat ∧ lrst0.length = s.L.toNat ∧
      bad0.length = s.n_bad.toNat ∧ cons0.length = s.C.toNat ∧
      ands0.length = 2 * s.A.toNat ∧ val0.length = s.M.toNat + 1 ∧
      st0.length = s.L.toNat ∧
      (wcArenaMem s lnxt0 lrst0 bad0 cons0 ands0 val0 st0 ⋆
        bytesMem s.aig_ptr aigBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState)
        (lnxt1 : List (BitVec 32)) (lrst1 : List UInt8)
        (bad1 cons1 ands1 : List (BitVec 32)) m',
        lnxt1.length = s.L.toNat → lrst1.length = s.L.toNat →
        bad1.length = s.n_bad.toNat → cons1.length = s.C.toNat →
        ands1.length = 2 * s.A.toNat →
        (∃ p', s' = { s with aig_pos := p' }) →
        (ok = true →
          ∃ g : Aiger19,
            parseAiger19 aigBs = some g ∧
            g.base.I = s.I.toNat ∧ g.base.L = s.L.toNat ∧
            g.base.O = s.O.toNat ∧ g.base.A = s.A.toNat ∧
            g.base.M = s.M.toNat ∧ g.badLits.size = s.n_bad.toNat ∧
            g.cons.size = s.C.toNat ∧
            lnxt1 = wcU32List g.base.latchNext ∧
            lrst1 = wcRstBytes g.base.latchReset ∧
            bad1 = wcU32List g.badLits ∧
            cons1 = wcU32List g.cons ∧
            ands1 = wcAndsFlat g.base.ands) →
        (wcArenaMem s' lnxt1 lrst1 bad1 cons1 ands1 val0 st0 ⋆
          bytesMem s.aig_ptr aigBs ⋆ R) m' →
        Q (ok, ()) m'

/-! ## 3. Witness Parsing & Frame Simulation -/

/-- Contract for `wc_wit_head(cx)`. -/
def wcWitHeadSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (witBs : List UInt8) (R : Mem 64 → Prop),
      s.wit_len.toNat = witBs.length ∧
      s.wit_ptr.toNat + s.wit_len.toNat < 2 ^ 64 ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr witBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) m',
        (ok = true →
          ∃ (p1 p2 p3 p4 p5 : Nat) (prop32 : UInt32),
            parseCh witBs 0 49 = some p1 ∧
            parseCh witBs p1 10 = some p2 ∧
            parseCh witBs p2 98 = some p3 ∧
            parseDec witBs p3 = some (prop32, p4) ∧
            parseCh witBs p4 10 = some p5 ∧
            prop32.toNat < s.n_bad.toNat ∧
            s' = { s with prop := prop32.toBitVec, wit_pos := BitVec.ofNat 64 p5 } ∧
            s'.wit_pos.toNat = p5) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.wit_ptr witBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_parse_bits(cx, dst_ptr, cnt)`. -/
def wcParseBitsSpec : Spec [i64, i64, i32] [.bool] :=
  fun (cxPtr, dstPtr, cnt, ()) m Q _ =>
    ∃ (s : WcCtxState) (witBs dst0 : List UInt8) (R : Mem 64 → Prop),
      s.wit_len.toNat = witBs.length ∧
      s.wit_ptr.toNat + s.wit_len.toNat < 2 ^ 64 ∧
      dst0.length = cnt.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr witBs ⋆ bytesMem dstPtr dst0 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) (dst1 : List UInt8) m',
        dst1.length = cnt.toNat →
        (ok = true →
          ∃ (bits : Array (Option Bool)) (pNext : Nat),
            parseWitBitsLine witBs cnt.toNat s.wit_pos.toNat = some (bits, pNext) ∧
            s' = { s with wit_pos := BitVec.ofNat 64 pNext } ∧
            s'.wit_pos.toNat = pNext ∧
            s.wit_pos.toNat < pNext ∧
            dst1 = wcBitsToBytes bits) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.wit_ptr witBs ⋆ bytesMem dstPtr dst1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_init_state(cx)`. -/
def wcInitStateSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (g : Aiger19) (witBs st0 : List UInt8) (R : Mem 64 → Prop),
      s.wit_len.toNat = witBs.length ∧
      s.wit_ptr.toNat + s.wit_len.toNat < 2 ^ 64 ∧
      g.base.L = s.L.toNat ∧
      g.base.latchReset.size = g.base.L ∧
      st0.length = s.L.toNat ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr witBs ⋆
        bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
        bytesMem s.state st0 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) (st1 : List UInt8) m',
        st1.length = s.L.toNat →
        (ok = true →
          ∃ (init : Array (Option Bool)) (p6 : Nat),
            parseWitBitsLine witBs g.base.L s.wit_pos.toNat = some (init, p6) ∧
            s' = { s with wit_pos := BitVec.ofNat 64 p6 } ∧
            s'.wit_pos.toNat = p6 ∧
            (let w0 : Witness19 := { prop := 0, init := init, frames := #[] }
             w0.initCompat g ∧ st1 = wcBitsVecBytes (w0.groundInit g))) →
        (ok = false → s' = s) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.wit_ptr witBs ⋆
          bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
          bytesMem s.state st1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_eval_frame(cx)`. -/
def wcEvalFrameSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L)
      (val0 : List UInt8) (R : Mem 64 → Prop),
      g.Wf ∧
      g.I = s.I.toNat ∧ g.L = s.L.toNat ∧ g.A = s.A.toNat ∧ g.M = s.M.toNat ∧
      val0.length = g.M + 1 ∧
      (∀ i : Fin g.I, val0[1 + i.val]? = some (wcBoolByte (inp i))) ∧
      (wcCtxMem cxPtr s ⋆
        array (t := i32) s.ands (wcAndsFlat g.ands) ⋆
        bytesMem s.val val0 ⋆
        bytesMem s.state (wcBitsVecBytes st) ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆
          array (t := i32) s.ands (wcAndsFlat g.ands) ⋆
          bytesMem s.val (wcEvalVals g inp st) ⋆
          bytesMem s.state (wcBitsVecBytes st) ⋆ R) m' →
        Q () m'

/-- Contract for `wc_check_cons(cx)`. -/
def wcCheckConsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (g : Aiger19) (inp : Bits g.base.I) (st : Bits g.base.L)
      (R : Mem 64 → Prop),
      g.Wf ∧
      g.cons.size = s.C.toNat ∧
      (wcCtxMem cxPtr s ⋆
        array (t := i32) s.cons (wcU32List g.cons) ⋆
        bytesMem s.val (wcEvalVals g.base inp st) ⋆ R) m ∧
      ∀ (ok : Bool),
        (ok = true → ∀ c ∈ g.cons.toList, g.base.evalLit inp st c = true) →
        Q (ok, ()) m

/-- Contract for `wc_step_state(cx)`. -/
def wcStepStateSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L)
      (st0 : List UInt8) (R : Mem 64 → Prop),
      g.Wf ∧
      g.L = s.L.toNat ∧
      st0.length = g.L ∧
      (wcCtxMem cxPtr s ⋆
        array (t := i32) s.lnxt (wcU32List g.latchNext) ⋆
        bytesMem s.val (wcEvalVals g inp st) ⋆
        bytesMem s.state st0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆
          array (t := i32) s.lnxt (wcU32List g.latchNext) ⋆
          bytesMem s.val (wcEvalVals g inp st) ⋆
          bytesMem s.state (wcBitsVecBytes (g.toSeqCircuit.nextState inp st)) ⋆ R) m' →
        Q () m'

/-- Contract for `wc_drain_frames(cx)`. -/
def wcDrainFramesSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (witBs val0 : List UInt8) (R : Mem 64 → Prop),
      s.wit_len.toNat = witBs.length ∧
      s.wit_ptr.toNat + s.wit_len.toNat < 2 ^ 64 ∧
      s.I.toNat ≤ s.M.toNat ∧
      val0.length = s.M.toNat + 1 ∧
      (wcCtxMem cxPtr s ⋆ bytesMem s.wit_ptr witBs ⋆ bytesMem s.val val0 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : WcCtxState) (val1 : List UInt8) m',
        val1.length = s.M.toNat + 1 →
        (∃ p', s' = { s with wit_pos := p' }) →
        (ok = true →
          ∀ acc : Array (Array (Option Bool)), 0 < acc.size →
            ∃ frames : Array (Array (Option Bool)),
              parseWitnessFramesAux witBs s.I.toNat s.wit_pos.toNat acc = some frames ∧
              acc.size ≤ frames.size ∧
              ∀ u < acc.size, frames[u]? = acc[u]?) →
        (wcCtxMem cxPtr s' ⋆ bytesMem s.wit_ptr witBs ⋆ bytesMem s.val val1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for `wc_run_frames(cx)`: simulates frames until bad hit + drain (`10#64`) or
reject (`0#64`). -/
def wcRunFramesSpec : Spec [i64] [i64] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (g : Aiger19) (witBs val0 : List UInt8)
      (init : Array (Option Bool)) (p1 p2 p3 p4 p5 p6 : Nat) (prop32 : UInt32)
      (R : Mem 64 → Prop),
      g.Wf ∧
      s.wit_len.toNat = witBs.length ∧
      s.wit_ptr.toNat + s.wit_len.toNat < 2 ^ 64 ∧
      g.base.I = s.I.toNat ∧ g.base.L = s.L.toNat ∧
      g.base.A = s.A.toNat ∧ g.base.M = s.M.toNat ∧
      g.badLits.size = s.n_bad.toNat ∧ g.cons.size = s.C.toNat ∧
      val0.length = g.base.M + 1 ∧
      parseCh witBs 0 49 = some p1 ∧
      parseCh witBs p1 10 = some p2 ∧
      parseCh witBs p2 98 = some p3 ∧
      parseDec witBs p3 = some (prop32, p4) ∧
      parseCh witBs p4 10 = some p5 ∧
      parseWitBitsLine witBs g.base.L p5 = some (init, p6) ∧
      prop32.toNat < g.badLits.size ∧
      s.prop = prop32.toBitVec ∧
      s.wit_pos.toNat = p6 ∧
      Witness19.initCompat g { prop := 0, init := init, frames := #[] } ∧
      (wcCtxMem cxPtr s ⋆
        array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
        array (t := i32) s.bad (wcU32List g.badLits) ⋆
        array (t := i32) s.cons (wcU32List g.cons) ⋆
        array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
        bytesMem s.val val0 ⋆
        bytesMem s.state (wcBitsVecBytes
          (Witness19.groundInit g { prop := 0, init := init, frames := #[] })) ⋆
        bytesMem s.wit_ptr witBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (s' : WcCtxState) (val1 st1 : List UInt8) m',
        val1.length = g.base.M + 1 →
        st1.length = g.base.L →
        (∃ p', s' = { s with wit_pos := p' }) →
        (res = wcSat64 ∨ res = wcReject64) →
        (res = wcSat64 →
          ∃ (w : Witness19) (t : Nat),
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧
            WitnessHits g w t ∧
            g.BadReachableAt w.prop t) →
        (wcCtxMem cxPtr s' ⋆
          array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
          array (t := i32) s.bad (wcU32List g.badLits) ⋆
          array (t := i32) s.cons (wcU32List g.cons) ⋆
          array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
          bytesMem s.val val1 ⋆
          bytesMem s.state st1 ⋆
          bytesMem s.wit_ptr witBs ⋆ R) m' →
        Q (res, ()) m'

end

end LeanQbe.T.Examples.Cec.Witness.Spec
