/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core

/-!
# BMC Unroller Internal Sub-Stage Contracts (`Cec/Bmc/Spec/Stages.lean`)

Pure FrameCalc V2 contracts (`Spec`) for the `8` internal `bmc_*` C0 functions of
`aigBmcModule` (`bmc_init` through `bmc_frame`).

Strictly pure (`0` theorems, `0` `meta import`, `0` `Src`/`Proofs` imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Bmc.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec

@[expose] public section

/-! ## 1. Initialization & Arena-Tail Setup -/

/-- Contract for `bmc_init(desc_ptr)`. -/
def bmcInitSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : BmcDescState) (workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      workBs.length = d.work_cap.toNat ∧
      (bmcDescMem descPtr d ⋆ bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (ret : BitVec 64) m',
        (ret = 0#64 →
          ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
            (bmcDescMem descPtr d ⋆ bytesMem d.work_ptr workBs' ⋆ R) m') →
        (ret ≠ 0#64 →
          ret = d.work_ptr ∧
          d.aig_ptr ≠ 0#64 ∧ d.work_ptr ≠ 0#64 ∧
          d.work_ptr.toNat % 8 = 0 ∧ wcCtxBytesNat ≤ d.work_cap.toNat ∧
          d.aig_ptr.toNat + d.aig_len.toNat < 2 ^ 64 ∧
          d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 ∧
          ∃ s : WcCtxState,
            s.aig_ptr = d.aig_ptr ∧ s.aig_len = d.aig_len ∧ s.aig_pos = 0#64 ∧
            s.wit_ptr = 0#64 ∧ s.wit_len = 0#64 ∧ s.wit_pos = 0#64 ∧
            s.work_ptr = d.work_ptr ∧ s.work_cap = d.work_cap ∧
            (bmcDescMem descPtr d ⋆ wcCtxMem d.work_ptr s ⋆
              region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                (d.work_cap.toNat - wcCtxBytesNat) ⋆ R) m') →
        Q (ret, ()) m'

/-- Free bytes after the `CEC2` output-pair area up to `work_ptr + work_cap`. -/
def bmcRestBytes (s : WcCtxState) (b : BmcCtxState) : Nat :=
  s.work_ptr.toNat + s.work_cap.toNat - (b.out0.toNat + 8 * (b.k.toNat + 1))

/-- Contract for `bmc_setup(cx, desc_ptr)`. -/
def bmcSetupSpec : Spec [i64, i64] [i64] :=
  fun (cxPtr, descPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (d : BmcDescState) (R : Mem 64 → Prop),
      cxPtr = s.work_ptr ∧
      WcArenaPtrs s ∧
      s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 ∧
      s.M.toNat ≤ wcAigerMaxMNat ∧
      s.M.toNat = s.I.toNat + s.L.toNat + s.A.toNat ∧
      (wcCtxMem cxPtr s ⋆ bmcDescMem descPtr d ⋆
        region (bmcTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m ∧
      ∀ (ret : BitVec 64) m',
        (ret = 0#64 →
          (wcCtxMem cxPtr s ⋆ bmcDescMem descPtr d ⋆
            region (bmcTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m') →
        (ret ≠ 0#64 →
          ret = bmcTail s ∧
          ∃ (b : BmcCtxState) (lm0 lm1 gJ oJ : List (BitVec 32)),
            b.prop = d.prop ∧ b.k = d.k ∧
            d.prop.toNat < s.n_bad.toNat ∧
            d.k.toNat + 1 ≤ cecMaxOut ∧
            b.n_pi.toNat = (d.k.toNat + 1) * s.I.toNat + s.L.toNat ∧
            b.blk.toNat = s.A.toNat + s.C.toNat + 1 ∧
            b.n_pi.toNat + 1 + (d.k.toNat + 1) * b.blk.toNat < cecMaxNodes ∧
            BmcTailPtrs s b ∧
            lm0.length = s.L.toNat ∧ lm1.length = s.L.toNat ∧
            gJ.length = 2 * ((d.k.toNat + 1) * b.blk.toNat) ∧
            oJ.length = 2 * (d.k.toNat + 1) ∧
            (wcCtxMem cxPtr s ⋆ bmcDescMem descPtr d ⋆ bmcCtxMem (bmcTail s) b ⋆
              array (t := i32) b.lm0 lm0 ⋆ array (t := i32) b.lm1 lm1 ⋆
              array (t := i32) (b.gate0 - 20#64)
                (bmcHdrWords b.n_pi.toNat ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
              array (t := i32) b.gate0 gJ ⋆ array (t := i32) b.out0 oJ ⋆
              region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1))) (bmcRestBytes s b) ⋆
              R) m') →
        Q (ret, ()) m'

/-! ## 2. Literal Remapping & Frame Emitters -/

/-- Contract for `bmc_lmap0(cx, bx)`. -/
def bmcLmap0Spec : Spec [i64, i64] [] :=
  fun (cxPtr, bxPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (b : BmcCtxState) (lrst : Array LatchReset) (lm0 : List (BitVec 32))
      (R : Mem 64 → Prop),
      lrst.size = s.L.toNat ∧ lm0.length = s.L.toNat ∧
      s.L.toNat ≤ b.n_pi.toNat ∧ b.n_pi.toNat + 1 < 2 ^ 32 ∧
      (wcCtxMem cxPtr s ⋆ bmcCtxMem bxPtr b ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆
        array (t := i32) b.lm0 lm0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ bmcCtxMem bxPtr b ⋆ bytesMem s.lrst (wcRstBytes lrst) ⋆
          array (t := i32) b.lm0
            (wcU32List (Bmc.lmap0Of (b.n_pi.toNat + 1 - s.L.toNat) lrst)) ⋆ R) m' →
        Q () m'

/-- Contract for `bmc_remap(cx, lm, pib, base, l)`. -/
def bmcRemapSpec : Spec [i64, i64, i32, i32, i32] [i32] :=
  fun (cxPtr, lmPtr, pib, base, l, ()) m Q _ =>
    ∃ (s : WcCtxState) (lm : Array UInt32) (R : Mem 64 → Prop),
      lm.size = s.L.toNat ∧ s.I.toNat + s.L.toNat < 2 ^ 32 ∧
      (wcCtxMem cxPtr s ⋆ array (t := i32) lmPtr (wcU32List lm) ⋆ R) m ∧
      Q ((Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat (UInt32.ofBitVec l)).toBitVec,
        ()) m

/-- Contract for `bmc_emit_ands(cx, lm, pib, base, dp)`. -/
def bmcEmitAndsSpec : Spec [i64, i64, i32, i32, i64] [] :=
  fun (cxPtr, lmPtr, pib, base, dp, ()) m Q _ =>
    ∃ (s : WcCtxState) (ands : Array (UInt32 × UInt32)) (lm : Array UInt32)
      (dst0 : List (BitVec 32)) (R : Mem 64 → Prop),
      lm.size = s.L.toNat ∧ s.I.toNat + s.L.toNat < 2 ^ 32 ∧
      ands.size = s.A.toNat ∧ 2 * s.A.toNat + 1 < 2 ^ 32 ∧
      dst0.length = 2 * s.A.toNat ∧
      (wcCtxMem cxPtr s ⋆ array (t := i32) s.ands (wcAndsFlat ands) ⋆
        array (t := i32) lmPtr (wcU32List lm) ⋆ array (t := i32) dp dst0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ array (t := i32) s.ands (wcAndsFlat ands) ⋆
          array (t := i32) lmPtr (wcU32List lm) ⋆
          array (t := i32) dp (bmcPairsFlat
            (Bmc.andGates (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat) ands)) ⋆
          R) m' →
        Q () m'

/-- Address of the first guard gate word of the frame whose ANDs start at node `base`. -/
def bmcGuardAddr (s : WcCtxState) (b : BmcCtxState) (base : Nat) : BitVec 64 :=
  b.gate0 + BitVec.ofNat 64 (8 * (base - b.n_pi.toNat - 1 + s.A.toNat))

/-- Contract for `bmc_emit_guard(cx, bx, lm, pib, base, g)`. -/
def bmcEmitGuardSpec : Spec [i64, i64, i64, i32, i32, i32] [i32] :=
  fun (cxPtr, bxPtr, lmPtr, pib, base, g, ()) m Q _ =>
    ∃ (s : WcCtxState) (b : BmcCtxState) (cons bad lm : Array UInt32)
      (dst0 : List (BitVec 32)) (R : Mem 64 → Prop),
      let rm := Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat
      let gEnd := Bmc.guardEnd s.A.toNat base.toNat (UInt32.ofBitVec g) s.C.toNat
      lm.size = s.L.toNat ∧ s.I.toNat + s.L.toNat < 2 ^ 32 ∧
      cons.size = s.C.toNat ∧ b.prop.toNat < bad.size ∧
      2 * s.C.toNat + 1 < 2 ^ 32 ∧ dst0.length = 2 * (s.C.toNat + 1) ∧
      b.n_pi.toNat + 1 ≤ base.toNat ∧ base.toNat - b.n_pi.toNat - 1 + s.A.toNat < 2 ^ 32 ∧
      (wcCtxMem cxPtr s ⋆ bmcCtxMem bxPtr b ⋆ array (t := i32) s.cons (wcU32List cons) ⋆
        array (t := i32) s.bad (wcU32List bad) ⋆ array (t := i32) lmPtr (wcU32List lm) ⋆
        array (t := i32) (bmcGuardAddr s b base.toNat) dst0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ bmcCtxMem bxPtr b ⋆ array (t := i32) s.cons (wcU32List cons) ⋆
          array (t := i32) s.bad (wcU32List bad) ⋆ array (t := i32) lmPtr (wcU32List lm) ⋆
          array (t := i32) (bmcGuardAddr s b base.toNat)
            (bmcPairsFlat (Bmc.guardGates s.A.toNat base.toNat (UInt32.ofBitVec g) rm cons ++
              [(gEnd, rm (bad.getD b.prop.toNat 0))])) ⋆ R) m' →
        Q (gEnd.toBitVec, ()) m'

/-- Contract for `bmc_advance(cx, lm, pib, base, ln)`. -/
def bmcAdvanceSpec : Spec [i64, i64, i32, i32, i64] [] :=
  fun (cxPtr, lmPtr, pib, base, lnPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (lnxt lm : Array UInt32) (ln0 : List (BitVec 32))
      (R : Mem 64 → Prop),
      lm.size = s.L.toNat ∧ s.I.toNat + s.L.toNat < 2 ^ 32 ∧
      lnxt.size = s.L.toNat ∧ ln0.length = s.L.toNat ∧
      (wcCtxMem cxPtr s ⋆ array (t := i32) s.lnxt (wcU32List lnxt) ⋆
        array (t := i32) lmPtr (wcU32List lm) ⋆ array (t := i32) lnPtr ln0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ array (t := i32) s.lnxt (wcU32List lnxt) ⋆
          array (t := i32) lmPtr (wcU32List lm) ⋆
          array (t := i32) lnPtr
            (wcU32List (lnxt.map (Bmc.remap s.I.toNat s.L.toNat lm pib.toNat base.toNat))) ⋆
          R) m' →
        Q () m'

/-! ## 3. One Unrolled Frame -/

/-- Contract for `bmc_frame(cx, bx, t, g, lm, ln)`: emits all gates and the output pair of frame
`t` and advances the latch map, in terms of the pure `Bmc` unroller of model `gm`. -/
def bmcFrameSpec : Spec [i64, i64, i32, i32, i64, i64] [i32] :=
  fun (cxPtr, bxPtr, t, g, lmPtr, lnPtr, ()) m Q _ =>
    ∃ (s : WcCtxState) (b : BmcCtxState) (gm : Aiger19) (i k : Nat)
      (ln0 dst0 out0 : List (BitVec 32)) (R : Mem 64 → Prop),
      let gateT := b.gate0 + BitVec.ofNat 64 (8 * (t.toNat * Bmc.blk gm))
      let outT := b.out0 + BitVec.ofNat 64 (8 * t.toNat)
      gm.Wf ∧ WcModelMatch s gm ∧ BmcCtxMatch b gm i k ∧ t.toNat ≤ k ∧
      g = (Bmc.guardIn gm k t.toNat).toBitVec ∧
      ln0.length = s.L.toNat ∧ dst0.length = 2 * Bmc.blk gm ∧ out0.length = 2 ∧
      (wcCtxMem cxPtr s ⋆ bmcCtxMem bxPtr b ⋆ bmcModelMem s gm ⋆
        array (t := i32) lmPtr (wcU32List (Bmc.lmapAt gm k t.toNat)) ⋆
        array (t := i32) lnPtr ln0 ⋆ array (t := i32) gateT dst0 ⋆
        array (t := i32) outT out0 ⋆ R) m ∧
      ∀ m',
        (wcCtxMem cxPtr s ⋆ bmcCtxMem bxPtr b ⋆ bmcModelMem s gm ⋆
          array (t := i32) lmPtr (wcU32List (Bmc.lmapAt gm k t.toNat)) ⋆
          array (t := i32) lnPtr (wcU32List (Bmc.lmapAt gm k (t.toNat + 1))) ⋆
          array (t := i32) gateT (bmcPairsFlat (Bmc.frameGates gm i k t.toNat)) ⋆
          array (t := i32) outT (bmcPairsFlat [(Bmc.outLit gm k t.toNat, 0)]) ⋆ R) m' →
        Q ((Bmc.guardIn gm k (t.toNat + 1)).toBitVec, ()) m'

end

end LeanQbe.T.Examples.Cec.Bmc.Spec
