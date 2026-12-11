/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core

/-!
# Internal Sub-Stage Contracts (`Cec/FrontDoor/Spec/Inv.lean`)

Pure specifications for `ParseAiger` and `StepMiter` helper functions shared across
`Cec.FrontDoor` and `Cec.FrontDoor19` (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

/-! ## 1. Header-Parametric Sub-Stage & Pair Contract Combinators -/

/-- Header-parametric contract for `fd_parse_aig_hdr` / `fd19_parse_hdr`. -/
@[expose] public def fdParseHdrSpecOf {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (wrapOk : List UInt8 → Hdr → Nat → Prop → Prop) :
    Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (bs : List UInt8) (R : Mem 64 → Prop),
      let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
      let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
      bufLen.toNat = bs.length ∧ bufPtr.toNat + bufLen.toNat < 2 ^ 64 ∧
      (fdCtxMem cxPtr s ⋆ bytesMem bufPtr bs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) m',
        (ok = true →
          ∃ (hdr : Hdr) (pos : Nat),
            wrapOk bs hdr pos
              (if isImpl == 0#32 then
                s' = { s with
                  M0 := BitVec.ofNat 32 (toHdr hdr).M, I0 := BitVec.ofNat 32 (toHdr hdr).I,
                  L0 := BitVec.ofNat 32 (toHdr hdr).L, O0 := BitVec.ofNat 32 (toHdr hdr).O,
                  A0 := BitVec.ofNat 32 (toHdr hdr).A, pos0 := BitVec.ofNat 64 pos }
               else
                s' = { s with
                  M1 := BitVec.ofNat 32 (toHdr hdr).M, I1 := BitVec.ofNat 32 (toHdr hdr).I,
                  L1 := BitVec.ofNat 32 (toHdr hdr).L, O1 := BitVec.ofNat 32 (toHdr hdr).O,
                  A1 := BitVec.ofNat 32 (toHdr hdr).A, pos1 := BitVec.ofNat 64 pos })) →
        (fdCtxMem cxPtr s' ⋆ bytesMem bufPtr bs ⋆ R) m' → Q (ok, ()) m'

/-- Shared dimension, `RMAP1`, and scratch-arena tail of `FdInitOk` and `Fd19InitOk`. -/
public abbrev FdInitOkTail (s : FdCtxState) (ctxPtr : BitVec 64)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (hdr0 hdr1 : AigerHdr) (rm : RMap) : Prop :=
  parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm ∧
  hdr0.I = hdr1.I ∧ hdr0.O = hdr1.O ∧ hdr0.O ≤ fdCecMaxOutNat ∧
  s.M0.toNat = hdr0.M ∧ s.I0.toNat = hdr0.I ∧ s.L0.toNat = hdr0.L ∧
  s.O0.toNat = hdr0.O ∧ s.A0.toNat = hdr0.A ∧
  s.M1.toNat = hdr1.M ∧ s.I1.toNat = hdr1.I ∧ s.L1.toNat = hdr1.L ∧
  s.O1.toNat = hdr1.O ∧ s.A1.toNat = hdr1.A ∧
  s.n_free.toNat = rm.nFree ∧ s.n_mapped.toNat = fdNMapped rm ∧
  s.n_pi_const.toNat = rm.piConsts.length ∧
  s.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree ∧
  s.n_gates_m.toNat = hdr0.A + hdr1.A ∧
  s.n_out_m.toNat = (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm) ∧
  s.n_out_m.toNat ≤ fdCecMaxOutNat ∧
  s.n_pi_m.toNat + 1 + s.n_gates_m.toNat < fdCecMaxNodesNat ∧
  s.cec2_len.toNat = 20 + 8 * s.n_gates_m.toNat + 8 * s.n_out_m.toNat ∧
  cec2Bs.length = s.cec2_len.toNat ∧
  piVal.length = hdr0.I ∧ r1Latch.length = hdr1.L ∧
  lnxt0.length = hdr0.L ∧ out0.length = hdr0.O ∧
  lnxt1.length = hdr1.L ∧ out1.length = hdr1.O ∧
  FdLayoutWf s ctxPtr aig0Bs aig1Bs rmapBs

/-- Shared header-bound + arena-tail invariant of `FdInitOk` (`v07`) and `Fd19InitOk` (`v19`). -/
@[expose] public def FdInitBase (s : FdCtxState) (ctxPtr : BitVec 64)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (hdr0 hdr1 : AigerHdr) (rm : RMap) : Prop :=
  (hdr0.M ≤ aigerMaxM ∧ hdr0.M = hdr0.I + hdr0.L + hdr0.A) ∧
  (hdr1.M ≤ aigerMaxM ∧ hdr1.M = hdr1.I + hdr1.L + hdr1.A) ∧
  FdInitOkTail s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
    piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm

/-- Predicate signature of `FdInitOk` / `Fd19InitOk` indexed by header type `Hdr`. -/
public abbrev FdInitOkPred (Hdr : Type) : Type :=
  FdCtxState → BitVec 64 → List UInt8 → List UInt8 → List UInt8 → List UInt8 →
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32) → List (BitVec 32) → Hdr → Hdr → RMap → Prop

/-- Header-parametric contract for `fd_parse_latches(cx, is_impl)`. -/
@[expose] public def fdParseLatchesSpecOf {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr) : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : Hdr) (rm : RMap) (R : Mem 64 → Prop),
      initOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (lnxt0' lnxt1' : List (BitVec 32)) m',
        (ok = true →
          if isImpl == 0#32 then
            ∃ arr lrst posEnd,
              parseLatchesAux aig0Bs (toHdr hdr0).I (toHdr hdr0).M (toHdr hdr0).L
                0 s.pos0.toNat #[] #[] = some (arr, lrst, posEnd) ∧
              s' = { s with pos0 := BitVec.ofNat 64 posEnd } ∧
              lnxt0' = arr.toList.map UInt32.toBitVec ∧ lnxt1' = lnxt1
          else
            ∃ arr lrst posEnd,
              parseLatchesAux aig1Bs (toHdr hdr1).I (toHdr hdr1).M (toHdr hdr1).L
                0 s.pos1.toNat #[] #[] = some (arr, lrst, posEnd) ∧
              s' = { s with pos1 := BitVec.ofNat 64 posEnd } ∧
              lnxt1' = arr.toList.map UInt32.toBitVec ∧ lnxt0' = lnxt0) →
        (ok = false → s' = s) →
        lnxt0'.length = (toHdr hdr0).L → lnxt1'.length = (toHdr hdr1).L →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0' out0 lnxt1' out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Header-parametric contract for `fd_parse_outs(cx, is_impl)`. -/
@[expose] public def fdParseOutsSpecOf {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr) : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : Hdr) (rm : RMap) (R : Mem 64 → Prop),
      initOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (out0' out1' : List (BitVec 32)) m',
        (ok = true →
          if isImpl == 0#32 then
            ∃ arr posEnd,
              parseAigOutsAux aig0Bs (toHdr hdr0).M (toHdr hdr0).O s.pos0.toNat #[] =
                some (arr, posEnd) ∧
              s' = { s with pos0 := BitVec.ofNat 64 posEnd } ∧
              out0' = arr.toList.map UInt32.toBitVec ∧ out1' = out1
          else
            ∃ arr posEnd,
              parseAigOutsAux aig1Bs (toHdr hdr1).M (toHdr hdr1).O s.pos1.toNat #[] =
                some (arr, posEnd) ∧
              s' = { s with pos1 := BitVec.ofNat 64 posEnd } ∧
              out1' = arr.toList.map UInt32.toBitVec ∧ out0' = out0) →
        (ok = false → s' = s) →
        out0'.length = (toHdr hdr0).O → out1'.length = (toHdr hdr1).O →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0 out0' lnxt1 out1' ⋆ R) m' →
        Q (ok, ()) m'

/-- Header-parametric contract for `fd_emit_ands(cx, is_impl)`. -/
@[expose] public def fdEmitAndsSpecOf {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr) : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : Hdr) (rm : RMap) (R : Mem 64 → Prop),
      let h0 := toHdr hdr0; let h1 := toHdr hdr1
      let piVal := fdPiValList rm h0.I
      let r1Latch := fdRemap1LatchList h0.I h0.L rm
      initOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (cec2Bs' : List UInt8) m',
        cec2Bs'.length = cec2Bs.length →
        (ok = true →
          if isImpl == 0#32 then
            ∃ arr posEnd,
              parseAigAndsAux aig0Bs h0.I h0.L h0.A 0 s.pos0.toNat #[] = some (arr, posEnd) ∧
              s' = { s with pos0 := BitVec.ofNat 64 posEnd } ∧
              cec2Bs'.take 20 = cec2Bs.take 20 ∧
              (cec2Bs'.drop 20).take (8 * h0.A) =
                u32sLE ((arr.toList.map fun (r1, r0) =>
                  (remapGoldLit h0.I h0.L s.n_pi_m.toNat rm.piConsts r1,
                   remapGoldLit h0.I h0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
                    fun g => [g.1.toNat, g.2.toNat]) ∧
              cec2Bs'.drop (20 + 8 * h0.A) = cec2Bs.drop (20 + 8 * h0.A)
          else
            ∃ arr posEnd,
              parseAigAndsAux aig1Bs h1.I h1.L h1.A 0 s.pos1.toNat #[] = some (arr, posEnd) ∧
              s' = { s with pos1 := BitVec.ofNat 64 posEnd } ∧
              cec2Bs'.take (20 + 8 * h0.A) = cec2Bs.take (20 + 8 * h0.A) ∧
              (cec2Bs'.drop (20 + 8 * h0.A)).take (8 * h1.A) =
                u32sLE ((arr.toList.map fun (r1, r0) =>
                  (remapImplLit h0.I h0.L h0.A s.n_pi_m.toNat rm r1,
                   remapImplLit h0.I h0.L h0.A s.n_pi_m.toNat rm r0)).flatMap
                    fun g => [g.1.toNat, g.2.toNat]) ∧
              cec2Bs'.drop (20 + 8 * (h0.A + h1.A)) =
                cec2Bs.drop (20 + 8 * (h0.A + h1.A))) →
        (ok = false → s' = s) →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Shared outer contract shell for `fd_init_ctx` / `fd19_init_ctx`. -/
@[expose] public def fdInitCtxSpecOf
    (okBranch : BitVec 64 → CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      (Mem 64 → Prop) → Post [i64] → Prop) : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧ aig0Bs.length = d.aig0_len.toNat ∧
      aig1Bs.length = d.aig1_len.toNat ∧ rmapBs.length = d.rmap_len.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ R) m ∧
      (∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m') ∧
      okBranch descPtr d aig0Bs aig1Bs rmapBs R Q

/-- Shared outer contract shell for `cec_build_aiger*_step_miter(desc_ptr)`. -/
@[expose] public def cecBuildStepMiterSpecOf
    (okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop) : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧ aig0Bs.length = d.aig0_len.toNat ∧
      aig1Bs.length = d.aig1_len.toNat ∧ rmapBs.length = d.rmap_len.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res ≠ 0#64 → okPost d aig0Bs aig1Bs rmapBs res workBs') →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m'

/-- Shared outer contract shell for `cec_check_aiger*_pair(desc_ptr, hints_ptr, hints_len)`. -/
@[expose] public def cecCheckPairSpecOf
    (miterRel : List UInt8 → List UInt8 → List UInt8 → (CecMiter → Prop) → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (descPtr, hintsPtr, hintsLen, ()) m Q _ =>
    ∃ (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
        (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧ aig0Bs.length = d.aig0_len.toNat ∧
      aig1Bs.length = d.aig1_len.toNat ∧ rmapBs.length = d.rmap_len.toNat ∧
      hintsBs.length = hintsLen.toNat ∧ workBs.length = d.work_cap.toNat ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) →
        (res = fdAccept64 → miterRel aig0Bs aig1Bs rmapBs MiterEquiv) →
        (res = fdSat64 → miterRel aig0Bs aig1Bs rmapBs MiterNonEquiv) →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m'

/-! ## 2. `FrontDoor` (`AigerHdr`) Sub-Stage Contracts -/

/-- Spec for `fd_parse_aig_hdr(cx, is_impl)`. -/
@[expose] public def fdParseAigHdrSpec : Spec [i64, i32] [.bool] :=
  fdParseHdrSpecOf (fun h : AigerHdr => h) fun bs hdr pos tail =>
    parseAigerHdr bs = some (hdr, pos) ∧ tail

/-- Spec for `fd_remap_gold_lit(cx, l)`. -/
@[expose] public def fdRemapGoldLitSpec : Spec [i64, i32] [i32] :=
  fun (cxPtr, l, ()) m Q _ =>
    ∃ (s : FdCtxState) (rm : RMap) (R : Mem 64 → Prop),
      (l.toNat / 2) ≤ s.M0.toNat ∧
      s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat ∧
      s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat ∧
      s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat ∧
      (fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆ R) m ∧
      Q ((remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
            (UInt32.ofBitVec l)).toBitVec, ()) m

/-- Spec for `fd_remap_impl_lit(cx, l)`. -/
@[expose] public def fdRemapImplLitSpec : Spec [i64, i32] [i32] :=
  fun (cxPtr, l, ()) m Q _ =>
    ∃ (s : FdCtxState) (rm : RMap) (R : Mem 64 → Prop),
      rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat ∧
      (l.toNat / 2) ≤ s.M1.toNat ∧
      s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat ∧
      s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree ∧
      s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat ∧
      (fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆ R) m ∧
      Q ((remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
            (UInt32.ofBitVec l)).toBitVec, ()) m

/-- Spec for `fd_scan_rmap(cx)`. -/
@[expose] public def fdScanRmapSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (rmapBs : List UInt8) (R : Mem 64 → Prop),
      s.rmap_len.toNat = rmapBs.length ∧
      (s.rmap_len ≠ 0#64 → s.rmap_ptr ≠ 0#64 ∧ s.rmap_ptr.toNat + s.rmap_len.toNat < 2 ^ 64) ∧
      (fdCtxMem cxPtr s ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) m',
        (ok = true → ∃ rm : RMap,
          parseRMap rmapBs s.I0.toNat s.L0.toNat s.L1.toNat = some rm ∧
          s' = { s with
            n_free := BitVec.ofNat 32 rm.nFree,
            n_mapped := BitVec.ofNat 32 (fdNMapped rm),
            n_pi_const := BitVec.ofNat 32 rm.piConsts.length }) →
        (fdCtxMem cxPtr s' ⋆ bytesMem s.rmap_ptr rmapBs ⋆ R) m' → Q (ok, ()) m'

/-- Non-layout fields of `FdCtxState` preserved by `fd_setup_layout`. -/
@[expose] public def FdSetupPreserves (s' s : FdCtxState) : Prop :=
  s'.aig0_ptr = s.aig0_ptr ∧ s'.aig0_len = s.aig0_len ∧ s'.pos0 = s.pos0 ∧
  s'.aig1_ptr = s.aig1_ptr ∧ s'.aig1_len = s.aig1_len ∧ s'.pos1 = s.pos1 ∧
  s'.rmap_ptr = s.rmap_ptr ∧ s'.rmap_len = s.rmap_len ∧
  s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧
  s'.M0 = s.M0 ∧ s'.I0 = s.I0 ∧ s'.L0 = s.L0 ∧ s'.O0 = s.O0 ∧ s'.A0 = s.A0 ∧
  s'.M1 = s.M1 ∧ s'.I1 = s.I1 ∧ s'.L1 = s.L1 ∧ s'.O1 = s.O1 ∧ s'.A1 = s.A1 ∧
  s'.n_free = s.n_free ∧ s'.n_mapped = s.n_mapped ∧ s'.n_pi_const = s.n_pi_const

/-- Spec for `fd_setup_layout(cx)`. -/
@[expose] public def fdSetupLayoutSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (workBs : List UInt8) (R : Mem 64 → Prop),
      s.work_ptr.toNat ≤ cxPtr.toNat ∧
      cxPtr.toNat + fdCtxBytesNat ≤ s.work_ptr.toNat + s.work_cap.toNat ∧
      s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 ∧
      workBs.length = cxPtr.toNat - s.work_ptr.toNat ∧
      s.O1 = s.O0 ∧ s.O0.toNat ≤ fdCecMaxOutNat ∧
      s.I0.toNat ≤ fdAigerMaxMNat ∧ s.L0.toNat ≤ fdAigerMaxMNat ∧
      s.A0.toNat ≤ fdAigerMaxMNat ∧ s.L1.toNat ≤ fdAigerMaxMNat ∧
      s.A1.toNat ≤ fdAigerMaxMNat ∧ s.n_free.toNat ≤ s.L1.toNat ∧
      s.n_mapped.toNat ≤ s.L1.toNat ∧
      (bytesMem s.work_ptr workBs ⋆ fdCtxMem cxPtr s ⋆
        region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
          (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (cec2Bs : List UInt8)
          (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) m',
        (ok = true →
          s'.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + s.n_free.toNat ∧
          s'.n_gates_m.toNat = s.A0.toNat + s.A1.toNat ∧
          s'.n_out_m.toNat =
            (if s.O0.toNat + s.n_mapped.toNat = 0 then 1 else s.O0.toNat + s.n_mapped.toNat) ∧
          s'.n_out_m.toNat ≤ fdCecMaxOutNat ∧
          s'.n_pi_m.toNat + 1 + s'.n_gates_m.toNat < fdCecMaxNodesNat ∧
          s'.cec2_len.toNat = 20 + 8 * s'.n_gates_m.toNat + 8 * s'.n_out_m.toNat ∧
          cec2Bs.length = s'.cec2_len.toNat ∧
          piVal.length = s.I0.toNat ∧ r1Latch.length = s.L1.toNat ∧
          lnxt0.length = s.L0.toNat ∧ out0.length = s.O0.toNat ∧
          lnxt1.length = s.L1.toNat ∧ out1.length = s.O1.toNat ∧
          ((fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1) ⋆ R) m' ∧
          FdSetupPreserves s' s ∧ FdArenaPtrs s' cxPtr) →
        (ok = false →
          (bytesMem s.work_ptr workBs ⋆ fdCtxMem cxPtr s' ⋆
            region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
              (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆ R) m') →
        Q (ok, ()) m'

/-- Well-dimensioned arena state after `fd_init_ctx` succeeds (`ctxPtr ≠ 0`). -/
@[expose] public def FdInitOk (s : FdCtxState) (ctxPtr : BitVec 64)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (hdr0 hdr1 : AigerHdr) (rm : RMap) : Prop :=
  (∃ pos0Init, parseAigerHdr aig0Bs = some (hdr0, pos0Init)) ∧
  (∃ pos1Init, parseAigerHdr aig1Bs = some (hdr1, pos1Init)) ∧
  FdInitOkTail s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
    piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm

/-- Spec for `fd_fill_tables(cx)`. -/
@[expose] public def fdFillTablesSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr) (rm : RMap) (aig0Bs aig1Bs : List UInt8) (R : Mem 64 → Prop),
      FdInitBase s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ m',
        (bytesMem s.rmap_ptr rmapBs ⋆ fdArenaMem s cxPtr cec2Bs
          (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
          lnxt0 out0 lnxt1 out1 ⋆ R) m' → Q () m'

/-- Spec for `fd_parse_latches(cx, is_impl)`. -/
@[expose] public def fdParseLatchesSpec : Spec [i64, i32] [.bool] :=
  fdParseLatchesSpecOf (fun h => h) FdInitOk

/-- Spec for `fd_parse_outs(cx, is_impl)`. -/
@[expose] public def fdParseOutsSpec : Spec [i64, i32] [.bool] :=
  fdParseOutsSpecOf (fun h => h) FdInitOk

/-- Spec for `fd_emit_ands(cx, is_impl)`. -/
@[expose] public def fdEmitAndsSpec : Spec [i64, i32] [.bool] :=
  fdEmitAndsSpecOf (fun h => h) FdInitOk

/-- Spec for `fd_emit_po_pairs(cx)`. -/
@[expose] public def fdEmitPoPairsSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (hdr0 hdr1 : AigerHdr) (rm : RMap)
        (g0 g1 : AigerSeq) (R : Mem 64 → Prop),
      let piVal := fdPiValList rm hdr0.I
      let r1Latch := fdRemap1LatchList hdr0.I hdr0.L rm
      FdInitBase s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      out0 = g0.outs.toList.map UInt32.toBitVec ∧
      out1 = g1.outs.toList.map UInt32.toBitVec ∧
      g0.Wf ∧ g1.Wf ∧ g0.I = hdr0.I ∧ g0.L = hdr0.L ∧ g0.O = hdr0.O ∧ g0.A = hdr0.A ∧
      g1.I = hdr1.I ∧ g1.L = hdr1.L ∧ g1.O = hdr1.O ∧ g1.A = hdr1.A ∧
      (fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (cec2Bs' : List UInt8) m',
        cec2Bs'.length = cec2Bs.length →
        cec2Bs'.take 20 = u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat,
          s.n_pi_m.toNat, s.n_gates_m.toNat, s.n_out_m.toNat] →
        (cec2Bs'.drop 20).take (8 * s.n_gates_m.toNat) =
          (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat) →
        (cec2Bs'.drop (20 + 8 * s.n_gates_m.toNat)).take (8 * hdr0.O) =
          u32sLE (((List.ofFn fun j : Fin hdr0.O =>
            (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD j.val 0),
             remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm (g1.outs.getD j.val 0)))).flatMap
              fun q => [q.1.toNat, q.2.toNat]) →
        cec2Bs'.drop (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) =
          cec2Bs.drop (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) →
        (fdArenaMem s cxPtr cec2Bs' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' → Q () m'

/-- Spec for `fd_emit_latch_pairs(cx)`. -/
@[expose] public def fdEmitLatchPairsSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (hdr0 hdr1 : AigerHdr) (rm : RMap)
        (p : CecProb) (g0 g1 : AigerSeq) (R : Mem 64 → Prop),
      let piVal := fdPiValList rm hdr0.I
      let r1Latch := fdRemap1LatchList hdr0.I hdr0.L rm
      FdInitBase s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      lnxt0 = g0.latchNext.toList.map UInt32.toBitVec ∧
      lnxt1 = g1.latchNext.toList.map UInt32.toBitVec ∧
      g0.Wf ∧ g1.Wf ∧ g0.I = hdr0.I ∧ g0.L = hdr0.L ∧ g0.O = hdr0.O ∧ g0.A = hdr0.A ∧
      g1.I = hdr1.I ∧ g1.L = hdr1.L ∧ g1.O = hdr1.O ∧ g1.A = hdr1.A ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      cec2Bs.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) =
        (encodeCecProbOf p).take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) ∧
      (bytesMem s.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (cec2Bs' : List UInt8) m', cec2Bs' = encodeCecProbOf p →
        (bytesMem s.rmap_ptr rmapBs ⋆
          fdArenaMem s cxPtr cec2Bs' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' → Q () m'

/-- Spec for `fd_init_ctx(desc_ptr)`. -/
@[expose] public def fdInitCtxSpec : Spec [i64] [i64] :=
  fdInitCtxSpecOf fun descPtr d aig0Bs aig1Bs rmapBs R Q =>
    ∀ (cxPtr : BitVec 64) (s : FdCtxState) (cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr) (rm : RMap) m',
      cxPtr ≠ 0#64 →
      FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm →
      parseAigerHdr aig0Bs = some (hdr0, s.pos0.toNat) →
      parseAigerHdr aig1Bs = some (hdr1, s.pos1.toNat) →
      s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
      s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, ()) m'

end LeanQbe.T.Examples.Cec.FrontDoor.Spec
