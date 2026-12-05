/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.Seq.Aiger19

/-!
# AIGER 1.9 Front-Door Sub-Stage Contracts (`Cec/FrontDoor19/Spec/Inv.lean`)

Pure specifications for `Parse19`, `CheckReset`, and AIGER 1.9-adapted latch/output/AND
sub-stages shared with `Cec.FrontDoor19.Proofs` (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

/-- Array-level reset-compatibility predicate matching `ResetCompat`. -/
@[expose] public def Fd19ResetCompatArrays
    (lr0 lr1 : Array LatchReset) (rm : RMap) (L1 : Nat) : Prop :=
  ∀ j < L1,
    match rm.entries.getD j .free with
    | .goldBit idx inv =>
      ∃ b : Bool,
        lr1.getD j .undef = LatchReset.ofBool b ∧
        lr0.getD idx .undef = LatchReset.ofBool (b ^^ inv)
    | .constVal v =>
      lr1.getD j .undef = LatchReset.ofBool v
    | .free => True

/-- Well-dimensioned AIGER 1.9 arena state after `fd19_init_ctx` (`C0 = 0`, `C1 = 0`). -/
@[expose] public def Fd19InitOk (s : FdCtxState) (ctxPtr : BitVec 64)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (hdr0 hdr1 : AigerHdr19) (rm : RMap) : Prop :=
  (∃ pos0Init, parseAigerHdr19 aig0Bs = some (hdr0, pos0Init)) ∧
  (∃ pos1Init, parseAigerHdr19 aig1Bs = some (hdr1, pos1Init)) ∧
  hdr0.C = 0 ∧ hdr1.C = 0 ∧
  parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm ∧
  hdr0.I = hdr1.I ∧ hdr0.O = hdr1.O ∧ hdr0.O ≤ fdCecMaxOutNat ∧
  s.M0.toNat = hdr0.M ∧ s.I0.toNat = hdr0.I ∧ s.L0.toNat = hdr0.L ∧
  s.O0.toNat = hdr0.O ∧ s.A0.toNat = hdr0.A ∧
  s.M1.toNat = hdr1.M ∧ s.I1.toNat = hdr1.I ∧ s.L1.toNat = hdr1.L ∧
  s.O1.toNat = hdr1.O ∧ s.A1.toNat = hdr1.A ∧
  s.n_free.toNat = rm.nFree ∧
  s.n_mapped.toNat = fdNMapped rm ∧
  s.n_pi_const.toNat = rm.piConsts.length ∧
  s.n_pi_m.toNat = hdr0.I + hdr0.L + rm.nFree ∧
  s.n_gates_m.toNat = hdr0.A + hdr1.A ∧
  s.n_out_m.toNat =
    (if hdr0.O + fdNMapped rm = 0 then 1 else hdr0.O + fdNMapped rm) ∧
  s.n_out_m.toNat ≤ fdCecMaxOutNat ∧
  s.n_pi_m.toNat + 1 + s.n_gates_m.toNat < fdCecMaxNodesNat ∧
  s.cec2_len.toNat = 20 + 8 * s.n_gates_m.toNat + 8 * s.n_out_m.toNat ∧
  cec2Bs.length = s.cec2_len.toNat ∧
  piVal.length = hdr0.I ∧ r1Latch.length = hdr1.L ∧
  lnxt0.length = hdr0.L ∧ out0.length = hdr0.O ∧
  lnxt1.length = hdr1.L ∧ out1.length = hdr1.O ∧
  FdLayoutWf s ctxPtr aig0Bs aig1Bs rmapBs

/-- Spec for `fd19_parse_hdr(cx, is_impl)`. -/
@[expose] public def fd19ParseHdrSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (bs : List UInt8) (R : Mem 64 → Prop),
      let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
      let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
      bufLen.toNat = bs.length ∧
      bufPtr.toNat + bufLen.toNat < 2 ^ 64 ∧
      (fdCtxMem cxPtr s ⋆ bytesMem bufPtr bs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) m',
        (ok = true →
          ∃ (hdr : AigerHdr19) (pos : Nat),
            parseAigerHdr19 bs = some (hdr, pos) ∧
            hdr.C = 0 ∧
            (if isImpl == 0#32 then
              s' = { s with
                M0 := BitVec.ofNat 32 hdr.M
                I0 := BitVec.ofNat 32 hdr.I
                L0 := BitVec.ofNat 32 hdr.L
                O0 := BitVec.ofNat 32 hdr.O
                A0 := BitVec.ofNat 32 hdr.A
                pos0 := BitVec.ofNat 64 pos }
             else
              s' = { s with
                M1 := BitVec.ofNat 32 hdr.M
                I1 := BitVec.ofNat 32 hdr.I
                L1 := BitVec.ofNat 32 hdr.L
                O1 := BitVec.ofNat 32 hdr.O
                A1 := BitVec.ofNat 32 hdr.A
                pos1 := BitVec.ofNat 64 pos })) →
        (fdCtxMem cxPtr s' ⋆ bytesMem bufPtr bs ⋆ R) m' →
        Q (ok, ()) m'

/-- Spec for `fd19_scan_gold_resets(cx)`. -/
@[expose] public def fd19ScanGoldResetsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr19) (rm : RMap) (R : Mem 64 → Prop),
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (lnxt0' : List (BitVec 32)) m',
        lnxt0'.length = hdr0.L →
        (ok = true →
          ∃ ln0 lr0 posEnd,
            parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
              some (ln0, lr0, posEnd) ∧
            lnxt0' = List.ofFn fun i : Fin hdr0.L => fd19RstClass (lr0.getD i.val .undef)) →
        (bytesMem s.aig0_ptr aig0Bs ⋆
          fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Spec for `fd19_check_resets(cx)`. -/
@[expose] public def fd19CheckResetsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr19) (rm : RMap) (R : Mem 64 → Prop),
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        bytesMem s.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (lnxt0' : List (BitVec 32)) m',
        lnxt0'.length = hdr0.L →
        (ok = true →
          ∃ ln0 lr0 p20 ln1 lr1 p21,
            parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
              some (ln0, lr0, p20) ∧
            parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
              some (ln1, lr1, p21) ∧
            Fd19ResetCompatArrays lr0 lr1 rm hdr1.L) →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          bytesMem s.rmap_ptr rmapBs ⋆
          fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Spec for `fd19_skip_props(cx, is_impl)`. -/
@[expose] public def fd19SkipPropsSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr19) (rm : RMap) (R : Mem 64 → Prop),
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) m',
        (ok = true →
          if isImpl == 0#32 then
            ∃ bad jSizes justice fair p4 p6 p7 p8,
              parseLitSecAux aig0Bs hdr0.M hdr0.B s.pos0.toNat #[] = some (bad, p4) ∧
              parseJusticeSizesAux aig0Bs hdr0.J p4 #[] = some (jSizes, p6) ∧
              parseJusticeLitsAux aig0Bs hdr0.M jSizes 0 p6 #[] = some (justice, p7) ∧
              parseLitSecAux aig0Bs hdr0.M hdr0.F p7 #[] = some (fair, p8) ∧
              s' = { s with pos0 := BitVec.ofNat 64 p8 }
          else
            ∃ bad jSizes justice fair p4 p6 p7 p8,
              parseLitSecAux aig1Bs hdr1.M hdr1.B s.pos1.toNat #[] = some (bad, p4) ∧
              parseJusticeSizesAux aig1Bs hdr1.J p4 #[] = some (jSizes, p6) ∧
              parseJusticeLitsAux aig1Bs hdr1.M jSizes 0 p6 #[] = some (justice, p7) ∧
              parseLitSecAux aig1Bs hdr1.M hdr1.F p7 #[] = some (fair, p8) ∧
              s' = { s with pos1 := BitVec.ofNat 64 p8 }) →
        (ok = false → s' = s) →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- AIGER 1.9-indexed contract for `fd_parse_latches(cx, is_impl)`. -/
@[expose] public def fd19ParseLatchesSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr19) (rm : RMap) (R : Mem 64 → Prop),
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (lnxt0' lnxt1' : List (BitVec 32)) m',
        (ok = true →
          if isImpl == 0#32 then
            ∃ arr lrst posEnd,
              parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
                some (arr, lrst, posEnd) ∧
              s' = { s with pos0 := BitVec.ofNat 64 posEnd } ∧
              lnxt0' = arr.toList.map UInt32.toBitVec ∧ lnxt1' = lnxt1
          else
            ∃ arr lrst posEnd,
              parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
                some (arr, lrst, posEnd) ∧
              s' = { s with pos1 := BitVec.ofNat 64 posEnd } ∧
              lnxt1' = arr.toList.map UInt32.toBitVec ∧ lnxt0' = lnxt0) →
        (ok = false → s' = s) →
        lnxt0'.length = hdr0.L → lnxt1'.length = hdr1.L →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0' out0 lnxt1' out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- AIGER 1.9-indexed contract for `fd_parse_outs(cx, is_impl)`. -/
@[expose] public def fd19ParseOutsSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr19) (rm : RMap) (R : Mem 64 → Prop),
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (out0' out1' : List (BitVec 32)) m',
        (ok = true →
          if isImpl == 0#32 then
            ∃ arr posEnd,
              parseAigOutsAux aig0Bs hdr0.M hdr0.O s.pos0.toNat #[] = some (arr, posEnd) ∧
              s' = { s with pos0 := BitVec.ofNat 64 posEnd } ∧
              out0' = arr.toList.map UInt32.toBitVec ∧ out1' = out1
          else
            ∃ arr posEnd,
              parseAigOutsAux aig1Bs hdr1.M hdr1.O s.pos1.toNat #[] = some (arr, posEnd) ∧
              s' = { s with pos1 := BitVec.ofNat 64 posEnd } ∧
              out1' = arr.toList.map UInt32.toBitVec ∧ out0' = out0) →
        (ok = false → s' = s) →
        out0'.length = hdr0.O → out1'.length = hdr1.O →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs piVal r1Latch lnxt0 out0' lnxt1 out1' ⋆ R) m' →
        Q (ok, ()) m'

/-- AIGER 1.9-indexed contract for `fd_emit_ands(cx, is_impl)`. -/
@[expose] public def fd19EmitAndsSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, isImpl, ()) m Q _ =>
    ∃ (s : FdCtxState) (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
        (lnxt0 out0 lnxt1 out1 : List (BitVec 32))
        (hdr0 hdr1 : AigerHdr19) (rm : RMap) (R : Mem 64 → Prop),
      let piVal := fdPiValList rm hdr0.I
      let r1Latch := fdRemap1LatchList hdr0.I hdr0.L rm
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm ∧
      (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m ∧
      ∀ (ok : Bool) (s' : FdCtxState) (cec2Bs' : List UInt8) m',
        cec2Bs'.length = cec2Bs.length →
        (ok = true →
          if isImpl == 0#32 then
            ∃ arr posEnd,
              parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A 0 s.pos0.toNat #[] =
                some (arr, posEnd) ∧
              s' = { s with pos0 := BitVec.ofNat 64 posEnd } ∧
              cec2Bs'.take 20 = cec2Bs.take 20 ∧
              (cec2Bs'.drop 20).take (8 * hdr0.A) =
                u32sLE ((arr.toList.map fun (r1, r0) =>
                  (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r1,
                   remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
                    fun g => [g.1.toNat, g.2.toNat]) ∧
              cec2Bs'.drop (20 + 8 * hdr0.A) = cec2Bs.drop (20 + 8 * hdr0.A)
          else
            ∃ arr posEnd,
              parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A 0 s.pos1.toNat #[] =
                some (arr, posEnd) ∧
              s' = { s with pos1 := BitVec.ofNat 64 posEnd } ∧
              cec2Bs'.take (20 + 8 * hdr0.A) = cec2Bs.take (20 + 8 * hdr0.A) ∧
              (cec2Bs'.drop (20 + 8 * hdr0.A)).take (8 * hdr1.A) =
                u32sLE ((arr.toList.map fun (r1, r0) =>
                  (remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r1,
                   remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r0)).flatMap
                    fun g => [g.1.toNat, g.2.toNat]) ∧
              cec2Bs'.drop (20 + 8 * (hdr0.A + hdr1.A)) =
                cec2Bs.drop (20 + 8 * (hdr0.A + hdr1.A))) →
        (ok = false → s' = s) →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cxPtr cec2Bs' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
        Q (ok, ()) m'

/-- Spec for `fd19_init_ctx(desc_ptr)`. -/
@[expose] public def fd19InitCtxSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      aig0Bs.length = d.aig0_len.toNat ∧
      aig1Bs.length = d.aig1_len.toNat ∧
      rmapBs.length = d.rmap_len.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ R) m ∧
      (∀ (workBs' : List UInt8) m', workBs'.length = d.work_cap.toNat →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (cxPtr : BitVec 64) (s : FdCtxState) (cec2Bs : List UInt8)
          (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
          (hdr0 hdr1 : AigerHdr19) (rm : RMap)
          (ln0 : Array UInt32) (lr0 : Array LatchReset) (p20 : Nat)
          (ln1 : Array UInt32) (lr1 : Array LatchReset) (p21 : Nat) m',
        cxPtr ≠ 0#64 →
        Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
          piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm →
        parseAigerHdr19 aig0Bs = some (hdr0, s.pos0.toNat) →
        parseAigerHdr19 aig1Bs = some (hdr1, s.pos1.toNat) →
        parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
          some (ln0, lr0, p20) →
        parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
          some (ln1, lr1, p21) →
        Fd19ResetCompatArrays lr0 lr1 rm hdr1.L →
        s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
        s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
        Q (cxPtr, ()) m')

end LeanQbe.T.Examples.Cec.FrontDoor19.Spec
