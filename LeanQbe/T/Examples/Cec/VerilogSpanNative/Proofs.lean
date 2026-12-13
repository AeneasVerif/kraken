/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Spec
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Program
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Examples.Cec.ElabAigNative.Proofs
import LeanQbe.T.Examples.Cec.NativeWpProofKit
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for the QBE-IR `VSP1` v1 Checker (`Cec.VerilogSpanNative.Proofs`)

Proves `ModuleOk verilogSpanEnv verilogSpanMod` (`<= std3`, `0` `sorry`, `0` warnings):
whenever `verilog_span_check(nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen)` returns `1#64`
on three read-only byte buffers `(nlBs, elagBs, witBs)`, `Spec.checkVerilogSpanWire nlBs elagBs
witBs = true` holds (and hence `Spec.checkVerilogSpanWire_sound` applies directly).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.VerilogSpanNative

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.NativeWpProofKit

/-! ## 1. Function Contracts & `verilogSpanEnv` -/

private def vspRd8Spec : Spec [i64, i64] [i64] :=
  fun (buf, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      pos.toNat < bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (rdByte bs pos.toNat), ()) m

private abbrev vspRd32Spec : Spec [i64, i64] [i64] := elabAigRd32Spec

private def vspSkipLineCmtSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      bs.length + 2 < 2 ^ 64 ∧
      pos.toNat ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (skipLineCmt bs pos.toNat), ()) m

private def vspSkipBlockCmtSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      bs.length + 2 < 2 ^ 64 ∧
      pos.toNat ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (skipBlockCmt bs pos.toNat), ()) m

private def vspSkipWsCmtsSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      bs.length + 2 < 2 ^ 64 ∧
      pos.toNat ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat), ()) m

private def vspPass1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (nlBuf, nlLen, witBuf, nSpans, ()) m Q _ =>
    ∃ (nlBs witBs : List UInt8) (R : Mem 64 → Prop),
      nlLen.toNat = nlBs.length ∧
      nlBuf.toNat + nlBs.length < 2 ^ 64 ∧
      nlBs.length + 2 < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (offVspSpan + 3 * nSpans.toNat) ≤ witBs.length ∧
      (Eq (nlBs.At nlBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkVspPass1 nlBs witBs nSpans.toNat = true) →
        Q (rc, ()) m

private def vspPass2InstsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (witBuf, nSpans, oInst, nInsts, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (offVspSpan + 3 * nSpans.toNat) ≤ witBs.length ∧
      4 * (oInst.toNat + 4 * nInsts.toNat) ≤ witBs.length ∧
      (Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkVspInstsSection witBs nSpans.toNat oInst.toNat nInsts.toNat = true) →
        Q (rc, ()) m

private def vspPass2PortsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (elagBuf, witBuf, oPort, oElagNet, ()) m Q _ =>
    ∃ (elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      32 ≤ elagBs.length ∧ 40 ≤ witBs.length ∧
      4 * (oElagNet.toNat + rdWord elagBs 2) ≤ elagBs.length ∧
      4 * (oPort.toNat + 3 * rdWord witBs 4) ≤ witBs.length ∧
      (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkVspPortsSection elagBs witBs (rdWord witBs 3) oPort.toNat (rdWord witBs 4)
            oElagNet.toNat (rdWord elagBs 2) = true) →
        Q (rc, ()) m

private def vspPass3CellsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elagBuf, witBuf, oElagPi, oElagFlop, oElagPo, oCell, ()) m Q _ =>
    ∃ (elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      32 ≤ elagBs.length ∧ 40 ≤ witBs.length ∧
      4 * (oElagPi.toNat + rdWord elagBs 3) ≤ elagBs.length ∧
      4 * (oElagFlop.toNat + 3 * rdWord elagBs 4) ≤ elagBs.length ∧
      4 * (oElagPo.toNat + 2 * rdWord elagBs 5 + 4 * rdWord elagBs 7) ≤ elagBs.length ∧
      4 * (oCell.toNat + 6 * rdWord witBs 5) ≤ witBs.length ∧
      (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkVspCellsSection elagBs witBs (rdWord witBs 3) oCell.toNat (rdWord witBs 5)
            (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) (rdWord elagBs 5)
            (rdWord elagBs 7) oElagPi.toNat oElagFlop.toNat oElagPo.toNat
            (oElagPo.toNat + 2 * rdWord elagBs 5) = true) →
        Q (rc, ()) m

private def vspPass4ClkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (elagBuf, witBuf, oElagNet, oElagOp, oClk, ()) m Q _ =>
    ∃ (elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      32 ≤ elagBs.length ∧ 40 ≤ witBs.length ∧
      4 * (oElagNet.toNat + rdWord elagBs 2) ≤ elagBs.length ∧
      4 * (oElagOp.toNat + 4 * rdWord elagBs 7) ≤ elagBs.length ∧
      4 * (oClk.toNat + 4 * rdWord witBs 6) ≤ witBs.length ∧
      (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkVspClkHopsSection elagBs witBs (rdWord witBs 3) oClk.toNat (rdWord witBs 6)
            (rdWord elagBs 2) (rdWord elagBs 7) oElagNet.toNat oElagOp.toNat = true) →
        Q (rc, ()) m

private def vspPass4DeadFlagsSpec : Spec [i64, i64, i64] [i64] :=
  fun (witBuf, oDead, numNets, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (oDead.toNat + numNets.toNat) ≤ witBs.length ∧
      (Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          allRange numNets.toNat (fun id => rdWord witBs (oDead.toNat + id) ≤ 1) = true) →
        Q (rc, ()) m

private def vspPass4DeadOpsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elagBuf, witBuf, oElagOp, oDead, numNets, nOp, ()) m Q _ =>
    ∃ (elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (oElagOp.toNat + 4 * nOp.toNat) ≤ elagBs.length ∧
      4 * (oDead.toNat + numNets.toNat) ≤ witBs.length ∧
      (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          allRange nOp.toNat (fun k =>
            let outId := rdWord elagBs (oElagOp.toNat + 4 * k)
            let tag   := rdWord elagBs (oElagOp.toNat + 4 * k + 1)
            let aId   := rdWord elagBs (oElagOp.toNat + 4 * k + 2)
            let bId   := rdWord elagBs (oElagOp.toNat + 4 * k + 3)
            if outId >= numNets.toNat then false
            else if rdWord witBs (oDead.toNat + outId) != 0 then true
            else if tag == 0 then true
            else if tag == 1 then aId < numNets.toNat && rdWord witBs (oDead.toNat + aId) == 0
            else if tag == 2 || tag == 3 then
              aId < numNets.toNat && bId < numNets.toNat &&
              rdWord witBs (oDead.toNat + aId) == 0 && rdWord witBs (oDead.toNat + bId) == 0
            else false) = true) →
        Q (rc, ()) m

private def vspPass4DeadFlopsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elagBuf, witBuf, oElagFlop, oDead, numNets, nFlop, ()) m Q _ =>
    ∃ (elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (oElagFlop.toNat + 3 * nFlop.toNat) ≤ elagBs.length ∧
      4 * (oDead.toNat + numNets.toNat) ≤ witBs.length ∧
      (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          allRange nFlop.toNat (fun u =>
            let qId    := rdWord elagBs (oElagFlop.toNat + 3 * u)
            let nextId := rdWord elagBs (oElagFlop.toNat + 3 * u + 1)
            qId < numNets.toNat && nextId < numNets.toNat &&
            rdWord witBs (oDead.toNat + qId) == 0 &&
            rdWord witBs (oDead.toNat + nextId) == 0) = true) →
        Q (rc, ()) m

private def vspPass4DeadPosSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elagBuf, witBuf, oElagPo, oDead, numNets, nPo, ()) m Q _ =>
    ∃ (elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (oElagPo.toNat + 2 * nPo.toNat) ≤ elagBs.length ∧
      4 * (oDead.toNat + numNets.toNat) ≤ witBs.length ∧
      (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          allRange nPo.toNat (fun p =>
            let poId := rdWord elagBs (oElagPo.toNat + 2 * p)
            poId < numNets.toNat && rdWord witBs (oDead.toNat + poId) == 0) = true) →
        Q (rc, ()) m

@[expose] public def verilogSpanCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen, ()) m Q _ =>
    ∃ (nlBs elagBs witBs : List UInt8) (R : Mem 64 → Prop),
      nlLen.toNat = nlBs.length ∧
      elagLen.toNat = elagBs.length ∧
      witLen.toNat = witBs.length ∧
      nlBuf.toNat + nlBs.length < 2 ^ 64 ∧
      nlBs.length + 2 < 2 ^ 64 ∧
      elagBuf.toNat + elagBs.length < 2 ^ 64 ∧
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      (Eq (nlBs.At nlBuf) ⋆ Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → checkVerilogSpanWire nlBs elagBs witBs = true) →
        Q (rc, ()) m

/-- Contract environment for all `15` functions of `verilogSpanMod` (unexposed so its 16-arm string
matcher does not bloat `Proofs.olean`). -/
public def verilogSpanEnv : Env
  | "vsp_rd8", [.bits 64, .bits 64], [.bits 64] => vspRd8Spec
  | "vsp_rd32", [.bits 64, .bits 64], [.bits 64] => vspRd32Spec
  | "vsp_skip_line_cmt", [.bits 64, .bits 64, .bits 64], [.bits 64] => vspSkipLineCmtSpec
  | "vsp_skip_block_cmt", [.bits 64, .bits 64, .bits 64], [.bits 64] => vspSkipBlockCmtSpec
  | "vsp_skip_ws_cmts", [.bits 64, .bits 64, .bits 64], [.bits 64] => vspSkipWsCmtsSpec
  | "vsp_pass1", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vspPass1Spec
  | "vsp_pass2_insts", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vspPass2InstsSpec
  | "vsp_pass2_ports", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vspPass2PortsSpec
  | "vsp_pass3_cells", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vspPass3CellsSpec
  | "vsp_pass4_clk", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vspPass4ClkSpec
  | "vsp_pass4_dead_flags", [.bits 64, .bits 64, .bits 64], [.bits 64] => vspPass4DeadFlagsSpec
  | "vsp_pass4_dead_ops", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => vspPass4DeadOpsSpec
  | "vsp_pass4_dead_flops", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => vspPass4DeadFlopsSpec
  | "vsp_pass4_dead_pos", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => vspPass4DeadPosSpec
  | "verilog_span_check", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => verilogSpanCheckSpec
  | _, _, _ => fun _ _ _ _ => False

public theorem verilogSpanEnv_check :
    verilogSpanEnv "verilog_span_check" [i64, i64, i64, i64, i64, i64] [i64] =
      verilogSpanCheckSpec := by
  unfold verilogSpanEnv; rfl

/-! ## 2. Byte Load, `Rd32Bound`, & `VSP1` Header-Offset Combinators -/

private theorem rdByte_lt_pow8 (bs : List UInt8) (pos : Nat) :
    rdByte bs pos < 256 :=
  (bs.getD pos 0).toNat_lt

private theorem bv64_ofNat_rdByte_toNat (bs : List UInt8) (pos : Nat) :
    (BitVec.ofNat 64 (rdByte bs pos)).toNat = rdByte bs pos :=
  bv64_ofNat_toNat_lt (Nat.lt_trans (rdByte_lt_pow8 bs pos) (by decide))

private theorem loadVal_rd8_at {buf pos : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64) (hin : pos.toNat < bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 8) (buf + pos) = some (bs.getD pos.toNat 0).toBitVec := by
  have hpos : BitVec.ofNat 64 pos.toNat = pos := by simp
  have hget : bs.getD pos.toNat 0 = bs[pos.toNat]'hin := by
    simp [List.getD, List.getElem?_eq_getElem hin]
  have hbv : BitVec.ofNat 8 (bs.getD pos.toNat 0).toNat = (bs.getD pos.toNat 0).toBitVec := by
    simp
  have hld := loadu8_At hin (by omega) hm
  rwa [hpos, ← hget, hbv] at hld

private theorem allRange_succ_of {n : Nat} {P : Nat → Bool}
    (h1 : allRange n P = true) (h2 : P n = true) : allRange (n + 1) P = true := by
  rw [allRange, h1, h2]; rfl

private theorem wp_call_vsp {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : verilogSpanEnv f as rs (vals args) m (fun r m' => wp verilogSpanEnv Q X (k r) m') X) :
    wp verilogSpanEnv Q X (.call f args k) m :=
  wp_call_env h

private theorem wp_call_rd8 {Q : Post [i64]} {X : XPost} {buf pos : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64) (hin : pos.toNat < bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp verilogSpanEnv Q X (k (BitVec.ofNat 64 (rdByte bs pos.toNat), ())) m) :
    wp verilogSpanEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "vsp_rd8" (.var buf, .var pos, ()) k) m :=
  wp_call_vsp (by unfold verilogSpanEnv; exact ⟨bs, R, hnw, hin, hm, hk⟩)

private theorem rd32Bound_vsp {buf : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64) (hm : (Eq (bs.At buf) ⋆ R) m) :
    Rd32Bound verilogSpanEnv "vsp_rd32" rdWord buf bs m :=
  rd32Bound_of_spec (by unfold verilogSpanEnv; rfl) hnw hm

private theorem vspHeaderOffsets_eq (witBs : List UInt8) :
    let nSpans := BitVec.ofNat 64 (rdWord witBs 2)
    let nInsts := BitVec.ofNat 64 (rdWord witBs 3)
    let nPorts := BitVec.ofNat 64 (rdWord witBs 4)
    let nCells := BitVec.ofNat 64 (rdWord witBs 5)
    let nClk   := BitVec.ofNat 64 (rdWord witBs 6)
    let nDead  := BitVec.ofNat 64 (rdWord witBs 7)
    let oInst  := nSpans * 3 + 10
    let oPort  := oInst + (nInsts <<< (2 : Nat))
    let oCell  := oPort + nPorts * 3
    let oClk   := oCell + nCells * 6
    let oDead  := oClk + (nClk <<< (2 : Nat))
    let totW   := oDead + nDead
    oInst.toNat = offVspInst (rdWord witBs 2) ∧
    oPort.toNat = offVspPort (rdWord witBs 2) (rdWord witBs 3) ∧
    oCell.toNat = offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) ∧
    oClk.toNat = offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5) ∧
    oDead.toNat = offVspDead (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
      (rdWord witBs 5) (rdWord witBs 6) ∧
    (totW <<< (2 : Nat)).toNat = 4 * vspTotalWords (rdWord witBs 2) (rdWord witBs 3)
      (rdWord witBs 4) (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) := by
  have b2 := rdWord_lt_pow32 witBs 2; have b3 := rdWord_lt_pow32 witBs 3
  have b4 := rdWord_lt_pow32 witBs 4; have b5 := rdWord_lt_pow32 witBs 5
  have b6 := rdWord_lt_pow32 witBs 6; have b7 := rdWord_lt_pow32 witBs 7
  have t2 := bv64_ofNat_rdWord_toNat witBs 2; have t3 := bv64_ofNat_rdWord_toNat witBs 3
  have t4 := bv64_ofNat_rdWord_toNat witBs 4; have t5 := bv64_ofNat_rdWord_toNat witBs 5
  have t6 := bv64_ofNat_rdWord_toNat witBs 6; have t7 := bv64_ofNat_rdWord_toNat witBs 7
  dsimp only
  have hSp3 : (BitVec.ofNat 64 (rdWord witBs 2) * 3).toNat = 3 * rdWord witBs 2 := by
    rw [bv64_mul3 _ (by omega), t2]
  have hOI : (BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10).toNat = offVspInst (rdWord witBs 2) := by
    rw [bv64_add10 _ (by omega), hSp3]; unfold offVspInst; omega
  have hIn4 : (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat)).toNat = 4 * rdWord witBs 3 := by
    rw [bv64_shl2 _ (by omega), t3]
  have hOP : ((BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10) +
      (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat))).toNat =
      offVspPort (rdWord witBs 2) (rdWord witBs 3) := by
    rw [bv64_add_toNat _ _ (by unfold offVspInst at hOI; omega), hOI, hIn4]; rfl
  have hPt3 : (BitVec.ofNat 64 (rdWord witBs 4) * 3).toNat = 3 * rdWord witBs 4 := by
    rw [bv64_mul3 _ (by omega), t4]
  have hOC : (((BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10) +
      (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 4) * 3).toNat =
      offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) := by
    rw [bv64_add_toNat _ _ (by unfold offVspPort offVspInst at hOP; omega), hOP, hPt3]; rfl
  have hCe6 : (BitVec.ofNat 64 (rdWord witBs 5) * 6).toNat = 6 * rdWord witBs 5 := by
    rw [bv64_mul6 _ (by omega), t5]
  have hOK : ((((BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10) +
      (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 4) * 3) +
      BitVec.ofNat 64 (rdWord witBs 5) * 6).toNat =
      offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5) := by
    rw [bv64_add_toNat _ _ (by unfold offVspCell offVspPort offVspInst at hOC; omega), hOC, hCe6]
    rfl
  have hCk4 : (BitVec.ofNat 64 (rdWord witBs 6) <<< (2 : Nat)).toNat = 4 * rdWord witBs 6 := by
    rw [bv64_shl2 _ (by omega), t6]
  have hOD : (((((BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10) +
      (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 4) * 3) +
      BitVec.ofNat 64 (rdWord witBs 5) * 6) +
      (BitVec.ofNat 64 (rdWord witBs 6) <<< (2 : Nat))).toNat =
      offVspDead (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) := by
    rw [bv64_add_toNat _ _ (by unfold offVspClk offVspCell offVspPort offVspInst at hOK; omega),
        hOK, hCk4]; rfl
  have hTW : ((((((BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10) +
      (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 4) * 3) +
      BitVec.ofNat 64 (rdWord witBs 5) * 6) +
      (BitVec.ofNat 64 (rdWord witBs 6) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 7)).toNat =
      vspTotalWords (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) := by
    rw [bv64_add_toNat _ _
        (by unfold offVspDead offVspClk offVspCell offVspPort offVspInst at hOD; omega),
        hOD, t7]; rfl
  have hTB : (((((((BitVec.ofNat 64 (rdWord witBs 2) * 3 + 10) +
      (BitVec.ofNat 64 (rdWord witBs 3) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 4) * 3) +
      BitVec.ofNat 64 (rdWord witBs 5) * 6) +
      (BitVec.ofNat 64 (rdWord witBs 6) <<< (2 : Nat))) +
      BitVec.ofNat 64 (rdWord witBs 7)) <<< (2 : Nat)).toNat =
      4 * vspTotalWords (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) := by
    rw [bv64_shl2 _ (by
      unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hTW; omega),
      hTW]
  exact ⟨hOI, hOP, hOC, hOK, hOD, hTB⟩

/-! ## 3. Scanner Bounds Helpers & Well-Formedness -/

private theorem skipLineCmt_bounds (bs : List UInt8) (pos : Nat) (hLe : pos ≤ bs.length) :
    pos ≤ skipLineCmt bs pos ∧ skipLineCmt bs pos ≤ bs.length := by
  unfold skipLineCmt
  by_cases hLt : pos < bs.length
  · rw [ite_eq_left hLt]
    by_cases hNl : (rdByte bs pos == 10) = true
    · rw [ite_eq_left hNl]; omega
    · rw [ite_eq_right hNl]
      have hRec := skipLineCmt_bounds bs (pos + 1) (by omega)
      omega
  · rw [ite_eq_right hLt]; omega
termination_by bs.length - pos

private theorem skipBlockCmt_bounds (bs : List UInt8) (pos : Nat) (hLe : pos ≤ bs.length) :
    pos ≤ skipBlockCmt bs pos ∧ skipBlockCmt bs pos ≤ bs.length + 1 := by
  unfold skipBlockCmt
  by_cases hLt : pos + 1 < bs.length
  · rw [ite_eq_left hLt]
    by_cases hEnd : (rdByte bs pos == 42 && rdByte bs (pos + 1) == 47) = true
    · rw [ite_eq_left hEnd]; omega
    · rw [ite_eq_right hEnd]
      have hRec := skipBlockCmt_bounds bs (pos + 1) (by omega)
      omega
  · rw [ite_eq_right hLt]; omega
termination_by bs.length - pos

private theorem skipWsAndCmts_le_succ (bs : List UInt8) (pos : Nat) (hLe : pos ≤ bs.length) :
    skipWsAndCmts bs pos ≤ bs.length + 1 := by
  unfold skipWsAndCmts
  by_cases hLt : pos < bs.length
  · simp only [hLt, ↓reduceDIte]
    by_cases hWs : isVspWs (rdByte bs pos) = true
    · simp only [hWs, ↓reduceIte]; exact skipWsAndCmts_le_succ bs (pos + 1) (by omega)
    · simp only [Bool.eq_false_iff.mpr hWs, Bool.false_eq_true, ↓reduceIte]
      by_cases hSl : (rdByte bs pos == 47 && decide (pos + 1 < bs.length)) = true
      · simp only [hSl, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSl
        by_cases hS1 : (rdByte bs (pos + 1) == 47) = true
        · simp only [hS1, ↓reduceIte]
          have hB := skipLineCmt_bounds bs (pos + 2) (by omega)
          have hG : pos < skipLineCmt bs (pos + 2) := by omega
          simp only [hG, ↓reduceDIte]
          exact skipWsAndCmts_le_succ bs (skipLineCmt bs (pos + 2)) hB.2
        · simp only [Bool.eq_false_iff.mpr hS1, Bool.false_eq_true, ↓reduceIte]
          by_cases hB1 : (rdByte bs (pos + 1) == 42) = true
          · simp only [hB1, ↓reduceIte]
            by_cases hT : skipBlockCmt bs (pos + 2) ≤ bs.length ∧ pos < skipBlockCmt bs (pos + 2)
            · simp only [hT]; exact skipWsAndCmts_le_succ bs (skipBlockCmt bs (pos + 2)) hT.1
            · simp only [hT, ↓reduceDIte]; omega
          · simp only [Bool.eq_false_iff.mpr hB1, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Bool.eq_false_iff.mpr hSl, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hLt, ↓reduceDIte]; omega
termination_by bs.length - pos

private theorem vspRd8_wf : Fn.Wf vspRd8Fn := by t_wf_reify
private theorem vspRd32_wf : Fn.Wf vspRd32Fn := by t_wf_reify
private theorem vspSkipLineCmt_wf : Fn.Wf vspSkipLineCmtFn := by t_wf_reify
private theorem vspSkipBlockCmt_wf : Fn.Wf vspSkipBlockCmtFn := by t_wf_reify
private theorem vspSkipWsCmts_wf : Fn.Wf vspSkipWsCmtsFn := by t_wf_reify
private theorem vspPass1_wf : Fn.Wf vspPass1Fn := by t_wf_reify
private theorem vspPass2Insts_wf : Fn.Wf vspPass2InstsFn := by t_wf_reify
private theorem vspPass2Ports_wf : Fn.Wf vspPass2PortsFn := by t_wf_reify
private theorem vspPass3Cells_wf : Fn.Wf vspPass3CellsFn := by t_wf_reify
private theorem vspPass4Clk_wf : Fn.Wf vspPass4ClkFn := by t_wf_reify
private theorem vspPass4DeadFlags_wf : Fn.Wf vspPass4DeadFlagsFn := by t_wf_reify
private theorem vspPass4DeadOps_wf : Fn.Wf vspPass4DeadOpsFn := by t_wf_reify
private theorem vspPass4DeadFlops_wf : Fn.Wf vspPass4DeadFlopsFn := by t_wf_reify
private theorem vspPass4DeadPos_wf : Fn.Wf vspPass4DeadPosFn := by t_wf_reify
private theorem verilogSpanCheck_wf : Fn.Wf verilogSpanCheckFn := by t_wf_reify
private theorem verilogSpanMod_acyclic : verilogSpanMod.checkAcyclic = true := by t_kernel_rfl

/-! ## 4. Per-Function WP Proofs (`<= std3`) -/

private theorem vspRd8_wp (buf pos : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspRd8Spec (buf, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspRd8Fn.body (buf, pos, ()) m Q X := by
  obtain ⟨bs, R, hnw, hin, hm, hQ⟩ := h
  dsimp only [Func.wp, vspRd8Fn]; qbe_dsimp
  refine wp_load_val (loadVal_rd8_at hnw hin hm) ?_; qbe_dsimp
  have hZext : BitVec.setWidth 64 (bs.getD pos.toNat 0).toBitVec =
      BitVec.ofNat 64 (rdByte bs pos.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp [rdByte, BitVec.toNat_setWidth]
  rwa [hZext]

private theorem vspRd32_wp (buf idx : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspRd32Spec (buf, idx, ()) m Q X) :
    Func.wp verilogSpanEnv vspRd32Fn.body (buf, idx, ()) m Q X := by
  obtain ⟨bs, R, hnw, hin, hm, hQ⟩ := h
  dsimp only [Func.wp, vspRd32Fn]; qbe_dsimp
  refine wp_load_val (loadVal_rd32At hnw hin hm) ?_; qbe_dsimp
  simpa [extuw_toBitVec, rdWord] using hQ

private theorem vspSkipLineCmt_wp (buf len pos : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspSkipLineCmtSpec (buf, len, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspSkipLineCmtFn.body (buf, len, pos, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hLen2, hPosLe, hm, hQ⟩ := h
  dsimp only [Func.wp, vspSkipLineCmtFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ bs.length ∧
      rem = bs.length - xs.1.toNat ∧
      skipLineCmt bs xs.1.toNat = skipLineCmt bs pos.toNat) ?_
    (fun J hJ => by qbe_dsimp; exact hJ (bs.length - pos.toNat) (pos, ()) m ⟨rfl, hPosLe, rfl, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hEq⟩
  subst m'; subst hrem; dsimp only at *; qbe_dsimp
  refine ⟨fun hDone => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = bs.length := by have := ule_true_iff.mp hDone; omega
    have hRes : skipLineCmt bs pos.toNat = bs.length := by
      rw [← hEq]; unfold skipLineCmt; rw [ite_eq_right (by omega)]
    have hLenBv : len = BitVec.ofNat 64 (skipLineCmt bs pos.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [hRes, hLen, bv64_ofNat_toNat_lt (by omega)]
    rwa [hLenBv]
  · have hpLt : p.toNat < bs.length := by have := ule_false_iff.mp hMore; omega
    refine wp_call_rd8 hnw hpLt hm ?_; qbe_dsimp
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by omega)
    refine ⟨fun hNl => ?_, fun hNotNl => ?_⟩
    · have hC : rdByte bs p.toNat = 10 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hNl)
        rwa [bv64_ofNat_rdByte_toNat] at this
      have hRes : skipLineCmt bs pos.toNat = p.toNat + 1 := by
        rw [← hEq]; unfold skipLineCmt; rw [ite_eq_left hpLt, ite_eq_left (by simp [hC])]
      have hBv : p + 1 = BitVec.ofNat 64 (skipLineCmt bs pos.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [hp1, hRes, bv64_ofNat_toNat_lt (by omega)]
      rwa [hBv]
    · have hC : rdByte bs p.toNat ≠ 10 := fun hc =>
        of_decide_eq_false hNotNl (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_rdByte_toNat, hc]; rfl))
      have hStep : skipLineCmt bs (p.toNat + 1) = skipLineCmt bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipLineCmt
        rw [ite_eq_left hpLt, ite_eq_right (by simp [hC])]
      exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by clear hlt hQ; omega)
        ⟨rfl, by dsimp only; rw [hp1]; exact hpLt, by dsimp only; rw [hp1],
          by dsimp only; rwa [hp1]⟩

private theorem vspSkipBlockCmt_wp (buf len pos : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspSkipBlockCmtSpec (buf, len, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspSkipBlockCmtFn.body (buf, len, pos, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hLen2, hPosLe, hm, hQ⟩ := h
  dsimp only [Func.wp, vspSkipBlockCmtFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ bs.length ∧
      rem = bs.length - xs.1.toNat ∧
      skipBlockCmt bs xs.1.toNat = skipBlockCmt bs pos.toNat) ?_
    (fun J hJ => by qbe_dsimp; exact hJ (bs.length - pos.toNat) (pos, ()) m ⟨rfl, hPosLe, rfl, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hEq⟩
  subst m'; subst hrem; dsimp only at *; qbe_dsimp
  have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by clear hlt hQ; omega)
  refine ⟨fun hOob => ?_, fun hIn => ?_⟩
  · have hGe : bs.length ≤ p.toNat + 1 := by have := ule_true_iff.mp hOob; omega
    have hRes : skipBlockCmt bs pos.toNat = bs.length + 1 := by
      rw [← hEq]; unfold skipBlockCmt; rw [ite_eq_right (by omega)]
    have hBv : len + 1 = BitVec.ofNat 64 (skipBlockCmt bs pos.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add1 len (by omega), hLen, hRes, bv64_ofNat_toNat_lt (by omega)]
    rwa [hBv]
  · have hp1Lt : p.toNat + 1 < bs.length := by have := ule_false_iff.mp hIn; omega
    refine wp_call_rd8 hnw (by omega) hm ?_; qbe_dsimp
    refine ⟨fun hStar => ?_, fun hNotStar => ?_⟩
    · have hC0 : rdByte bs p.toNat = 42 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hStar)
        rwa [bv64_ofNat_rdByte_toNat] at this
      refine wp_call_rd8 hnw (by rw [hp1]; exact hp1Lt) hm ?_; qbe_dsimp
      refine ⟨fun hSl => ?_, fun hNotSl => ?_⟩
      · have hC1 : rdByte bs (p.toNat + 1) = 47 := by
          have := congrArg BitVec.toNat (of_decide_eq_true hSl)
          rwa [bv64_ofNat_rdByte_toNat, hp1] at this
        have hRes : skipBlockCmt bs pos.toNat = p.toNat + 2 := by
          rw [← hEq]; unfold skipBlockCmt
          rw [ite_eq_left hp1Lt, ite_eq_left (by simp [hC0, hC1])]
        have hBv : p + 2 = BitVec.ofNat 64 (skipBlockCmt bs pos.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add2 p (by omega), hRes, bv64_ofNat_toNat_lt (by omega)]
        rwa [hBv]
      · have hC1 : rdByte bs (p.toNat + 1) ≠ 47 := fun hc =>
          of_decide_eq_false hNotSl
            (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_rdByte_toNat, hp1, hc]; rfl))
        have hStep : skipBlockCmt bs (p.toNat + 1) = skipBlockCmt bs pos.toNat := by
          rw [← hEq]; conv => rhs; unfold skipBlockCmt
          rw [ite_eq_left hp1Lt, ite_eq_right (by simp [hC1])]
        exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by clear hlt hQ; omega)
          ⟨rfl, by dsimp only; rw [hp1]; omega, by dsimp only; rw [hp1],
            by dsimp only; rwa [hp1]⟩
    · have hC0 : rdByte bs p.toNat ≠ 42 := fun hc =>
        of_decide_eq_false hNotStar
          (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_rdByte_toNat, hc]; rfl))
      have hStep : skipBlockCmt bs (p.toNat + 1) = skipBlockCmt bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipBlockCmt
        rw [ite_eq_left hp1Lt, ite_eq_right (by simp [hC0])]
      exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by clear hlt hQ; omega)
        ⟨rfl, by dsimp only; rw [hp1]; omega, by dsimp only; rw [hp1],
          by dsimp only; rwa [hp1]⟩

private theorem vspSkipWsCmts_wp (buf len pos : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspSkipWsCmtsSpec (buf, len, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspSkipWsCmtsFn.body (buf, len, pos, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hLen2, hPosLe, hm, hQ⟩ := h
  dsimp only [Func.wp, vspSkipWsCmtsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ bs.length ∧
      rem = bs.length - xs.1.toNat ∧
      skipWsAndCmts bs xs.1.toNat = skipWsAndCmts bs pos.toNat) ?_
    (fun J hJ => by qbe_dsimp; exact hJ (bs.length - pos.toNat) (pos, ()) m ⟨rfl, hPosLe, rfl, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hEq⟩
  subst m'; subst hrem; dsimp only at *; qbe_dsimp
  refine ⟨fun hDone => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = bs.length := by have := ule_true_iff.mp hDone; omega
    have hRes : skipWsAndCmts bs pos.toNat = p.toNat := by
      rw [← hEq]; unfold skipWsAndCmts; simp [Nat.not_lt.mpr (by omega : bs.length ≤ p.toNat)]
    have hBv : p = BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [hRes, bv64_ofNat_toNat_lt (by omega)]
    rwa [hBv]
  · have hpLt : p.toNat < bs.length := by have := ule_false_iff.mp hMore; omega
    refine wp_call_rd8 hnw hpLt hm ?_; qbe_dsimp
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by clear hlt hQ; omega)
    have hWsStep : isVspWs (rdByte bs p.toNat) = true → J (p + 1, ()) m := fun hWs => by
      have hStep : skipWsAndCmts bs (p.toNat + 1) = skipWsAndCmts bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipWsAndCmts
        simp [hpLt, hWs]
      exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by clear hlt hQ; omega)
        ⟨rfl, by dsimp only; rw [hp1]; exact hpLt, by dsimp only; rw [hp1],
          by dsimp only; rwa [hp1]⟩
    have hNeByte : ∀ (k : Nat), k < 256 →
        decide (BitVec.ofNat 64 (rdByte bs p.toNat) = BitVec.ofNat 64 k) = false →
        rdByte bs p.toNat ≠ k := fun k hk hne heq =>
      of_decide_eq_false hne (BitVec.eq_of_toNat_eq
        (by rw [bv64_ofNat_rdByte_toNat, bv64_ofNat_toNat_lt (by omega), heq]))
    have hEqByte : ∀ (k : Nat), k < 256 →
        decide (BitVec.ofNat 64 (rdByte bs p.toNat) = BitVec.ofNat 64 k) = true →
        rdByte bs p.toNat = k := fun k hk heq => by
      have := congrArg BitVec.toNat (of_decide_eq_true heq)
      rwa [bv64_ofNat_rdByte_toNat, bv64_ofNat_toNat_lt (by omega)] at this
    refine ⟨fun h32 => hWsStep (by simp [isVspWs, hEqByte 32 (by decide) h32]), fun hN32 =>
      ⟨fun h9 => hWsStep (by simp [isVspWs, hEqByte 9 (by decide) h9]), fun hN9 =>
      ⟨fun h10 => hWsStep (by simp [isVspWs, hEqByte 10 (by decide) h10]), fun hN10 =>
      ⟨fun h13 => hWsStep (by simp [isVspWs, hEqByte 13 (by decide) h13]), fun hN13 => ?_⟩⟩⟩⟩
    have hNotWs : isVspWs (rdByte bs p.toNat) = false := by
      simp [isVspWs, hNeByte 32 (by decide) hN32, hNeByte 9 (by decide) hN9,
            hNeByte 10 (by decide) hN10, hNeByte 13 (by decide) hN13]
    have hRetP : skipWsAndCmts bs p.toNat = p.toNat → Q (p, ()) m := fun hSkipP => by
      have hBv : p = BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [← hEq, hSkipP, bv64_ofNat_toNat_lt (by omega)]
      rwa [hBv]
    refine ⟨fun h47 => ?_, fun hN47 => hRetP (by
      unfold skipWsAndCmts; simp [hpLt, hNotWs, hNeByte 47 (by decide) hN47])⟩
    have hC47 : rdByte bs p.toNat = 47 := hEqByte 47 (by decide) h47
    refine ⟨fun hHasNxt => ?_, fun hNoNxt => hRetP (by
      have hGe : bs.length ≤ p.toNat + 1 := by have := ult_false_iff.mp hNoNxt; omega
      unfold skipWsAndCmts; simp [hpLt, isVspWs, hC47, Nat.not_lt.mpr hGe])⟩
    have hp1Lt : p.toNat + 1 < bs.length := by have := ult_true_iff.mp hHasNxt; omega
    refine wp_call_rd8 hnw (by rw [hp1]; exact hp1Lt) hm ?_; qbe_dsimp
    refine ⟨fun hLine => ?_, fun hNotLine => ?_⟩
    · have hC1 : rdByte bs (p.toNat + 1) = 47 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hLine)
        rwa [bv64_ofNat_rdByte_toNat, hp1] at this
      have hp2 : (p + 2).toNat = p.toNat + 2 := bv64_add2 p (by omega)
      apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
      refine ⟨bs, R, hLen, hnw, hLen2, by rw [hp2]; omega, hm, ?_⟩
      rw [hp2]; qbe_dsimp
      have hB := skipLineCmt_bounds bs (p.toNat + 2) (by omega)
      have hNxtNat : (BitVec.ofNat 64 (skipLineCmt bs (p.toNat + 2))).toNat =
          skipLineCmt bs (p.toNat + 2) := bv64_ofNat_toNat_lt (by omega)
      have hStep : skipWsAndCmts bs (skipLineCmt bs (p.toNat + 2)) =
          skipWsAndCmts bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipWsAndCmts
        simp [hpLt, isVspWs, hC47, hp1Lt, hC1, show p.toNat < skipLineCmt bs (p.toNat + 2) by omega]
      exact hlt (bs.length - skipLineCmt bs (p.toNat + 2))
        (BitVec.ofNat 64 (skipLineCmt bs (p.toNat + 2)), ()) m (by clear hlt hQ; omega)
        ⟨rfl, by dsimp only; rw [hNxtNat]; exact hB.2, by dsimp only; rw [hNxtNat],
          by dsimp only; rwa [hNxtNat]⟩
    · have hC1N47 : rdByte bs (p.toNat + 1) ≠ 47 := fun hc =>
        of_decide_eq_false hNotLine
          (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_rdByte_toNat, hp1, hc]; rfl))
      refine ⟨fun hBlk => ?_, fun hNotBlk => hRetP (by
        have hC1N42 : rdByte bs (p.toNat + 1) ≠ 42 := fun hc =>
          of_decide_eq_false hNotBlk
            (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_rdByte_toNat, hp1, hc]; rfl))
        unfold skipWsAndCmts; simp [hpLt, isVspWs, hC47, hp1Lt, hC1N47, hC1N42])⟩
      have hC1 : rdByte bs (p.toNat + 1) = 42 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hBlk)
        rwa [bv64_ofNat_rdByte_toNat, hp1] at this
      have hp2 : (p + 2).toNat = p.toNat + 2 := bv64_add2 p (by omega)
      apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
      refine ⟨bs, R, hLen, hnw, hLen2, by rw [hp2]; omega, hm, ?_⟩
      rw [hp2]; qbe_dsimp
      have hB := skipBlockCmt_bounds bs (p.toNat + 2) (by omega)
      have hNxtNat : (BitVec.ofNat 64 (skipBlockCmt bs (p.toNat + 2))).toNat =
          skipBlockCmt bs (p.toNat + 2) := bv64_ofNat_toNat_lt (by omega)
      refine ⟨fun hBad => ?_, fun hOk => ?_⟩
      · have hGt : bs.length < skipBlockCmt bs (p.toNat + 2) := by
          have := ult_true_iff.mp hBad; rwa [hLen, hNxtNat] at this
        have hRes : skipWsAndCmts bs pos.toNat = bs.length + 1 := by
          rw [← hEq]; unfold skipWsAndCmts
          simp [hpLt, isVspWs, hC47, hp1Lt, hC1, Nat.not_le.mpr hGt]
        have hBv : len + 1 = BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add1 len (by omega), hLen, hRes, bv64_ofNat_toNat_lt (by omega)]
        rwa [hBv]
      · have hLe : skipBlockCmt bs (p.toNat + 2) ≤ bs.length := by
          have := ult_false_iff.mp hOk; rwa [hLen, hNxtNat] at this
        have hStep : skipWsAndCmts bs (skipBlockCmt bs (p.toNat + 2)) =
            skipWsAndCmts bs pos.toNat := by
          rw [← hEq]; conv => rhs; unfold skipWsAndCmts
          simp [hpLt, isVspWs, hC47, hp1Lt, hC1, hLe,
            show p.toNat < skipBlockCmt bs (p.toNat + 2) by omega]
        exact hlt (bs.length - skipBlockCmt bs (p.toNat + 2))
          (BitVec.ofNat 64 (skipBlockCmt bs (p.toNat + 2)), ()) m (by clear hlt hQ; omega)
          ⟨rfl, by dsimp only; rw [hNxtNat]; exact hLe, by dsimp only; rw [hNxtNat],
            by dsimp only; rwa [hNxtNat]⟩

private theorem vspPass1_wp (nlBuf nlLen witBuf nSpans : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspPass1Spec (nlBuf, nlLen, witBuf, nSpans, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass1Fn.body (nlBuf, nlLen, witBuf, nSpans, ()) m Q X := by
  obtain ⟨nlBs, witBs, R, hLen, hnwNl, hLen2, hnwWit, hSpLen, hm, hQ⟩ := h
  have hmNl : (Eq (nlBs.At nlBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmWit := sep_rot2 hm
  have hRdW := rd32Bound_vsp hnwWit hmWit
  dsimp only [Func.wp, vspPass1Fn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nSpans.toNat ∧
      xs.2.1.toNat ≤ nlBs.length ∧ rem = nSpans.toNat - xs.1.toNat ∧
      (checkVspSpansFrom nlBs witBs nSpans.toNat xs.1.toNat xs.2.1.toNat = nlBs.length →
        checkVspPass1 nlBs witBs nSpans.toNat = true)) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ nSpans.toNat (0#64, 0#64, ()) m
        ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun heq => by
          unfold checkVspPass1; exact beq_iff_eq.mpr heq⟩)
  intro J rem ⟨idx, pos, ⟨⟩⟩ m' hlt ⟨hm', hIdxLe, hPosLe, hrem, hImp⟩
  subst m'; subst hrem; dsimp only at *
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨nlBs, Eq (witBs.At witBuf) ⋆ R, hLen, hnwNl, hLen2, hPosLe, hmNl, ?_⟩
  qbe_dsimp
  have hP1LeS := skipWsAndCmts_le_succ nlBs pos.toNat hPosLe
  have hP1Nat : (BitVec.ofNat 64 (skipWsAndCmts nlBs pos.toNat)).toNat =
      skipWsAndCmts nlBs pos.toNat := bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => hQ _ fun hrc => ?_, fun hMore => ?_⟩
  · have hIdxEq : idx.toNat = nSpans.toNat := Nat.le_antisymm hIdxLe (ule_true_iff.mp hDone)
    have hEqEnd := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    rw [hP1Nat, hLen] at hEqEnd
    apply hImp; unfold checkVspSpansFrom; rw [ite_eq_right (by omega)]; exact hEqEnd
  · have hIdxLt : idx.toNat < nSpans.toNat := ule_false_iff.mp hMore
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOkP => ?_⟩
    have hP1Le : skipWsAndCmts nlBs pos.toNat ≤ nlBs.length := by
      have := ult_false_iff.mp hOkP; rwa [hLen, hP1Nat] at this
    have hB : 4 * (offVspSpan + 3 * idx.toNat + 3) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
        idx.toNat + 1 < 2 ^ 64 ∧ nSpans.toNat - (idx.toNat + 1) < nSpans.toNat - idx.toNat := by
      clear hImp hlt hQ; unfold offVspSpan at hSpLen ⊢; omega
    have hI3 : (idx * 3).toNat = 3 * idx.toNat := bv64_mul3 idx (by unfold offVspSpan at hB; omega)
    have hW0 : (idx * 3 + 10).toNat = offVspSpan + 3 * idx.toNat := by
      rw [bv64_add10 _ (by rw [hI3]; unfold offVspSpan at hB; omega), hI3]
      unfold offVspSpan; omega
    refine hRdW.triple hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun hEqSt => ⟨fun hLtSE => ⟨fun hLeLen => ⟨fun hLeKind => ?_,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hStEq : skipWsAndCmts nlBs pos.toNat = rdWord witBs (offVspSpan + 3 * idx.toNat) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hEqSt)
      rwa [hP1Nat, bv64_ofNat_rdWord_toNat] at this
    have hStLt : rdWord witBs (offVspSpan + 3 * idx.toNat) <
        rdWord witBs (offVspSpan + 3 * idx.toNat + 1) := by
      have := ult_true_iff.mp hLtSE
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat] at this
    have hEndLe : rdWord witBs (offVspSpan + 3 * idx.toNat + 1) ≤ nlBs.length := by
      have := ule_true_iff.mp hLeLen; rwa [bv64_ofNat_rdWord_toNat, hLen] at this
    have hKindLe : rdWord witBs (offVspSpan + 3 * idx.toNat + 2) ≤ 4 := by
      have := ule_true_iff.mp hLeKind; rwa [bv64_ofNat_rdWord_toNat] at this
    have hIdx1 : (idx + 1).toNat = idx.toNat + 1 := bv64_add1 idx hB.2.2.1
    have hEndNat := bv64_ofNat_rdWord_toNat witBs (offVspSpan + 3 * idx.toNat + 1)
    exact hlt (nSpans.toNat - (idx.toNat + 1))
      (idx + 1, BitVec.ofNat 64 (rdWord witBs (offVspSpan + 3 * idx.toNat + 1)), ()) m hB.2.2.2
      ⟨rfl, by dsimp only; rw [hIdx1]; exact hIdxLt,
        by dsimp only; rw [hEndNat]; exact hEndLe, by dsimp only; rw [hIdx1],
        fun hNext => by
          apply hImp; unfold checkVspSpansFrom
          rw [ite_eq_left hIdxLt, ite_eq_right (Nat.not_lt.mpr hP1Le)]
          rw [ite_eq_left (by simp [hStEq, hStLt, hEndLe, hKindLe])]
          dsimp only at hNext; rwa [hIdx1, hEndNat] at hNext⟩

private theorem vspPass2Insts_wp (witBuf nSpans oInst nInsts : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspPass2InstsSpec (witBuf, nSpans, oInst, nInsts, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass2InstsFn.body (witBuf, nSpans, oInst, nInsts, ()) m Q X := by
  obtain ⟨witBs, R, hnwWit, hSpLen, hInstLen, hm, hQ⟩ := h
  have hRdW := rd32Bound_vsp hnwWit hm
  let P := fun i =>
    let spIdx  := rdWord witBs (oInst.toNat + 4 * i)
    let nmOff  := rdWord witBs (oInst.toNat + 4 * i + 1)
    let nmLen  := rdWord witBs (oInst.toNat + 4 * i + 2)
    let parent := rdWord witBs (oInst.toNat + 4 * i + 3)
    if spIdx >= nSpans.toNat then false
    else
      let spStart := rdWord witBs (offVspSpan + 3 * spIdx)
      let spEnd   := rdWord witBs (offVspSpan + 3 * spIdx + 1)
      nmLen ≥ 1 && spStart ≤ nmOff && nmOff + nmLen ≤ spEnd &&
      (parent == vspRootParent || parent < i)
  dsimp only [Func.wp, vspPass2InstsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nInsts.toNat ∧
      rem = nInsts.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ nInsts.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨i, ⟨⟩⟩ m' hlt ⟨hm', hiLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hiEq : i.toNat = nInsts.toNat := Nat.le_antisymm hiLe (ule_true_iff.mp hDone)
    rwa [hiEq] at hPref
  · have hiLt : i.toNat < nInsts.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oInst.toNat + 4 * i.toNat + 4) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
        i.toNat + 1 < 2 ^ 64 ∧ nInsts.toNat - (i.toNat + 1) < nInsts.toNat - i.toNat := by
      clear hPref hlt hQ; omega
    have hI4 : (i <<< (2 : Nat)).toNat = 4 * i.toNat := bv64_shl2 i (by omega)
    have hW0 : (oInst + (i <<< (2 : Nat))).toNat = oInst.toNat + 4 * i.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hI4]; omega), hI4]
    refine hRdW.quad hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hSpIn => ?_⟩
    have hSpLt : rdWord witBs (oInst.toNat + 4 * i.toNat) < nSpans.toNat := by
      have := ule_false_iff.mp hSpIn; rwa [bv64_ofNat_rdWord_toNat] at this
    have hSpB : 4 * (offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat) + 2) ≤
        witBs.length := by
      clear hPref hlt hQ; unfold offVspSpan at hSpLen ⊢; omega
    have hSp3 : (BitVec.ofNat 64 (rdWord witBs (oInst.toNat + 4 * i.toNat)) * 3).toNat =
        3 * rdWord witBs (oInst.toNat + 4 * i.toNat) := by
      rw [bv64_mul3 _ (by rw [bv64_ofNat_rdWord_toNat]; unfold offVspSpan at hSpB; omega),
          bv64_ofNat_rdWord_toNat]
    have hSw0 : (BitVec.ofNat 64 (rdWord witBs (oInst.toNat + 4 * i.toNat)) * 3 + 10).toNat =
        offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat) := by
      rw [bv64_add10 _ (by rw [hSp3]; unfold offVspSpan at hSpB; omega), hSp3]
      unfold offVspSpan; omega
    refine hRdW.pair hB.2.1 hSw0 hSpB ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hLenNz =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOffGe =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hEndLe => ?_⟩⟩⟩
    have hNmLenGe1 : rdWord witBs (oInst.toNat + 4 * i.toNat + 2) ≥ 1 :=
      Nat.pos_of_ne_zero (bv64_word_ne_lit (rdWord_lt_pow32 _ _) (by decide)
        (of_decide_eq_false hLenNz))
    have hOffOk : rdWord witBs (offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat)) ≤
        rdWord witBs (oInst.toNat + 4 * i.toNat + 1) := by
      have := ult_false_iff.mp hOffGe
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat] at this
    have hNmEndNat : (BitVec.ofNat 64 (rdWord witBs (oInst.toNat + 4 * i.toNat + 1)) +
        BitVec.ofNat 64 (rdWord witBs (oInst.toNat + 4 * i.toNat + 2))).toNat =
        rdWord witBs (oInst.toNat + 4 * i.toNat + 1) +
        rdWord witBs (oInst.toNat + 4 * i.toNat + 2) := by
      have b1 := rdWord_lt_pow32 witBs (oInst.toNat + 4 * i.toNat + 1)
      have b2 := rdWord_lt_pow32 witBs (oInst.toNat + 4 * i.toNat + 2)
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat]; omega),
          bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat]
    have hEndOk : rdWord witBs (oInst.toNat + 4 * i.toNat + 1) +
        rdWord witBs (oInst.toNat + 4 * i.toNat + 2) ≤
        rdWord witBs (offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat) + 1) := by
      have := ult_false_iff.mp hEndLe
      rwa [bv64_ofNat_rdWord_toNat, hNmEndNat] at this
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1 i hB.2.2.1
    have hCont : (rdWord witBs (oInst.toNat + 4 * i.toNat + 3) == vspRootParent ||
        decide (rdWord witBs (oInst.toNat + 4 * i.toNat + 3) < i.toNat)) = true →
        J (i + 1, ()) m := fun hPar =>
      hlt (nInsts.toNat - (i.toNat + 1)) (i + 1, ()) m hB.2.2.2
        ⟨rfl, by dsimp only; rw [hi1]; exact hiLt, by dsimp only; rw [hi1], by
          dsimp only; rw [hi1]; apply allRange_succ_of hPref
          simp only [P, Nat.not_le.mpr hSpLt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hNmLenGe1, hOffOk⟩, hEndOk⟩, hPar⟩⟩
    refine ⟨fun hRoot => hCont (by
        have hr : rdWord witBs (oInst.toNat + 4 * i.toNat + 3) = vspRootParent :=
          bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hRoot)
        simp [hr]),
      fun _ => ⟨fun hParLt => hCont (by
        have hp := ult_true_iff.mp hParLt; rw [bv64_ofNat_rdWord_toNat] at hp; simp [hp]),
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩

private theorem vspPass2Ports_wp (elagBuf witBuf oPort oElagNet : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : vspPass2PortsSpec (elagBuf, witBuf, oPort, oElagNet, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass2PortsFn.body (elagBuf, witBuf, oPort, oElagNet, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hE32, hW40, hENet, hWPort, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmW := sep_rot2 hm
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  dsimp only [Func.wp, vspPass2PortsFn]
  refine hRdW.imm 3 (by decide) (by omega) ?_
  refine hRdW.imm 4 (by decide) (by omega) ?_
  refine hRdE.imm 2 (by decide) (by omega) ?_
  let nInsts := rdWord witBs 3
  let nPorts := rdWord witBs 4
  let numNets := rdWord elagBs 2
  have hNI : (BitVec.ofNat 64 nInsts).toNat = nInsts := bv64_ofNat_rdWord_toNat witBs 3
  have hNP : (BitVec.ofNat 64 nPorts).toNat = nPorts := bv64_ofNat_rdWord_toNat witBs 4
  have hNN : (BitVec.ofNat 64 numNets).toNat = numNets := bv64_ofNat_rdWord_toNat elagBs 2
  let P := fun p =>
    decide (rdWord witBs (oPort.toNat + 3 * p) < nInsts) &&
    decide (rdWord witBs (oPort.toNat + 3 * p + 1) < numNets) &&
    decide (rdWord witBs (oPort.toNat + 3 * p + 2) < numNets) &&
    (rdWord elagBs (oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p + 1)) ==
     rdWord elagBs (oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p + 2)))
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPorts ∧
      rem = nPorts - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nPorts (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = nPorts :=
      Nat.le_antisymm hpLe (by have := ule_true_iff.mp hDone; rwa [hNP] at this)
    rwa [hpEq] at hPref
  · have hpLt : p.toNat < nPorts := by have := ule_false_iff.mp hMore; rwa [hNP] at this
    have hB : 4 * (oPort.toNat + 3 * p.toNat + 3) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
        p.toNat + 1 < 2 ^ 64 ∧ nPorts - (p.toNat + 1) < nPorts - p.toNat := by
      clear hPref hlt hQ; dsimp only [nPorts] at hpLt; omega
    have hP3 : (p * 3).toNat = 3 * p.toNat := bv64_mul3 p (by omega)
    have hW0 : (oPort + p * 3).toNat = oPort.toNat + 3 * p.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hP3]; omega), hP3]
    refine hRdW.triple hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hCLtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPLtB => ?_⟩⟩⟩
    have hILt : rdWord witBs (oPort.toNat + 3 * p.toNat) < nInsts := by
      have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hNI] at this
    have hCLt : rdWord witBs (oPort.toNat + 3 * p.toNat + 1) < numNets := by
      have := ule_false_iff.mp hCLtB; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
    have hPLt : rdWord witBs (oPort.toNat + 3 * p.toNat + 2) < numNets := by
      have := ule_false_iff.mp hPLtB; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
    have hCi : (oElagNet + BitVec.ofNat 64 (rdWord witBs (oPort.toNat + 3 * p.toNat + 1))).toNat =
        oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p.toNat + 1) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; dsimp only [numNets] at hCLt; omega),
          bv64_ofNat_rdWord_toNat]
    have hPi : (oElagNet + BitVec.ofNat 64 (rdWord witBs (oPort.toNat + 3 * p.toNat + 2))).toNat =
        oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p.toNat + 2) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; dsimp only [numNets] at hPLt; omega),
          bv64_ofNat_rdWord_toNat]
    refine hRdE.step (idx := .var _) hCi (by dsimp only [numNets] at hCLt; omega) ?_
    refine hRdE.step (idx := .var _) hPi (by dsimp only [numNets] at hPLt; omega) ?_; qbe_dsimp
    refine ⟨fun hEqL => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hLitEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
      (of_decide_eq_true hEqL)
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p hB.2.2.1
    exact hlt (nPorts - (p.toNat + 1)) (p + 1, ()) m hB.2.2.2
      ⟨rfl, by dsimp only; rw [hp1]; exact hpLt, by dsimp only; rw [hp1], by
        dsimp only; rw [hp1]; exact allRange_succ_of hPref (by simp [P, hILt, hCLt, hPLt, hLitEq])⟩

private theorem vspPass3Cells_wp (elagBuf witBuf oElagPi oElagFlop oElagPo oCell : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass3CellsSpec (elagBuf, witBuf, oElagPi, oElagFlop, oElagPo, oCell, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass3CellsFn.body
      (elagBuf, witBuf, oElagPi, oElagFlop, oElagPo, oCell, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hE32, hW40, hEPi, hEFl, hEOp, hWCell, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmW := sep_rot2 hm
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  dsimp only [Func.wp, vspPass3CellsFn]
  refine hRdW.imm 3 (by decide) (by omega) ?_
  refine hRdW.imm 5 (by decide) (by omega) ?_
  refine hRdE.hdr4_from2 (by omega) ?_
  refine hRdE.imm 7 (by decide) (by omega) ?_; qbe_dsimp
  let nInsts := rdWord witBs 3
  let nCells := rdWord witBs 5
  let numNets := rdWord elagBs 2
  let nPi := rdWord elagBs 3
  let nFlop := rdWord elagBs 4
  let nPo := rdWord elagBs 5
  let nOp := rdWord elagBs 7
  let oOpNat := oElagPo.toNat + 2 * nPo
  have hNI : (BitVec.ofNat 64 nInsts).toNat = nInsts := bv64_ofNat_rdWord_toNat witBs 3
  have hNC : (BitVec.ofNat 64 nCells).toNat = nCells := bv64_ofNat_rdWord_toNat witBs 5
  have hNN : (BitVec.ofNat 64 numNets).toNat = numNets := bv64_ofNat_rdWord_toNat elagBs 2
  have hNPi : (BitVec.ofNat 64 nPi).toNat = nPi := bv64_ofNat_rdWord_toNat elagBs 3
  have hNFl : (BitVec.ofNat 64 nFlop).toNat = nFlop := bv64_ofNat_rdWord_toNat elagBs 4
  have hNPo : (BitVec.ofNat 64 nPo).toNat = nPo := bv64_ofNat_rdWord_toNat elagBs 5
  have hNOp : (BitVec.ofNat 64 nOp).toNat = nOp := bv64_ofNat_rdWord_toNat elagBs 7
  have hPo2 : (BitVec.ofNat 64 nPo <<< (1 : Nat)).toNat = 2 * nPo := by
    rw [bv64_shl1 _ (by rw [hNPo]; dsimp only [nPo]; omega), hNPo]
  have hOOp : (oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))).toNat = oOpNat := by
    rw [bv64_add_toNat _ _ (by rw [hPo2]; dsimp only [nPo]; omega), hPo2]
  let P := fun c =>
    let instIdx  := rdWord witBs (oCell.toNat + 6 * c)
    let cellKind := rdWord witBs (oCell.toNat + 6 * c + 1)
    let elagIdx  := rdWord witBs (oCell.toNat + 6 * c + 2)
    let aNet     := rdWord witBs (oCell.toNat + 6 * c + 3)
    let bNet     := rdWord witBs (oCell.toNat + 6 * c + 4)
    let outNet   := rdWord witBs (oCell.toNat + 6 * c + 5)
    if instIdx >= nInsts || outNet >= numNets then false
    else if cellKind == 0 then
      elagIdx < nOp && aNet < numNets && bNet ≤ 1 &&
      rdWord elagBs (oOpNat + 4 * elagIdx) == outNet &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 1) == 1 &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 2) == aNet &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 3) == bNet
    else if cellKind == 1 then
      elagIdx < nOp &&
      rdWord elagBs (oOpNat + 4 * elagIdx) == outNet &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 2) == aNet &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 3) == bNet
    else if cellKind == 2 then
      elagIdx < nFlop && aNet < numNets && bNet < numNets &&
      rdWord elagBs (oElagFlop.toNat + 3 * elagIdx) == outNet &&
      rdWord elagBs (oElagFlop.toNat + 3 * elagIdx + 1) == aNet
    else if cellKind == 3 then
      elagIdx < nOp && aNet < numNets && bNet < numNets &&
      rdWord elagBs (oOpNat + 4 * elagIdx) == outNet &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 1) == 2 &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 2) == aNet &&
      rdWord elagBs (oOpNat + 4 * elagIdx + 3) == bNet
    else if cellKind == 4 then
      if elagIdx == 0 then aNet < nPi && rdWord elagBs (oElagPi.toNat + aNet) == outNet
      else if elagIdx == 1 then aNet < nPo && rdWord elagBs (oElagPo.toNat + 2 * aNet) == outNet
      else false
    else false
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nCells ∧
      rem = nCells - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nCells (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨c, ⟨⟩⟩ m' hlt ⟨hm', hcLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hcEq : c.toNat = nCells :=
      Nat.le_antisymm hcLe (by have := ule_true_iff.mp hDone; rwa [hNC] at this)
    rwa [hcEq] at hPref
  · have hcLt : c.toNat < nCells := by have := ule_false_iff.mp hMore; rwa [hNC] at this
    have hB : 4 * (oCell.toNat + 6 * c.toNat + 6) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
        elagBs.length ≤ 2 ^ 64 ∧ c.toNat + 1 < 2 ^ 64 ∧
        nCells - (c.toNat + 1) < nCells - c.toNat := by
      clear hPref hlt hQ; dsimp only [nCells] at hcLt; omega
    have hC6 : (c * 6).toNat = 6 * c.toNat := bv64_mul6 c (by omega)
    have hW0 : (oCell + c * 6).toNat = oCell.toNat + 6 * c.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hC6]; omega), hC6]
    refine hRdW.sextet hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOLtB => ?_⟩⟩
    have hILt : rdWord witBs (oCell.toNat + 6 * c.toNat) < nInsts := by
      have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hNI] at this
    have hOLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 5) < numNets := by
      have := ule_false_iff.mp hOLtB; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
    have hc1 : (c + 1).toNat = c.toNat + 1 := bv64_add1 c hB.2.2.2.1
    have hCont : P c.toNat = true → J (c + 1, ()) m := fun hPc =>
      hlt (nCells - (c.toNat + 1)) (c + 1, ()) m hB.2.2.2.2
        ⟨rfl, by dsimp only; rw [hc1]; exact hcLt, by dsimp only; rw [hc1],
          by dsimp only; rw [hc1]; exact allRange_succ_of hPref hPc⟩
    refine ⟨fun hK0 => ?_, fun _ => ?_⟩
    · have hk0 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK0)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hAIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBLe => ?_⟩⟩⟩
      have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nOp := by
        have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hNOp] at this
      have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < numNets := by
        have := ule_false_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
      have hB1 : rdWord witBs (oCell.toNat + 6 * c.toNat + 4) ≤ 1 := by
        have := ult_false_iff.mp hBLe; rwa [bv64_ofNat_rdWord_toNat] at this
      have hOpB : 4 * (oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 4) ≤
          elagBs.length := by
        clear hPref hlt hQ; dsimp only [oOpNat, nPo, nOp] at hIdxLt ⊢; omega
      have hE4 : (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<<
          (2 : Nat)).toNat = 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
      have hOw0 : ((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<< (2 : Nat))).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hOOp, hE4]; omega), hOOp, hE4]
      refine hRdE.quad hB.2.2.1 hOw0 hOpB ?_; qbe_dsimp
      refine ⟨fun hmO => ⟨fun hmT => ⟨fun hmA => ⟨fun hmB => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hO := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmO)
      have hT := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hmT)
      have hA := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmA)
      have hB_ := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmB)
      exact hCont (by simp [P, hILt, hOLt, hk0, hIdxLt, hALt, hB1, hO, hT, hA, hB_])
    refine ⟨fun hK1 => ?_, fun _ => ?_⟩
    · have hk1 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK1)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn => ?_⟩
      have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nOp := by
        have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hNOp] at this
      have hOpB : 4 * (oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 4) ≤
          elagBs.length := by
        clear hPref hlt hQ; dsimp only [oOpNat, nPo, nOp] at hIdxLt ⊢; omega
      have hE4 : (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<<
          (2 : Nat)).toNat = 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
      have hOw0 : ((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<< (2 : Nat))).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hOOp, hE4]; omega), hOOp, hE4]
      have hOw2 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<< (2 : Nat))) +
          2).toNat = oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 2 := by
        rw [bv64_add2 _ (by rw [hOw0]; omega), hOw0]
      have hOw3 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<< (2 : Nat))) +
          3).toNat = oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 3 := by
        rw [bv64_add3 _ (by rw [hOw0]; omega), hOw0]
      refine hRdE.step (idx := .var _) hOw0 (by omega) ?_
      refine hRdE.step (idx := .var _) hOw2 (by omega) ?_
      refine hRdE.step (idx := .var _) hOw3 (by omega) ?_; qbe_dsimp
      refine ⟨fun hmO => ⟨fun hmA => ⟨fun hmB => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hO := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmO)
      have hA := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmA)
      have hB_ := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmB)
      exact hCont (by simp [P, hILt, hOLt, hk1, hIdxLt, hO, hA, hB_])
    refine ⟨fun hK2 => ?_, fun _ => ?_⟩
    · have hk2 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK2)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hFlIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hAIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBIn => ?_⟩⟩⟩
      have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nFlop := by
        have := ule_false_iff.mp hFlIn; rwa [bv64_ofNat_rdWord_toNat, hNFl] at this
      have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < numNets := by
        have := ule_false_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
      have hBLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 4) < numNets := by
        have := ule_false_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
      have hFlB : 4 * (oElagFlop.toNat + 3 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 2) ≤
          elagBs.length := by
        clear hPref hlt hQ; dsimp only [nFlop] at hIdxLt; omega
      have hF3 : (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) * 3).toNat =
          3 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_mul3 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
      have hFw0 : (oElagFlop +
          BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) * 3).toNat =
          oElagFlop.toNat + 3 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hF3]; omega), hF3]
      refine hRdE.pair hB.2.2.1 hFw0 hFlB ?_; qbe_dsimp
      refine ⟨fun hmQ => ⟨fun hmN => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hQEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmQ)
      have hNEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmN)
      exact hCont (by simp [P, hILt, hOLt, hk2, hIdxLt, hALt, hBLt, hQEq, hNEq])
    refine ⟨fun hK3 => ?_, fun _ => ?_⟩
    · have hk3 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK3)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hAIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBIn => ?_⟩⟩⟩
      have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nOp := by
        have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hNOp] at this
      have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < numNets := by
        have := ule_false_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
      have hBLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 4) < numNets := by
        have := ule_false_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
      have hOpB : 4 * (oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 4) ≤
          elagBs.length := by
        clear hPref hlt hQ; dsimp only [oOpNat, nPo, nOp] at hIdxLt ⊢; omega
      have hE4 : (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<<
          (2 : Nat)).toNat = 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
      have hOw0 : ((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 2)) <<< (2 : Nat))).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hOOp, hE4]; omega), hOOp, hE4]
      refine hRdE.quad hB.2.2.1 hOw0 hOpB ?_; qbe_dsimp
      refine ⟨fun hmO => ⟨fun hmT => ⟨fun hmA => ⟨fun hmB => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hO := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmO)
      have hT := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hmT)
      have hA := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmA)
      have hB_ := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmB)
      exact hCont (by simp [P, hILt, hOLt, hk3, hIdxLt, hALt, hBLt, hO, hT, hA, hB_])
    refine ⟨fun hK4 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hk4 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK4)
    refine ⟨fun hE0 => ?_, fun _ => ⟨fun hE1 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩
    · have he0 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hE0)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPiIn => ?_⟩
      have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < nPi := by
        have := ule_false_iff.mp hPiIn; rwa [bv64_ofNat_rdWord_toNat, hNPi] at this
      have hPiW : (oElagPi + BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 3))).toNat =
          oElagPi.toNat + rdWord witBs (oCell.toNat + 6 * c.toNat + 3) := by
        rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; dsimp only [nPi] at hALt; omega),
            bv64_ofNat_rdWord_toNat]
      refine hRdE.step (idx := .var _) hPiW (by dsimp only [nPi] at hALt; omega) ?_; qbe_dsimp
      refine ⟨fun hmPi => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hPiEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmPi)
      exact hCont (by simp [P, hILt, hOLt, hk4, he0, hALt, hPiEq])
    · have he1 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hE1)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPoIn => ?_⟩
      have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < nPo := by
        have := ule_false_iff.mp hPoIn; rwa [bv64_ofNat_rdWord_toNat, hNPo] at this
      have hPoB : 4 * (oElagPo.toNat + 2 * rdWord witBs (oCell.toNat + 6 * c.toNat + 3)) + 4 ≤
          elagBs.length := by
        clear hPref hlt hQ; dsimp only [nPo] at hALt; omega
      have hA2 : (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 3)) <<<
          (1 : Nat)).toNat = 2 * rdWord witBs (oCell.toNat + 6 * c.toNat + 3) := by
        rw [bv64_shl1 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
      have hPoW : (oElagPo + (BitVec.ofNat 64 (rdWord witBs (oCell.toNat + 6 * c.toNat + 3)) <<<
          (1 : Nat))).toNat = oElagPo.toNat + 2 * rdWord witBs (oCell.toNat + 6 * c.toNat + 3) := by
        rw [bv64_add_toNat _ _ (by rw [hA2]; omega), hA2]
      refine hRdE.step (idx := .var _) hPoW hPoB ?_; qbe_dsimp
      refine ⟨fun hmPo => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hPoEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmPo)
      exact hCont (by simp [P, hILt, hOLt, hk4, he1, hALt, hPoEq])

private theorem vspPass4Clk_wp (elagBuf witBuf oElagNet oElagOp oClk : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4ClkSpec (elagBuf, witBuf, oElagNet, oElagOp, oClk, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4ClkFn.body
      (elagBuf, witBuf, oElagNet, oElagOp, oClk, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hE32, hW40, hENet, hEOp, hWClk, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmW := sep_rot2 hm
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  dsimp only [Func.wp, vspPass4ClkFn]
  refine hRdW.imm 3 (by decide) (by omega) ?_
  refine hRdW.imm 6 (by decide) (by omega) ?_
  refine hRdE.imm 2 (by decide) (by omega) ?_
  refine hRdE.imm 7 (by decide) (by omega) ?_
  let nInsts := rdWord witBs 3
  let nClk := rdWord witBs 6
  let numNets := rdWord elagBs 2
  let nOp := rdWord elagBs 7
  have hNI : (BitVec.ofNat 64 nInsts).toNat = nInsts := bv64_ofNat_rdWord_toNat witBs 3
  have hNK : (BitVec.ofNat 64 nClk).toNat = nClk := bv64_ofNat_rdWord_toNat witBs 6
  have hNN : (BitVec.ofNat 64 numNets).toNat = numNets := bv64_ofNat_rdWord_toNat elagBs 2
  have hNOp : (BitVec.ofNat 64 nOp).toNat = nOp := bv64_ofNat_rdWord_toNat elagBs 7
  let P := fun k =>
    let instIdx := rdWord witBs (oClk.toNat + 4 * k)
    let hopKind := rdWord witBs (oClk.toNat + 4 * k + 1)
    let srcNet  := rdWord witBs (oClk.toNat + 4 * k + 2)
    let dstNet  := rdWord witBs (oClk.toNat + 4 * k + 3)
    if srcNet >= numNets || dstNet >= numNets then false
    else if hopKind == 0 then
      instIdx < nInsts &&
      rdWord elagBs (oElagNet.toNat + dstNet) == rdWord elagBs (oElagNet.toNat + srcNet)
    else if hopKind == 1 then
      instIdx < nInsts &&
      rdWord elagBs (oElagNet.toNat + dstNet) == (rdWord elagBs (oElagNet.toNat + srcNet) ^^^ 1)
    else if hopKind == 2 then
      instIdx < nOp &&
      rdWord elagBs (oElagOp.toNat + 4 * instIdx) == dstNet &&
      rdWord elagBs (oElagOp.toNat + 4 * instIdx + 1) == 2 &&
      rdWord elagBs (oElagOp.toNat + 4 * instIdx + 2) == srcNet
    else false
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nClk ∧
      rem = nClk - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nClk (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nClk :=
      Nat.le_antisymm hkLe (by have := ule_true_iff.mp hDone; rwa [hNK] at this)
    rwa [hkEq] at hPref
  · have hkLt : k.toNat < nClk := by have := ule_false_iff.mp hMore; rwa [hNK] at this
    have hB : 4 * (oClk.toNat + 4 * k.toNat + 4) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
        elagBs.length ≤ 2 ^ 64 ∧ k.toNat + 1 < 2 ^ 64 ∧
        nClk - (k.toNat + 1) < nClk - k.toNat := by
      clear hPref hlt hQ; dsimp only [nClk] at hkLt; omega
    have hK4 : (k <<< (2 : Nat)).toNat = 4 * k.toNat := bv64_shl2 k (by omega)
    have hW0 : (oClk + (k <<< (2 : Nat))).toNat = oClk.toNat + 4 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK4]; omega), hK4]
    refine hRdW.quad hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hSLtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hDLtB => ?_⟩⟩
    have hSLt : rdWord witBs (oClk.toNat + 4 * k.toNat + 2) < numNets := by
      have := ule_false_iff.mp hSLtB; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
    have hDLt : rdWord witBs (oClk.toNat + 4 * k.toNat + 3) < numNets := by
      have := ule_false_iff.mp hDLtB; rwa [bv64_ofNat_rdWord_toNat, hNN] at this
    have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 k hB.2.2.2.1
    have hCont : P k.toNat = true → J (k + 1, ()) m := fun hPk =>
      hlt (nClk - (k.toNat + 1)) (k + 1, ()) m hB.2.2.2.2
        ⟨rfl, by dsimp only; rw [hk1]; exact hkLt, by dsimp only; rw [hk1],
          by dsimp only; rw [hk1]; exact allRange_succ_of hPref hPk⟩
    have hDi : (oElagNet + BitVec.ofNat 64 (rdWord witBs (oClk.toNat + 4 * k.toNat + 3))).toNat =
        oElagNet.toNat + rdWord witBs (oClk.toNat + 4 * k.toNat + 3) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; dsimp only [numNets] at hDLt; omega),
          bv64_ofNat_rdWord_toNat]
    have hSi : (oElagNet + BitVec.ofNat 64 (rdWord witBs (oClk.toNat + 4 * k.toNat + 2))).toNat =
        oElagNet.toNat + rdWord witBs (oClk.toNat + 4 * k.toNat + 2) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; dsimp only [numNets] at hSLt; omega),
          bv64_ofNat_rdWord_toNat]
    refine ⟨fun hK0 => ?_, fun _ => ⟨fun hK1 => ?_, fun _ => ⟨fun hK2 => ?_,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩⟩
    · have hk0 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK0)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB => ?_⟩
      have hILt : rdWord witBs (oClk.toNat + 4 * k.toNat) < nInsts := by
        have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hNI] at this
      refine hRdE.step (idx := .var _) hDi (by dsimp only [numNets] at hDLt; omega) ?_
      refine hRdE.step (idx := .var _) hSi (by dsimp only [numNets] at hSLt; omega) ?_; qbe_dsimp
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hLEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hEq)
      exact hCont (by simp [P, hSLt, hDLt, hk0, hILt, hLEq])
    · have hk1e := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK1)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB => ?_⟩
      have hILt : rdWord witBs (oClk.toNat + 4 * k.toNat) < nInsts := by
        have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hNI] at this
      refine hRdE.step (idx := .var _) hDi (by dsimp only [numNets] at hDLt; omega) ?_
      refine hRdE.step (idx := .var _) hSi (by dsimp only [numNets] at hSLt; omega) ?_; qbe_dsimp
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hLEq : rdWord elagBs (oElagNet.toNat + rdWord witBs (oClk.toNat + 4 * k.toNat + 3)) =
          rdWord elagBs (oElagNet.toNat + rdWord witBs (oClk.toNat + 4 * k.toNat + 2)) ^^^ 1 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hEq)
        rwa [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat] at this
      exact hCont (by simp [P, hSLt, hDLt, hk1e, hILt, hLEq])
    · have hk2e := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hK2)
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn => ?_⟩
      have hOpLt : rdWord witBs (oClk.toNat + 4 * k.toNat) < nOp := by
        have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hNOp] at this
      have hOpB : 4 * (oElagOp.toNat + 4 * rdWord witBs (oClk.toNat + 4 * k.toNat) + 3) ≤
          elagBs.length := by
        clear hPref hlt hQ; dsimp only [nOp] at hOpLt; omega
      have hO4 : (BitVec.ofNat 64 (rdWord witBs (oClk.toNat + 4 * k.toNat)) <<< (2 : Nat)).toNat =
          4 * rdWord witBs (oClk.toNat + 4 * k.toNat) := by
        rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
      have hOw0 : (oElagOp + (BitVec.ofNat 64 (rdWord witBs (oClk.toNat + 4 * k.toNat)) <<<
          (2 : Nat))).toNat = oElagOp.toNat + 4 * rdWord witBs (oClk.toNat + 4 * k.toNat) := by
        rw [bv64_add_toNat _ _ (by rw [hO4]; omega), hO4]
      refine hRdE.triple hB.2.2.1 hOw0 hOpB ?_; qbe_dsimp
      refine ⟨fun hmO => ⟨fun hmT => ⟨fun hmA => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hO := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmO)
      have hT := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hmT)
      have hA := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hmA)
      exact hCont (by simp [P, hSLt, hDLt, hk2e, hOpLt, hO, hT, hA])

private theorem vspPass4DeadFlags_wp (witBuf oDead numNets : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadFlagsSpec (witBuf, oDead, numNets, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadFlagsFn.body (witBuf, oDead, numNets, ()) m Q X := by
  obtain ⟨witBs, R, hnwW, hDLen, hm, hQ⟩ := h
  have hRdW := rd32Bound_vsp hnwW hm
  let P := fun id => decide (rdWord witBs (oDead.toNat + id) ≤ 1)
  dsimp only [Func.wp, vspPass4DeadFlagsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ numNets.toNat ∧
      rem = numNets.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ numNets.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨id, ⟨⟩⟩ m' hlt ⟨hm', hidLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hidEq : id.toNat = numNets.toNat := Nat.le_antisymm hidLe (ule_true_iff.mp hDone)
    rwa [hidEq] at hPref
  · have hidLt : id.toNat < numNets.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oDead.toNat + id.toNat) + 4 ≤ witBs.length ∧ id.toNat + 1 < 2 ^ 64 ∧
        numNets.toNat - (id.toNat + 1) < numNets.toNat - id.toNat := by
      clear hPref hlt hQ; omega
    have hWi : (oDead + id).toNat = oDead.toNat + id.toNat := bv64_add_toNat oDead id (by omega)
    refine hRdW.step (idx := .var _) hWi hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOk => ?_⟩
    have hLe1 : rdWord witBs (oDead.toNat + id.toNat) ≤ 1 := by
      have := ult_false_iff.mp hOk; rwa [bv64_ofNat_rdWord_toNat] at this
    have hid1 : (id + 1).toNat = id.toNat + 1 := bv64_add1 id hB.2.1
    exact hlt (numNets.toNat - (id.toNat + 1)) (id + 1, ()) m hB.2.2
      ⟨rfl, by dsimp only; rw [hid1]; exact hidLt, by dsimp only; rw [hid1], by
        dsimp only; rw [hid1]; exact allRange_succ_of hPref (by simp [P, hLe1])⟩

private theorem vspPass4DeadOps_wp (elagBuf witBuf oElagOp oDead numNets nOp : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadOpsSpec (elagBuf, witBuf, oElagOp, oDead, numNets, nOp, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadOpsFn.body
      (elagBuf, witBuf, oElagOp, oDead, numNets, nOp, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hEOp, hWDead, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmW := sep_rot2 hm
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  let P := fun k =>
    let outId := rdWord elagBs (oElagOp.toNat + 4 * k)
    let tag   := rdWord elagBs (oElagOp.toNat + 4 * k + 1)
    let aId   := rdWord elagBs (oElagOp.toNat + 4 * k + 2)
    let bId   := rdWord elagBs (oElagOp.toNat + 4 * k + 3)
    if outId >= numNets.toNat then false
    else if rdWord witBs (oDead.toNat + outId) != 0 then true
    else if tag == 0 then true
    else if tag == 1 then aId < numNets.toNat && rdWord witBs (oDead.toNat + aId) == 0
    else if tag == 2 || tag == 3 then
      aId < numNets.toNat && bId < numNets.toNat &&
      rdWord witBs (oDead.toNat + aId) == 0 && rdWord witBs (oDead.toNat + bId) == 0
    else false
  dsimp only [Func.wp, vspPass4DeadOpsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nOp.toNat ∧
      rem = nOp.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ nOp.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nOp.toNat := Nat.le_antisymm hkLe (ule_true_iff.mp hDone)
    rwa [hkEq] at hPref
  · have hkLt : k.toNat < nOp.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oElagOp.toNat + 4 * k.toNat + 4) ≤ elagBs.length ∧ elagBs.length ≤ 2 ^ 64 ∧
        k.toNat + 1 < 2 ^ 64 ∧ nOp.toNat - (k.toNat + 1) < nOp.toNat - k.toNat := by
      clear hPref hlt hQ; omega
    have hK4 : (k <<< (2 : Nat)).toNat = 4 * k.toNat := bv64_shl2 k (by omega)
    have hW0 : (oElagOp + (k <<< (2 : Nat))).toNat = oElagOp.toNat + 4 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK4]; omega), hK4]
    refine hRdE.quad hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOLtB => ?_⟩
    have hOLt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat) < numNets.toNat := by
      have := ule_false_iff.mp hOLtB; rwa [bv64_ofNat_rdWord_toNat] at this
    have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 k hB.2.2.1
    have hCont : P k.toNat = true → J (k + 1, ()) m := fun hPk =>
      hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m hB.2.2.2
        ⟨rfl, by dsimp only; rw [hk1]; exact hkLt, by dsimp only; rw [hk1],
          by dsimp only; rw [hk1]; exact allRange_succ_of hPref hPk⟩
    have hDoW : (oDead + BitVec.ofNat 64 (rdWord elagBs (oElagOp.toNat + 4 * k.toNat))).toNat =
        oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRdW.step (idx := .var _) hDoW (by omega) ?_; qbe_dsimp
    refine ⟨fun hDead => ?_, fun hLive => ?_⟩
    · have hNz := bv64_word_ne_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hDead)
      exact hCont (by simp [P, Nat.not_le.mpr hOLt, hNz])
    · have hZero := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (eq_of_ne_false hLive)
      refine ⟨fun hT0 => ?_, fun _ => ⟨fun hT1 => ?_, fun _ => ?_⟩⟩
      · have ht0 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hT0)
        exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht0])
      · have ht1 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hT1)
        refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hALtB => ?_⟩
        have hALt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
          have := ule_false_iff.mp hALtB; rwa [bv64_ofNat_rdWord_toNat] at this
        have hDaW : (oDead +
            BitVec.ofNat 64 (rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2))).toNat =
            oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) := by
          rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
        refine hRdW.step (idx := .var _) hDaW (by omega) ?_; qbe_dsimp
        refine ⟨fun hALive => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have hAZ := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hALive)
        exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht1, hALt, hAZ])
      · refine ⟨fun hT23 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have ht23 : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 1) = 2 ∨
            rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 1) = 3 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hT23
          rcases hT23 with h2 | h3
          · exact Or.inl (bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) h2)
          · exact Or.inr (bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) h3)
        refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hALtB =>
          ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBLtB => ?_⟩⟩
        have hALt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
          have := ule_false_iff.mp hALtB; rwa [bv64_ofNat_rdWord_toNat] at this
        have hBLt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 3) < numNets.toNat := by
          have := ule_false_iff.mp hBLtB; rwa [bv64_ofNat_rdWord_toNat] at this
        have hDaW : (oDead +
            BitVec.ofNat 64 (rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2))).toNat =
            oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) := by
          rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
        have hDbW : (oDead +
            BitVec.ofNat 64 (rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 3))).toNat =
            oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 3) := by
          rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
        refine hRdW.step (idx := .var _) hDaW (by omega) ?_
        refine hRdW.step (idx := .var _) hDbW (by omega) ?_; qbe_dsimp
        refine ⟨fun hALive => ⟨fun hBLive => ?_,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have hAZ := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hALive)
        have hBZ := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hBLive)
        rcases ht23 with ht2 | ht3
        · exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht2, hALt, hBLt, hAZ, hBZ])
        · exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht3, hALt, hBLt, hAZ, hBZ])

private theorem vspPass4DeadFlops_wp (elagBuf witBuf oElagFlop oDead numNets nFlop : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadFlopsSpec (elagBuf, witBuf, oElagFlop, oDead, numNets, nFlop, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadFlopsFn.body
      (elagBuf, witBuf, oElagFlop, oDead, numNets, nFlop, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hEFl, hWDead, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmW := sep_rot2 hm
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  let P := fun u =>
    let qId    := rdWord elagBs (oElagFlop.toNat + 3 * u)
    let nextId := rdWord elagBs (oElagFlop.toNat + 3 * u + 1)
    qId < numNets.toNat && nextId < numNets.toNat &&
    rdWord witBs (oDead.toNat + qId) == 0 && rdWord witBs (oDead.toNat + nextId) == 0
  dsimp only [Func.wp, vspPass4DeadFlopsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nFlop.toNat ∧
      rem = nFlop.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ nFlop.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨u, ⟨⟩⟩ m' hlt ⟨hm', huLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have huEq : u.toNat = nFlop.toNat := Nat.le_antisymm huLe (ule_true_iff.mp hDone)
    rwa [huEq] at hPref
  · have huLt : u.toNat < nFlop.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oElagFlop.toNat + 3 * u.toNat + 2) ≤ elagBs.length ∧ elagBs.length ≤ 2 ^ 64 ∧
        u.toNat + 1 < 2 ^ 64 ∧ nFlop.toNat - (u.toNat + 1) < nFlop.toNat - u.toNat := by
      clear hPref hlt hQ; omega
    have hU3 : (u * 3).toNat = 3 * u.toNat := bv64_mul3 u (by omega)
    have hW0 : (oElagFlop + u * 3).toNat = oElagFlop.toNat + 3 * u.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hU3]; omega), hU3]
    refine hRdE.pair hB.2.1 hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hQLtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hNLtB => ?_⟩⟩
    have hQLt : rdWord elagBs (oElagFlop.toNat + 3 * u.toNat) < numNets.toNat := by
      have := ule_false_iff.mp hQLtB; rwa [bv64_ofNat_rdWord_toNat] at this
    have hNLt : rdWord elagBs (oElagFlop.toNat + 3 * u.toNat + 1) < numNets.toNat := by
      have := ule_false_iff.mp hNLtB; rwa [bv64_ofNat_rdWord_toNat] at this
    have hDqW : (oDead + BitVec.ofNat 64 (rdWord elagBs (oElagFlop.toNat + 3 * u.toNat))).toNat =
        oDead.toNat + rdWord elagBs (oElagFlop.toNat + 3 * u.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    have hDnW : (oDead +
        BitVec.ofNat 64 (rdWord elagBs (oElagFlop.toNat + 3 * u.toNat + 1))).toNat =
        oDead.toNat + rdWord elagBs (oElagFlop.toNat + 3 * u.toNat + 1) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRdW.step (idx := .var _) hDqW (by omega) ?_
    refine hRdW.step (idx := .var _) hDnW (by omega) ?_; qbe_dsimp
    refine ⟨fun hQLive => ⟨fun hNLive => ?_,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hQZ := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hQLive)
    have hNZ := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hNLive)
    have hu1 : (u + 1).toNat = u.toNat + 1 := bv64_add1 u hB.2.2.1
    exact hlt (nFlop.toNat - (u.toNat + 1)) (u + 1, ()) m hB.2.2.2
      ⟨rfl, by dsimp only; rw [hu1]; exact huLt, by dsimp only; rw [hu1], by
        dsimp only; rw [hu1]; exact allRange_succ_of hPref (by simp [P, hQLt, hNLt, hQZ, hNZ])⟩

private theorem vspPass4DeadPos_wp (elagBuf witBuf oElagPo oDead numNets nPo : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadPosSpec (elagBuf, witBuf, oElagPo, oDead, numNets, nPo, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadPosFn.body
      (elagBuf, witBuf, oElagPo, oDead, numNets, nPo, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hEPo, hWDead, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := by rwa [sep_assoc] at hm
  have hmW := sep_rot2 hm
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  let P := fun p =>
    let poId := rdWord elagBs (oElagPo.toNat + 2 * p)
    poId < numNets.toNat && rdWord witBs (oDead.toNat + poId) == 0
  dsimp only [Func.wp, vspPass4DeadPosFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPo.toNat ∧
      rem = nPo.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nPo.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = nPo.toNat := Nat.le_antisymm hpLe (ule_true_iff.mp hDone)
    rwa [hpEq] at hPref
  · have hpLt : p.toNat < nPo.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oElagPo.toNat + 2 * p.toNat) + 4 ≤ elagBs.length ∧ p.toNat + 1 < 2 ^ 64 ∧
        nPo.toNat - (p.toNat + 1) < nPo.toNat - p.toNat := by
      clear hPref hlt hQ; omega
    have hP2 : (p <<< (1 : Nat)).toNat = 2 * p.toNat := bv64_shl1 p (by omega)
    have hW0 : (oElagPo + (p <<< (1 : Nat))).toNat = oElagPo.toNat + 2 * p.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hP2]; omega), hP2]
    refine hRdE.step (idx := .var _) hW0 hB.1 ?_; qbe_dsimp
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPLtB => ?_⟩
    have hPLt : rdWord elagBs (oElagPo.toNat + 2 * p.toNat) < numNets.toNat := by
      have := ule_false_iff.mp hPLtB; rwa [bv64_ofNat_rdWord_toNat] at this
    have hDpW : (oDead + BitVec.ofNat 64 (rdWord elagBs (oElagPo.toNat + 2 * p.toNat))).toNat =
        oDead.toNat + rdWord elagBs (oElagPo.toNat + 2 * p.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRdW.step (idx := .var _) hDpW (by omega) ?_; qbe_dsimp
    refine ⟨fun hPLive => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hPZ := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hPLive)
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p hB.2.1
    exact hlt (nPo.toNat - (p.toNat + 1)) (p + 1, ()) m hB.2.2
      ⟨rfl, by dsimp only; rw [hp1]; exact hpLt, by dsimp only; rw [hp1], by
        dsimp only; rw [hp1]; exact allRange_succ_of hPref (by simp [P, hPLt, hPZ])⟩

private theorem verilogSpanCheck_wp (nlBuf nlLen elagBuf elagLen witBuf witLen : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : verilogSpanCheckSpec (nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen, ()) m Q X) :
    Func.wp verilogSpanEnv verilogSpanCheckFn.body
      (nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen, ()) m Q X := by
  obtain ⟨nlBs, elagBs, witBs, R, hNlLen, hElagLen, hWitLen, hnwNl, hNlLen2, hnwE, hnwW,
    hm, hQ⟩ := h
  have hmE := sep_rot3_2 hm
  have hmW := sep_rot3_3 hm
  have hmNlW : (Eq (nlBs.At nlBuf) ⋆ Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := by
    have h1 := hmE; rw [← sep_assoc] at h1; exact sep_rot2 h1
  have hmEW : (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ (Eq (nlBs.At nlBuf) ⋆ R)) m := by
    have h1 := sep_rot3_1 hm; rw [← sep_assoc] at h1; exact sep_rot2 h1
  have hRdE := rd32Bound_vsp hnwE hmE
  have hRdW := rd32Bound_vsp hnwW hmW
  have rej : Q (0#64, ()) m := hQ 0#64 (fun h => by cases h)
  dsimp only [Func.wp, verilogSpanCheckFn]; qbe_dsimp
  refine ⟨fun _ => rej, fun hE32B => ⟨fun _ => rej, fun hW40B => ?_⟩⟩
  have hE32 : 32 ≤ elagBs.length := by have := ult_false_iff.mp hE32B; rwa [hElagLen] at this
  have hW40 : 40 ≤ witBs.length := by have := ult_false_iff.mp hW40B; rwa [hWitLen] at this
  refine hRdE.imm 0 (by decide) (by omega) ?_
  refine hRdE.imm 1 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hEMag => ⟨fun hEVer => ?_, fun _ => rej⟩, fun _ => rej⟩
  have hEMagEq : rdWord elagBs 0 = elabAigMagic :=
    bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hEMag)
  have hEVerEq : rdWord elagBs 1 = elabAigVersion :=
    bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hEVer)
  refine hRdW.imm 0 (by decide) (by omega) ?_
  refine hRdW.imm 1 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hWMag => ⟨fun hWVer => ?_, fun _ => rej⟩, fun _ => rej⟩
  have hWMagEq : rdWord witBs 0 = vspMagic :=
    bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hWMag)
  have hWVerEq : rdWord witBs 1 = vspVersion :=
    bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hWVer)
  refine hRdE.hdr6_from2 hE32 ?_
  refine hRdW.hdr6_from2 (by omega) ?_
  refine hRdW.imm 8 (by decide) (by omega) ?_
  refine hRdW.imm 9 (by decide) (by omega) ?_; qbe_dsimp
  obtain ⟨hMaxV, _, _, hOENet, hOEPi, hOEFlop, hOEPo, hOEOp, hETotB⟩ :=
    elabHeaderOffsets_eq elagBs
  obtain ⟨hOInst, hOPort, hOCell, hOClk, hODead, hWTotB⟩ := vspHeaderOffsets_eq witBs
  have hET2 := bv64_ofNat_rdWord_toNat elagBs 2; have hET3 := bv64_ofNat_rdWord_toNat elagBs 3
  have hET4 := bv64_ofNat_rdWord_toNat elagBs 4; have hET5 := bv64_ofNat_rdWord_toNat elagBs 5
  have hET6 := bv64_ofNat_rdWord_toNat elagBs 6; have hET7 := bv64_ofNat_rdWord_toNat elagBs 7
  have hWT2 := bv64_ofNat_rdWord_toNat witBs 2;  have hWT3 := bv64_ofNat_rdWord_toNat witBs 3
  refine ⟨fun hELenEq => ?_, fun _ => rej⟩
  have hElagExact : elagBs.length =
      4 * elabAigTotalWords (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5) (rdWord elagBs 6) (rdWord elagBs 7) := by
    have := congrArg BitVec.toNat (of_decide_eq_true hELenEq); rwa [hElagLen, hETotB] at this
  refine ⟨fun _ => rej, fun hMaxVOk => ?_⟩
  have hMaxVLe : rdWord elagBs 3 + rdWord elagBs 4 + 1 + rdWord elagBs 6 ≤ elabAigMaxVar := by
    have := ult_false_iff.mp hMaxVOk; rwa [hMaxV] at this
  refine ⟨fun hWLenEq => ⟨fun hDEq => ⟨fun hNEq => ⟨fun hOEq => ?_,
      fun _ => rej⟩, fun _ => rej⟩, fun _ => rej⟩, fun _ => rej⟩
  have hWitExact : witBs.length =
      4 * vspTotalWords (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) := by
    have := congrArg BitVec.toNat (of_decide_eq_true hWLenEq); rwa [hWitLen, hWTotB] at this
  have hDeadEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
    (of_decide_eq_true hDEq)
  have hWNumEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
    (of_decide_eq_true hNEq)
  have hWOpEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
    (of_decide_eq_true hOEq)
  have hSecBnds :
      4 * (offVspSpan + 3 * rdWord witBs 2) ≤ witBs.length ∧
      4 * (offVspInst (rdWord witBs 2) + 4 * rdWord witBs 3) ≤ witBs.length ∧
      4 * (offVspPort (rdWord witBs 2) (rdWord witBs 3) + 3 * rdWord witBs 4) ≤ witBs.length ∧
      4 * (offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) +
        6 * rdWord witBs 5) ≤ witBs.length ∧
      4 * (offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5) +
        4 * rdWord witBs 6) ≤ witBs.length ∧
      4 * (offVspDead (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) + rdWord elagBs 2) ≤ witBs.length ∧
      4 * (offNet (rdWord elagBs 6) + rdWord elagBs 2) ≤ elagBs.length ∧
      4 * (offPi (rdWord elagBs 6) (rdWord elagBs 2) + rdWord elagBs 3) ≤ elagBs.length ∧
      4 * (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) +
        3 * rdWord elagBs 4) ≤ elagBs.length ∧
      4 * (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) +
        2 * rdWord elagBs 5) ≤ elagBs.length ∧
      4 * (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) +
        2 * rdWord elagBs 5 + 4 * rdWord elagBs 7) ≤ elagBs.length ∧
      4 * (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3)
        (rdWord elagBs 4) (rdWord elagBs 5) + 4 * rdWord elagBs 7) ≤ elagBs.length := by
    rw [hWitExact, hElagExact, ← hDeadEq]
    unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst offVspSpan
      elabAigTotalWords offOp offPo offFlop offPi offNet
    omega
  -- Pass 1..4 sequential calls
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨nlBs, witBs, Eq (elagBs.At elagBuf) ⋆ R, hNlLen, hnwNl, hNlLen2, hnwW,
    by rw [hWT2]; exact hSecBnds.1, hmNlW, fun r1 hr1 => ?_⟩
  qbe_dsimp; refine ⟨fun hr1Nz => ?_, fun _ => rej⟩
  have hP1 : checkVspPass1 nlBs witBs (rdWord witBs 2) = true := by
    rw [← hWT2]; exact hr1 (of_decide_eq_true hr1Nz)
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨witBs, Eq (nlBs.At nlBuf) ⋆ Eq (elagBs.At elagBuf) ⋆ R, hnwW,
    by rw [hWT2]; exact hSecBnds.1, by rw [hOInst, hWT3]; exact hSecBnds.2.1, hmW,
    fun r2a hr2a => ?_⟩
  qbe_dsimp; refine ⟨fun hr2aNz => ?_, fun _ => rej⟩
  have hP2a : checkVspInstsSection witBs (rdWord witBs 2) (offVspInst (rdWord witBs 2))
      (rdWord witBs 3) = true := by
    have := hr2a (of_decide_eq_true hr2aNz); rwa [hWT2, hOInst, hWT3] at this
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW, hE32, hW40,
    by rw [hOENet]; exact hSecBnds.2.2.2.2.2.2.1, by rw [hOPort]; exact hSecBnds.2.2.1, hmEW,
    fun r2b hr2b => ?_⟩
  qbe_dsimp; refine ⟨fun hr2bNz => ?_, fun _ => rej⟩
  have hP2b : checkVspPortsSection elagBs witBs (rdWord witBs 3)
      (offVspPort (rdWord witBs 2) (rdWord witBs 3)) (rdWord witBs 4)
      (offNet (rdWord elagBs 6)) (rdWord elagBs 2) = true := by
    have := hr2b (of_decide_eq_true hr2bNz); rwa [hOPort, hOENet] at this
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW, hE32, hW40,
    by rw [hOEPi]; exact hSecBnds.2.2.2.2.2.2.2.1,
    by rw [hOEFlop]; exact hSecBnds.2.2.2.2.2.2.2.2.1,
    by rw [hOEPo]; exact hSecBnds.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hOCell]; exact hSecBnds.2.2.2.1, hmEW, fun r3 hr3 => ?_⟩
  qbe_dsimp; refine ⟨fun hr3Nz => ?_, fun _ => rej⟩
  have hP3 : checkVspCellsSection elagBs witBs (rdWord witBs 3)
      (offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)) (rdWord witBs 5)
      (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) (rdWord elagBs 5) (rdWord elagBs 7)
      (offPi (rdWord elagBs 6) (rdWord elagBs 2))
      (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3))
      (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4))
      (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5)) = true := by
    have := hr3 (of_decide_eq_true hr3Nz); rwa [hOCell, hOEPi, hOEFlop, hOEPo] at this
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW, hE32, hW40,
    by rw [hOENet]; exact hSecBnds.2.2.2.2.2.2.1,
    by rw [hOEOp]; exact hSecBnds.2.2.2.2.2.2.2.2.2.2.2,
    by rw [hOClk]; exact hSecBnds.2.2.2.2.1, hmEW, fun r4a hr4a => ?_⟩
  qbe_dsimp; refine ⟨fun hr4aNz => ?_, fun _ => rej⟩
  have hP4a : checkVspClkHopsSection elagBs witBs (rdWord witBs 3)
      (offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5))
      (rdWord witBs 6) (rdWord elagBs 2) (rdWord elagBs 7)
      (offNet (rdWord elagBs 6))
      (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5)) = true := by
    have := hr4a (of_decide_eq_true hr4aNz); rwa [hOClk, hOENet, hOEOp] at this
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨witBs, Eq (nlBs.At nlBuf) ⋆ Eq (elagBs.At elagBuf) ⋆ R, hnwW,
    by rw [hODead, hET2]; exact hSecBnds.2.2.2.2.2.1, hmW, fun r4b1 hr4b1 => ?_⟩
  qbe_dsimp; refine ⟨fun hr4b1Nz => ?_, fun _ => rej⟩
  have hP4b1 := hr4b1 (of_decide_eq_true hr4b1Nz)
  rw [hODead, hET2] at hP4b1
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW,
    by rw [hOEOp, hET7]; exact hSecBnds.2.2.2.2.2.2.2.2.2.2.2,
    by rw [hODead, hET2]; exact hSecBnds.2.2.2.2.2.1, hmEW, fun r4b2 hr4b2 => ?_⟩
  qbe_dsimp; refine ⟨fun hr4b2Nz => ?_, fun _ => rej⟩
  have hP4b2 := hr4b2 (of_decide_eq_true hr4b2Nz)
  rw [hOEOp, hODead, hET2, hET7] at hP4b2
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW,
    by rw [hOEFlop, hET4]; exact hSecBnds.2.2.2.2.2.2.2.2.1,
    by rw [hODead, hET2]; exact hSecBnds.2.2.2.2.2.1, hmEW, fun r4b3 hr4b3 => ?_⟩
  qbe_dsimp; refine ⟨fun hr4b3Nz => ?_, fun _ => rej⟩
  have hP4b3 := hr4b3 (of_decide_eq_true hr4b3Nz)
  rw [hOEFlop, hODead, hET2, hET4] at hP4b3
  apply wp_call_vsp; unfold verilogSpanEnv; dsimp only [vals, Arg.val]
  refine ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW,
    by rw [hOEPo, hET5]; exact hSecBnds.2.2.2.2.2.2.2.2.2.1,
    by rw [hODead, hET2]; exact hSecBnds.2.2.2.2.2.1, hmEW, fun r4b4 hr4b4 => ?_⟩
  qbe_dsimp; refine hQ _ fun hrc1 => ?_
  have hr4b4Nz : r4b4 ≠ 0#64 := fun hz => by simp [hz] at hrc1
  have hP4b4 := hr4b4 hr4b4Nz
  rw [hOEPo, hODead, hET2, hET5] at hP4b4
  unfold checkVerilogSpanWire
  have hEL : (decide (elagBs.length < 32) || decide (witBs.length < 40)) = false := by
    simp [Nat.not_lt.mpr hE32, Nat.not_lt.mpr hW40]
  have hMV : ¬ (rdWord elagBs 3 + rdWord elagBs 4 + 1 + rdWord elagBs 6 > elabAigMaxVar) :=
    Nat.not_lt.mpr hMaxVLe
  rw [ite_eq_right (by simp [hEL])]
  simp only [hEMagEq, hEVerEq, hWMagEq, hWVerEq, hElagExact, hMV, hWitExact,
    hDeadEq, hWNumEq, hWOpEq, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    decide_false, hP1, hP2a, hP2b, hP3, hP4a, checkVspDeadSection,
    hP4b1, hP4b2, hP4b3, hP4b4, Bool.and_self]

/-! ## 5. Top-Level Module Soundness (`ModuleOk verilogSpanEnv verilogSpanMod`) -/

/-- Verified QBE-IR module soundness certificate for all `15` functions of `verilogSpanMod`
(`<= std3`, `0` `sorry`, `0` warnings). -/
public theorem verilogSpanMod_ok : ModuleOk verilogSpanEnv verilogSpanMod :=
  Module.moduleOk_of_checkAcyclic verilogSpanMod_acyclic
    (fun f hf => by
      simp only [verilogSpanMod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      · exact vspRd8_wf
      · exact vspRd32_wf
      · exact vspSkipLineCmt_wf
      · exact vspSkipBlockCmt_wf
      · exact vspSkipWsCmts_wf
      · exact vspPass1_wf
      · exact vspPass2Insts_wf
      · exact vspPass2Ports_wf
      · exact vspPass3Cells_wf
      · exact vspPass4Clk_wf
      · exact vspPass4DeadFlags_wf
      · exact vspPass4DeadOps_wf
      · exact vspPass4DeadFlops_wf
      · exact vspPass4DeadPos_wf
      · exact verilogSpanCheck_wf)
    (fun f hf xs m Q X hc => by
      simp only [verilogSpanMod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl
      · dsimp only [vspRd8Fn] at hc ⊢; rcases xs with ⟨a, b, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspRd8_wp a b m Q X hc
      · dsimp only [vspRd32Fn] at hc ⊢; rcases xs with ⟨a, b, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspRd32_wp a b m Q X hc
      · dsimp only [vspSkipLineCmtFn] at hc ⊢; rcases xs with ⟨a, b, c, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspSkipLineCmt_wp a b c m Q X hc
      · dsimp only [vspSkipBlockCmtFn] at hc ⊢; rcases xs with ⟨a, b, c, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspSkipBlockCmt_wp a b c m Q X hc
      · dsimp only [vspSkipWsCmtsFn] at hc ⊢; rcases xs with ⟨a, b, c, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspSkipWsCmts_wp a b c m Q X hc
      · dsimp only [vspPass1Fn] at hc ⊢; rcases xs with ⟨a, b, c, d, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass1_wp a b c d m Q X hc
      · dsimp only [vspPass2InstsFn] at hc ⊢; rcases xs with ⟨a, b, c, d, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass2Insts_wp a b c d m Q X hc
      · dsimp only [vspPass2PortsFn] at hc ⊢; rcases xs with ⟨a, b, c, d, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass2Ports_wp a b c d m Q X hc
      · dsimp only [vspPass3CellsFn] at hc ⊢; rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass3Cells_wp a b c d e g m Q X hc
      · dsimp only [vspPass4ClkFn] at hc ⊢; rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass4Clk_wp a b c d e m Q X hc
      · dsimp only [vspPass4DeadFlagsFn] at hc ⊢; rcases xs with ⟨a, b, c, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass4DeadFlags_wp a b c m Q X hc
      · dsimp only [vspPass4DeadOpsFn] at hc ⊢; rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass4DeadOps_wp a b c d e g m Q X hc
      · dsimp only [vspPass4DeadFlopsFn] at hc ⊢; rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass4DeadFlops_wp a b c d e g m Q X hc
      · dsimp only [vspPass4DeadPosFn] at hc ⊢; rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact vspPass4DeadPos_wp a b c d e g m Q X hc
      · dsimp only [verilogSpanCheckFn] at hc ⊢; rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩
        unfold verilogSpanEnv at hc; exact verilogSpanCheck_wp a b c d e g m Q X hc)

end LeanQbe.T.Examples.Cec.VerilogSpanNative
