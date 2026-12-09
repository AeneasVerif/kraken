/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Spec
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Program
public import LeanQbe.T.Logic.Mem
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

open LeanQbe.T
open LeanQbe.T.Examples.Cec.ElabAigNative

/-! ## 1. Function Contracts & `verilogSpanEnv` -/

@[expose] public section

def vspRd8Spec : Spec [i64, i64] [i64] :=
  fun (buf, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      pos.toNat < bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (rdByte bs pos.toNat), ()) m

def vspRd32Spec : Spec [i64, i64] [i64] :=
  fun (buf, idx, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (rdWord bs idx.toNat), ()) m

def vspSkipLineCmtSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      bs.length + 2 < 2 ^ 64 ∧
      pos.toNat ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (skipLineCmt bs pos.toNat), ()) m

def vspSkipBlockCmtSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      bs.length + 2 < 2 ^ 64 ∧
      pos.toNat ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (skipBlockCmt bs pos.toNat), ()) m

def vspSkipWsCmtsSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      bs.length + 2 < 2 ^ 64 ∧
      pos.toNat ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat), ()) m

def vspPass1Spec : Spec [i64, i64, i64, i64] [i64] :=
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

def vspPass2InstsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (witBuf, nSpans, oInst, nInsts, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (offVspSpan + 3 * nSpans.toNat) ≤ witBs.length ∧
      4 * (oInst.toNat + 4 * nInsts.toNat) ≤ witBs.length ∧
      (Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkVspInstsSection witBs nSpans.toNat oInst.toNat nInsts.toNat = true) →
        Q (rc, ()) m

def vspPass2PortsSpec : Spec [i64, i64, i64, i64] [i64] :=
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

def vspPass3CellsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

def vspPass4ClkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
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

def vspPass4DeadFlagsSpec : Spec [i64, i64, i64] [i64] :=
  fun (witBuf, oDead, numNets, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      witBuf.toNat + witBs.length < 2 ^ 64 ∧
      4 * (oDead.toNat + numNets.toNat) ≤ witBs.length ∧
      (Eq (witBs.At witBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          allRange numNets.toNat (fun id => rdWord witBs (oDead.toNat + id) ≤ 1) = true) →
        Q (rc, ()) m

def vspPass4DeadOpsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

def vspPass4DeadFlopsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

def vspPass4DeadPosSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

def verilogSpanCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

def verilogSpanEnv : Env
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

end

/-! ## 2. BitVec Arithmetic, Memory Load Lemmas & Call Combinators -/

private theorem bv64_shl_toNat (x : BitVec 64) {k : Nat} (hk : k < 64)
    (hBound : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< BitVec.ofNat 64 k).toNat = x.toNat * 2 ^ k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  change (x <<< (BitVec.ofNat 64 k).toNat).toNat = x.toNat * 2 ^ k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hBound]

private theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_add_c (a : BitVec 64) (c : Nat) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hc : c < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

private theorem bv64_mul_c (a : BitVec 64) (c : Nat) (h : a.toNat * c < 2 ^ 64) (hc : c < 2 ^ 64) :
    (a * BitVec.ofNat 64 c).toNat = a.toNat * c := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

private theorem bv64_shl1 (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shl2 (x : BitVec 64) (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_add1 (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := bv64_add_c a 1 h

private theorem bv64_add2 (a : BitVec 64) (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2).toNat = a.toNat + 2 := bv64_add_c a 2 h

private theorem bv64_add3 (a : BitVec 64) (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3).toNat = a.toNat + 3 := bv64_add_c a 3 h

private theorem bv64_add4 (a : BitVec 64) (h : a.toNat + 4 < 2 ^ 64) :
    (a + 4).toNat = a.toNat + 4 := bv64_add_c a 4 h

private theorem bv64_add5 (a : BitVec 64) (h : a.toNat + 5 < 2 ^ 64) :
    (a + 5).toNat = a.toNat + 5 := bv64_add_c a 5 h

private theorem bv64_add8 (a : BitVec 64) (h : a.toNat + 8 < 2 ^ 64) :
    (a + 8).toNat = a.toNat + 8 := bv64_add_c a 8 h

private theorem bv64_add10 (a : BitVec 64) (h : a.toNat + 10 < 2 ^ 64) :
    (a + 10).toNat = a.toNat + 10 := bv64_add_c a 10 h

private theorem bv64_mul3 (a : BitVec 64) (h : 3 * a.toNat < 2 ^ 64) :
    (a * 3).toNat = 3 * a.toNat := by
  have hm := bv64_mul_c a 3 (by omega) (by decide)
  change (a * 3).toNat = a.toNat * 3 at hm; omega

private theorem bv64_mul6 (a : BitVec 64) (h : 6 * a.toNat < 2 ^ 64) :
    (a * 6).toNat = 6 * a.toNat := by
  have hm := bv64_mul_c a 6 (by omega) (by decide)
  change (a * 6).toNat = a.toNat * 6 at hm; omega

private theorem rdByte_lt_pow8 (bs : List UInt8) (pos : Nat) :
    rdByte bs pos < 256 :=
  (bs.getD pos 0).toNat_lt

private theorem bv64_ofNat_rdByte_toNat (bs : List UInt8) (pos : Nat) :
    (BitVec.ofNat 64 (rdByte bs pos)).toNat = rdByte bs pos := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (rdByte_lt_pow8 bs pos) (by decide))]

private theorem rdWord_lt_pow32 (bs : List UInt8) (idx : Nat) :
    rdWord bs idx < 2 ^ 32 :=
  (rd32At bs (4 * idx)).toNat_lt

private theorem bv64_ofNat_rdWord_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 64 (rdWord bs idx)).toNat = rdWord bs idx := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (rdWord_lt_pow32 bs idx) (by decide))]

private theorem sel_ne0 {P : Prop} [Decidable P] (h : (if P then 1#64 else 0#64) ≠ 0#64) : P := by
  by_cases hP : P
  · exact hP
  · simp [hP] at h

private theorem ult_true_iff {a b : BitVec 64} :
    (a.ult b = true) ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

private theorem ult_false_iff {a b : BitVec 64} :
    (a.ult b = false) ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

private theorem ule_true_iff {a b : BitVec 64} :
    (a.ule b = true) ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

private theorem allRange_succ_of {n : Nat} {P : Nat → Bool}
    (h1 : allRange n P = true) (h2 : P n = true) : allRange (n + 1) P = true := by
  rw [allRange_iff]; intro i hi
  by_cases h : i = n
  · subst h; exact h2
  · exact allRange_iff.mp h1 i (by omega)

private theorem ule_false_iff {a b : BitVec 64} :
    (a.ule b = false) ↔ b.toNat < a.toNat := by
  simp [BitVec.ule]

private theorem wp_call_vsp {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : verilogSpanEnv f as rs (vals args) m (fun r m' => wp verilogSpanEnv Q X (k r) m') X) :
    wp verilogSpanEnv Q X (.call f args k) m := by
  simp only [wp]
  exact ⟨_, X, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem wp_call_rd8 {Q : Post [i64]} {X : XPost} {buf pos : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : pos.toNat < bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp verilogSpanEnv Q X (k (BitVec.ofNat 64 (rdByte bs pos.toNat), ())) m) :
    wp verilogSpanEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "vsp_rd8" (.var buf, .var pos, ()) k) m :=
  wp_call_vsp ⟨bs, R, hnw, hin, hm, hk⟩

private theorem wp_call_rd32 {Q : Post [i64]} {X : XPost} {buf idx : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp verilogSpanEnv Q X (k (BitVec.ofNat 64 (rdWord bs idx.toNat), ())) m) :
    wp verilogSpanEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "vsp_rd32" (.var buf, .var idx, ()) k) m :=
  wp_call_vsp ⟨bs, R, hnw, hin, hm, hk⟩

private theorem wp_call_rd32_imm {Q : Post [i64]} {X : XPost} {buf idx : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp verilogSpanEnv Q X (k (BitVec.ofNat 64 (rdWord bs idx.toNat), ())) m) :
    wp verilogSpanEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "vsp_rd32" (.var buf, .imm idx, ()) k) m :=
  wp_call_vsp ⟨bs, R, hnw, hin, hm, hk⟩

private theorem take1_drop_eq (bs : List UInt8) {off : Nat} (h : off < bs.length) :
    (bs.drop off).take 1 = [bs[off]] := by
  have hlen1 : 1 ≤ (bs.drop off).length := by simp; omega
  rcases hd0 : bs.drop off with _ | ⟨x0, tl0⟩
  · simp [hd0] at hlen1
  have hx0 : x0 = bs[off] := by
    have := congrArg (·[0]?) hd0; simpa [List.getElem?_drop, h] using this.symm
  simp [hx0]

private theorem loadVal_rd8 {buf pos : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : pos.toNat < bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 8) (buf + pos) = some (bs.getD pos.toNat 0).toBitVec := by
  let off := pos.toNat
  have hPosEq : pos = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq; simp [off]
  rw [hPosEq]
  let pfx := bs.take off
  let mid := (bs.drop off).take 1
  let sfx := bs.drop (off + 1)
  have hPfxLen : pfx.length = off := by simp [pfx, Nat.min_eq_left (by omega : off ≤ bs.length)]
  have hMidLen : mid.length = 1 := by
    simp [mid, Nat.min_eq_left (by omega : 1 ≤ bs.length - off)]
  have hSplit1 : bs = pfx ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = mid ++ sfx := by
    have h := (List.take_append_drop 1 (bs.drop off)).symm
    simpa [mid, sfx, List.drop_drop, Nat.add_comm] using h
  have hSep1 : Eq (bs.At buf) =
      (Eq (pfx.At buf) ⋆ Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off))) := by
    conv => lhs; rw [hSplit1]
    have ha := Mem.At_append_sep pfx (bs.drop off) buf (by simp [pfx]; omega)
    simpa [hPfxLen] using ha
  have hSep2 : Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off)) =
      (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
        Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 1))) := by
    conv => lhs; rw [hSplit2]
    have ha := Mem.At_append_sep mid sfx (buf + BitVec.ofNat 64 off)
      (by simp [mid, sfx]; omega)
    simpa [hMidLen] using ha
  have hmMid : (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
      (Eq (pfx.At buf) ⋆ Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 1)) ⋆ R)) m := by
    rw [hSep1, hSep2] at hm
    exact sep_cast hm (by ac_rfl)
  have hLoadInt : m.loadInt (buf + BitVec.ofNat 64 off) 1 = some (Int.ofBytes mid) :=
    Mem.loadInt_sep mid (buf + BitVec.ofNat 64 off) 1 _ m hmMid hMidLen (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, hLoadInt, Option.bind_some, ofBits, Option.some.injEq]
  have hMidEq : mid = [bs[off]] := take1_drop_eq bs hIn
  have hGet : bs.getD off 0 = bs[off] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIn]; rfl
  have hOffNat : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hMidEq, hOffNat, hGet]
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes]

private theorem u32LE_toBitVec_eq (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec =
    BitVec.ofNat 32 b0.toNat |||
      (BitVec.ofNat 32 b1.toNat <<< 8) |||
      (BitVec.ofNat 32 b2.toNat <<< 16) |||
      (BitVec.ofNat 32 b3.toNat <<< 24) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
  have hu : ∀ x : UInt8, x.toUInt32.toBitVec = BitVec.ofNat 32 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hx := x.toNat_lt
    simp [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
  simp only [hu]
  rfl

private theorem take4_drop_eq (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hlen4 : 4 ≤ (bs.drop off).length := by simp; omega
  rcases hd0 : bs.drop off with _ | ⟨x0, tl0⟩
  · simp [hd0] at hlen4
  rcases hd1 : tl0 with _ | ⟨x1, tl1⟩
  · simp [hd0, hd1] at hlen4
  rcases hd2 : tl1 with _ | ⟨x2, tl2⟩
  · simp [hd0, hd1, hd2] at hlen4
  rcases hd3 : tl2 with _ | ⟨x3, tl3⟩
  · simp [hd0, hd1, hd2, hd3] at hlen4
  have hx0 : x0 = bs[off] := by
    have := congrArg (·[0]?) hd0; simpa [List.getElem?_drop, h0] using this.symm
  have hx1 : x1 = bs[off + 1] := by
    have := congrArg (·[1]?) hd0; simpa [hd1, List.getElem?_drop, h1] using this.symm
  have hx2 : x2 = bs[off + 2] := by
    have := congrArg (·[2]?) hd0; simpa [hd1, hd2, List.getElem?_drop, h2] using this.symm
  have hx3 : x3 = bs[off + 3] := by
    have := congrArg (·[3]?) hd0; simpa [hd1, hd2, hd3, List.getElem?_drop, h3] using this.symm
  simp [hx0, hx1, hx2, hx3]

private theorem rd32At_toBitVec_eq_ofInt_ofBytes (bs : List UInt8) {off : Nat}
    (h : off + 4 ≤ bs.length) :
    (rd32At bs off).toBitVec = BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hget : ∀ k, (hk : k < bs.length) → bs.getD k 0 = bs[k] := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  rw [take4_drop_eq bs h, bv32_ofInt_ofBytes]
  simp only [rd32At, hget off h0, hget (off + 1) h1, hget (off + 2) h2, hget (off + 3) h3]
  exact u32LE_toBitVec_eq _ _ _ _

private theorem loadVal_rd32At {buf idx : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 32) (buf + (idx <<< 2#64)) = some (rd32At bs (4 * idx.toNat)).toBitVec := by
  let off := 4 * idx.toNat
  have hShift : idx <<< 2#64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shl_toNat idx (by decide) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hShift]
  let pfx := bs.take off
  let mid := (bs.drop off).take 4
  let sfx := bs.drop (off + 4)
  have hPfxLen : pfx.length = off := by simp [pfx, Nat.min_eq_left (by omega : off ≤ bs.length)]
  have hMidLen : mid.length = 4 := by
    simp [mid, Nat.min_eq_left (by omega : 4 ≤ bs.length - off)]
  have hSplit1 : bs = pfx ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = mid ++ sfx := by
    have h := (List.take_append_drop 4 (bs.drop off)).symm
    simpa [mid, sfx, List.drop_drop, Nat.add_comm] using h
  have hSep1 : Eq (bs.At buf) =
      (Eq (pfx.At buf) ⋆ Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off))) := by
    conv => lhs; rw [hSplit1]
    have ha := Mem.At_append_sep pfx (bs.drop off) buf (by simp [pfx]; omega)
    simpa [hPfxLen] using ha
  have hSep2 : Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off)) =
      (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
        Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 4))) := by
    conv => lhs; rw [hSplit2]
    have ha := Mem.At_append_sep mid sfx (buf + BitVec.ofNat 64 off)
      (by simp [mid, sfx]; omega)
    simpa [hMidLen] using ha
  have hmMid : (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
      (Eq (pfx.At buf) ⋆ Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 4)) ⋆ R)) m := by
    rw [hSep1, hSep2] at hm
    exact sep_cast hm (by ac_rfl)
  have hLoadInt : m.loadInt (buf + BitVec.ofNat 64 off) 4 = some (Int.ofBytes mid) :=
    Mem.loadInt_sep mid (buf + BitVec.ofNat 64 off) 4 _ m hmMid hMidLen (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, hLoadInt, Option.bind_some, ofBits, Option.some.injEq]
  exact (rd32At_toBitVec_eq_ofInt_ofBytes bs hIn).symm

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
            · simp only [hT]
              exact skipWsAndCmts_le_succ bs (skipBlockCmt bs (pos + 2)) hT.1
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
  dsimp only [Func.wp, vspRd8Fn]
  t_wp_unfold
  refine ⟨(bs.getD pos.toNat 0).toBitVec, loadVal_rd8 hnw hin hm, ?_⟩
  have hZext : BitVec.setWidth 64 (bs.getD pos.toNat 0).toBitVec =
      BitVec.ofNat 64 (rdByte bs pos.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [rdByte, BitVec.toNat_setWidth]
  rw [hZext]; exact hQ

private theorem vspRd32_wp (buf idx : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspRd32Spec (buf, idx, ()) m Q X) :
    Func.wp verilogSpanEnv vspRd32Fn.body (buf, idx, ()) m Q X := by
  obtain ⟨bs, R, hnw, hin, hm, hQ⟩ := h
  dsimp only [Func.wp, vspRd32Fn]
  t_wp_unfold
  refine ⟨(rd32At bs (4 * idx.toNat)).toBitVec, loadVal_rd32At hnw hin hm, ?_⟩
  have hZext : BitVec.setWidth 64 (rd32At bs (4 * idx.toNat)).toBitVec =
      BitVec.ofNat 64 (rdWord bs idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [rdWord, BitVec.toNat_setWidth]
  rw [hZext]; exact hQ

private theorem vspSkipLineCmt_wp (buf len pos : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspSkipLineCmtSpec (buf, len, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspSkipLineCmtFn.body (buf, len, pos, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hLen2, hPosLe, hm, hQ⟩ := h
  dsimp only [Func.wp, vspSkipLineCmtFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ bs.length ∧
      rem = bs.length - xs.1.toNat ∧
      skipLineCmt bs xs.1.toNat = skipLineCmt bs pos.toNat) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ (bs.length - pos.toNat) (pos, ()) m ⟨rfl, hPosLe, rfl, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hEq⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = bs.length := by have := ule_true_iff.mp hDone; omega
    have hRes : skipLineCmt bs pos.toNat = bs.length := by
      rw [← hEq]; unfold skipLineCmt; rw [ite_eq_right (by omega)]
    have hLenBv : len = BitVec.ofNat 64 (skipLineCmt bs pos.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [hRes, hLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rwa [hLenBv]
  · have hpLt : p.toNat < bs.length := by have := ule_false_iff.mp hMore; omega
    refine wp_call_rd8 hnw hpLt hm ?_
    t_wp_unfold
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by omega)
    refine ⟨fun hNl => ?_, fun hNotNl => ?_⟩
    · have hC : rdByte bs p.toNat = 10 := by
        have := congrArg BitVec.toNat hNl; rwa [bv64_ofNat_rdByte_toNat] at this
      have hRes : skipLineCmt bs pos.toNat = p.toNat + 1 := by
        rw [← hEq]; unfold skipLineCmt; rw [ite_eq_left hpLt, ite_eq_left (by simp [hC])]
      have hBv : p + 1 = BitVec.ofNat 64 (skipLineCmt bs pos.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [hp1, hRes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rwa [hBv]
    · have hC : rdByte bs p.toNat ≠ 10 := by
        intro hc; apply hNotNl; apply BitVec.eq_of_toNat_eq
        rw [bv64_ofNat_rdByte_toNat, hc]; rfl
      have hStep : skipLineCmt bs (p.toNat + 1) = skipLineCmt bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipLineCmt
        rw [ite_eq_left hpLt, ite_eq_right (by simp [hC])]
      exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by omega)
        ⟨rfl, by rw [hp1]; omega, by rw [hp1], by rwa [hp1]⟩

private theorem vspSkipBlockCmt_wp (buf len pos : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspSkipBlockCmtSpec (buf, len, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspSkipBlockCmtFn.body (buf, len, pos, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hLen2, hPosLe, hm, hQ⟩ := h
  dsimp only [Func.wp, vspSkipBlockCmtFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ bs.length ∧
      rem = bs.length - xs.1.toNat ∧
      skipBlockCmt bs xs.1.toNat = skipBlockCmt bs pos.toNat) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ (bs.length - pos.toNat) (pos, ()) m ⟨rfl, hPosLe, rfl, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hEq⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by omega)
  refine ⟨fun hOob => ?_, fun hIn => ?_⟩
  · have hGe : bs.length ≤ p.toNat + 1 := by have := ule_true_iff.mp hOob; omega
    have hRes : skipBlockCmt bs pos.toNat = bs.length + 1 := by
      rw [← hEq]; unfold skipBlockCmt; rw [ite_eq_right (by omega)]
    have hBv : len + 1 = BitVec.ofNat 64 (skipBlockCmt bs pos.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add1 len (by omega), hLen, hRes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rwa [hBv]
  · have hp1Lt : p.toNat + 1 < bs.length := by have := ule_false_iff.mp hIn; omega
    refine wp_call_rd8 hnw (by omega) hm ?_
    t_wp_unfold
    refine ⟨fun hStar => ?_, fun hNotStar => ?_⟩
    · have hC0 : rdByte bs p.toNat = 42 := by
        have := congrArg BitVec.toNat hStar; rwa [bv64_ofNat_rdByte_toNat] at this
      refine wp_call_rd8 hnw (by rw [hp1]; omega) hm ?_
      t_wp_unfold
      refine ⟨fun hSl => ?_, fun hNotSl => ?_⟩
      · have hC1 : rdByte bs (p.toNat + 1) = 47 := by
          have := congrArg BitVec.toNat hSl; rwa [bv64_ofNat_rdByte_toNat, hp1] at this
        have hRes : skipBlockCmt bs pos.toNat = p.toNat + 2 := by
          rw [← hEq]; unfold skipBlockCmt
          rw [ite_eq_left hp1Lt, ite_eq_left (by simp [hC0, hC1])]
        have hBv : p + 2 = BitVec.ofNat 64 (skipBlockCmt bs pos.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add2 p (by omega), hRes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rwa [hBv]
      · have hC1 : rdByte bs (p.toNat + 1) ≠ 47 := by
          intro hc; apply hNotSl; apply BitVec.eq_of_toNat_eq
          rw [bv64_ofNat_rdByte_toNat, hp1, hc]; rfl
        have hStep : skipBlockCmt bs (p.toNat + 1) = skipBlockCmt bs pos.toNat := by
          rw [← hEq]; conv => rhs; unfold skipBlockCmt
          rw [ite_eq_left hp1Lt, ite_eq_right (by simp [hC1])]
        exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by omega)
          ⟨rfl, by rw [hp1]; omega, by rw [hp1], by rwa [hp1]⟩
    · have hC0 : rdByte bs p.toNat ≠ 42 := by
        intro hc; apply hNotStar; apply BitVec.eq_of_toNat_eq
        rw [bv64_ofNat_rdByte_toNat, hc]; rfl
      have hStep : skipBlockCmt bs (p.toNat + 1) = skipBlockCmt bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipBlockCmt
        rw [ite_eq_left hp1Lt, ite_eq_right (by simp [hC0])]
      exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by omega)
        ⟨rfl, by rw [hp1]; omega, by rw [hp1], by rwa [hp1]⟩

private theorem vspSkipWsCmts_wp (buf len pos : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspSkipWsCmtsSpec (buf, len, pos, ()) m Q X) :
    Func.wp verilogSpanEnv vspSkipWsCmtsFn.body (buf, len, pos, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hLen2, hPosLe, hm, hQ⟩ := h
  dsimp only [Func.wp, vspSkipWsCmtsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ bs.length ∧
      rem = bs.length - xs.1.toNat ∧
      skipWsAndCmts bs xs.1.toNat = skipWsAndCmts bs pos.toNat) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ (bs.length - pos.toNat) (pos, ()) m ⟨rfl, hPosLe, rfl, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hEq⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = bs.length := by have := ule_true_iff.mp hDone; omega
    have hRes : skipWsAndCmts bs pos.toNat = p.toNat := by
      rw [← hEq]; unfold skipWsAndCmts; simp [Nat.not_lt.mpr (by omega : bs.length ≤ p.toNat)]
    have hBv : p = BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [hRes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rwa [hBv]
  · have hpLt : p.toNat < bs.length := by have := ule_false_iff.mp hMore; omega
    refine wp_call_rd8 hnw hpLt hm ?_
    t_wp_unfold
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by omega)
    have hWsStep : ∀ (_hWs : isVspWs (rdByte bs p.toNat) = true),
        J (p + 1, ()) m := fun hWs => by
      have hStep : skipWsAndCmts bs (p.toNat + 1) = skipWsAndCmts bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipWsAndCmts
        simp [hpLt, hWs]
      exact hlt (bs.length - (p.toNat + 1)) (p + 1, ()) m (by omega)
        ⟨rfl, by rw [hp1]; omega, by rw [hp1], by rwa [hp1]⟩
    have hNeByte : ∀ (k : Nat), k < 256 →
        BitVec.ofNat 64 (rdByte bs p.toNat) ≠ BitVec.ofNat 64 k → rdByte bs p.toNat ≠ k := by
      intro k hk hne heq; apply hne; apply BitVec.eq_of_toNat_eq
      rw [bv64_ofNat_rdByte_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), heq]
    have hEqByte : ∀ (k : Nat), k < 256 →
        BitVec.ofNat 64 (rdByte bs p.toNat) = BitVec.ofNat 64 k → rdByte bs p.toNat = k := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rwa [bv64_ofNat_rdByte_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    refine ⟨fun h32 => hWsStep (by simp [isVspWs, hEqByte 32 (by decide) h32]), fun hN32 =>
      ⟨fun h9 => hWsStep (by simp [isVspWs, hEqByte 9 (by decide) h9]), fun hN9 =>
      ⟨fun h10 => hWsStep (by simp [isVspWs, hEqByte 10 (by decide) h10]), fun hN10 =>
      ⟨fun h13 => hWsStep (by simp [isVspWs, hEqByte 13 (by decide) h13]), fun hN13 => ?_⟩⟩⟩⟩
    have hNotWs : isVspWs (rdByte bs p.toNat) = false := by
      have h1 := hNeByte 32 (by decide) hN32
      have h2 := hNeByte 9 (by decide) hN9
      have h3 := hNeByte 10 (by decide) hN10
      have h4 := hNeByte 13 (by decide) hN13
      simp [isVspWs, h1, h2, h3, h4]
    have hRetP : ∀ (hSkipP : skipWsAndCmts bs p.toNat = p.toNat), Q (p, ()) m := fun hSkipP => by
      have hBv : p = BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [← hEq, hSkipP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rwa [hBv]
    refine ⟨fun h47 => ?_, fun hN47 => hRetP (by
      have hne := hNeByte 47 (by decide) hN47
      unfold skipWsAndCmts; simp [hpLt, hNotWs, hne])⟩
    have hC47 : rdByte bs p.toNat = 47 := hEqByte 47 (by decide) h47
    refine ⟨fun hHasNxt => ?_, fun hNoNxt => hRetP (by
      have hGe : bs.length ≤ p.toNat + 1 := by have := ult_false_iff.mp hNoNxt; omega
      unfold skipWsAndCmts; simp [hpLt, isVspWs, hC47, Nat.not_lt.mpr hGe])⟩
    have hp1Lt : p.toNat + 1 < bs.length := by have := ult_true_iff.mp hHasNxt; omega
    refine wp_call_rd8 hnw (by rw [hp1]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hLine => ?_, fun hNotLine => ?_⟩
    · have hC1 : rdByte bs (p.toNat + 1) = 47 := by
        have := congrArg BitVec.toNat hLine; rwa [bv64_ofNat_rdByte_toNat, hp1] at this
      have hp2 : (p + 2).toNat = p.toNat + 2 := bv64_add2 p (by omega)
      refine wp_call_vsp ⟨bs, R, hLen, hnw, hLen2,
        by dsimp only [vals, Arg.val]; rw [hp2]; omega, hm, ?_⟩
      dsimp only [vals, Arg.val]; rw [hp2]
      t_wp_unfold
      have hB := skipLineCmt_bounds bs (p.toNat + 2) (by omega)
      have hNxtNat : (BitVec.ofNat 64 (skipLineCmt bs (p.toNat + 2))).toNat =
          skipLineCmt bs (p.toNat + 2) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hStep : skipWsAndCmts bs (skipLineCmt bs (p.toNat + 2)) =
          skipWsAndCmts bs pos.toNat := by
        rw [← hEq]; conv => rhs; unfold skipWsAndCmts
        simp [hpLt, isVspWs, hC47, hp1Lt, hC1, show p.toNat < skipLineCmt bs (p.toNat + 2) by omega]
      exact hlt (bs.length - skipLineCmt bs (p.toNat + 2))
        (BitVec.ofNat 64 (skipLineCmt bs (p.toNat + 2)), ()) m (by omega)
        ⟨rfl, by rw [hNxtNat]; omega, by rw [hNxtNat], by rwa [hNxtNat]⟩
    · have hC1N47 : rdByte bs (p.toNat + 1) ≠ 47 := by
        intro hc; apply hNotLine; apply BitVec.eq_of_toNat_eq
        rw [bv64_ofNat_rdByte_toNat, hp1, hc]; rfl
      refine ⟨fun hBlk => ?_, fun hNotBlk => hRetP (by
        have hC1N42 : rdByte bs (p.toNat + 1) ≠ 42 := by
          intro hc; apply hNotBlk; apply BitVec.eq_of_toNat_eq
          rw [bv64_ofNat_rdByte_toNat, hp1, hc]; rfl
        unfold skipWsAndCmts; simp [hpLt, isVspWs, hC47, hp1Lt, hC1N47, hC1N42])⟩
      have hC1 : rdByte bs (p.toNat + 1) = 42 := by
        have := congrArg BitVec.toNat hBlk; rwa [bv64_ofNat_rdByte_toNat, hp1] at this
      have hp2 : (p + 2).toNat = p.toNat + 2 := bv64_add2 p (by omega)
      refine wp_call_vsp ⟨bs, R, hLen, hnw, hLen2,
        by dsimp only [vals, Arg.val]; rw [hp2]; omega, hm, ?_⟩
      dsimp only [vals, Arg.val]; rw [hp2]
      t_wp_unfold
      have hB := skipBlockCmt_bounds bs (p.toNat + 2) (by omega)
      have hNxtNat : (BitVec.ofNat 64 (skipBlockCmt bs (p.toNat + 2))).toNat =
          skipBlockCmt bs (p.toNat + 2) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun hBad => ?_, fun hOk => ?_⟩
      · have hGt : bs.length < skipBlockCmt bs (p.toNat + 2) := by
          have := ult_true_iff.mp hBad; rw [hLen, hNxtNat] at this; exact this
        have hRes : skipWsAndCmts bs pos.toNat = bs.length + 1 := by
          rw [← hEq]; unfold skipWsAndCmts
          simp [hpLt, isVspWs, hC47, hp1Lt, hC1, Nat.not_le.mpr hGt]
        have hBv : len + 1 = BitVec.ofNat 64 (skipWsAndCmts bs pos.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add1 len (by omega), hLen, hRes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rwa [hBv]
      · have hLe : skipBlockCmt bs (p.toNat + 2) ≤ bs.length := by
          have := ult_false_iff.mp hOk; rw [hLen, hNxtNat] at this; exact this
        have hStep : skipWsAndCmts bs (skipBlockCmt bs (p.toNat + 2)) =
            skipWsAndCmts bs pos.toNat := by
          rw [← hEq]; conv => rhs; unfold skipWsAndCmts
          simp [hpLt, isVspWs, hC47, hp1Lt, hC1, hLe,
            show p.toNat < skipBlockCmt bs (p.toNat + 2) by omega]
        exact hlt (bs.length - skipBlockCmt bs (p.toNat + 2))
          (BitVec.ofNat 64 (skipBlockCmt bs (p.toNat + 2)), ()) m (by omega)
          ⟨rfl, by rw [hNxtNat]; omega, by rw [hNxtNat], by rwa [hNxtNat]⟩

private theorem vspPass1_wp (nlBuf nlLen witBuf nSpans : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspPass1Spec (nlBuf, nlLen, witBuf, nSpans, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass1Fn.body (nlBuf, nlLen, witBuf, nSpans, ()) m Q X := by
  obtain ⟨nlBs, witBs, R, hLen, hnwNl, hLen2, hnwWit, hSpLen, hm, hQ⟩ := h
  have hmNl : (Eq (nlBs.At nlBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmWit : (Eq (witBs.At witBuf) ⋆ (Eq (nlBs.At nlBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, vspPass1Fn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nSpans.toNat ∧
      xs.2.1.toNat ≤ nlBs.length ∧ rem = nSpans.toNat - xs.1.toNat ∧
      (checkVspSpansFrom nlBs witBs nSpans.toNat xs.1.toNat xs.2.1.toNat = nlBs.length →
        checkVspPass1 nlBs witBs nSpans.toNat = true)) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nSpans.toNat (0#64, 0#64, ()) m
        ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun heq => by
          unfold checkVspPass1; exact beq_iff_eq.mpr heq⟩)
  intro J rem ⟨idx, pos, ⟨⟩⟩ m' hlt ⟨hm', hIdxLe, hPosLe, hrem, hImp⟩
  subst m'; dsimp only [Blocks.get_here] at *
  refine wp_call_vsp ⟨nlBs, Eq (witBs.At witBuf) ⋆ R, hLen, hnwNl, hLen2, hPosLe, hmNl, ?_⟩
  t_wp_unfold
  have hP1LeS := skipWsAndCmts_le_succ nlBs pos.toNat hPosLe
  have hP1Nat : (BitVec.ofNat 64 (skipWsAndCmts nlBs pos.toNat)).toNat =
      skipWsAndCmts nlBs pos.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hDone => hQ _ fun hrc => ?_, fun hMore => ?_⟩
  · have hIdxEq : idx.toNat = nSpans.toNat := by have := ule_true_iff.mp hDone; omega
    have hEqEnd := congrArg BitVec.toNat (sel_ne0 hrc)
    rw [hP1Nat, hLen] at hEqEnd
    apply hImp; unfold checkVspSpansFrom; rw [ite_eq_right (by omega)]; exact hEqEnd
  · have hIdxLt : idx.toNat < nSpans.toNat := ule_false_iff.mp hMore
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOkP => ?_⟩
    have hP1Le : skipWsAndCmts nlBs pos.toNat ≤ nlBs.length := by
      have := ult_false_iff.mp hOkP; rw [hLen, hP1Nat] at this; exact this
    have hI3 : (idx * 3).toNat = 3 * idx.toNat :=
      bv64_mul3 idx (by unfold offVspSpan at hSpLen; omega)
    have hW0 : (idx * 3 + 10).toNat = offVspSpan + 3 * idx.toNat := by
      rw [bv64_add10 _ (by rw [hI3]; unfold offVspSpan at hSpLen; omega), hI3]
      unfold offVspSpan; omega
    have hW1 : (idx * 3 + 10 + 1).toNat = offVspSpan + 3 * idx.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; unfold offVspSpan at hSpLen ⊢; omega), hW0]
    have hW2 : (idx * 3 + 10 + 2).toNat = offVspSpan + 3 * idx.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hW0]; unfold offVspSpan at hSpLen ⊢; omega), hW0]
    refine wp_call_rd32 hnwWit (by rw [hW0]; unfold offVspSpan at hSpLen ⊢; omega) hmWit ?_
    refine wp_call_rd32 hnwWit (by rw [hW1]; unfold offVspSpan at hSpLen ⊢; omega) hmWit ?_
    refine wp_call_rd32 hnwWit (by rw [hW2]; unfold offVspSpan at hSpLen ⊢; omega) hmWit ?_
    t_wp_unfold
    refine ⟨fun hEqSt => ⟨fun hLtSE => ⟨fun hLeLen => ⟨fun hLeKind => ?_,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hStEq : skipWsAndCmts nlBs pos.toNat = rdWord witBs (offVspSpan + 3 * idx.toNat) := by
      have := congrArg BitVec.toNat hEqSt
      rwa [hP1Nat, bv64_ofNat_rdWord_toNat, hW0] at this
    have hStLt : rdWord witBs (offVspSpan + 3 * idx.toNat) <
        rdWord witBs (offVspSpan + 3 * idx.toNat + 1) := by
      have := ult_true_iff.mp hLtSE
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hW0, hW1] at this
    have hEndLe : rdWord witBs (offVspSpan + 3 * idx.toNat + 1) ≤ nlBs.length := by
      have := ule_true_iff.mp hLeLen
      rwa [bv64_ofNat_rdWord_toNat, hW1, hLen] at this
    have hKindLe : rdWord witBs (offVspSpan + 3 * idx.toNat + 2) ≤ 4 := by
      have := ule_true_iff.mp hLeKind
      rwa [bv64_ofNat_rdWord_toNat, hW2] at this
    have hIdx1 : (idx + 1).toNat = idx.toNat + 1 := bv64_add1 idx (by omega)
    have hEndNat : (BitVec.ofNat 64 (rdWord witBs (idx * 3 + 10 + 1).toNat)).toNat =
        rdWord witBs (offVspSpan + 3 * idx.toNat + 1) := by
      rw [bv64_ofNat_rdWord_toNat, hW1]
    exact hlt (nSpans.toNat - (idx.toNat + 1))
      (idx + 1, BitVec.ofNat 64 (rdWord witBs (idx * 3 + 10 + 1).toNat), ()) m (by omega)
      ⟨rfl, by rw [hIdx1]; omega, by rw [hEndNat]; omega, by rw [hIdx1], fun hNext => by
        apply hImp; unfold checkVspSpansFrom
        rw [ite_eq_left hIdxLt, ite_eq_right (by omega)]
        rw [ite_eq_left (by simp [hStEq, hStLt, hEndLe, hKindLe])]
        rwa [hIdx1, hEndNat] at hNext⟩

private theorem vspPass2Insts_wp (witBuf nSpans oInst nInsts : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : vspPass2InstsSpec (witBuf, nSpans, oInst, nInsts, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass2InstsFn.body (witBuf, nSpans, oInst, nInsts, ()) m Q X := by
  obtain ⟨witBs, R, hnwWit, hSpLen, hInstLen, hm, hQ⟩ := h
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
      t_wp_unfold
      exact hJ nInsts.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨i, ⟨⟩⟩ m' hlt ⟨hm', hiLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hiEq : i.toNat = nInsts.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hiEq] at hPref; exact hPref
  · have hiLt : i.toNat < nInsts.toNat := ule_false_iff.mp hMore
    have hI4 : (i <<< (2 : Nat)).toNat = 4 * i.toNat := bv64_shl2 i (by omega)
    have hW0 : (oInst + (i <<< (2 : Nat))).toNat = oInst.toNat + 4 * i.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hI4]; omega), hI4]
    have hW1 : (oInst + (i <<< (2 : Nat)) + 1).toNat = oInst.toNat + 4 * i.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; omega), hW0]
    have hW2 : (oInst + (i <<< (2 : Nat)) + 2).toNat = oInst.toNat + 4 * i.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hW0]; omega), hW0]
    have hW3 : (oInst + (i <<< (2 : Nat)) + 3).toNat = oInst.toNat + 4 * i.toNat + 3 := by
      rw [bv64_add3 _ (by rw [hW0]; omega), hW0]
    refine wp_call_rd32 hnwWit (by rw [hW0]; omega) hm ?_
    refine wp_call_rd32 hnwWit (by rw [hW1]; omega) hm ?_
    refine wp_call_rd32 hnwWit (by rw [hW2]; omega) hm ?_
    refine wp_call_rd32 hnwWit (by rw [hW3]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hSpIn => ?_⟩
    have hSpLt : rdWord witBs (oInst.toNat + 4 * i.toNat) < nSpans.toNat := by
      have := ule_false_iff.mp hSpIn; rwa [bv64_ofNat_rdWord_toNat, hW0] at this
    have hSpBvNat : (BitVec.ofNat 64 (rdWord witBs (oInst + (i <<< (2 : Nat))).toNat)).toNat =
        rdWord witBs (oInst.toNat + 4 * i.toNat) := by
      rw [bv64_ofNat_rdWord_toNat, hW0]
    have hSp3 : (BitVec.ofNat 64 (rdWord witBs (oInst + (i <<< (2 : Nat))).toNat) * 3).toNat =
        3 * rdWord witBs (oInst.toNat + 4 * i.toNat) := by
      rw [bv64_mul3 _ (by rw [hSpBvNat]; unfold offVspSpan at hSpLen; omega), hSpBvNat]
    have hSw0 : (BitVec.ofNat 64 (rdWord witBs (oInst + (i <<< (2 : Nat))).toNat) * 3 + 10).toNat =
        offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat) := by
      rw [bv64_add10 _ (by rw [hSp3]; unfold offVspSpan at hSpLen; omega), hSp3]
      unfold offVspSpan; omega
    have hSw1 :
        (BitVec.ofNat 64 (rdWord witBs (oInst + (i <<< (2 : Nat))).toNat) * 3 + 10 + 1).toNat =
        offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat) + 1 := by
      rw [bv64_add1 _ (by rw [hSw0]; unfold offVspSpan at hSpLen ⊢; omega), hSw0]
    refine wp_call_rd32 hnwWit (by rw [hSw0]; unfold offVspSpan at hSpLen ⊢; omega) hm ?_
    refine wp_call_rd32 hnwWit (by rw [hSw1]; unfold offVspSpan at hSpLen ⊢; omega) hm ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hLenNz =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOffGe =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hEndLe => ?_⟩⟩⟩
    have hNmLenGe1 : rdWord witBs (oInst.toNat + 4 * i.toNat + 2) ≥ 1 := by
      have hne : rdWord witBs (oInst.toNat + 4 * i.toNat + 2) ≠ 0 := by
        intro hz; apply hLenNz; apply BitVec.eq_of_toNat_eq
        rw [bv64_ofNat_rdWord_toNat, hW2, hz]; rfl
      omega
    have hOffOk : rdWord witBs (offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat)) ≤
        rdWord witBs (oInst.toNat + 4 * i.toNat + 1) := by
      have := ult_false_iff.mp hOffGe
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hW1, hSw0] at this
    have hNmEndNat : (BitVec.ofNat 64 (rdWord witBs (oInst + (i <<< (2 : Nat)) + 1).toNat) +
        BitVec.ofNat 64 (rdWord witBs (oInst + (i <<< (2 : Nat)) + 2).toNat)).toNat =
        rdWord witBs (oInst.toNat + 4 * i.toNat + 1) +
        rdWord witBs (oInst.toNat + 4 * i.toNat + 2) := by
      have h1 := rdWord_lt_pow32 witBs (oInst + (i <<< (2 : Nat)) + 1).toNat
      have h2 := rdWord_lt_pow32 witBs (oInst + (i <<< (2 : Nat)) + 2).toNat
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat]; omega),
          bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hW1, hW2]
    have hEndOk : rdWord witBs (oInst.toNat + 4 * i.toNat + 1) +
        rdWord witBs (oInst.toNat + 4 * i.toNat + 2) ≤
        rdWord witBs (offVspSpan + 3 * rdWord witBs (oInst.toNat + 4 * i.toNat) + 1) := by
      have := ult_false_iff.mp hEndLe
      rwa [bv64_ofNat_rdWord_toNat, hSw1, hNmEndNat] at this
    have hCont : (rdWord witBs (oInst.toNat + 4 * i.toNat + 3) == vspRootParent ||
        decide (rdWord witBs (oInst.toNat + 4 * i.toNat + 3) < i.toNat)) = true →
        J (i + 1, ()) m := fun hPar => by
      have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1 i (by omega)
      have hPi : P i.toNat = true := by
        simp only [P, Nat.not_le.mpr hSpLt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hNmLenGe1, hOffOk⟩, hEndOk⟩, hPar⟩
      exact hlt (nInsts.toNat - (i.toNat + 1)) (i + 1, ()) m (by omega)
        ⟨rfl, by rw [hi1]; omega, by rw [hi1], by rw [hi1]; exact allRange_succ_of hPref hPi⟩
    refine ⟨fun hRoot => hCont (by
        have hr := congrArg BitVec.toNat hRoot
        rw [bv64_ofNat_rdWord_toNat, hW3] at hr
        simp [vspRootParent, hr]),
      fun _ => ⟨fun hParLt => hCont (by
        have hp := ult_true_iff.mp hParLt
        rw [bv64_ofNat_rdWord_toNat, hW3] at hp
        simp [hp]),
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩

private theorem vspPass2Ports_wp (elagBuf witBuf oPort oElagNet : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : vspPass2PortsSpec (elagBuf, witBuf, oPort, oElagNet, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass2PortsFn.body (elagBuf, witBuf, oPort, oElagNet, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hE32, hW40, hENet, hWPort, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, vspPass2PortsFn]
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  let nInsts := rdWord witBs 3
  let nPorts := rdWord witBs 4
  let numNets := rdWord elagBs 2
  let P := fun p =>
    decide (rdWord witBs (oPort.toNat + 3 * p) < nInsts) &&
    decide (rdWord witBs (oPort.toNat + 3 * p + 1) < numNets) &&
    decide (rdWord witBs (oPort.toNat + 3 * p + 2) < numNets) &&
    (rdWord elagBs (oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p + 1)) ==
     rdWord elagBs (oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p + 2)))
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPorts ∧
      rem = nPorts - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nPorts (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  have hNI : (BitVec.ofNat 64 nInsts).toNat = nInsts := bv64_ofNat_rdWord_toNat witBs 3
  have hNP : (BitVec.ofNat 64 nPorts).toNat = nPorts := bv64_ofNat_rdWord_toNat witBs 4
  have hNN : (BitVec.ofNat 64 numNets).toNat = numNets := bv64_ofNat_rdWord_toNat elagBs 2
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = nPorts := by have := ule_true_iff.mp hDone; rw [hNP] at this; omega
    rw [hpEq] at hPref; exact hPref
  · have hpLt : p.toNat < nPorts := by have := ule_false_iff.mp hMore; rw [hNP] at this; exact this
    have hP3 : (p * 3).toNat = 3 * p.toNat := bv64_mul3 p (by omega)
    have hW0 : (oPort + p * 3).toNat = oPort.toNat + 3 * p.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hP3]; omega), hP3]
    have hW1 : (oPort + p * 3 + 1).toNat = oPort.toNat + 3 * p.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; omega), hW0]
    have hW2 : (oPort + p * 3 + 2).toNat = oPort.toNat + 3 * p.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hW0]; omega), hW0]
    refine wp_call_rd32 hnwW (by rw [hW0]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW1]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW2]; omega) hmW ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hCLtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPLtB => ?_⟩⟩⟩
    have hILt : rdWord witBs (oPort.toNat + 3 * p.toNat) < nInsts := by
      have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hW0, hNI] at this
    have hCLt : rdWord witBs (oPort.toNat + 3 * p.toNat + 1) < numNets := by
      have := ule_false_iff.mp hCLtB; rwa [bv64_ofNat_rdWord_toNat, hW1, hNN] at this
    have hPLt : rdWord witBs (oPort.toNat + 3 * p.toNat + 2) < numNets := by
      have := ule_false_iff.mp hPLtB; rwa [bv64_ofNat_rdWord_toNat, hW2, hNN] at this
    have hCi : (oElagNet + BitVec.ofNat 64 (rdWord witBs (oPort + p * 3 + 1).toNat)).toNat =
        oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p.toNat + 1) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW1]; omega),
          bv64_ofNat_rdWord_toNat, hW1]
    have hPi : (oElagNet + BitVec.ofNat 64 (rdWord witBs (oPort + p * 3 + 2).toNat)).toNat =
        oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p.toNat + 2) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
          bv64_ofNat_rdWord_toNat, hW2]
    refine wp_call_rd32 hnwE (by rw [hCi]; omega) hmE ?_
    refine wp_call_rd32 hnwE (by rw [hPi]; omega) hmE ?_
    t_wp_unfold
    refine ⟨fun hEqL => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hLitEq : rdWord elagBs (oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p.toNat + 1)) =
        rdWord elagBs (oElagNet.toNat + rdWord witBs (oPort.toNat + 3 * p.toNat + 2)) := by
      have := congrArg BitVec.toNat hEqL
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hCi, hPi] at this
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by omega)
    have hPp : P p.toNat = true := by
      simp [P, hILt, hCLt, hPLt, hLitEq]
    exact hlt (nPorts - (p.toNat + 1)) (p + 1, ()) m (by omega)
      ⟨rfl, by rw [hp1]; omega, by rw [hp1], by rw [hp1]; exact allRange_succ_of hPref hPp⟩

private theorem vspPass3Cells_wp (elagBuf witBuf oElagPi oElagFlop oElagPo oCell : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass3CellsSpec (elagBuf, witBuf, oElagPi, oElagFlop, oElagPo, oCell, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass3CellsFn.body
      (elagBuf, witBuf, oElagPi, oElagFlop, oElagPo, oCell, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hE32, hW40, hEPi, hEFl, hEOp, hWCell, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, vspPass3CellsFn]
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  t_wp_unfold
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
    rw [bv64_shl1 _ (by rw [hNPo]; omega), hNPo]
  have hOOp : (oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))).toNat = oOpNat := by
    rw [bv64_add_toNat _ _ (by rw [hPo2]; omega), hPo2]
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
    (fun J hJ => by
      t_wp_unfold
      exact hJ nCells (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨c, ⟨⟩⟩ m' hlt ⟨hm', hcLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hcEq : c.toNat = nCells := by have := ule_true_iff.mp hDone; rw [hNC] at this; omega
    rw [hcEq] at hPref; exact hPref
  · have hcLt : c.toNat < nCells := by have := ule_false_iff.mp hMore; rw [hNC] at this; exact this
    have hC6 : (c * 6).toNat = 6 * c.toNat := bv64_mul6 c (by omega)
    have hW0 : (oCell + c * 6).toNat = oCell.toNat + 6 * c.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hC6]; omega), hC6]
    have hW1 : (oCell + c * 6 + 1).toNat = oCell.toNat + 6 * c.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; omega), hW0]
    have hW2 : (oCell + c * 6 + 2).toNat = oCell.toNat + 6 * c.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hW0]; omega), hW0]
    have hW3 : (oCell + c * 6 + 3).toNat = oCell.toNat + 6 * c.toNat + 3 := by
      rw [bv64_add3 _ (by rw [hW0]; omega), hW0]
    have hW4 : (oCell + c * 6 + 4).toNat = oCell.toNat + 6 * c.toNat + 4 := by
      rw [bv64_add4 _ (by rw [hW0]; omega), hW0]
    have hW5 : (oCell + c * 6 + 5).toNat = oCell.toNat + 6 * c.toNat + 5 := by
      rw [bv64_add5 _ (by rw [hW0]; omega), hW0]
    refine wp_call_rd32 hnwW (by rw [hW0]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW1]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW2]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW3]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW4]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW5]; omega) hmW ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOLtB => ?_⟩⟩
    have hILt : rdWord witBs (oCell.toNat + 6 * c.toNat) < nInsts := by
      have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hW0, hNI] at this
    have hOLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 5) < numNets := by
      have := ule_false_iff.mp hOLtB; rwa [bv64_ofNat_rdWord_toNat, hW5, hNN] at this
    have hc1 : (c + 1).toNat = c.toNat + 1 := bv64_add1 c (by omega)
    have hCont : P c.toNat = true → J (c + 1, ()) m := fun hPc =>
      hlt (nCells - (c.toNat + 1)) (c + 1, ()) m (by omega)
        ⟨rfl, by rw [hc1]; omega, by rw [hc1], by rw [hc1]; exact allRange_succ_of hPref hPc⟩
    have hInF : (decide (rdWord witBs (oCell.toNat + 6 * c.toNat) ≥ nInsts) ||
        decide (rdWord witBs (oCell.toNat + 6 * c.toNat + 5) ≥ numNets)) = false := by
      simp [Nat.not_le.mpr hILt, Nat.not_le.mpr hOLt]
    have hKindEq : ∀ k, k < 16 →
        BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 1).toNat) = BitVec.ofNat 64 k →
        rdWord witBs (oCell.toNat + 6 * c.toNat + 1) = k := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rwa [bv64_ofNat_rdWord_toNat, hW1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    -- Dispatch on cellKind ∈ {0, 1, 2, 3, 4}
    refine ⟨fun hK0 => ?_, fun _ => ?_⟩
    · have hk0 := hKindEq 0 (by decide) hK0
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hAIn =>
        ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBLe => ?_⟩⟩⟩
      have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nOp := by
        have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hW2, hNOp] at this
      have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < numNets := by
        have := ule_false_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hW3, hNN] at this
      have hB1 : rdWord witBs (oCell.toNat + 6 * c.toNat + 4) ≤ 1 := by
        have := ult_false_iff.mp hBLe; rwa [bv64_ofNat_rdWord_toNat, hW4] at this
      have hE4 : (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat)).toNat =
          4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
            bv64_ofNat_rdWord_toNat, hW2]
      have hOw0 : ((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hOOp, hE4]; omega), hOOp, hE4]
      have hOw1 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))) + 1).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 1 := by
        rw [bv64_add1 _ (by rw [hOw0]; omega), hOw0]
      have hOw2 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))) + 2).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 2 := by
        rw [bv64_add2 _ (by rw [hOw0]; omega), hOw0]
      have hOw3 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
          (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))) + 3).toNat =
          oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 3 := by
        rw [bv64_add3 _ (by rw [hOw0]; omega), hOw0]
      refine wp_call_rd32 hnwE (by rw [hOw0]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hOw1]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hOw2]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hOw3]; omega) hmE ?_
      t_wp_unfold
      refine ⟨fun hmO => ⟨fun hmT => ⟨fun hmA => ⟨fun hmB => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hO := congrArg BitVec.toNat hmO
      have hT := congrArg BitVec.toNat hmT
      have hA := congrArg BitVec.toNat hmA
      have hB := congrArg BitVec.toNat hmB
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw0, hW5] at hO
      rw [bv64_ofNat_rdWord_toNat, hOw1] at hT
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw2, hW3] at hA
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw3, hW4] at hB
      exact hCont (by simp [P, hILt, hOLt, hk0, hIdxLt, hALt, hB1, hO, hT, hA, hB])
    · refine ⟨fun hK1 => ?_, fun _ => ?_⟩
      · have hk1 := hKindEq 1 (by decide) hK1
        refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn => ?_⟩
        have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nOp := by
          have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hW2, hNOp] at this
        have hE4 : (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat)).toNat =
            4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
          rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
              bv64_ofNat_rdWord_toNat, hW2]
        have hOw0 : ((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
            (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))).toNat =
            oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
          rw [bv64_add_toNat _ _ (by rw [hOOp, hE4]; omega), hOOp, hE4]
        have hOw2 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
            (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))) + 2).toNat =
            oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 2 := by
          rw [bv64_add2 _ (by rw [hOw0]; omega), hOw0]
        have hOw3 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
            (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))) + 3).toNat =
            oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 3 := by
          rw [bv64_add3 _ (by rw [hOw0]; omega), hOw0]
        refine wp_call_rd32 hnwE (by rw [hOw0]; omega) hmE ?_
        refine wp_call_rd32 hnwE (by rw [hOw2]; omega) hmE ?_
        refine wp_call_rd32 hnwE (by rw [hOw3]; omega) hmE ?_
        t_wp_unfold
        refine ⟨fun hmO => ⟨fun hmA => ⟨fun hmB => ?_,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have hO := congrArg BitVec.toNat hmO
        have hA := congrArg BitVec.toNat hmA
        have hB := congrArg BitVec.toNat hmB
        rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw0, hW5] at hO
        rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw2, hW3] at hA
        rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw3, hW4] at hB
        exact hCont (by simp [P, hILt, hOLt, hk1, hIdxLt, hO, hA, hB])
      · refine ⟨fun hK2 => ?_, fun _ => ?_⟩
        · have hk2 := hKindEq 2 (by decide) hK2
          refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hFlIn =>
            ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hAIn =>
            ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBIn => ?_⟩⟩⟩
          have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nFlop := by
            have := ule_false_iff.mp hFlIn; rwa [bv64_ofNat_rdWord_toNat, hW2, hNFl] at this
          have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < numNets := by
            have := ule_false_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hW3, hNN] at this
          have hBLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 4) < numNets := by
            have := ule_false_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hW4, hNN] at this
          have hF3 : (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) * 3).toNat =
              3 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
            rw [bv64_mul3 _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
                bv64_ofNat_rdWord_toNat, hW2]
          have hFw0 : (oElagFlop +
              BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) * 3).toNat =
              oElagFlop.toNat + 3 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
            rw [bv64_add_toNat _ _ (by rw [hF3]; omega), hF3]
          have hFw1 : (oElagFlop +
              BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) * 3 + 1).toNat =
              oElagFlop.toNat + 3 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 1 := by
            rw [bv64_add1 _ (by rw [hFw0]; omega), hFw0]
          refine wp_call_rd32 hnwE (by rw [hFw0]; omega) hmE ?_
          refine wp_call_rd32 hnwE (by rw [hFw1]; omega) hmE ?_
          t_wp_unfold
          refine ⟨fun hmQ => ⟨fun hmN => ?_,
              fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
              fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
          have hQEq := congrArg BitVec.toNat hmQ
          have hNEq := congrArg BitVec.toNat hmN
          rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hFw0, hW5] at hQEq
          rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hFw1, hW3] at hNEq
          exact hCont (by simp [P, hILt, hOLt, hk2, hIdxLt, hALt, hBLt, hQEq, hNEq])
        · refine ⟨fun hK3 => ?_, fun _ => ?_⟩
          · have hk3 := hKindEq 3 (by decide) hK3
            refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn =>
              ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hAIn =>
              ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBIn => ?_⟩⟩⟩
            have hIdxLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) < nOp := by
              have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hW2, hNOp] at this
            have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < numNets := by
              have := ule_false_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hW3, hNN] at this
            have hBLt : rdWord witBs (oCell.toNat + 6 * c.toNat + 4) < numNets := by
              have := ule_false_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hW4, hNN] at this
            have hE4 :
                (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat)).toNat =
                4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
              rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
                  bv64_ofNat_rdWord_toNat, hW2]
            have hOw0 : ((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
                (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat))).toNat =
                oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) := by
              rw [bv64_add_toNat _ _ (by rw [hOOp, hE4]; omega), hOOp, hE4]
            have hOw1 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
                (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat)))
                + 1).toNat = oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 1 := by
              rw [bv64_add1 _ (by rw [hOw0]; omega), hOw0]
            have hOw2 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
                (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat)))
                + 2).toNat = oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 2 := by
              rw [bv64_add2 _ (by rw [hOw0]; omega), hOw0]
            have hOw3 : (((oElagPo + (BitVec.ofNat 64 nPo <<< (1 : Nat))) +
                (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 2).toNat) <<< (2 : Nat)))
                + 3).toNat = oOpNat + 4 * rdWord witBs (oCell.toNat + 6 * c.toNat + 2) + 3 := by
              rw [bv64_add3 _ (by rw [hOw0]; omega), hOw0]
            refine wp_call_rd32 hnwE (by rw [hOw0]; omega) hmE ?_
            refine wp_call_rd32 hnwE (by rw [hOw1]; omega) hmE ?_
            refine wp_call_rd32 hnwE (by rw [hOw2]; omega) hmE ?_
            refine wp_call_rd32 hnwE (by rw [hOw3]; omega) hmE ?_
            t_wp_unfold
            refine ⟨fun hmO => ⟨fun hmT => ⟨fun hmA => ⟨fun hmB => ?_,
                fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
                fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
                fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
                fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
            have hO := congrArg BitVec.toNat hmO
            have hT := congrArg BitVec.toNat hmT
            have hA := congrArg BitVec.toNat hmA
            have hB := congrArg BitVec.toNat hmB
            rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw0, hW5] at hO
            rw [bv64_ofNat_rdWord_toNat, hOw1] at hT
            rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw2, hW3] at hA
            rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw3, hW4] at hB
            exact hCont (by simp [P, hILt, hOLt, hk3, hIdxLt, hALt, hBLt, hO, hT, hA, hB])
          · refine ⟨fun hK4 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
            have hk4 := hKindEq 4 (by decide) hK4
            refine ⟨fun hE0 => ?_, fun _ => ⟨fun hE1 => ?_,
                fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩
            · have he0 : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) = 0 := by
                have := congrArg BitVec.toNat hE0; rwa [bv64_ofNat_rdWord_toNat, hW2] at this
              refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPiIn => ?_⟩
              have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < nPi := by
                have := ule_false_iff.mp hPiIn; rwa [bv64_ofNat_rdWord_toNat, hW3, hNPi] at this
              have hPiW : (oElagPi +
                  BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 3).toNat)).toNat =
                  oElagPi.toNat + rdWord witBs (oCell.toNat + 6 * c.toNat + 3) := by
                rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW3]; omega),
                    bv64_ofNat_rdWord_toNat, hW3]
              refine wp_call_rd32 hnwE (by rw [hPiW]; omega) hmE ?_
              t_wp_unfold
              refine ⟨fun hmPi => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
              have hPiEq := congrArg BitVec.toNat hmPi
              rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hPiW, hW5] at hPiEq
              exact hCont (by simp [P, hILt, hOLt, hk4, he0, hALt, hPiEq])
            · have he1 : rdWord witBs (oCell.toNat + 6 * c.toNat + 2) = 1 := by
                have := congrArg BitVec.toNat hE1; rwa [bv64_ofNat_rdWord_toNat, hW2] at this
              refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPoIn => ?_⟩
              have hALt : rdWord witBs (oCell.toNat + 6 * c.toNat + 3) < nPo := by
                have := ule_false_iff.mp hPoIn; rwa [bv64_ofNat_rdWord_toNat, hW3, hNPo] at this
              have hA2 :
                  (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 3).toNat) <<< (1 : Nat)).toNat =
                  2 * rdWord witBs (oCell.toNat + 6 * c.toNat + 3) := by
                rw [bv64_shl1 _ (by rw [bv64_ofNat_rdWord_toNat, hW3]; omega),
                    bv64_ofNat_rdWord_toNat, hW3]
              have hPoW : (oElagPo +
                  (BitVec.ofNat 64 (rdWord witBs (oCell + c * 6 + 3).toNat) <<< (1 : Nat))).toNat =
                  oElagPo.toNat + 2 * rdWord witBs (oCell.toNat + 6 * c.toNat + 3) := by
                rw [bv64_add_toNat _ _ (by rw [hA2]; omega), hA2]
              refine wp_call_rd32 hnwE (by rw [hPoW]; omega) hmE ?_
              t_wp_unfold
              refine ⟨fun hmPo => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
              have hPoEq := congrArg BitVec.toNat hmPo
              rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hPoW, hW5] at hPoEq
              exact hCont (by simp [P, hILt, hOLt, hk4, he1, hALt, hPoEq])

private theorem vspPass4Clk_wp (elagBuf witBuf oElagNet oElagOp oClk : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4ClkSpec (elagBuf, witBuf, oElagNet, oElagOp, oClk, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4ClkFn.body
      (elagBuf, witBuf, oElagNet, oElagOp, oClk, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hE32, hW40, hENet, hEOp, hWClk, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, vspPass4ClkFn]
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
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
    (fun J hJ => by
      t_wp_unfold
      exact hJ nClk (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nClk := by have := ule_true_iff.mp hDone; rw [hNK] at this; omega
    rw [hkEq] at hPref; exact hPref
  · have hkLt : k.toNat < nClk := by have := ule_false_iff.mp hMore; rw [hNK] at this; exact this
    have hK4 : (k <<< (2 : Nat)).toNat = 4 * k.toNat := bv64_shl2 k (by omega)
    have hW0 : (oClk + (k <<< (2 : Nat))).toNat = oClk.toNat + 4 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK4]; omega), hK4]
    have hW1 : (oClk + (k <<< (2 : Nat)) + 1).toNat = oClk.toNat + 4 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; omega), hW0]
    have hW2 : (oClk + (k <<< (2 : Nat)) + 2).toNat = oClk.toNat + 4 * k.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hW0]; omega), hW0]
    have hW3 : (oClk + (k <<< (2 : Nat)) + 3).toNat = oClk.toNat + 4 * k.toNat + 3 := by
      rw [bv64_add3 _ (by rw [hW0]; omega), hW0]
    refine wp_call_rd32 hnwW (by rw [hW0]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW1]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW2]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hW3]; omega) hmW ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hSLtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hDLtB => ?_⟩⟩
    have hSLt : rdWord witBs (oClk.toNat + 4 * k.toNat + 2) < numNets := by
      have := ule_false_iff.mp hSLtB; rwa [bv64_ofNat_rdWord_toNat, hW2, hNN] at this
    have hDLt : rdWord witBs (oClk.toNat + 4 * k.toNat + 3) < numNets := by
      have := ule_false_iff.mp hDLtB; rwa [bv64_ofNat_rdWord_toNat, hW3, hNN] at this
    have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 k (by omega)
    have hCont : P k.toNat = true → J (k + 1, ()) m := fun hPk =>
      hlt (nClk - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by rw [hk1]; omega, by rw [hk1], by rw [hk1]; exact allRange_succ_of hPref hPk⟩
    have hInF : (decide (rdWord witBs (oClk.toNat + 4 * k.toNat + 2) ≥ numNets) ||
        decide (rdWord witBs (oClk.toNat + 4 * k.toNat + 3) ≥ numNets)) = false := by
      simp [Nat.not_le.mpr hSLt, Nat.not_le.mpr hDLt]
    have hDi :
        (oElagNet + BitVec.ofNat 64 (rdWord witBs (oClk + (k <<< (2 : Nat)) + 3).toNat)).toNat =
        oElagNet.toNat + rdWord witBs (oClk.toNat + 4 * k.toNat + 3) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW3]; omega),
          bv64_ofNat_rdWord_toNat, hW3]
    have hSi :
        (oElagNet + BitVec.ofNat 64 (rdWord witBs (oClk + (k <<< (2 : Nat)) + 2).toNat)).toNat =
        oElagNet.toNat + rdWord witBs (oClk.toNat + 4 * k.toNat + 2) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
          bv64_ofNat_rdWord_toNat, hW2]
    refine ⟨fun hK0 => ?_, fun _ => ⟨fun hK1 => ?_, fun _ => ⟨fun hK2 => ?_,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩⟩
    · have hk0 : rdWord witBs (oClk.toNat + 4 * k.toNat + 1) = 0 := by
        have := congrArg BitVec.toNat hK0; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB => ?_⟩
      have hILt : rdWord witBs (oClk.toNat + 4 * k.toNat) < nInsts := by
        have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hW0, hNI] at this
      refine wp_call_rd32 hnwE (by rw [hDi]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hSi]; omega) hmE ?_
      t_wp_unfold
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hLEq := congrArg BitVec.toNat hEq
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hDi, hSi] at hLEq
      exact hCont (by simp [P, hSLt, hDLt, hk0, hILt, hLEq])
    · have hk1e : rdWord witBs (oClk.toNat + 4 * k.toNat + 1) = 1 := by
        have := congrArg BitVec.toNat hK1; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hILtB => ?_⟩
      have hILt : rdWord witBs (oClk.toNat + 4 * k.toNat) < nInsts := by
        have := ule_false_iff.mp hILtB; rwa [bv64_ofNat_rdWord_toNat, hW0, hNI] at this
      refine wp_call_rd32 hnwE (by rw [hDi]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hSi]; omega) hmE ?_
      t_wp_unfold
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hLEq := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_xor, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hDi, hSi] at hLEq
      exact hCont (by simp [P, hSLt, hDLt, hk1e, hILt, hLEq])
    · have hk2e : rdWord witBs (oClk.toNat + 4 * k.toNat + 1) = 2 := by
        have := congrArg BitVec.toNat hK2; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
      refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOpIn => ?_⟩
      have hOpLt : rdWord witBs (oClk.toNat + 4 * k.toNat) < nOp := by
        have := ule_false_iff.mp hOpIn; rwa [bv64_ofNat_rdWord_toNat, hW0, hNOp] at this
      have hO4 :
          (BitVec.ofNat 64 (rdWord witBs (oClk + (k <<< (2 : Nat))).toNat) <<< (2 : Nat)).toNat =
          4 * rdWord witBs (oClk.toNat + 4 * k.toNat) := by
        rw [bv64_shl2 _ (by rw [bv64_ofNat_rdWord_toNat, hW0]; omega),
            bv64_ofNat_rdWord_toNat, hW0]
      have hOw0 : (oElagOp +
          (BitVec.ofNat 64 (rdWord witBs (oClk + (k <<< (2 : Nat))).toNat) <<< (2 : Nat))).toNat =
          oElagOp.toNat + 4 * rdWord witBs (oClk.toNat + 4 * k.toNat) := by
        rw [bv64_add_toNat _ _ (by rw [hO4]; omega), hO4]
      have hOw1 : (oElagOp +
          (BitVec.ofNat 64 (rdWord witBs (oClk + (k <<< (2 : Nat))).toNat) <<< (2 : Nat))
          + 1).toNat = oElagOp.toNat + 4 * rdWord witBs (oClk.toNat + 4 * k.toNat) + 1 := by
        rw [bv64_add1 _ (by rw [hOw0]; omega), hOw0]
      have hOw2 : (oElagOp +
          (BitVec.ofNat 64 (rdWord witBs (oClk + (k <<< (2 : Nat))).toNat) <<< (2 : Nat))
          + 2).toNat = oElagOp.toNat + 4 * rdWord witBs (oClk.toNat + 4 * k.toNat) + 2 := by
        rw [bv64_add2 _ (by rw [hOw0]; omega), hOw0]
      refine wp_call_rd32 hnwE (by rw [hOw0]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hOw1]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hOw2]; omega) hmE ?_
      t_wp_unfold
      refine ⟨fun hmO => ⟨fun hmT => ⟨fun hmA => ?_,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
          fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hO := congrArg BitVec.toNat hmO
      have hT := congrArg BitVec.toNat hmT
      have hA := congrArg BitVec.toNat hmA
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw0, hW3] at hO
      rw [bv64_ofNat_rdWord_toNat, hOw1] at hT
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOw2, hW2] at hA
      exact hCont (by simp [P, hSLt, hDLt, hk2e, hOpLt, hO, hT, hA])

private theorem vspPass4DeadFlags_wp (witBuf oDead numNets : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadFlagsSpec (witBuf, oDead, numNets, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadFlagsFn.body (witBuf, oDead, numNets, ()) m Q X := by
  obtain ⟨witBs, R, hnwW, hDLen, hm, hQ⟩ := h
  let P := fun id => decide (rdWord witBs (oDead.toNat + id) ≤ 1)
  dsimp only [Func.wp, vspPass4DeadFlagsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ numNets.toNat ∧
      rem = numNets.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ numNets.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨id, ⟨⟩⟩ m' hlt ⟨hm', hidLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hidEq : id.toNat = numNets.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hidEq] at hPref; exact hPref
  · have hidLt : id.toNat < numNets.toNat := ule_false_iff.mp hMore
    have hWi : (oDead + id).toNat = oDead.toNat + id.toNat := bv64_add_toNat oDead id (by omega)
    refine wp_call_rd32 hnwW (by rw [hWi]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOk => ?_⟩
    have hLe1 : rdWord witBs (oDead.toNat + id.toNat) ≤ 1 := by
      have := ult_false_iff.mp hOk; rwa [bv64_ofNat_rdWord_toNat, hWi] at this
    have hid1 : (id + 1).toNat = id.toNat + 1 := bv64_add1 id (by omega)
    exact hlt (numNets.toNat - (id.toNat + 1)) (id + 1, ()) m (by omega)
      ⟨rfl, by rw [hid1]; omega, by rw [hid1], by
        rw [hid1]; exact allRange_succ_of hPref (by simp [P, hLe1])⟩

private theorem vspPass4DeadOps_wp (elagBuf witBuf oElagOp oDead numNets nOp : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadOpsSpec (elagBuf, witBuf, oElagOp, oDead, numNets, nOp, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadOpsFn.body
      (elagBuf, witBuf, oElagOp, oDead, numNets, nOp, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hEOp, hWDead, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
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
      t_wp_unfold
      exact hJ nOp.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nOp.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hkEq] at hPref; exact hPref
  · have hkLt : k.toNat < nOp.toNat := ule_false_iff.mp hMore
    have hK4 : (k <<< (2 : Nat)).toNat = 4 * k.toNat := bv64_shl2 k (by omega)
    have hW0 : (oElagOp + (k <<< (2 : Nat))).toNat = oElagOp.toNat + 4 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK4]; omega), hK4]
    have hW1 : (oElagOp + (k <<< (2 : Nat)) + 1).toNat = oElagOp.toNat + 4 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; omega), hW0]
    have hW2 : (oElagOp + (k <<< (2 : Nat)) + 2).toNat = oElagOp.toNat + 4 * k.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hW0]; omega), hW0]
    have hW3 : (oElagOp + (k <<< (2 : Nat)) + 3).toNat = oElagOp.toNat + 4 * k.toNat + 3 := by
      rw [bv64_add3 _ (by rw [hW0]; omega), hW0]
    refine wp_call_rd32 hnwE (by rw [hW0]; omega) hmE ?_
    refine wp_call_rd32 hnwE (by rw [hW1]; omega) hmE ?_
    refine wp_call_rd32 hnwE (by rw [hW2]; omega) hmE ?_
    refine wp_call_rd32 hnwE (by rw [hW3]; omega) hmE ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hOLtB => ?_⟩
    have hOLt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat) < numNets.toNat := by
      have := ule_false_iff.mp hOLtB; rwa [bv64_ofNat_rdWord_toNat, hW0] at this
    have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 k (by omega)
    have hCont : P k.toNat = true → J (k + 1, ()) m := fun hPk =>
      hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by rw [hk1]; omega, by rw [hk1], by rw [hk1]; exact allRange_succ_of hPref hPk⟩
    have hDoW : (oDead +
        BitVec.ofNat 64 (rdWord elagBs (oElagOp + (k <<< (2 : Nat))).toNat)).toNat =
        oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW0]; omega),
          bv64_ofNat_rdWord_toNat, hW0]
    refine wp_call_rd32 hnwW (by rw [hDoW]; omega) hmW ?_
    t_wp_unfold
    refine ⟨fun hDead => ?_, fun hLive => ?_⟩
    · have hNz : rdWord witBs (oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat)) ≠ 0 := by
        intro hz; apply hDead; apply BitVec.eq_of_toNat_eq
        rw [bv64_ofNat_rdWord_toNat, hDoW, hz]; rfl
      exact hCont (by simp [P, Nat.not_le.mpr hOLt, hNz])
    · have hZero :
          rdWord witBs (oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat)) = 0 := by
        have := congrArg BitVec.toNat hLive; rwa [bv64_ofNat_rdWord_toNat, hDoW] at this
      refine ⟨fun hT0 => ?_, fun _ => ⟨fun hT1 => ?_, fun _ => ?_⟩⟩
      · have ht0 : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 1) = 0 := by
          have := congrArg BitVec.toNat hT0; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
        exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht0])
      · have ht1 : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 1) = 1 := by
          have := congrArg BitVec.toNat hT1; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
        refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hALtB => ?_⟩
        have hALt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
          have := ule_false_iff.mp hALtB; rwa [bv64_ofNat_rdWord_toNat, hW2] at this
        have hDaW : (oDead +
            BitVec.ofNat 64 (rdWord elagBs (oElagOp + (k <<< (2 : Nat)) + 2).toNat)).toNat =
            oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) := by
          rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
              bv64_ofNat_rdWord_toNat, hW2]
        refine wp_call_rd32 hnwW (by rw [hDaW]; omega) hmW ?_
        t_wp_unfold
        refine ⟨fun hALive => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have hAZ :
            rdWord witBs (oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2)) = 0 := by
          have := congrArg BitVec.toNat hALive; rwa [bv64_ofNat_rdWord_toNat, hDaW] at this
        exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht1, hALt, hAZ])
      · refine ⟨fun hT23 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have ht23 : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 1) = 2 ∨
            rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 1) = 3 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hT23
          rcases hT23 with h2 | h3
          · left; have := congrArg BitVec.toNat h2; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
          · right; have := congrArg BitVec.toNat h3; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
        refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hALtB =>
          ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hBLtB => ?_⟩⟩
        have hALt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
          have := ule_false_iff.mp hALtB; rwa [bv64_ofNat_rdWord_toNat, hW2] at this
        have hBLt : rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 3) < numNets.toNat := by
          have := ule_false_iff.mp hBLtB; rwa [bv64_ofNat_rdWord_toNat, hW3] at this
        have hDaW : (oDead +
            BitVec.ofNat 64 (rdWord elagBs (oElagOp + (k <<< (2 : Nat)) + 2).toNat)).toNat =
            oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2) := by
          rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW2]; omega),
              bv64_ofNat_rdWord_toNat, hW2]
        have hDbW : (oDead +
            BitVec.ofNat 64 (rdWord elagBs (oElagOp + (k <<< (2 : Nat)) + 3).toNat)).toNat =
            oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 3) := by
          rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW3]; omega),
              bv64_ofNat_rdWord_toNat, hW3]
        refine wp_call_rd32 hnwW (by rw [hDaW]; omega) hmW ?_
        refine wp_call_rd32 hnwW (by rw [hDbW]; omega) hmW ?_
        t_wp_unfold
        refine ⟨fun hALive => ⟨fun hBLive => ?_,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
            fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
        have hAZ :
            rdWord witBs (oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 2)) = 0 := by
          have := congrArg BitVec.toNat hALive; rwa [bv64_ofNat_rdWord_toNat, hDaW] at this
        have hBZ :
            rdWord witBs (oDead.toNat + rdWord elagBs (oElagOp.toNat + 4 * k.toNat + 3)) = 0 := by
          have := congrArg BitVec.toNat hBLive; rwa [bv64_ofNat_rdWord_toNat, hDbW] at this
        rcases ht23 with ht2 | ht3
        · exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht2, hALt, hBLt, hAZ, hBZ])
        · exact hCont (by simp [P, Nat.not_le.mpr hOLt, hZero, ht3, hALt, hBLt, hAZ, hBZ])

private theorem vspPass4DeadFlops_wp (elagBuf witBuf oElagFlop oDead numNets nFlop : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadFlopsSpec (elagBuf, witBuf, oElagFlop, oDead, numNets, nFlop, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadFlopsFn.body
      (elagBuf, witBuf, oElagFlop, oDead, numNets, nFlop, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hEFl, hWDead, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  let P := fun u =>
    let qId    := rdWord elagBs (oElagFlop.toNat + 3 * u)
    let nextId := rdWord elagBs (oElagFlop.toNat + 3 * u + 1)
    qId < numNets.toNat && nextId < numNets.toNat &&
    rdWord witBs (oDead.toNat + qId) == 0 && rdWord witBs (oDead.toNat + nextId) == 0
  dsimp only [Func.wp, vspPass4DeadFlopsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nFlop.toNat ∧
      rem = nFlop.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nFlop.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨u, ⟨⟩⟩ m' hlt ⟨hm', huLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have huEq : u.toNat = nFlop.toNat := by have := ule_true_iff.mp hDone; omega
    rw [huEq] at hPref; exact hPref
  · have huLt : u.toNat < nFlop.toNat := ule_false_iff.mp hMore
    have hU3 : (u * 3).toNat = 3 * u.toNat := bv64_mul3 u (by omega)
    have hW0 : (oElagFlop + u * 3).toNat = oElagFlop.toNat + 3 * u.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hU3]; omega), hU3]
    have hW1 : (oElagFlop + u * 3 + 1).toNat = oElagFlop.toNat + 3 * u.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hW0]; omega), hW0]
    refine wp_call_rd32 hnwE (by rw [hW0]; omega) hmE ?_
    refine wp_call_rd32 hnwE (by rw [hW1]; omega) hmE ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hQLtB =>
      ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hNLtB => ?_⟩⟩
    have hQLt : rdWord elagBs (oElagFlop.toNat + 3 * u.toNat) < numNets.toNat := by
      have := ule_false_iff.mp hQLtB; rwa [bv64_ofNat_rdWord_toNat, hW0] at this
    have hNLt : rdWord elagBs (oElagFlop.toNat + 3 * u.toNat + 1) < numNets.toNat := by
      have := ule_false_iff.mp hNLtB; rwa [bv64_ofNat_rdWord_toNat, hW1] at this
    have hDqW : (oDead + BitVec.ofNat 64 (rdWord elagBs (oElagFlop + u * 3).toNat)).toNat =
        oDead.toNat + rdWord elagBs (oElagFlop.toNat + 3 * u.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW0]; omega),
          bv64_ofNat_rdWord_toNat, hW0]
    have hDnW : (oDead + BitVec.ofNat 64 (rdWord elagBs (oElagFlop + u * 3 + 1).toNat)).toNat =
        oDead.toNat + rdWord elagBs (oElagFlop.toNat + 3 * u.toNat + 1) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW1]; omega),
          bv64_ofNat_rdWord_toNat, hW1]
    refine wp_call_rd32 hnwW (by rw [hDqW]; omega) hmW ?_
    refine wp_call_rd32 hnwW (by rw [hDnW]; omega) hmW ?_
    t_wp_unfold
    refine ⟨fun hQLive => ⟨fun hNLive => ?_,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hQZ : rdWord witBs (oDead.toNat + rdWord elagBs (oElagFlop.toNat + 3 * u.toNat)) = 0 := by
      have := congrArg BitVec.toNat hQLive; rwa [bv64_ofNat_rdWord_toNat, hDqW] at this
    have hNZ :
        rdWord witBs (oDead.toNat + rdWord elagBs (oElagFlop.toNat + 3 * u.toNat + 1)) = 0 := by
      have := congrArg BitVec.toNat hNLive; rwa [bv64_ofNat_rdWord_toNat, hDnW] at this
    have hu1 : (u + 1).toNat = u.toNat + 1 := bv64_add1 u (by omega)
    exact hlt (nFlop.toNat - (u.toNat + 1)) (u + 1, ()) m (by omega)
      ⟨rfl, by rw [hu1]; omega, by rw [hu1], by
        rw [hu1]; exact allRange_succ_of hPref (by simp [P, hQLt, hNLt, hQZ, hNZ])⟩

private theorem vspPass4DeadPos_wp (elagBuf witBuf oElagPo oDead numNets nPo : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : vspPass4DeadPosSpec (elagBuf, witBuf, oElagPo, oDead, numNets, nPo, ()) m Q X) :
    Func.wp verilogSpanEnv vspPass4DeadPosFn.body
      (elagBuf, witBuf, oElagPo, oDead, numNets, nPo, ()) m Q X := by
  obtain ⟨elagBs, witBs, R, hnwE, hnwW, hEPo, hWDead, hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (witBs.At witBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m := sep_cast hm (by ac_rfl)
  let P := fun p =>
    let poId := rdWord elagBs (oElagPo.toNat + 2 * p)
    poId < numNets.toNat && rdWord witBs (oDead.toNat + poId) == 0
  dsimp only [Func.wp, vspPass4DeadPosFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPo.toNat ∧
      rem = nPo.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nPo.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨p, ⟨⟩⟩ m' hlt ⟨hm', hpLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hpEq : p.toNat = nPo.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hpEq] at hPref; exact hPref
  · have hpLt : p.toNat < nPo.toNat := ule_false_iff.mp hMore
    have hP2 : (p <<< (1 : Nat)).toNat = 2 * p.toNat := bv64_shl1 p (by omega)
    have hW0 : (oElagPo + (p <<< (1 : Nat))).toNat = oElagPo.toNat + 2 * p.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hP2]; omega), hP2]
    refine wp_call_rd32 hnwE (by rw [hW0]; omega) hmE ?_
    t_wp_unfold
    refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hPLtB => ?_⟩
    have hPLt : rdWord elagBs (oElagPo.toNat + 2 * p.toNat) < numNets.toNat := by
      have := ule_false_iff.mp hPLtB; rwa [bv64_ofNat_rdWord_toNat, hW0] at this
    have hDpW :
        (oDead + BitVec.ofNat 64 (rdWord elagBs (oElagPo + (p <<< (1 : Nat))).toNat)).toNat =
        oDead.toNat + rdWord elagBs (oElagPo.toNat + 2 * p.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hW0]; omega),
          bv64_ofNat_rdWord_toNat, hW0]
    refine wp_call_rd32 hnwW (by rw [hDpW]; omega) hmW ?_
    t_wp_unfold
    refine ⟨fun hPLive => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hPZ : rdWord witBs (oDead.toNat + rdWord elagBs (oElagPo.toNat + 2 * p.toNat)) = 0 := by
      have := congrArg BitVec.toNat hPLive; rwa [bv64_ofNat_rdWord_toNat, hDpW] at this
    have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1 p (by omega)
    exact hlt (nPo.toNat - (p.toNat + 1)) (p + 1, ()) m (by omega)
      ⟨rfl, by rw [hp1]; omega, by rw [hp1], by
        rw [hp1]; exact allRange_succ_of hPref (by simp [P, hPLt, hPZ])⟩

private theorem verilogSpanCheck_wp (nlBuf nlLen elagBuf elagLen witBuf witLen : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : verilogSpanCheckSpec (nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen, ()) m Q X) :
    Func.wp verilogSpanEnv verilogSpanCheckFn.body
      (nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen, ()) m Q X := by
  obtain ⟨nlBs, elagBs, witBs, R, hNlLen, hElagLen, hWitLen, hnwNl, hNlLen2, hnwE, hnwW,
    hm, hQ⟩ := h
  have hmE : (Eq (elagBs.At elagBuf) ⋆ (Eq (nlBs.At nlBuf) ⋆ Eq (witBs.At witBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmW : (Eq (witBs.At witBuf) ⋆ (Eq (nlBs.At nlBuf) ⋆ Eq (elagBs.At elagBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmNlW : (Eq (nlBs.At nlBuf) ⋆ Eq (witBs.At witBuf) ⋆ (Eq (elagBs.At elagBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmEW : (Eq (elagBs.At elagBuf) ⋆ Eq (witBs.At witBuf) ⋆ (Eq (nlBs.At nlBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, verilogSpanCheckFn]
  t_wp_unfold
  refine ⟨fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun hE32B =>
    ⟨fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun hW40B => ?_⟩⟩
  have hE32 : 32 ≤ elagBs.length := by have := ult_false_iff.mp hE32B; simp at this; omega
  have hW40 : 40 ≤ witBs.length := by have := ult_false_iff.mp hW40B; simp at this; omega
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  t_wp_unfold
  refine ⟨fun hEMag => ⟨fun hEVer => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩,
    fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hEMagEq : rdWord elagBs 0 = elabAigMagic := by
    have := congrArg BitVec.toNat hEMag; rwa [bv64_ofNat_rdWord_toNat] at this
  have hEVerEq : rdWord elagBs 1 = elabAigVersion := by
    have := congrArg BitVec.toNat hEVer; rwa [bv64_ofNat_rdWord_toNat] at this
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  t_wp_unfold
  refine ⟨fun hWMag => ⟨fun hWVer => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩,
    fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hWMagEq : rdWord witBs 0 = vspMagic := by
    have := congrArg BitVec.toNat hWMag; rwa [bv64_ofNat_rdWord_toNat] at this
  have hWVerEq : rdWord witBs 1 = vspVersion := by
    have := congrArg BitVec.toNat hWVer; rwa [bv64_ofNat_rdWord_toNat] at this
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by simp; omega) hmE ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  refine wp_call_rd32_imm hnwW (by simp; omega) hmW ?_
  t_wp_unfold
  -- Abstract header words as BitVec 64 variables for crisp arithmetic
  generalize hBNumNets : BitVec.ofNat 64 (rdWord elagBs 2) = bNumNets
  generalize hBNPi     : BitVec.ofNat 64 (rdWord elagBs 3) = bNPi
  generalize hBNFlop   : BitVec.ofNat 64 (rdWord elagBs 4) = bNFlop
  generalize hBNPo     : BitVec.ofNat 64 (rdWord elagBs 5) = bNPo
  generalize hBNAnd    : BitVec.ofNat 64 (rdWord elagBs 6) = bNAnd
  generalize hBNOp     : BitVec.ofNat 64 (rdWord elagBs 7) = bNOp
  generalize hBNSpans  : BitVec.ofNat 64 (rdWord witBs 2) = bNSpans
  generalize hBNInsts  : BitVec.ofNat 64 (rdWord witBs 3) = bNInsts
  generalize hBNPorts  : BitVec.ofNat 64 (rdWord witBs 4) = bNPorts
  generalize hBNCells  : BitVec.ofNat 64 (rdWord witBs 5) = bNCells
  generalize hBNClk    : BitVec.ofNat 64 (rdWord witBs 6) = bNClk
  generalize hBNDead   : BitVec.ofNat 64 (rdWord witBs 7) = bNDead
  generalize hBWNN     : BitVec.ofNat 64 (rdWord witBs 8) = bWNN
  generalize hBWNOp    : BitVec.ofNat 64 (rdWord witBs 9) = bWNOp
  have hNN  : bNumNets.toNat = rdWord elagBs 2 := by rw [← hBNumNets, bv64_ofNat_rdWord_toNat]
  have hNPi : bNPi.toNat = rdWord elagBs 3 := by rw [← hBNPi, bv64_ofNat_rdWord_toNat]
  have hNFl : bNFlop.toNat = rdWord elagBs 4 := by rw [← hBNFlop, bv64_ofNat_rdWord_toNat]
  have hNPo : bNPo.toNat = rdWord elagBs 5 := by rw [← hBNPo, bv64_ofNat_rdWord_toNat]
  have hNAn : bNAnd.toNat = rdWord elagBs 6 := by rw [← hBNAnd, bv64_ofNat_rdWord_toNat]
  have hNOp : bNOp.toNat = rdWord elagBs 7 := by rw [← hBNOp, bv64_ofNat_rdWord_toNat]
  have hNSp : bNSpans.toNat = rdWord witBs 2 := by rw [← hBNSpans, bv64_ofNat_rdWord_toNat]
  have hNIn : bNInsts.toNat = rdWord witBs 3 := by rw [← hBNInsts, bv64_ofNat_rdWord_toNat]
  have hNPt : bNPorts.toNat = rdWord witBs 4 := by rw [← hBNPorts, bv64_ofNat_rdWord_toNat]
  have hNCe : bNCells.toNat = rdWord witBs 5 := by rw [← hBNCells, bv64_ofNat_rdWord_toNat]
  have hNCk : bNClk.toNat = rdWord witBs 6 := by rw [← hBNClk, bv64_ofNat_rdWord_toNat]
  have hNDe : bNDead.toNat = rdWord witBs 7 := by rw [← hBNDead, bv64_ofNat_rdWord_toNat]
  have hWNN : bWNN.toNat = rdWord witBs 8 := by rw [← hBWNN, bv64_ofNat_rdWord_toNat]
  have hWNO : bWNOp.toNat = rdWord witBs 9 := by rw [← hBWNOp, bv64_ofNat_rdWord_toNat]
  have hLt32 : ∀ x, x < 2 ^ 32 → x < 2 ^ 64 := fun _ hx => Nat.lt_trans hx (by decide)
  have hNN32  := rdWord_lt_pow32 elagBs 2
  have hNPi32 := rdWord_lt_pow32 elagBs 3
  have hNFl32 := rdWord_lt_pow32 elagBs 4
  have hNPo32 := rdWord_lt_pow32 elagBs 5
  have hNAn32 := rdWord_lt_pow32 elagBs 6
  have hNOp32 := rdWord_lt_pow32 elagBs 7
  have hNSp32 := rdWord_lt_pow32 witBs 2
  have hNIn32 := rdWord_lt_pow32 witBs 3
  have hNPt32 := rdWord_lt_pow32 witBs 4
  have hNCe32 := rdWord_lt_pow32 witBs 5
  have hNCk32 := rdWord_lt_pow32 witBs 6
  have hNDe32 := rdWord_lt_pow32 witBs 7
  -- Exact ELAG offset arithmetic (every count < 2^32, so zero overflow!)
  have hAnd2 : (bNAnd <<< (1 : Nat)).toNat = 2 * bNAnd.toNat := bv64_shl1 _ (by omega)
  have hOENet : ((bNAnd <<< (1 : Nat)) + 8).toNat = offNet bNAnd.toNat := by
    rw [bv64_add8 _ (by omega), hAnd2]; unfold offNet; omega
  have hOEPi : (((bNAnd <<< (1 : Nat)) + 8) + bNumNets).toNat =
      offPi bNAnd.toNat bNumNets.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offNet at hOENet; omega), hOENet]
    unfold offPi offNet; omega
  have hOEFlop : ((((bNAnd <<< (1 : Nat)) + 8) + bNumNets) + bNPi).toNat =
      offFlop bNAnd.toNat bNumNets.toNat bNPi.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offPi offNet at hOEPi; omega), hOEPi]
    unfold offFlop offPi offNet; omega
  have hFl3 : (bNFlop * 3).toNat = 3 * bNFlop.toNat := bv64_mul3 _ (by omega)
  have hOEPo : (((((bNAnd <<< (1 : Nat)) + 8) + bNumNets) + bNPi) + bNFlop * 3).toNat =
      offPo bNAnd.toNat bNumNets.toNat bNPi.toNat bNFlop.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offFlop offPi offNet at hOEFlop; omega), hOEFlop, hFl3]
    unfold offPo offFlop offPi offNet; omega
  have hPo2 : (bNPo <<< (1 : Nat)).toNat = 2 * bNPo.toNat := bv64_shl1 _ (by omega)
  have hOEOp : ((((((bNAnd <<< (1 : Nat)) + 8) + bNumNets) + bNPi) + bNFlop * 3) +
      (bNPo <<< (1 : Nat))).toNat =
      offOp bNAnd.toNat bNumNets.toNat bNPi.toNat bNFlop.toNat bNPo.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offPo offFlop offPi offNet at hOEPo; omega),
        hOEPo, hPo2]
    unfold offOp offPo offFlop offPi offNet; omega
  have hOp4 : (bNOp <<< (2 : Nat)).toNat = 4 * bNOp.toNat := bv64_shl2 _ (by omega)
  have hETotW : (((((((bNAnd <<< (1 : Nat)) + 8) + bNumNets) + bNPi) + bNFlop * 3) +
      (bNPo <<< (1 : Nat))) + (bNOp <<< (2 : Nat))).toNat =
      elabAigTotalWords bNumNets.toNat bNPi.toNat bNFlop.toNat bNPo.toNat
        bNAnd.toNat bNOp.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offOp offPo offFlop offPi offNet at hOEOp; omega),
        hOEOp, hOp4]
    unfold elabAigTotalWords offOp offPo offFlop offPi offNet; omega
  have hETotB : ((((((((bNAnd <<< (1 : Nat)) + 8) + bNumNets) + bNPi) + bNFlop * 3) +
      (bNPo <<< (1 : Nat))) + (bNOp <<< (2 : Nat))) <<< (2 : Nat)).toNat =
      4 * elabAigTotalWords bNumNets.toNat bNPi.toNat bNFlop.toNat bNPo.toNat
        bNAnd.toNat bNOp.toNat := by
    rw [bv64_shl2 _ (by unfold elabAigTotalWords at hETotW; omega), hETotW]
  refine ⟨fun hELenEq => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hElagExact : elagBs.length =
      4 * elabAigTotalWords (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5) (rdWord elagBs 6) (rdWord elagBs 7) := by
    have := congrArg BitVec.toNat hELenEq
    rwa [hElagLen, hETotB, hNN, hNPi, hNFl, hNPo, hNAn, hNOp] at this
  have hMaxV : (((bNPi + bNFlop) + 1) + bNAnd).toNat =
      bNPi.toNat + bNFlop.toNat + 1 + bNAnd.toNat := by
    have h1 : (bNPi + bNFlop).toNat = bNPi.toNat + bNFlop.toNat := bv64_add_toNat _ _ (by omega)
    have h2 : ((bNPi + bNFlop) + 1).toNat = bNPi.toNat + bNFlop.toNat + 1 := by
      rw [bv64_add1 _ (by omega), h1]
    rw [bv64_add_toNat _ _ (by omega), h2]
  refine ⟨fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun hMaxVOk => ?_⟩
  have hMaxVLe : rdWord elagBs 3 + rdWord elagBs 4 + 1 + rdWord elagBs 6 ≤ elabAigMaxVar := by
    have := ult_false_iff.mp hMaxVOk; rw [hMaxV, hNPi, hNFl, hNAn] at this; exact this
  -- Exact VSP1 offset arithmetic
  have hSp3 : (bNSpans * 3).toNat = 3 * bNSpans.toNat := bv64_mul3 _ (by omega)
  have hOInst : (bNSpans * 3 + 10).toNat = offVspInst bNSpans.toNat := by
    rw [bv64_add10 _ (by omega), hSp3]; unfold offVspInst; omega
  have hIn4 : (bNInsts <<< (2 : Nat)).toNat = 4 * bNInsts.toNat := bv64_shl2 _ (by omega)
  have hOPort : ((bNSpans * 3 + 10) + (bNInsts <<< (2 : Nat))).toNat =
      offVspPort bNSpans.toNat bNInsts.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offVspInst at hOInst; omega), hOInst, hIn4]
    unfold offVspPort offVspInst; omega
  have hPt3 : (bNPorts * 3).toNat = 3 * bNPorts.toNat := bv64_mul3 _ (by omega)
  have hOCell : (((bNSpans * 3 + 10) + (bNInsts <<< (2 : Nat))) + bNPorts * 3).toNat =
      offVspCell bNSpans.toNat bNInsts.toNat bNPorts.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offVspPort offVspInst at hOPort; omega),
        hOPort, hPt3]
    unfold offVspCell offVspPort offVspInst; omega
  have hCe6 : (bNCells * 6).toNat = 6 * bNCells.toNat := bv64_mul6 _ (by omega)
  have hOClk : ((((bNSpans * 3 + 10) + (bNInsts <<< (2 : Nat))) + bNPorts * 3) +
      bNCells * 6).toNat = offVspClk bNSpans.toNat bNInsts.toNat bNPorts.toNat bNCells.toNat := by
    rw [bv64_add_toNat _ _ (by unfold offVspCell offVspPort offVspInst at hOCell; omega),
        hOCell, hCe6]
    unfold offVspClk offVspCell offVspPort offVspInst; omega
  have hCk4 : (bNClk <<< (2 : Nat)).toNat = 4 * bNClk.toNat := bv64_shl2 _ (by omega)
  have hODead : (((((bNSpans * 3 + 10) + (bNInsts <<< (2 : Nat))) + bNPorts * 3) +
      bNCells * 6) + (bNClk <<< (2 : Nat))).toNat =
      offVspDead bNSpans.toNat bNInsts.toNat bNPorts.toNat bNCells.toNat bNClk.toNat := by
    rw [bv64_add_toNat _ _ (by
        unfold offVspClk offVspCell offVspPort offVspInst at hOClk; omega),
        hOClk, hCk4]
    unfold offVspDead offVspClk offVspCell offVspPort offVspInst; omega
  have hWTotW : ((((((bNSpans * 3 + 10) + (bNInsts <<< (2 : Nat))) + bNPorts * 3) +
      bNCells * 6) + (bNClk <<< (2 : Nat))) + bNDead).toNat =
      vspTotalWords bNSpans.toNat bNInsts.toNat bNPorts.toNat bNCells.toNat
        bNClk.toNat bNDead.toNat := by
    rw [bv64_add_toNat _ _ (by
        unfold offVspDead offVspClk offVspCell offVspPort offVspInst at hODead; omega),
        hODead]
    unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst; omega
  have hWTotB : (((((((bNSpans * 3 + 10) + (bNInsts <<< (2 : Nat))) + bNPorts * 3) +
      bNCells * 6) + (bNClk <<< (2 : Nat))) + bNDead) <<< (2 : Nat)).toNat =
      4 * vspTotalWords bNSpans.toNat bNInsts.toNat bNPorts.toNat bNCells.toNat bNClk.toNat
        bNDead.toNat := by
    rw [bv64_shl2 _ (by
      unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWTotW; omega),
      hWTotW]
  refine ⟨fun hWLenEq => ⟨fun hDEq => ⟨fun hNEq => ⟨fun hOEq => ?_,
      fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩,
      fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩,
      fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩,
      fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hWitExact : witBs.length =
      4 * vspTotalWords (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)
        (rdWord witBs 5) (rdWord witBs 6) (rdWord witBs 7) := by
    have := congrArg BitVec.toNat hWLenEq
    rwa [hWitLen, hWTotB, hNSp, hNIn, hNPt, hNCe, hNCk, hNDe] at this
  have hDeadEq : rdWord witBs 7 = rdWord elagBs 2 := by
    have := congrArg BitVec.toNat hDEq; rwa [hNDe, hNN] at this
  have hWNumEq : rdWord witBs 8 = rdWord elagBs 2 := by
    have := congrArg BitVec.toNat hNEq; rwa [hWNN, hNN] at this
  have hWOpEq : rdWord witBs 9 = rdWord elagBs 7 := by
    have := congrArg BitVec.toNat hOEq; rwa [hWNO, hNOp] at this
  -- Pass 1..4 sequential calls
  refine wp_call_vsp ⟨nlBs, witBs, Eq (elagBs.At elagBuf) ⋆ R, hNlLen, hnwNl, hNlLen2, hnwW,
    by dsimp only [vals, Arg.val]; rw [hNSp]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspSpan; omega, hmNlW, fun r1 hr1 => ?_⟩
  dsimp only [vals, Arg.val] at hr1
  t_wp_unfold
  refine ⟨fun hr1Nz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP1 : checkVspPass1 nlBs witBs (rdWord witBs 2) = true := by rw [← hNSp]; exact hr1 hr1Nz
  refine wp_call_vsp ⟨witBs, Eq (nlBs.At nlBuf) ⋆ Eq (elagBs.At elagBuf) ⋆ R, hnwW,
    by dsimp only [vals, Arg.val]; rw [hNSp]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspSpan; omega,
    by dsimp only [vals, Arg.val]; rw [hOInst, hNSp, hNIn]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspInst; omega,
    hmW, fun r2a hr2a => ?_⟩
  dsimp only [vals, Arg.val] at hr2a
  t_wp_unfold
  refine ⟨fun hr2aNz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP2a : checkVspInstsSection witBs (rdWord witBs 2) (offVspInst (rdWord witBs 2))
      (rdWord witBs 3) = true := by
    have h := hr2a hr2aNz; rwa [hOInst, hNSp, hNIn] at h
  refine wp_call_vsp ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW, hE32, hW40,
    by dsimp only [vals, Arg.val]; rw [hOENet, hNAn]; unfold elabAigTotalWords at hElagExact
       unfold offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hOPort, hNSp, hNIn]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspPort offVspInst; omega,
    hmEW, fun r2b hr2b => ?_⟩
  dsimp only [vals, Arg.val] at hr2b
  t_wp_unfold
  refine ⟨fun hr2bNz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP2b : checkVspPortsSection elagBs witBs (rdWord witBs 3)
      (offVspPort (rdWord witBs 2) (rdWord witBs 3)) (rdWord witBs 4)
      (offNet (rdWord elagBs 6)) (rdWord elagBs 2) = true := by
    have h := hr2b hr2bNz; rwa [hOPort, hOENet, hNSp, hNIn, hNAn] at h
  refine wp_call_vsp ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW, hE32, hW40,
    by dsimp only [vals, Arg.val]; rw [hOEPi, hNAn, hNN]; unfold elabAigTotalWords at hElagExact
       unfold offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hOEFlop, hNAn, hNN, hNPi]
       unfold elabAigTotalWords at hElagExact; unfold offFlop offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hOEPo, hNAn, hNN, hNPi, hNFl]
       unfold elabAigTotalWords at hElagExact; unfold offPo offFlop offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hOCell, hNSp, hNIn, hNPt]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspCell offVspPort offVspInst; omega,
    hmEW, fun r3 hr3 => ?_⟩
  dsimp only [vals, Arg.val] at hr3
  t_wp_unfold
  refine ⟨fun hr3Nz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP3 : checkVspCellsSection elagBs witBs (rdWord witBs 3)
      (offVspCell (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4)) (rdWord witBs 5)
      (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4) (rdWord elagBs 5) (rdWord elagBs 7)
      (offPi (rdWord elagBs 6) (rdWord elagBs 2))
      (offFlop (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3))
      (offPo (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4))
      (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5)) = true := by
    have h := hr3 hr3Nz
    rw [hOCell, hOEPi, hOEFlop, hOEPo, hNSp, hNIn, hNPt, hNAn, hNN, hNPi, hNFl] at h
    exact h
  refine wp_call_vsp ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW, hE32, hW40,
    by dsimp only [vals, Arg.val]; rw [hOENet, hNAn]; unfold elabAigTotalWords at hElagExact
       unfold offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hOEOp, hNAn, hNN, hNPi, hNFl, hNPo]
       unfold elabAigTotalWords at hElagExact; unfold offOp offPo offFlop offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hOClk, hNSp, hNIn, hNPt, hNCe]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspClk offVspCell offVspPort offVspInst; omega,
    hmEW, fun r4a hr4a => ?_⟩
  dsimp only [vals, Arg.val] at hr4a
  t_wp_unfold
  refine ⟨fun hr4aNz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP4a : checkVspClkHopsSection elagBs witBs (rdWord witBs 3)
      (offVspClk (rdWord witBs 2) (rdWord witBs 3) (rdWord witBs 4) (rdWord witBs 5))
      (rdWord witBs 6) (rdWord elagBs 2) (rdWord elagBs 7)
      (offNet (rdWord elagBs 6))
      (offOp (rdWord elagBs 6) (rdWord elagBs 2) (rdWord elagBs 3) (rdWord elagBs 4)
        (rdWord elagBs 5)) = true := by
    have h := hr4a hr4aNz
    rwa [hOClk, hOENet, hOEOp, hNSp, hNIn, hNPt, hNCe, hNAn, hNN, hNPi, hNFl, hNPo] at h
  refine wp_call_vsp ⟨witBs, Eq (nlBs.At nlBuf) ⋆ Eq (elagBs.At elagBuf) ⋆ R, hnwW,
    by dsimp only [vals, Arg.val]; rw [hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNN]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspDead offVspClk offVspCell offVspPort offVspInst; omega,
    hmW, fun r4b1 hr4b1 => ?_⟩
  dsimp only [vals, Arg.val] at hr4b1
  t_wp_unfold
  refine ⟨fun hr4b1Nz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP4b1 := hr4b1 hr4b1Nz
  simp only [hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNN] at hP4b1
  refine wp_call_vsp ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW,
    by dsimp only [vals, Arg.val]; rw [hOEOp, hNAn, hNN, hNPi, hNFl, hNPo, hNOp]
       unfold elabAigTotalWords at hElagExact; unfold offOp offPo offFlop offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNN]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspDead offVspClk offVspCell offVspPort offVspInst; omega,
    hmEW, fun r4b2 hr4b2 => ?_⟩
  dsimp only [vals, Arg.val] at hr4b2
  t_wp_unfold
  refine ⟨fun hr4b2Nz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP4b2 := hr4b2 hr4b2Nz
  simp only [hOEOp, hODead, hNSp, hNIn, hNPt, hNCe, hNCk,
    hNAn, hNN, hNPi, hNFl, hNPo, hNOp] at hP4b2
  refine wp_call_vsp ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW,
    by dsimp only [vals, Arg.val]; rw [hOEFlop, hNAn, hNN, hNPi, hNFl]
       unfold elabAigTotalWords at hElagExact; unfold offFlop offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNN]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspDead offVspClk offVspCell offVspPort offVspInst; omega,
    hmEW, fun r4b3 hr4b3 => ?_⟩
  dsimp only [vals, Arg.val] at hr4b3
  t_wp_unfold
  refine ⟨fun hr4b3Nz => ?_, fun _ => hQ 0#64 (fun h => absurd h (by decide))⟩
  have hP4b3 := hr4b3 hr4b3Nz
  simp only [hOEFlop, hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNAn, hNN, hNPi, hNFl] at hP4b3
  refine wp_call_vsp ⟨elagBs, witBs, Eq (nlBs.At nlBuf) ⋆ R, hnwE, hnwW,
    by dsimp only [vals, Arg.val]; rw [hOEPo, hNAn, hNN, hNPi, hNFl, hNPo]
       unfold elabAigTotalWords at hElagExact; unfold offPo offFlop offPi offNet; omega,
    by dsimp only [vals, Arg.val]; rw [hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNN]
       unfold vspTotalWords offVspDead offVspClk offVspCell offVspPort offVspInst at hWitExact
       unfold offVspDead offVspClk offVspCell offVspPort offVspInst; omega,
    hmEW, fun r4b4 hr4b4 => ?_⟩
  dsimp only [vals, Arg.val] at hr4b4
  t_wp_unfold
  refine hQ _ fun hrc1 => ?_
  have hr4b4Nz : r4b4 ≠ 0#64 := fun hz => by simp [hz] at hrc1
  have hP4b4 := hr4b4 hr4b4Nz
  simp only [hOEPo, hODead, hNSp, hNIn, hNPt, hNCe, hNCk, hNAn, hNN, hNPi, hNFl, hNPo] at hP4b4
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
      · rcases xs with ⟨a, b, ⟨⟩⟩; exact vspRd8_wp a b m Q X hc
      · rcases xs with ⟨a, b, ⟨⟩⟩; exact vspRd32_wp a b m Q X hc
      · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact vspSkipLineCmt_wp a b c m Q X hc
      · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact vspSkipBlockCmt_wp a b c m Q X hc
      · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact vspSkipWsCmts_wp a b c m Q X hc
      · rcases xs with ⟨a, b, c, d, ⟨⟩⟩; exact vspPass1_wp a b c d m Q X hc
      · rcases xs with ⟨a, b, c, d, ⟨⟩⟩; exact vspPass2Insts_wp a b c d m Q X hc
      · rcases xs with ⟨a, b, c, d, ⟨⟩⟩; exact vspPass2Ports_wp a b c d m Q X hc
      · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact vspPass3Cells_wp a b c d e g m Q X hc
      · rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩; exact vspPass4Clk_wp a b c d e m Q X hc
      · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact vspPass4DeadFlags_wp a b c m Q X hc
      · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact vspPass4DeadOps_wp a b c d e g m Q X hc
      · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact vspPass4DeadFlops_wp a b c d e g m Q X hc
      · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact vspPass4DeadPos_wp a b c d e g m Q X hc
      · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact verilogSpanCheck_wp a b c d e g m Q X hc)

end LeanQbe.T.Examples.Cec.VerilogSpanNative
