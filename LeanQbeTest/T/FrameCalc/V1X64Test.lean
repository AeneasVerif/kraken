module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbeTest.T.FrameCalc.Budget
import Kraken.X64.Sep
import Kraken.X64.Parser
import Kraken.X64.Semantics
import Kraken.Tactics
import LeanQbe.T.Native.Std3Guard

/-!
# `framecalc` v2 port of v1 Kraken X64 goals (`FrameCalcX64Test.lean`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCV1X64Test

open Std Std.ExtHashMap Kraken.X64 LeanQbe.T LeanQbe.T.FC

/-! ## Leaf AVX separation helpers -/

fc_budget 250 in
theorem loadAvx_unaligned_sep (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.loadAvx s addr w ret (checkAlign := false) =
      Kraken.require_access Kraken.Effects.require_read_access addr (BitVec.ofNat 64 w.bytes)
        (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  have hbw : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  simp only [MachineData.loadAvx, MachineData.loadBytes, Kraken.Effects.loadBytes,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Mem.loadBytes_sep bs addr w.bytes R s.dmem h_mem h_len hbw]

fc_budget 200 in
theorem storeAvx_unaligned_sep (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (v : w.type) (ret : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.storeAvx s addr v ret (checkAlign := false) =
      Kraken.require_access Kraken.Effects.require_write_access addr (BitVec.ofNat 64 w.bytes)
        (fun _ => ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }) := by
  have hbw : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  have h_load : Mem.loadBytes s.dmem addr w.bytes = some bs :=
    Mem.loadBytes_sep bs addr w.bytes R s.dmem h_mem h_len hbw
  simp only [MachineData.storeAvx, MachineData.storeBytes, Kraken.Effects.storeBytes,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Int.toBytes_length, h_load, Mem.storeInt]

/-! ## X64 goals -/

fc_budget 12500 in
theorem test_x64_sib_load_frame (rdi r15 : UInt64) (buf : List UInt8)
    (R : DataMem → Prop) (m : DataMem)
    (hlen : buf.length = 64)
    (hr15 : 0 ≤ r15.toBitVec.toInt)
    (hr15_lt : (r15.toBitVec.toInt).toNat * 8 + 16 ≤ 64)
    (hm : m =⋆ Eq (buf.At rdi.toBitVec) ⋆ R) :
    ∃ (bs : List UInt8) (F : DataMem → Prop),
      (m =⋆ Eq (bs.At (BitVec.ofInt 64 (rdi.toBitVec.toInt + r15.toBitVec.toInt * 8 + 8))) ⋆ F) ∧
      bs.length = Width.W64.bytes := by
  framecalc

fc_budget 2000 in
theorem test_x64_neg_rsp_and_movzbl (rsp : BitVec 64) (stk : List UInt8)
    (R : DataMem → Prop) (m : DataMem)
    (hlen : stk.length = 16)
    (hm : m =⋆ Eq (stk.At (rsp - 16#64)) ⋆ R) :
    (∃ (slot : List UInt8) (F : DataMem → Prop),
      (m =⋆ Eq (slot.At (rsp - 8#64)) ⋆ F) ∧ slot.length = Width.W64.bytes) ∧
    (∃ (b1 : List UInt8) (F : DataMem → Prop),
      (m =⋆ Eq (b1.At ((rsp - 8#64) + 2#64)) ⋆ F) ∧ b1.length = Width.W8.bytes) := by
  framecalc

fc_budget 700 in
theorem test_x64_avx_scalar_carve_sym (rdi : BitVec 64) (buf : List UInt8)
    (R : DataMem → Prop) (m : DataMem)
    (hlen : buf.length = AvxWidth.W128.bytes)
    (hm : m =⋆ Eq (buf.At rdi) ⋆ R) :
    ∃ (sub : List UInt8) (F : DataMem → Prop),
      (m =⋆ Eq (sub.At (rdi + 6#64)) ⋆ F) ∧ sub.length = Width.W32.bytes := by
  sym => framecalc

fc_budget 9000 in
theorem test_x64_avx_16b_reload_merge (rdi : BitVec 64)
    (b0 b1 b2 b3 : List UInt8) (R : DataMem → Prop) (m : DataMem)
    (h0 : b0.length = 6) (h1 : b1.length = 4) (h2 : b2.length = 2) (h3 : b3.length = 4)
    (hm : m =⋆ Eq (b0.At rdi) ⋆ Eq (b1.At (rdi + 6#64)) ⋆
            Eq (b2.At (rdi + 10#64)) ⋆ Eq (b3.At (rdi + 12#64)) ⋆ R) :
    ∃ (full : List UInt8) (F : DataMem → Prop),
      (m =⋆ Eq (full.At rdi) ⋆ F) ∧ full.length = AvxWidth.W128.bytes := by
  framecalc

/-! ## Axiom audit -/

#assert_std3 loadAvx_unaligned_sep
#assert_std3 storeAvx_unaligned_sep
#assert_std3 test_x64_sib_load_frame
#assert_std3 test_x64_neg_rsp_and_movzbl
#assert_std3 test_x64_avx_scalar_carve_sym
#assert_std3 test_x64_avx_16b_reload_merge

end FCV1X64Test
