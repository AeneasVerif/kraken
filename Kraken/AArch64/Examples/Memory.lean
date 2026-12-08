module

public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
public import Kraken.AArch64.Sep
import Kraken.SeparationTactics
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.AArch64.Parser

public section

namespace Examples.AArch64.Memory

def heapTwoSlots : Program := ⸨prog|
  str x0, [x2]
  str x1, [x2, #8]
  ldr x3, [x2]
  ldr x4, [x2, #8]⸩

theorem heapTwoSlots_correct [layout : WellFormedLayout heapTwoSlots]
    (s : MachineData) (v1 v2 : UInt64) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (v1.At s.regs.X2.toBitVec) ⋆
      Eq (v2.At (s.regs.X2.toBitVec + 8#64)) ⋆ R) :
    Eventually (step1 heapTwoSlots.toExecutable)
      (fun s' =>
        s'.pc = heapTwoSlots.toExecutable.addrOf heapTwoSlots.length ∧
        s'.data.regs.X3 = s.regs.X0 ∧
        s'.data.regs.X4 = s.regs.X1 ∧
        s'.data.regs.X2 = s.regs.X2)
      ⟨s, layout.start⟩ := by
  kprologue heapTwoSlots with s
  have h_mem1 := Mem.storeInt_sep X2.toBitVec 8 v1.toBytes
    (Eq (v2.At (X2.toBitVec + 8#64)) ⋆ R) mem ⟨by ecancel, UInt64.toBytes_length _⟩
    X0.toBitVec.toInt
  have h_mem2 := Mem.storeInt_sep (X2.toBitVec + 8#64) 8 v2.toBytes
    (Eq ((Int.toBytes 8 X0.toBitVec.toInt).At X2) ⋆ R) _ ⟨by ecancel, UInt64.toBytes_length _⟩
    X1.toBitVec.toInt
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      ecancel
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      exact h_mem2
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, rfl⟩ <;>
    simp [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

def shiftedRegOffset : Program := ⸨prog|
  mov x0, #42
  str x0, [x1, x2, lsl #3]
  mov x0, #0
  ldr x3, [x1, x2, lsl #3]⸩

theorem shiftedRegOffset_correct [layout : WellFormedLayout shiftedRegOffset]
    (s : MachineData) (v : UInt64) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (v.At (s.regs.X1.toBitVec + (s.regs.X2.toBitVec <<< 3))) ⋆ R) :
    Eventually (step1 shiftedRegOffset.toExecutable)
      (fun s' =>
        s'.pc = shiftedRegOffset.toExecutable.addrOf shiftedRegOffset.length ∧
        s'.data.regs.X3 = 42)
      ⟨s, layout.start⟩ := by
  kprologue shiftedRegOffset with s
  have h_mem1 := Mem.storeInt_sep (X1.toBitVec + BitVec.ofInt 64 (↑X2.toNat <<< 3)) 8
    v.toBytes R mem ⟨h_mem, UInt64.toBytes_length _⟩ 42
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self]
      exact h_mem
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self]
      exact h_mem1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

end Examples.AArch64.Memory
