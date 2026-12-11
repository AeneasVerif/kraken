module

public import Kraken.RISCV.OmniSemantics
import Kraken.RISCV.Parser
public import Kraken.RISCV.Sep
import Kraken.SeparationTactics
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser

public section

namespace Examples.RISCV.Memory

def heapTwoSlots : Program := ⸨prog|
  sw a0, 0(a2)
  sw a1, 4(a2)
  lw a3, 0(a2)
  lw a4, 4(a2)⸩

theorem heapTwoSlots_correct [WellFormedLayout heapTwoSlots] (v1 v2 : UInt32)
    (R : Mem 32 → Prop) :
    FragmentSpec .rv32im heapTwoSlots
      (fun s => isAligned .W32 s.regs.X12 = true ∧
        s.dmem =⋆ Eq (v1.At s.regs.X12) ⋆ Eq (v2.At (s.regs.X12 + 4#32)) ⋆ R)
      (fun s s' =>
        s'.regs.X13 = s.regs.X10 ∧ s'.regs.X14 = s.regs.X11 ∧ s'.regs.X12 = s.regs.X12) := by
  intro s ⟨h_align, h_mem⟩
  kprologue heapTwoSlots with s
  dsimp only at h_align h_mem
  have h_mem1 := Mem.storeInt_sep X12 4 v1.toBytes
    (Eq (v2.At (X12 + 4#32)) ⋆ R) mem ⟨by ecancel, UInt32.toBytes_length _⟩ X10.toInt
  have h_mem1' : (Eq (v2.toBytes.At (X12 + 4#32)) ⋆ (Eq ((Int.toBytes 4 X10.toInt).At X12) ⋆ R))
      (Mem.storeInt mem X12 4 X10.toInt) := by
    ecancel
  have h_mem2 := Mem.storeInt_sep (X12 + 4#32) 4 v2.toBytes
    (Eq ((Int.toBytes 4 X10.toInt).At X12) ⋆ R) _ ⟨h_mem1', UInt32.toBytes_length _⟩ X11.toInt
  have h_mem2' : (Eq ((Int.toBytes 4 X10.toInt).At X12) ⋆
      (Eq ((Int.toBytes 4 X11.toInt).At (X12 + 4#32)) ⋆ R))
      ((Mem.storeInt mem X12 4 X10.toInt).storeInt (X12 + 4#32) 4 X11.toInt) := by
    ecancel
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) only []
      ecancel
  case h_len => exact UInt32.toBytes_length _
  case h_align => exact h_align
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, rfl⟩ <;>
    simp [BitVec.ofInt_ofBytes_toBytes 32 4 rfl]

/-- info: 'Examples.RISCV.Memory.heapTwoSlots_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapTwoSlots_correct

end Examples.RISCV.Memory
