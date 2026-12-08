module

import Kraken.SeparationTactics
import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep

open Kraken (WellFormedLayout)
open Kraken.X64.Parser

public section

namespace Examples.X64.Memory

def pushPop : Program := ⸨prog|
  push %rax
  mov $0, %rax
  pop %rax⸩

theorem pushPop_correct [layout : WellFormedLayout pushPop] (s : MachineData)
    (stack : List UInt8) (h_len : stack.length = 8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (stack.At (s.regs.rsp.toBitVec - 8#64)) ⋆ R) :
    Eventually (step1 pushPop.toExecutable)
      (fun s' =>
        s'.pc = pushPop.toExecutable.addrOf pushPop.length ∧
        s'.data.regs.rax = s.regs.rax ∧
        s'.data.regs.rsp = s.regs.rsp)
      ⟨s, layout.start⟩ := by
  kprologue pushPop with s
  have h_mem1 :=
    Mem.storeInt_sep (rsp.toBitVec - 8#64) 8 stack R mem ⟨h_mem, h_len⟩ rax.toBitVec.toInt
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, by grind⟩
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

def heapTwoSlots : Program := ⸨prog|
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq (%rdi), %r12
  movq 8(%rdi), %r13⸩

theorem heapTwoSlots_correct [layout : WellFormedLayout heapTwoSlots]
    (s : MachineData) (v1 v2 : UInt64) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (v1.At s.regs.rdi.toBitVec) ⋆
      Eq (v2.At (s.regs.rdi.toBitVec + 8#64)) ⋆ R) :
    Eventually (step1 heapTwoSlots.toExecutable)
      (fun s' =>
        s'.pc = heapTwoSlots.toExecutable.addrOf heapTwoSlots.length ∧
        s'.data.regs.r12 = s.regs.rax ∧
        s'.data.regs.r13 = s.regs.rcx ∧
        s'.data.regs.rdi = s.regs.rdi)
      ⟨s, layout.start⟩ := by
  kprologue heapTwoSlots with s
  have h_mem1 := Mem.storeInt_sep rdi.toBitVec 8 v1.toBytes
    (Eq (v2.At (rdi.toBitVec + 8#64)) ⋆ R) mem ⟨by ecancel, UInt64.toBytes_length _⟩
    rax.toBitVec.toInt
  have h_mem2 := Mem.storeInt_sep (rdi.toBitVec + 8#64) 8 v2.toBytes
    (Eq ((Int.toBytes 8 rax.toBitVec.toInt).At rdi) ⋆ R) _ ⟨by ecancel, UInt64.toBytes_length _⟩
    rcx.toBitVec.toInt
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      rw [Std.ExtHashMap.sep_comm_l] at h_mem1
      exact h_mem1
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      simpa only [Std.ExtHashMap.sep_comm_l] using h_mem2
  case h_len => exact Int.toBytes_length 8 _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      exact h_mem2
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, rfl⟩ <;>
    simp [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

def sibAddressing : Program := ⸨prog|
  movq $42, %rax
  movq %rax, (%rdi, %r15, 8)
  movq $0, %rax
  movq (%rdi, %r15, 8), %rax⸩

theorem sibAddressing_correct [layout : WellFormedLayout sibAddressing] (s : MachineData)
    (v : UInt64) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (v.At (s.regs.rdi.toBitVec + s.regs.r15.toBitVec * 8#64)) ⋆ R) :
    Eventually (step1 sibAddressing.toExecutable)
      (fun s' =>
        s'.pc = sibAddressing.toExecutable.addrOf sibAddressing.length ∧ s'.data.regs.rax = 42)
      ⟨s, layout.start⟩ := by
  kprologue sibAddressing with s
  have h_addr : rdi.toBitVec + BitVec.ofInt 64 (r15.toBitVec.toInt * 8) =
      rdi.toBitVec + r15.toBitVec * 8#64 := by simp [BitVec.ofInt_mul]
  rw [← h_addr] at h_mem
  have h_mem1 := Mem.storeInt_sep (rdi.toBitVec + BitVec.ofInt 64 (r15.toBitVec.toInt * 8)) 8
    v.toBytes R mem ⟨h_mem, UInt64.toBytes_length _⟩ 42
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact h_mem
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact h_mem1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

def aluMemOperand : Program := ⸨prog|
  movq $42, %rax
  movq %rax, 136(%rdx)
  movq $100, %rcx
  addq 136(%rdx), %rcx⸩

theorem aluMemOperand_correct [layout : WellFormedLayout aluMemOperand] (s : MachineData)
    (v : UInt64) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (v.At (s.regs.rdx.toBitVec + 136#64)) ⋆ R) :
    Eventually (step1 aluMemOperand.toExecutable)
      (fun s' =>
        s'.pc = aluMemOperand.toExecutable.addrOf aluMemOperand.length ∧
        s'.data.regs.rcx = 142)
      ⟨s, layout.start⟩ := by
  kprologue aluMemOperand with s
  have h_mem1 := Mem.storeInt_sep (rdx.toBitVec + 136#64) 8 v.toBytes R mem
    ⟨h_mem, UInt64.toBytes_length _⟩ 42
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 136) = 136#64 from rfl, BitVec.add_zero]
      exact h_mem
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 136) = 136#64 from rfl, BitVec.add_zero]
      exact h_mem1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

def negDisp : Program := ⸨prog|
  movq $99, -8(%rsp)
  movq -8(%rsp), %rbx⸩

theorem negDisp_correct [layout : WellFormedLayout negDisp] (s : MachineData)
    (v : UInt64) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (v.At (s.regs.rsp.toBitVec - 8#64)) ⋆ R) :
    Eventually (step1 negDisp.toExecutable)
      (fun s' =>
        s'.pc = negDisp.toExecutable.addrOf negDisp.length ∧
        s'.data.regs.rbx = 99)
      ⟨s, layout.start⟩ := by
  kprologue negDisp with s
  have h_addr : rsp.toBitVec + BitVec.ofInt 64 (-8) = rsp.toBitVec - 8#64 := by grind
  rw [← h_addr] at h_mem
  have h_mem1 := Mem.storeInt_sep (rsp.toBitVec + BitVec.ofInt 64 (-8)) 8 v.toBytes R mem
    ⟨h_mem, UInt64.toBytes_length _⟩ 99
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show Int64.toInt (-8) = -8 from rfl, BitVec.add_zero]
      exact h_mem
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show Int64.toInt (-8) = -8 from rfl, BitVec.add_zero]
      exact h_mem1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

def dynamicBufferSlice : Program := ⸨prog|
  movq $42, %rcx
  movq %rcx, (%rdi, %r9, 8)
  movq (%rdi, %r9, 8), %rax⸩

theorem dynamicBufferSlice_correct [layout : WellFormedLayout dynamicBufferSlice]
    (s : MachineData) (buf : List UInt8) (h_len : buf.length = 1024) (R : DataMem → Prop)
    (h_bound : s.regs.r9.toNat < 128)
    (h_mem : s.dmem =⋆ Eq (buf.At s.regs.rdi.toBitVec) ⋆ R) :
    Eventually (step1 dynamicBufferSlice.toExecutable)
      (fun s' =>
        s'.pc = dynamicBufferSlice.toExecutable.addrOf dynamicBufferSlice.length ∧
        s'.data.regs.rax = 42)
      ⟨s, layout.start⟩ := by
  kprologue dynamicBufferSlice with s
  dsimp only at h_bound h_mem
  let k : Nat := 8 * r9.toNat
  let pre := buf.take k
  let slot := (buf.drop k).take 8
  let post := buf.drop (k + 8)
  have h_slot : slot.length = 8 := by grind
  rw [show buf = pre ++ (slot ++ post) by
        simp only [pre, slot, post, ← List.drop_drop, List.take_append_drop],
      Mem.At_append_sep pre (slot ++ post) _ (by grind),
      Mem.At_append_sep slot post _ (by grind),
      show rdi.toBitVec + BitVec.ofNat 64 pre.length =
          rdi.toBitVec + BitVec.ofInt 64 (r9.toBitVec.toInt * 8) by
        simp only [BitVec.ofInt_mul]
        grind] at h_mem
  let slotAddr := rdi.toBitVec + BitVec.ofInt 64 (r9.toBitVec.toInt * 8)
  have h_mem0 : mem =⋆ Eq (slot.At slotAddr) ⋆
      (Eq (pre.At rdi.toBitVec) ⋆
      (Eq (post.At (slotAddr + BitVec.ofNat 64 slot.length)) ⋆ R)) := by
    dsimp only [slotAddr]
    ecancel
  have h_mem1 := Mem.storeInt_sep slotAddr 8 slot _ mem ⟨h_mem0, h_slot⟩ 42
  clear h_mem
  clear_value k pre slot post
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact h_mem0
  case h_len => exact h_slot
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
        BitVec.ofInt_toInt,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact h_mem1
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

end Examples.X64.Memory
