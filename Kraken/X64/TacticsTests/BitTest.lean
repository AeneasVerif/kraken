module

import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.X64.Sep

open Kraken (WellFormedLayout)
open Kraken.X64

private def bitTestReg : Program := ⸨prog|
  btsq $1, %rax
  btrq $2, %rax
  btcq $3, %rax
  btq $4, %rax⸩

example [WellFormedLayout bitTestReg] :
    FragmentSpec bitTestReg (fun _ => True) fun s s' =>
      s'.status.cf = s.regs.rax.toBitVec.getLsbD 4 ∧
      s'.status.zf = s.status.zf ∧
      s'.df = s.df ∧
      s'.regs.rax = (s.regs.rax ||| 2) &&& ~~~4 ^^^ 8 := by
  intro s _
  kprologue bitTestReg with s
  sym => kstep; tactic =>
  dsimp +zetaDelta only
  refine .done _ ⟨rfl, ?_, rfl, rfl, ?_⟩
  · simp
  · apply UInt64.eq_of_toBitVec_eq
    simp

private def bitTestMemImm : Program := ⸨prog|
  btq $3, (%rdi)
  btsq $3, (%rdi)⸩

example [WellFormedLayout bitTestMemImm] (v : UInt64)
    (R : DataMem → Prop) :
    FragmentSpec bitTestMemImm
      (fun s => s.dmem =⋆ Eq (v.At s.regs.rdi.toBitVec) ⋆ R)
      (fun s s' =>
        s'.status.cf = v.toBitVec.getLsbD 3 ∧
        s'.status.zf = s.status.zf ∧
        (s'.dmem =⋆ Eq ((v ||| 8).At s.regs.rdi.toBitVec) ⋆ R)) := by
  intro s h_mem
  kprologue bitTestMemImm with s
  sym =>
  repeat
    kstep
    case h_mem =>
      tactic =>
        dsimp +zetaDelta only
        simpa [UInt64.At] using h_mem
    case h_len => exact UInt64.toBytes_length _
  kstep
  tactic =>
  dsimp +zetaDelta only
  refine .done _ ⟨rfl, ?_, rfl, ?_⟩
  · rw [UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  · simpa [UInt64.At, UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl] using
      Mem.storeInt_sep rdi.toBitVec 8 v.toBytes R mem
        ⟨h_mem, UInt64.toBytes_length _⟩ (v.toBitVec ||| 8#64).toInt

private def bitTestMemReg : Program := ⸨prog|
  btq %rcx, (%rdi)⸩

example [WellFormedLayout bitTestMemReg] (v : UInt64)
    (R : DataMem → Prop) :
    FragmentSpec bitTestMemReg
      (fun s => s.regs.rcx = -1 ∧
        (s.dmem =⋆ Eq (v.At (s.regs.rdi.toBitVec - 8#64)) ⋆ R))
      (fun s s' =>
        s'.status.cf = v.toBitVec.getLsbD 63 ∧
        s'.status.zf = s.status.zf ∧
        s'.dmem = s.dmem) := by
  intro s ⟨h_rcx, h_mem⟩
  kprologue bitTestMemReg with s
  dsimp only at h_rcx
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp +zetaDelta only
      simpa [UInt64.At, h_rcx, BitVec.sub_eq_add_neg] using h_mem
  case h_len => exact UInt64.toBytes_length _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl⟩
  dsimp +zetaDelta only
  simp [h_rcx, UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
