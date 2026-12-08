module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
meta import Kraken.X64.Semantics
public import Kraken.X64.Sep

open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)
open Kraken.X64.Parser

public section

namespace Examples.X64.RipRelative

def ripRelativeData : Program := ⸨prog|
start:
  nop 5
  nop 3
end:
  movl size(%rip), %eax
  jmp done
size:
  .long end - start
done:
⸩

theorem ripRelativeData_correct [layout : WellFormedLayout ripRelativeData] (s : MachineData)
    (R : DataMem → Prop)
    (h_mem : let := ripRelativeData.toExecutable.labels
      s.dmem =⋆
        Eq ((Int.toBytes 4 (label! "end" - label! "start").toInt).At (label! "size").toBitVec)
          ⋆ R) :
    Eventually (step1 ripRelativeData.toExecutable)
      (fun s' => let := ripRelativeData.toExecutable.labels
        s'.pc = ripRelativeData.toExecutable.addrOf ripRelativeData.length ∧
        s'.data.regs.rax =
          UInt64.ofBitVec (((label! "end" - label! "start").toBitVec.setWidth 32).setWidth 64))
      ⟨s, layout.start⟩ := by
  have h_addr (X Y : Int64) :
      (BitVec.ofInt 64 X.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Y - X).toInt).setWidth 64 =
        Y.toBitVec := by
    grind
  have h_val (v : Int64) :
      BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v.toBitVec.setWidth 32 := by
    rw [ofBytes_toBytes, Int.take, Int64.toInt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt]
    omega
  kprologue ripRelativeData with s
  sym =>
  kstep
  case h_mem =>
    tactic =>
      dsimp only
      rw [h_addr, ← Labels.label!_of_label?
        (label?_eq_some_addrOf (p := ripRelativeData) (lbl := "size") rfl)]
      exact h_mem
  case h_len => exact Int.toBytes_length 4 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [h_val, Int64.toBitVec_sub,
    Labels.label!_of_label? (label?_eq_some_addrOf (p := ripRelativeData) (lbl := "end") rfl),
    Labels.label!_of_label? (label?_eq_some_addrOf (p := ripRelativeData) (lbl := "start") rfl)]

/-- info: Except.ok 8 -/
#guard_msgs in
#eval
  let exe := ripRelativeData.fakeLayout
  let := exe.labels
  let word : Int64 := label! "end" - label! "start"
  let data : MachineData := { dmem := Mem.storeInt {} (label! "size").toBitVec 4 word.toInt }
  (Executable.eval exe { data, pc := label! "start" } (fun st => st.pc = label! "done")).bind
    (fun s => .ok s.data.regs.rax)

end Examples.X64.RipRelative
