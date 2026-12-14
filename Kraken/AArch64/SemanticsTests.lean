module

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

open Kraken (Labels)
open Kraken.AArch64

/-! `interp!` and `B_cond` resolve labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known
    Operation.interp (w := .W64) (.B_cond .EQ (.label "known")) ⟨0, 4⟩
      { status := { n := false, z := true, c := false, v := false } }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false

private partial def accessChecks :
    Effects → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok => (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | _ => none

private def s : MachineData := { dmem := (List.replicate 64 0).At 0x1000 }

#guard ([MemWidth.W8, .W16, .W32, .W64].all fun w =>
  accessChecks (s.load 0x1000 w fun _ s => .done ⟨s, 0⟩) ==
    some ([(0x1000, 0x1000 + w.bytes)], []) &&
  accessChecks (s.store (w := w) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
    some ([], [(0x1000, 0x1000 + w.bytes)]))

private def wrapping : MachineData :=
  { dmem := (List.replicate 64 0).At 0xfffffffffffffff8 }

#guard accessChecks (wrapping.load 0xfffffffffffffffc .W64 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xfffffffffffffffc, UInt64.size), (0, 4)], [])
#guard accessChecks (wrapping.store (w := .W64) 0xfffffffffffffffc 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0xfffffffffffffffc, UInt64.size), (0, 4)])

#guard match AddrExpr.checkSPAlignment { base := .SP, off := .imm { imm := .int64 0, index := none } }
      { regs := { SP := 0x1008 } } (fun _ => .done ⟨{}, 0⟩) with
  | .unaligned_sp sp => sp == 0x1008#64
  | _ => false

private def runPrfm (ops : List (Operation .W64)) (data : MachineData) : Option MachineData :=
  let prog := .label "main" :: ops.map (fun op => .instr ⟨.W64, op⟩)
  let exe := Program.fakeLayout prog
  letI := exe.labels
  let start := Kraken.label! "main"
  let done (st : MachineState) := st.pc == exe.addrOf prog.length
  ((Executable.eval exe { data, pc := start } done).map (·.data)).toOption

#guard
  let init : MachineData := {
    regs := { X0 := 0, X1 := 0xdeadbeef, SP := 0x100 },
    status := { n := true, z := false, c := true, v := true }
  }
  runPrfm [
    .PRFM .pldl1keep { base := .X0, off := 0 },
    .PRFM .pldl2keep { base := .SP, off := 64 },
    .PRFM .pstl3strm { base := .X1, off := 64 }
  ] init == some init

#guard
  let init : MachineData := {
    regs := { SP := 0x108 },
    status := { n := false, z := true, c := false, v := false }
  }
  runPrfm [
    .PRFM .pldl1keep { base := .SP, off := 0 },
    .PRFM .plil2strm {
      base := .SP,
      off := .reg { reg := ⟨.W64, .X0⟩, ext := { type := .UXTX, amount := .E3 } }
    }
  ] init == some init

section nop_and_align

private def nopAlignProg : Program := ⸨prog|
  .align 4
  .nop
  .nop 8
  .nops 8
  .nops 0
  nop
⸩

example [l : Kraken.Layout nopAlignProg] :
    l.size 0 = l.alignSize 0 ∧
    l.size 1 = l.instrSize 1 ∧
    l.size 2 = l.instrSize 2 ∧
    l.size 3 = 8 ∧
    l.size 4 = 0 ∧
    l.size 5 = l.instrSize 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 4 none) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 0 none) s ⟨0, 4⟩ (fun st => .done ⟨st, 4⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 4 none) s ⟨0, 4⟩ (fun st => .done ⟨st, 4⟩) (fun _ _ => .unimplemented "jmp")) with
  | .unimplemented _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 4 (some 0)) s ⟨0, 4⟩ (fun st => .done ⟨st, 4⟩) (fun _ _ => .unimplemented "jmp")) with
  | .unimplemented _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nop none) s ⟨0, 4⟩ (fun st => .done ⟨st, 4⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 4⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nop (some 8)) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 8⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nops 0) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nops 8) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 8⟩ && match ok () with | .done _ => true | _ => false
  | _ => false

private def nopExecProg : Program := ⸨prog|
  .align 0
  .nop
  .nop 8
  .nops 8
  .nops 0
  nop
⸩

example [Kraken.WellFormedLayout nopExecProg] :
    FragmentSpec nopExecProg (fun _ => True) (fun s s' => s' = s) := by
  intro s _
  kprologue nopExecProg with s
  sym => kstep; tactic =>
  exact Eventually.done _ ⟨rfl, rfl⟩

end nop_and_align

/-! `brk` raises a Breakpoint Instruction exception carrying its immediate, and `udf` an Undefined
Instruction exception. -/

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.BRK 0x3e8) ⟨0, 4⟩ {} (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .breakpoint imm => imm == 0x3e8#16
  | _ => false

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.UDF 0) ⟨0, 4⟩ {} (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .invalid_opcode => true
  | _ => false

/-! `mrs` reads `TPIDR_EL0` into a 64-bit register, and discards it when the destination is `xzr`. -/

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.MRS .X3 .TPIDR_EL0) ⟨0, 4⟩ { tpidrEL0 := 0xfedcba9876543210 }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data.regs.X3 == 0xfedcba9876543210
  | _ => false

#guard match (letI : Labels := ⟨fun _ => none⟩
    Operation.interp (w := .W64) (.MRS .XZR .TPIDR_EL0) ⟨0, 4⟩ { tpidrEL0 := 7 }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data == { tpidrEL0 := 7 }
  | _ => false
