module

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

open Kraken (Labels)
open Kraken.AArch64

/-- A PAC algorithm (see `PACFunction`) that mixes all of its inputs, for the tests below. -/
@[instance_reducible] private def testPAC : PACFunction where
  computePAC data modifier key :=
    let x := (data ^^^ modifier.rotateLeft 29 ^^^ key.extractLsb' 0 64) * 0x9e3779b97f4a7c15
    let x := (x ^^^ x >>> 31 ^^^ key.extractLsb' 64 64) * 0xbf58476d1ce4e5b9
    x ^^^ x >>> 29

attribute [local instance] testPAC

/-! `interp!` and `B_cond` resolve labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

-- The other tests use no relocation operators.
attribute [local instance] SymbolResolver.empty

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known
    Operation.interp (w := .W64) (.B_cond .EQ (.label "known")) ⟨0, 4⟩
      { status := { n := false, z := true, c := false, v := false } }
      (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false

/-! The GOT and TLS operators read the values that the linker supplies from the `SymbolResolver`. -/

/-- `foo`'s GOT entry at `0x1008`, `tv`'s at `0x2008` and its TLS descriptor at `0x2010`, and the
offsets of `tv`, `tw` and `arr` from the thread pointer. -/
@[instance_reducible] private def linked : SymbolResolver where
  symbol?
    | .gotEntry .got, "foo" => some 0x1008
    | .gotEntry .gottprel, "tv" => some 0x2008
    | .gotEntry .tlsdesc, "tv" => some 0x2010
    | .tprel, "tv" => some 0x123456
    | .tprel, "tw" => some 0x2468
    | .tprel, "arr" => some 0x12ff8
    | _, _ => none

/-- Run `prog` from `main` to its end, from the state `data exe`, with the symbol values of `linked`. -/
private def runLinked (prog : Program) (data : Executable → MachineData) : Option MachineData :=
  let exe := Program.fakeLayout prog
  letI := exe.labels
  letI := linked
  let done (st : MachineState) := st.pc == exe.addrOf prog.length
  ((Executable.eval exe { data := data exe, pc := Kraken.label! "main" } done).map (·.data)).toOption

-- `foo`'s GOT entry holds `0x1234`, and `tv`'s holds its offset from the thread pointer.
private def gotData (_ : Executable) : MachineData :=
  { dmem := Mem.storeInt (Mem.storeInt {} 0x1008 8 0x1234) 0x2008 8 0x123456, tpidrEL0 := 0x7000_0000 }

-- `adrp` takes the page of a GOT entry, `adr` its address.
#guard (runLinked ⸨prog| main: adrp x0, :got:foo ⸩ gotData).map (·.regs.X0) == some 0x1000
#guard (runLinked ⸨prog| main: adrp x0, :tlsdesc:tv ⸩ gotData).map (·.regs.X0) == some 0x2000
#guard (runLinked ⸨prog| main: adr x0, :tlsdesc:tv ⸩ gotData).map (·.regs.X0) == some 0x2010

-- A GOT load, by page and offset or by a literal load.
#guard (runLinked ⸨prog|
  main:
    adrp x0, :got:foo
    ldr x0, [x0, :got_lo12:foo] ⸩ gotData).map (·.regs.X0) == some 0x1234
#guard (runLinked ⸨prog| main: ldr x0, :got:foo ⸩ gotData).map (·.regs.X0) == some 0x1234

-- Initial-exec TLS loads the offset of `tv` from its GOT entry.
#guard (runLinked ⸨prog|
  main:
    adrp x0, :gottprel:tv
    ldr x0, [x0, :gottprel_lo12:tv]
    mrs x1, tpidr_el0
    add x0, x1, x0 ⸩ gotData).map (·.regs.X0) == some 0x7012_3456
#guard (runLinked ⸨prog|
  main:
    ldr x0, :gottprel:tv
    mrs x1, tpidr_el0
    add x0, x1, x0 ⸩ gotData).map (·.regs.X0) == some 0x7012_3456

-- Local-exec TLS adds the offset of `tv` in two halves; `:tprel_hi12:` is shifted even without `lsl #12`.
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x0, x1, :tprel_hi12:tv, lsl #12
    add x0, x0, :tprel_lo12_nc:tv ⸩ gotData).map (·.regs.X0) == some 0x7012_3456
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x0, x1, :tprel_hi12:tv
    add x0, x0, :tprel_lo12_nc:tv ⸩ gotData).map (·.regs.X0) == some 0x7012_3456

-- The addend enters the offset before it is split, so `0x12ff8 + 12` carries into the high half.
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x0, x1, :tprel_hi12:arr+12, lsl #12
    add x0, x0, :tprel_lo12_nc:arr+12 ⸩ gotData).map (·.regs.X0) == some 0x7001_3004

-- `add` keeps the shift written on `:tprel_lo12_nc:`.
#guard (runLinked ⸨prog| main: add x0, x1, :tprel_lo12_nc:tv, lsl #12 ⸩ gotData).map (·.regs.X0) ==
  some 0x45_6000

-- A local-exec load of `tw`.
#guard (runLinked ⸨prog|
  main:
    mrs x1, tpidr_el0
    add x1, x1, :tprel_hi12:tw, lsl #12
    ldr w0, [x1, :tprel_lo12_nc:tw] ⸩
  fun _ => { dmem := Mem.storeInt {} 0x7000_2468 4 0xabcd, tpidrEL0 := 0x7000_0000 }).map
    (·.regs.X0) == some 0xabcd

/-- `tv`'s TLS descriptor at `0x2010` holds the address of `resolver`, which returns the descriptor's
argument, the offset of `tv` (as glibc's `_dl_tlsdesc_return` does). -/
private def tlsdescData (exe : Executable) : MachineData :=
  letI := exe.labels
  { dmem := Mem.storeInt (Mem.storeInt {} 0x2010 8 (Kraken.label! "resolver").toInt) 0x2018 8 0x123456,
    tpidrEL0 := 0x7000_0000 }

-- The TLS descriptor call sequences, unrelaxed: `blr x1` calls the descriptor's function.
#guard (runLinked ⸨prog|
  main:
    adrp x0, :tlsdesc:tv
    ldr x1, [x0, :tlsdesc_lo12:tv]
    add x0, x0, :tlsdesc_lo12:tv
    blr x1
    mrs x1, tpidr_el0
    add x0, x1, x0
    b done
  resolver:
    ldr x0, [x0, #8]
    ret
  done: ⸩ tlsdescData).map (·.regs.X0) == some 0x7012_3456
#guard (runLinked ⸨prog|
  main:
    ldr x1, :tlsdesc:tv
    adr x0, :tlsdesc:tv
    blr x1
    mrs x1, tpidr_el0
    add x0, x1, x0
    b done
  resolver:
    ldr x0, [x0, #8]
    ret
  done: ⸩ tlsdescData).map (·.regs.X0) == some 0x7012_3456

private def localExec : Program := ⸨prog|
  mrs x1, tpidr_el0
  add x0, x1, :tprel_hi12:tv, lsl #12
  add x0, x0, :tprel_lo12_nc:tv ⸩

-- A proof assumes what it needs about the values that the linker supplies.
example [SymbolResolver] (h : symbol? .tprel "tv" = some 0x123456) [Kraken.WellFormedLayout localExec] :
    FragmentSpec localExec (fun _ => True) fun s s' => s'.regs.X0 = s.tpidrEL0 + 0x123456 := by
  intro s _
  kprologue localExec with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) [h]
  rw [UInt64.add_assoc]
  rfl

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

/-! ### Pointer authentication

`testPAC` stands in for the PAC algorithm, and `linux` for a Linux process: instruction TBI in the
lower range, 48-bit addresses in both, both keys enabled. The expected values below come from a
transcription of the Arm ARM pseudocode (`AddPAC`, `Auth`) that does not share code with
`PAuth.addPAC` and `PAuth.authenticate`. -/

private def linux (level : PAuthLevel) : PAuth where
  level
  constPACField := false
  keyA := 0x0123456789abcdeffedcba9876543210
  keyB := 0x0f1e2d3c4b5a69788796a5b4c3d2e1f0
  enableA := true
  enableB := true
  lower := ⟨true, 48⟩
  upper := ⟨false, 48⟩

/-- Runs one instruction from `x30` and `sp` under `pauth`. -/
private def run (op : Operation .W64) (pauth : Option PAuth) (x30 : UInt64) (sp : UInt64 := 0x1000) :
    Effects :=
  letI : Labels := ⟨fun _ => none⟩
  Operation.interp op ⟨0, 4⟩ { regs := { X30 := x30, SP := sp }, pauth }
    (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)

/-- What `run` did: continued at `pc` with `x30`, or raised an exception. -/
private inductive Outcome
  | ok (x30 : UInt64) (pc : Int64)
  | pacFail
  | undefined
  | other
  deriving BEq

private def outcome : Effects → Outcome
  | .done st => .ok st.data.regs.X30 st.pc
  | .pac_fail => .pacFail
  | .invalid_opcode => .undefined
  | _ => .other

/-! Without FEAT_PAuth, the hints are `nop`s. -/

#guard [Operation.BTI none, .BTI (some .C), .BTI (some .J), .BTI (some .JC), .PACISP .A, .PACISP .B,
    .AUTISP .A, .AUTISP .B].all fun op =>
  let s : MachineData := { regs := { X30 := 0xdeadbeef00000000, SP := 0x1000 } }
  match (letI : Labels := ⟨fun _ => none⟩
      Operation.interp (w := .W64) op ⟨0, 4⟩ s (fun st => .done ⟨st, 4⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data == s && st.pc == 4
  | _ => false

/-! With FEAT_PAuth, `paciasp` and `pacibsp` insert the PAC of `x30` and `sp` under key A or B, which
`autiasp` and `autibsp` check and remove. -/

#guard outcome (run (.PACISP .A) (linux .PAuth2) 0x401234) == .ok 0x000e000000401234 4
#guard outcome (run (.PACISP .B) (linux .PAuth2) 0x401234) == .ok 0x0028000000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth2) 0x000e000000401234) == .ok 0x401234 4
#guard outcome (run (.AUTISP .B) (linux .PAuth2) 0x0028000000401234) == .ok 0x401234 4

/-! In the upper address range (bit 55 set, here without TBI), the PAC also fills bits 63 to 56. -/

#guard outcome (run (.PACISP .A) (linux .PAuth2) 0xffff800000401234) == .ok 0x5782800000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth2) 0x5782800000401234) == .ok 0xffff800000401234 4

/-! Without FEAT_PAuth2, signing a pointer whose extension bits are not all equal inverts bit 54 of its
PAC (`0x0e` becomes `0x4e` in bits 54 to 48). -/

#guard outcome (run (.PACISP .A) (linux .PAuth) 0x0001000000401234) == .ok 0x004e000000401234 4

/-! A disabled key (`SCTLR_EL1.EnIA = 0`) neither signs nor authenticates. -/

#guard outcome (run (.PACISP .A) (some { linux .FPAC with enableA := false }) 0x401234) == .ok 0x401234 4
#guard outcome (run (.AUTISP .A) (some { linux .FPAC with enableA := false }) 0x000e000000401234) ==
  .ok 0x000e000000401234 4

/-! Authenticating with another `sp` than the one signed with fails. Without FEAT_FPAC it writes a
corrupted pointer and continues: FEAT_PAuth puts the error code `key:NOT(key)` in bits 54 and 53,
FEAT_PAuth2 leaves the two PACs XORed in the PAC field. With FEAT_FPAC it raises a PAC Fail
exception. -/

#guard outcome (run (.AUTISP .A) (linux .PAuth) 0x000e000000401234 0x1010) == .ok 0x0020000000401234 4
#guard outcome (run (.AUTISP .B) (linux .PAuth) 0x0028000000401234 0x1010) == .ok 0x0040000000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth2) 0x000e000000401234 0x1010) == .ok 0x0076000000401234 4
#guard outcome (run (.AUTISP .A) (linux .FPAC) 0x000e000000401234 0x1010) == .pacFail
#guard outcome (run (.AUTISP .B) (linux .FPACCombine) 0x0028000000401234 0x1010) == .pacFail

/-! Without TBI (the upper range of `linux`), FEAT_PAuth puts the error code in bits 62 and 61. -/

#guard outcome (run (.PACISP .A) (linux .PAuth) 0xffff800000401234) == .ok 0xa8fd800000401234 4
#guard outcome (run (.AUTISP .A) (linux .PAuth) 0xa8fd800000401234 0x1010) == .ok 0xbfff800000401234 4
#guard outcome (run (.PACISP .B) (linux .PAuth) 0xffff800000401234) == .ok 0x12c0800000401234 4
#guard outcome (run (.AUTISP .B) (linux .PAuth) 0x12c0800000401234 0x1010) == .ok 0xdfff800000401234 4

/-- `linux` with other address ranges and FEAT_CONSTPACFIELD. -/
private def ranges (level : PAuthLevel) (constPACField : Bool) (lower upper : PAuthRange) : PAuth :=
  { linux level with constPACField, lower, upper }

/-! Without TBI in either range, bit 63 selects the range that a pointer is signed for, unless
FEAT_PAuth2 and FEAT_CONSTPACFIELD make it bit 55. With 40-bit addresses in the upper range and
48-bit ones in the lower, `0x8000000000401234` gets a PAC in bits 54 to 40 and bit 55 set, or a PAC
in bits 54 to 48 and bit 55 clear. FEAT_CONSTPACFIELD has no effect without FEAT_PAuth2. -/

#guard outcome (run (.PACISP .A) (ranges .PAuth2 false ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0xc5a96c0000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth2 true ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0x420e000000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth false ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0x05a96c0000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth true ⟨false, 48⟩ ⟨false, 40⟩) 0x8000000000401234) ==
  .ok 0x05a96c0000401234 4

/-! Each range has its own bottom PAC bit, here 48 in the lower range and 40 in the upper. -/

#guard outcome (run (.PACISP .A) (ranges .PAuth2 false ⟨true, 48⟩ ⟨false, 40⟩) 0xffffff0000401234) ==
  .ok 0xbad6930000401234 4
#guard outcome (run (.AUTISP .A) (ranges .PAuth2 false ⟨true, 48⟩ ⟨false, 40⟩) 0xbad6930000401234) ==
  .ok 0xffffff0000401234 4
#guard outcome (run (.PACISP .A) (ranges .PAuth2 false ⟨true, 48⟩ ⟨false, 40⟩) 0x401234) ==
  .ok 0x000e000000401234 4

/-! With FEAT_PAuth, `paciasp` then `autiasp` (or the key B pair) with the same `sp` give back a
canonical `x30`. -/

example [Labels] [PACFunction] (s : MachineData) (pa : PAuth) (key : PACKey) (p : Std.Rco Int64)
    (hpa : s.pauth = some pa) (hx30 : pa.Canonical s.regs.X30.toBitVec)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Operation.interp (.PACISP key) p s (fun s' => Operation.interp (.AUTISP key) p s' next jmp) jmp =
      next s := by
  simp only [Operation.interp, hpa, Reg64s.getRegOrZr, Reg64s.getRegOrSp, RegOrZr.base, RegOrSp.base,
    Reg64s.getRegOrZr64, Reg64s.getRegOrSp64, Reg64s.getXReg, BitVec.take, BitVec.extractLsb'_eq_self,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
    UInt64.toBitVec_ofBitVec, PAuth.auth_sign pa key false hx30, UInt64.ofBitVec_toBitVec]
  cases s
  subst hpa
  rfl

/-! `retaa` and `retab` authenticate `x30` like `autiasp` and `autibsp`, and return to the result,
leaving `x30` signed. -/

#guard outcome (run (.RETA .A) (linux .FPACCombine) 0x000e000000401234) == .ok 0x000e000000401234 0x401234
#guard outcome (run (.RETA .B) (linux .FPACCombine) 0x0028000000401234) == .ok 0x0028000000401234 0x401234

/-! A failed `retaa` raises a PAC Fail exception only with FEAT_FPACCOMBINE. Otherwise it returns to
the corrupted pointer, even with FEAT_FPAC. -/

#guard outcome (run (.RETA .A) (linux .FPACCombine) 0x000e000000401234 0x1010) == .pacFail
#guard outcome (run (.RETA .A) (linux .FPAC) 0x000e000000401234 0x1010) ==
  .ok 0x000e000000401234 0x0076000000401234
#guard outcome (run (.RETA .A) (linux .PAuth) 0x000e000000401234 0x1010) ==
  .ok 0x000e000000401234 0x0020000000401234

/-! `retaa` branches through `AArch64_BranchAddr`, which removes a top-byte tag where TBI applies
(the lower range of `linux`), but not elsewhere (its upper range). -/

#guard outcome (run (.RETA .A) (linux .FPACCombine) 0xab26000000401234) ==
  .ok 0xab26000000401234 0x401234
#guard outcome (run (.RETA .A) (linux .FPACCombine) 0x5782800000401234) ==
  .ok 0x5782800000401234 0xffff800000401234

/-! With key A disabled, `retaa` returns to `x30` itself, after `AArch64_BranchAddr`: an upper-range
address keeps its top byte without TBI, and gets copies of bit 55 there with it. -/

#guard outcome (run (.RETA .A) (some { linux .FPACCombine with enableA := false }) 0xab80000000401234) ==
  .ok 0xab80000000401234 0xab80000000401234
#guard outcome (run (.RETA .A)
    (some { linux .FPACCombine with enableA := false, upper := ⟨true, 48⟩ }) 0xab80000000401234) ==
  .ok 0xab80000000401234 0xff80000000401234

/-! Without FEAT_PAuth, `retaa` and `retab` are undefined. -/

#guard [PACKey.A, .B].all fun key => outcome (run (.RETA key) none 0x401234) == .undefined

/-! With FEAT_PAuth, `paciasp` then `retaa` (or `pacibsp` then `retab`) with the same `sp` returns to
`x30` without its tag, and `x30` keeps its signed value. -/

example [Labels] [PACFunction] (s : MachineData) (pa : PAuth) (key : PACKey) (p : Std.Rco Int64)
    (hpa : s.pauth = some pa) (hx30 : pa.Canonical s.regs.X30.toBitVec)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    Operation.interp (.PACISP key) p s (fun s' => Operation.interp (.RETA key) p s' next jmp) jmp =
      jmp (Int64.ofInt (pa.branchAddr s.regs.X30.toBitVec).signed)
        { s with regs := s.regs.setXReg .X30 (pa.sign key s.regs.X30.toBitVec s.regs.SP.toBitVec) } := by
  simp only [Operation.interp, hpa, Reg64s.getRegOrZr, Reg64s.getRegOrSp, RegOrZr.base, RegOrSp.base,
    Reg64s.getRegOrZr64, Reg64s.getRegOrSp64, Reg64s.getXReg, BitVec.take, BitVec.extractLsb'_eq_self,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
    UInt64.toBitVec_ofBitVec, PAuth.auth_sign pa key true hx30]
