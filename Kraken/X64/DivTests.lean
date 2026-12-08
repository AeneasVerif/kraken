module

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel
import Kraken.X64.ProcSpec
meta import Kraken.X64.ProcSpec

private def div32 : Instr := .regular .W64 .W32 (.div (.low .rsi .W32))
private def div64 : Instr := .regular .W64 .W64 (.div (.low .rsi .W64))

example : ⸨instr| divl %esi ⸩ = div32 := rfl
example : ⸨instr| divq %rsi ⸩ = div64 := rfl
example : ⸨instr| div %esi ⸩ = div32 := rfl
example : ⸨instr| div %rsi ⸩ = div64 := rfl

#guard Kraken.X64.ATT.instr div32 == "divl %esi"
#guard Kraken.X64.ATT.instr div64 == "divq %rsi"
#guard toString div32 == "div esi"
#guard toString div64 == "div rsi"

run_meta do
  for text in ["divl %esi", "divq %rsi", "div %esi", "div %rsi"] do
    let p ← Kraken.X64.Parser.Meta.parse text
    assert! (← Kraken.X64.Parser.Meta.parse (Kraken.X64.toATT p)) == p
  for text in ["divq (%rsi)", "div %ax", "divw %si", "divb %al", "divq %esi", "divl %rsi"] do
    let accepted ← try
      let _ ← Kraken.X64.Parser.Meta.parse text
      pure true
    catch _ => pure false
    assert! !accepted

private def singleInstr (instr : Instr) (size : Nat) : Executable :=
  ⟨0x400000, [⟨.instr instr, size⟩]⟩

private theorem singleInstr_step (instr : Instr) (size : Nat) (s : MachineData) :
    (singleInstr instr size).step ⟨s, 0x400000⟩ .done =
      @Instr.interp (singleInstr instr size).labels instr s ⟨0x400000, 0x400000 + .ofNat size⟩
        (fun next => .done ⟨next, 0x400000 + .ofNat size⟩)
        (fun pc next => .done ⟨next, pc⟩) := by
  simp [singleInstr, Executable.step, Kraken.Executable.directivesAtAddress,
    Kraken.Executable.withAddresses.eq_1, Kraken.Executable.withAddresses.eq_2,
    List.takeWhile, Directives.interp, Directive.interp]

private def divide32 : Executable := singleInstr div32 2
private def divide64 : Executable := singleInstr div64 3

private def input32 : MachineData :=
  { regs := { rax := 0x1111111100000001, rdx := 0x2222222200000001, rsi := 0x3333333300000002 }
    status := .mk true false true false true false
    df := true
    dmem := (List.replicate 16 0x42).At 0x500000 }

example (post : MachineState → Prop) :
    step1 divide32 ⟨input32, 0x400000⟩ post ↔
      ∀ flags : StatusFlags,
        post ⟨{ input32 with
                regs := { input32.regs with rax := 0x80000000, rdx := 1 }
                status := flags }, 0x400002⟩ := by
  simp only [step1, divide32, singleInstr_step]
  rfl

private def fullDividend : MachineData :=
  { input32 with
    regs := { rax := 0xffffffffffffffff, rdx := 0xfffffffffffffffe, rsi := 0xffffffffffffffff } }

example (post : MachineState → Prop) :
    step1 divide64 ⟨fullDividend, 0x400000⟩ post ↔
      ∀ flags : StatusFlags, post ⟨{ fullDividend with status := flags }, 0x400003⟩ := by
  simp only [step1, divide64, singleInstr_step]
  rfl

private def eaxDivisor : Executable :=
  singleInstr (.regular .W64 .W32 (.div (.low .rax .W32))) 2

private def eaxInput : MachineData :=
  { input32 with regs := { input32.regs with rax := 0x1111111100000003 } }

example (post : MachineState → Prop) :
    step1 eaxDivisor ⟨eaxInput, 0x400000⟩ post ↔
      ∀ flags : StatusFlags,
        post ⟨{ eaxInput with
                regs := { eaxInput.regs with rax := 0x55555556, rdx := 1 }
                status := flags }, 0x400002⟩ := by
  simp only [step1, eaxDivisor, singleInstr_step]
  rfl

private def zero32 : MachineData :=
  { input32 with regs := { input32.regs with rsi := 0x3333333300000000 } }

private def overflow32 : MachineData :=
  { input32 with regs := { input32.regs with rax := 0, rsi := 0x3333333300000001 } }

private def zero64 : MachineData :=
  { fullDividend with regs := { fullDividend.regs with rsi := 0, rdx := 0 } }

private def overflow64 : MachineData :=
  { fullDividend with regs := { fullDividend.regs with rax := 0, rsi := 1, rdx := 1 } }

private def faultAt (exe : Executable) (s : MachineData) : Effects :=
  match exe.step ⟨s, 0x400000⟩ .done with
  | .require_exec_access _ next => next ()
  | effect => effect

example : faultAt divide32 zero32 = .divide_error ⟨zero32, 0x400000⟩ := by
  simp only [faultAt, divide32, singleInstr_step]
  rfl

example : faultAt divide32 overflow32 = .divide_error ⟨overflow32, 0x400000⟩ := by
  simp only [faultAt, divide32, singleInstr_step]
  rfl

example : faultAt divide64 zero64 = .divide_error ⟨zero64, 0x400000⟩ := by
  simp only [faultAt, divide64, singleInstr_step]
  rfl

example : faultAt divide64 overflow64 = .divide_error ⟨overflow64, 0x400000⟩ := by
  simp only [faultAt, divide64, singleInstr_step]
  rfl

example : ¬ divide32.ProcSpec 0x400000 0x400002 (· = zero32) (fun _ _ => True) := by
  intro proc
  cases proc zero32 rfl with
  | done _ atReturn => exact (by decide : (0x400000 : Int64) ≠ 0x400002) atReturn.1
  | step _ _ fault _ =>
    simp only [step1, divide32, singleInstr_step] at fault
    exact fault

private def runDiv {w : Width} (op : Operation w) (regs : Reg64s) : Option Reg64s :=
  let : Kraken.Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ { regs } (fun s => .done ⟨s, 1⟩)
      (fun _ _ => .unimplemented "jump") with
  | @Effects.undefined _ .statusFlags k =>
    match k (.mk false false false false false false) with
    | .done st => some st.data.regs
    | _ => none
  | _ => none

private def divResultMatches (dividend divisor : Nat) : Option Reg64s → Bool
  | some regs => regs.rax.toNat * divisor + regs.rdx.toNat == dividend &&
      regs.rdx.toNat < divisor
  | none => false

#guard ([0x20000000, 0x20000001, 0x20000007, 0x20000008, 0x77ffffff, 0x78000000] : List Nat).all
  fun cursor => divResultMatches cursor 8 (runDiv (.div (.low .rsi .W32))
    { rax := UInt64.ofNat cursor, rsi := 8 })

#guard (List.range 76).all fun i =>
  let len := i + 21
  divResultMatches (2 ^ 62) len (runDiv (.div (.low .rsi .W64))
    { rax := 2 ^ 62, rsi := UInt64.ofNat len })
