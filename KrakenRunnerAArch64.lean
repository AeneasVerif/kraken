module

/-
KrakenRunnerAArch64 - Run AArch64 assembly instructions through Kraken Semantics and obtain results
as JSON.

Usage: krakenrunner_aarch64 <assembly.S> [init_regs.json]
       krakenrunner_aarch64 --generate < request.json  (random deterministic sequences)
       krakenrunner_aarch64 --batch < sequences.json   (predict final states for sequence array)
-/

import Kraken.AArch64.Parser
import Kraken.AArch64.Print
import Kraken.AArch64.Semantics
import Kraken.Fuzzer
meta import Kraken.Fuzzer
import Kraken.RunnerKit

open Lean Kraken.Fuzzer Kraken.RunnerKit Kraken.AArch64

def summarize (s : MachineData) : StateSummary :=
  let r := s.regs
  let f := s.status
  { regs := [("x0", r.X0), ("x1", r.X1), ("x2", r.X2), ("x3", r.X3),
             ("x4", r.X4), ("x5", r.X5), ("x6", r.X6), ("x7", r.X7),
             ("x8", r.X8), ("x9", r.X9), ("x10", r.X10), ("x11", r.X11),
             ("x12", r.X12), ("x13", r.X13), ("x14", r.X14), ("x15", r.X15),
             ("x16", r.X16), ("x17", r.X17), ("x18", r.X18), ("x19", r.X19),
             ("x20", r.X20), ("x21", r.X21), ("x22", r.X22), ("x23", r.X23),
             ("x24", r.X24), ("x25", r.X25), ("x26", r.X26), ("x27", r.X27),
             ("x28", r.X28), ("x29", r.X29), ("x30", r.X30), ("sp", r.SP)],
    flags := [("n", f.n), ("z", f.z), ("c", f.c), ("v", f.v)] }

def stackLocation : UInt64 := 0xcafe200
def initData : MachineData := { regs := { SP := stackLocation }, dmem := initStack stackLocation }

def parseInitRegs (jsonStr : String) : Except String Reg64s :=
  parseInitRegsWith jsonStr fun get =>
    let u (k : String) (d : UInt64 := 0) : UInt64 := (get k d.toNat).toUInt64
    { X0 := u "x0",   X1 := u "x1",   X2 := u "x2",   X3 := u "x3",
      X4 := u "x4",   X5 := u "x5",   X6 := u "x6",   X7 := u "x7",
      X8 := u "x8",   X9 := u "x9",   X10 := u "x10", X11 := u "x11",
      X12 := u "x12", X13 := u "x13", X14 := u "x14", X15 := u "x15",
      X16 := u "x16", X17 := u "x17", X18 := u "x18", X19 := u "x19",
      X20 := u "x20", X21 := u "x21", X22 := u "x22", X23 := u "x23",
      X24 := u "x24", X25 := u "x25", X26 := u "x26", X27 := u "x27",
      X28 := u "x28", X29 := u "x29", X30 := u "x30", SP := u "sp" stackLocation }

def runKraken (asmCode : String) (initRegs : Reg64s := initData.regs)
    : IO (Except String MachineState) :=
  runWrappedExe Kraken.AArch64.Parser.parse Program.fakeLayout Executable.eval
    { regs := initRegs, dmem := initStack stackLocation } asmCode Kraken.Parser.stripDirectives

/-! ## Fuzzer instantiation -/

instance : StatusFlagBits StatusFlags where
  numBits := 4
  toBits f := f.n.toNat ||| f.z.toNat <<< 1 ||| f.c.toNat <<< 2 ||| f.v.toNat <<< 3
  ofBits := Kraken.NondetSupportingType.from_hash

instance {w} : CoeOut (Operation w) Instr := ⟨(⟨w, ·⟩)⟩

instance : Gen RegWidth := ⟨gen_ctors% RegWidth⟩
instance : Gen XReg := ⟨gen_ctors% XReg⟩
instance : Gen XRegOrSp := ⟨gen_ctors% XRegOrSp⟩
instance : Gen XRegOrXzr := ⟨gen_ctors% XRegOrXzr⟩
instance {w} : Gen (RegOrSp w) := ⟨(.low · w) <$> gen⟩
instance {w} : Gen (RegOrZr w) := ⟨(.low · w) <$> gen⟩
instance : Gen RegOrSpW := ⟨gen_ctors% RegOrSpW⟩
instance : Gen RegOrZrW := ⟨gen_ctors% RegOrZrW⟩
instance : Gen ExtendType := ⟨gen_ctors% ExtendType⟩
instance : Gen MemExtendType := ⟨gen_ctors% MemExtendType⟩
instance : Gen ExtendAmount := ⟨gen_ctors% ExtendAmount⟩
instance : Gen MemExtendAmount := ⟨gen_ctors% MemExtendAmount⟩
instance : Gen ShiftType := ⟨gen_ctors% ShiftType⟩
instance : Gen ImmShift := ⟨gen_ctors% ImmShift⟩
instance {w} : Gen (MovShift w) where gen := match w with
  | .W32 => pick #[.LSL0, .LSL16] | .W64 => pick #[.LSL0, .LSL16, .LSL32, .LSL48]
instance : Gen Index := ⟨gen_ctors% Index⟩
instance : Gen Extend := ⟨gen_ctors% Extend⟩
instance : Gen MemExtend := ⟨gen_ctors% MemExtend⟩
instance : Gen ExtRegExpr := ⟨gen_ctors% ExtRegExpr⟩
instance : Gen MemExtRegExpr := ⟨gen_ctors% MemExtRegExpr⟩
instance : Gen CondCode := ⟨gen_ctors% CondCode⟩
instance : Gen PrefetchOp := ⟨gen_ctors% PrefetchOp⟩
instance : Gen BarrierOp := ⟨gen_ctors% BarrierOp⟩

-- Bit positions, bitfield bounds and condition flags are in 0..63.
instance : Gen Nat := ⟨oneOf #[nextNat 16, nextNat 32, nextNat 64]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 6, 8, 12, 16, 32, 64]⟩
instance : Gen ConstExpr := ⟨.int64 <$> gen⟩
instance : Gen ImmExpr := ⟨gen_ctors% ImmExpr⟩
instance {w} : Gen (ShiftRegExpr w) := ⟨gen_ctors% ShiftRegExpr⟩
instance : Gen ImmAddrExpr := ⟨gen_ctors% ImmAddrExpr⟩
instance : Gen AddrOff := ⟨gen_ctors% AddrOff⟩
instance : Gen AddrExpr := ⟨oneOf #[gen_ctors% AddrExpr, do
  let off : Int := (← pick #[-16, -8, -4, -2, -1, 4, 8, 16]) * (← nextNat 16)
  return { base := .SP, off := .imm { imm := .int64 (.ofInt off), index := ← gen } }]⟩
instance : Gen UnscaledAddrExpr := ⟨oneOf #[gen_ctors% UnscaledAddrExpr,
  return { base := .SP, imm := .int64 (.ofInt ((← nextNat 512) - 256)) }]⟩
instance : Gen LitAddrExpr := ⟨gen_ctors% LitAddrExpr⟩
instance : Gen LitPoolExpr := ⟨gen_ctors% LitPoolExpr⟩
instance : Gen Kraken.AArch64.Literal := ⟨gen_ctors% Kraken.AArch64.Literal⟩
instance : Gen AddrOrLit := ⟨gen_ctors% AddrOrLit⟩
instance : Gen ExtOrImmReg := ⟨gen_ctors% ExtOrImmReg⟩
instance : Gen Instr := ⟨gen_ctors% Operation⟩

def runAssembler : System.FilePath → IO IO.Process.Output :=
  runFirstAssembler "AArch64" (
    #[("aarch64-linux-gnu-as", #[]), ("aarch64-none-elf-as", #[])] ++
    clangCandidates #["--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-ferror-limit=0"])

def genSeed : GenM String := do
  let r := Kraken.AArch64.Print.xreg .W64 (← gen)
  let ldr := s!"ldr {r}, ={← nextNat (2 ^ 64)}"
  if ← pick #[true, false] then return ldr
  return s!"{ldr}\nstr {r}, [sp, #-16]!"

def fuzzConfig : FuzzConfig MachineData StatusFlags StateSummary where
  initData := initData
  getStatus := (·.status)
  setStatus s status := { s with status }
  parseSteps := parseStepsWith Kraken.AArch64.Parser.parse Program.fakeLayout Directive.interp
  summarize := summarize
  genInstr := Kraken.AArch64.Print.instr <$> gen
  runAssembler := runAssembler
  genSeed := genSeed
  defineAllFlagsInstr := "adds x0, x0, x0"

public def main (args : List String) : IO UInt32 :=
  runRunnerMain fuzzConfig initData.regs (some parseInitRegs) (fun asm regs => runKraken asm regs) args
