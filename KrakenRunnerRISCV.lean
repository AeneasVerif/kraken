module

/-
KrakenRunnerRISCV - Run RISC-V (RV64IM / RV32IM) assembly instructions through Kraken Semantics
and obtain results as JSON.

Usage: krakenrunner_riscv [--rv32] <assembly.S> [init_regs.json]
       krakenrunner_riscv --generate < request.json  (random deterministic sequences)
       krakenrunner_riscv --batch < sequences.json   (predict final states for JSON array)
-/

import Kraken.RISCV.Parser
import Kraken.RISCV.Print
import Kraken.RISCV.Semantics
import Kraken.Fuzzer
meta import Kraken.Fuzzer
import Kraken.RunnerKit

open Lean Kraken.Fuzzer Kraken.RunnerKit Kraken.RISCV

def summarize {w : Nat} (s : MachineData w) : StateSummary :=
  let r := s.regs
  let toU (v : BitVec w) : UInt64 := UInt64.ofNat v.toNat
  { regs := [
      ("x0", 0),           ("x1", toU r.X1),   ("x2", toU r.X2),   ("x3", toU r.X3),
      ("x4", toU r.X4),    ("x5", toU r.X5),   ("x6", toU r.X6),   ("x7", toU r.X7),
      ("x8", toU r.X8),    ("x9", toU r.X9),   ("x10", toU r.X10), ("x11", toU r.X11),
      ("x12", toU r.X12),  ("x13", toU r.X13), ("x14", toU r.X14), ("x15", toU r.X15),
      ("x16", toU r.X16),  ("x17", toU r.X17), ("x18", toU r.X18), ("x19", toU r.X19),
      ("x20", toU r.X20),  ("x21", toU r.X21), ("x22", toU r.X22), ("x23", toU r.X23),
      ("x24", toU r.X24),  ("x25", toU r.X25), ("x26", toU r.X26), ("x27", toU r.X27),
      ("x28", toU r.X28),  ("x29", toU r.X29), ("x30", toU r.X30), ("x31", toU r.X31)
    ] }

def stackLocationNat : Nat := 0xcafe200

def initData (w : Nat) : MachineData w :=
  let sp := BitVec.ofNat w stackLocationNat
  { regs := { X2 := sp }, dmem := initStack sp }

def parseInitRegs (w : Nat) (jsonStr : String) : Except String (RegFile w) :=
  parseInitRegsWith jsonStr fun get =>
    let bv (k : String) (d : Nat := 0) : BitVec w := BitVec.ofNat w (get k d)
    { X1  := bv "x1",  X2  := bv "x2" stackLocationNat, X3  := bv "x3",
      X4  := bv "x4",  X5  := bv "x5",  X6  := bv "x6",  X7  := bv "x7",
      X8  := bv "x8",  X9  := bv "x9",  X10 := bv "x10", X11 := bv "x11",
      X12 := bv "x12", X13 := bv "x13", X14 := bv "x14", X15 := bv "x15",
      X16 := bv "x16", X17 := bv "x17", X18 := bv "x18", X19 := bv "x19",
      X20 := bv "x20", X21 := bv "x21", X22 := bv "x22", X23 := bv "x23",
      X24 := bv "x24", X25 := bv "x25", X26 := bv "x26", X27 := bv "x27",
      X28 := bv "x28", X29 := bv "x29", X30 := bv "x30", X31 := bv "x31" }

def runKraken (cfg : Config) (asmCode : String)
    (initRegs : RegFile cfg.bits := (initData cfg.bits).regs)
    : IO (Except String (MachineState cfg.bits)) :=
  runWrappedExe Kraken.RISCV.Parser.parse Program.fakeLayout (Executable.eval cfg)
    { regs := initRegs, dmem := initStack (BitVec.ofNat cfg.bits stackLocationNat) }
    asmCode Kraken.RISCV.Parser.stripRiscvDirectives

/-! ## Fuzzer instantiation (RV64IM / RV32IM) -/

instance : Gen Reg := ⟨gen_ctors% Reg⟩
instance : Gen Nat := ⟨oneOf #[nextNat 16, nextNat 32, nextNat 64]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 6, 8, 12, 20]⟩
instance : Gen ConstExpr := ⟨.int64 <$> gen⟩
instance : Gen (BitVec 4) := ⟨(fun n => BitVec.ofNat 4 (n + 1)) <$> nextNat 15⟩
instance : Gen MemExpr := ⟨oneOf #[
  gen_ctors% MemExpr,
  do let off : Int := -8 * ((← nextNat 100) + 1)
     return { base := .sp, offset := .int64 (.ofInt off) },
  do let off : Int := -4 * ((← nextNat 199) + 2)
     return { base := .sp, offset := .int64 (.ofInt off) },
  do let off : Int := -2 * ((← nextNat 397) + 4)
     return { base := .sp, offset := .int64 (.ofInt off) },
  do let off : Int := -((← nextNat 793) + 8)
     return { base := .sp, offset := .int64 (.ofInt off) }
]⟩
instance : Gen AmoOp := ⟨gen_ctors% AmoOp⟩
instance : Gen (BitVec 5) := ⟨BitVec.ofNat 5 <$> nextNat 32⟩
instance : Gen (BitVec 12) := ⟨BitVec.ofNat 12 <$> nextNat 4096⟩
instance : Gen Operation := ⟨gen_ctors% Operation⟩
instance : Gen Instr := ⟨Instr.mk <$> gen⟩

def runAssembler (rv32 : Bool := false) : System.FilePath → IO IO.Process.Output :=
  let march := if rv32 then "rv32g" else "rv64g"
  let mabi := if rv32 then "ilp32d" else "lp64d"
  let target := if rv32 then "riscv32-linux-gnu" else "riscv64-linux-gnu"
  let asFlags := #[s!"-march={march}", s!"-mabi={mabi}"]
  let asBins :=
    if rv32 then
      #["riscv32-linux-gnu-as", "riscv32-unknown-elf-as",
        "riscv64-linux-gnu-as", "riscv64-unknown-elf-as"]
    else
      #["riscv64-linux-gnu-as", "riscv64-unknown-elf-as"]
  runFirstAssembler "RISC-V" (
    asBins.map (·, asFlags) ++
    clangCandidates #[s!"--target={target}", s!"-march={march}", s!"-mabi={mabi}",
      "-c", "-x", "assembler", "-ferror-limit=0"])

private def seedRegs : Array Reg := #[
  .x1,  .x3,  .x4,  .x5,  .x6,  .x7,  .x8,  .x9,  .x10, .x11,
  .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
  .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31
]

def genSeed (rv32 : Bool := false) : GenM String := do
  let r := Kraken.RISCV.Print.reg (← pick seedRegs)
  let mkLo : GenM Int := do
    let lo ← nextNat 4096
    return if lo < 2048 then lo else Int.ofNat lo - 4096
  let init ←
    if rv32 then
      oneOf #[
        pure s!"addi {r}, x0, 0",
        pure s!"addi {r}, x0, -1",
        pure s!"lui {r}, 524288",
        pure s!"lui {r}, 524288\naddi {r}, {r}, -1",
        return s!"lui {r}, {← nextNat (1 <<< 20)}\naddi {r}, {r}, {← mkLo}"
      ]
    else
      oneOf #[
        pure s!"addi {r}, x0, 0",
        pure s!"addi {r}, x0, -1",
        pure s!"addi {r}, x0, 1\nslli {r}, {r}, 63",
        pure s!"addi {r}, x0, 1\nslli {r}, {r}, 63\naddi {r}, {r}, -1",
        pure s!"lui {r}, 524288",
        pure s!"addi {r}, x0, 1\nslli {r}, {r}, 31",
        return s!"lui {r}, {← nextNat (1 <<< 20)}\naddi {r}, {r}, {← mkLo}\nslli {r}, {r}, {← pick #[0, 16, 32, 48]}\naddi {r}, {r}, {← mkLo}"
      ]
  if ← pick #[true, false] then return init
  let off : Int := -8 * ((← nextNat 100) + 1)
  return s!"{init}\n{if rv32 then "sw" else "sd"} {r}, {off}(x2)"

def fuzzConfig (cfg : Config := .rv64im) : FuzzConfig (MachineData cfg.bits) Unit StateSummary where
  initData := initData cfg.bits
  getStatus _ := ()
  setStatus s _ := s
  parseSteps := parseStepsWith Kraken.RISCV.Parser.parse Program.fakeLayout (Directive.interp cfg)
  summarize := summarize
  genInstr := Kraken.RISCV.Print.instr <$> gen
  runAssembler := runAssembler (cfg.xlen == .RV32)
  genSeed := genSeed (cfg.xlen == .RV32)
  defineAllFlagsInstr := "addi x0, x0, 0"

private def runMode (cfg : Config) (args : List String) : IO UInt32 :=
  runRunnerMain (fuzzConfig cfg) (initData cfg.bits).regs (some (parseInitRegs cfg.bits))
    (fun asm regs => runKraken cfg asm regs) args
    (some "Usage: krakenrunner_riscv [--rv32|--rv64] <assembly.S> [init_regs.json]")

public def main : List String → IO UInt32
  | "--rv32" :: rest => runMode .rv32im rest
  | "--rv64" :: rest => runMode .rv64im rest
  | args => runMode .rv64im args
