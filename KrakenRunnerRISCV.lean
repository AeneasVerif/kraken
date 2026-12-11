module

/-
KrakenRunnerRISCV - Run RISC-V (RV64IM / RV32IM) assembly instructions through Kraken Semantics
and obtain results as JSON.

Usage: krakenrunner_riscv [--rv32] <assembly.S> [init_regs.json]
       krakenrunner_riscv --generate < request.json         (random deterministic sequences)
       krakenrunner_riscv --batch < sequences.json          (predict final states for JSON array)
-/

import Kraken.RISCV.Parser
import Kraken.RISCV.Print
import Kraken.RISCV.Semantics
import Kraken.Fuzzer
meta import Kraken.Fuzzer

open Lean Kraken.Fuzzer Kraken.RISCV

structure StateSummary where
  regs : List (String × UInt64)

instance : ToJson StateSummary where
  toJson s :=
    let regs := s.regs.map (fun (k, v) => (k, Json.num v.toNat))
    Json.mkObj [
      ("regs", Json.mkObj regs),
      ("flags", Json.mkObj [])
    ]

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

-- Stack at a 16B/256B-aligned address fitting cleanly in both RV32 and RV64 QEMU guest space.
def stackLocationNat : Nat := 0xcafe200

def initData (w : Nat) : MachineData w :=
  let sp := BitVec.ofNat w stackLocationNat
  { regs := { X2 := sp }, dmem := initStack sp }

def parseInitRegs (w : Nat) (jsonStr : String) : Except String (RegFile w) := do
  let json ← Json.parse jsonStr
  let getVal (k : String) (d : Nat := 0) : BitVec w :=
    match json.getObjValAs? Nat k with
    | .ok v => BitVec.ofNat w v
    | .error _ => BitVec.ofNat w d
  return {
    X1  := getVal "x1",  X2  := getVal "x2" stackLocationNat, X3  := getVal "x3",
    X4  := getVal "x4",  X5  := getVal "x5",  X6  := getVal "x6",  X7  := getVal "x7",
    X8  := getVal "x8",  X9  := getVal "x9",  X10 := getVal "x10", X11 := getVal "x11",
    X12 := getVal "x12", X13 := getVal "x13", X14 := getVal "x14", X15 := getVal "x15",
    X16 := getVal "x16", X17 := getVal "x17", X18 := getVal "x18", X19 := getVal "x19",
    X20 := getVal "x20", X21 := getVal "x21", X22 := getVal "x22", X23 := getVal "x23",
    X24 := getVal "x24", X25 := getVal "x25", X26 := getVal "x26", X27 := getVal "x27",
    X28 := getVal "x28", X29 := getVal "x29", X30 := getVal "x30", X31 := getVal "x31"
  }

def runKraken (cfg : Config) (asmCode : String) (initRegs : RegFile cfg.bits := (initData cfg.bits).regs)
    : IO (Except String (MachineState cfg.bits)) := do
  try
    let stripped := Kraken.RISCV.Parser.stripRiscvDirectives (_start ++ ":\n" ++ asmCode ++ "\n" ++ _end ++ ":\n")
    let prog ← Kraken.RISCV.Parser.parse stripped
    let exe := Program.fakeLayout prog
    let some start := exe.labels.label? _start
      | return .error s!"Missing start label {_start}"
    let endPc := exe.labels.label? _end
    let sp := BitVec.ofNat cfg.bits stackLocationNat
    let initState : MachineState cfg.bits := ⟨{ regs := initRegs, dmem := initStack sp }, start⟩
    return exe.eval cfg initState (fun s => some s.pc == endPc)
  catch e =>
    return .error e.toString

/-! ## Fuzzer instantiation (RV64IM / RV32IM) -/

-- RISC-V has no condition flags register.
instance : StatusFlagBits Unit where
  numBits := 0
  toBits _ := 0
  ofBits _ := ()

instance : Gen Reg := ⟨gen_ctors% Reg⟩
instance : Gen Nat := ⟨oneOf #[nextNat 16, nextNat 32, nextNat 64]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 6, 8, 12, 20]⟩
instance : Gen ConstExpr := ⟨.int64 <$> gen⟩
-- Restrict FENCE pred/succ masks to nonzero 1..15 (accepted by GNU as / Clang).
instance : Gen (BitVec 4) := ⟨(fun n => BitVec.ofNat 4 (n + 1)) <$> nextNat 15⟩
-- Generate 1/2/4/8-byte-aligned stack offsets in [-800, -8] as well as arbitrary MemExprs.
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

def runAssembler (rv32 : Bool := false) (path : System.FilePath) : IO IO.Process.Output := do
  let searchPath := ((← IO.getEnv "PATH").getD "").splitOn ":"
  let march := if rv32 then "rv32g" else "rv64g"
  let mabi := if rv32 then "ilp32d" else "lp64d"
  let target := if rv32 then "riscv32-linux-gnu" else "riscv64-linux-gnu"
  let clangArgs := #[s!"--target={target}", s!"-march={march}", s!"-mabi={mabi}",
    "-c", "-x", "assembler", "-ferror-limit=0"]
  let asCandidates :=
    if rv32 then
      #[("riscv32-linux-gnu-as", #[s!"-march={march}", s!"-mabi={mabi}"]),
        ("riscv32-unknown-elf-as", #[s!"-march={march}", s!"-mabi={mabi}"]),
        ("riscv64-linux-gnu-as", #[s!"-march={march}", s!"-mabi={mabi}"]),
        ("riscv64-unknown-elf-as", #[s!"-march={march}", s!"-mabi={mabi}"])]
    else
      #[("riscv64-linux-gnu-as", #[s!"-march={march}", s!"-mabi={mabi}"]),
        ("riscv64-unknown-elf-as", #[s!"-march={march}", s!"-mabi={mabi}"])]
  let candidates := asCandidates ++ #[
    ("clang", clangArgs),
    ("clang-19", clangArgs),
    ("clang-18", clangArgs),
    ("clang-17", clangArgs),
    ("clang-16", clangArgs)
  ]
  for (cmd, args) in candidates do
    if ← searchPath.anyM fun dir => (System.FilePath.mk dir / cmd).pathExists then
      return ← IO.Process.output { cmd, args := args ++ #["-o", "/dev/null", path.toString] }
  throw (.userError "no RISC-V assembler found")

/-- Seedable registers: all GPRs except `x0` (hardwired zero) and `x2` (`sp`). -/
private def seedRegs : Array Reg := #[
  .x1,  .x3,  .x4,  .x5,  .x6,  .x7,  .x8,  .x9,  .x10, .x11,
  .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
  .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31
]

/-- Seed a non-`x0`/non-`sp` register with boundary or full-width random values (including negative
    and bit-31-set values), and occasionally store the seeded value onto the mapped stack `[-800, -8]`. -/
def genSeed (rv32 : Bool := false) : GenM String := do
  let r := Kraken.RISCV.Print.reg (← pick seedRegs)
  let init ←
    if rv32 then
      oneOf #[
        pure s!"addi {r}, x0, 0",
        pure s!"addi {r}, x0, -1",
        pure s!"lui {r}, 524288",                        -- 0x80000000 (INT32_MIN)
        pure s!"lui {r}, 524288\naddi {r}, {r}, -1",     -- 0x7fffffff (INT32_MAX)
        do
          let hi ← nextNat (1 <<< 20)
          let lo ← nextNat 4096
          let loSigned : Int := if lo < 2048 then lo else Int.ofNat lo - 4096
          return s!"lui {r}, {hi}\naddi {r}, {r}, {loSigned}"
      ]
    else
      oneOf #[
        pure s!"addi {r}, x0, 0",
        pure s!"addi {r}, x0, -1",
        pure s!"addi {r}, x0, 1\nslli {r}, {r}, 63",               -- INT64_MIN
        pure s!"addi {r}, x0, 1\nslli {r}, {r}, 63\naddi {r}, {r}, -1", -- INT64_MAX
        pure s!"lui {r}, 524288",                                  -- 0xffffffff80000000 (-2^31)
        pure s!"addi {r}, x0, 1\nslli {r}, {r}, 31",               -- +0x80000000
        do
          let hi ← nextNat (1 <<< 20)
          let lo ← nextNat 4096
          let loSigned : Int := if lo < 2048 then lo else Int.ofNat lo - 4096
          let sh ← pick #[0, 16, 32, 48]
          let lo2 ← nextNat 4096
          let lo2Signed : Int := if lo2 < 2048 then lo2 else Int.ofNat lo2 - 4096
          return s!"lui {r}, {hi}\naddi {r}, {r}, {loSigned}\nslli {r}, {r}, {sh}\naddi {r}, {r}, {lo2Signed}"
      ]
  if ← pick #[true, false] then
    return init
  let off : Int := -8 * ((← nextNat 100) + 1)
  let storeOp := if rv32 then "sw" else "sd"
  return s!"{init}\n{storeOp} {r}, {off}(x2)"

def fuzzConfig (cfg : Config := .rv64im) : FuzzConfig (MachineData cfg.bits) Unit StateSummary where
  initData := initData cfg.bits
  getStatus _ := ()
  setStatus s _ := s
  parseSteps asmCode := do
    let .ok prog ← (Kraken.RISCV.Parser.parse asmCode).toBaseIO | failure
    let exe := Program.fakeLayout prog
    let := exe.labels
    return exe.withAddresses.map fun d : Kraken.Addressable Directive =>
      { d with directive := fun s p h =>
          let e := d.directive.interp cfg s p (fun s => .done ⟨s, p.upper⟩)
            (fun _ _ => .unimplemented "jump")
          (e.run h).toOption.map fun st => (st.data, e.deterministic) }
  summarize := summarize
  genInstr := Kraken.RISCV.Print.instr <$> gen
  runAssembler := runAssembler (cfg.xlen == .RV32)
  genSeed := genSeed (cfg.xlen == .RV32)
  defineAllFlagsInstr := "addi x0, x0, 0"

private def runCli (cfg : Config) (asmPath : String) (initJson? : Option String) : IO UInt32 := do
  let asmCode ← IO.FS.readFile asmPath
  let mut initRegs : RegFile cfg.bits := (initData cfg.bits).regs
  if let some jsonPath := initJson? then
    let jsonStr ← IO.FS.readFile jsonPath
    match parseInitRegs cfg.bits jsonStr with
    | .ok regs => initRegs := regs
    | .error e =>
        IO.eprintln s!"Failed to parse init json: {e}"
        return 1
  match ← runKraken cfg asmCode initRegs with
  | .ok { data, .. } =>
      IO.println (toJson (summarize data)).compress
      return 0
  | .error e =>
      IO.eprintln s!"Kraken Semantic Error: {e}"
      return 1

public def main (args : List String) : IO UInt32 := do
  match args with
  | "--rv32" :: rest =>
      if let some code ← (fuzzConfig .rv32im).handleCli? rest then return code
      match rest with
      | asmPath :: r => runCli .rv32im asmPath r[0]?
      | [] =>
          IO.eprintln "Usage: krakenrunner_riscv [--rv32|--rv64] <assembly.S> [init_regs.json]"
          return 1
  | "--rv64" :: rest =>
      if let some code ← (fuzzConfig .rv64im).handleCli? rest then return code
      match rest with
      | asmPath :: r => runCli .rv64im asmPath r[0]?
      | [] =>
          IO.eprintln "Usage: krakenrunner_riscv [--rv32|--rv64] <assembly.S> [init_regs.json]"
          return 1
  | _ =>
      if let some code ← (fuzzConfig .rv64im).handleCli? args then return code
      match args with
      | asmPath :: r => runCli .rv64im asmPath r[0]?
      | [] =>
          IO.eprintln "Usage: krakenrunner_riscv [--rv32|--rv64] <assembly.S> [init_regs.json]"
          return 1
