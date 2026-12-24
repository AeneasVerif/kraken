module

/-
KrakenRunnerAArch64 - Run AArch64 assembly instructions through Kraken Semantics and obtain results as json.

Usage: krakenrunner_aarch64 <assembly.S> [init_regs.json]
       krakenrunner_aarch64 --generate < request.json         (random sequences that Kraken deems deterministic)
       krakenrunner_aarch64 --batch < sequences.json            (predict final states for a JSON array of sequences)

Arguments:
- assembly.S: Assembly source file
- init_regs.json: Optional JSON file providing initial register values

Output:
- Json formatted Machine state of Kraken after running the assembly.
-/

import Kraken.AArch64.Parser
import Kraken.AArch64.Print
import Kraken.AArch64.Semantics
import Kraken.Fuzzer
meta import Kraken.Fuzzer

open Lean Kraken.Fuzzer Kraken.AArch64

structure StateSummary where
  regs : List (String × UInt64)
  vregs : List (String × VRegValue)
  flags : List (String × Bool)

instance : ToJson StateSummary where
  toJson s :=
    let regs := s.regs.map (fun (k, v) => (k, Json.num v.toNat))
    let vregs := s.vregs.filterMap (fun (k, v) => if v == 0#128 then none else some (k, Json.str (String.ofList (Nat.toDigits 16 v.toNat))))
    let flags := s.flags.map (fun (k, v) => (k, toJson v))
    Json.mkObj [
      ("regs", Json.mkObj regs),
      ("vregs", Json.mkObj vregs),
      ("flags", Json.mkObj flags)
    ]

def summarize (s : MachineData) : StateSummary :=
  let r := s.regs
  let v := s.vregs
  let f := s.status
  { regs := [("x0", r.X0), ("x1", r.X1), ("x2", r.X2), ("x3", r.X3),
             ("x4", r.X4), ("x5", r.X5), ("x6", r.X6), ("x7", r.X7),
             ("x8", r.X8), ("x9", r.X9), ("x10", r.X10), ("x11", r.X11),
             ("x12", r.X12), ("x13", r.X13), ("x14", r.X14), ("x15", r.X15),
             ("x16", r.X16), ("x17", r.X17), ("x18", r.X18), ("x19", r.X19),
             ("x20", r.X20), ("x21", r.X21), ("x22", r.X22), ("x23", r.X23),
             ("x24", r.X24), ("x25", r.X25), ("x26", r.X26), ("x27", r.X27),
             ("x28", r.X28), ("x29", r.X29), ("x30", r.X30), ("sp", r.SP)],
    vregs := [("v0", v.V0), ("v1", v.V1), ("v2", v.V2), ("v3", v.V3),
              ("v4", v.V4), ("v5", v.V5), ("v6", v.V6), ("v7", v.V7),
              ("v8", v.V8), ("v9", v.V9), ("v10", v.V10), ("v11", v.V11),
              ("v12", v.V12), ("v13", v.V13), ("v14", v.V14), ("v15", v.V15),
              ("v16", v.V16), ("v17", v.V17), ("v18", v.V18), ("v19", v.V19),
              ("v20", v.V20), ("v21", v.V21), ("v22", v.V22), ("v23", v.V23),
              ("v24", v.V24), ("v25", v.V25), ("v26", v.V26), ("v27", v.V27),
              ("v28", v.V28), ("v29", v.V29), ("v30", v.V30), ("v31", v.V31)],
    flags := [("n", f.n), ("z", f.z), ("c", f.c), ("v", f.v)] }

-- Map the stack at a 16B/256B-aligned address that fits within qemu-aarch64's guest
-- address space when linked with `--section-start=.stack=...`.
def stackLocation : UInt64 := 0xcafe200
def initData : MachineData := {regs := {SP := stackLocation}, dmem := initStack stackLocation}

def parseInitRegs (jsonStr : String) : Except String Reg64s := do
  let json ← Json.parse jsonStr
  let getVal (k : String) (d : UInt64 := 0) : UInt64 :=
    match json.getObjValAs? Nat k with
    | .ok v => v.toUInt64
    | .error _ => d

  return {
    X0 := getVal "x0",   X1 := getVal "x1",   X2 := getVal "x2",   X3 := getVal "x3",
    X4 := getVal "x4",   X5 := getVal "x5",   X6 := getVal "x6",   X7 := getVal "x7",
    X8 := getVal "x8",   X9 := getVal "x9",   X10 := getVal "x10", X11 := getVal "x11",
    X12 := getVal "x12", X13 := getVal "x13", X14 := getVal "x14", X15 := getVal "x15",
    X16 := getVal "x16", X17 := getVal "x17", X18 := getVal "x18", X19 := getVal "x19",
    X20 := getVal "x20", X21 := getVal "x21", X22 := getVal "x22", X23 := getVal "x23",
    X24 := getVal "x24", X25 := getVal "x25", X26 := getVal "x26", X27 := getVal "x27",
    X28 := getVal "x28", X29 := getVal "x29", X30 := getVal "x30", SP := getVal "sp" stackLocation
  }

def runKraken (asmCode : String) (initRegs : Reg64s := initData.regs)
    : IO (Except String MachineState) := do
  try
    let stripped := Kraken.Parser.stripDirectives (_start ++ ":\n" ++ asmCode ++ "\n" ++ _end ++ ":\n")
    let prog ← Kraken.AArch64.Parser.parse stripped
    let exe := Program.fakeLayout prog
    let some start := exe.labels.label? _start
      | return .error s!"Missing start label {_start}"
    let endPc := exe.labels.label? _end
    let initState : MachineState := ⟨{regs := initRegs, dmem := initStack stackLocation}, start⟩
    return exe.eval initState (fun s => some s.pc == endPc)
  catch e =>
    return .error e.toString

/-! ## Fuzzer instantiation -/

/-- The four status flag values as bits, in the layout of `NondetSupportingType.from_hash`
(n, z, c, v = bits 0..3). -/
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
instance : Gen Bool := ⟨pick #[true, false]⟩
instance : Gen UInt8 := ⟨UInt8.ofNat <$> oneOf #[pick #[0, 1, 0x55, 0xaa, 0xff], nextNat 256]⟩
instance : Gen VReg := ⟨gen_ctors% VReg⟩
instance : Gen VecWidth := ⟨gen_ctors% VecWidth⟩
instance : Gen VecArrange := ⟨gen_ctors% VecArrange⟩
instance {w} : Gen (VecDupArrange w) where gen := match w with
  | .W32 => pick #[.B8, .B16, .H4, .H8, .S2, .S4]
  | .W64 => pure .D2
instance : Gen MoviWordShift := ⟨gen_ctors% MoviWordShift⟩
instance : Gen MoviOp := ⟨gen_ctors% MoviOp⟩
instance : Gen VecListCount := ⟨gen_ctors% VecListCount⟩
instance : Gen VecPostIndex := ⟨gen_ctors% VecPostIndex⟩

-- Bit positions, bitfield bounds and condition flags are in 0..63.
instance : Gen Nat := ⟨oneOf #[nextNat 16, nextNat 32, nextNat 64]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 6, 8, 12, 16, 32, 64]⟩
instance : Gen ConstExpr := ⟨.int64 <$> gen⟩

instance : Gen ImmExpr := ⟨gen_ctors% ImmExpr⟩
instance {w} : Gen (ShiftRegExpr w) := ⟨gen_ctors% ShiftRegExpr⟩
instance : Gen ImmAddrExpr := ⟨gen_ctors% ImmAddrExpr⟩
instance : Gen AddrOff := ⟨gen_ctors% AddrOff⟩
-- Half of all addresses are slots near sp in Kraken's stack mapping [sp - 800, sp).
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

def runAssembler (path : System.FilePath) : IO IO.Process.Output := do
  let searchPath := ((← IO.getEnv "PATH").getD "").splitOn ":"
  for (cmd, args) in #[
    ("aarch64-linux-gnu-as", #[]),
    ("aarch64-none-elf-as", #[]),
    ("clang", #["--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-19", #["--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-18", #["--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-17", #["--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-16", #["--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-ferror-limit=0"])
  ] do
    if ← searchPath.anyM fun dir => (System.FilePath.mk dir / cmd).pathExists then
      return ← IO.Process.output { cmd, args := args ++ #["-o", "/dev/null", path.toString] }
  throw (.userError "no AArch64 assembler found")

-- Loads a random 64-bit value into a general-purpose register, and half the time also pushes it
-- onto the stack and loads a 128-bit vector register from there so positive-offset/post-indexed
-- stack accesses and vector ops (`bit`, `st1`) see non-trivial data.
def genSeed : GenM String := do
  let r := Kraken.AArch64.Print.xreg .W64 (← gen)
  let ldr := s!"ldr {r}, ={← nextNat (2 ^ 64)}"
  if ← pick #[true, false] then return ldr
  let v := Kraken.AArch64.Print.vreg (← gen)
  return s!"{ldr}\nstr {r}, [sp, #-16]!\nld1 \{{v}.2d}, [sp]"

def fuzzConfig : FuzzConfig MachineData StatusFlags StateSummary where
  initData := initData
  getStatus := (·.status)
  setStatus s status := { s with status }
  parseSteps asmCode := do
    let .ok prog ← (Kraken.AArch64.Parser.parse asmCode).toBaseIO | failure
    let exe := Program.fakeLayout prog
    let := exe.labels
    return exe.withAddresses.map fun d : Kraken.Addressable Directive =>
      { d with directive := fun s p h =>
          let e := d.directive.interp s p (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")
          (e.run h).toOption.map fun st => (st.data, e.deterministic) }
  summarize := summarize
  genInstr := Kraken.AArch64.Print.instr <$> gen
  runAssembler := runAssembler
  genSeed := genSeed
  defineAllFlagsInstr := "adds x0, x0, x0"

public def main (args : List String) : IO UInt32 := do
  if let some code ← fuzzConfig.handleCli? args then return code

  if args.isEmpty then return (1 : UInt32)

  let asmCode ← IO.FS.readFile args[0]!
  let mut initRegs : Reg64s := initData.regs
  if args.length > 1 then
    let jsonStr ← IO.FS.readFile args[1]!
    match parseInitRegs jsonStr with
    | .ok regs => initRegs := regs
    | .error e =>
        IO.eprintln s!"Failed to parse init json: {e}"
        return (1 : UInt32)

  match ← runKraken asmCode initRegs with
  | .ok {data, ..} =>
      IO.println (toJson (summarize data)).compress
      return (0 : UInt32)
  | .error e =>
      IO.eprintln s!"Kraken Semantic Error: {e}"
      return (1 : UInt32)
