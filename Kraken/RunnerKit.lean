module

/-
Shared infrastructure for `KrakenRunner{X64,AArch64,RISCV}` executables: JSON state summary
serialization, init-register JSON parsing, `_start`/`_end` single-file execution, `FuzzConfig`
step parsing, assembler discovery, and CLI dispatch.
-/

public import Kraken.Effects
public import Kraken.Fuzzer

@[expose] public section

namespace Kraken.RunnerKit

open Lean

instance : Fuzzer.StatusFlagBits Unit where
  numBits := 0
  toBits _ := 0
  ofBits _ := ()

structure StateSummary where
  regs : List (String × UInt64)
  flags : List (String × Bool) := []
  zmms : Option (List (String × BitVec 512)) := none
  omitZeroRegs : Bool := false

instance : ToJson StateSummary where
  toJson s :=
    let regs :=
      if s.omitZeroRegs then
        s.regs.filterMap fun (k, v) => if v == 0 then none else some (k, Json.num v.toNat)
      else
        s.regs.map fun (k, v) => (k, Json.num v.toNat)
    let flags := s.flags.map fun (k, v) => (k, toJson v)
    match s.zmms with
    | some zs =>
      let zmms := zs.filterMap fun (k, v) =>
        if v == 0#512 then none
        else some (k, Json.str (String.ofList (Nat.toDigits 16 v.toNat)))
      Json.mkObj [("regs", Json.mkObj regs), ("zmms", Json.mkObj zmms), ("flags", Json.mkObj flags)]
    | none =>
      Json.mkObj [("regs", Json.mkObj regs), ("flags", Json.mkObj flags)]

def parseInitRegsWith {Regs : Type} (jsonStr : String)
    (build : (String → Nat → Nat) → Regs) : Except String Regs := do
  let json ← Json.parse jsonStr
  return build fun k d => (json.getObjValAs? Nat k).toOption.getD d

def runWrappedExe {Instr Const Data : Type}
    (parse : String → IO (Program Instr Const))
    (layout : Program Instr Const → Executable Instr Const)
    (evalExe : Executable Instr Const → MachineState Data →
      (MachineState Data → Bool) → Except String (MachineState Data))
    (initData : Data) (asmCode : String) (prep : String → String := id) :
    IO (Except String (MachineState Data)) := do
  try
    let prog ← parse (prep (Fuzzer._start ++ ":\n" ++ asmCode ++ "\n" ++ Fuzzer._end ++ ":\n"))
    let exe := layout prog
    let some start := exe.labels.label? Fuzzer._start
      | return .error s!"Missing start label {Fuzzer._start}"
    let endPc := exe.labels.label? Fuzzer._end
    return evalExe exe ⟨initData, start⟩ (fun s => some s.pc == endPc)
  catch e =>
    return .error e.toString

def parseStepsWith {Instr Const Data : Type} {addrW : Nat}
    (parse : String → IO (Program Instr Const))
    (layout : Program Instr Const → Executable Instr Const)
    (interpDir : [Labels] → Directive Instr Const → Data → Std.Rco Int64 →
      (Data → Effects Data addrW) → (Int64 → Data → Effects Data addrW) → Effects Data addrW)
    (asmCode : String) :
    OptionT IO (List (Addressable (Data → Std.Rco Int64 → UInt64 → Option (Data × Bool)))) := do
  let .ok prog ← (parse asmCode).toBaseIO | failure
  let exe := layout prog
  letI := exe.labels
  return exe.withAddresses.map fun d =>
    { d with directive := fun s p h =>
        let e := interpDir d.directive s p (fun s => .done ⟨s, p.upper⟩)
          (fun _ _ => .unimplemented "jump")
        (e.run h).toOption.map fun st => (st.data, e.deterministic) }

def clangCandidates (clangArgs : Array String) : Array (String × Array String) :=
  #["clang", "clang-19", "clang-18", "clang-17", "clang-16"].map (·, clangArgs)

def runFirstAssembler (archName : String) (candidates : Array (String × Array String))
    (path : System.FilePath) : IO IO.Process.Output := do
  let searchPath := ((← IO.getEnv "PATH").getD "").splitOn ":"
  for (cmd, args) in candidates do
    if ← searchPath.anyM fun dir => (System.FilePath.mk dir / cmd).pathExists then
      return ← IO.Process.output { cmd, args := args ++ #["-o", "/dev/null", path.toString] }
  throw (.userError s!"no {archName} assembler found")

def runRunnerMain {Data Flags Regs : Type} [BEq Data] [Fuzzer.StatusFlagBits Flags]
    (fuzzCfg : Fuzzer.FuzzConfig Data Flags StateSummary)
    (defaultRegs : Regs)
    (parseRegs? : Option (String → Except String Regs))
    (runAsm : String → Regs → IO (Except String (MachineState Data)))
    (args : List String) (usage? : Option String := none) : IO UInt32 := do
  if let some code ← fuzzCfg.handleCli? args then return code
  match args with
  | asmPath :: rest =>
    let asmCode ← IO.FS.readFile asmPath
    let mut initRegs := defaultRegs
    if let (some parseRegs, some (jsonPath : String)) := (parseRegs?, rest[0]?) then
      match parseRegs (← IO.FS.readFile jsonPath) with
      | .ok regs => initRegs := regs
      | .error e => IO.eprintln s!"Failed to parse init json: {e}"; return 1
    match ← runAsm asmCode initRegs with
    | .ok { data, .. } => IO.println (toJson (fuzzCfg.summarize data)).compress; return 0
    | .error e => IO.eprintln s!"Kraken Semantic Error: {e}"; return 1
  | [] =>
    if let some usage := usage? then IO.eprintln usage
    return 1

end Kraken.RunnerKit
