module

/-
KrakenRunnerX64 - Run assembly instructions through Kraken Semantics and obtain results as json.

At this point this expects a file only containing a list of assembly instructions, no data block or similar.

Usage: krakenrunner_x64 <assembly.S>
       krakenrunner_x64 --generate < request.json         (random sequences that Kraken deems deterministic)
       krakenrunner_x64 --batch < sequences.json              (predict final states for a JSON array of sequences)

Arguments:
- assembly.S: Assembly source file

Output:
- Json formatted Machine state of Kraken after running the assembly.
  See StateSummary for format.
-/

import Kraken.Fuzzer
meta import Kraken.Fuzzer
import Kraken.X64.Parser
import Kraken.X64.PrintATT
import Kraken.X64.Semantics

open Lean Kraken.Fuzzer Kraken.X64

-- TODO Add memory, for now we only track and compare registers and flags.
structure StateSummary where
  regs : List (String × UInt64)
  zmms : List (String × ZmmValue)
  kregs : List (String × BitVec 64)
  flags : List (String × Bool)

-- Custom json serialization for the state summary. Registers with zero values
-- are not included.
instance : ToJson StateSummary where
  toJson s :=
    let regs := s.regs.filterMap (fun (k, v) => if v == 0 then none else some (k, Json.num v.toNat))
    let zmms := s.zmms.filterMap (fun (k, v) => if v == 0#512 then none else some (k, Json.str (String.ofList (Nat.toDigits 16 v.toNat))))
    let kregs := s.kregs.filterMap (fun (k, v) => if v == 0#64 then none else some (k, Json.num v.toNat))
    let flags := s.flags.map (fun (k, v) => (k, toJson v))
    Json.mkObj [
      ("regs", Json.mkObj regs),
      ("zmms", Json.mkObj zmms),
      ("kregs", Json.mkObj kregs),
      ("flags", Json.mkObj flags)
    ]

def summarize (s : MachineData) : StateSummary :=
  let r := s.regs
  let z := s.zmms
  let k := s.kregs
  let f := s.status
  { regs := [("rax", r.rax), ("rbx", r.rbx), ("rcx", r.rcx), ("rdx", r.rdx),
             ("rsi", r.rsi), ("rdi", r.rdi), ("rsp", r.rsp), ("rbp", r.rbp), ("r8", r.r8),
             ("r9", r.r9), ("r10", r.r10), ("r11", r.r11), ("r12", r.r12),
             ("r13", r.r13), ("r14", r.r14), ("r15", r.r15)],
    zmms := [("zmm0", z.zmm0), ("zmm1", z.zmm1), ("zmm2", z.zmm2), ("zmm3", z.zmm3),
             ("zmm4", z.zmm4), ("zmm5", z.zmm5), ("zmm6", z.zmm6), ("zmm7", z.zmm7),
             ("zmm8", z.zmm8), ("zmm9", z.zmm9), ("zmm10", z.zmm10), ("zmm11", z.zmm11),
             ("zmm12", z.zmm12), ("zmm13", z.zmm13), ("zmm14", z.zmm14), ("zmm15", z.zmm15),
             ("zmm16", z.zmm16), ("zmm17", z.zmm17), ("zmm18", z.zmm18), ("zmm19", z.zmm19),
             ("zmm20", z.zmm20), ("zmm21", z.zmm21), ("zmm22", z.zmm22), ("zmm23", z.zmm23),
             ("zmm24", z.zmm24), ("zmm25", z.zmm25), ("zmm26", z.zmm26), ("zmm27", z.zmm27),
             ("zmm28", z.zmm28), ("zmm29", z.zmm29), ("zmm30", z.zmm30), ("zmm31", z.zmm31)],
    kregs := [("k0", k.k0), ("k1", k.k1), ("k2", k.k2), ("k3", k.k3),
              ("k4", k.k4), ("k5", k.k5), ("k6", k.k6), ("k7", k.k7)],
    flags := [("cf", f.cf), ("pf", f.pf), ("af", f.af),
              ("zf", f.zf), ("sf", f.sf), ("of", f.of), ("df", s.df)] }

-- Place the stack somewhere high in memory, aligned to 256 bytes. This will
-- help us avoid disagreements with the actual machine: we will avoid over/underflow
-- when we allocate stack memory using arithmetic instructions (which would happen
-- if the stack were at 0), and fixing the last byte of the address at 0 means that
-- we will match PF for these operations. The hardware harness (`reset_state` in
-- Kraken/X64/Test/asm_tests.py) runs with exactly this rsp and stack mapping.
def stackLocation : UInt64 := 0x7ffecafee200
def initData : MachineData := {regs := {rsp := stackLocation}, dmem := initStack stackLocation}

def runKraken (asmCode : String)
    : IO (Except String MachineState) := do
  try
    let prog ← Kraken.X64.Parser.parse (_start ++ ":" ++ asmCode ++ "\n" ++ _end ++ ":")
    let exe := prog.fakeLayout
    let some start := exe.labels.label? _start
      | return .error s!"Missing start label {_start}"
    let endPc := exe.labels.label? _end
    let initState : MachineState := ⟨initData, start⟩
    return exe.eval initState (fun s => some s.pc == endPc)
  catch e =>
    return .error e.toString

/-! ## Fuzzer instantiation -/

/-- The six status flag values as bits, in the layout of `NondetSupportingType.from_hash`
(cf, pf, af, zf, sf, of = bits 0..5). -/
instance : StatusFlagBits StatusFlags where
  numBits := 6
  toBits f := f.cf.toNat ||| f.pf.toNat <<< 1 ||| f.af.toNat <<< 2 ||| f.zf.toNat <<< 3 ||| f.sf.toNat <<< 4 ||| f.of.toNat <<< 5
  ofBits := Kraken.NondetSupportingType.from_hash

instance : Gen Width := ⟨gen_ctors% Width⟩
instance : Gen AvxWidth := ⟨gen_ctors% AvxWidth⟩
instance : Gen RegMm := ⟨gen_ctors% RegMm⟩
instance : Gen Reg64 := ⟨gen_ctors% Reg64⟩
instance : Gen RegK := ⟨gen_ctors% RegK⟩
instance : Gen CondCode := ⟨gen_ctors% CondCode⟩
instance : Gen PcmpCondCode := ⟨gen_ctors% PcmpCondCode⟩
instance : Gen Signedness := ⟨gen_ctors% Signedness⟩
instance : Gen ZfCond := ⟨gen_ctors% ZfCond⟩
instance : Gen AddrIndex := ⟨gen_ctors% AddrIndex⟩

-- A string instruction whose pointers leave the stack mapping faults, and the candidate is dropped.
instance : Gen Bool := ⟨pick #[true, false]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 8, 16, 32, 64]⟩
-- Code addresses differ between Kraken's layout and the hardware binary, so no labels, nor
-- `after_current_instruction`, nor rip-relative addressing.
instance : Gen ConstExpr := ⟨.int64 <$> gen⟩
instance : Gen RegOrRip := ⟨.reg <$> gen⟩
-- Indexed families, which `gen_ctors%` can't handle.
instance {w} : Gen (Reg w) where gen := match w with
  | .W8 => oneOf #[(.low · .W8) <$> gen, pick #[.ah, .bh, .ch, .dh]] | w => (.low · w) <$> gen
instance {w} : Gen (AvxReg w) where gen := match w with
  | .W128 => .xmm <$> gen | .W256 => .ymm <$> gen | .W512 => .zmm <$> gen
-- Half of all addresses are slots in Kraken's stack mapping [rsp - 800, rsp) (usable when the
-- instruction's address size is 64 bits).
instance : Gen AddrExpr := ⟨oneOf #[gen_ctors% AddrExpr,
  return { base := some (.reg .rsp), idx := none, disp := .int64 (.ofInt (-1 - (← nextNat stackSize))) }]⟩

instance : Gen ShiftCountExpr := ⟨gen_ctors% ShiftCountExpr⟩
instance : Gen KOperand := ⟨gen_ctors% KOperand⟩
instance : Gen RelRegOrMem := ⟨gen_ctors% RelRegOrMem⟩
instance : Gen PrefetchLevel := ⟨gen_ctors% PrefetchLevel⟩
instance {w} : Gen (RegOrMem w) := ⟨gen_ctors% RegOrMem⟩
instance {w} : Gen (Operand w) := ⟨gen_ctors% Operand⟩
instance {w} : Gen (AvxRegOrMem w) := ⟨
  oneOf #[.avx <$> gen, .mem <$> gen, .bcst <$> pick #[.W32, .W64] <*> gen]⟩
instance {w} : Gen (AvxCmpDst w) := ⟨gen_ctors% AvxCmpDst⟩
instance : Gen AvxShiftCount := ⟨gen_ctors% AvxShiftCount⟩
instance : Gen AvxMask := ⟨do
  let ks := #[RegK.k1, .k2, .k3, .k4, .k5, .k6, .k7]
  oneOf #[pure .none, .merge <$> pick ks, .zero <$> pick ks]⟩
instance {w} : Gen (Operation w) := ⟨gen_ctors% Operation⟩
instance {w} : Gen (AvxOperation w) := ⟨gen_ctors% AvxOperation⟩
instance : Gen Instr := ⟨gen_ctors% Instr⟩

-- Loads a random 64-bit value into a register other than rsp, or sets up a string instruction.
def genSeed (avx512 : Bool := false) (avx512bw : Bool := false) : GenM String := do
  -- A pointer into the stack mapping, far enough from both ends for a short string, or a small count.
  match ← nextNat 4 with
  | 0 => return s!"leaq -{100 + (← nextNat 600)}(%rsp), %{← pick #["rsi", "rdi"]}"
  | 1 => return s!"movq ${← nextNat 12}, %rcx"
  | _ => pure ()
  let r64 ← gen; guard (r64 != Reg64.rsp)
  let r := Kraken.X64.ATT.reg (.low r64 .W64)
  let movabs := s!"movabsq ${← nextNat (2 ^ 64)}, {r}"
  if ← pick #[true, false] then return movabs
  if avx512 then
    if ← pick #[true, false] then
      let k ← nextNat 8
      if avx512bw then
        return s!"{movabs}\nkmovq {r}, %k{k}"
      else
        return s!"{movabs}\nkmovw {Kraken.X64.ATT.reg (.low r64 .W32)}, %k{k}"
    -- Seed all 512 bits of one of zmm0-31 via the stack with distinct 64-bit lanes.
    let mut lines : Array String := #[movabs, s!"movq {r}, -64(%rsp)"]
    for off in #[56, 48, 40, 32, 24, 16, 8] do
      lines := lines.push s!"movabsq ${← nextNat (2 ^ 64)}, {r}"
      lines := lines.push s!"movq {r}, -{off}(%rsp)"
    lines := lines.push s!"vmovups -64(%rsp), %zmm{← nextNat 32}"
    return "\n".intercalate lines.toList
  -- Also copy it into one of xmm0-15 via the stack; they start zeroed, so SSE ops would
  -- otherwise see only zeros.
  return s!"{movabs}\nmovq {r}, -16(%rsp)\nmovq {r}, -8(%rsp)\nmovups -16(%rsp), %xmm{← nextNat 16}"

private structure FuzzFeatures where
  avx512 : Bool := false
  avx512bw : Bool := false
  avx512vbmi : Bool := false
  vpclmulqdq : Bool := true

-- APX is always excluded; AVX-512, AVX512BW, and AVX512_VBMI are excluded by default because native
-- hosts may lack them (enabled with `--avx512`, `--avx512bw`, and `--avx512vbmi`, where
-- `--avx512vbmi` implies `--avx512bw` and `--avx512bw` implies `--avx512`), while VPCLMULQDQ is
-- included by default (excluded with `--no-vpclmulqdq`).
def fuzzConfig (f : FuzzFeatures := {}) :
    FuzzConfig MachineData StatusFlags StateSummary where
  initData := initData
  getStatus := (·.status)
  setStatus s status := { s with status }
  parseSteps asmCode := do
    let .ok prog ← (Kraken.X64.Parser.parse asmCode).toBaseIO | failure
    let exe := prog.fakeLayout
    let := exe.labels
    return exe.withAddresses.map fun d : Kraken.Addressable Directive =>
      { d with directive := fun s p h =>
          let e := d.directive.interp s p (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")
          (e.run h).toOption.map fun st => (st.data, e.deterministic) }
  summarize := summarize
  genInstr := Kraken.X64.ATT.instr <$> gen
  runAssembler path :=
    let useAvx512bw := f.avx512bw || f.avx512vbmi
    let useAvx512 := f.avx512 || useAvx512bw
    IO.Process.output {
      cmd := "as",
      args := #[
        "-march=+noapx_f" ++ (if useAvx512 then "" else "+noavx512f")
          ++ (if useAvx512bw then "" else "+noavx512bw")
          ++ (if f.avx512vbmi then "" else "+noavx512vbmi")
          ++ (if f.vpclmulqdq then "" else "+novpclmulqdq"),
        "-o", "/dev/null", path.toString
      ]
    }
  genSeed := genSeed (f.avx512 || f.avx512bw || f.avx512vbmi) (f.avx512bw || f.avx512vbmi)
  defineAllFlagsInstr := "addq %rax, %rax"

public def main (args : List String) : IO UInt32 := do
  let rec parseFlags (f : FuzzFeatures) : List String → FuzzFeatures × List String
    | "--avx512" :: rest => parseFlags { f with avx512 := true } rest
    | "--avx512bw" :: rest => parseFlags { f with avx512bw := true } rest
    | "--avx512vbmi" :: rest => parseFlags { f with avx512vbmi := true } rest
    | "--no-vpclmulqdq" :: rest => parseFlags { f with vpclmulqdq := false } rest
    | rest => (f, rest)
  let (features, args) := parseFlags {} args
  if let some code ← (fuzzConfig features).handleCli? args then return code

  if args.isEmpty then return 1

  let asmCode ← IO.FS.readFile args[0]!

  match ← runKraken asmCode with
  | .ok {data, ..} =>
      IO.println (toJson (summarize data)).compress
      return 0
  | .error e =>
      IO.eprintln s!"Kraken Semantic Error: {e}"
      return 1
