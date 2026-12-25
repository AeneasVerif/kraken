module

import KrakenASL.Diff.Kraken
meta import KrakenASL.Diff.Kraken
meta import Kraken.Fuzzer
meta import Kraken.AArch64.Parser
meta import Lean

/-! The differential test and the encoder check (`kraken_asl_diff`,
`bugfinders/KrakenASL/Diff/Kraken.lean`) on instructions from Kraken's own fuzzer: the `Gen`
instances of `KrakenRunnerAArch64.lean`, built with `gen_ctors%` (`Kraken/Fuzzer.lean`), which draw
every constructor of `Operation` with any registers, widths, shifts, extends and constants. The
differential test's generator (`rndInstr`) draws only the shapes it was written for, so with both a
shape goes unchecked only if both generators miss it. The instructions are Lean values, taken
before the fuzzer prints them, so the fuzzer's assembler filter does not apply: an instruction the
encoder accepts and the assemblers reject is still seen.

The file is run by Lean's elaborator, after `lake build kraken_asl_diff krakenrunner_aarch64`, with
its arguments in `KRAKEN_ASL_FUZZ`, from the repository root:

    KRAKEN_ASL_FUZZ="1 2000" lake env lean bugfinders/KrakenASL/translate/fuzz-feed.lean            # differential test
    KRAKEN_ASL_FUZZ="encodings 1 500" lake env lean bugfinders/KrakenASL/translate/fuzz-feed.lean   # for check-encodings

`bugfinders/KrakenASL/translate/check-encodings.py --source fuzz` runs the second. A failing
differential test makes the elaboration fail.

The fuzzer's generator cannot simply be imported: `KrakenRunnerAArch64` and
`KrakenASL.Diff.Kraken` are both executables' roots and both define `main`, so no file can import
both. This file imports the test's module and loads the runner's module into a second environment
when it runs (`runnerGen`), whose `Gen Instr` instance it evaluates; the instructions are the
runner's own, drawn by the runner's own code.

Each drawn instruction is first read back (`normalize`): Kraken's types are looser than its parser,
so the fuzzer draws, say, a `NOP` at width 32, which prints as the `NOP` Kraken's parser gives at
width 64. Where Kraken's parser reads the printed text as one instruction that prints the same, the
parse is used, as the theorems are about what the parser produces; otherwise the instruction stays
as drawn, so that the encoder's answer on it is still checked. A line counts the cases and shows the
first few of each. (Lean prints what `#eval` writes to stdout and stderr on its stdout;
`check-encodings.py` keeps the JSON lines and shows the others.)

Branch, address and literal targets need no other normalization: the fuzzer draws every constant
as a literal (`Gen ConstExpr`), never a label, so a branch target is a literal offset from the
instruction (`b #-32`), one of the two forms Kraken's parser reads and `Instr.excluded` keeps; the
label-plus-constant forms that assemblers read otherwise (`ASL_FINDINGS.md`, finding 16) never
occur. A load (literal) needs a label, which the fuzzer never draws, so it is not reached here;
`rndInstr` draws it.

Instructions outside the encoder's scope (`Instr.inScope` false), excluded ones (`Instr.excluded`)
and, in the differential test, those the encoder gives no word (`isEncodable` false; counted by the
reason `unencodedWhy` gives) are counted and not run; the counts are printed by reason, with the
mnemonics of those out of scope, so that a reader sees what the fuzzer reaches. The encoder check
gets the excluded and the unencodable ones too, as from `kraken_asl_diff asm`, since what the
assemblers make of them is what it checks. Each test that runs takes a random address and state as
the differential test's own do (`rndState`, `memFix`, and for `PRFM` a misaligned SP one time in 4).
-/

open Lean Kraken.AArch64 Kraken.Fuzzer KrakenASL KrakenASL.Diff

/-- The `Gen Instr` instance of `KrakenRunnerAArch64`, evaluated in an environment importing the
runner (with its private declarations), since this file cannot import it (see the header). -/
meta unsafe def runnerGen : IO (GenM Instr) := do
  let env ← importModules #[{ module := `KrakenRunnerAArch64, importAll := true }] {}
  let some idx := env.getModuleIdx? `KrakenRunnerAArch64
    | throw (IO.userError "KrakenRunnerAArch64 not loaded")
  let ty := mkApp (mkConst ``Gen) (mkConst ``Instr)
  let names := env.constants.toList.filterMap fun (n, c) =>
    if env.getModuleIdxFor? n == some idx && c.type == ty then some n else none
  let [n] := names
    | throw (IO.userError s!"KrakenRunnerAArch64: expected one `Gen Instr` instance, found {names}")
  return (← IO.ofExcept (env.evalConst (Gen Instr) {} n)).gen

/-- Kraken's parse of `i`'s printed text when it is one instruction that prints the same, else `i`;
and whether the parser rejected the text (`none`), read it as `i` itself, or as another
instruction with the same text. -/
meta def normalize (i : Instr) : MetaM (Instr × String) := do
  let t := Kraken.AArch64.Print.instr i
  try
    match ← Kraken.AArch64.Parser.Meta.parse t with
    | [.instr j] =>
      if j == i then return (i, "same")
      else if Kraken.AArch64.Print.instr j == t then return (j, "normalized")
      else return (i, "parsed as other text")
    | _ => return (i, "parser rejects")
  catch _ => return (i, "parser rejects")

/-- `n` instructions from the fuzzer, drawn from `seed`; a draw that fails (a field the fuzzer has
no generator for, such as a label) is redrawn. Also returns the number of failed draws. -/
meta def draw (g : GenM Instr) (seed n : Nat) : Array Instr × Nat := Id.run do
  let mut s := mkStdGen seed
  let mut out := #[]
  let mut failed := 0
  while out.size < n do
    let (i?, s') := g.run.run s
    s := s'
    match i? with
    | some i => out := out.push i
    | none => failed := failed + 1
  return (out, failed)

/-- The test of `i`: a random address and state, as `rndTest` makes them for its own instructions,
and the encoder's first encoding, if any. -/
meta def fuzzTest (i : Instr) : R (Instr × MachineData × Int64 × List Enc) := do
  let pc := Int64.ofNat (codeBase + 4 * (← rnd 1024))
  let s ← memFix false i (← rndState)
  let mis ← rnd 4
  let by_ ← rnd 15
  let s := match i with
    | ⟨_, .PRFM _ _⟩ =>
      if mis == 0 then { s with regs := { s.regs with SP := s.regs.SP + UInt64.ofNat (1 + by_) } }
      else s
    | _ => s
  let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
  return (i, s, pc, encode i (·.interp! p))

meta def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

meta def sorted (m : Std.HashMap String Nat) : List (String × Nat) :=
  m.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

meta def mnemonic (i : Instr) : String :=
  ((Kraken.AArch64.Print.instr i).splitOn " ").headD ""

/-! ## Memory offsets GNU as truncates

GNU as (2.47) keeps only the low 32 bits, sign-extended, of a memory operand's offset, without a
warning: `ldur x0, [x1, #4294967296]` assembles as `ldur x0, [x1]`, for every addressing form
(unsigned, unscaled, pre- and post-indexed, pairs, `PRFM`). clang and Kraken's parser reject such
offsets, and the encoder gives no word, so the theorems say nothing; Kraken's semantics of the
instruction (drawn as a value) uses the whole offset. The fuzzer draws such offsets, `rndInstr` does
not. So that `check-encodings.py` can tell this, and only this, from an encoding the encoder misses,
each line of an instruction with a memory offset outside the signed 32-bit range carries
`trunc32`: the encoder's word for the text with each such offset truncated as GNU as does, read by
Kraken's parser (which turns an unsigned offset that does not fit into the unscaled form, as the
assemblers do), or null. -/

/-- `n`'s low 32 bits, sign-extended. -/
meta def low32 (n : Int) : Int := (BitVec.ofInt 32 n).toInt

/-- The text `t` with each offset of its memory operand (the `#` numbers after `[`) outside the
signed 32-bit range replaced by `low32` of it; none if there is no such offset. -/
meta def truncText (t : String) : Option String :=
  match t.splitOn "[" with
  | [pre, mem] =>
    let parts := mem.splitOn "#"
    let fix (p : String) : Bool × String :=
      let cs := p.toList
      let num := cs.takeWhile (fun c => c == '-' || c.isDigit)
      match (String.ofList num).toInt? with
      | some n => if n < -2 ^ 31 || n ≥ 2 ^ 31 then
          (true, toString (low32 n) ++ String.ofList (cs.drop num.length)) else (false, p)
      | none => (false, p)
    let fixed := parts.tail.map fix
    if fixed.any (·.1) then some (pre ++ "[" ++ "#".intercalate (parts.headD "" :: fixed.map (·.2)))
    else none
  | _ => none

/-- `asmLine pc i`, with `trunc32` (see above) when `i` has a memory offset outside the signed 32-bit
range. -/
meta def asmLineTrunc (pc : Int64) (i : Instr) : MetaM String := do
  let line := asmLine pc i
  let some t := truncText (Kraken.AArch64.Print.instr i) | return line
  let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
  let w ← try
      match ← Kraken.AArch64.Parser.Meta.parse t with
      | [.instr j] => pure ((encode j (·.interp! p)).head?.map fun e => toString e.word.toNat)
      | _ => pure none
    catch _ => pure none
  return String.ofList line.toList.dropLast ++ s!",\"trunc32\":{w.getD "null"}" ++ "}"

/-- Fixed instructions with offsets GNU as truncates, printed after the fuzzer's by the
`encodings` mode with `"regression":true`, so that every run exercises the category: an unscaled,
an unsigned, a pair and a post-indexed offset. -/
meta def truncRegressions : List Instr :=
  let x (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
  let b : RegOrSp .W64 := .low (.reg .X1) .W64
  [⟨.W64, .LDUR (x .X0) ⟨b, .int64 4294967296⟩⟩,
   ⟨.W64, .LDR (x .X0) (.addr ⟨b, .imm ⟨.int64 4294967304, none⟩⟩)⟩,
   ⟨.W64, .LDP (x .X0) (x .X3) ⟨b, .imm ⟨.int64 4294967304, none⟩⟩⟩,
   ⟨.W64, .STR (x .X0) ⟨b, .imm ⟨.int64 (-4294967288), some .Post⟩⟩⟩]

meta def mainM : MetaM Unit := do
  let args := ((← IO.getEnv "KRAKEN_ASL_FUZZ").getD "").splitOn " " |>.filter (· ≠ "")
  let encodings := args[0]? == some "encodings"
  let off := if encodings then 1 else 0
  let num (k d : Nat) := (args[k + off]? >>= String.toNat?).getD d
  let seed := num 0 1
  let count := num 1 (if encodings then 500 else 1000)
  let g ← unsafe runnerGen
  let (drawn, failed) := draw g seed count
  let mut norm : Std.HashMap String Nat := {}
  let mut instrs := #[]
  for i in drawn do
    let (j, how) ← normalize i
    norm := bump norm how
    instrs := instrs.push j
    if how != "same" && norm.getD how 0 ≤ 3 then
      IO.eprintln s!"  {how}: `{Kraken.AArch64.Print.instr i}`"
  IO.eprintln s!"{instrs.size} instructions from Kraken's fuzzer (seed {seed}; {failed} failed draws redrawn); read back by Kraken's parser: {sorted norm}"
  let mut rg := mkStdGen seed
  let mut skipped : Std.HashMap String Nat := {}
  let mut outMn : Std.HashMap String Nat := {}
  if encodings then
    IO.println ("{\"classes\":[" ++ ",".intercalate (testClasses.map jsonStr) ++ "]}")
    for i in instrs do
      if !i.inScope then
        skipped := bump skipped "out of scope"
        outMn := bump outMn (mnemonic i)
        continue
      let (pc, g') := (do return Int64.ofNat (codeBase + 4 * (← rnd 1024)) : R Int64).run rg
      rg := g'
      IO.println (← asmLineTrunc pc i)
    for (i, k) in truncRegressions.zipIdx do
      let line ← asmLineTrunc (Int64.ofNat (codeBase + 4 * k)) i
      IO.println (String.ofList line.toList.dropLast ++ ",\"regression\":true}")
    for (i, k) in noEncodingProbes.zipIdx do
      let pc := Int64.ofNat (codeBase + 4 * k)
      IO.println ("{" ++ s!"\"ledger\":\"no encoding\",\"pc\":{pc.toBitVec.toNat}," ++
        s!"\"asm\":{jsonStr (Kraken.AArch64.Print.instr i)}" ++ "}")
    IO.eprintln s!"printed {instrs.size - skipped.getD "out of scope" 0}; not printed: {sorted skipped}"
    IO.eprintln s!"  out of scope, by mnemonic: {sorted outMn}"
    return
  let mut verdicts : Std.HashMap String Nat := {}
  let mut classes : Std.HashSet String := {}
  let mut run := 0
  let mut bad := 0
  for i in instrs do
    if !i.inScope then
      skipped := bump skipped "out of scope"
      outMn := bump outMn (mnemonic i)
      continue
    if i.excluded then
      skipped := bump skipped "excluded"
      continue
    let ((i, s, pc, encs), g') := (fuzzTest i).run rg
    rg := g'
    let [] := encs
      | run := run + 1
        let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
        let σ := witness s pc
        let k0 := runKraken i s p false
        let k1 := runKraken i s p true
        for e in encs do
          classes := classes.insert e.cls.name
          let (tag, msg) := match compare k0 k1 (runSpec e σ false) (runSpec e σ true) with
            | .agree => ("agree", "")
            | .unsound w => ("UNSOUND", w)
            | .incomplete w => (if imprecise i then "imprecise" else "INCOMPLETE", w)
            | .specFail w => ("SPECFAIL", w)
          verdicts := bump verdicts tag
          if tag ∈ ["UNSOUND", "INCOMPLETE", "SPECFAIL"] then
            bad := bad + 1
            if bad ≤ 10 then
              IO.println s!"{tag} {e.cls.name} word=0x{String.ofList (Nat.toDigits 16 e.word.toNat)} pc=0x{String.ofList (Nat.toDigits 16 pc.toBitVec.toNat)} `{Kraken.AArch64.Print.instr i}`: {msg}"
    skipped := bump skipped s!"no encoding: {unencodedWhy i}"
  IO.println s!"fuzz seed {seed}: drawn {instrs.size}; run {run}; verdicts {sorted verdicts}"
  IO.println s!"  skipped {instrs.size - run}: {sorted skipped}"
  IO.println s!"  out of scope, by mnemonic: {sorted outMn}"
  let missing := testClasses.filter (!classes.contains ·)
  IO.println s!"  classes run: {testClasses.length - missing.length} of {testClasses.length}; not reached: {missing}"
  if bad != 0 then throwError "the differential test failed on {bad} tests"

#eval mainM
