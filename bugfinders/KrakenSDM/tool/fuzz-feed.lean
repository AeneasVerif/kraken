module

import all KrakenRunnerX64
import KrakenSDM.Diff
meta import KrakenSDM.Diff
meta import KrakenRunnerX64
meta import Kraken.X64.Parser
meta import Kraken.X64.PrintATT

open Kraken.X64

/-! The differential test and the encoder check (`kraken_sdm_diff`,
`bugfinders/KrakenSDM/Diff.lean`) on instructions from Kraken's own fuzzer: the `Gen` instances of
`KrakenRunnerX64.lean`, built with `gen_ctors%` (`Kraken/Fuzzer.lean`), which draw every constructor
of `Operation` and `AvxOperation` with any operands, address sizes and constants. The differential
test's generator (`rndInstr`) draws only the shapes it was written for, so with both a shape goes
unchecked only if both generators miss it. The instructions are Lean values, taken before the fuzzer
prints them, so neither the fuzzer's assembler filter nor its determinism filter applies: an
instruction the encoder accepts and the assembler rejects is still seen, and so is AVX-512.

`KrakenRunnerX64` is an executable's root and defines `main`, so no executable can import it; this
file is run by Lean's elaborator instead, after `lake build KrakenSDM kraken_sdm_diff
krakenrunner_x64`, with the arguments of `kraken_sdm_diff` in `KRAKEN_SDM_FUZZ`:

    KRAKEN_SDM_FUZZ="1 2000" lake env lean bugfinders/KrakenSDM/tool/fuzz-feed.lean            # differential test
    KRAKEN_SDM_FUZZ="encodings 1 500" lake env lean bugfinders/KrakenSDM/tool/fuzz-feed.lean   # for check-encodings

`bugfinders/KrakenSDM/tool/check-encodings.py --source fuzz` runs the second. A failing differential
test makes the elaboration fail.

Each drawn instruction is normalized before it is used (`normalize`): Kraken's types are looser than
its parser, so the fuzzer draws, say, a `setcc` at a 16-bit operation size, or a register-only
instruction at a 32-bit address size, whose printed text Kraken's parser reads as a different
instruction (`setcc` at 8 bits, address size 64). Where the parse prints the same text, the parse is
used; otherwise the instruction keeps its operands, at address size 64 (and a branch at operation
size 64) where that prints the same (`canonical`). A literal branch target becomes a label at that
offset from the end of the instruction, and a memory displacement a slot, so that `encodingLines`
prints them as `check-encodings.py` expects (`withSlots`). A line on stderr says how many
were normalized.

Instructions of constructors not mapped to the spec are counted, not run (`Source.allCtors`). The
fuzzer draws no labels or `rip`-relative operands (`Gen ConstExpr`, `Gen RegOrRip`), so no `jcc`
(its target is a label) and no relative constant other than a literal; `rndInstr` draws these. -/

open Lean Meta Kraken.Fuzzer KrakenSDM.Diff

/-- `i` at a 64-bit address size, and a branch at a 64-bit operation size, where that prints the
same: the fuzzer draws both sizes independently of the operands, but the address size shows only in
a memory operand's registers and in `addr32`, and a branch's operation size not at all. -/
def canonical (i : Instr) : Instr :=
  let j : Instr := match i with
    | .regular _ _ (.jmp t) => .regular .W64 .W64 (.jmp t)
    | .regular _ _ (.call t) => .regular .W64 .W64 (.call t)
    | .regular _ w op => .regular .W64 w op
    | .avx _ w op => .avx .W64 w op
  if Kraken.X64.ATT.instr j == Kraken.X64.ATT.instr i then j else i

/-- Kraken's parse of `i`'s text when it prints the same, else `canonical i`. Kraken's types are
looser than its parser: the fuzzer draws, say, a `setcc` at a 16-bit operation size or a
register-only instruction at a 32-bit address size, which print as the `setcc` and the instruction
Kraken's parser gives at 8 and 64 bits; the encoder, like the theorems, takes the parser's. Text
the parser rejects (two memory operands, a register of the wrong width in an address, a literal
branch target) stays as drawn up to `canonical`, so that the encoder's rejection of it is still
checked against the assembler's. -/
def normalize (i : Instr) : MetaM Instr := do
  let t := Kraken.X64.ATT.instr i
  try
    match ← Kraken.X64.Parser.Meta.parse t with
    | [.instr j] => return if Kraken.X64.ATT.instr j == t then j else canonical i
    | _ => return canonical i
  catch _ => return canonical i

/-- The literal constants of `i` (`ConstExpr.int64`), every operand of every constructor, read off
its derived `Repr`. -/
def literals (i : Instr) : List Int64 :=
  ((reprStr i).splitOn "ConstExpr.int64 ").tail.filterMap fun t =>
    let t := (t.dropWhile (· == '(')).takeWhile (fun c => c == '-' || c.isDigit)
    (String.toInt? t.toString).map Int64.ofInt

/-- `i` with slots for its constants, as `rndInstr` makes them, so that `encodingLines` prints each
as a symbol `C{n}` that `check-encodings.py` defines after the instruction, as it does for
`rndInstr`'s: GNU as range-checks an immediate it knows when it parses the instruction more
strictly than one it does not (`TRUST.md`, the encoder check), and a symbol is also what tells an
indirect branch to an absolute address from a direct branch to a literal offset, which Kraken's
printer wrote alike (`jmp 16`) before GAP-10 was fixed. With `literal`, only memory displacements get a slot, and
immediates stay literals (`--literal-imms`). A direct branch's literal offset `v` becomes a label `L0`
at `v` past the end of the instruction (`relTo`), as Kraken's parser produces, so that its target
does not depend on the length the assembler picks. -/
def withSlots (literal : Bool) (i : Instr) : Instr × Slots :=
  let rel := KrakenSDM.Spec.relTo "L0"
  let branch (i : Instr) (v : Int64) := (i, #[{ expr := rel, value := v, pos := .branch : Slot }])
  let slot (v : Int64) : Slot := { expr := .int64 v, value := v }
  match i with
  | .regular aw w (.jmp (.rel (.int64 v))) => branch (.regular aw w (.jmp (.rel rel))) v
  | .regular aw w (.call (.rel (.int64 v))) => branch (.regular aw w (.call (.rel rel))) v
  | _ =>
    if literal then match AddrExpr.ofInstr i with
      | some { disp := .int64 v, .. } => (i, #[slot v])
      | _ => (i, #[])
    else (i, ((literals i).eraseDups.map slot).toArray)

/-- `n` instructions from Kraken's fuzzer, drawn from `seed` (`normalize`, `withSlots`); a draw
that fails (a field the fuzzer never generates) is redrawn. Also returns
how many `normalize` changed. -/
def fuzzInstrs (literal : Bool) (seed n : Nat) : MetaM (Array (Instr × Slots) × Nat) := do
  let mut g := mkStdGen seed
  let mut out := #[]
  let mut changed := 0
  while out.size < n do
    let (i?, g') := (gen : GenM Instr).run.run g
    g := g'
    let some i := i? | continue
    let j ← normalize i
    if j != i then changed := changed + 1
    out := out.push (withSlots literal j)
  return (out, changed)

#eval show MetaM Unit from do
  let args := ((← IO.getEnv "KRAKEN_SDM_FUZZ").getD "").splitOn " " |>.filter (· ≠ "")
  if args[0]? == some "hw" then throwError "hw: only for the differential test's generator"
  let off := if args[0]? == some "encodings" then 1 else 0
  let num (k d : Nat) := (args[k + off]? >>= String.toNat?).getD d
  let literal := (← IO.getEnv "KRAKEN_SDM_FUZZ_LITERAL").isSome
  let (instrs, changed) ← fuzzInstrs literal (num 0 1) (num 1 1000)
  IO.eprintln s!"{instrs.size} instructions from Kraken's fuzzer, {changed} normalized (`normalize`)"
  let src : Source := { gen := fun k => (instrs[k]?).getDM rndInstr, allCtors := true }
  if (← cli src args) != 0 then throwError "the differential test failed"
