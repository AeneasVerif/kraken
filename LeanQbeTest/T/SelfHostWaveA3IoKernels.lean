/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Internal.Sat.CNF
public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser
public import LeanQbe.T.Examples.Dimacs.Format
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbeTest.T.SelfHostWaveA1Kernels

/-!
# Self-Hosting Wave A3 Standalone `IO` CLI Kernels (`SelfHostWaveA3IoKernels`, SH-3)

Pure-Lean standalone `IO` CLI entrypoints compiled verbatim through BOTH:
1. `LeanLCNF` (`FromIRElab` → `lowerModuleHoFast` → `Driver.compileTFlatFnTablesWith` →
   ELF64 `.o` linked against pure-C0 `rtC0IoMod` + POSIX `test/lcnf/lcnf_io_shim.c`, with ZERO
   `libleanshared`, ZERO `libgmp`, and ZERO `lcnf_rt.c`).
2. Lean 4's built-in compiler (`lean -c` → `leanc -O3`).

Standalone ELF64 `IO` binaries defined here:
- **`lrat_check_lean` (`lratCheckCliMain`)**: Reads DIMACS CNF + text/binary LRAT proof files via
  `IO.FS.readBinFile`, parses with `Dimacs.parseDimacs` + `Std.Tactic.BVDecide.LRAT.parseLRATProof`,
  verifies with `Std.Tactic.BVDecide.LRAT.check`, emits certificate report (`stdout` + optional
  `--out` file), and returns POSIX exit codes `0` (verified), `1` (rejected), `2` (usage/IO/parse).
- **`aiger_cec_lean` (`aigerCecCliMain`)**: Standalone AIGER 1.9 (`Cec.Seq.parseAiger19`) and
  higher-order `CEH2` miter equivalence checker (`Cec.Model.cecCheckWith`) indexing circuit metrics
  through `Std.HashMap String Int64` (`String.hash`, `mixHash`, `Int64.ofInt`).
- **`sh3_stress_lean` (`sh3RuntimeStressCliMain`)**: Exercises all SH-3 `Init`/`Std`/`IO`
  primitives, `> 64 MiB` live multi-chunk `mmap` heap expansion, `20,000`-deep dynamic DFS worklist
  doubling (`LCNF_C0RT_INIT_WORK_CAP=256`), and `IO.Process.exit`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.SelfHostWaveA3IoKernels

open Std.Internal.Sat
open Std.Tactic.BVDecide.LRAT
open LeanQbe.T.Examples.Dimacs
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Model
open LeanQbeTest.T.SelfHostWaveA1Kernels

/-! ## 1. Shared File Output & Fixture Helpers -/

/-- Write `txt` to `outPath?` (if requested) using explicit `IO.FS.Handle.{mk,putStr,flush}` so
handle creation, buffered write, flush, and `tag 247` RC finalizer close are exercised. -/
def writeOptionalReport (outPath? : Option String) (txt : String) : IO Unit := do
  match outPath? with
  | none => pure ()
  | some p =>
    let h ← IO.FS.Handle.mk p .write
    h.putStr txt
    h.flush

/-- Valid ASCII LRAT proof refuting `lratCnfBytes` (3-variable 8-clause full Boolean cube). -/
def lratTextGoodBytes : ByteArray :=
  ("9 1 2 0 1 2 0\n" ++
   "9 d 1 2 0\n" ++
   "10 1 0 9 3 4 0\n" ++
   "10 d 3 4 9 0\n" ++
   "11 2 0 10 5 6 0\n" ++
   "11 d 5 6 0\n" ++
   "12 0 10 11 7 8 0\n").toUTF8

/-- Valid binary LRAT proof refuting `lratCnfBytes` (`'a'`/`'d'` + LEB128 `2*|lit| + neg`). -/
def lratBinGoodBytes : ByteArray :=
  ByteArray.mk #[
    97, 18, 2, 4, 0, 2, 4, 0,
    100, 2, 4, 0,
    97, 20, 2, 0, 18, 6, 8, 0,
    100, 6, 8, 18, 0,
    97, 22, 4, 0, 20, 10, 12, 0,
    100, 10, 12, 0,
    97, 24, 0, 20, 22, 14, 16, 0
  ]

/-- Forged ASCII LRAT proof referencing deleted clause `1` and missing hint `8` (`check = false`).
-/
def lratTextBadBytes : ByteArray :=
  ("9 1 2 0 1 2 0\n" ++
   "9 d 1 2 0\n" ++
   "10 1 0 1 3 4 0\n" ++
   "11 0 10 7 0\n").toUTF8

/-! ## 2. Standalone `IO` Native Binary #1: `lrat_check_lean` -/

def parseLratCliArgs : List String → Option (String × String × Option String)
  | [cnfPath, lratPath] => some (cnfPath, lratPath, none)
  | [cnfPath, lratPath, "--out", outPath] => some (cnfPath, lratPath, some outPath)
  | _ => none

/-- Standalone `lrat_check_lean` CLI entrypoint (`List String → IO UInt32`). -/
@[noinline] def lratCheckCliMain (args : List String) : IO UInt32 := do
  let _t0 ← IO.monoMsNow
  let some (cnfPath, lratPath, outPath?) := parseLratCliArgs args | do
    IO.eprintln "usage: lrat_check_lean <cnf> <lrat> [--out <report>]"
    return 2
  try
    let cnfBytes ← IO.FS.readBinFile cnfPath
    let lratBytes ← IO.FS.readBinFile lratPath
    let some cnf1 := parseDimacs cnfBytes.toList | do
      IO.eprintln "ERROR: malformed DIMACS CNF"
      return 2
    match parseLRATProof lratBytes with
    | .error err =>
      IO.eprintln s!"ERROR: malformed LRAT proof: {err}"
      return 2
    | .ok acts =>
      let cnf0 := cnfToZeroIndexed cnf1
      let ok := Std.Tactic.BVDecide.LRAT.check acts cnf0
      let out ← IO.getStdout
      if ok then
        let msg := s!"s VERIFIED UNSAT clauses={cnf0.clauses.size} steps={acts.size}"
        out.putStrLn msg
        out.flush
        writeOptionalReport outPath? (msg ++ "\n")
        return 0
      else
        let msg := "s REJECTED"
        out.putStrLn msg
        out.flush
        writeOptionalReport outPath? (msg ++ "\n")
        return 1
  catch _ =>
    IO.eprintln "ERROR: failed to read input file"
    return 2

/-! ## 3. Standalone `IO` Native Binary #2: `aiger_cec_lean` -/

/-- Summarize an `Aiger19` circuit via `Std.HashMap String Int64` (`String.hash` + `mixHash` +
`Int64.ofInt`). -/
def summarizeAiger19Map (a : Aiger19) : String × UInt64 :=
  let m0 : Std.HashMap String Int64 := {}
  let m1 := m0.insert "fields" (Int64.ofInt (Int.ofNat a.nFields))
    |>.insert "I" (Int64.ofInt (Int.ofNat a.base.I))
    |>.insert "L" (Int64.ofInt (Int.ofNat a.base.L))
    |>.insert "O" (Int64.ofInt (Int.ofNat a.base.O))
    |>.insert "A" (Int64.ofInt (Int.ofNat a.base.A))
    |>.insert "B" (Int64.ofInt (Int.ofNat a.bad.size))
    |>.insert "C" (Int64.ofInt (Int.ofNat a.cons.size))
    |>.insert "J" (Int64.ofInt (Int.ofNat a.justice.size))
    |>.insert "F" (Int64.ofInt (Int.ofNat a.fair.size))
  let keys := ["fields", "I", "L", "O", "A", "B", "C", "J", "F"]
  let tag := keys.foldl (fun h k =>
    let v := (m1.getD k 0).toUInt64
    mixHash h (mixHash (String.hash k) v)) (hashAiger19 a 0x7007)
  let line :=
    s!"s AIGER19 fields={m1.getD "fields" 0} I={m1.getD "I" 0} L={m1.getD "L" 0} " ++
    s!"O={m1.getD "O" 0} A={m1.getD "A" 0} B={m1.getD "B" 0} C={m1.getD "C" 0} " ++
    s!"J={m1.getD "J" 0} F={m1.getD "F" 0} tag={tag}"
  (line, tag)

/-- Standalone `aiger_cec_lean` CLI entrypoint (`List String → IO UInt32`). -/
@[noinline] def aigerCecCliMain (args : List String) : IO UInt32 := do
  match args with
  | "aig" :: aigPath :: rest =>
    let outPath? ← match rest with
      | [] => pure none
      | ["--out", p] => pure (some p)
      | _ => IO.eprintln "usage: aiger_cec_lean aig <file> [--out <out>]"; return 2
    try
      let bs ← IO.FS.readBinFile aigPath
      let some aig := parseAiger19 bs.toList | do
        IO.eprintln "ERROR: malformed AIGER 1.9"
        return 2
      let (line, _) := summarizeAiger19Map aig
      IO.println line
      writeOptionalReport outPath? (line ++ "\n")
      return 0
    catch _ =>
      IO.eprintln "ERROR: failed to read AIGER file"
      return 2
  | "cec" :: miterPath :: hintsPath :: rest =>
    let outPath? ← match rest with
      | [] => pure none
      | ["--out", p] => pure (some p)
      | _ => IO.eprintln "usage: aiger_cec_lean cec <miter> <hints> [--out <out>]"; return 2
    try
      let miterBs ← IO.FS.readBinFile miterPath
      let hintsBs ← IO.FS.readBinFile hintsPath
      let satOr : SatOracle := smallSatUnsatW 8
      let artOr : CutArtOracle := smallArtCheckW 4
      let st := cecCheckWith satOr artOr miterBs.toList hintsBs.toList
      if st == 20 then
        let msg := s!"s VERIFIED EQUIVALENT miterBytes={miterBs.size} hintBytes={hintsBs.size}"
        IO.println msg
        writeOptionalReport outPath? (msg ++ "\n")
        return 0
      else if st == 10 then
        let msg := s!"s COUNTEREXAMPLE miterBytes={miterBs.size} hintBytes={hintsBs.size}"
        IO.println msg
        writeOptionalReport outPath? (msg ++ "\n")
        return 10
      else
        let msg := "s REJECTED"
        IO.println msg
        writeOptionalReport outPath? (msg ++ "\n")
        return 1
    catch _ =>
      IO.eprintln "ERROR: failed to read CEC input"
      return 2
  | _ =>
    IO.eprintln "usage: aiger_cec_lean <aig|cec> ..."
    return 2

/-! ## 4. Standalone `IO` Native Binary #3: `sh3_stress_lean`
  (All SH-3 `Init`/`Std` Primitives + `> 64 MiB` Multi-Chunk Heap + `20k`-Deep DFS Worklist) -/

/-- Exercise all SH-3 `String`, `ByteArray`, `String.Slice`, `Std.HashMap`, and `Int64` primitives.
-/
@[noinline] def runSh3PrimitivesCheck (nKeys : Nat) : UInt64 := Id.run do
  let mut mp : Std.HashMap String Int64 := {}
  for i in [0:nKeys] do
    let k := s!"key_{i}_λ_{i % 17}"
    let sign : Int := if i % 2 == 0 then 1 else -1
    let v : Int64 := Int64.ofInt (sign * Int.ofNat (i * 100003 + 7))
    mp := mp.insert k v
  for i in [0 : nKeys / 4] do
    let k := s!"key_{i * 4}_λ_{(i * 4) % 17}"
    mp := mp.insert k (Int64.ofInt (Int.ofNat (i + 99)))

  let mut acc : UInt64 := 0x123456789abcdef0
  for i in [0:nKeys] do
    let k := s!"key_{i}_λ_{i % 17}"
    let got := mp.getD k 0
    acc := mixHash acc (mixHash (String.hash k) got.toUInt64)

  -- String.Slice.hash + memcmpStr (`splitOn` / `startsWith` / `endsWith`)
  let sentence := "alpha::beta_λ::gamma::delta_🚀::omega"
  let parts := sentence.splitOn "::"
  for p in parts do
    let sl := p.toSlice.drop 1
    acc := mixHash acc (hash sl)
  if sentence.startsWith "alpha::" && sentence.endsWith "::omega" then
    acc := mixHash acc 0xa11ce

  -- String.toByteArray, String.fromUTF8?, ByteArray.validateUTF8, ByteArray.hash, copySlice
  let utf8Ba := sentence.toUTF8
  let badUtf8 := ByteArray.mk #[0xc0, 0xaf]
  let badSurr := ByteArray.mk #[0xed, 0xa0, 0x80]
  let vGood := ByteArray.validateUTF8 utf8Ba
  let vBad1 := ByteArray.validateUTF8 badUtf8
  let vBad2 := ByteArray.validateUTF8 badSurr
  let roundTrip := match String.fromUTF8? utf8Ba with
    | some s => s == sentence
    | none => false
  acc := mixHash acc (if vGood && !vBad1 && !vBad2 && roundTrip then ByteArray.hash utf8Ba else 9)

  let b0 := ByteArray.mk #[10, 20, 30, 40, 50, 60]
  let b1 := ByteArray.copySlice b0 1 (ByteArray.mk #[1, 2, 3]) 2 4 false
  let b2 := ByteArray.copySlice b1 0 b1 1 3 false
  let b3 := ByteArray.copySlice b2 2 b2 0 3 true
  acc := mixHash acc (ByteArray.hash b3)

  -- String.Pos.Raw.{set, prev}, String.Internal.{offsetOfPos, posOf, pushn, isPrefixOf}
  let s0 := "aλb"
  let s1 := String.Pos.Raw.set s0 ⟨1⟩ 'x'
  let s2 := String.Pos.Raw.set s1 ⟨1⟩ 'λ'
  let s3 := String.Internal.pushn s2 '!' 3
  let pPrev := (String.Pos.Raw.prev s3 ⟨3⟩).byteIdx
  let offPos := String.Internal.offsetOfPos s3 ⟨3⟩
  let posLam := (String.Internal.posOf s3 'λ').byteIdx
  let pfxOk := String.Internal.isPrefixOf "aλ" s3
  acc := mixHash acc
    ((String.hash s3) ^^^ pPrev.toUInt64 ^^^ offPos.toUInt64 ^^^
      posLam.toUInt64 ^^^ (if pfxOk then 77 else 0))

  -- BigInt (`> 2^128`) Int64.ofInt + signed Int64 div/mod/shiftRight
  let bigBase : Int := Int.ofNat (2 ^ 130) + Int.ofNat 0x0123456789abcdef
  let iPos := Int64.ofInt bigBase
  let iNeg := Int64.ofInt (-bigBase)
  let q := iNeg / (-7 : Int64)
  let r := iNeg % (-7 : Int64)
  let sr := iNeg >>> (5 : Int64)
  acc := mixHash acc (iPos.toUInt64 ^^^ iNeg.toUInt64 ^^^ q.toUInt64 ^^^ r.toUInt64 ^^^ sr.toUInt64)
  return acc

/-- Heap-allocated leaf cell so each spine node owns 2 exclusive object children (`leaf`, `next`),
forcing `lcnf_dec_ref_cold` to accumulate `depth` pending leaves on its iterative DFS worklist. -/
inductive HeapLeaf where
  | mk (a b : UInt64)

/-- Binary-child spine (`field 0 = leaf`, `field 1 = next`): iterative LIFO DFS pops `next` first
and retains every `leaf` on `r->s.work`, growing `len` to `depth + 1` (`> initial work_cap`). -/
inductive DeepChain where
  | nil
  | cons (leaf : HeapLeaf) (next : DeepChain)

def buildDeepChain : Nat → UInt64 → DeepChain → DeepChain
  | 0, _, acc => acc
  | k + 1, v, acc => buildDeepChain k (v + 13) (.cons (.mk v (v ^^^ 0x55aa)) acc)

def sumDeepChain : @& DeepChain → UInt64 → UInt64
  | .nil, acc => acc
  | .cons (.mk a b) nxt, acc => sumDeepChain nxt (mixW64 acc (a + b))

@[noinline] def mkLiveMegabyteBlob (chunkSz i : Nat) : ByteArray :=
  let b0 := ByteArray.emptyWithCapacity (chunkSz + i * 8)
  let b1 := b0.push (i % 251).toUInt8
  let b2 := b1.push ((i * 7 + 3) % 251).toUInt8
  let b3 := b2.push ((i * 13 + 11) % 251).toUInt8
  b3.push ((i * 29 + 5) % 251).toUInt8

/-- Allocate `mbCount` distinct `>= 1 MiB` `ByteArray`s simultaneously (`mbCount = 72` => `> 72 MiB`
live at once, exceeding the legacy `64 MiB` single-slab cap), checksum them, drop them, reuse
`16` `>= 1 MiB` slabs from `large_free`, and build+drop a `depth`-deep `DeepChain` testing dynamic
DFS worklist growth! -/
@[noinline] def runMultiChunkAndWorklistStress (mbCount depth : Nat) : UInt64 := Id.run do
  let chunkSz : Nat := 1024 * 1024
  let mut blobs : Array ByteArray := Array.mkEmpty mbCount
  for i in [0:mbCount] do
    blobs := blobs.push (mkLiveMegabyteBlob chunkSz i)
  let mut h : UInt64 := 0x9988776655443322
  for i in [0:blobs.size] do
    let b := blobs[i]!
    let first4 := (b.get! 0).toUInt64 +
      (b.get! 1).toUInt64 * 257 +
      (b.get! 2).toUInt64 * 65537 +
      (b.get! 3).toUInt64 * 16777219
    h := mixHash h (mixHash b.size.toUInt64 first4)
  -- Drop `blobs` (`> 72 MiB` returned to `large_free`), then reallocate `16` matching slabs!
  blobs := #[]
  for j in [0 : Nat.min mbCount 16] do
    let r1 := mkLiveMegabyteBlob chunkSz j
    h := mixHash h (r1.get! 3).toUInt64
  -- Build and drop a `depth`-node heap chain (triggers dynamic worklist doubling when
  -- `depth > LCNF_C0RT_INIT_WORK_CAP`!)
  let chain := buildDeepChain depth 7 .nil
  let chSum := sumDeepChain chain h
  return chSum

/-- Standalone `sh3_stress_lean` CLI entrypoint (`List String → IO UInt32`). -/
@[noinline] def sh3RuntimeStressCliMain (args : List String) : IO UInt32 := do
  match args with
  | ["prims", tmpFile] =>
    let chk := runSh3PrimitivesCheck 1024
    let hw ← IO.FS.Handle.mk tmpFile .write
    hw.putStr s!"line1:{chk}\nline2:ok\n"
    hw.flush
    let hr ← IO.FS.Handle.mk tmpFile .read
    let l1 ← hr.getLine
    let l2 ← hr.getLine
    let l3 ← hr.getLine
    let out ← IO.getStdout
    out.putStrLn s!"PRIMS chk={chk} l1={l1.trimAscii} l2={l2.trimAscii} eof={l3.isEmpty}"
    out.flush
    return 0
  | ["heap", mbStr, depthStr] =>
    let some mb := mbStr.toNat? | return 2
    let some depth := depthStr.toNat? | return 2
    let chk := runMultiChunkAndWorklistStress mb depth
    IO.println s!"HEAP mb={mb} depth={depth} chk={chk}"
    return 0
  | ["exit", codeStr] =>
    let some c := codeStr.toNat? | return 2
    let out ← IO.getStdout
    out.putStrLn s!"EXITING code={c}"
    out.flush
    IO.Process.exit c.toUInt8
  | _ =>
    IO.eprintln "usage: sh3_stress_lean <prims|heap|exit> ..."
    return 2

end LeanQbeTest.T.SelfHostWaveA3IoKernels
