/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Examples.LitmusProgsProg
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.LratTrimProg
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.UnionFindProg
import LeanQbeTest.T.AsmLiftX64

/-!
# Batch x86-64 Assembly Roundtrip CLI Driver (`tools/roundtrip_audit/RoundtripX64.lean`)

Invoked via `lake env lean --run tools/roundtrip_audit/RoundtripX64.lean <mode> ...`:
1. `oracle1 <out_dir>`:
   Compiles LeanQbe's built-in x86-64 benchmark/example functions (`Litmus`, `Collatz`,
   `Bignum`/`Curve25519`, `UnionFind`, `LratBytes`, `LratTrim`) to AT&T `.s`, parses each back
   through `Kraken.X64.Parser.parse`, lifts to `TFlatFn`, recompiles under Profile A (`-O2`) and
   Profile B (`-O0` + `dceP`), and emits `<out_dir>/results.jsonl` + `.s` artifacts.
2. `batch <manifest.tsv> <out_dir>`:
   Reads `<fn_name>\t<raw_s_path>\t<ext_s_path>\t<abi_spec>` rows, runs raw
   `Kraken.X64.Parser.parse` census + `parseX64WithExt` + `liftX64Items` + Profile A/B compile,
   and emits `<out_dir>/results.jsonl` + `<fn>_after_o2.s` / `<fn>_after_o0.s`.
-/

set_option autoImplicit false

open LeanQbe.T LeanQbeTest.T.AsmLift LeanQbeTest.T.AsmLiftX64

private def profileBCfg : OptConfig :=
  { OptConfig.o0 with dceP := true, dcePRounds := 1 }

private def parseAbiArg (fnName spec : String) : Option AbiSpec :=
  let s := spec.trimAscii.toString
  if s.isEmpty || s == "auto" then none
  else
    match s.splitOn ":" with
    | [aStr, rStr] =>
      match aStr.toNat?, rStr.toNat? with
      | some na, some nr => some (mkX64PositionalAbi fnName na (nr > 0))
      | _, _ => none
    | _ => none

private def countX64Dirs (ds : List Directive) : Nat :=
  ds.foldl (fun acc d => match d with | .instr _ => acc + 1 | _ => acc) 0

private def runOneAsmFile (fnName rawPath extPath abiStr : String) (outDir : System.FilePath) :
    IO String := do
  let rawText ← IO.FS.readFile rawPath
  let rawParseRes ← parseX64Asm rawText
  let (rawParsedOk, rawParseErr) :=
    match rawParseRes with
    | .ok _ => (true, "")
    | .error e => (false, e)
  let extParseRes : Except String (List X64Item × Nat) ←
    if rawPath == extPath then
      pure (rawParseRes.map fun prog => (prog.map X64Item.kraken, 0))
    else do
      let extText ← IO.FS.readFile extPath
      parseX64WithExt extText
  match extParseRes with
  | .error e =>
    return jsonObj
      [ ("fn", jsonStr fnName)
      , ("arch", jsonStr "x86_64")
      , ("raw_kraken_parsed", if rawParsedOk then "true" else "false")
      , ("raw_parse_error", jsonStr rawParseErr)
      , ("ext_parsed", "false")
      , ("lifted", "false")
      , ("error", jsonStr s!"parse: {e}") ]
  | .ok (items, extCount) =>
    let abi? := parseAbiArg fnName abiStr
    match liftX64Items fnName items abi? with
    | .error e =>
      return jsonObj
        [ ("fn", jsonStr fnName)
        , ("arch", jsonStr "x86_64")
        , ("raw_kraken_parsed", if rawParsedOk then "true" else "false")
        , ("raw_parse_error", jsonStr rawParseErr)
        , ("ext_parsed", "true")
        , ("ext_op_count", toString extCount)
        , ("in_insns", toString (countX64Insns items))
        , ("lifted", "false")
        , ("error", jsonStr s!"lift: {e}") ]
    | .ok lifted =>
      let o2Path := outDir / s!"{fnName}_after_o2.s"
      let o0Path := outDir / s!"{fnName}_after_o0.s"
      match compileX64Flat OptConfig.o2 lifted.fn, compileX64Flat profileBCfg lifted.fn with
      | .ok (dirsA, asmA, elfA), .ok (dirsB, asmB, _) =>
        IO.FS.writeFile o2Path (asmA ++ "\n")
        IO.FS.writeFile o0Path (asmB ++ "\n")
        let elfOk := match elfA with | .ok bs => !bs.isEmpty | .error _ => false
        return jsonObj
          [ ("fn", jsonStr fnName)
          , ("arch", jsonStr "x86_64")
          , ("raw_kraken_parsed", if rawParsedOk then "true" else "false")
          , ("raw_parse_error", jsonStr rawParseErr)
          , ("ext_parsed", "true")
          , ("ext_op_count", toString extCount)
          , ("lifted", "true")
          , ("wf_ok", if lifted.wfOk then "true" else "false")
          , ("no_hlt_ok", if lifted.noHltOk then "true" else "false")
          , ("elf_ok", if elfOk then "true" else "false")
          , ("blocks", toString lifted.blocks)
          , ("in_insns", toString lifted.inInsns)
          , ("lifted_insns", toString lifted.liftedInsns)
          , ("peak_live_regs", toString lifted.hints.peakLiveRegs)
          , ("stack_promoted", toString lifted.hints.stackSlotsPromoted)
          , ("out_o2_insns", toString (countX64Dirs dirsA))
          , ("out_o0_insns", toString (countX64Dirs dirsB))
          , ("after_o2_path", jsonStr o2Path.toString)
          , ("after_o0_path", jsonStr o0Path.toString) ]
      | .error e, _ =>
        return jsonObj
          [ ("fn", jsonStr fnName)
          , ("arch", jsonStr "x86_64")
          , ("raw_kraken_parsed", if rawParsedOk then "true" else "false")
          , ("ext_parsed", "true")
          , ("lifted", "true")
          , ("compiled", "false")
          , ("error", jsonStr s!"compile_o2: {e}") ]
      | _, .error e =>
        return jsonObj
          [ ("fn", jsonStr fnName)
          , ("arch", jsonStr "x86_64")
          , ("raw_kraken_parsed", if rawParsedOk then "true" else "false")
          , ("ext_parsed", "true")
          , ("lifted", "true")
          , ("compiled", "false")
          , ("error", jsonStr s!"compile_o0: {e}") ]

private def oracle1SuiteFns : List (String × Fn) :=
  let tag (s : String) (fs : List Fn) : List (String × Fn) := fs.map fun f => (s, f)
  tag "Litmus"
    [ Examples.Litmus.tracer
    , Examples.Litmus.ifelse
    , Examples.Litmus.sumto
    , Examples.Litmus.evenodd
    , Examples.Litmus.nested
    , Examples.Litmus.swap
    , Examples.Litmus.spill10
    , Examples.Litmus.inc
    , Examples.Litmus.check ] ++
  tag "Collatz" [Examples.Native.Collatz.collatzCheckFn] ++
  tag "Curve25519"
    [ Examples.Bignum.mul4x4Fn
    , Examples.Bignum.addMod25519Fn
    , Examples.Bignum.subMod25519Fn ] ++
  tag "UnionFind" Examples.UnionFind.ufFns ++
  tag "LratBytes" Examples.LratBytes.lratBytesFns ++
  tag "LratTrim" Examples.LratTrim.lratTrimFns

private def runOracle1 (outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let mut jsonLines : Array String := #[]
  for (suite, fn) in oracle1SuiteFns do
    let key := s!"{suite}__{fn.name}"
    match compileX64Fn OptConfig.o2 fn with
    | .error e =>
      jsonLines := jsonLines.push <| jsonObj
        [ ("suite", jsonStr suite), ("fn", jsonStr fn.name), ("arch", jsonStr "x86_64")
        , ("lifted", "false"), ("error", jsonStr s!"emit_before: {e}") ]
    | .ok (dirs0, asm0) =>
      let beforePath := outDir / s!"{key}_before.s"
      IO.FS.writeFile beforePath (asm0 ++ "\n")
      let abiStr := s!"{fn.as.length}:{fn.rs.length}"
      let recJson ← runOneAsmFile key beforePath.toString beforePath.toString abiStr outDir
      let fullJson := jsonObj
        [ ("suite", jsonStr suite)
        , ("orig_fn", jsonStr fn.name)
        , ("before_path", jsonStr beforePath.toString)
        , ("before_dir_insns", toString (countX64Dirs dirs0))
        , ("detail", recJson) ]
      jsonLines := jsonLines.push fullJson
  IO.FS.writeFile (outDir / "oracle1_x64.jsonl") ("\n".intercalate jsonLines.toList ++ "\n")
  return 0

private def runBatch (manifestPath : System.FilePath) (outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let raw ← IO.FS.readFile manifestPath
  let mut jsonLines : Array String := #[]
  for line in raw.splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then continue
    match s.splitOn "\t" with
    | [fnName, rawP, extP, abiStr] =>
      let recJson ← runOneAsmFile fnName rawP extP abiStr outDir
      jsonLines := jsonLines.push recJson
    | _ =>
      IO.eprintln s!"RoundtripX64: malformed manifest row: {s}"
      return 2
  IO.FS.writeFile (outDir / "results.jsonl") ("\n".intercalate jsonLines.toList ++ "\n")
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["oracle1", outDir] => runOracle1 outDir
  | ["batch", manifest, outDir] => runBatch manifest outDir
  | _ =>
    IO.eprintln "Usage: RoundtripX64.lean <oracle1 out_dir | batch manifest.tsv out_dir>"
    return 2
