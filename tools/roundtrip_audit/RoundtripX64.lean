/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Driver
import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Examples.Codecs.Program
import LeanQbe.T.Examples.Crypto.Ed25519.Program
import LeanQbe.T.Examples.Crypto.Sha512.Program
import LeanQbe.T.Examples.Crypto.X25519.Program
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Program
import LeanQbe.T.Examples.LitmusProgsProg
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.LratTrimProg
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.PrintC
import LeanQbeTest.T.AsmLiftX64
import LeanQbeTest.T.HareCompileFixture

/-!
# Batch x86-64 Assembly Roundtrip CLI Driver (`tools/roundtrip_audit/RoundtripX64.lean`)

Invoked via `lake env lean --run tools/roundtrip_audit/RoundtripX64.lean <mode> ...`:
1. `oracle1 <out_dir>`: compiles LeanQbe's built-in x86-64 suites to AT&T `.s`, parses back via
   `Kraken.X64.Parser.parse`, lifts to `TFlatFn`, recompiles under Profile A (`-O2`) and Profile B
   (`-O0` + `dceP`), and emits `<out_dir>/oracle1_x64.jsonl` + `.s` artifacts.
2. `batch <manifest.tsv> <out_dir>`: processes `<fn>\t<raw_s>\t<ext_s>\t<abi>` rows into
   `<out_dir>/results.jsonl` + `.s` artifacts.
3. `census <out_dir>`: full-module parse+lift census emitted to `<out_dir>/census_x64.jsonl`.
4. `dump_c <out_dir>`: emits `PrintC` C99 files (`*.c`) for Oracle 2 `clang -O3 -S` audit.
-/

set_option autoImplicit false

open Kraken.X64
open LeanQbe.T LeanQbeTest.T.AsmLift LeanQbeTest.T.AsmLiftX64

private def profileBCfg : OptConfig :=
  { OptConfig.o0 with dceP := true, dcePRounds := 1 }

private def boolJson (b : Bool) : String :=
  if b then "true" else "false"

private def parseAbiArg (fnName spec : String) : Option AbiSpec :=
  let s := spec.trimAscii.toString
  if s.isEmpty || s == "auto" then none
  else match s.splitOn ":" with
    | [aStr, rStr] =>
      match aStr.toNat?, rStr.toNat? with
      | some na, some nr => some (mkX64PositionalAbi fnName na (nr > 0))
      | _, _ => none
    | _ => none

private def countX64Dirs (ds : List Directive) : Nat :=
  ds.foldl (fun acc d => match d with | .instr _ => acc + 1 | _ => acc) 0

private def fnSigFields (suite : String) (fn : Fn) : List (String × String) :=
  let isSub64 : Ty → Bool | .bits n => n < 64 | .bool => true | _ => false
  let s64 := fn.as.any isSub64 || fn.rs.any isSub64
  [ ("suite", jsonStr suite), ("fn", jsonStr fn.name), ("arch", jsonStr "x86_64")
  , ("arg_count", toString fn.as.length), ("ret_count", toString fn.rs.length)
  , ("multi_ret_truncated", boolJson (fn.rs.length > 1)), ("has_sub64_ty", boolJson s64) ]

private def runOneAsmFile (fnName rawPath extPath abiStr : String) (outDir : System.FilePath) :
    IO String := do
  let rawText ← IO.FS.readFile rawPath
  let rawParseRes ← parseX64Asm rawText
  let (rawParsedOk, rawParseErr) :=
    match rawParseRes with | .ok _ => (true, "") | .error e => (false, e)
  let base :=
    [ ("fn", jsonStr fnName), ("arch", jsonStr "x86_64")
    , ("raw_kraken_parsed", boolJson rawParsedOk), ("raw_parse_error", jsonStr rawParseErr) ]
  let extParseRes : Except String (List X64Item × Nat) ←
    if rawPath == extPath then
      pure (rawParseRes.map fun prog => (prog.map X64Item.kraken, 0))
    else
      IO.FS.readFile extPath >>= parseX64WithExt
  match extParseRes with
  | .error e =>
    return jsonObj <| base ++
      [ ("ext_parsed", "false"), ("lifted", "false"), ("error", jsonStr s!"parse: {e}") ]
  | .ok (items, extCount) =>
    match liftX64Items fnName items (parseAbiArg fnName abiStr) with
    | .error e =>
      return jsonObj <| base ++
        [ ("ext_parsed", "true"), ("ext_op_count", toString extCount)
        , ("in_insns", toString (countX64Insns items)), ("lifted", "false")
        , ("error", jsonStr s!"lift: {e}") ]
    | .ok lifted =>
      let o2Path := outDir / s!"{fnName}_after_o2.s"
      let o0Path := outDir / s!"{fnName}_after_o0.s"
      let compileErr (stage e : String) :=
        jsonObj
          [ ("fn", jsonStr fnName), ("arch", jsonStr "x86_64")
          , ("raw_kraken_parsed", boolJson rawParsedOk), ("ext_parsed", "true")
          , ("lifted", "true"), ("compiled", "false"), ("error", jsonStr s!"{stage}: {e}") ]
      match compileX64Flat OptConfig.o2 lifted.fn, compileX64Flat profileBCfg lifted.fn with
      | .ok (dirsA, asmA, elfA), .ok (dirsB, asmB, _) =>
        IO.FS.writeFile o2Path (asmA ++ "\n")
        IO.FS.writeFile o0Path (asmB ++ "\n")
        let elfOk := match elfA with | .ok bs => !bs.isEmpty | .error _ => false
        return jsonObj <| base ++
          [ ("ext_parsed", "true"), ("ext_op_count", toString extCount), ("lifted", "true")
          , ("wf_ok", boolJson lifted.wfOk), ("no_hlt_ok", boolJson lifted.noHltOk)
          , ("elf_ok", boolJson elfOk), ("blocks", toString lifted.blocks)
          , ("in_insns", toString lifted.inInsns), ("lifted_insns", toString lifted.liftedInsns)
          , ("peak_live_regs", toString lifted.hints.peakLiveRegs)
          , ("stack_promoted", toString lifted.hints.stackSlotsPromoted)
          , ("out_o2_insns", toString (countX64Dirs dirsA))
          , ("out_o0_insns", toString (countX64Dirs dirsB))
          , ("after_o2_path", jsonStr o2Path.toString)
          , ("after_o0_path", jsonStr o0Path.toString) ]
      | .error e, _ => return compileErr "compile_o2" e
      | _, .error e => return compileErr "compile_o0" e

private def ed25519ModInl : Module :=
  (Examples.Crypto.Ed25519.ed25519Mod.optInline 2000).optInline 2000
private def x25519ModInl : Module := Examples.Crypto.X25519.x25519Mod.optInline 200
private def p256EccModInl : Module :=
  (Examples.FiatCrypto.P256Ecc.p256EccMod.optInline 2000).optInline 2000
private def sha512ModInl : Module := Examples.Crypto.Sha512.sha512Mod.optInline 200
private def codecsModInl : Module := Examples.Codecs.codecsModule.optInline 200

private def ed25519LiftableNames : List String :=
  [ "fe_reduce5", "fe_sqr", "fe_sqr_n", "fe_mul_pt", "fe_add_pt", "fe_sub_pt"
  , "fe_inv", "fe_pow252m3", "ed25519_point_add", "ed25519_point_double"
  , "ed25519_scalar_reduce", "ed25519_scalar_muladd"
  , "ed25519_point_double_bytes", "ed25519_scalar_reduce_bytes"
  , "ed25519_point_add_bytes", "ed25519_scalar_muladd_bytes" ]
private def x25519UniqueNames : List String := ["fe_mul_a24", "fe_cswap2"]
private def p256EccLiftableNames : List String :=
  [ "p256_mul", "p256_sqr", "p256_add", "p256_sub", "p256_opp", "p256_selectznz"
  , "p256_fe_sqr_n", "p256_fe_inv", "p256_point_neg", "p256_point_double" ]
private def sha512LiftableNames : List String :=
  [ "sha512_init_k", "sha512_init_iv", "sha512_store_be", "sha512_compress_w"
  , "sha512_compress", "sha512_compress_blocks", "sha512_finalize_tail" ]
private def hareLiftableNames : List String :=
  [ "rune_roundtrip_store", "wrap_add_one", "shl_i32", "shl_u32_by_i32"
  , "slice_sum", "checked_div", "classify_div_res", "propagate_div"
  , "switch_classify", "iter_countdown", "defer_lifo_normal"
  , "defer_return_order", "defer_scoped_yield", "defer_try_prop"
  , "nullable_deref_or", "uintptr_to_ptr", "safe_read"
  , "read_and_log", "entry", "hare_count" ]
private def megaParseSkipNames : List String :=
  ["ed25519_scalarmult", "ed25519_scalarmult_base_raw", "p256_point_add", "p256_scalarmult"]

private def hareInlFns : List Fn :=
  LeanQbeTest.T.HareCompileFixture.allCompiledHareMods.flatMap fun m => (m.optInline 100).fns

private def filterByName (keep : Bool) (names : List String) (fns : List Fn) : List Fn :=
  fns.filter fun f => names.contains f.name == keep

private def tagSuite (s : String) (fs : List Fn) : List (String × Fn) :=
  fs.map fun f => (s, f)

private def oracle1SuiteFns : List (String × Fn) :=
  tagSuite "Litmus"
    [ Examples.Litmus.tracer, Examples.Litmus.ifelse, Examples.Litmus.sumto
    , Examples.Litmus.evenodd, Examples.Litmus.nested, Examples.Litmus.swap
    , Examples.Litmus.spill10, Examples.Litmus.inc, Examples.Litmus.check ] ++
  tagSuite "Collatz" [Examples.Native.Collatz.collatzCheckFn] ++
  tagSuite "Curve25519"
    [Examples.Bignum.mul4x4Fn, Examples.Bignum.addMod25519Fn, Examples.Bignum.subMod25519Fn] ++
  tagSuite "UnionFind" Examples.UnionFind.ufFns ++
  tagSuite "LratBytes" Examples.LratBytes.lratBytesFns ++
  tagSuite "LratTrim" Examples.LratTrim.lratTrimFns ++
  tagSuite "Ed25519" (filterByName true ed25519LiftableNames ed25519ModInl.fns) ++
  tagSuite "X25519" (filterByName true x25519UniqueNames x25519ModInl.fns) ++
  tagSuite "P256Ecc" (filterByName true p256EccLiftableNames p256EccModInl.fns) ++
  tagSuite "Sha512" (filterByName true sha512LiftableNames sha512ModInl.fns) ++
  tagSuite "Codecs" codecsModInl.fns ++
  tagSuite "Hare" (filterByName true hareLiftableNames hareInlFns)

private def censusSuiteFns : List (String × Fn) :=
  let hareRaw := LeanQbeTest.T.HareCompileFixture.allCompiledHareMods.flatMap (·.fns)
  tagSuite "Ed25519" (filterByName false ed25519LiftableNames ed25519ModInl.fns) ++
  tagSuite "X25519" (filterByName true ["x25519_scalarmult", "x25519_bytes"] x25519ModInl.fns) ++
  tagSuite "P256Ecc" (filterByName false p256EccLiftableNames p256EccModInl.fns) ++
  tagSuite "Sha512" (filterByName false sha512LiftableNames sha512ModInl.fns) ++
  tagSuite "HareRaw" hareRaw ++
  tagSuite "Hare" (filterByName false hareLiftableNames hareInlFns)

private def runOracle1 (outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let mut jsonLines : Array String := #[]
  for (suite, fn) in oracle1SuiteFns do
    let key := s!"{suite}__{fn.name}"
    match compileX64Fn OptConfig.o2 fn with
    | .error e =>
      jsonLines := jsonLines.push <| jsonObj <| fnSigFields suite fn ++
        [("lifted", "false"), ("error", jsonStr s!"emit_before: {e}")]
    | .ok (dirs0, asm0) =>
      let beforePath := outDir / s!"{key}_before.s"
      IO.FS.writeFile beforePath (asm0 ++ "\n")
      let recJson ← runOneAsmFile key beforePath.toString beforePath.toString
        s!"{fn.as.length}:{fn.rs.length}" outDir
      let sig := (fnSigFields suite fn).drop 3
      jsonLines := jsonLines.push <| jsonObj <|
        [ ("suite", jsonStr suite), ("orig_fn", jsonStr fn.name)
        , ("before_path", jsonStr beforePath.toString)
        , ("before_dir_insns", toString (countX64Dirs dirs0)) ] ++ sig ++ [("detail", recJson)]
  IO.FS.writeFile (outDir / "oracle1_x64.jsonl") ("\n".intercalate jsonLines.toList ++ "\n")
  return 0

private def probeCensusFn (suite : String) (fn : Fn) : IO String := do
  let base := fnSigFields suite fn
  let mkRes (comp parsed lifted : Bool) (insns : Option Nat) (extra : List (String × String)) :=
    let iField := match insns with | some n => [("before_dir_insns", toString n)] | none => []
    jsonObj <| base ++
      [("compiled", boolJson comp), ("parsed", boolJson parsed), ("lifted", boolJson lifted)] ++
      iField ++ extra
  if megaParseSkipNames.contains fn.name then
    return mkRes true false false (some 0)
      [("error", jsonStr "parse_depth_limit: Kraken.Parser.parse maxRecDepth")]
  match compileX64Fn {} fn with
  | .error e => return mkRes false false false none [("error", jsonStr s!"compile: {e}")]
  | .ok (dirs0, asm0) =>
    let insns := countX64Dirs dirs0
    match ← parseX64Asm asm0 with
    | .error e => return mkRes true false false (some insns) [("error", jsonStr s!"parse: {e}")]
    | .ok prog =>
      let abi := mkX64PositionalAbi fn.name fn.as.length (!fn.rs.isEmpty)
      match liftX64Program fn.name prog (some abi) with
      | .error e => return mkRes true true false (some insns) [("error", jsonStr s!"lift: {e}")]
      | .ok lifted =>
        return jsonObj <| base ++
          [ ("compiled", "true"), ("parsed", "true"), ("lifted", "true")
          , ("wf_ok", boolJson lifted.wfOk), ("no_hlt_ok", boolJson lifted.noHltOk)
          , ("before_dir_insns", toString insns), ("error", jsonStr "") ]

private def runCensus (outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let mut lines : Array String := #[]
  for (suite, fn) in censusSuiteFns do
    lines := lines.push (← probeCensusFn suite fn)
  IO.FS.writeFile (outDir / "census_x64.jsonl") ("\n".intercalate lines.toList ++ "\n")
  return 0

private def writePrintCFile (outDir : System.FilePath) (name : String) (fns : List Fn) :
    IO Unit := do
  match PrintC.ppModule fns with
  | .error e => throw <| IO.userError s!"PrintC failed on {name}: {e}"
  | .ok c => IO.FS.writeFile (outDir / s!"{name}.c") c

private def runDumpC (outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  writePrintCFile outDir "ed25519" Examples.Crypto.Ed25519.ed25519Mod.fns
  writePrintCFile outDir "x25519" Examples.Crypto.X25519.x25519Mod.fns
  writePrintCFile outDir "p256_ecc" Examples.FiatCrypto.P256Ecc.p256EccMod.fns
  writePrintCFile outDir "sha512" Examples.Crypto.Sha512.sha512Mod.fns
  writePrintCFile outDir "codecs" Examples.Codecs.codecsModule.fns
  writePrintCFile outDir "hare_pure" (filterByName true hareLiftableNames hareInlFns)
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
      jsonLines := jsonLines.push (← runOneAsmFile fnName rawP extP abiStr outDir)
    | _ =>
      IO.eprintln s!"RoundtripX64: malformed manifest row: {s}"
      return 2
  IO.FS.writeFile (outDir / "results.jsonl") ("\n".intercalate jsonLines.toList ++ "\n")
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["oracle1", outDir] => runOracle1 outDir
  | ["batch", manifest, outDir] => runBatch manifest outDir
  | ["census", outDir] => runCensus outDir
  | ["dump_c", outDir] => runDumpC outDir
  | _ =>
    IO.eprintln "Usage: RoundtripX64.lean <oracle1|census|dump_c out_dir | batch m.tsv out_dir>"
    return 2
