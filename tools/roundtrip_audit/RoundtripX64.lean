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
1. `oracle1 <out_dir>`:
   Compiles LeanQbe's built-in x86-64 baseline suites plus expanded Tier-0/1
   clean targets (`Ed25519`, `X25519`, `P256Ecc`, `Sha512`, `Codecs`, `Hare`)
   to AT&T `.s`, parses each back through `Kraken.X64.Parser.parse`, lifts to
   `TFlatFn`, recompiles under Profile A (`-O2`) and Profile B (`-O0` + `dceP`),
   and emits `<out_dir>/oracle1_x64.jsonl` + `.s` artifacts.
2. `batch <manifest.tsv> <out_dir>`:
   Reads `<fn_name>\t<raw_s_path>\t<ext_s_path>\t<abi_spec>` rows, runs raw
   `Kraken.X64.Parser.parse` census + `parseX64WithExt` + `liftX64Items` +
   Profile A/B compile, and emits `<out_dir>/results.jsonl` + `.s` artifacts.
3. `census <out_dir>`:
   Runs raw/inlined full-module parse+lift census across `Ed25519`, `X25519`,
   `P256Ecc`, `Sha512`, `Codecs`, and `Hare`, emitting `<out_dir>/census_x64.jsonl`.
4. `dump_c <out_dir>`:
   Emits `PrintC` C99 files (`*.c`) for Oracle 2 `clang -O3 -S` dual-arch audit.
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

private def isSub64Ty : Ty → Bool
  | .bits n => n < 64
  | .bool => true
  | _ => false

private def hasSub64Sig (fn : Fn) : Bool :=
  fn.as.any isSub64Ty || fn.rs.any isSub64Ty

private def ed25519ModInl : Module :=
  (Examples.Crypto.Ed25519.ed25519Mod.optInline 2000).optInline 2000

private def x25519ModInl : Module :=
  Examples.Crypto.X25519.x25519Mod.optInline 200

private def p256EccModInl : Module :=
  (Examples.FiatCrypto.P256Ecc.p256EccMod.optInline 2000).optInline 2000

private def sha512ModInl : Module :=
  Examples.Crypto.Sha512.sha512Mod.optInline 200

private def codecsModInl : Module :=
  Examples.Codecs.codecsModule.optInline 200

private def ed25519LiftableNames : List String :=
  [ "fe_reduce5", "fe_sqr", "fe_sqr_n", "fe_mul_pt", "fe_add_pt", "fe_sub_pt"
  , "fe_inv", "fe_pow252m3", "ed25519_point_add", "ed25519_point_double"
  , "ed25519_scalar_reduce", "ed25519_scalar_muladd"
  , "ed25519_point_double_bytes", "ed25519_scalar_reduce_bytes"
  , "ed25519_point_add_bytes", "ed25519_scalar_muladd_bytes" ]

private def x25519UniqueNames : List String :=
  [ "fe_mul_a24", "fe_cswap2" ]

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

private def collectHareInlFns : List Module → List Fn
  | [] => []
  | m :: ms => (Module.optInline m 100).fns ++ collectHareInlFns ms

private def collectHareRawFns : List Module → List Fn
  | [] => []
  | m :: ms => m.fns ++ collectHareRawFns ms

private def megaParseSkipNames : List String :=
  [ "ed25519_scalarmult", "ed25519_scalarmult_base_raw"
  , "p256_point_add", "p256_scalarmult" ]

private def filterByName (names : List String) (fns : List Fn) : List Fn :=
  fns.filter fun f => names.contains f.name

private def oracle1SuiteFns : List (String × Fn) :=
  let tag (s : String) (fs : List Fn) : List (String × Fn) := fs.map fun f => (s, f)
  let hareFns := filterByName hareLiftableNames
    (collectHareInlFns LeanQbeTest.T.HareCompileFixture.allCompiledHareMods)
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
  tag "LratTrim" Examples.LratTrim.lratTrimFns ++
  tag "Ed25519" (filterByName ed25519LiftableNames ed25519ModInl.fns) ++
  tag "X25519" (filterByName x25519UniqueNames x25519ModInl.fns) ++
  tag "P256Ecc" (filterByName p256EccLiftableNames p256EccModInl.fns) ++
  tag "Sha512" (filterByName sha512LiftableNames sha512ModInl.fns) ++
  tag "Codecs" codecsModInl.fns ++
  tag "Hare" hareFns

private def runOracle1 (outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let mut jsonLines : Array String := #[]
  for (suite, fn) in oracle1SuiteFns do
    let key := s!"{suite}__{fn.name}"
    let mRet := if fn.rs.length > 1 then "true" else "false"
    let s64 := if hasSub64Sig fn then "true" else "false"
    match compileX64Fn OptConfig.o2 fn with
    | .error e =>
      jsonLines := jsonLines.push <| jsonObj
        [ ("suite", jsonStr suite), ("fn", jsonStr fn.name), ("arch", jsonStr "x86_64")
        , ("arg_count", toString fn.as.length), ("ret_count", toString fn.rs.length)
        , ("multi_ret_truncated", mRet), ("has_sub64_ty", s64)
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
        , ("arg_count", toString fn.as.length)
        , ("ret_count", toString fn.rs.length)
        , ("multi_ret_truncated", mRet)
        , ("has_sub64_ty", s64)
        , ("detail", recJson) ]
      jsonLines := jsonLines.push fullJson
  IO.FS.writeFile (outDir / "oracle1_x64.jsonl") ("\n".intercalate jsonLines.toList ++ "\n")
  return 0

private def probeCensusFn (suite : String) (fn : Fn) : IO String := do
  let mRet := if fn.rs.length > 1 then "true" else "false"
  let s64 := if hasSub64Sig fn then "true" else "false"
  let baseFields :=
    [ ("suite", jsonStr suite), ("fn", jsonStr fn.name), ("arch", jsonStr "x86_64")
    , ("arg_count", toString fn.as.length), ("ret_count", toString fn.rs.length)
    , ("multi_ret_truncated", mRet), ("has_sub64_ty", s64) ]
  if megaParseSkipNames.contains fn.name then
    return jsonObj <| baseFields ++
      [ ("compiled", "true"), ("parsed", "false"), ("lifted", "false")
      , ("before_dir_insns", "0")
      , ("error", jsonStr "parse_depth_limit: Kraken.Parser.parse maxRecDepth") ]
  match compileX64Fn {} fn with
  | .error e =>
    return jsonObj <| baseFields ++
      [ ("compiled", "false"), ("parsed", "false"), ("lifted", "false")
      , ("error", jsonStr s!"compile: {e}") ]
  | .ok (dirs0, asm0) =>
    let insns := countX64Dirs dirs0
    match ← parseX64Asm asm0 with
    | .error e =>
      return jsonObj <| baseFields ++
        [ ("compiled", "true"), ("parsed", "false"), ("lifted", "false")
        , ("before_dir_insns", toString insns), ("error", jsonStr s!"parse: {e}") ]
    | .ok prog =>
      let abi := mkX64PositionalAbi fn.name fn.as.length (!fn.rs.isEmpty)
      match liftX64Program fn.name prog (some abi) with
      | .error e =>
        return jsonObj <| baseFields ++
          [ ("compiled", "true"), ("parsed", "true"), ("lifted", "false")
          , ("before_dir_insns", toString insns), ("error", jsonStr s!"lift: {e}") ]
      | .ok lifted =>
        return jsonObj <| baseFields ++
          [ ("compiled", "true"), ("parsed", "true"), ("lifted", "true")
          , ("wf_ok", if lifted.wfOk then "true" else "false")
          , ("no_hlt_ok", if lifted.noHltOk then "true" else "false")
          , ("before_dir_insns", toString insns), ("error", jsonStr "") ]

private def filterNotIn (excl : List String) (fns : List Fn) : List Fn :=
  fns.filter fun f => !(excl.contains f.name)

private def censusSuiteFns : List (String × Fn) :=
  let tag (s : String) (fs : List Fn) : List (String × Fn) := fs.map fun f => (s, f)
  let hareRaw := collectHareRawFns LeanQbeTest.T.HareCompileFixture.allCompiledHareMods
  let hareInl := collectHareInlFns LeanQbeTest.T.HareCompileFixture.allCompiledHareMods
  tag "Ed25519" (filterNotIn ed25519LiftableNames ed25519ModInl.fns) ++
  tag "X25519" (filterByName ["x25519_scalarmult", "x25519_bytes"] x25519ModInl.fns) ++
  tag "P256Ecc" (filterNotIn p256EccLiftableNames p256EccModInl.fns) ++
  tag "Sha512" (filterNotIn sha512LiftableNames sha512ModInl.fns) ++
  tag "HareRaw" hareRaw ++
  tag "Hare" (filterNotIn hareLiftableNames hareInl)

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
  let hareFns := filterByName hareLiftableNames
    (collectHareInlFns LeanQbeTest.T.HareCompileFixture.allCompiledHareMods)
  writePrintCFile outDir "ed25519" Examples.Crypto.Ed25519.ed25519Mod.fns
  writePrintCFile outDir "x25519" Examples.Crypto.X25519.x25519Mod.fns
  writePrintCFile outDir "p256_ecc" Examples.FiatCrypto.P256Ecc.p256EccMod.fns
  writePrintCFile outDir "sha512" Examples.Crypto.Sha512.sha512Mod.fns
  writePrintCFile outDir "codecs" Examples.Codecs.codecsModule.fns
  writePrintCFile outDir "hare_pure" hareFns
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
  | ["census", outDir] => runCensus outDir
  | ["dump_c", outDir] => runDumpC outDir
  | _ =>
    IO.eprintln "Usage: RoundtripX64.lean <oracle1|census|dump_c out_dir | batch m.tsv out_dir>"
    return 2
