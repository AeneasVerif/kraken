/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.L0CardFast
import LeanQbe.T.InlinePlan
import Bench.NumOpt.Cases
import Common.ExecJit
import Common.MetaBench

/-!
# `Bench.NumOpt.L0CardBench`: Live LeanQbe W^X JIT vs `g++ -O3` Benchmark (`l0_card_bench`)

Benchmarks the Stage-1 `bwen_l0_card_fast.h` solver (`bwenStage1L0CardImg`, exporting both
`bwen_l0_card_fast_solve_bytes` and `bwen_l0_card_fast_path_bytes`) natively on x86-64 via zero-copy
`RoBuf.withLoaded` + `Code.runWithRo` against a `g++ -O3 -march=native` reference binary across
EM spectral datasets (`Ext 1` `M=1`, `Ext 2` `q=1..Q`, `Ext 3` `M=10,20`, and `comp_distinct`).
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg
open Common.ExecJit Common.MetaBench
open Bench.NumOpt.Cases

private def cAlign8 (x : Nat) : Nat := Bench.NumOpt.Cases.align8 x
private def cReadU64LE (ba : ByteArray) (off : Nat) : UInt64 := Bench.NumOpt.Cases.readU64LE ba off

private def l0CardMaxP : Nat := 16384
private def l0CardMaxK : Nat := 64
private def l0CardMaxM : Nat := 64
private def l0CardGramP : Nat := 256
private def l0CardCacheCols : Nat := 512
private def l0CardMaxWs : Nat := 64
private def l0CardMaxTree : Nat := 131072
private def l0CardMaxFix : Nat := 524288
private def l0CardCfgHdr : Nat := 56
private def l0CardOutHdr : Nat := 64
private def l0CardPathRec : Nat := 64
private def iv64DotMaxN : Nat := 2251799813685248

private def l0CardFlagScreen : UInt64 := 1
private def l0CardFlagExactK : UInt64 := 2
private def l0CardFlagRelTol : UInt64 := 4
private def l0CardFlagGram : UInt64 := 8
private def l0CardFlagStrong : UInt64 := 16
private def l0CardFlagCompDistinct : UInt64 := 32

private def l0CardWorkBytes (n p kMax poolM : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > l0CardMaxP then 0
  else if kMax == 0 || kMax > p || kMax > l0CardMaxK then 0
  else if poolM == 0 || poolM > l0CardMaxM then 0
  else if n >= iv64DotMaxN || p >= iv64DotMaxN - 2 then 0
  else
    let ps := cAlign8 p
    let sz0 := l0CardOutHdr + p * 8 + poolM * 16 +
      cAlign8 (poolM * kMax * 4) + poolM * kMax * 8 + 104 + 1008 + 7 * p * 8
    let szGram :=
      if p <= l0CardGramP then 2 * p * p * 8
      else l0CardCacheCols * p * 8 + cAlign8 (l0CardCacheCols * 4) +
        l0CardCacheCols * 8 + cAlign8 (p * 4)
    let szRest := 4 * n * 8 + 12 * p * 8 + 5 * ps +
      15 * l0CardMaxWs * 8 + 2 * l0CardMaxWs * l0CardMaxWs * 8 +
      (l0CardMaxK + 4) * 8 + 7 * (l0CardMaxK + 2) * 8 +
      16 * (l0CardMaxK + 2) * 8 +
      l0CardMaxTree * 40 + l0CardMaxTree * 16 + l0CardMaxFix * 8
    sz0 + szGram + szRest

private def l0CardPathWorkBytes (n p qMax : Nat) : Nat :=
  let base := l0CardWorkBytes n p qMax 1
  if base == 0 then 0 else base + qMax * (l0CardPathRec + p * 8)

private structure CliOpts where
  mode : String := "ext1"
  kCap : Nat := 3
  poolM : Nat := 1
  poolMSet : Bool := false
  tolRel : Float := 1e-4
  maxMs : Nat := 10000
  maxNodes : Nat := 200000
  exactK : Bool := false
  rhoFloor : Float := 1e-4
  lam0Val : Float := 0.0
  reps : Nat := 1
  bwn1Files : Array String := #[]
  compIdsPath? : Option String := none
  refBin? : Option String := none
  tmpDir : System.FilePath := "/tmp/l0_card_bench_ref"
  dumpImgPath? : Option String := none
  dumpBinPath? : Option String := none
  suiteTsv? : Option String := none
  outCsv? : Option String := none
  deriving Inhabited

private def parseSciFloat (raw : String) : IO Float := do
  let s := raw.trimAscii.toString.replace "E" "e"
  let parts := s.splitOn "e"
  match parts with
  | [mantStr] => parseFloatStr mantStr
  | [mantStr, expStr] =>
    let mant ← parseFloatStr mantStr
    let neg := expStr.startsWith "-"
    let digits :=
      if expStr.startsWith "-" || expStr.startsWith "+" then (expStr.drop 1).toString else expStr
    let some eNat := digits.toNat?
      | throw (IO.userError s!"invalid exponent in float '{raw}'")
    let scale := Float.pow 10.0 eNat.toFloat
    return if neg then mant / scale else mant * scale
  | _ => throw (IO.userError s!"cannot parse float '{raw}'")

private def parseCliOpts (args : List String) : IO CliOpts := do
  let mut opts : CliOpts := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--mode" :: m :: tl =>
      unless m == "ext1" || m == "ext2" || m == "ext3" do
        throw (IO.userError s!"unknown --mode '{m}' (expected ext1|ext2|ext3)")
      opts := { opts with mode := m }; rest := tl
    | "--K" :: kStr :: tl =>
      let some k := kStr.toNat? | throw (IO.userError s!"invalid --K '{kStr}'")
      opts := { opts with kCap := max 1 k }; rest := tl
    | "--M" :: mStr :: tl =>
      let some m := mStr.toNat? | throw (IO.userError s!"invalid --M '{mStr}'")
      opts := { opts with poolM := max 1 m, poolMSet := true }; rest := tl
    | "--tol-rel" :: tStr :: tl =>
      let t ← parseSciFloat tStr
      opts := { opts with tolRel := t }; rest := tl
    | "--max-ms" :: msStr :: tl =>
      let some ms := msStr.toNat? | throw (IO.userError s!"invalid --max-ms '{msStr}'")
      opts := { opts with maxMs := ms }; rest := tl
    | "--max-nodes" :: nStr :: tl =>
      let some nd := nStr.toNat? | throw (IO.userError s!"invalid --max-nodes '{nStr}'")
      opts := { opts with maxNodes := nd }; rest := tl
    | "--exact-k" :: tl =>
      opts := { opts with exactK := true }; rest := tl
    | "--rho-floor" :: rStr :: tl =>
      let rf ← parseSciFloat rStr
      opts := { opts with rhoFloor := rf }; rest := tl
    | "--lam0" :: lStr :: tl =>
      let lv ← parseSciFloat lStr
      opts := { opts with lam0Val := lv }; rest := tl
    | "--reps" :: rStr :: tl =>
      let some r := rStr.toNat? | throw (IO.userError s!"invalid --reps '{rStr}'")
      opts := { opts with reps := max 1 r }; rest := tl
    | "--bwn1" :: f :: tl =>
      opts := { opts with bwn1Files := opts.bwn1Files.push f }; rest := tl
    | "--comp-ids" :: f :: tl =>
      opts := { opts with compIdsPath? := some f }; rest := tl
    | "--ref" :: p :: tl =>
      opts := { opts with refBin? := some p }; rest := tl
    | "--tmp-dir" :: d :: tl =>
      opts := { opts with tmpDir := d }; rest := tl
    | "--dump-stage1-l0card" :: outPath :: tl =>
      opts := { opts with dumpImgPath? := some outPath }; rest := tl
    | "--dump-bin" :: outPath :: tl =>
      opts := { opts with dumpBinPath? := some outPath }; rest := tl
    | "--suite-tsv" :: tsv :: tl =>
      opts := { opts with suiteTsv? := some tsv }; rest := tl
    | "--out-csv" :: csv :: tl =>
      opts := { opts with outCsv? := some csv }; rest := tl
    | "--help" :: _ | "-h" :: _ =>
      IO.println
        ("Usage: l0_card_bench [--dump-stage1-l0card <out.lean>] [--dump-bin <out.bin>] " ++
         "[--bwn1 <file.bwn1>] [--mode ext1|ext2|ext3] [--K <k>] [--M <m>] " ++
         "[--comp-ids <file>] [--tol-rel <t>] [--max-ms <ms>] [--max-nodes <n>] " ++
         "[--exact-k] [--rho-floor <r>] [--lam0 <v>] [--reps <r>] [--ref <l0_card_ref>] " ++
         "[--suite-tsv <tasks.tsv>] [--out-csv <out.csv>]")
      IO.Process.exit 0
    | arg :: _ =>
      throw (IO.userError s!"unknown argument '{arg}'")
    | [] => break
  if !opts.poolMSet then
    opts := { opts with poolM := if opts.mode == "ext3" then 10 else 1 }
  return opts

private def fmtSci2 (x : Float) : String := Id.run do
  if x.isNaN then return "NaN"
  if x.isInf then return if x < 0.0 then "-Inf" else "+Inf"
  if x == 0.0 then return "0.00e+00"
  let neg := x < 0.0
  let mut a := Float.abs x
  let mut exp : Int := 0
  while a >= 10.0 do
    a := a / 10.0
    exp := exp + 1
  while a < 1.0 do
    a := a * 10.0
    exp := exp - 1
  let mut scaled := (Float.round (a * 100.0)).toUInt64.toNat
  if scaled >= 1000 then
    scaled := scaled / 10
    exp := exp + 1
  let d0 := scaled / 100
  let d12 := scaled % 100
  let frac := if d12 < 10 then s!"0{d12}" else s!"{d12}"
  let signStr := if neg then "-" else ""
  let expSign := if exp < 0 then "-" else "+"
  let expAbs := exp.natAbs
  let expStr := if expAbs < 10 then s!"0{expAbs}" else s!"{expAbs}"
  return s!"{signStr}{d0}.{frac}e{expSign}{expStr}"

private def fmtRatio2 (r : Float) : String :=
  let scaled := (Float.round (r * 100.0)).toUInt64.toNat
  let frac := scaled % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{scaled / 100}.{fracStr}x"

private def encodeB64Char (n : UInt8) : Char :=
  let d := n.toNat
  if d < 26 then Char.ofNat (65 + d)
  else if d < 52 then Char.ofNat (71 + d)
  else if d < 62 then Char.ofNat (d - 4)
  else if d == 62 then '+'
  else '/'

private def encodeB64Slice (bs : ByteArray) (off stop : Nat) : String := Id.run do
  let mut out := ""
  let mut j := off
  while j < stop do
    let b0 := bs.get! j
    let has1 := j + 1 < stop
    let has2 := j + 2 < stop
    let b1 := if has1 then bs.get! (j + 1) else 0
    let b2 := if has2 then bs.get! (j + 2) else 0
    out := out.push (encodeB64Char (b0 >>> 2))
    out := out.push (encodeB64Char (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))
    out := out.push (if has1 then encodeB64Char (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)) else '=')
    out := out.push (if has2 then encodeB64Char (b2 &&& 63) else '=')
    j := j + 3
  return out

private def stage1L0CardInlPlan : LeanQbe.T.InlPlan :=
  let nextLeaves := ["f64_next_up", "f64_next_dn"]
  let gramRound := ["f64_add_lo", "f64_add_hi", "f64_sub_lo", "f64_sub_hi",
    "f64_mul_lo", "f64_mul_hi"]
  [ ("f64_add_lo", nextLeaves)
  , ("f64_add_hi", nextLeaves)
  , ("f64_sub_lo", nextLeaves)
  , ("f64_sub_hi", nextLeaves)
  , ("f64_mul_lo", nextLeaves)
  , ("f64_mul_hi", nextLeaves)
  , ("f64_div_lo", nextLeaves)
  , ("f64_div_hi", nextLeaves)
  , ("f64_sqrt_lo", nextLeaves)
  , ("f64_sqrt_hi", nextLeaves)
  , ("l0c_iv_dot_f64", ["f64_mul_hi", "f64_sub_lo", "f64_div_hi", "f64_add_hi"])
  , ("l0c_iv_dot_norm_f64", ["l0c_dot", "f64_sub_lo", "f64_add_hi"])
  , ("bwen_half_conj_hi", ["f64_mul_hi", "f64_mul_lo", "f64_sub_hi", "f64_div_hi"])
  , ("bwen_coord_conj_hi_p", ["f64_sub_hi", "bwen_half_conj_hi"])
  , ("l0c_half_conj_lo", ["f64_mul_hi", "f64_mul_lo", "f64_sub_lo", "f64_div_lo"])
  , ("l0c_coord_conj_lo_p", ["f64_sub_lo", "l0c_half_conj_lo"])
  , ("bwen_l0_card_fast_primal_upper", ["f64_add_hi"])
  , ("bwen_l0_card_fast_node_dual_lower", ["bwen_coord_conj_hi_p"])
  , ("l0c_init_precomp", ["f64_mul_hi", "f64_sub_lo", "f64_div_hi", "f64_add_hi", "f64_sqrt_hi"])
  , ("l0c_gram_dual_lower", gramRound ++ ["bwen_coord_conj_hi_p"])
  , ("l0c_solve_active_qp", ["l0c_ws_gram_obj"])
  , ("l0c_solve_ws_persp", ["l0c_cd_ws_sweeps"])
  , ("l0c_eval_fast_dual", ["l0c_select_mu_topr"])
  , ("l0c_certify_node_dual", ["f64_sub_hi", "l0c_build_residual"])
  , ("l0c_pool_try_insert", ["l0c_comp_same_set", "bwen_l0_card_fast_primal_upper"])
  , ("l0c_eval_and_offer_supp", ["l0c_solve_active_qp"])
  , ("l0c_polish_1swap", ["l0c_comp_conflict", "l0c_topk_push"])
  , ("l0c_splice_polish", ["l0c_comp_conflict"])
  , ("l0c_run_beam_omp", ["l0c_comp_conflict", "l0c_topk_push"])
  , ("l0c_eval_node", ["l0c_topk_push"])
  , ("l0c_screen_node", ["bwen_coord_conj_hi_p", "l0c_coord_conj_lo_p"])
  , ("l0c_init_root", ["l0c_comp_conflict", "l0c_select_mu_topr", "f64_sub_hi"])
  , ("l0c_bnb_solve", ["f64_sub_hi", "l0c_heap_push", "l0c_heap_pop", "l0c_reconstruct_assign"])
  , ("bwen_l0_card_fast_path_bytes", ["f64_sub_hi", "f64_mul_lo", "f64_add_lo", "bwen_half_conj_hi",
      "f64_sub_lo"])
  ]

private def pruneUnreachableMods (M : LeanQbe.T.Module) (entries : List Sym) :
    LeanQbe.T.Module :=
  let calleesOf : List (Sym × List Sym) :=
    M.fns.map fun fn => (fn.name, (LeanQbe.T.Fn.ext fn).callees.map Prod.fst)
  let rec go (fuel : Nat) (work : List Sym) (seen : List Sym) : List Sym :=
    match fuel, work with
    | 0, _ | _, [] => seen
    | fuel' + 1, nm :: rest =>
      let cs := match calleesOf.find? (fun p => p.1 == nm) with
        | some (_, l) => l
        | none => []
      let fresh := cs.filter fun c => !(seen.contains c)
      go fuel' (fresh ++ rest) (fresh ++ seen)
  let keep := go (M.fns.length * M.fns.length + 1) entries entries
  { M with fns := M.fns.filter fun fn => keep.contains fn.name }

private def writeCodeImageLeanFile (outPath nsName defName docTitle cliFlag : String)
    (img : CodeImage) (compileMs : Float) : IO Unit := do
  let bs := img.text
  let mut lines : Array String := #[
    "/-",
    "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
    "Released under Apache 2.0 license as described in the file LICENSE.",
    "-/",
    "module",
    "",
    "public import LeanQbe.T.Native.Spec",
    "",
    "/-!",
    s!"# {docTitle} (`{defName}`)",
    "",
    s!"Generated natively by `l0_card_bench {cliFlag}` ({bs.size} B, " ++
      s!"{img.entries.length} entries).",
    "-/",
    "",
    "set_option autoImplicit false",
    "",
    s!"namespace {nsName}",
    "",
    "open LeanQbe.T.Native",
    "",
    "private def b64Val (c : UInt8) : UInt8 :=",
    "  if c >= 65 && c <= 90 then c - 65",
    "  else if c >= 97 && c <= 122 then c - 71",
    "  else if c >= 48 && c <= 57 then c + 4",
    "  else if c == 43 then 62",
    "  else if c == 47 then 63",
    "  else 0",
    "",
    "private def decodeBase64 (groups : Array (Array String)) : ByteArray := Id.run do",
    "  let mut total := 0",
    "  for g in groups do",
    "    for s in g do",
    "      total := total + (s.utf8ByteSize / 4) * 3",
    "  let mut out := ByteArray.emptyWithCapacity total",
    "  for g in groups do",
    "    for s in g do",
    "      let bs := s.toUTF8",
    "      let mut i := 0",
    "      while i + 3 < bs.size do",
    "        let c0 := bs.get! i",
    "        let c1 := bs.get! (i + 1)",
    "        let c2 := bs.get! (i + 2)",
    "        let c3 := bs.get! (i + 3)",
    "        let v0 := b64Val c0",
    "        let v1 := b64Val c1",
    "        let v2 := b64Val c2",
    "        let v3 := b64Val c3",
    "        out := out.push ((v0 <<< 2) ||| (v1 >>> 4))",
    "        if c2 != 61 then",
    "          out := out.push ((v1 <<< 4) ||| (v2 >>> 2))",
    "        if c3 != 61 then",
    "          out := out.push ((v2 <<< 6) ||| v3)",
    "        i := i + 4",
    "  return out",
    ""
  ]
  let mut rows : Array String := #[]
  let mut off := 0
  while off < bs.size do
    let stop := min bs.size (off + 69)
    rows := rows.push (encodeB64Slice bs off stop)
    off := stop
  let chunkLines := 400
  let numChunks := max 1 ((rows.size + chunkLines - 1) / chunkLines)
  let splitCount := if rows.size > 1600 then numChunks / 2 else 0
  let dataNs := nsName ++ "Data"
  if splitCount > 0 then
    let dataPath :=
      if outPath.endsWith ".lean" then s!"{outPath.dropEnd 5}Data.lean"
      else outPath ++ "Data.lean"
    let mut dLines : Array String := #[
      "/-",
      "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
      "Released under Apache 2.0 license as described in the file LICENSE.",
      "-/",
      "module",
      "",
      "/-!",
      s!"# {docTitle} — Base64 Chunks 0..{splitCount - 1}",
      "",
      s!"Companion chunk leaf for `{nsName}`",
      s!"generated by `l0_card_bench {cliFlag}`.",
      "-/",
      "",
      "set_option autoImplicit false",
      "",
      s!"namespace {dataNs}",
      ""
    ]
    for ci in [:splitCount] do
      let startRow := ci * chunkLines
      let endRow := min rows.size (startRow + chunkLines)
      dLines := dLines.push s!"public def textChunk{ci} : Array String := #["
      for ri in [startRow:endRow] do
        let sep := if ri + 1 < endRow then "," else ""
        dLines := dLines.push s!"  \"{rows[ri]!}\"{sep}"
      dLines := dLines.push "]"
      dLines := dLines.push ""
    dLines := dLines.push s!"end {dataNs}"
    IO.FS.writeFile dataPath (String.intercalate "\n" dLines.toList ++ "\n")
    lines := lines.insertIdx! 7 s!"import {dataNs}"
  let mut chunkNames : Array String := #[]
  for ci in [:numChunks] do
    if ci < splitCount then
      chunkNames := chunkNames.push s!"{dataNs}.textChunk{ci}"
    else
      let startRow := ci * chunkLines
      let endRow := min rows.size (startRow + chunkLines)
      let nm := s!"textChunk{ci}"
      chunkNames := chunkNames.push nm
      lines := lines.push s!"private def {nm} : Array String := #["
      for ri in [startRow:endRow] do
        let sep := if ri + 1 < endRow then "," else ""
        lines := lines.push s!"  \"{rows[ri]!}\"{sep}"
      lines := lines.push "]"
      lines := lines.push ""
  lines := lines.push s!"public def {defName} : CodeImage :="
  lines := lines.push "  { arch := .x86_64"
  lines := lines.push "    text := decodeBase64 #["
  for idx in [:chunkNames.size] do
    let sep := if idx + 1 < chunkNames.size then "," else ""
    lines := lines.push s!"      {chunkNames[idx]!}{sep}"
  lines := lines.push "    ]"
  lines := lines.push "    entries := ["
  let entriesArr := img.entries.toArray
  for idx in [:entriesArr.size] do
    let (nm, eOff) := entriesArr[idx]!
    let sep := if idx + 1 < entriesArr.size then "," else ""
    lines := lines.push s!"      (\"{nm}\", {eOff}){sep}"
  lines := lines.push "    ] }"
  lines := lines.push ""
  lines := lines.push s!"end {nsName}"
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
  IO.println (s!"Dumped {defName} ({bs.size} B, compile {fmtMs compileMs} ms, " ++
    s!"{img.entries.length} entries) -> {outPath}")

private def dumpStage1L0CardImg (outPath : String) : IO Unit := do
  let entries : List Sym := ["bwen_l0_card_fast_solve_bytes", "bwen_l0_card_fast_path_bytes"]
  let mod := pruneUnreachableMods
    (LeanQbe.T.Examples.NumOpt.Src.L0CardFast.bwenL0CardFastMod.inlinePlan stage1L0CardInlPlan)
    entries
  let t0 ← IO.monoNanosNow
  let ⟨imgRes, _⟩ ← ioBarrierEq (compileX64ModuleImage mod entries)
  let t1 ← IO.monoNanosNow
  match imgRes with
  | .error e => throw (IO.userError s!"compileX64ModuleImage failed: {e}")
  | .ok img =>
    writeCodeImageLeanFile outPath
      "LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg"
      "bwenStage1L0CardImg"
      "Pre-Compiled x86-64 `CodeImage` for Stage-1 Fast L0-Card Solver"
      "--dump-stage1-l0card"
      img ((t1 - t0).toFloat / 1e6)

private def patchRhoFloor (probBA : ByteArray) (rhoFloor : Float) : IO ByteArray := do
  if rhoFloor <= 0.0 then return probBA
  if probBA.size < bwenWireHdrBytes then
    throw (IO.userError "BWN1 buffer smaller than 64B header")
  let n := (cReadU64LE probBA 16).toNat
  let p := (cReadU64LE probBA 24).toNat
  let rhoOff := bwenWireHdrBytes + n * p * 8 + n * 8 + 2 * p * 8
  if probBA.size < rhoOff + p * 8 then
    throw (IO.userError "BWN1 buffer truncated before rho array")
  let mut out := probBA
  for j in [:p] do
    let off := rhoOff + j * 8
    let v := readF64LE out off
    if !(v > 0.0) then
      out := writeF64At out off rhoFloor
  return out

private def loadCompIds (path : String) (p : Nat) : IO (Array UInt32) := do
  let bs ← IO.FS.readBinFile path
  if bs.size == p * 4 then
    let mut out := Array.emptyWithCapacity p
    for j in [:p] do
      let o := j * 4
      let v := (bs.get! o).toUInt32 ||| ((bs.get! (o + 1)).toUInt32 <<< 8) |||
        ((bs.get! (o + 2)).toUInt32 <<< 16) ||| ((bs.get! (o + 3)).toUInt32 <<< 24)
      out := out.push v
    return out
  let txt ← IO.FS.readFile path
  let norm := txt.replace "," " " |>.replace "\n" " " |>.replace "\t" " "
  let toks := (norm.splitOn " ").filter (fun s => !s.isEmpty)
  unless toks.length == p do
    throw (IO.userError s!"comp-ids '{path}': expected {p} entries, got {toks.length}")
  let mut out := Array.emptyWithCapacity p
  for tok in toks do
    let some v := tok.toNat? | throw (IO.userError s!"bad comp-id '{tok}'")
    out := out.push (UInt32.ofNat v)
  return out

private def encodeL0CardCfg (tolRel : Float) (maxNodes : Nat) (flags : UInt64)
    (kCap poolM maxMs p : Nat) (lam0Val : Float)
    (compIds? : Option (Array UInt32)) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity
    (l0CardCfgHdr + p * 8 + cAlign8 (p * 4))
  ba := pushF64LE ba tolRel
  ba := pushU64LE ba (UInt64.ofNat maxNodes)
  ba := pushU64LE ba flags
  ba := pushU64LE ba (UInt64.ofNat kCap)
  ba := pushU64LE ba (UInt64.ofNat poolM)
  ba := pushU64LE ba (UInt64.ofNat (maxMs * 1000))
  ba := pushU64LE ba 0
  if lam0Val != 0.0 || compIds?.isSome then
    for _ in [:p] do
      ba := pushF64LE ba lam0Val
  if let some cids := compIds? then
    for j in [:p] do
      ba := pushU32LE ba (cids[j]!)
    let pad := cAlign8 (p * 4) - p * 4
    ba := pushZeros ba pad
  return ba

private structure RefL0Result where
  rc : UInt64
  bestMs : Float
  dLoBits : UInt64
  pHiBits : UInt64
  gapHiBits : UInt64
  nodes : UInt64
  poolOrCert : UInt64
  errCode : UInt64
  deriving Repr, Inhabited

private def parseU64Tok (lbl tok : String) : IO UInt64 := do
  match tok.toNat? with
  | some v => return UInt64.ofNat v
  | none => throw (IO.userError s!"l0_card_ref: bad {lbl} token '{tok}'")

private def parseHexTok (lbl tok : String) : IO UInt64 := do
  match parseHexU64? tok with
  | some v => return v
  | none => throw (IO.userError s!"l0_card_ref: bad hex {lbl} token '{tok}'")

private def runRefL0 (refBin mode : String) (tmpDir : System.FilePath)
    (probBA cfgBA : ByteArray) (reps : Nat) : IO RefL0Result := do
  IO.FS.createDirAll tmpDir
  let pPath := tmpDir / "prob.bin"
  let cPath := tmpDir / "cfg.bin"
  IO.FS.writeBinFile pPath probBA
  IO.FS.writeBinFile cPath cfgBA
  let out ← IO.Process.output {
    cmd := refBin
    args := #[mode, pPath.toString, cPath.toString, toString (max 1 reps)]
  }
  unless out.exitCode == 0 do
    throw (IO.userError s!"{refBin} {mode} failed ({out.exitCode}): {out.stderr}")
  let toks := (out.stdout.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
  unless toks.length == 8 do
    throw (IO.userError s!"{refBin} {mode}: expected 8 fields, got '{out.stdout.trimAscii}'")
  let rc ← parseU64Tok "rc" toks[0]!
  let bestMs ← parseFloatStr toks[1]!
  let dLoBits ← parseHexTok "D_lo" toks[2]!
  let pHiBits ← parseHexTok "P_hi" toks[3]!
  let gapHiBits ← parseHexTok "gap_hi" toks[4]!
  let nodes ← parseU64Tok "nodes" toks[5]!
  let poolOrCert ← parseU64Tok "pool_or_cert" toks[6]!
  let errCode ← parseU64Tok "err_code" toks[7]!
  return { rc, bestMs, dLoBits, pHiBits, gapHiBits, nodes, poolOrCert, errCode }

private def runOneBwn1 (code : LeanQbe.Native.Code) (solveOff pathOff : Nat)
    (opts : CliOpts) (path : String) : IO (Option Float × Bool) := do
  let rawProb ← IO.FS.readBinFile path
  let probBA ← patchRhoFloor rawProb opts.rhoFloor
  let n := (cReadU64LE probBA 16).toNat
  let p := (cReadU64LE probBA 24).toNat
  let compIds? ← match opts.compIdsPath? with
    | some cp => some <$> loadCompIds cp p
    | none => pure none
  let flags : UInt64 :=
    l0CardFlagScreen ||| l0CardFlagRelTol ||| l0CardFlagGram ||| l0CardFlagStrong |||
    (if opts.exactK then l0CardFlagExactK else 0) |||
    (if compIds?.isSome then l0CardFlagCompDistinct else 0)
  let cfgBA := encodeL0CardCfg opts.tolRel opts.maxNodes flags
    opts.kCap opts.poolM opts.maxMs p opts.lam0Val compIds?
  let isPath := opts.mode == "ext2"
  let entryOff := if isPath then pathOff else solveOff
  let fnName := if isPath then "bwen_l0_card_fast_path_bytes" else "bwen_l0_card_fast_solve_bytes"
  let workLen :=
    if isPath then l0CardPathWorkBytes n p opts.kCap
    else l0CardWorkBytes n p opts.kCap opts.poolM
  unless workLen > 0 do
    throw (IO.userError s!"{path}: invalid l0CardWorkBytes for n={n} p={p} K={opts.kCap}")
  let abi : NativeAbi := {
    args := #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    scratch := #[workLen]
    outs := #[(0, 64)]
  }
  let baseOff := if isPath then l0CardWorkBytes n p opts.kCap 1 else 0
  let pathStride := l0CardPathRec + p * 8
  let probes :=
    if isPath then #[(0, 0, 64), (0, baseOff, opts.kCap * pathStride)]
    else #[(0, 0, 64)]
  let (rc, hdrBA, pathTailBA, jitMs) ←
    LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
      let (res0, t0Ns) ← runCodeWithRo code entryOff abi #[probRo] #[cfgBA] (some probes)
      let hdrBA := res0.outputs[0]?.getD ByteArray.empty
      let tailBA := res0.outputs[1]?.getD ByteArray.empty
      let mut bestMs := t0Ns.toFloat / 1e6
      if opts.reps > 1 then
        for _ in [1 : opts.reps] do
          let (resi, tiNs) ← runCodeWithRo code entryOff abi #[probRo] #[cfgBA] (some probes)
          unless resi.rc == res0.rc do
            throw (IO.userError s!"{path}: nondeterministic rc across reps")
          let ms := tiNs.toFloat / 1e6
          if ms < bestMs then bestMs := ms
      return (res0.rc, hdrBA, tailBA, bestMs)
  let (dLo, pHi, gapHi, nodes, poolOrCert, errCode) :=
    if isPath then
      let nCert := cReadU64LE hdrBA 0
      let totNodes := cReadU64LE hdrBA 8
      let err := cReadU64LE hdrBA 32
      let lastOff := (opts.kCap - 1) * pathStride
      let dL := readF64LE pathTailBA (lastOff + 8)
      let pH := readF64LE pathTailBA (lastOff + 16)
      let gH := readF64LE pathTailBA (lastOff + 24)
      (dL, pH, gH, totNodes, nCert, err)
    else
      (readF64LE hdrBA 8, readF64LE hdrBA 16, readF64LE hdrBA 24,
       cReadU64LE hdrBA 40, cReadU64LE hdrBA 48, cReadU64LE hdrBA 32)
  let mut refMsStr := "—"
  let mut ratioStr := "—"
  let mut parityStr := if rc == 1 then "OPT" else s!"ERR({errCode})"
  let mut ratioVal : Option Float := none
  if let some refBin := opts.refBin? then
    let ref ← runRefL0 refBin opts.mode opts.tmpDir probBA cfgBA opts.reps
    refMsStr := fmtMs ref.bestMs
    if ref.bestMs > 0.0 then
      let r := jitMs / ref.bestMs
      ratioStr := fmtRatio2 r
      ratioVal := some r
    let bitExact := rc == ref.rc && dLo.toBits == ref.dLoBits &&
      pHi.toBits == ref.pHiBits && gapHi.toBits == ref.gapHiBits &&
      nodes == ref.nodes && poolOrCert == ref.poolOrCert
    parityStr := if bitExact then "EXACT"
      else s!"DIFF(rc={rc}/{ref.rc},n={nodes}/{ref.nodes})"
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println (
    s!"| {name} | `{opts.mode}` | `{n}x{p}` | `K={opts.kCap},M={opts.poolM}` | " ++
    s!"{fmtMs jitMs} | {refMsStr} | {ratioStr} | {nodes} | {poolOrCert} | " ++
    s!"`{fmtSci2 pHi}` | `{fmtSci2 gapHi}` | {parityStr} |")
  let _ := fnName
  return (ratioVal, rc == 1)

private def parseCsvU32List (s : String) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := #[]
  for tok in s.splitOn "," do
    if !tok.isEmpty then
      if let some v := tok.toNat? then
        out := out.push (UInt32.ofNat v)
  return out

private def runSuiteTsv (code : LeanQbe.Native.Code) (solveOff pathOff : Nat)
    (opts : CliOpts) (tsvPath : String) : IO Unit := do
  let raw ← IO.FS.readFile tsvPath
  let lines := (raw.splitOn "\n").filter (fun s => !s.trimAscii.toString.isEmpty)
  IO.println ("| Tier | Ext | Dataset | Tag | `n x p` | `K/M` | JIT (ms) | " ++
    "`g++ -O3` (ms) | JIT/`g++` | Nodes | `P_hi` | `rel_gap` | Parity |")
  IO.println "|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut csvLines : Array String := #[
    "tier,ext,dataset,tag,n,p,k_or_q,m_req,jit_ms,gcc_ms,jit_over_gcc," ++
    "jit_rc,gcc_rc,jit_nodes,gcc_nodes,jit_p_hi,jit_d_lo,rel_gap,parity"
  ]
  let mut logSum : Float := 0.0
  let mut ratioCnt : Nat := 0
  let mut exactCnt : Nat := 0
  let mut totalCnt : Nat := 0
  let mut cache : Std.HashMap String ByteArray := {}
  for ln in lines do
    let cols := ln.splitOn "\t"
    unless cols.length >= 11 do
      throw (IO.userError s!"bad TSV row: {ln}")
    let tier := cols[0]!
    let ext := cols[1]!
    let ds := cols[2]!
    let tag := cols[3]!
    let n := cols[4]!.toNat!
    let p := cols[5]!.toNat!
    let qParam := cols[7]!.toNat!
    let mReq := cols[8]!.toNat!
    let bwn1Path := cols[10]!.trimAscii.toString
    let probBA ← match cache.get? bwn1Path with
      | some b => pure b
      | none =>
        let rawB ← IO.FS.readBinFile bwn1Path
        let patched ← patchRhoFloor rawB opts.rhoFloor
        cache := cache.insert bwn1Path patched
        pure patched
    let isPath := ext == "ext2_path"
    let modeStr := if isPath then "ext2" else if mReq > 1 then "ext3" else "ext1"
    let entryOff := if isPath then pathOff else solveOff
    let flags : UInt64 :=
      l0CardFlagScreen ||| l0CardFlagRelTol ||| l0CardFlagGram ||| l0CardFlagStrong
    let cfgBA := encodeL0CardCfg opts.tolRel opts.maxNodes flags
      qParam mReq opts.maxMs p opts.lam0Val none
    let workLen :=
      if isPath then l0CardPathWorkBytes n p qParam
      else l0CardWorkBytes n p qParam mReq
    let abi : NativeAbi := {
      args := #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
      scratch := #[workLen]
      outs := #[(0, 64)]
    }
    let baseOff := if isPath then l0CardWorkBytes n p qParam 1 else 0
    let pathStride := l0CardPathRec + p * 8
    let probes :=
      if isPath then #[(0, 0, 64), (0, baseOff, qParam * pathStride)]
      else #[(0, 0, 64)]
    let (rc, hdrBA, pathTailBA, jitMs) ←
      LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
        let (res0, t0Ns) ← runCodeWithRo code entryOff abi #[probRo] #[cfgBA] (some probes)
        let mut bestMs := t0Ns.toFloat / 1e6
        for _ in [1 : opts.reps] do
          let (_, tiNs) ← runCodeWithRo code entryOff abi #[probRo] #[cfgBA] (some probes)
          let ms := tiNs.toFloat / 1e6
          if ms < bestMs then bestMs := ms
        return (res0.rc, res0.outputs[0]?.getD ByteArray.empty,
                res0.outputs[1]?.getD ByteArray.empty, bestMs)
    let (dLo, pHi, nodes, poolOrCert) :=
      if isPath then
        let nCert := cReadU64LE hdrBA 0
        let totNodes := cReadU64LE hdrBA 8
        let lastOff := (qParam - 1) * pathStride
        (readF64LE pathTailBA (lastOff + 8), readF64LE pathTailBA (lastOff + 16),
         totNodes, nCert)
      else
        (readF64LE hdrBA 8, readF64LE hdrBA 16, cReadU64LE hdrBA 40, cReadU64LE hdrBA 48)
    let relGap :=
      if !pHi.isInf && !pHi.isNaN && !dLo.isInf && !dLo.isNaN then
        let diff := if pHi > dLo then pHi - dLo else 0.0
        diff / (max 1.0 (Float.abs pHi))
      else 1.0
    totalCnt := totalCnt + 1
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    let mut parityStr := if rc == 1 then "OPT" else "TIMEOUT"
    let mut gccMsCsv := ""
    let mut ratioCsv := ""
    let mut gccRcCsv := ""
    let mut gccNodesCsv := ""
    if let some refBin := opts.refBin? then
      let ref ← runRefL0 refBin modeStr opts.tmpDir probBA cfgBA opts.reps
      refMsStr := fmtMs ref.bestMs
      gccMsCsv := fmtMs ref.bestMs
      gccRcCsv := toString ref.rc
      gccNodesCsv := toString ref.nodes
      if ref.bestMs > 0.0 then
        let r := jitMs / ref.bestMs
        ratioStr := fmtRatio2 r
        ratioCsv := fmtF6 r
        if r > 0.0 then
          logSum := logSum + Float.log r
          ratioCnt := ratioCnt + 1
      let bitExact := rc == ref.rc && dLo.toBits == ref.dLoBits &&
        pHi.toBits == ref.pHiBits && nodes == ref.nodes && poolOrCert == ref.poolOrCert
      if bitExact then exactCnt := exactCnt + 1
      parityStr := if bitExact then "EXACT" else s!"DIFF({rc}/{ref.rc},{nodes}/{ref.nodes})"
    IO.println (
      s!"| `{tier}` | `{ext}` | `{ds}` | `{tag}` | `{n}x{p}` | `{qParam}/{mReq}` | " ++
      s!"{fmtMs jitMs} | {refMsStr} | {ratioStr} | {nodes} | `{fmtSci2 pHi}` | " ++
      s!"`{fmtSci2 relGap}` | {parityStr} |")
    csvLines := csvLines.push (
      s!"{tier},{ext},{ds},{tag},{n},{p},{qParam},{mReq},{fmtF6 jitMs},{gccMsCsv}," ++
      s!"{ratioCsv},{rc},{gccRcCsv},{nodes},{gccNodesCsv},{pHi},{dLo},{relGap},{parityStr}")
  if ratioCnt > 0 then
    let geo := Float.exp (logSum / ratioCnt.toFloat)
    IO.println (s!"| **Geomean (`{ratioCnt}` tasks)** | | | | | | | | **{fmtRatio2 geo}** | " ++
      s!"| | | `{exactCnt}/{totalCnt}` |")
  if let some csvPath := opts.outCsv? then
    IO.FS.writeFile csvPath (String.intercalate "\n" csvLines.toList ++ "\n")
    IO.println s!"Wrote CSV -> {csvPath}"
  let _ := parseCsvU32List

public def main (args : List String) : IO UInt32 := do
  let opts ← parseCliOpts args
  if let some outPath := opts.dumpImgPath? then
    dumpStage1L0CardImg outPath
    return 0
  if let some binPath := opts.dumpBinPath? then
    IO.FS.writeBinFile binPath bwenStage1L0CardImg.text
    IO.println s!"Wrote {bwenStage1L0CardImg.text.size} B -> {binPath}"
    for (nm, off) in bwenStage1L0CardImg.entries do
      IO.println s!"  entry {nm} @ 0x{u64ToHex16 (UInt64.ofNat off)} ({off})"
    return 0
  let some solveOff := bwenStage1L0CardImg.entry? "bwen_l0_card_fast_solve_bytes"
    | throw (IO.userError "bwenStage1L0CardImg missing bwen_l0_card_fast_solve_bytes")
  let some pathOff := bwenStage1L0CardImg.entry? "bwen_l0_card_fast_path_bytes"
    | throw (IO.userError "bwenStage1L0CardImg missing bwen_l0_card_fast_path_bytes")
  let t0 ← IO.monoNanosNow
  let code ← LeanQbe.Native.Code.load .x86_64 bwenStage1L0CardImg.text
  let t1 ← IO.monoNanosNow
  IO.println ("# Stage-1 `L0CardFast` Live LeanQbe W^X JIT Benchmark (`bwenStage1L0CardImg`)")
  IO.println (s!"- Image size: {bwenStage1L0CardImg.text.size} B, " ++
    s!"W^X load {fmtMs ((t1 - t0).toFloat / 1e6)} ms, " ++
    s!"entries: `solve@{solveOff}`, `path@{pathOff}`")
  if let some refBin := opts.refBin? then
    IO.println s!"- Reference `g++ -O3 -march=native`: `{refBin}`"
  IO.println ""
  if let some tsvPath := opts.suiteTsv? then
    runSuiteTsv code solveOff pathOff opts tsvPath
    return 0
  if opts.bwn1Files.isEmpty then
    IO.println "No --bwn1 or --suite-tsv provided; image loaded and verified OK."
    return 0
  IO.println ("| Dataset | Mode | `n x p` | Config | JIT (ms) | `g++ -O3` (ms) | " ++
    "JIT/`g++` | Nodes | Pool/Cert | `P_hi` | `gap_hi` | Parity |")
  IO.println "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logSum : Float := 0.0
  let mut ratioCnt : Nat := 0
  for path in opts.bwn1Files do
    let (rat?, _) ← runOneBwn1 code solveOff pathOff opts path
    if let some r := rat? then
      if r > 0.0 then
        logSum := logSum + Float.log r
        ratioCnt := ratioCnt + 1
  if ratioCnt > 0 then
    let geo := Float.exp (logSum / ratioCnt.toFloat)
    IO.println s!"| **Geomean (`{ratioCnt}`)** | | | | | | **{fmtRatio2 geo}** | | | | | |"
  return 0
