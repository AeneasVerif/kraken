/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardF32Img
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerImg
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.L0CardFast
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.L0CardFastF32
import LeanQbe.T.InlinePlan
import Bench.NumOpt.Cases
import Common.ExecJit
import Common.MetaBench

/-!
# `Bench.NumOpt.L0CardBench`: Live W^X JIT Stage-1 + Verified Stage-2 (`l0_card_bench`)

Benchmarks the Stage-1 `bwen_l0_card_fast*.h` solver (`bwenStage1L0CardImg`), Stage-1 `f32`
`vcvtps2pd` solver (`bwenStage1L0CardF32Img`), and the formally verified Stage-2 batched
`B_tile = 16` `FIXED0`-skipping `L0C1` proof-tree checker (`bwenL0CardCheckerAvx512Img` with
automatic `/proc/cpuinfo` `avx512f` runtime dispatch and clean Zen 3 AVX2 fallback to
`bwenL0CardCheckerImg`) natively on x86-64 via zero-copy `RoBuf.withLoaded` + reusable
zero-mmap `WorkBuf.withAlloc` + `Code.runWithRoAndWork`.
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardF32Img
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerImg
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512Img
open Common.ExecJit Common.MetaBench
open Bench.NumOpt.Cases

private def cAlign8 (x : Nat) : Nat := Bench.NumOpt.Cases.align8 x
private def cReadU64LE (ba : ByteArray) (off : Nat) : UInt64 := Bench.NumOpt.Cases.readU64LE ba off

private def l0CardMaxP : Nat := 16384
private def l0CardMaxK : Nat := 64
private def l0CardMaxM : Nat := 64
private def l0CardGramP : Nat := 256
private def l0CardResP : Nat := 2048
private def l0CardCacheCols : Nat := 512
private def l0CardMaxWs : Nat := 64
private def l0CardMaxCuts : Nat := 16
private def l0CardMaxTree : Nat := 131072
private def l0CardMaxFix : Nat := 524288
private def l0CardCfgHdr : Nat := 56
private def l0CardOutHdr : Nat := 64
private def l0CardPathRec : Nat := 64
private def l0CardEmitTailBytes : Nat := 32 * 1024 * 1024
private def l0c1TileB : Nat := 16
private def iv64DotMaxN : Nat := 2251799813685248

private def l0CardFlagScreen : UInt64 := 1
private def l0CardFlagExactK : UInt64 := 2
private def l0CardFlagRelTol : UInt64 := 4
private def l0CardFlagGram : UInt64 := 8
private def l0CardFlagStrong : UInt64 := 16
private def l0CardFlagCompDistinct : UInt64 := 32
private def l0CardFlagNoSos1 : UInt64 := 64
private def l0CardFlagEmitL0c1 : UInt64 := 128
private def l0CardFlagMinEffect : UInt64 := 256
private def l0CardFlagObbt : UInt64 := 16384
private def l0CardFlagRins : UInt64 := 32768
private def l0CardFlagNoObbtRins : UInt64 := 65536

private def l0CardWorkBytes (n p kMax poolM : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > l0CardMaxP then 0
  else if kMax == 0 || kMax > p || kMax > l0CardMaxK then 0
  else if poolM == 0 || poolM > l0CardMaxM then 0
  else if n >= iv64DotMaxN || p >= iv64DotMaxN - 2 then 0
  else
    let ps := cAlign8 p
    let sz0 := l0CardOutHdr + p * 8 + poolM * 16 +
      cAlign8 (poolM * kMax * 4) + poolM * kMax * 8 + 104 + 1744 + 7 * p * 8
    let szGram :=
      if p <= l0CardGramP then 2 * p * p * 8
      else if p <= l0CardResP then
        l0CardCacheCols * p * 8 + cAlign8 (l0CardCacheCols * 4) +
          l0CardCacheCols * 8 + cAlign8 (p * 4)
      else 0
    let szSos := 4 * cAlign8 (p * 4) + cAlign8 ((p + 1) * 4)
    let szMc := l0CardMaxCuts * n * 8 + l0CardMaxCuts * p * 8 + p * 8 +
      5 * l0CardMaxCuts * 8 + 2 * cAlign8 (p * 4) +
      cAlign8 (l0CardMaxCuts * (l0CardMaxK + 2) * 4) + cAlign8 (l0CardMaxCuts * 4)
    let szObbtRins := p * 8 + 32 * 16 + cAlign8 (32 * 4) +
      poolM * 8 + cAlign8 (poolM * kMax * 4) + poolM * kMax * 8 +
      64 * 64 * 8 + cAlign8 (64 * 4) + 64 * 8 + 64 +
      cAlign8 ((14 * (l0CardMaxK + 2) + 32) * 4) + (2 * (l0CardMaxK + 2) + 32) * 8
    let szRest := 5 * n * 8 + 16 * p * 8 + szSos + 5 * ps +
      15 * l0CardMaxWs * 8 + 2 * l0CardMaxWs * l0CardMaxWs * 8 +
      (l0CardMaxK + 4) * 8 + 64 * 8 + 64 * 4 + 32 +
      7 * (l0CardMaxK + 2) * 8 +
      16 * (l0CardMaxK + 2) * 8 +
      l0CardMaxTree * 56 + l0CardMaxTree * 16 + l0CardMaxFix * 8 + szMc
    sz0 + szGram + szRest + szObbtRins

private def l0CardPathWorkBytes (n p qMax : Nat) : Nat :=
  let base := l0CardWorkBytes n p qMax 1
  if base == 0 then 0 else base + qMax * (l0CardPathRec + p * 8)

private def l0c1WorkBytes (n p poolM maxDepth : Nat) : Nat :=
  if n == 0 || p == 0 || poolM == 0 || maxDepth == 0 ||
      n > bwenMaxDim || p > l0CardMaxP || poolM > l0CardMaxM || maxDepth > p + 2 then 0
  else
    let stride := cAlign8 p
    64 + poolM * 8 + poolM * p * 8 + 80 + 312 + 2 * n * 8 + p * 8 + stride +
      maxDepth * stride + maxDepth * 8 + l0c1TileB * stride + l0c1TileB * n * 8 +
      128 * 8 + 32 * 8 + l0c1TileB * p * 8 + l0c1TileB * 64 * 16 + p * 8 + p * 8

private def l0CardF32WorkBytes (n p kCap poolM : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > l0CardMaxP ||
      kCap == 0 || kCap > p || kCap > l0CardMaxK ||
      poolM == 0 || poolM > l0CardMaxM then 0
  else
    let nPad := ((n + 3) / 4) * 4
    let ps := cAlign8 p
    let maxTree := 65536
    let maxFix := 262144
    64 + p * 8 + poolM * 16 + cAlign8 (poolM * kCap * 4) + poolM * kCap * 8 +
      88 + 680 + 3 * nPad * 8 + 9 * p * 8 + cAlign8 (p * 4) + 3 * ps +
      cAlign8 (l0CardMaxWs * 4) + 3 * l0CardMaxWs * 8 + l0CardMaxWs * l0CardMaxWs * 8 +
      2 * cAlign8 ((l0CardMaxK + 4) * 4) + 2 * (l0CardMaxK + 4) * 8 +
      64 + (l0CardMaxK + 4) * 8 + maxTree * 32 + cAlign8 (maxTree * 4) +
      maxTree * 8 + cAlign8 (maxFix * 4) + cAlign8 (maxTree * 4)

private def hasCpuAvx512 : IO Bool := do
  try
    let txt ← IO.FS.readFile "/proc/cpuinfo"
    for line in txt.splitOn "\n" do
      if line.startsWith "flags" then
        let toks := line.splitOn " "
        return toks.contains "avx512f" && toks.contains "avx512dq" && toks.contains "avx512vl"
    return false
  catch _ =>
    return false

private structure CliOpts where
  mode : String := "ext1"
  kCap : Nat := 3
  poolM : Nat := 1
  poolMSet : Bool := false
  tolRel : Float := 1e-4
  maxMs : Nat := 10000
  maxNodes : Nat := 200000
  exactK : Bool := false
  noSos1 : Bool := false
  noObbtRins : Bool := false
  verify : Bool := false
  verifySelfTest : Bool := false
  forceAvx512 : Bool := false
  rhoFloor : Float := 1e-4
  lam0Val : Float := 0.0
  reps : Nat := 1
  bwn1Files : Array String := #[]
  compIdsPath? : Option String := none
  refBin? : Option String := none
  tmpDir : System.FilePath := "/tmp/l0_card_bench_ref"
  dumpImgPath? : Option String := none
  dumpF32ImgPath? : Option String := none
  dumpBinPath? : Option String := none
  dumpChkAvx512BinPath? : Option String := none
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
      unless m == "ext1" || m == "ext2" || m == "ext3" || m == "f32" do
        throw (IO.userError s!"unknown --mode '{m}' (expected ext1|ext2|ext3|f32)")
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
    | "--no-sos1" :: tl =>
      opts := { opts with noSos1 := true }; rest := tl
    | "--no-obbt-rins" :: tl =>
      opts := { opts with noObbtRins := true }; rest := tl
    | "--verify" :: tl =>
      opts := { opts with verify := true }; rest := tl
    | "--verify-self-test" :: tl =>
      opts := { opts with verifySelfTest := true }; rest := tl
    | "--force-avx512" :: tl =>
      opts := { opts with forceAvx512 := true }; rest := tl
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
    | "--dump-l0card-f32" :: outPath :: tl =>
      opts := { opts with dumpF32ImgPath? := some outPath }; rest := tl
    | "--dump-bin" :: outPath :: tl =>
      opts := { opts with dumpBinPath? := some outPath }; rest := tl
    | "--dump-chk-avx512-bin" :: outPath :: tl =>
      opts := { opts with dumpChkAvx512BinPath? := some outPath }; rest := tl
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
  , ("l0c_dual_accum_col", ["bwen_coord_conj_hi_p"])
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
  let splitCount1 :=
    if rows.size > 3600 then numChunks / 3
    else if rows.size > 1600 then numChunks / 2
    else 0
  let splitCount2 := if rows.size > 3600 then (2 * numChunks) / 3 else splitCount1
  let dataNs := nsName ++ "Data"
  let dataNs2 := nsName ++ "Data2"
  let writeChunkLeaf (suffix leafNs : String) (lo hi : Nat) : IO Unit := do
    let leafPath :=
      if outPath.endsWith ".lean" then s!"{outPath.dropEnd 5}{suffix}.lean"
      else outPath ++ s!"{suffix}.lean"
    let mut dLines : Array String := #[
      "/-",
      "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
      "Released under Apache 2.0 license as described in the file LICENSE.",
      "-/",
      "module",
      "",
      "/-!",
      s!"# {docTitle} — Base64 Chunks {lo}..{hi - 1}",
      "",
      s!"Companion chunk leaf for `{nsName}`",
      s!"generated by `l0_card_bench {cliFlag}`.",
      "-/",
      "",
      "set_option autoImplicit false",
      "",
      s!"namespace {leafNs}",
      ""
    ]
    for ci in [lo:hi] do
      let startRow := ci * chunkLines
      let endRow := min rows.size (startRow + chunkLines)
      dLines := dLines.push s!"public def textChunk{ci} : Array String := #["
      for ri in [startRow:endRow] do
        let sep := if ri + 1 < endRow then "," else ""
        dLines := dLines.push s!"  \"{rows[ri]!}\"{sep}"
      dLines := dLines.push "]"
      dLines := dLines.push ""
    dLines := dLines.push s!"end {leafNs}"
    IO.FS.writeFile leafPath (String.intercalate "\n" dLines.toList ++ "\n")
  if splitCount1 > 0 then
    writeChunkLeaf "Data" dataNs 0 splitCount1
    lines := lines.insertIdx! 7 s!"import {dataNs}"
  if splitCount2 > splitCount1 then
    writeChunkLeaf "Data2" dataNs2 splitCount1 splitCount2
    lines := lines.insertIdx! 8 s!"import {dataNs2}"
  let mut chunkNames : Array String := #[]
  for ci in [:numChunks] do
    if ci < splitCount1 then
      chunkNames := chunkNames.push s!"{dataNs}.textChunk{ci}"
    else if ci < splitCount2 then
      chunkNames := chunkNames.push s!"{dataNs2}.textChunk{ci}"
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

private def stage1L0CardF32InlPlan : LeanQbe.T.InlPlan :=
  let nextLeaves := ["f64_next_up", "f64_next_dn"]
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
  , ("l0f_half_conj_hi", ["f64_mul_hi", "f64_mul_lo", "f64_sub_hi", "f64_div_hi"])
  , ("l0f_coord_conj_hi", ["f64_sub_hi"])
  ]

private def dumpStage1L0CardF32Img (outPath : String) : IO Unit := do
  let entries : List Sym := ["bwen_l0_card_f32_solve_bytes"]
  let mod := pruneUnreachableMods
    (LeanQbe.T.Examples.NumOpt.Src.L0CardFastF32.bwenL0CardFastF32Mod.inlinePlan
      stage1L0CardF32InlPlan)
    entries
  let t0 ← IO.monoNanosNow
  let ⟨imgRes, _⟩ ← ioBarrierEq (compileX64ModuleImage mod entries)
  let t1 ← IO.monoNanosNow
  match imgRes with
  | .error e => throw (IO.userError s!"compileX64ModuleImage (f32) failed: {e}")
  | .ok img =>
    writeCodeImageLeanFile outPath
      "LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardF32Img"
      "bwenStage1L0CardF32Img"
      "Pre-Compiled x86-64 `CodeImage` for Stage-1 `f32` L0-Card Solver"
      "--dump-l0card-f32"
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
    (compIds? : Option (Array UInt32)) (deltaMin : Float := 0.0) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity
    (l0CardCfgHdr + p * 8 + cAlign8 (p * 4))
  ba := pushF64LE ba tolRel
  ba := pushU64LE ba (UInt64.ofNat maxNodes)
  ba := pushU64LE ba flags
  ba := pushU64LE ba (UInt64.ofNat kCap)
  ba := pushU64LE ba (UInt64.ofNat poolM)
  ba := pushU64LE ba (UInt64.ofNat (maxMs * 1000))
  if (flags &&& l0CardFlagMinEffect) != 0 then
    ba := pushF64LE ba deltaMin
  else
    ba := pushU64LE ba 0
  if lam0Val != 0.0 || compIds?.isSome || (flags &&& l0CardFlagMinEffect) != 0 then
    for _ in [:p] do
      ba := pushF64LE ba lam0Val
  if let some cids := compIds? then
    for j in [:p] do
      ba := pushU32LE ba (cids[j]!)
    let pad := cAlign8 (p * 4) - p * 4
    ba := pushZeros ba pad
  return ba

private structure Stage2VerifyResult where
  rc : UInt64
  dLo : Float
  pHi : Float
  gapHi : Float
  errCode : UInt64
  leaves : UInt64
  poolLen : UInt64
  poolM : UInt64
  bestMs : Float
  deriving Repr, Inhabited

private def runNativeStage2 (chkCode : LeanQbe.Native.Code) (chkOff : Nat)
    (probRo : LeanQbe.Native.RoBuf) (certBA : ByteArray) (n p reps : Nat) :
    IO Stage2VerifyResult := do
  if certBA.size < 64 then
    return { rc := 0, dLo := 0.0, pHi := 0.0, gapHi := 0.0, errCode := 8,
             leaves := 0, poolLen := 0, poolM := 0, bestMs := 0.0 }
  let flags2 := cReadU64LE certBA 24
  let m2 := max 1 (((flags2 >>> 8) &&& 255).toNat)
  let md2 := max 1 (min (p + 2) (((flags2 >>> 16) &&& 65535).toNat))
  let w2Need := max 256 (l0c1WorkBytes n p m2 md2 + (if (flags2 &&& 8) != 0 then p * 8 else 0))
  LeanQbe.Native.RoBuf.withLoaded certBA fun certRo =>
    LeanQbe.Native.WorkBuf.withAlloc w2Need fun work2 => do
      let args : Array LeanQbe.Native.WorkArg :=
        #[.roPtr 0, .roLen 0, .roPtr 1, .roLen 1, .workPtr 0, .workLen 0]
      let t0 ← IO.monoNanosNow
      let res0 ← chkCode.runWithRoAndWork chkOff #[probRo, certRo] #[work2] #[] args
      let t1 ← IO.monoNanosNow
      let mut bestMs := (t1 - t0).toFloat / 1e6
      let hdr2 ← work2.read 0 64
      for _ in [1 : max 1 reps] do
        let ta ← IO.monoNanosNow
        let resi ← chkCode.runWithRoAndWork chkOff #[probRo, certRo] #[work2] #[] args
        let tb ← IO.monoNanosNow
        unless resi.rc == res0.rc do
          throw (IO.userError "Stage-2 L0C1 checker nondeterministic rc across reps")
        let ms := (tb - ta).toFloat / 1e6
        if ms < bestMs then bestMs := ms
      return {
        rc := res0.rc
        dLo := readF64LE hdr2 8
        pHi := readF64LE hdr2 16
        gapHi := readF64LE hdr2 24
        errCode := cReadU64LE hdr2 32
        leaves := cReadU64LE hdr2 40
        poolLen := cReadU64LE hdr2 48
        poolM := cReadU64LE hdr2 56
        bestMs := bestMs
      }

private def makeSynthBwn1 (n p : Nat) (seed : UInt64) (signed : Bool) (rhoVal : Float)
    (lam1Val : Float) (trueCols : Array (Nat × Float))
    (dupCluster : Bool := false) (nonnegX : Bool := false) : ByteArray := Id.run do
  let sz := bwenProbBytesSize n p 0
  let mut ba := ByteArray.emptyWithCapacity sz
  ba := pushU64LE ba bwenWireMagic
  ba := pushU64LE ba bwenWireVersion
  ba := pushU64LE ba (UInt64.ofNat n)
  ba := pushU64LE ba (UInt64.ofNat p)
  ba := pushU64LE ba 0
  ba := pushU64LE ba 0
  ba := pushU64LE ba 0
  ba := pushU64LE ba (UInt64.ofNat sz)
  -- Generate deterministic column-major X
  let mut xCols : Array (Array Float) := Array.emptyWithCapacity p
  let mut st := seed
  for j in [:p] do
    let mut col := Array.emptyWithCapacity n
    if dupCluster && j > 0 && j % 3 != 0 then
      let baseCol := xCols[(j / 3) * 3]!
      for i in [:n] do
        st := st * 6364136223846793005 + 1442695040888963407
        let u := ((st >>> 11).toFloat / 9007199254740992.0) - 0.5
        col := col.push (baseCol[i]! + 0.02 * u)
    else
      for _ in [:n] do
        st := st * 6364136223846793005 + 1442695040888963407
        let r01 := (st >>> 11).toFloat / 9007199254740992.0
        let u := if nonnegX then r01 else r01 * 2.0 - 1.0
        col := col.push u
    xCols := xCols.push col
  for j in [:p] do
    let col := xCols[j]!
    for i in [:n] do
      ba := pushF64LE ba (col[i]!)
  -- y = sum trueCols + small noise
  for i in [:n] do
    st := st * 6364136223846793005 + 1442695040888963407
    let eps := (((st >>> 11).toFloat / 9007199254740992.0) - 0.5) * 0.05
    let mut yi := eps
    for (cj, bv) in trueCols do
      if cj < p then
        yi := yi + bv * (xCols[cj]![i]!)
    ba := pushF64LE ba yi
  for _ in [:p] do ba := pushF64LE ba lam1Val
  for _ in [:p] do ba := pushF64LE ba lam1Val
  for _ in [:p] do ba := pushF64LE ba rhoVal
  for _ in [:p] do ba := pushF64LE ba (if signed then -10.0 else 0.0)
  for _ in [:p] do ba := pushF64LE ba 10.0
  return ba

private def runVerifySelfTest (s1Code : LeanQbe.Native.Code) (solveOff : Nat)
    (chkCode : LeanQbe.Native.Code) (chkOff : Nat) (reps : Nat) : IO Unit := do
  IO.println ("# End-to-End Live W^X JIT Verification " ++
    "(`bwenStage1L0CardImg` -> `L0C1` -> `bwenL0CardCheckerImg`)")
  IO.println ("| Case | `n x p` | `K/M` | S1 JIT (ms) | S2 Verified JIT (ms) | " ++
    "Cert (B) | Leaves | Pool | `P_hi` | `gap_hi` | Status |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let baseFlags : UInt64 :=
    l0CardFlagScreen ||| l0CardFlagRelTol ||| l0CardFlagGram |||
    l0CardFlagStrong ||| l0CardFlagEmitL0c1
  let cases : Array (String × Nat × Nat × Nat × Nat × UInt64 × Float × Float ×
      Bool × Bool × Float × Bool × Array (Nat × Float)) := #[
    ("nnls_le_k3", 24, 10, 3, 1, baseFlags,
      0.01, 0.0, false, false, 0.0, false, #[(1, 1.5), (4, 0.9), (7, 0.6)]),
    ("exact_k3_signed", 24, 10, 3, 1, baseFlags ||| l0CardFlagExactK,
      0.01, 0.02, true, false, 0.0, false, #[(0, 1.4), (3, -1.1), (8, 0.7)]),
    ("topm10_rashomon", 24, 9, 2, 10, baseFlags,
      0.01, 0.0, false, false, 0.0, false, #[(2, 1.2), (6, 0.8)]),
    ("comp_distinct_sos1", 24, 12, 3, 5, baseFlags ||| l0CardFlagCompDistinct,
      0.01, 0.0, false, true, 0.0, false, #[(0, 1.3), (3, 0.9), (6, 0.7)]),
    ("min_effect_top3", 24, 9, 2, 3, baseFlags ||| l0CardFlagMinEffect,
      0.01, 0.0, true, false, 0.2, false, #[(1, 1.2), (5, -0.8)]),
    ("obbt_rins_nonneg", 24, 12, 3, 1, baseFlags ||| l0CardFlagObbt ||| l0CardFlagRins,
      0.0, 0.0, false, false, 0.0, true, #[(2, 1.4), (5, 0.8), (9, 0.5)])
  ]
  let savedProbRef ← IO.mkRef (none : Option (ByteArray × ByteArray × Nat × Nat))
  for idx in [:cases.size] do
    let (name, n, p, kCap, poolM, flags, rhoVal, lam0Val, signed, compDist,
      deltaMin, nonnegX, trueCols) := cases[idx]!
    let probBA := makeSynthBwn1 n p (0x12345678 + UInt64.ofNat idx * 97)
      signed rhoVal 0.0 trueCols compDist nonnegX
    let compIds? : Option (Array UInt32) :=
      if compDist then some (Array.ofFn (n := p) fun j => UInt32.ofNat (j.val / 3))
      else none
    let cfgBA := encodeL0CardCfg 1e-4 50000 flags kCap poolM 10000 p lam0Val compIds? deltaMin
    let baseWork := l0CardWorkBytes n p kCap poolM
    let totalWork := baseWork + l0CardEmitTailBytes
    LeanQbe.Native.RoBuf.withLoaded probBA fun probRo =>
      LeanQbe.Native.RoBuf.withLoaded cfgBA fun cfgRo =>
        LeanQbe.Native.WorkBuf.withAlloc totalWork fun work1 => do
          let args : Array LeanQbe.Native.WorkArg :=
            #[.roPtr 0, .roLen 0, .roPtr 1, .roLen 1, .workPtr 0, .workLen 0]
          let t0 ← IO.monoNanosNow
          let res1 ← s1Code.runWithRoAndWork solveOff #[probRo, cfgRo] #[work1] #[] args
          let t1 ← IO.monoNanosNow
          let s1Ms := (t1 - t0).toFloat / 1e6
          unless res1.rc == 1 do
            let h1 ← work1.read 0 64
            let errC := cReadU64LE h1 32
            throw (IO.userError s!"verify-self-test {name}: Stage-1 failed rc={res1.rc} err={errC}")
          let certSzBA ← work1.read baseWork 8
          let certBytes := (cReadU64LE certSzBA 0).toNat
          unless certBytes >= 64 && baseWork + 8 + certBytes <= totalWork do
            throw (IO.userError
              s!"verify-self-test {name}: invalid emitted L0C1 cert size={certBytes}")
          let certBA ← work1.read (baseWork + 8) certBytes
          let s2 ← runNativeStage2 chkCode chkOff probRo certBA n p reps
          unless s2.rc == 1 do
            throw (IO.userError
              (s!"verify-self-test {name}: Stage-2 VERIFIED checker rejected valid cert! " ++
               s!"rc={s2.rc} err={s2.errCode}"))
          if idx == 0 then
            savedProbRef.set (some (probBA, certBA, n, p))
          IO.println (
            s!"| `{name}` | `{n}x{p}` | `{kCap}/{poolM}` | {fmtMs s1Ms} | {fmtMs s2.bestMs} | " ++
            s!"{certBytes} | {s2.leaves} | `{s2.poolLen}/{s2.poolM}` | `{fmtSci2 s2.pHi}` | " ++
            s!"`{fmtSci2 s2.gapHi}` | VERIFIED |")
  -- Hostile tampering suite on live verified x86-64 W^X JIT image!
  let some (probBA, certBA, n, p) ← savedProbRef.get
    | throw (IO.userError "verify-self-test: no saved cert for hostile test")
  let attacks : Array (String × ByteArray) := #[
    ("bad_magic", certBA.set! 0 (certBA.get! 0 ^^^ 0xFF)),
    ("truncated_cert", certBA.extract 0 (certBA.size - 16)),
    ("bad_version", certBA.set! 8 (certBA.get! 8 + 1)),
    ("zero_events", Id.run do
      let mut b := certBA
      for k in [:8] do b := b.set! (56 + k) 0
      return b),
    ("corrupt_tail_byte", certBA.set! (certBA.size - 1) (certBA.get! (certBA.size - 1) ^^^ 0x5A))
  ]
  let rejRef ← IO.mkRef (0 : Nat)
  LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
    for (atkName, badCert) in attacks do
      let s2 ← runNativeStage2 chkCode chkOff probRo badCert n p 1
      unless s2.rc == 0 do
        throw (IO.userError
          s!"verify-self-test hostile '{atkName}': checker ACCEPTED tampered cert! rc={s2.rc}")
      rejRef.modify (· + 1)
  let rej ← rejRef.get
  IO.println ("- Hostile tampering checks on verified `bwenL0CardCheckerImg` W^X JIT: " ++
    s!"**{rej}/{attacks.size} rejected (`rc=0`)**.")
  if !bwenStage1L0CardF32Img.text.isEmpty then
    if let some f32Off := bwenStage1L0CardF32Img.entry? "bwen_l0_card_f32_solve_bytes" then
      let f32Code ← LeanQbe.Native.Code.load .x86_64 bwenStage1L0CardF32Img.text
      IO.println ""
      IO.println ("## Stage-1 `f32` (`vcvtps2pd`, `bwenStage1L0CardF32Img`) -> `L0C1` -> " ++
        "Exact `f64` Verified Checker")
      IO.println ("| Case | `n x p` | Mem↓ | `K/M` | S1 `f32` (ms) | S2 Verified (ms) | " ++
        "Cert (B) | Leaves | Pool | `P_hi` | Status |")
      IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
      for idx in [:cases.size] do
        let (name, n, p, kCap, poolM, flags, rhoVal, lam0Val, signed, compDist,
          deltaMin, nonnegX, trueCols) := cases[idx]!
        let probBA := makeSynthBwn1 n p (0x12345678 + UInt64.ofNat idx * 97)
          signed rhoVal 0.0 trueCols compDist nonnegX
        let bwf1BA ← match bwn1ToBwf1 probBA with
          | .ok b => pure b
          | .error e => throw (IO.userError s!"verify-self-test f32 {name}: {e}")
        let memRatio := probBA.size.toFloat / (max 1 bwf1BA.size).toFloat
        let compIds? : Option (Array UInt32) :=
          if compDist then some (Array.ofFn (n := p) fun j => UInt32.ofNat (j.val / 3))
          else none
        let cfgBA := encodeL0CardCfg 1e-4 50000 flags kCap poolM 10000 p lam0Val compIds? deltaMin
        let baseWork := l0CardF32WorkBytes n p kCap poolM
        let totalWork := baseWork + l0CardEmitTailBytes
        LeanQbe.Native.RoBuf.withLoaded probBA fun probRo =>
          LeanQbe.Native.RoBuf.withLoaded bwf1BA fun bwf1Ro =>
            LeanQbe.Native.RoBuf.withLoaded cfgBA fun cfgRo =>
              LeanQbe.Native.WorkBuf.withAlloc totalWork fun work1 => do
                let args : Array LeanQbe.Native.WorkArg :=
                  #[.roPtr 0, .roLen 0, .roPtr 1, .roLen 1, .workPtr 0, .workLen 0]
                let t0 ← IO.monoNanosNow
                let res1 ← f32Code.runWithRoAndWork f32Off #[bwf1Ro, cfgRo] #[work1] #[] args
                let t1 ← IO.monoNanosNow
                let s1Ms := (t1 - t0).toFloat / 1e6
                unless res1.rc == 1 do
                  throw (IO.userError s!"verify-self-test f32 {name}: S1 failed rc={res1.rc}")
                let certSzBA ← work1.read baseWork 8
                let certBytes := (cReadU64LE certSzBA 0).toNat
                unless certBytes >= 64 && baseWork + 8 + certBytes <= totalWork do
                  throw (IO.userError s!"verify-self-test f32 {name}: bad cert size={certBytes}")
                let certBA ← work1.read (baseWork + 8) certBytes
                let s2 ← runNativeStage2 chkCode chkOff probRo certBA n p reps
                unless s2.rc == 1 do
                  throw (IO.userError
                    s!"verify-self-test f32 {name}: exact f64 S2 REJECTED cert err={s2.errCode}")
                IO.println (
                  s!"| `{name}` | `{n}x{p}` | {fmtRatio2 memRatio} | `{kCap}/{poolM}` | " ++
                  s!"{fmtMs s1Ms} | {fmtMs s2.bestMs} | {certBytes} | {s2.leaves} | " ++
                  s!"`{s2.poolLen}/{s2.poolM}` | `{fmtSci2 s2.pHi}` | VERIFIED |")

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
    (f32Code? : Option (LeanQbe.Native.Code × Nat))
    (chkCode? : Option (LeanQbe.Native.Code × Nat))
    (opts : CliOpts) (path : String) : IO (Option Float × Bool) := do
  let rawProb ← IO.FS.readBinFile path
  let probBA ← patchRhoFloor rawProb opts.rhoFloor
  let n := (cReadU64LE probBA 16).toNat
  let p := (cReadU64LE probBA 24).toNat
  let compIds? ← match opts.compIdsPath? with
    | some cp => some <$> loadCompIds cp p
    | none => pure none
  let isPath := opts.mode == "ext2"
  let isF32 := opts.mode == "f32"
  let doVerify := opts.verify && !isPath && chkCode?.isSome
  let flags : UInt64 :=
    l0CardFlagScreen ||| l0CardFlagRelTol ||| l0CardFlagGram ||| l0CardFlagStrong |||
    (if opts.exactK then l0CardFlagExactK else 0) |||
    (if opts.noSos1 then l0CardFlagNoSos1 else 0) |||
    (if opts.noObbtRins then l0CardFlagNoObbtRins else 0) |||
    (if doVerify then l0CardFlagEmitL0c1 else 0) |||
    (if compIds?.isSome then l0CardFlagCompDistinct else 0)
  let cfgBA := encodeL0CardCfg opts.tolRel opts.maxNodes flags
    opts.kCap opts.poolM opts.maxMs p opts.lam0Val compIds?
  let (s1Code, entryOff, s1ProbBA, memTag) ←
    if isF32 then
      let some (fc, fo) := f32Code?
        | throw (IO.userError "Stage1L0CardF32Img not loaded for --mode f32")
      let bwf1 ← match bwn1ToBwf1 probBA with
        | .ok b => pure b
        | .error e => throw (IO.userError s!"{path}: {e}")
      let r := probBA.size.toFloat / (max 1 bwf1.size).toFloat
      pure (fc, fo, bwf1, s!" [f32:{fmtRatio2 r}]")
    else
      pure (code, if isPath then pathOff else solveOff, probBA, "")
  let baseWork :=
    if isF32 then l0CardF32WorkBytes n p opts.kCap opts.poolM
    else if isPath then l0CardPathWorkBytes n p opts.kCap
    else l0CardWorkBytes n p opts.kCap opts.poolM
  unless baseWork > 0 do
    throw (IO.userError s!"{path}: invalid work bytes for n={n} p={p} K={opts.kCap}")
  let totalWork := if doVerify then baseWork + l0CardEmitTailBytes else baseWork
  let baseOff := if isPath then l0CardWorkBytes n p opts.kCap 1 else 0
  let pathStride := l0CardPathRec + p * 8
  let (rc, hdrBA, pathTailBA, jitMs, s2Str) ←
    LeanQbe.Native.RoBuf.withLoaded probBA fun probRo =>
      LeanQbe.Native.RoBuf.withLoaded s1ProbBA fun s1Ro =>
        LeanQbe.Native.RoBuf.withLoaded cfgBA fun cfgRo =>
          LeanQbe.Native.WorkBuf.withAlloc totalWork fun work1 => do
            let args : Array LeanQbe.Native.WorkArg :=
              #[.roPtr 0, .roLen 0, .roPtr 1, .roLen 1, .workPtr 0, .workLen 0]
            let t0 ← IO.monoNanosNow
            let res0 ← s1Code.runWithRoAndWork entryOff #[s1Ro, cfgRo] #[work1] #[] args
            let t1 ← IO.monoNanosNow
            let mut bestMs := (t1 - t0).toFloat / 1e6
            let hdrBA ← work1.read 0 64
            let tailBA ←
              if isPath then work1.read baseOff (opts.kCap * pathStride)
              else pure ByteArray.empty
            if opts.reps > 1 then
              for _ in [1 : opts.reps] do
                let ta ← IO.monoNanosNow
                let resi ← s1Code.runWithRoAndWork entryOff #[s1Ro, cfgRo] #[work1] #[] args
                let tb ← IO.monoNanosNow
                unless resi.rc == res0.rc do
                  throw (IO.userError s!"{path}: nondeterministic rc across reps")
                let ms := (tb - ta).toFloat / 1e6
                if ms < bestMs then bestMs := ms
            let mut s2Msg := memTag
            if doVerify && res0.rc == 1 then
              if let some (chkCode, chkOff) := chkCode? then
                let certSzBA ← work1.read baseWork 8
                let certBytes := (cReadU64LE certSzBA 0).toNat
                if certBytes >= 64 && baseWork + 8 + certBytes <= totalWork then
                  let certBA ← work1.read (baseWork + 8) certBytes
                  let s2 ← runNativeStage2 chkCode chkOff probRo certBA n p opts.reps
                  s2Msg := s2Msg ++ (if s2.rc == 1 then s!" [S2:{fmtMs s2.bestMs}ms,{s2.leaves}L]"
                    else s!" [S2:FAIL({s2.errCode})]")
                else
                  s2Msg := s2Msg ++ " [S2:NO_CERT]"
            return (res0.rc, hdrBA, tailBA, bestMs, s2Msg)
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
  let mut parityStr := (if rc == 1 then "OPT" else s!"ERR({errCode})") ++ s2Str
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
    parityStr := (if bitExact then "EXACT"
      else s!"DIFF(rc={rc}/{ref.rc},n={nodes}/{ref.nodes})") ++ s2Str
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println (
    s!"| {name} | `{opts.mode}` | `{n}x{p}` | `K={opts.kCap},M={opts.poolM}` | " ++
    s!"{fmtMs jitMs} | {refMsStr} | {ratioStr} | {nodes} | {poolOrCert} | " ++
    s!"`{fmtSci2 pHi}` | `{fmtSci2 gapHi}` | {parityStr} |")
  return (ratioVal, rc == 1)

private def parseCsvU32List (s : String) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := #[]
  for tok in s.splitOn "," do
    if !tok.isEmpty then
      if let some v := tok.toNat? then
        out := out.push (UInt32.ofNat v)
  return out

private def runSuiteTsv (code : LeanQbe.Native.Code) (solveOff pathOff : Nat)
    (chkCode? : Option (LeanQbe.Native.Code × Nat))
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
    let doVerify := opts.verify && !isPath && chkCode?.isSome
    let modeStr := if isPath then "ext2" else if mReq > 1 then "ext3" else "ext1"
    let entryOff := if isPath then pathOff else solveOff
    let flags : UInt64 :=
      l0CardFlagScreen ||| l0CardFlagRelTol ||| l0CardFlagGram ||| l0CardFlagStrong |||
      (if opts.noSos1 then l0CardFlagNoSos1 else 0) |||
      (if opts.noObbtRins then l0CardFlagNoObbtRins else 0) |||
      (if doVerify then l0CardFlagEmitL0c1 else 0)
    let cfgBA := encodeL0CardCfg opts.tolRel opts.maxNodes flags
      qParam mReq opts.maxMs p opts.lam0Val none
    let baseWork :=
      if isPath then l0CardPathWorkBytes n p qParam
      else l0CardWorkBytes n p qParam mReq
    let totalWork := if doVerify then baseWork + l0CardEmitTailBytes else baseWork
    let baseOff := if isPath then l0CardWorkBytes n p qParam 1 else 0
    let pathStride := l0CardPathRec + p * 8
    let (rc, hdrBA, pathTailBA, jitMs, s2Str) ←
      LeanQbe.Native.RoBuf.withLoaded probBA fun probRo =>
        LeanQbe.Native.RoBuf.withLoaded cfgBA fun cfgRo =>
          LeanQbe.Native.WorkBuf.withAlloc totalWork fun work1 => do
            let args : Array LeanQbe.Native.WorkArg :=
              #[.roPtr 0, .roLen 0, .roPtr 1, .roLen 1, .workPtr 0, .workLen 0]
            let t0 ← IO.monoNanosNow
            let res0 ← code.runWithRoAndWork entryOff #[probRo, cfgRo] #[work1] #[] args
            let t1 ← IO.monoNanosNow
            let mut bestMs := (t1 - t0).toFloat / 1e6
            let hdrBA ← work1.read 0 64
            let tailBA ←
              if isPath then work1.read baseOff (qParam * pathStride)
              else pure ByteArray.empty
            for _ in [1 : opts.reps] do
              let ta ← IO.monoNanosNow
              let _ ← code.runWithRoAndWork entryOff #[probRo, cfgRo] #[work1] #[] args
              let tb ← IO.monoNanosNow
              let ms := (tb - ta).toFloat / 1e6
              if ms < bestMs then bestMs := ms
            let mut s2Msg := ""
            if doVerify && res0.rc == 1 then
              if let some (chkCode, chkOff) := chkCode? then
                let certSzBA ← work1.read baseWork 8
                let certBytes := (cReadU64LE certSzBA 0).toNat
                if certBytes >= 64 && baseWork + 8 + certBytes <= totalWork then
                  let certBA ← work1.read (baseWork + 8) certBytes
                  let s2 ← runNativeStage2 chkCode chkOff probRo certBA n p opts.reps
                  s2Msg := if s2.rc == 1 then s!" [S2:{fmtMs s2.bestMs}ms]"
                    else s!" [S2:FAIL({s2.errCode})]"
            return (res0.rc, hdrBA, tailBA, bestMs, s2Msg)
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
    let mut parityStr := (if rc == 1 then "OPT" else "TIMEOUT") ++ s2Str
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
  if let some outPath := opts.dumpF32ImgPath? then
    dumpStage1L0CardF32Img outPath
    return 0
  if let some binPath := opts.dumpBinPath? then
    IO.FS.writeBinFile binPath bwenStage1L0CardImg.text
    IO.println s!"Wrote {bwenStage1L0CardImg.text.size} B -> {binPath}"
    for (nm, off) in bwenStage1L0CardImg.entries do
      IO.println s!"  entry {nm} @ 0x{u64ToHex16 (UInt64.ofNat off)} ({off})"
    return 0
  if let some binPath := opts.dumpChkAvx512BinPath? then
    IO.FS.writeBinFile binPath bwenL0CardCheckerAvx512Img.text
    IO.println s!"Wrote {bwenL0CardCheckerAvx512Img.text.size} B -> {binPath}"
    for (nm, off) in bwenL0CardCheckerAvx512Img.entries do
      IO.println s!"  entry {nm} @ 0x{u64ToHex16 (UInt64.ofNat off)} ({off})"
    return 0
  let cpuAvx512 ← hasCpuAvx512
  let useAvx512 := cpuAvx512 || opts.forceAvx512
  let some solveOff := bwenStage1L0CardImg.entry? "bwen_l0_card_fast_solve_bytes"
    | throw (IO.userError "bwenStage1L0CardImg missing bwen_l0_card_fast_solve_bytes")
  let some pathOff := bwenStage1L0CardImg.entry? "bwen_l0_card_fast_path_bytes"
    | throw (IO.userError "bwenStage1L0CardImg missing bwen_l0_card_fast_path_bytes")
  let (chkImg, chkEntryNm, chkTag) :=
    if useAvx512 then
      (bwenL0CardCheckerAvx512Img, "bwen_l0_card_check_v8_bytes",
       "EVEX-512 `bwenL0CardCheckerAvx512Img`, 48 fns")
    else
      (bwenL0CardCheckerImg, "bwen_l0_card_check_bytes",
       "AVX2 `bwenL0CardCheckerImg`, 46 fns")
  let some chkOff := chkImg.entry? chkEntryNm
    | throw (IO.userError s!"checker image missing {chkEntryNm}")
  let t0 ← IO.monoNanosNow
  let code ← LeanQbe.Native.Code.load .x86_64 bwenStage1L0CardImg.text
  let chkCode ← LeanQbe.Native.Code.load .x86_64 chkImg.text
  let f32Code? ←
    if !bwenStage1L0CardF32Img.text.isEmpty then
      match bwenStage1L0CardF32Img.entry? "bwen_l0_card_f32_solve_bytes" with
      | some fOff =>
        let fc ← LeanQbe.Native.Code.load .x86_64 bwenStage1L0CardF32Img.text
        pure (some (fc, fOff))
      | none => pure none
    else pure none
  let t1 ← IO.monoNanosNow
  IO.println ("# Stage-1 `L0CardFast` + Verified Stage-2 `L0C1` Live LeanQbe W^X JIT Benchmark")
  IO.println (
    s!"- Stage-1 image: {bwenStage1L0CardImg.text.size} B " ++
    s!"(`solve@{solveOff}`, `path@{pathOff}`)" ++
    (if !bwenStage1L0CardF32Img.text.isEmpty then
      s!", Stage-1 `f32` (`vcvtps2pd`): {bwenStage1L0CardF32Img.text.size} B"
     else ""))
  let loadMs := fmtMs ((t1 - t0).toFloat / 1e6)
  IO.println (
    s!"- Stage-2 verified image ({chkTag}, cpu_avx512={cpuAvx512}): {chkImg.text.size} B " ++
    s!"(`{chkEntryNm}@{chkOff}`), W^X load {loadMs} ms")
  if let some refBin := opts.refBin? then
    IO.println s!"- Reference `g++ -O3 -march=native`: `{refBin}`"
  IO.println ""
  if opts.verifySelfTest then
    runVerifySelfTest code solveOff chkCode chkOff opts.reps
    return 0
  if let some tsvPath := opts.suiteTsv? then
    runSuiteTsv code solveOff pathOff (some (chkCode, chkOff)) opts tsvPath
    return 0
  if opts.bwn1Files.isEmpty then
    IO.println ("No --bwn1, --suite-tsv, or --verify-self-test provided; " ++
      "both W^X images loaded and verified OK.")
    return 0
  IO.println ("| Dataset | Mode | `n x p` | Config | JIT (ms) | `g++ -O3` (ms) | " ++
    "JIT/`g++` | Nodes | Pool/Cert | `P_hi` | `gap_hi` | Parity |")
  IO.println "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logSum : Float := 0.0
  let mut ratioCnt : Nat := 0
  for path in opts.bwn1Files do
    let (rat?, _) ← runOneBwn1 code solveOff pathOff f32Code? (some (chkCode, chkOff)) opts path
    if let some r := rat? then
      if r > 0.0 then
        logSum := logSum + Float.log r
        ratioCnt := ratioCnt + 1
  if ratioCnt > 0 then
    let geo := Float.exp (logSum / ratioCnt.toFloat)
    IO.println s!"| **Geomean (`{ratioCnt}`)** | | | | | | **{fmtRatio2 geo}** | | | | | |"
  return 0
