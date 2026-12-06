/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.SegCertOracleCommon

/-!
# Dual-Arch `CrossOracle` Sharding & Extended Solver Oracles (`SegCertCrossOracle`)

Extends `SegCertOracleCommon` with:
1. Parallel (`Task.spawn`) whole-Kissat `CrossPlan` + `Hints` evaluation and deterministic
   `CrossOracleS00..S<NN>.lean` sharding (`<= 128`-element chunks, `<= 99` cols, `<= 1,083` inner
   lines / `< 100 KiB` per shard, interleaved `cd_x64_<fn>` / `cd_arm_<fn>`).
2. Merged dual-arch `profile_merged.json` emission (`max` bound & `flat_size` across x64 + Arm64)
   guaranteeing symmetric `heavy_fns` splits in `gen_build_segs.py`.
3. Additional `GenOracle` drivers for `cec-frontdoor`, `vibesat`, and `lcnf-c0`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.SegCertOracle

open LeanQbe.T

/-! ## 1. `CrossOracleS00..S<NN>` Formatter & Deterministic Bin-Packer -/

private def crossColLimit : Nat := 99
private def crossChunkSize : Nat := 128
private def crossMaxInnerLines : Nat := 1083

private def fmtCrossNatList (defName : String) (nums : List Nat) : List String :=
  let hdr := s!"@[expose] def {defName} : List Nat :="
  match nums with
  | [] => [hdr ++ " []"]
  | first :: rest => Id.run do
    let mut out : Array String := #[hdr]
    let mut cur := s!"  [{first}"
    for x in rest do
      let cand := s!"{cur}, {x}"
      if cand.length + 1 ≤ crossColLimit then
        cur := cand
      else
        out := out.push (cur ++ ",")
        cur := s!"   {x}"
    out := out.push (cur ++ "]")
    return out.toList

private def splitNatChunks (sz : Nat) (xs : List Nat) : List (List Nat) :=
  let rec go (fuel : Nat) (rem : List Nat) (acc : List (List Nat)) : List (List Nat) :=
    match fuel, rem with
    | 0, _ | _, [] => acc.reverse
    | f + 1, _ => go f (rem.drop sz) (rem.take sz :: acc)
  go (xs.length + 1) xs []

/-- Format one `cd_<x64|arm>_<fn>` block (`<= 128`-element `_c0.._ck` chunks when `> 128`). -/
def fmtCrossEntryBlock (defName : String) (nums : List Nat) : List String :=
  if nums.length ≤ crossChunkSize then
    fmtCrossNatList defName nums
  else Id.run do
    let chunks := splitNatChunks crossChunkSize nums
    let mut out : Array String := #[]
    let mut cnames : Array String := #[]
    for (ch, idx) in chunks.zipIdx do
      let cn := s!"{defName}_c{idx}"
      cnames := cnames.push cn
      for ln in fmtCrossNatList cn ch do
        out := out.push ln
    out := out.push s!"@[expose] def {defName} : List Nat :="
    let cs := cnames.toList
    match cs with
    | [] => out := out.push "  []"
    | first :: rest =>
      let mut cur := s!"  {first}"
      for cn in rest do
        let cand := s!"{cur} ++ {cn}"
        if cand.length ≤ 100 then
          cur := cand
        else
          out := out.push cur
          cur := s!"  ++ {cn}"
      out := out.push cur
    return out.toList

private def renderCrossShardFile (shardMod : String) (blocks : List (List String)) : String :=
  let inner := String.intercalate "\n\n" (blocks.map (String.intercalate "\n"))
  String.intercalate "\n" [
    "/-",
    "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
    "Released under Apache 2.0 license as described in the file LICENSE.",
    "-/",
    "module",
    "",
    "public import LeanQbe.T.Target",
    "",
    "/-!",
    s!"# Precomputed `CrossPlan` RLE Oracle Shard `{shardMod}`",
    "-/",
    "",
    "set_option autoImplicit false",
    "",
    "public section",
    "",
    s!"namespace LeanQbe.T.{shardMod}",
    "",
    inner,
    "",
    s!"end LeanQbe.T.{shardMod}",
    ""
  ]

/-- Pack ordered `(archShort, fnName, nums)` entries into `CrossOracleS00..S<NN>` shards,
returning `(shardFiles, resolvedMap)` where `resolvedMap` holds `(archShort, fnName, shardMod,
defName)`. -/
def packCrossOracleShards (entries : List (String × Sym × List Nat)) :
    List (String × String) × List (String × Sym × String × String) := Id.run do
  let mut shards : Array (List (List String)) := #[]
  let mut curBlocks : Array (List String) := #[]
  let mut curLines : Nat := 0
  let mut shardIdx : Nat := 0
  let mut resolved : Array (String × Sym × String × String) := #[]
  for (archShort, fnNm, nums) in entries do
    let defNm := s!"cd_{archShort}_{fnNm}"
    let blk := fmtCrossEntryBlock defNm nums
    let blkLen := blk.length
    let addLen := if curLines == 0 then blkLen else 1 + blkLen
    if curLines > 0 && curLines + addLen > crossMaxInnerLines then
      shards := shards.push curBlocks.toList
      shardIdx := shardIdx + 1
      curBlocks := #[blk]
      curLines := blkLen
    else
      curBlocks := curBlocks.push blk
      curLines := curLines + addLen
    let pad := if shardIdx < 10 then s!"0{shardIdx}" else s!"{shardIdx}"
    resolved := resolved.push (archShort, fnNm, s!"CrossOracleS{pad}", defNm)
  if !curBlocks.isEmpty then
    shards := shards.push curBlocks.toList
  let mut files : Array (String × String) := #[]
  for (blks, idx) in shards.toList.zipIdx do
    let pad := if idx < 10 then s!"0{idx}" else s!"{idx}"
    let modNm := s!"CrossOracleS{pad}"
    files := files.push (modNm, renderCrossShardFile modNm blks)
  return (files.toList, resolved.toList)

/-! ## 2. TSV Staging, Existing-Set Discovery & Dual-Arch Finalization -/

private def parseExistingCrossFns (repoOracleDir : System.FilePath) : IO (List Sym) := do
  if !(← repoOracleDir.pathExists) then return []
  let entries ← repoOracleDir.readDir
  let mut out : Array Sym := #[]
  for e in entries do
    if e.fileName.endsWith ".lean" then
      let txt ← IO.FS.readFile e.path
      for ln in txt.splitOn "\n" do
        let trimmed := String.ofList (ln.toList.dropWhile (· == ' '))
        if trimmed.startsWith "{ h with crossData := CrossOracleS" then
          -- `{ h with crossData := CrossOracleS06.cd_x64_kissat_activate_literal }`
          let parts := trimmed.splitOn ".cd_x64_"
          match parts with
          | [_, rhs] =>
            let fnNm := (rhs.splitOn " ").headD ""
            if !fnNm.isEmpty && !out.contains fnNm then
              out := out.push fnNm
          | _ => pure ()
  return out.toList

private def writeCrossTsv (path : System.FilePath)
    (rows : List (String × Sym × List Nat)) : IO Unit := do
  let lines := rows.map fun (seg, fn, ns) =>
    let nsStr := String.intercalate "," (ns.map toString)
    s!"{seg}\t{fn}\t{nsStr}"
  writeIfChanged path (String.intercalate "\n" lines ++ "\n")

private def readCrossTsv (path : System.FilePath) :
    IO (List (String × Sym × List Nat)) := do
  if !(← path.pathExists) then return []
  let txt ← IO.FS.readFile path
  let mut out : Array (String × Sym × List Nat) := #[]
  for ln in txt.splitOn "\n" do
    if !ln.isEmpty then
      match ln.splitOn "\t" with
      | [seg, fn, nsStr] =>
        let ns := (nsStr.splitOn ",").filterMap String.toNat?
        if !ns.isEmpty then out := out.push (seg, fn, ns)
      | _ => pure ()
  return out.toList

private def writeProfileMerged (outDir : System.FilePath)
    (x64Rows armRows : List (Sym × Nat × Nat)) : IO Unit := do
  let merged := x64Rows.map fun (nm, bx, sx) =>
    match armRows.find? (·.1 == nm) with
    | some (_, ba, sa) => (nm, max bx ba, max sx sa)
    | none => (nm, bx, sx)
  writeIfChanged (outDir / "profile_merged.json") (formatProfileJson merged)

private def parseProfileRows (path : System.FilePath) : IO (List (Sym × Nat × Nat)) := do
  if !(← path.pathExists) then return []
  let txt ← IO.FS.readFile path
  let mut out : Array (Sym × Nat × Nat) := #[]
  for ln in txt.splitOn "\n" do
    if ln.contains "\"name\":" then
      let p1 := ln.splitOn "\"name\": \""
      match p1 with
      | [_, r1] =>
        let nm := (r1.splitOn "\"").headD ""
        let bnd := ((r1.splitOn "\"bound\": ").getD 1 "" |>.splitOn ",").headD ""
          |>.trimAscii.toString.toNat?.getD 0
        let sz := ((r1.splitOn "\"flat_size\": ").getD 1 "" |>.splitOn "}").headD ""
          |>.trimAscii.toString.toNat?.getD 0
        if !nm.isEmpty then out := out.push (nm, bnd, sz)
      | _ => pure ()
  return out.toList

private def resolveStagedOracleDir (oracleArchDir : System.FilePath) (archShort : String)
    (baseNs : String) (resolved : List (String × Sym × String × String)) : IO Unit := do
  if !(← oracleArchDir.pathExists) then return
  for entry in (← oracleArchDir.readDir) do
    if entry.fileName.endsWith ".lean" then
      let segNm := entry.fileName.dropEnd 5 |>.toString
      let marker := s!"-- __CROSS_IMPORTS_{segNm}__"
      let mut txt ← IO.FS.readFile entry.path
      if txt.contains marker || txt.contains "__CROSS_SHARD_" then
        let mut usedShards : Array String := #[]
        for (a, fnNm, shardMod, _) in resolved do
          if a == archShort then
            let tok := s!"__CROSS_SHARD_{archShort}_{fnNm}__"
            if txt.contains tok then
              txt := txt.replace tok shardMod
              if !usedShards.contains shardMod then
                usedShards := usedShards.push shardMod
        let impBlock :=
          if usedShards.isEmpty then ""
          else "\n" ++ String.intercalate "\n"
            (usedShards.toList.map fun s => s!"public import {baseNs}.Inl.{s}")
        txt := txt.replace ("\n" ++ marker) impBlock
        writeIfChanged entry.path txt

/-- Finalize interleaved `CrossOracleS00..S<NN>.lean` shards and resolve staged `Oracle/*/*.lean`
imports once both `cross_x64.tsv` and `cross_arm64.tsv` are present in `outDir`. -/
def finalizeKissatCrossOracle (outDir : System.FilePath)
    (baseNs : String := "LeanQbe.T.Examples.Kissat.Build")
    (orderedFnNames : List Sym := []) : IO Bool := do
  let x64Tsv := outDir / "cross_x64.tsv"
  let armTsv := outDir / "cross_arm64.tsv"
  if !(← x64Tsv.pathExists) || !(← armTsv.pathExists) then
    return false
  let x64Rows ← readCrossTsv x64Tsv
  let armRows ← readCrossTsv armTsv
  let fnOrder :=
    if !orderedFnNames.isEmpty then orderedFnNames
    else
      let base := x64Rows.map (·.2.1)
      armRows.foldl (fun acc (_, nm, _) => if acc.contains nm then acc else acc ++ [nm]) base
  let mut interleaved : Array (String × Sym × List Nat) := #[]
  for nm in fnOrder do
    if let some (_, _, nsX) := x64Rows.find? (·.2.1 == nm) then
      interleaved := interleaved.push ("x64", nm, nsX)
    if let some (_, _, nsA) := armRows.find? (·.2.1 == nm) then
      interleaved := interleaved.push ("arm", nm, nsA)
  let (shardFiles, resolved) := packCrossOracleShards interleaved.toList
  let inlDir := outDir / "Inl"
  IO.FS.createDirAll inlDir
  let validNames := shardFiles.map fun (m, _) => s!"{m}.lean"
  -- Prune stale `CrossOracleS*.lean` shards above the new count
  for e in (← inlDir.readDir) do
    if e.fileName.startsWith "CrossOracleS" && e.fileName.endsWith ".lean" &&
        !validNames.contains e.fileName then
      IO.FS.removeFile e.path
  for (modNm, src) in shardFiles do
    writeIfChanged (inlDir / s!"{modNm}.lean") src
  resolveStagedOracleDir (outDir / "Oracle" / "Amd64") "x64" baseNs resolved
  resolveStagedOracleDir (outDir / "Oracle" / "Arm64") "arm" baseNs resolved
  let pX ← parseProfileRows (outDir / "profile_x64.json")
  let pA ← parseProfileRows (outDir / "profile_arm64.json")
  if !pX.isEmpty && !pA.isEmpty then
    writeProfileMerged outDir pX pA
  IO.println <|
    s!"CrossOracle: packed {interleaved.size} entries into {shardFiles.length} shards -> {inlDir}"
  return true

/-- Strip `--seg <csv>` / `--seg=<csv>` flags and optionally restrict `segs` to matching names. -/
def filterKissatSegs (args : List String) (segs : List SegInput) : List SegInput × List String :=
  let rec go (sel : List String) (kept : List String) : List String → List String × List String
    | [] => (sel, kept.reverse)
    | "--seg" :: v :: rest =>
      let parts := (v.splitOn ",").filter (!·.isEmpty)
      go (sel ++ parts) kept rest
    | a :: rest =>
      if a.startsWith "--seg=" then
        let v := (a.drop 6).toString
        let parts := (v.splitOn ",").filter (!·.isEmpty)
        go (sel ++ parts) kept rest
      else
        go sel (a :: kept) rest
  let (sel, restArgs) := go [] [] args
  let segs' := if sel.isEmpty then segs else segs.filter fun s => sel.contains s.name
  (segs', restArgs)

/-- Finalize interleaved `CrossOracleS00..S<NN>.lean` shards in `computeSegPlans` fn order. -/
def finalizeKissatCrossFromSegs (outDir : System.FilePath) (policy : InlinePolicy)
    (segs : List SegInput) (baseNs : String := "LeanQbe.T.Examples.Kissat.Build") : IO Unit := do
  let (_, infos) := computeSegPlans policy segs
  let fnOrder := (infos.flatMap (·.inlinedFlats)).map (·.name)
  let ok ← finalizeKissatCrossOracle outDir baseNs fnOrder
  if !ok then
    throw (IO.userError s!"kissat-finalize: missing cross_x64.tsv or cross_arm64.tsv in {outDir}")

/-- Parallelized Kissat per-ISA oracle + `CrossPlan` generator (replacing sequential
`runKissatOracle` with `Task.spawn` + `CrossOracleS00..S<NN>` synthesis). -/
def runKissatOracleWithCross (cfg : ArchOracleCfg) (args : List String)
    (policy : InlinePolicy) (segs : List SegInput)
    (crossMinM4Size : Nat := 180) : IO Unit := do
  let (segs, args) := filterKissatSegs args segs
  let nonFlagArgs := args.filter fun a => !a.startsWith "--"
  let freshCross := args.contains "--fresh-cross"
  let noFinalize := args.contains "--no-finalize"
  let outDir : System.FilePath := nonFlagArgs.headD ".lake/kissat-oracle"
  let baseNs := "LeanQbe.T.Examples.Kissat.Build"
  let archShort := if cfg.archTag == "x64" then "x64" else "arm"
  let existingCross ←
    if freshCross then pure []
    else parseExistingCrossFns "LeanQbe/T/Examples/Kissat/Build/Oracle/Amd64"
  let (_, infos) := computeSegPlans policy segs
  let allFlats := infos.flatMap (·.inlinedFlats)
  let preAll ← match preEvalOracleFlats cfg.isa cfg.lt
      (fun nm => existingCross.contains nm) crossMinM4Size allFlats with
    | .ok xs => pure xs
    | .error e => throw (IO.userError e)
  let archDir := outDir / "Oracle" / cfg.archDir
  IO.FS.createDirAll archDir
  let mut remPre := preAll
  let mut extAcc : List (SigEntry × Nat) := []
  let mut allMetrics : List (Sym × Nat × Nat) := []
  let mut crossRows : Array (String × Sym × List Nat) := #[]
  for info in infos do
    let n := info.inlinedFlats.length
    let segPre := remPre.take n
    remPre := remPre.drop n
    for pf in segPre do
      if !pf.crossData.isEmpty then
        crossRows := crossRows.push (info.seg.name, pf.name, pf.crossData)
    let hasCross := segPre.any fun pf => !pf.crossData.isEmpty
    let marker := if hasCross then [s!"-- __CROSS_IMPORTS_{info.seg.name}__"] else []
    let modNs := s!"{baseNs}.Oracle.{cfg.archDir}.{info.seg.name}"
    let (rawSrc, nextAcc, rows) ← renderPreEvalOracleLean
      cfg.isa cfg.fmtReg cfg.fmtVReg cfg.fmtCond
      cfg.isaMod cfg.archNs cfg.isaExpr modNs extAcc [] 0 2048 segPre
      []
      (fun nm =>
        match segPre.find? (·.name == nm) with
        | some pf =>
          if pf.crossData.isEmpty then none
          else some s!"__CROSS_SHARD_{archShort}_{nm}__.cd_{archShort}_{nm}"
        | none => none)
    let src :=
      if marker.isEmpty then rawSrc
      else rawSrc.replace s!"public import {cfg.isaMod}"
        (s!"public import {cfg.isaMod}\n-- __CROSS_IMPORTS_{info.seg.name}__")
    writeIfChanged (archDir / s!"{info.seg.name}.lean") src
    extAcc := nextAcc
    allMetrics := allMetrics ++ rows
  writeCrossTsv (outDir / s!"cross_{cfg.archTag}.tsv") crossRows.toList
  writeIfChanged (outDir / s!"profile_{cfg.archTag}.json") (formatProfileJson allMetrics)
  if !noFinalize then
    let fnOrder := allFlats.map (·.name)
    let finalized ← finalizeKissatCrossOracle outDir baseNs fnOrder
    if !finalized then
      -- Single-arch invocation: pack this arch's `CrossOracle` entries directly so `Oracle/<Arch>`
      -- has zero unresolved placeholders.
      let singleEntries := crossRows.toList.map fun (_, nm, ns) => (archShort, nm, ns)
      let (_, resolved) := packCrossOracleShards singleEntries
      resolveStagedOracleDir archDir archShort baseNs resolved
  IO.println <|
    s!"KissatOracle{cfg.archTitle}: wrote {infos.length} oracle files " ++
    s!"({allMetrics.length} fns, {crossRows.size} crossData) -> {outDir}"

/-! ## 3. Additional Dual-Arch Solver & Runtime Oracle Drivers (`P0-07`) -/

/-- Generate `Cec/Build/Oracle/<ArchDir>/FrontDoor.lean` (`20` fns, `maxBound = 4096`). -/
def runCecFrontDoorOracle (cfg : ArchOracleCfg) (args : List String)
    (cecCoreFns cecFdFns : List Fn)
    (cecCoreExt : List (SigEntry × Nat)) (cecCoreHints : List cfg.isa.Hints) : IO Unit := do
  let buildDir := args.headD "LeanQbe/T/Examples/Cec/Build"
  let outDir := s!"{buildDir}/Oracle/{cfg.archDir}"
  IO.FS.createDirAll outDir
  let coreBounds ← match compileModule cfg.isa cfg.lt cfg.isa.frame.raBytes
      cecCoreExt [] 0 cecCoreFns cecCoreHints with
    | .ok (_, bs) => pure bs
    | .error e => throw (IO.userError s!"cecCore compileModule failed: {e}")
  let some chkFn := cecCoreFns.find? (·.name == "cec_check_bytes")
    | throw (IO.userError "cec_check_bytes not found in cecCoreModule")
  let some (_, chkBnd) := coreBounds.find? (·.1 == "cec_check_bytes")
    | throw (IO.userError "cec_check_bytes bound not found")
  let ext0 := [(chkFn.sig, chkBnd)]
  let modNs := s!"LeanQbe.T.Examples.Cec.Build.Oracle.{cfg.archDir}.FrontDoor"
  let preFns ← match preEvalOracleFlats cfg.isa cfg.lt (fun _ => false) 0
      (cecFdFns.map toTFlatFn) with
    | .ok xs => pure xs
    | .error e => throw (IO.userError e)
  let (src, _, rows) ← renderPreEvalOracleLean
    cfg.isa cfg.fmtReg cfg.fmtVReg cfg.fmtCond
    cfg.isaMod cfg.archNs cfg.isaExpr modNs ext0 [] 0 4096 preFns
  writeIfChanged s!"{outDir}/FrontDoor.lean" src
  let maxB := rows.foldl (fun m r => max m r.2.1) 0
  IO.println s!"{cfg.archTag} Cec FrontDoor: {rows.length} fns, maxBound={maxB}"

private def fmtExtDefNamed (defName : String) (doc : String)
    (entries : List (SigEntry × Nat)) : String :=
  let fmtT : Ty → String
    | .bool => ".bool"
    | .bits 32 => "i32"
    | .bits 64 => "i64"
    | .bits n => s!".bits {n}"
    | t => s!"({reprStr t})"
  let items := entries.map fun ((nm, as, rs), b) =>
    let aS := String.intercalate ", " (as.map fmtT)
    let rS := String.intercalate ", " (rs.map fmtT)
    s!"(({reprStr nm}, [{aS}], [{rS}]), {b})"
  s!"/-- {doc} -/\n@[expose] def {defName} : List (SigEntry × Nat) :=\n  [" ++
    String.intercalate ",\n   " items ++ "]\n"

/-- Generate `Vibesat/Link/<ArchDir>/Oracle.lean` (`23` tail fns + `vgHelperExt` + `vgPhase3Ext`)
with zero `FEmitData` / `CrossOracle` dependency. -/
def runVibesatOracle (cfg : ArchOracleCfg) (args : List String)
    (policy : InlinePolicy) (kissatSegs : List SegInput)
    (hostGuestExt : List (SigEntry × Nat)) (tailFns : List Fn) : IO Unit := do
  let defaultOut := s!"LeanQbe/T/Examples/Vibesat/Link/{cfg.archDir}/Oracle.lean"
  let outFile : System.FilePath := args.headD defaultOut
  if let some parent := outFile.parent then
    IO.FS.createDirAll parent
  let (_, infos) := computeSegPlans policy kissatSegs
  let leafFlats := (infos.dropLast).flatMap (·.inlinedFlats)
  let leafPre ← match preEvalOracleFlats cfg.isa cfg.lt (fun _ => false) 0 leafFlats with
    | .ok xs => pure xs
    | .error e => throw (IO.userError e)
  let mut kissatExt : List (SigEntry × Nat) := []
  for pf in leafPre do
    match checkAndBoundExt cfg.isa cfg.isa.frame.raBytes [] 0 kissatExt pf.hints pf.ext with
    | some b => kissatExt := (pf.sig, b) :: kissatExt
    | none => throw (IO.userError s!"Vibesat Kissat-leaf bound check failed: {pf.name}")
  let ext0 := hostGuestExt ++ kissatExt
  let modNs := s!"LeanQbe.T.Examples.Vibesat.Link.{cfg.archDir}.Oracle"
  let preFns ← match preEvalOracleFlats cfg.isa cfg.lt (fun _ => false) 0
      (tailFns.map toTFlatFn) with
    | .ok xs => pure xs
    | .error e => throw (IO.userError e)
  let (src0, _, rows) ← renderPreEvalOracleLean
    cfg.isa cfg.fmtRegArg cfg.fmtVRegArg cfg.fmtCondArg
    cfg.isaMod cfg.archNs cfg.isaExpr modNs ext0 [] 0 2048 preFns
  let mkPairs (slice : List Fn) : List (SigEntry × Nat) :=
    slice.filterMap fun fn =>
      (rows.find? (·.1 == fn.name)).map fun (_, b, _) => (fn.sig, b)
  let helperBlock := fmtExtDefNamed "vgHelperExt" "Zero-stack helper bounds `f0..f8`."
    (mkPairs (tailFns.take 9))
  let phase3Block := fmtExtDefNamed "vgPhase3Ext"
    "Stack bounds for `f9..f12` (`vibesat_export_vin1..vg_check_bin_evs`)."
    (mkPairs ((tailFns.drop 9).take 4))
  let endTag := s!"end {modNs}"
  let src := src0.replace endTag s!"{helperBlock}\n{phase3Block}\n{endTag}"
  writeIfChanged outFile src
  let maxB := rows.foldl (fun m r => max m r.2.1) 0
  IO.println s!"{cfg.archTag} Vibesat Oracle: {rows.length} fns, maxBound={maxB} -> {outFile}"

/-- Generate `LeanQbe/T/<ArchDir>/LcnfC0FullCert<ArchTitle>Oracle.lean` (`80` fns + `allExt`). -/
def runLcnfC0Oracle (cfg : ArchOracleCfg) (args : List String)
    (rtC0Fns : List Fn) (exits : List Sym := ["lcnf_panic"]) (nX : Nat := 64) : IO Unit := do
  let defaultOut := s!"LeanQbe/T/{cfg.archDir}/LcnfC0FullCert{cfg.archTitle}Oracle.lean"
  let outFile : System.FilePath := args.headD defaultOut
  if let some parent := outFile.parent then
    IO.FS.createDirAll parent
  let modNs := s!"LeanQbe.T.{cfg.archDir}.LcnfC0FullCert{cfg.archTitle}Oracle"
  let preFns ← match preEvalOracleFlats cfg.isa cfg.lt (fun _ => false) 0
      (rtC0Fns.map toTFlatFn) with
    | .ok xs => pure xs
    | .error e => throw (IO.userError e)
  let (src0, allExtAcc, rows) ← renderPreEvalOracleLean
    cfg.isa cfg.fmtReg cfg.fmtVReg cfg.fmtCond
    cfg.isaMod cfg.archNs cfg.isaExpr modNs [] exits nX 2048 preFns
  let endTag := s!"end {modNs}"
  let src := src0.replace endTag s!"{fmtAllExt allExtAcc}\n{endTag}"
  writeIfChanged outFile src
  let maxB := rows.foldl (fun m r => max m r.2.1) 0
  IO.println s!"{cfg.archTag} LcnfC0 Oracle: {rows.length} fns, maxBound={maxB} -> {outFile}"

end LeanQbeTest.T.SegCertOracle
