/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanQbe.T.NvKit.GenMeta
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.NvCdcl.Input

/-!
# Deterministic Kissat `NvCdcl` Regeneration Driver (`scripts/GenKissatNvCdcl.lean`)

Wraps `LeanQbe.T.NvKit.GenMeta` to regenerate the entire `LeanQbe/T/Examples/Kissat/NvCdcl/`
tree (`Sigs.lean`, `UTblLeaf1..K.lean`, `UTbl.lean`, `Shard1..M.lean`, and `FullNvCdcl.lean`)
deterministically from `Src.Full.kissatModule` and `NvCdcl.Input`.

Usage:
  `lake env lean --run scripts/GenKissatNvCdcl.lean [options]`
  `--out-dir <dir>`         Output directory (default: `LeanQbe/T/Examples/Kissat/NvCdcl`)
  `--budget <nat>`          Max IR steps per shard (default: `15000`)
  `--max-leaf-bytes <nat>`  Max target bytes per `UTblLeaf` file (default: `95000`)
  `--max-fuel <nat>`        Max interpreter fuel for profiling (default: `2048`)
  `--check`                 Verify existing files on disk match regenerated output
  `-h, --help`              Show usage
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.NvCdcl

private structure GenOpts where
  outDir : String := "LeanQbe/T/Examples/Kissat/NvCdcl"
  budget : Nat := 15000
  maxLeafBytes : Nat := 100000
  maxFuel : Nat := 2048
  checkOnly : Bool := false

private def usageText : String := String.intercalate "\n"
  [ "Usage: lake env lean --run scripts/GenKissatNvCdcl.lean [options]"
  , "  --out-dir <dir>         Output directory (default: LeanQbe/T/Examples/Kissat/NvCdcl)"
  , "  --budget <nat>          Max IR steps per shard (default: 15000)"
  , "  --max-leaf-bytes <nat>  Target max bytes per UTblLeaf file (default: 100000)"
  , "  --max-fuel <nat>        Max interpreter fuel for profiling (default: 2048)"
  , "  --check                 Verify generated output matches files on disk"
  , "  -h, --help              Show this help" ]

private def parseOpts : List String → GenOpts → Except String (Option GenOpts)
  | [], o => .ok (some o)
  | "-h" :: _, _ | "--help" :: _, _ => .ok none
  | "--check" :: rest, o => parseOpts rest { o with checkOnly := true }
  | "--out-dir" :: dir :: rest, o => parseOpts rest { o with outDir := dir }
  | "--budget" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseOpts rest { o with budget := n }
    | none => .error s!"invalid --budget value: {s}"
  | "--max-leaf-bytes" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseOpts rest { o with maxLeafBytes := n }
    | none => .error s!"invalid --max-leaf-bytes value: {s}"
  | "--max-fuel" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseOpts rest { o with maxFuel := n }
    | none => .error s!"invalid --max-fuel value: {s}"
  | flag :: _, _ => .error s!"unknown or incomplete option: {flag}"

/-- Ordered list of all 41 `Src.*` modules concatenated in `Src.Full.kissatFns`. -/
private def kissatSrcModules : List (String × List Fn) :=
  [ ("Float64", Float64.fns), ("Dimacs", Dimacs.fns), ("Limits", Limits.fns)
  , ("Arena", Arena.fns), ("Watch", Watch.fns), ("Heap", Heap.fns)
  , ("Backtrack", Backtrack.fns), ("Clause", Clause.fns), ("Tiers", Tiers.fns)
  , ("Bump", Bump.fns), ("Internal", Internal.fns), ("PropSearch", PropSearch.fns)
  , ("Parse", Parse.fns), ("Collect", Collect.fns), ("Compact", Compact.fns)
  , ("Reduce", Reduce.fns), ("Deduce", Deduce.fns), ("Minimize", Minimize.fns)
  , ("Learn", Learn.fns), ("Analyze", Analyze.fns), ("Decide", Decide.fns)
  , ("Restart", Restart.fns), ("Extend", Extend.fns), ("Lucky", Lucky.fns)
  , ("Vivify", Vivify.fns), ("Backbone", Backbone.fns), ("Transitive", Transitive.fns)
  , ("Substitute", Substitute.fns), ("Dense", Dense.fns), ("Congruence", Congruence.fns)
  , ("Kitten", Kitten.fns), ("Sweep", Sweep.fns), ("Forward", Forward.fns)
  , ("Gates", Gates.fns), ("Definition", Definition.fns), ("Eliminate", Eliminate.fns)
  , ("Factor", Factor.fns), ("Reorder", Reorder.fns), ("Probe", Probe.fns)
  , ("Walk", Walk.fns), ("Search", Search.fns) ]

private def licenseHeader : String := String.intercalate "\n"
  [ "/-"
  , "Copyright (c) 2026 LeanQbe Contributors. All rights reserved."
  , "Released under Apache 2.0 license as described in the file LICENSE."
  , "-/" ]

/-- Split a single overlong token (such as a deep `))))...` paren tail) into chunks of at most
`limit` characters so every emitted line strictly obeys the 100-column cap. -/
private def splitLongToken (limit : Nat) (tok : String) : List String :=
  let rec go (fuel : Nat) (cs : List Char) (acc : List String) : List String :=
    match fuel, cs with
    | 0, _ | _, [] => acc.reverse
    | fuel' + 1, _ =>
      let chunk := cs.take limit
      let rest := cs.drop limit
      go fuel' rest (String.ofList chunk :: acc)
  let cs := tok.toList
  if cs.length ≤ limit || limit == 0 then [tok]
  else go (cs.length + 1) cs []

/-- Word-wrap a single-line space-separated expression to fit within `maxCol` columns with
`indent` prefix on every emitted line. -/
private def wrapExpr (indent : String) (maxCol : Nat) (text : String) : String :=
  let limit := maxCol - indent.length
  let tokens := (text.splitOn " ").flatMap (splitLongToken limit)
  let init : List String × String := ([], "")
  let (linesRev, cur) := tokens.foldl (fun (acc, line) tok =>
    if line.isEmpty then
      (acc, indent ++ tok)
    else if line.length + 1 + tok.length ≤ maxCol then
      (acc, line ++ " " ++ tok)
    else
      (line :: acc, indent ++ tok)) init
  let all := if cur.isEmpty then linesRev.reverse else (cur :: linesRev).reverse
  String.intercalate "\n" all

private def renderTy : Ty → String
  | .bool => ".bool"
  | .bits 8 => "i8"
  | .bits 16 => "i16"
  | .bits 32 => "i32"
  | .bits 64 => "i64"
  | .bits n => s!"(.bits {n})"
  | .float .h => "(.float .h)"
  | .float .s => "(.float .s)"
  | .float .d => "(.float .d)"
  | .float .q => "(.float .q)"
  | .pair a b => s!"(.pair {renderTy a} {renderTy b})"

private def renderTyList (ts : List Ty) : String :=
  "[" ++ String.intercalate ", " (ts.map renderTy) ++ "]"

private def renderSigEntry (se : SigEntry) : String :=
  s!"(\"{se.1}\", {renderTyList se.2.1}, {renderTyList se.2.2})"

private def toHex64 (n : Nat) : String :=
  let digits : Array Char := #['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F']
  let rec go (fuel v : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if v == 0 then acc
      else go fuel' (v / 16) (digits[v % 16]! :: acc)
  let cs := go 16 n []
  let body := if cs.isEmpty then "0" else String.ofList cs
  "0x" ++ body

private structure FnLoc where
  fnId : Nat
  modName : String
  localIdx : Nat
  fn : Fn

private def buildFnLocs (mods : List (String × List Fn)) : Array FnLoc :=
  let (_, rev) := mods.foldl (fun (gid, acc) (mName, fns) =>
    let (gid', _, acc') := fns.foldl (fun (g, li, a) fn =>
      (g + 1, li + 1, { fnId := g, modName := mName, localIdx := li, fn := fn } :: a))
      (gid, 0, acc)
    (gid', acc')) (0, [])
  rev.reverse.toArray

private def findFnIdByName (locs : Array FnLoc) (name : String) : Option FnLoc :=
  locs.find? fun l => l.fn.name == name

/-- Render `Sigs.lean` for `Src.Full.kissatModule`. -/
private def renderSigsFile (sigs : List SigEntry) (mods : List (String × List Fn)) : String :=
  let sigBody := wrapExpr "  " 99 ("[" ++ String.intercalate ", " (sigs.map renderSigEntry) ++ "]")
  let modArr := mods.toArray
  let nMods := modArr.size
  let pfxLines := (List.range nMods).map fun i =>
    let mName := modArr[i]!.1
    if i == 0 then
      s!"private abbrev pfx_0 : List Fn := Src.{mName}.fns"
    else
      s!"private abbrev pfx_{i} : List Fn := pfx_{i - 1} ++ Src.{mName}.fns"
  let lastIdx := nMods - 1
  let rec mkMemLines (i : Nat) (acc : List String) : List String :=
    match i with
    | 0 =>
      let mName := modArr[0]!.1
      let line :=
        s!"theorem mem_of_{mName} : ∀ f ∈ Src.{mName}.fns, f ∈ kissatModule.fns := prefix_0"
      (line :: acc).reverse
    | i' + 1 =>
      let mName := modArr[i' + 1]!.1
      let prevThm := if i' + 1 == lastIdx then "kissatFns_self" else s!"prefix_{i' + 1}"
      let memLine :=
        s!"theorem mem_of_{mName} : ∀ f ∈ Src.{mName}.fns, f ∈ kissatModule.fns := sub_r {prevThm}"
      let pfxLine :=
        s!"private theorem prefix_{i'} : ∀ f ∈ pfx_{i'}, f ∈ kissatModule.fns := sub_l {prevThm}"
      mkMemLines i' (pfxLine :: memLine :: acc)
  let memLines := mkMemLines lastIdx []
  let lines : List String :=
    [ licenseHeader
    , "module"
    , ""
    , "public import LeanQbe.T.NvKit.Shard"
    , "public import LeanQbe.T.Examples.Kissat.Src.Full"
    , "import LeanQbe.T.NvKit.SigsCommon"
    , ""
    , "/-!"
    , "# Literal Signature Table & Membership Bridges for `Src.Full.kissatModule` (`NvCdcl.Sigs`)"
    , ""
    , "Zero `Kissat.Proof.*` imports (`<= std3`, arch-free)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "namespace LeanQbe.T.Examples.Kissat.NvCdcl"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit"
    , "open LeanQbe.T.Examples.Kissat"
    , "open LeanQbe.T.Examples.Kissat.Src.Full"
    , ""
    , "public section"
    , ""
    , s!"/-- Literal `{sigs.length}`-entry signature table matching " ++
        "`Src.Full.kissatModule.fns` 1-to-1. -/"
    , "@[expose] def kissatSigs : List SigEntry :="
    , sigBody
    , "" ] ++ pfxLines ++
    [ ""
    , s!"private theorem kissatFns_self : ∀ f ∈ pfx_{lastIdx}, f ∈ kissatModule.fns :="
    , "  fun _ hf => hf"
    , "" ] ++ memLines ++
    [ ""
    , "/-- Certify one `UTblOkAt` leaf from `xs[localIdx]? = some fn` " ++
        "and a kernel `compileU` check. -/"
    , "theorem utbl_leaf_of_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}"
    , "    (hsub : ∀ f ∈ xs, f ∈ kissatModule.fns)"
    , "    (hget : xs[localIdx]? = some fn)"
    , "    (hsig : kissatSigs[fnId]? = some fn.sig)"
    , "    (hcomp : compileU kissatSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :"
    , "    UTblOkAt kissatModule kissatSigs 0 fnId (.leaf uf) :="
    , "  utbl_leaf_of_sub (fun _ h => h) kissatModule_wf hsub hget hsig hcomp"
    , ""
    , "end"
    , ""
    , "end LeanQbe.T.Examples.Kissat.NvCdcl" ]
  String.intercalate "\n" lines ++ "\n"

/-- Render one `uf_<id>` + `ok_<id>` pair. -/
private def renderLeafEntry (loc : FnLoc) (uf : UFlat) : String :=
  let body := wrapExpr "  " 99 (renderUFlat uf)
  String.intercalate "\n"
    [ s!"/-- `UFlat` for `{loc.fn.name}` (id {loc.fnId}, `Src.{loc.modName}[{loc.localIdx}]`). -/"
    , s!"@[expose] def uf_{loc.fnId} : UFlat :="
    , body
    , ""
    , s!"theorem ok_{loc.fnId} : UTblOkAt kissatModule kissatSigs 0 {loc.fnId} " ++
        s!"(.leaf uf_{loc.fnId}) :="
    , s!"  utbl_leaf_of_src (localIdx := {loc.localIdx}) mem_of_{loc.modName} " ++
        "rfl rfl (by t_kernel_rfl)" ]

/-- Partition leaf blocks greedily so each `UTblLeaf*.lean` stays within `maxBytes` bytes and
`maxLines` lines (preserving deterministic id order). -/
private def partitionLeaves (maxBytes maxLines : Nat) (items : List String) :
    List (List String) :=
  let rec go (rem : List String) (cur : List String) (curBytes curLines : Nat)
      (acc : List (List String)) : List (List String) :=
    match rem with
    | [] =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
    | item :: rest =>
      let iBytes := item.utf8ByteSize + 2
      let iLines := (item.splitOn "\n").length + 1
      if !cur.isEmpty && (curBytes + iBytes > maxBytes || curLines + iLines > maxLines) then
        go rest [item] iBytes iLines (cur.reverse :: acc)
      else
        go rest (item :: cur) (curBytes + iBytes) (curLines + iLines) acc
  go items [] 0 0 []

private def renderLeafFile (partIdx : Nat) (entries : List String) : String :=
  let header : List String :=
    [ licenseHeader
    , "module"
    , ""
    , "public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs"
    , "import LeanQbe.T.FlatLemmas"
    , ""
    , "/-!"
    , s!"# Kissat `UTbl` Leaf Certification Partition {partIdx} (`NvCdcl.UTblLeaf{partIdx}`)"
    , ""
    , s!"Certifies {entries.length} pre-compiled `UFlat` leaves via " ++
        "`utbl_leaf_of_src` + `t_kernel_rfl`"
    , "(`0` `Kissat.Proof.*` imports, `<= std3`)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "namespace LeanQbe.T.Examples.Kissat.NvCdcl"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit"
    , "open LeanQbe.T.Examples.Kissat.Src.Full"
    , ""
    , "public section"
    , "" ]
  let body := String.intercalate "\n\n" entries
  let footer : List String :=
    [ ""
    , "end"
    , ""
    , "end LeanQbe.T.Examples.Kissat.NvCdcl" ]
  String.intercalate "\n" header ++ "\n" ++ body ++ "\n" ++ String.intercalate "\n" footer ++ "\n"

private def renderUTblFile (numLeafParts numUsed tblD : Nat) (utbl : UTbl) : String :=
  let leafImps := (List.range numLeafParts).map fun i =>
    s!"public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf{i + 1}"
  let utblBody := wrapExpr "  " 99 (renderUTblRef "uf_" tblD 0 utbl)
  let okBody := wrapExpr "  " 99 (renderUTblOkAtProof "ok_" tblD 0 utbl)
  let lines : List String :=
    [ licenseHeader
    , "module"
    , ""
    , "public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs" ] ++ leafImps ++
    [ ""
    , "/-!"
    , s!"# Certified {numUsed}-Fn 8-Way `UTbl` for `Src.Full.kissatModule` (`NvCdcl.UTbl`)"
    , ""
    , s!"Assembles `cdclUTbl` from the {numLeafParts} leaf certification partitions and proves"
    , s!"`cdclUTbl_compiles : UTblCompiles kissatModule {tblD} kissatSigs cdclUTbl` " ++
        "(`<= std3`, `0` hyps)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "namespace LeanQbe.T.Examples.Kissat.NvCdcl"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit"
    , "open LeanQbe.T.Examples.Kissat.Src.Full"
    , ""
    , "public section"
    , ""
    , s!"/-- Depth-{tblD} 8-way `UTbl` covering all {numUsed} Kissat functions " ++
        "executed by the `3v8c` CDCL run. -/"
    , "@[expose] def cdclUTbl : UTbl :="
    , utblBody
    , ""
    , s!"/-- Structural `UTblOkAt` proof assembling all {numUsed} certified leaves. -/"
    , s!"theorem cdclUTbl_okAt : UTblOkAt kissatModule kissatSigs {tblD} 0 cdclUTbl :="
    , okBody
    , ""
    , "/-- Zero-hypothesis `UTblCompiles` certificate for `cdclUTbl`. -/"
    , s!"theorem cdclUTbl_compiles : UTblCompiles kissatModule {tblD} kissatSigs cdclUTbl :="
    , "  utblCompiles_of_okAt cdclUTbl_okAt"
    , ""
    , "end"
    , ""
    , "end LeanQbe.T.Examples.Kissat.NvCdcl" ]
  String.intercalate "\n" lines ++ "\n"

private structure SlabRef where
  expr : String
  impMod : Option String
  slab : WSlab

private def findMatchingSlab (known : List SlabRef) (target : WSlab) : Option SlabRef :=
  known.find? fun r => r.slab.beq target

private def addUniqueStr (xs : List String) (x : String) : List String :=
  if xs.contains x then xs else xs ++ [x]

private def renderKissatShardFile (tblD : Nat) (sigs : List SigEntry)
    (known : List SlabRef) (sp : ShardPlan) : String × List SlabRef :=
  let (inExpr, inImps) :=
    match findMatchingSlab known sp.memIn with
    | some ref =>
      let imps := match ref.impMod with
        | some m => [m]
        | none => []
      (ref.expr, imps)
    | none =>
      (wrapExpr "  " 99 (renderWSlab sp.memIn), [])
  let (outExpr, outImp?) :=
    if sp.memOut.beq sp.memIn then
      (s!"shard{sp.id}In", none)
    else
      match findMatchingSlab known sp.memOut with
      | some ref => (ref.expr, ref.impMod)
      | none =>
        (wrapExpr "  " 99 (renderDeltaWSlab s!"shard{sp.id}In" sp.memIn sp.memOut), none)
  let impsWithDeps := sp.deps.foldl (fun acc d =>
    addUniqueStr acc s!"LeanQbe.T.Examples.Kissat.NvCdcl.Shard{d}") inImps
  let depImps := match outImp? with
    | some m => addUniqueStr impsWithDeps m
    | none => impsWithDeps
  let impLines :=
    ("public import LeanQbe.T.Examples.Kissat.NvCdcl.UTbl" ::
      depImps.map (fun m => s!"public import {m}")) ++
    ["import LeanQbe.T.FlatLemmas"]
  let depCache := "[" ++ String.intercalate ", " (sp.deps.map fun d => s!"shard{d}Memo") ++ "]"
  let sig := sigs[sp.fnId]?.getD (sp.fnName, [], [])
  let asStr := renderTyList sig.2.1
  let rsStr := renderTyList sig.2.2
  let runProof : List String :=
    if sp.deps.isEmpty then
      [ s!"  USlabRun.of_interpUMemo cdclUTbl_compiles (cache := []) (fnId := {sp.fnId})"
      , s!"    (fun _ h => by cases h) rfl rfl shard{sp.id}_eval" ]
    else
      let pats := String.intercalate " | " (sp.deps.map fun _ => "rfl")
      let tactics := sp.deps.map fun d => s!"  · cases hsig; exact shard{d}_run"
      [ "by"
      , "  refine USlabRun.of_interpUMemo cdclUTbl_compiles"
      , s!"    (cache := {depCache}) (fnId := {sp.fnId})"
      , s!"    ?_ rfl rfl shard{sp.id}_eval"
      , "  intro e he f as bs hsig"
      , "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he"
      , s!"  rcases he with {pats}" ] ++ tactics
  let lines : List String :=
    [ licenseHeader
    , "module"
    , "" ] ++ impLines ++
    [ ""
    , "/-!"
    , s!"# `3v8c` CDCL Checkpointed Shard {sp.id}: `{sp.fnName}` (`{sp.steps}` IR steps)"
    , ""
    , s!"Kernel-checked `USlabRun` shard (fuel `{sp.fuel}`, deps `{renderNatList sp.deps}`, " ++
        "`<= std3`, `0` `Proof.*`)."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "namespace LeanQbe.T.Examples.Kissat.NvCdcl"
    , ""
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit"
    , "open LeanQbe.T.Examples.Kissat.Src.Full"
    , ""
    , "public section"
    , ""
    , s!"@[expose] def shard{sp.id}Args : List Nat :="
    , s!"  {renderNatList sp.args}"
    , ""
    , s!"@[expose] def shard{sp.id}Rets : List Nat := {renderNatList sp.rets}"
    , ""
    , s!"@[expose] def shard{sp.id}In : WSlab :="
    , inExpr
    , ""
    , s!"@[expose] def shard{sp.id}Out : WSlab :="
    , outExpr
    , ""
    , s!"@[expose] def shard{sp.id}Memo : UCallMemo :="
    , s!"  \{ fnId := {sp.fnId}, args := shard{sp.id}Args, memIn := shard{sp.id}In,"
    , s!"    rets := shard{sp.id}Rets, memOut := shard{sp.id}Out }"
    , ""
    , s!"private theorem shard{sp.id}_eval :"
    , s!"    interpUMemo {tblD} cdclUTbl {depCache} {sp.fuel} []"
    , s!"      (pushListRev shard{sp.id}Args []) uf_{sp.fnId} shard{sp.id}In ="
    , s!"      some (shard{sp.id}Rets, shard{sp.id}Out) := by"
    , "  t_kernel_rfl"
    , ""
    , s!"/-- Certified `USlabRun` witness for `{sp.fnName}` " ++
        s!"(shard {sp.id}, `{sp.steps}` IR steps). -/"
    , s!"theorem shard{sp.id}_run :"
    , s!"    USlabRun kissatModule \"{sp.fnName}\" {asStr} {rsStr}"
    , s!"      shard{sp.id}Args shard{sp.id}In shard{sp.id}Rets shard{sp.id}Out :=" ] ++
    runProof ++
    [ ""
    , "end"
    , ""
    , "end LeanQbe.T.Examples.Kissat.NvCdcl" ]
  let thisMod := some s!"LeanQbe.T.Examples.Kissat.NvCdcl.Shard{sp.id}"
  let known' := known ++
    [ { expr := s!"shard{sp.id}In", impMod := thisMod, slab := sp.memIn }
    , { expr := s!"shard{sp.id}Out", impMod := thisMod, slab := sp.memOut } ]
  (String.intercalate "\n" lines ++ "\n", known')

private structure CdclCounters where
  conflicts : Nat
  drState : Nat
  decisions : Nat
  learnedLits : Nat
  searchTicks : Nat
  probings : Nat
  inconsistent : Nat
  preprocInconsistent : Nat

private def renderFullNvCdclFile (tblD numUsed numShards totalSteps maxShardSteps : Nat)
    (solveLoc : FnLoc) (lastShardId preprocShardId : Nat) (needPreprocImp : Bool)
    (rootFuel : Nat) (c : CdclCounters) : String :=
  let preprocImp :=
    if needPreprocImp then
      [s!"public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard{preprocShardId}"]
    else []
  let drHex := toHex64 c.drState
  let lines : List String :=
    [ licenseHeader
    , "module"
    , ""
    , "public import LeanQbe.T.Examples.Kissat.NvCdcl.Input"
    , s!"public import LeanQbe.T.Examples.Kissat.NvCdcl.Shard{lastShardId}" ] ++ preprocImp ++
    [ "import LeanQbe.T.FlatLemmas"
    , ""
    , "/-!"
    , "# Sharded Kernel-Verified `3v8c` Genuine-CDCL Non-Vacuity Witness (`NvCdcl.FullNvCdcl`)"
    , ""
    , s!"Composes {numShards} checkpointed `NvKit.Shard` shards (`{totalSteps}` IR steps total,"
    , s!"`<= {maxShardSteps}` steps/shard, `<= 4 GiB` RSS) with the " ++
        s!"zero-hypothesis {numUsed}-function"
    , "`cdclUTbl_compiles` certificate to establish a closed, arch-free, `<= std3` CDCL"
    , "non-vacuity witness for `Src.Full.kissatModule` on `3v8c` (`p cnf 3 8`, `86 B`, `6,144 B`"
    , "workspace, `0` `Kissat.Proof.*` imports):"
    , ""
    , "- **`fullNvCdcl_run`**: `USlabRun kissatModule \"kissat_solve_bytes\" ...` returning `20`."
    , s!"- **Preprocess non-refutation**: `shard{preprocShardId}_run` " ++
        "(`kissat_preprocess` returns `1`,"
    , s!"  with `inconsistent = {c.preprocInconsistent}` at `hdr + 1024`)."
    , "- **Genuine CDCL counters on `Mem 64` (`cdcl_counters_of_rel`)**:"
    , s!"  `conflicts = {c.conflicts} ≥ 1` (`hdr + 336`), `decisions = {c.decisions} ≥ 1`"
    , s!"  (`workBase + 8`, low 56 bits of `M6W_DR_STATE`), `learned_lits = {c.learnedLits} ≥ 1`"
    , s!"  (`hdr + 344`), `search_ticks = {c.searchTicks}` (`hdr + 600`),"
    , s!"  `probings = {c.probings}` (`hdr + 984`), and " ++
        s!"`inconsistent = {c.inconsistent}` (`hdr + 1024`)."
    , "- **`cdcl_solve_bytes_nv`**: `USlabRun.wp_pin` pinning every `Func.wp` postcondition"
    , "  under any `ModuleOk Γ kissatModule`."
    , "- **`cdcl_uSlabRunEnv_witness` & `cdcl_uSlabRunEnv_wp`**: `uSlabRunEnv` +"
    , "  `uSlabRunEnv_wp_of_mem` witnesses ready for dual-arch x86-64 / AArch64 lifting."
    , "-/"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "namespace LeanQbe.T.Examples.Kissat.NvCdcl"
    , ""
    , "open Std Std.Sat Std.ExtHashMap"
    , "open LeanQbe.T"
    , "open LeanQbe.T.NvKit"
    , "open LeanQbe.T.Examples.Kissat"
    , "open LeanQbe.T.Examples.Kissat.Ref"
    , "open LeanQbe.T.Examples.Kissat.Src.Full"
    , "open LeanQbe.T.Examples.Kissat.Spec"
    , ""
    , "public section"
    , ""
    , "/-- Typed `kissat_solve_bytes` entry arguments for `3v8c` (`6,144 B` workspace," ++
        " `fuel = 1024`). -/"
    , "@[expose] def cdclArgs : Tup Val [i64, i64, i64, i64, i64] :="
    , "  (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length, cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen,"
    , "    1024#64, ())"
    , ""
    , "/-- Untyped `Nat` arguments matching `cdclArgs` (`TupValRep`). -/"
    , "@[expose] def cdclUArgs : List Nat :="
    , "  [nvM6CnfPtr.toNat, cdclBytes.length, cdclWorkPtr.toNat, m6NvWorkLen, 1024]"
    , ""
    , s!"/-- Final post-state `WSlab` of `kissat_solve_bytes` on `3v8c` " ++
        s!"(identical to `shard{lastShardId}Out`). -/"
    , s!"@[expose] def cdclOutSlab : WSlab := shard{lastShardId}Out"
    , ""
    , s!"private theorem shard{lastShardId + 1}_eval :"
    , s!"    interpUMemo {tblD} cdclUTbl [shard{lastShardId}Memo] {rootFuel} [] " ++
        "(pushListRev cdclUArgs [])"
    , s!"      uf_{solveLoc.fnId} cdclInitSlab = some ([20], cdclOutSlab) := by"
    , "  t_kernel_rfl"
    , ""
    , "/-- Top-level checkpointed `USlabRun` certificate for `kissat_solve_bytes` on `3v8c`,"
    , s!"`{totalSteps}` IR steps across {numShards} checkpointed shards + 1-step entry wrapper). -/"
    , "theorem fullNvCdcl_run :"
    , "    USlabRun kissatModule \"kissat_solve_bytes\" [i64, i64, i64, i64, i64] [i64]"
    , "      cdclUArgs cdclInitSlab [20] cdclOutSlab := by"
    , s!"  refine USlabRun.of_interpUMemo cdclUTbl_compiles (cache := [shard{lastShardId}Memo])"
    , s!"    (fnId := {solveLoc.fnId}) ?_ rfl rfl shard{lastShardId + 1}_eval"
    , "  intro e he f as bs hsig"
    , "  simp only [List.mem_cons, List.not_mem_nil, or_false] at he"
    , "  subst he"
    , "  cases hsig"
    , s!"  exact shard{lastShardId}_run"
    , ""
    , "private theorem cdcl_out_base : cdclOutSlab.base = nvM6CnfPtr.toNat := by t_kernel_rfl"
    , "private theorem cdcl_out_len : cdclOutSlab.len = 6230 := by t_kernel_rfl"
    , ""
    , "private theorem cdcl_out_bytes :"
    , "    cdclOutSlab.loadBytes nvM6CnfPtr 86 = some cdclBytes := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_conflicts :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 336#64).toNat = some {c.conflicts} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_dr_state :"
    , s!"    cdclOutSlab.load 8 (cdclWorkBase + 8#64).toNat = some {drHex} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_learned_lits :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 344#64).toNat = some {c.learnedLits} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_search_ticks :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 600#64).toNat = some {c.searchTicks} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_probings :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 984#64).toNat = some {c.probings} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_load_inconsistent :"
    , s!"    cdclOutSlab.load 8 (cdclHdrPtr + 1024#64).toNat = some {c.inconsistent} := by"
    , "  t_kernel_rfl"
    , ""
    , "private theorem cdcl_preproc_load_inconsistent :"
    , s!"    shard{preprocShardId}Out.load 8 (cdclHdrPtr + 1024#64).toNat = " ++
        s!"some {c.preprocInconsistent} := by"
    , "  t_kernel_rfl"
    , ""
    , s!"/-- Preprocessing (`kissat_preprocess`, `shard{preprocShardId}_run`) finishes" ++
        " with `rc = 1`"
    , s!"and `inconsistent = {c.preprocInconsistent}`, confirming `3v8c` is NOT refuted by" ++
        " preprocessing. -/"
    , s!"theorem cdcl_preprocess_not_inconsistent \{m_pp : Mem 64} " ++
        s!"(hm : shard{preprocShardId}Out.Rel m_pp) :"
    , s!"    loadVal m_pp i64 (cdclHdrPtr + 1024#64) = some {c.preprocInconsistent}#64 :="
    , "  WSlab.loadVal_of_load hm rfl cdcl_preproc_load_inconsistent"
    , ""
    , "/-- Extract all concrete Kissat CDCL header counters from any `Mem 64` matching" ++
        " `cdclOutSlab`:"
    , s!"`conflicts = {c.conflicts}`, `decisions = {c.decisions}`, " ++
        s!"`learned_lits = {c.learnedLits}`,"
    , s!"`search_ticks = {c.searchTicks}`, `probings = {c.probings}`, " ++
        s!"`inconsistent = {c.inconsistent}`. -/"
    , "theorem cdcl_counters_of_rel {m' : Mem 64} (hm' : cdclOutSlab.Rel m') :"
    , s!"    loadVal m' i64 (cdclHdrPtr + 336#64) = some {c.conflicts}#64 ∧"
    , "    (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧"
    , s!"      (dr &&& 0x00FFFFFFFFFFFFFF#64) = {c.decisions}#64) ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 344#64) = some {c.learnedLits}#64 ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 600#64) = some {c.searchTicks}#64 ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 984#64) = some {c.probings}#64 ∧"
    , s!"    loadVal m' i64 (cdclHdrPtr + 1024#64) = some {c.inconsistent}#64 :="
    , "  ⟨WSlab.loadVal_of_load hm' rfl cdcl_load_conflicts,"
    , s!"   ⟨{drHex}#64, WSlab.loadVal_of_load hm' rfl cdcl_load_dr_state, by decide⟩,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_learned_lits,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_search_ticks,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_probings,"
    , "   WSlab.loadVal_of_load hm' rfl cdcl_load_inconsistent⟩"
    , ""
    , "private theorem cdclArgs_rep : TupValRep cdclArgs cdclUArgs :="
    , "  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩"
    , ""
    , "private theorem cdclRets_rep : TupValRep (ts := [i64]) (20#64, ()) [20] :="
    , "  ⟨rfl, rfl⟩"
    , ""
    , "/-- Canonical `Fn` entry for `\"kissat_solve_bytes\"` in `Src.Full.kissatModule`. -/"
    , "@[expose] def cdclSolveBytesFn : Fn :="
    , "  ⟨\"kissat_solve_bytes\", [i64, i64, i64, i64, i64], [i64]," ++
        " Src.Search.kissat_solve_bytes_body⟩"
    , ""
    , "theorem cdclSolveBytesFn_mem : cdclSolveBytesFn ∈ kissatModule.fns :="
    , s!"  mem_of_{solveLoc.modName} cdclSolveBytesFn"
    , s!"    (List.mem_of_getElem? " ++
        s!"(rfl : Src.{solveLoc.modName}.fns[{solveLoc.localIdx}]? = some cdclSolveBytesFn))"
    , ""
    , "/-- Core IR `Func.wp` pin for `kissat_solve_bytes` on `3v8c`: any valid `Func.wp` post"
    , "under `Env.ofModule kissatModule Γ` MUST hold at `(20#64, m')` with `cdclCnf.Unsat`,"
    , "preserved `(bytes ⋆ region)` memory, and genuine CDCL counters" ++
        s!" (`conflicts = {c.conflicts}`,"
    , s!"`decisions = {c.decisions}`, `learned_lits = {c.learnedLits}`, " ++
        s!"`inconsistent = {c.inconsistent}`). -/"
    , "theorem cdcl_solve_bytes_nv {Γ : Env} (hM : ModuleOk Γ kissatModule) :"
    , "    ∀ (Q : Post [i64]),"
    , "      Func.wp (Env.ofModule kissatModule Γ) Src.Search.kissat_solve_bytes_body"
    , "        cdclArgs cdclMem Q (fun _ _ _ _ => False) →"
    , "      ∃ m' : Mem 64,"
    , "        Q (20#64, ()) m' ∧"
    , "        cdclCnf.Unsat ∧"
    , "        (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 336#64) = some {c.conflicts}#64 ∧"
    , "        (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧"
    , s!"          (dr &&& 0x00FFFFFFFFFFFFFF#64) = {c.decisions}#64) ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 344#64) = some {c.learnedLits}#64 ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 1024#64) = some {c.inconsistent}#64 := by"
    , "  intro Q hwp"
    , "  have hnd : (kissatModule.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1"
    , "  obtain ⟨vrets, m', hvr, hm', hQ⟩ :="
    , "    USlabRun.wp_pin hM hnd cdclSolveBytesFn_mem fullNvCdcl_run cdclArgs_rep" ++
        " cdclInitSlab_rel hwp"
    , "  have hreq : vrets = (20#64, ()) := TupValRep.inj hvr cdclRets_rep"
    , "  subst hreq"
    , "  have ⟨hc, hd, hl, _, _, hi⟩ := cdcl_counters_of_rel hm'"
    , "  exact ⟨m', hQ, cdclCnf_unsat,"
    , "    cdcl_mem_sep_of_wslab hm' cdcl_out_base cdcl_out_len cdcl_out_bytes,"
    , "    hc, hd, hl, hi⟩"
    , ""
    , "/-- `uSlabRunEnv` witness for `kissat_solve_bytes` on `3v8c` ready for dual-arch x64/Arm64"
    , "`fullCert.host` machine lifts via `ModuleOk.or_uSlabRunEnv`. -/"
    , "theorem cdcl_uSlabRunEnv_witness :"
    , "    uSlabRunEnv kissatModule \"kissat_solve_bytes\" [i64, i64, i64, i64, i64] [i64]"
    , "      cdclArgs cdclMem"
    , "      (fun rets m' =>"
    , "        rets = (20#64, ()) ∧"
    , "        cdclCnf.Unsat ∧"
    , "        (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 336#64) = some {c.conflicts}#64 ∧"
    , "        (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧"
    , s!"          (dr &&& 0x00FFFFFFFFFFFFFF#64) = {c.decisions}#64) ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 344#64) = some {c.learnedLits}#64 ∧"
    , s!"        loadVal m' i64 (cdclHdrPtr + 1024#64) = some {c.inconsistent}#64)"
    , "      (fun _ _ _ _ => False) :="
    , "  uSlabRunEnv_of_run_q cdclArgs_rep cdclRets_rep cdclInitSlab_rel fullNvCdcl_run _"
    , "    (fun _ hm' =>"
    , "      let ⟨hc, hd, hl, _, _, hi⟩ := cdcl_counters_of_rel hm'"
    , "      ⟨rfl, cdclCnf_unsat,"
    , "       cdcl_mem_sep_of_wslab hm' cdcl_out_base cdcl_out_len cdcl_out_bytes,"
    , "       hc, hd, hl, hi⟩)"
    , "    (fun _ _ _ _ => False)"
    , ""
    , "/-- Direct `uSlabRunEnv_wp_of_mem` completeness instantiation for `kissatModule`. -/"
    , "theorem cdcl_uSlabRunEnv_wp {Γ : Env} (hnd : (kissatModule.fns.map Fn.name).Nodup)"
    , "    (hΓ : ∀ f as bs xs m P E,"
    , "      uSlabRunEnv kissatModule f as bs xs m P E → Γ f as bs xs m P E) :"
    , "    ∀ fn ∈ kissatModule.fns, ∀ xs m Q X,"
    , "      uSlabRunEnv kissatModule fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :="
    , "  uSlabRunEnv_wp_of_mem hnd hΓ"
    , ""
    , "end"
    , ""
    , "end LeanQbe.T.Examples.Kissat.NvCdcl" ]
  String.intercalate "\n" lines ++ "\n"

private def loadU64Req (slab : WSlab) (addr : BitVec 64) (label : String) : IO Nat := do
  match slab.load 8 addr.toNat with
  | some v => return v
  | none => throw (IO.userError s!"failed to load {label} at {addr}")

private def writeOrCheck (checkOnly : Bool) (outDir : System.FilePath)
    (files : List (String × String)) : IO Unit := do
  if !checkOnly then
    IO.FS.createDirAll outDir
  let mut mismatches : List String := []
  for (name, content) in files do
    let path := outDir / name
    if checkOnly then
      if !(← path.pathExists) then
        mismatches := mismatches ++ [s!"missing: {path}"]
      else
        let existing ← IO.FS.readFile path
        if existing != content then
          mismatches := mismatches ++ [s!"differs: {path}"]
    else
      IO.FS.writeFile path content
  if checkOnly && !mismatches.isEmpty then
    let detail := String.intercalate "\n  " mismatches
    throw (IO.userError s!"--check failed ({mismatches.length} file(s)):\n  {detail}")

private def cleanupStale (outDir : System.FilePath) (pfx : String) (keepCount : Nat) : IO Unit := do
  if !(← outDir.pathExists) then return
  for entry in ← outDir.readDir do
    let name := entry.fileName
    if name.startsWith pfx && name.endsWith ".lean" then
      let mid := ((name.drop pfx.length).dropEnd 5).toString
      match mid.toNat? with
      | some idx =>
        if idx > keepCount then
          IO.FS.removeFile entry.path
          IO.println s!"  removed stale {entry.path}"
      | none => pure ()

def main (args : List String) : IO Unit := do
  let opts ←
    match parseOpts args {} with
    | .error msg => throw (IO.userError s!"{msg}\n{usageText}")
    | .ok none => IO.println usageText; return
    | .ok (some o) => pure o
  let locs := buildFnLocs kissatSrcModules
  let expectedNames := kissatModule.fns.map Fn.name
  let tableNames := (locs.toList).map (fun l => l.fn.name)
  if tableNames != expectedNames then
    throw (IO.userError
      "kissatSrcModules does not match Src.Full.kissatModule.fns; update kissatSrcModules")
  let some solveLoc := findFnIdByName locs "kissat_solve_bytes"
    | throw (IO.userError "kissat_solve_bytes not found in kissatModule")
  let cu ←
    match compileModuleU kissatModule with
    | .ok c => pure c
    | .error err => throw (IO.userError s!"compileModuleU failed: {err}")
  let entryArgs : List Nat :=
    [nvM6CnfPtr.toNat, cdclBytes.length, cdclWorkPtr.toNat, m6NvWorkLen, 1024]
  let some prof := profileCall cu.tblD cu.utbl opts.maxFuel solveLoc.fnId entryArgs cdclInitSlab
    | throw (IO.userError s!"profileCall failed (maxFuel={opts.maxFuel})")
  if prof.rets != [20] then
    throw (IO.userError s!"unexpected return from kissat_solve_bytes: {prof.rets}")
  let usedIds := collectUsedFns prof
  let sub := subsetUTbl cu usedIds
  let allPlans := planShards cu.sigs opts.budget prof
  let shardPlans :=
    match allPlans.reverse with
    | root :: revRest =>
      if root.fnId == solveLoc.fnId && root.deps.length == 1 then revRest.reverse else allPlans
    | [] => []
  let some lastSp := shardPlans.getLast?
    | throw (IO.userError "planShards produced 0 shards")
  let some preprocSp := shardPlans.find? fun sp => sp.fnName == "kissat_preprocess"
    | throw (IO.userError "no kissat_preprocess shard found in plan")
  let conflicts ← loadU64Req lastSp.memOut (cdclHdrPtr + 336#64) "conflicts"
  let drState ← loadU64Req lastSp.memOut (cdclWorkBase + 8#64) "dr_state"
  let learnedLits ← loadU64Req lastSp.memOut (cdclHdrPtr + 344#64) "learned_lits"
  let searchTicks ← loadU64Req lastSp.memOut (cdclHdrPtr + 600#64) "search_ticks"
  let probings ← loadU64Req lastSp.memOut (cdclHdrPtr + 984#64) "probings"
  let inconsistent ← loadU64Req lastSp.memOut (cdclHdrPtr + 1024#64) "inconsistent"
  let preprocInc ← loadU64Req preprocSp.memOut (cdclHdrPtr + 1024#64) "preproc.inconsistent"
  let decisions := drState % (2 ^ 56)
  let counters : CdclCounters :=
    { conflicts := conflicts, drState := drState, decisions := decisions
    , learnedLits := learnedLits, searchTicks := searchTicks, probings := probings
    , inconsistent := inconsistent, preprocInconsistent := preprocInc }
  -- Build leaf files.
  let entryMap : Std.HashMap Nat UFlat :=
    sub.entries.foldl (fun m (id, uf) => m.insert id uf) {}
  let leafBlocks := usedIds.filterMap fun fnId =>
    match locs[fnId]?, entryMap[fnId]? with
    | some loc, some uf => some (renderLeafEntry loc uf)
    | _, _ => none
  let leafParts := partitionLeaves opts.maxLeafBytes 1120 leafBlocks
  let mut outFiles : List (String × String) := []
  outFiles := outFiles ++ [("Sigs.lean", renderSigsFile cu.sigs kissatSrcModules)]
  let mut partIdx := 1
  for part in leafParts do
    outFiles := outFiles ++ [(s!"UTblLeaf{partIdx}.lean", renderLeafFile partIdx part)]
    partIdx := partIdx + 1
  outFiles := outFiles ++
    [("UTbl.lean", renderUTblFile leafParts.length usedIds.length sub.tblD sub.utbl)]
  let mut known : List SlabRef :=
    [{ expr := "cdclInitSlab"
     , impMod := some "LeanQbe.T.Examples.Kissat.NvCdcl.Input"
     , slab := cdclInitSlab }]
  let mut maxSteps := 0
  for sp in shardPlans do
    if sp.steps > maxSteps then maxSteps := sp.steps
    let (src, known') := renderKissatShardFile sub.tblD cu.sigs known sp
    outFiles := outFiles ++ [(s!"Shard{sp.id}.lean", src)]
    known := known'
  let rootFuel :=
    let lastMemo : UCallMemo :=
      { fnId := lastSp.fnId, args := lastSp.args, memIn := lastSp.memIn
      , rets := lastSp.rets, memOut := lastSp.memOut }
    let ufRoot := (UTbl.get sub.tblD sub.utbl solveLoc.fnId).getD .hlt
    match interpUMemo sub.tblD sub.utbl [lastMemo] 1 [] (pushListRev entryArgs [])
            ufRoot cdclInitSlab with
    | some _ => 1
    | none => prof.fuelUsed + 1
  let needPreprocImp := !lastSp.deps.contains preprocSp.id && preprocSp.id != lastSp.id
  let fullSrc := renderFullNvCdclFile sub.tblD usedIds.length shardPlans.length
    prof.totalSteps maxSteps solveLoc lastSp.id preprocSp.id needPreprocImp rootFuel counters
  outFiles := outFiles ++ [("FullNvCdcl.lean", fullSrc)]
  let outDir : System.FilePath := opts.outDir
  writeOrCheck opts.checkOnly outDir outFiles
  if !opts.checkOnly then
    cleanupStale outDir "UTblLeaf" leafParts.length
    cleanupStale outDir "Shard" shardPlans.length
  let mode := if opts.checkOnly then "CHECK OK" else "GENERATED"
  IO.println s!"[{mode}] {outFiles.length} files in {opts.outDir} \
    (fns={cu.sigs.length}, used={usedIds.length}, leafParts={leafParts.length}, \
    shards={shardPlans.length}, steps={prof.totalSteps}, maxShardSteps={maxSteps}, \
    conflicts={conflicts}, decisions={decisions}, learned_lits={learnedLits})"
