module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public meta import Lean
public meta import LeanQbe.T.Arm64.AsmV2.ImageCheck
public meta import LeanQbe.T.AsmV2.ImageCheckElabCore

/-!
# `arm64_image_check` & Sharded Image Elaborators (`LeanQbe.T.Arm64.AsmV2.ImageCheckElab`)

`arm64_image_check name := dirs exports ["f", "g"]` turns a closed AArch64 directive list
`dirs : Program` into a checked code image (`name : ImageLit`, `name.checked`, `name.core`,
`name.loaded`, `name.hosts`), with optional `unique h` skipping the label-uniqueness scan.

Also provides composable sharded elaboration commands (`arm64_meta_shard`, `arm64_img_meta`,
`arm64_encode_shard`, `arm64_img_lit`, `arm64_walk_shard`, `arm64_chain_image`) backed by
`LeanQbe.T.AsmV2.ImageCheckElabCore`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AsmV2.ImageCheck

meta section

open Lean Meta Elab Command
open Kraken.AArch64
open LeanQbe.T.AsmV2.ImageCheckElabCore

private def quoteLit (d : ImageLit) : Lean.Expr :=
  mkAppN (mkConst ``ImageLit.mk) #[mkNatLit d.textNat, mkNatLit d.textLen, mkNatLit d.codeEnd,
    mkNatLit d.numLabels, mkNatLit d.keyBits, mkNatLit d.lblKeys, mkNatLit d.lblOffs,
    mkNatLit d.hints, toExpr d.pool, toExpr d.entries]

/-- Extract and WHNF-normalize directive heads of `dirsE` (batching non-ctors in parallel). -/
private def normalizeDirHeads (cmd : String) (dirsE : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let rawHeads ← exprListOf cmd "directive list" dirsE
  let mut heads : Array Lean.Expr := Array.mkEmpty rawHeads.size
  let mut needIdx : Array Nat := #[]
  let mut needEs : Array Lean.Expr := #[]
  for i in [0:rawHeads.size] do
    let h0 := rawHeads[i]!.consumeMData
    heads := heads.push h0
    unless h0.isAppOfArity ``Kraken.Directive.label 3 ||
        h0.isAppOfArity ``Kraken.Directive.instr 3 do
      needIdx := needIdx.push i
      needEs := needEs.push h0
  if !needEs.isEmpty then
    let reduced ← parKwhnfBatch cmd needEs
    for k in [0:needIdx.size] do
      heads := heads.set! needIdx[k]! reduced[k]!
  return heads

/-- Pass 1 scan on one directive list `dirsE`, returning both metadata and normalized heads. -/
private def scanDirsMetaWithHeads (dirsE : Lean.Expr) :
    MetaM (Arm64ChunkMeta × Array Lean.Expr) := do
  let heads ← normalizeDirHeads "arm64_image_check" dirsE
  let mut nonLblIdx : Array Nat := #[]
  let mut tagReqs : Array Lean.Expr := #[]
  for i in [0:heads.size] do
    let h := heads[i]!
    unless h.isAppOfArity ``Kraken.Directive.label 3 do
      nonLblIdx := nonLblIdx.push i
      tagReqs := tagReqs.push (mkApp (mkConst ``dirTag) h)
  let tagRes ← parKwhnfBatch "arm64_image_check" tagReqs
  let mut tags : Array Nat := Array.replicate heads.size 0
  let mut poolIdx : Array Nat := #[]
  let mut poolReqs : Array Lean.Expr := #[]
  let mut refIdx : Array Nat := #[]
  let mut refReqs : Array Lean.Expr := #[]
  for k in [0:nonLblIdx.size] do
    let i := nonLblIdx[k]!
    let h := heads[i]!
    let tag ← natOf "arm64_image_check" "dirTag" tagRes[k]!
    tags := tags.set! i tag
    if tag == 1 || tag == 2 then
      poolIdx := poolIdx.push i
      poolReqs := poolReqs.push (mkApp (mkConst ``dirPool) h)
      if tag == 2 then
        refIdx := refIdx.push i
        refReqs := refReqs.push (mkApp (mkConst ``dirName) h)
    else if tag != 0 then
      throwError "arm64_image_check: unsupported data directive{indentExpr h}"
  let poolRes ← parKwhnfBatch "arm64_image_check" poolReqs
  let refRes ← parKwhnfBatch "arm64_image_check" refReqs
  let mut poolVals : Std.HashMap Nat Nat := {}
  for k in [0:poolIdx.size] do
    let pv ← natOf "arm64_image_check" "dirPool" poolRes[k]!
    if pv != 0 then poolVals := poolVals.insert poolIdx[k]! pv
  let mut refNames : Std.HashMap Nat String := {}
  for k in [0:refIdx.size] do
    let nm ← strOfExpr "arm64_image_check" "target label" refRes[k]!
    refNames := refNames.insert refIdx[k]! nm
  let mut pc := 0
  let mut labels : Array (String × Nat) := #[]
  let mut refs : Array (Nat × String) := #[]
  let mut pool : Array UInt64 := #[]
  for i in [0:heads.size] do
    let h := heads[i]!
    let tag := tags[i]!
    if tag == 0 then
      let lbl ← if h.isAppOfArity ``Kraken.Directive.label 3 then
        strOfExpr "arm64_image_check" "label name" (h.getArg! 2)
      else
        strOfExpr "arm64_image_check" "label name" (mkApp (mkConst ``dirName) h)
      labels := labels.push (lbl, pc)
    else
      if tag == 2 then
        refs := refs.push (pc, refNames[i]!)
      if let some pv := poolVals[i]? then
        let u := UInt64.ofNat (pv - 1)
        unless pool.contains u do pool := pool.push u
      pc := pc + 4
  return ({ codeBytes := pc, labels := labels.toList, refs := refs.toList, pool := pool.toList },
    heads)

/-- Pass 1 scan on one directive list `dirsE`. -/
private def scanDirsMeta (dirsE : Lean.Expr) : MetaM Arm64ChunkMeta :=
  (·.1) <$> scanDirsMetaWithHeads dirsE

/-- Merge chunk metadata arrays into an `ImageLit` header (`textNat := 0, textLen := 0`) and
per-chunk `(pc_i, m_i)` start coordinates. -/
private def packImageMeta (metas : Array Arm64ChunkMeta) (globals : Array String)
    (checkDup : Bool) : MetaM (ImageLit × Array (Nat × Nat)) := do
  let mut pc := 0
  let mut labels : Array (String × Nat) := #[]
  let mut ordOf : Std.HashMap String Nat := {}
  let mut refs : Array (Nat × String) := #[]
  let mut pool : Array UInt64 := #[]
  let mut starts : Array (Nat × Nat) := #[(0, 0)]
  for m in metas do
    Core.checkSystem "arm64_image_check"
    for (l, locPc) in m.labels do
      if ordOf.contains l then
        if checkDup then throwError "arm64_image_check: duplicate label '{l}'"
      else
        ordOf := ordOf.insert l labels.size
      labels := labels.push (l, pc + locPc)
    for (locPc, tgt) in m.refs do
      refs := refs.push (pc + locPc, tgt)
    for u in m.pool do
      unless pool.contains u do pool := pool.push u
    pc := pc + m.codeBytes
    starts := starts.push (pc, labels.size)
  let keys := labels.map fun p => labelKey p.1
  let keyBits := keys.foldl (fun a k => max a (k.log2 + 1)) 1
  let mut lblKeys := 0
  let mut lblOffs := 0
  let mut hints := 0
  for i in [0:labels.size] do
    lblKeys := lblKeys ||| (keys[i]! <<< (keyBits * i))
    lblOffs := lblOffs ||| (labels[i]!.2 <<< (64 * i))
  for (rpc, l) in refs do
    match ordOf.get? l with
    | some i => hints := hints ||| (i <<< (8 * rpc))
    | none => throwError "arm64_image_check: undefined label '{l}'"
  let (entries, _) ← resolveExportEntries "arm64_image_check" "exported entry" globals ordOf
    (fun i => labels[i]!.2) " is not a label"
  let d0 : ImageLit :=
    { textNat := 0, textLen := 0, codeEnd := pc, numLabels := labels.size, keyBits, lblKeys,
      lblOffs, hints, pool := pool.toList, entries := entries.toList }
  return (d0, starts)

private def finishImageLit (d0 : ImageLit) (codeNat : Nat) : ImageLit :=
  let poolStart := d0.poolStart
  let text := Id.run do
    let mut t := codeNat
    for i in [0:d0.pool.length] do
      t := t ||| (d0.pool[i]!.toNat <<< (8 * (poolStart + 8 * i)))
    return t
  let textLen := poolStart + 8 * d0.pool.length
  { d0 with textNat := text ||| (1 <<< (8 * textLen)), textLen }

/-- Encode pre-normalized directive `heads` in parallel 64-instruction `ImageLit.encodeCodeSlice`
batches and pack little-endian bytes. -/
private def encodeCodeSliceMetaFromHeads (cmd : String) (d0 : ImageLit) (heads : Array Lean.Expr)
    (pc0 : Nat) : MetaM Nat := do
  let d0E := quoteLit d0
  let dirTy := mkConst ``Directive
  let nilE := mkListNil dirTy
  let consC := mkListCons dirTy
  let mut chunks : Array (Nat × Nat × Lean.Expr) := #[]
  let mut pc := pc0
  let mut cur : Array Lean.Expr := Array.mkEmpty 64
  let mut totalBytes := 0
  for h in heads do
    if h.getAppFn.isConstOf ``Kraken.Directive.label then
      continue
    cur := cur.push h
    if cur.size == 64 then
      let chList := cur.foldr (fun x acc => consC x acc) nilE
      let req := mkApp5 (mkConst ``ImageLit.encodeCodeSlice)
        d0E chList (mkNatLit pc) (mkNatLit 0) (mkNatLit 0)
      let nBytes := 4 * cur.size
      chunks := chunks.push (nBytes, pc, req)
      pc := pc + nBytes
      totalBytes := totalBytes + nBytes
      cur := Array.mkEmpty 64
  if !cur.isEmpty then
    let chList := cur.foldr (fun x acc => consC x acc) nilE
    let req := mkApp5 (mkConst ``ImageLit.encodeCodeSlice)
      d0E chList (mkNatLit pc) (mkNatLit 0) (mkNatLit 0)
    let nBytes := 4 * cur.size
    chunks := chunks.push (nBytes, pc, req)
    totalBytes := totalBytes + nBytes
  let reqEs := chunks.map (·.2.2)
  let resEs ← parKwhnfBatch cmd reqEs
  let mut codeBytes := ByteArray.emptyWithCapacity totalBytes
  for k in [0:chunks.size] do
    let stepE := resEs[k]!
    unless stepE.isAppOfArity ``Option.some 2 do
      throwError "{cmd}: an instruction does not encode (unsupported operation or \
        out-of-range operand)"
    let chunkNat ← natOf cmd "instruction slice" (stepE.getArg! 1)
    let nBytes := chunks[k]!.1
    for i in [0:nBytes] do
      codeBytes := codeBytes.push (UInt8.ofNat ((chunkNat >>> (8 * i)) &&& 0xff))
  return littleEndianByteArray codeBytes

/-- Encode `dirsE` in bounded chunks via `ImageLit.encodeCodeSlice` with heartbeat checks
and `O(N log N)` little-endian byte packing (avoiding monolithic uncapped `Kernel.whnf`). -/
private def encodeCodeSliceMeta (cmd : String) (d0 : ImageLit) (dirsE : Lean.Expr)
    (pc0 : Nat) : MetaM Nat := do
  let heads ← normalizeDirHeads cmd dirsE
  encodeCodeSliceMetaFromHeads cmd d0 heads pc0

/-- Build the image literal of `dirsE` exporting `globals`. `checkDup` rejects duplicate labels
(required unless uniqueness is supplied separately). -/
private def buildLit (dirsE : Lean.Expr) (globals : Array String) (checkDup : Bool) :
    MetaM ImageLit := do
  let (m, heads) ← scanDirsMetaWithHeads dirsE
  let (d0, _) ← packImageMeta #[m] globals checkDup
  let codeNat ← encodeCodeSliceMetaFromHeads "arm64_image_check" d0 heads 0
  return finishImageLit d0 codeNat

private def elabClosedDirs (dirsStx : Term) : TermElabM Lean.Expr :=
  elabChecked dirsStx (mkListTy (mkConst ``Directive))
    (some "arm64_image_check: the directive list must be a closed term")

private def elabUnique? (dirsStx : Term) (unique? : Option Term) :
    TermElabM (Option Lean.Expr) :=
  unique?.mapM fun u => do
    let ty ← Term.elabTerm (← `(∀ (i j : Nat) (l : String),
      ($dirsStx)[i]? = some (Kraken.Directive.label l) →
      ($dirsStx)[j]? = some (Kraken.Directive.label l) → i = j)) none
    elabChecked u ty

private def emitCoreLoadedHosts (declNm coreNm : Name) (hu : Lean.Expr) : MetaM Unit := do
  addThm (declNm ++ `loaded) (← mkAppM ``checkImageCore_loaded #[mkConst coreNm, hu])
  addThm (declNm ++ `hosts) (← mkAppM ``checkImageCore_hosts #[mkConst coreNm, hu])

/-- Core of `arm64_image_check`. -/
def elabImageCheck (name : Ident) (dirsStx : Term) (globals : Array String)
    (unique? : Option Term) : CommandElabM Unit := do
  let declNm := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let dirsE ← elabClosedDirs dirsStx
    let uniqueE? ← elabUnique? dirsStx unique?
    let d ← buildLit dirsE globals uniqueE?.isNone
    addDef declNm (mkConst ``ImageLit) (quoteLit d) true
    let litC := mkConst declNm
    let globalsE := toExpr globals.toList
    let coreNm := declNm ++ `core
    match uniqueE? with
    | none =>
      let checkedNm := declNm ++ `checked
      addEqTrue checkedNm (mkApp3 (mkConst ``checkImage) dirsE litC globalsE)
      addThm coreNm (← mkAppM ``checkImage_core #[mkConst checkedNm])
      addThm (declNm ++ `loaded) (← mkAppM ``checkImage_loaded #[mkConst checkedNm])
      addThm (declNm ++ `hosts) (← mkAppM ``checkImage_hosts #[mkConst checkedNm])
    | some uE =>
      addEqTrue coreNm (mkApp3 (mkConst ``checkImageCore) dirsE litC globalsE)
      let hu ← mkAppM ``ImageLit.prog_labelsUnique #[litC, uE]
      emitCoreLoadedHosts declNm coreNm hu

/-! ## Sharded Image Elaboration Commands -/

private def readUInt64List (cmd what : String) (e : Lean.Expr) : MetaM (List UInt64) := do
  let es ← exprListOf cmd what e
  let mut out := Array.mkEmpty es.size
  for ue in es do
    out := out.push (UInt64.ofNat (← natOf cmd "pool entry" (← mkAppM ``UInt64.toNat #[ue])))
  return out.toList

private def unquoteMeta (e : Lean.Expr) : MetaM Arm64ChunkMeta := do
  if let .const skNm [] := e.consumeMData then
    if let some payload ← readSynMeta? skNm then
      let lines := splitLinesExact payload
      unless lines.size ≥ 1 do
        throwError "arm64_img_meta: empty metadata payload for '{skNm}'"
      let hdr := (lines[0]!.splitOn "\t").toArray
      unless hdr.size == 4 do
        throwError "arm64_img_meta: malformed metadata header for '{skNm}'"
      let codeBytes ← natFromHex "arm64_img_meta" "codeBytes" hdr[0]!
      let nLbls ← natFromHex "arm64_img_meta" "label count" hdr[1]!
      let nRefs ← natFromHex "arm64_img_meta" "ref count" hdr[2]!
      let pool ← decodeHexUInt64List "arm64_img_meta" "pool" hdr[3]!
      unless lines.size == 1 + nLbls + nRefs do
        throwError "arm64_img_meta: metadata line count mismatch for '{skNm}'"
      let labels ← decodeStrNatLines "arm64_img_meta" "labels" (lines.extract 1 (1 + nLbls))
      let refs ← decodeNatStrLines "arm64_img_meta" "refs"
        (lines.extract (1 + nLbls) lines.size)
      return { codeBytes, labels := labels.toList, refs := refs.toList, pool }
  let w ← kwhnf "arm64_img_meta" e
  unless w.isAppOfArity ``Arm64ChunkMeta.mk 4 do
    throwError "arm64_img_meta: expected Arm64ChunkMeta.mk, got{indentExpr w}"
  let codeBytes ← natOf "arm64_img_meta" "codeBytes" (w.getArg! 0)
  let labels ← readStrNatList "arm64_img_meta" "labels" (w.getArg! 1)
  let refEs ← exprListOf "arm64_img_meta" "refs" (w.getArg! 2)
  let mut refs := Array.mkEmpty refEs.size
  for re in refEs do
    let (pcE, tgtE) ← readProd2 "arm64_img_meta" "ref" re
    refs := refs.push (← natOf "arm64_img_meta" "ref pc" pcE,
      ← strOfExpr "arm64_img_meta" "ref label" tgtE)
  let pool ← readUInt64List "arm64_img_meta" "pool" (w.getArg! 3)
  return { codeBytes, labels := labels.toList, refs := refs.toList, pool }

private def encodeImageLitD0 (d0 : ImageLit) : String :=
  let hdrFields :=
    [natToHex d0.codeEnd, natToHex d0.numLabels, natToHex d0.keyBits, natToHex d0.lblKeys,
      natToHex d0.lblOffs, natToHex d0.hints, encodeHexUInt64List d0.pool,
      natToHex d0.entries.length]
  String.intercalate "\n" <|
    String.intercalate "\t" hdrFields :: encodeStrNatLines d0.entries.toArray

private def unquoteImageLit (e : Lean.Expr) : MetaM ImageLit := do
  let w ← kwhnf "arm64_image_check" e
  unless w.isAppOfArity ``ImageLit.mk 10 do
    throwError "arm64_image_check: expected ImageLit.mk, got{indentExpr w}"
  let pool ← readUInt64List "arm64_image_check" "pool" (w.getArg! 8)
  let entries ← readStrNatList "arm64_image_check" "entries" (w.getArg! 9)
  return {
    textNat := ← natOf "arm64_image_check" "textNat" (w.getArg! 0),
    textLen := ← natOf "arm64_image_check" "textLen" (w.getArg! 1),
    codeEnd := ← natOf "arm64_image_check" "codeEnd" (w.getArg! 2),
    numLabels := ← natOf "arm64_image_check" "numLabels" (w.getArg! 3),
    keyBits := ← natOf "arm64_image_check" "keyBits" (w.getArg! 4),
    lblKeys := ← natOf "arm64_image_check" "lblKeys" (w.getArg! 5),
    lblOffs := ← natOf "arm64_image_check" "lblOffs" (w.getArg! 6),
    hints := ← natOf "arm64_image_check" "hints" (w.getArg! 7),
    pool, entries := entries.toList }

private def readImageLitD0 (cmd : String) (metaNm : Name) : MetaM ImageLit := do
  let d0Nm := metaNm ++ `d0
  if let some payload ← readSynMeta? d0Nm then
    let lines := splitLinesExact payload
    unless lines.size ≥ 1 do
      throwError "{cmd}: empty d0 metadata for '{metaNm}'"
    let hdr := (lines[0]!.splitOn "\t").toArray
    unless hdr.size == 8 do
      throwError "{cmd}: malformed d0 metadata header for '{metaNm}'"
    let codeEnd ← natFromHex cmd "codeEnd" hdr[0]!
    let numLabels ← natFromHex cmd "numLabels" hdr[1]!
    let keyBits ← natFromHex cmd "keyBits" hdr[2]!
    let lblKeys ← natFromHex cmd "lblKeys" hdr[3]!
    let lblOffs ← natFromHex cmd "lblOffs" hdr[4]!
    let hints ← natFromHex cmd "hints" hdr[5]!
    let pool ← decodeHexUInt64List cmd "pool" hdr[6]!
    let nEntries ← natFromHex cmd "entry count" hdr[7]!
    unless lines.size == 1 + nEntries do
      throwError "{cmd}: d0 entry count mismatch for '{metaNm}'"
    let entries ← decodeStrNatLines cmd "entries" (lines.extract 1 lines.size)
    return {
      textNat := 0, textLen := 0, codeEnd := codeEnd, numLabels := numLabels,
      keyBits := keyBits, lblKeys := lblKeys, lblOffs := lblOffs, hints := hints,
      pool := pool, entries := entries.toList }
  unquoteImageLit (mkConst d0Nm)

/-- Emit Pass-1 `Arm64ChunkMeta` for one directive slice. -/
scoped syntax "arm64_meta_shard " ident " := " term:max : command

scoped elab_rules : command
  | `(arm64_meta_shard $name:ident := $dirs) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    liftTermElabM do
      let dirsE ← elabClosedDirs dirs
      let m ← scanDirsMeta dirsE
      let val := mkApp4 (mkConst ``Arm64ChunkMeta.mk) (mkNatLit m.codeBytes) (toExpr m.labels)
        (toExpr m.refs) (toExpr m.pool)
      addDef declNm (mkConst ``Arm64ChunkMeta) val false (expose := false)
      let hdr := String.intercalate "\t"
        [natToHex m.codeBytes, natToHex m.labels.length, natToHex m.refs.length,
          encodeHexUInt64List m.pool]
      let payload := String.intercalate "\n" <|
        hdr :: encodeStrNatLines m.labels.toArray ++ encodeNatStrLines m.refs.toArray
      emitSynMeta declNm payload

/-- Merge `Arm64ChunkMeta` shards into unexposed `metaNm.{d0, starts}` (+ `_synMeta`). -/
scoped syntax "arm64_img_meta " ident " := " term " exports " "[" str,* "]"
  (&" allowDup")? : command

scoped elab_rules : command
  | `(arm64_img_meta $name:ident := $sks exports [$gs,*] $[allowDup%$dup?]?) => do
    let metaNm := (← getCurrNamespace) ++ name.getId
    let globals := gs.getElems.map (·.getString)
    liftTermElabM do
      let sksE ← elabChecked sks (mkListTy (mkConst ``Arm64ChunkMeta))
      let skEs ← exprListOf "arm64_img_meta" "meta shards" sksE
      let metas ← (skEs.mapM unquoteMeta : MetaM _)
      let (d0, starts) ← packImageMeta metas globals dup?.isNone
      let (d0Nm, startsNm) := (metaNm ++ `d0, metaNm ++ `starts)
      addDef d0Nm (mkConst ``ImageLit) (quoteLit d0) false (expose := false)
      emitSynMeta d0Nm (encodeImageLitD0 d0)
      let natPairTy := mkPairTy (mkConst ``Nat) (mkConst ``Nat)
      addDef startsNm (mkListTy natPairTy) (toExpr starts.toList) false (expose := false)
      emitSynMeta startsNm (encodeNatPairs starts)

/-- Pass-2 instruction encoder using `ImageLit.encodeCodeSlice` (`locPc = 0`). -/
scoped syntax "arm64_encode_shard " ident " := " term:max " from " ident " at " num : command

scoped elab_rules : command
  | `(arm64_encode_shard $name:ident := $dirs from $metaId at $idx) => do
    let sliceNm := (← getCurrNamespace) ++ name.getId
    let metaNm ← resolveNsPrefix metaId `d0
    liftTermElabM do
      let dirsE ← elabClosedDirs dirs
      let starts ← readStarts2 "arm64_encode_shard" metaNm
      let ((pc0, _), _) ← checkShardRange "arm64_encode_shard" starts idx.getNat
      let d0 ← readImageLitD0 "arm64_encode_shard" metaNm
      let sliceNat ← encodeCodeSliceMeta "arm64_encode_shard" d0 dirsE pc0
      addDef sliceNm (mkConst ``Nat) (mkRawNatLit sliceNat) false (expose := false)
      emitSynMeta sliceNm (natToHex sliceNat)

/-- Assemble computable `litNm : ImageLit` and `litNm.metaOk` from encoded slices. -/
scoped syntax "arm64_img_lit " ident " := " ident " with " term " exports " "[" str,* "]" : command

scoped elab_rules : command
  | `(arm64_img_lit $name:ident := $metaId with $slices exports [$gs,*]) => do
    let litNm := (← getCurrNamespace) ++ name.getId
    let globals := gs.getElems.map (·.getString)
    let metaNm ← resolveNsPrefix metaId `d0
    liftTermElabM do
      let slicesE ← elabChecked slices (mkListTy (mkConst ``Nat))
      let starts ← readStarts2 "arm64_img_lit" metaNm
      let d0 ← readImageLitD0 "arm64_img_lit" metaNm
      let codeNat ← assembleShardedNat "arm64_img_lit" (starts.map (·.1)) slicesE 0 true
      let d := finishImageLit d0 codeNat
      addDef litNm (mkConst ``ImageLit) (quoteLit d) true
      addEqTrue (litNm ++ `metaOk) (mkApp2 (mkConst ``ImageLit.metaOk) (mkConst litNm)
        (toExpr globals.toList))

/-- Pass-3 kernel `walk` shard: `arm64_walk_shard w_i := ds_i on lit using m at i`. -/
scoped syntax "arm64_walk_shard " ident " := " term:max " on " ident " using " ident
  " at " num : command

scoped elab_rules : command
  | `(arm64_walk_shard $name:ident := $dirs on $litId using $metaId at $idx) => do
    let walkNm := (← getCurrNamespace) ++ name.getId
    let litNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload litId
    let metaNm ← resolveNsPrefix metaId `d0
    liftTermElabM do
      let dirsE ← elabClosedDirs dirs
      let starts ← readStarts2 "arm64_walk_shard" metaNm
      let ((pc0, m0), (pc1, m1)) ← checkShardRange "arm64_walk_shard" starts idx.getNat
      let natTy := mkConst ``Nat
      let pairTy := mkPairTy natTy natTy
      let optTy := mkOptionTy pairTy
      let lhs := mkApp4 (mkConst ``ImageLit.walk) (mkConst litNm) dirsE (mkNatLit pc0) (mkNatLit m0)
      let rhs := mkSomeExpr pairTy (mkPair natTy natTy (mkNatLit pc1) (mkNatLit m1))
      addEqThm walkNm optTy lhs rhs

/-- Chain `arm64_walk_shard` proofs `walkEs` into `litNm.{core, loaded, hosts}`. -/
def emitArm64ChainImageCore (litNm : Name) (chunksE : Lean.Expr) (chunkEs walkEs : Array Lean.Expr)
    (uPf hprogE : Lean.Expr) : MetaM Unit := do
  let progTy := mkListTy (mkConst ``Directive)
  let litC := mkConst litNm
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy natTy natTy
  let optTy := mkOptionTy pairTy
  let (codeEndC, numLblC) :=
    (mkApp (mkConst ``ImageLit.codeEnd) litC, mkApp (mkConst ``ImageLit.numLabels) litC)
  let basePf ← mkNatEqAndBase [codeEndC, numLblC]
  let chainPf ← foldBackwardChain "arm64_chain_image" chunkEs walkEs
    (mkListNil progTy) (mkListCons progTy) basePf
    fun i dsE _ wTy tailChunks => do
      unless wTy.isAppOfArity ``Eq 3 do
        throwError "arm64_chain_image: walk {i} is not an equality"
      let (lhs, rhs) := (wTy.getArg! 1, wTy.getArg! 2)
      let (pc0, m0) := (lhs.getArg! 2, lhs.getArg! 3)
      let rhsPair := rhs.getArg! 1
      let (pc1, m1) := (rhsPair.getArg! 2, rhsPair.getArg! 3)
      let vars := #[(`pcMid, natTy, pc1), (`mMid, natTy, m1)]
      let mkConj (xs : Array Lean.Expr) : MetaM Lean.Expr := mkAppM ``And #[
        mkEqProp optTy (mkApp4 (mkConst ``ImageLit.walk) litC dsE pc0 m0)
          (mkSomeExpr pairTy (mkPair natTy natTy xs[0]! xs[1]!)),
        mkAppN (mkConst ``WalkChainOk) #[litC, tailChunks, xs[0]!, codeEndC, xs[1]!, numLblC]]
      return (vars, mkConj)
  let walkAll ← mkAppM ``ImageLit.walk_of_chain
    #[litC, chunksE, mkNatLit 0, codeEndC, mkNatLit 0, numLblC, chainPf]
  let walkDirs ← mkAppM ``Eq.mp #[← mkAppM ``congrArg
    #[.lam `p progTy (mkEqProp optTy
        (mkApp4 (mkConst ``ImageLit.walk) litC (.bvar 0) (mkNatLit 0) (mkNatLit 0))
        (mkSomeExpr pairTy (mkPair natTy natTy codeEndC numLblC))) .default,
      ← mkAppM ``Eq.symm #[hprogE]],
    walkAll]
  let coreNm := litNm ++ `core
  addThm coreNm (← mkAppM ``checkImageCore_of_walk #[mkConst (litNm ++ `metaOk), walkDirs])
  emitCoreLoadedHosts litNm coreNm (← mkAppM ``ImageLit.prog_labelsUnique #[litC, uPf])

/-- Emit sharded AArch64 `ImageLit`, `metaOk`, per-shard `walk` proofs, and `{core, loaded, hosts}`
in-memory for single-module `qbe_realize` (zero dead intermediate `_synMeta` declarations). -/
def emitArm64ShardedImageDirect (litNm shardNs : Name) (chunksE : Lean.Expr)
    (dsConsts : Array Lean.Expr) (globals : Array String) (uPf hprogE : Lean.Expr) :
    MetaM Unit := do
  let numShards := dsConsts.size
  let mut metas : Array Arm64ChunkMeta := Array.mkEmpty numShards
  let mut shardHeads : Array (Array Lean.Expr) := Array.mkEmpty numShards
  for j in [:numShards] do
    let (m, heads) ← withCurrHeartbeats <| scanDirsMetaWithHeads dsConsts[j]!
    metas := metas.push m
    shardHeads := shardHeads.push heads
  let (d0, starts) ← withCurrHeartbeats <| packImageMeta metas globals true
  let mut codeNat := 0
  for j in [:numShards] do
    let pc0 := starts[j]!.1
    let sliceNat ← withCurrHeartbeats <|
      encodeCodeSliceMetaFromHeads "arm64_encode_shard" d0 shardHeads[j]! pc0
    codeNat := codeNat ||| (sliceNat <<< (8 * pc0))
  let d := finishImageLit d0 codeNat
  withCurrHeartbeats do
    addDef litNm (mkConst ``ImageLit) (quoteLit d) true
    addEqTrue (litNm ++ `metaOk) (mkApp2 (mkConst ``ImageLit.metaOk) (mkConst litNm)
      (toExpr globals.toList))
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy natTy natTy
  let optTy := mkOptionTy pairTy
  let litC := mkConst litNm
  let mut walkEs : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let walkNm := shardNs ++ Name.mkSimple s!"wk{j}"
    let (pc0, m0) := starts[j]!
    let (pc1, m1) := starts[j + 1]!
    let lhs := mkApp4 (mkConst ``ImageLit.walk) litC dsConsts[j]! (mkNatLit pc0) (mkNatLit m0)
    let rhs := mkSomeExpr pairTy (mkPair natTy natTy (mkNatLit pc1) (mkNatLit m1))
    withCurrHeartbeats <| addEqThm walkNm optTy lhs rhs
    walkEs := walkEs.push (mkConst walkNm)
  withCurrHeartbeats <| emitArm64ChainImageCore litNm chunksE dsConsts walkEs uPf hprogE

/-- Compose `arm64_walk_shard`s into `litNm.{core, loaded, hosts}`. -/
scoped syntax "arm64_chain_image " ident " := " term:max " from " term:max
  " with " "[" term,* "]" " unique " term:max " proof " term:max : command

scoped elab_rules : command
  | `(arm64_chain_image $litId := $dirs from $chunks with [$walks,*]
        unique $u proof $hprog) => do
    let litNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload litId
    liftTermElabM do
      let _ ← elabClosedDirs dirs
      let progTy := mkListTy (mkConst ``Directive)
      let chunksE ← elabChecked chunks (mkListTy progTy)
      let walkEs ← elabTermArray walks.getElems
      let some uPf ← elabUnique? dirs (some u)
        | throwError "arm64_chain_image: missing uniqueness proof"
      let hprogE ← elabUncheckedTerm hprog
      let chunkEs ← exprListOf "arm64_chain_image" "chunks" chunksE
      emitArm64ChainImageCore litNm chunksE chunkEs walkEs uPf hprogE

/-- `arm64_image_check name := dirs exports ["f", …] [unique h]` builds the `ImageLit` of the
closed directive list `dirs`, proves `checkImage dirs name ["f", …] = true` by kernel evaluation
and derives `name.loaded : ∀ base, … → Arm64V2CodeLoaded ArmXmlKrakenDecodeRel name.image base
(imageHostOf name.core base)`. With `unique h` (`h`: no label of `dirs` is defined twice) the
label-uniqueness scan is replaced by `h`. -/
scoped syntax (name := arm64ImageCheckCmd) "arm64_image_check " ident " := " term:max
  " exports " "[" str,* "]" (" unique " term:max)? : command

scoped elab_rules : command
  | `(arm64_image_check $name:ident := $dirs exports [$gs,*] $[unique $u]?) =>
    elabImageCheck name dirs (gs.getElems.map (·.getString)) u

end

end LeanQbe.T.Arm64.AsmV2.ImageCheck

end
