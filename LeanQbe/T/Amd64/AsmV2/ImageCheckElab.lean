module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public meta import Lean
public meta import LeanQbe.T.Amd64.AsmV2.ImageCheck

/-!
# `x64_native_image` & Sharded Image Elaborators (`Amd64.AsmV2.ImageCheckElab`)

`x64_native_image img := prog exports ["f", "g"]` turns a closed Kraken x86-64 program term into
a kernel-validated code image, with **zero** `unsafe`, **zero** compiled evaluation of `prog`, and
**zero** trusted assembler: every number it computes is untrusted and is accepted only because
the kernel evaluates `checkImage` on the result.

Also provides composable sharded elaboration commands (`x64_sketch_shard`, `x64_img_meta`,
`x64_encode_shard`, `x64_img_lit`, `x64_check_shard`, `x64_chain_image`) splitting Pass 1,
Pass 2, and kernel `DirChunkOk` checks across `K` independent modules for large images (`~400 KiB`).
`textNat`, `len`, `entries`, and `img : CodeImage` are computable (`compileDecl`), while `witness`
and `hostOf` remain noncomputable.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2.ImageCheck

meta section

open Lean Meta Elab Command
open LeanQbe.T.Native

private def kwhnf (e : Lean.Expr) : MetaM Lean.Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "x64_native_image: kernel reduction failed on{indentExpr e}"

private def natOf (what : String) (e : Lean.Expr) : MetaM Nat := do
  match ← kwhnf e with
  | .lit (.natVal n) => return n
  | w =>
    if let some n ← Meta.evalNat w then return n
    throwError "x64_native_image: {what} did not reduce to a Nat literal:{indentExpr w}"

private def strOfExpr (what : String) (e : Lean.Expr) : MetaM String := do
  match ← kwhnf e with
  | .lit (.strVal s) => return s
  | w => throwError "x64_native_image: {what} is not a string literal:{indentExpr w}"

private def strListOf (e : Lean.Expr) : MetaM (List String) := do
  let mut cur ← kwhnf e
  let mut acc : Array String := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (← strOfExpr "export name" (cur.getArg! 1))
    cur ← kwhnf (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "x64_native_image: exports do not reduce to a list literal:{indentExpr cur}"
  return acc.toList

private partial def exprListOf (what : String) (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut cur ← kwhnf e
  let mut acc : Array Lean.Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (cur.getArg! 1)
    cur ← kwhnf (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "x64_native_image: {what} does not reduce to a list literal:{indentExpr cur}"
  return acc

/-- One directive of the program, as laid out by the elaborator. -/
private structure Item where
  kind : Nat
  isInstr : Bool
  pc : Nat
  br : Nat
  len : Nat
  val : Nat
  name : String
  ins : Lean.Expr

private def lit (n : Nat) : Lean.Expr := mkRawNatLit n

/-- Split a sentineled byte literal into `(length, little-endian value)`. -/
private def unpackBytes (v : Nat) : Nat × Nat :=
  let len := v.log2 / 8
  (len, v - 2 ^ (8 * len))

private def littleEndianByteArray (ba : ByteArray) : Nat :=
  encodeByteArray ba - (1 <<< (8 * ba.size))

/-- Pass 1: reduce `dirSketch` on every directive and lay the program out from `(pc0, br0)`. -/
private def sketchProgram (rcE progE : Lean.Expr) (pc0 : Nat := 0) (br0 : Nat := 0) :
    MetaM (Array Item × Nat × Nat) := do
  let mut cur ← kwhnf progE
  let mut items : Array Item := #[]
  let mut pc := pc0
  let mut br := br0
  while cur.isAppOfArity ``List.cons 3 do
    let d ← kwhnf (cur.getArg! 1)
    let sk ← natOf "directive summary" (mkApp3 (mkConst ``dirSketch) rcE (lit br) d)
    let kind := sk % 8
    let v := sk / 8
    let isInstr := d.isAppOfArity ``Kraken.Directive.instr 3
    let ins := if isInstr then d.getArg! 2 else default
    if kind == 0 then
      unless d.isAppOfArity ``Kraken.Directive.label 3 do
        throwError "x64_native_image: malformed label directive{indentExpr d}"
      let name ← strOfExpr "label name" (d.getArg! 2)
      items := items.push { kind, isInstr, pc, br, len := 0, val := 0, name, ins }
    else if kind == 1 || kind == 2 then
      let (len, val) := unpackBytes v
      items := items.push { kind, isInstr, pc, br, len, val, name := "", ins }
      pc := pc + len
      if kind == 2 then br := br + 1
    else if kind == 3 || kind == 4 || kind == 5 then
      let t ← kwhnf (mkApp (mkConst (if kind == 5 then ``ripLabel else ``instrTarget)) ins)
      unless t.isAppOfArity ``Option.some 2 do
        throwError "x64_native_image: cannot find the label referenced by{indentExpr d}"
      let name ← strOfExpr "referenced label" (t.getArg! 1)
      items := items.push { kind, isInstr, pc, br, len := v, val := 0, name, ins }
      pc := pc + v
      if kind == 3 then br := br + 1
    else
      throwError "x64_native_image: directive {items.size} is not encodable:{indentExpr d}"
    cur ← kwhnf (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "x64_native_image: program does not reduce to a list literal:{indentExpr cur}"
  return (items, pc, br)

private def mkNatList (ns : List Nat) : Lean.Expr :=
  ns.foldr (fun n acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (lit n) acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

/-- Path-indexed `LabelTree` literal over `es` (entry `k` at index `k + 1`). -/
private partial def mkTree (es : Array Lean.Expr) (d b : Nat) : Lean.Expr :=
  let idx := b + (1 <<< d)
  if idx > es.size then mkConst ``LabelTree.leaf
  else mkApp3 (mkConst ``LabelTree.node) (mkTree es (d + 1) b) es[idx - 1]!
    (mkTree es (d + 1) idx)

private def addComputableDef (declNm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  let d := Declaration.defnDecl {
    name := declNm, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }
  addDecl d (forceExpose := true)
  compileDecl d

private def addNoncomputableDef (declNm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  addDecl (.defnDecl {
    name := declNm, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }) (forceExpose := true)
  modifyEnv (Lean.addNoncomputable · declNm)

private def addEqThm (declNm : Name) (ty lhs rhs : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl {
    name := declNm, levelParams := [],
    type := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs,
    value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty lhs })

private def addThm (declNm : Name) (ty val : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := declNm, levelParams := [], type := ty, value := val })

private def mkPairTy (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) a b

private def mkPair (aTy bTy a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) aTy bTy a b

private def mkListTy (a : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``List [.zero]) a

private def mkEntriesExpr (entries : Array (String × Nat)) : Lean.Expr :=
  let natTy := mkConst ``Nat
  let strTy := mkConst ``String
  let pairTy := mkPairTy strTy natTy
  entries.toList.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) pairTy
      (mkPair strTy natTy (mkStrLit e.1) (lit e.2)) acc)
    (mkApp (mkConst ``List.nil [.zero]) pairTy)

private def buildLabelTreeAndEntries (labels : Array (String × Nat))
    (idxOf : Std.HashMap String Nat) (globals : List String) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Array (String × Nat) × Array Nat) := do
  let nL := labels.size
  let codes := labels.map fun p => p.1.toList.map Char.toNat
  let keys := codes.map codeKey
  let order := (Array.range nL).qsort (fun i j => keys[i]! < keys[j]!)
  let mut rank : Array Nat := Array.replicate nL 0
  for r in [0:nL] do
    rank := rank.set! order[r]! (r + 1)
  let entryEs : Array Lean.Expr := (Array.range nL).map fun i =>
    mkApp4 (mkConst ``LabelEntry.mk) (mkNatList codes[i]!) (lit labels[i]!.2) (lit rank[i]!)
      (lit (order[i]! + 1))
  let mut entries : Array (String × Nat) := #[]
  let mut entryHints : Array Nat := #[]
  for g in globals do
    let some h := idxOf[g]? | throwError "x64_native_image: missing entry symbol '{g}'"
    entries := entries.push (g, labels[h - 1]!.2)
    entryHints := entryHints.push h
  return (mkTree entryEs 0 0, mkEntriesExpr entries, mkNatList entryHints.toList,
    entries, entryHints)

/-- Pass 2: resolve label references via `instrBytesAt` and collect bytes, hints, and syms. -/
private def encodePass2 (rcE : Lean.Expr) (items : Array Item)
    (labels : Array (String × Nat)) (idxOf : Std.HashMap String Nat)
    (totalBytes startLi : Nat) : MetaM (ByteArray × Array Nat × List Nat × Nat) := do
  let mut text := ByteArray.emptyWithCapacity totalBytes
  let mut hints : Array Nat := #[]
  let mut syms : List Nat := []
  let mut li := startLi
  for it in items do
    let mut val := it.val
    if it.kind == 0 then
      syms := li :: syms
      li := li + 1
    else if it.kind ≥ 3 then
      let some h := idxOf[it.name]?
        | throwError "x64_native_image: undefined label '{it.name}'"
      let v ← natOf "instruction bytes" (mkApp5 (mkConst ``instrBytesAt) rcE
        (lit labels[h - 1]!.2) (lit it.pc) (lit it.br) it.ins)
      let (len, val') := unpackBytes v
      unless v != 0 && len == it.len do
        throwError "x64_native_image: cannot encode the reference to '{it.name}' at byte {it.pc}"
      val := val'
      hints := hints.push h
      if it.kind != 5 then syms := h :: syms
    else if it.isInstr then
      hints := hints.push 0
    for i in [0:it.len] do
      text := text.push (UInt8.ofNat ((val >>> (8 * i)) % 256))
  unless text.size == totalBytes do
    throwError "x64_native_image: internal layout error"
  return (text, hints, syms, li)

/-- Core of `x64_native_image`: build the literal and witness for `progE` and emit all
declarations under `declNm`. -/
def emitX64NativeImage (declNm : Name) (rcE progE exportsE : Lean.Expr) : MetaM Unit := do
  let globals ← strListOf exportsE
  let (items, total, _) ← sketchProgram rcE progE
  let mut labels : Array (String × Nat) := #[]
  let mut idxOf : Std.HashMap String Nat := {}
  for it in items do
    if it.kind == 0 then
      if idxOf.contains it.name then
        throwError "x64_native_image: duplicate label '{it.name}'"
      labels := labels.push (it.name, it.pc)
      idxOf := idxOf.insert it.name labels.size
  let (text, hints, syms, _) ← encodePass2 rcE items labels idxOf total 1
  let (treeE, entriesE, entryHintsE, _, entryHints) ←
    buildLabelTreeAndEntries labels idxOf globals
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let witnessE := mkApp5 (mkConst ``ImageWitness.mk) treeE (lit labels.size)
    (mkNatList hints.toList) entryHintsE (mkNatList (syms ++ entryHints.toList))
  let textNm := declNm ++ `textNat
  let lenNm := declNm ++ `len
  let entriesNm := declNm ++ `entries
  let witnessNm := declNm ++ `witness
  let checkNm := declNm ++ `check
  let imgE := mkApp3 (mkConst ``CodeImage.ofNat) (mkConst ``NativeArch.x86_64)
    (mkConst textNm) (mkConst entriesNm)
  let resTy := mkApp (mkConst ``Option [.zero]) entriesTy
  let checkLhs := mkApp6 (mkConst ``checkImage) rcE progE (mkConst witnessNm) (mkConst textNm)
    (mkConst lenNm) (mkConst entriesNm)
  let checkRhs := mkApp2 (mkConst ``Option.some [.zero]) entriesTy
    (mkApp (mkConst ``ImageWitness.expected) (mkConst witnessNm))
  let validLhs := mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
    (mkConst entriesNm) exportsE
  let hostE := mkAppN (mkConst ``x64V2HostOfCheck)
    #[rcE, progE, mkConst witnessNm, mkConst textNm, mkConst lenNm, mkConst entriesNm,
      mkConst checkNm]
  let loadedE := mkAppN (mkConst ``checkImage_hostsImage)
    #[rcE, progE, mkConst witnessNm, mkConst textNm, mkConst lenNm, mkConst entriesNm,
      mkConst checkNm]
  addComputableDef textNm natTy (lit (encodeByteArray text))
  addComputableDef lenNm natTy (lit total)
  addComputableDef entriesNm entriesTy entriesE
  addNoncomputableDef witnessNm (mkConst ``ImageWitness) witnessE
  addComputableDef declNm (mkConst ``CodeImage) imgE
  addEqThm checkNm resTy checkLhs checkRhs
  addEqThm (declNm ++ `valid) (mkConst ``Bool) validLhs (mkConst ``Bool.true)
  addNoncomputableDef (declNm ++ `hostOf)
    (.forallE `base (mkConst ``Int64) (mkConst ``_root_.Host) .default) hostE
  let loadedTy ← inferType loadedE
  addThm (declNm ++ `loaded) loadedTy loadedE

/-! ## Sharded Image Elaboration Commands -/

private def elabRc? (rc? : Option Term) : TermElabM Lean.Expr := do
  match rc? with
  | some rc =>
    let e ← Term.elabTermEnsuringType rc (mkConst ``LeanQbe.T.Asm.RelaxChoices)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  | none => pure (mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32)

private def elabProg (prog : Term) : TermElabM Lean.Expr := do
  let e ← Term.elabTermEnsuringType prog (mkConst ``_root_.Program)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

private def readSketchExpr (e : Lean.Expr) : MetaM (Nat × Nat × Array (String × Nat)) := do
  let w ← kwhnf e
  unless w.isAppOfArity ``X64ChunkSketch.mk 3 do
    throwError "x64_img_meta: expected X64ChunkSketch.mk, got{indentExpr w}"
  let byteLen ← natOf "byteLen" (w.getArg! 0)
  let brCount ← natOf "brCount" (w.getArg! 1)
  let lblEs ← exprListOf "sketch labels" (w.getArg! 2)
  let mut labels : Array (String × Nat) := #[]
  for pe in lblEs do
    let pw ← kwhnf pe
    unless pw.isAppOfArity ``Prod.mk 4 do
      throwError "x64_img_meta: expected label pair, got{indentExpr pw}"
    labels := labels.push (← strOfExpr "label name" (pw.getArg! 2),
      ← natOf "label offset" (pw.getArg! 3))
  return (byteLen, brCount, labels)

private def readStarts (metaNm : Name) : MetaM (Array (Nat × Nat × Nat)) := do
  let es ← exprListOf "meta starts" (mkConst (metaNm ++ `starts))
  let mut out : Array (Nat × Nat × Nat) := #[]
  for e in es do
    let w1 ← kwhnf e
    unless w1.isAppOfArity ``Prod.mk 4 do
      throwError "x64_img_meta: malformed starts triple{indentExpr w1}"
    let pc ← natOf "start pc" (w1.getArg! 2)
    let w2 ← kwhnf (w1.getArg! 3)
    unless w2.isAppOfArity ``Prod.mk 4 do
      throwError "x64_img_meta: malformed starts pair{indentExpr w2}"
    out := out.push (pc, ← natOf "start br" (w2.getArg! 2), ← natOf "start li" (w2.getArg! 3))
  return out

private partial def codesExprToString (e : Lean.Expr) : MetaM String := do
  let mut cur := e.consumeMData
  let mut cs : Array Char := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let c ← match (cur.getArg! 1).consumeMData with
      | .lit (.natVal n) => pure (Char.ofNat n)
      | x => Char.ofNat <$> natOf "char code" x
    cs := cs.push c
    cur := (cur.getArg! 2).consumeMData
  return String.ofList cs.toList

private partial def collectTreeLabels (e : Lean.Expr) (d b : Nat)
    (out : Array (Nat × String × Nat)) : MetaM (Array (Nat × String × Nat)) := do
  let cur := e.consumeMData
  if cur.isAppOfArity ``LabelTree.leaf 0 then return out
  unless cur.isAppOfArity ``LabelTree.node 3 do
    let w ← kwhnf cur
    if w.isAppOfArity ``LabelTree.leaf 0 then return out
    unless w.isAppOfArity ``LabelTree.node 3 do
      throwError "x64_encode_shard: malformed LabelTree node{indentExpr w}"
    return (← collectTreeLabels w d b out)
  let idx := b + (1 <<< d)
  let entry := (cur.getArg! 1).consumeMData
  unless entry.isAppOfArity ``LabelEntry.mk 4 do
    throwError "x64_encode_shard: malformed LabelEntry{indentExpr entry}"
  let name ← codesExprToString (entry.getArg! 0)
  let off ← match (entry.getArg! 1).consumeMData with
    | .lit (.natVal n) => pure n
    | x => natOf "label offset" x
  let out ← collectTreeLabels (cur.getArg! 0) (d + 1) b out
  let out := out.push (idx, name, off)
  collectTreeLabels (cur.getArg! 2) (d + 1) idx out

private def readLabelTable (metaNm : Name) (nL : Nat) :
    MetaM (Array (String × Nat) × Std.HashMap String Nat) := do
  let info ← getConstInfo (metaNm ++ `labels)
  let some val := info.value? | throwError "x64_encode_shard: missing {metaNm}.labels value"
  let items ← collectTreeLabels val 0 0 #[]
  let mut labels : Array (String × Nat) := Array.replicate nL ("", 0)
  let mut idxOf : Std.HashMap String Nat := {}
  for (idx, name, off) in items do
    if 1 ≤ idx && idx ≤ nL then
      labels := labels.set! (idx - 1) (name, off)
      idxOf := idxOf.insert name idx
  return (labels, idxOf)

private def sortedSliceBounds (nL slices : Nat) : Array (Nat × Nat) := Id.run do
  let s := min (max slices 1) (max nL 1)
  let mut bounds : Array (Nat × Nat) := #[]
  let mut r := 1
  for j in [0:s] do
    let rem := nL - (r - 1)
    let remSlices := s - j
    let f := (rem + remSlices - 1) / remSlices
    bounds := bounds.push (r, f)
    r := r + f
  return bounds

private def proveSortedSliced (labelsC : Lean.Expr) (nL slices : Nat) : MetaM Lean.Expr := do
  let boolTy := mkConst ``Bool
  let bounds := sortedSliceBounds nL slices
  let s := bounds.size
  if s ≤ 1 || nL == 0 then
    return mkApp2 (mkConst ``Eq.refl [.succ .zero]) boolTy
      (mkApp4 (mkConst ``sortedFrom) labelsC (lit nL) (lit 1) (lit 0))
  let (rLast, fLast) := bounds[s - 1]!
  let prevLast := mkApp2 (mkConst ``sortedLastKey) labelsC (lit (rLast - 1))
  let lhsLast := mkApp4 (mkConst ``sortedFrom) labelsC (lit fLast) (lit rLast) prevLast
  let mut accPf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) boolTy lhsLast
  let mut accLen := fLast
  for revIdx in [1:s] do
    let j := s - 1 - revIdx
    let (rj, fj) := bounds[j]!
    let prevj := if j == 0 then lit 0 else mkApp2 (mkConst ``sortedLastKey) labelsC (lit (rj - 1))
    let lhsj := mkApp4 (mkConst ``sortedFrom) labelsC (lit fj) (lit rj) prevj
    let pfj := mkApp2 (mkConst ``Eq.refl [.succ .zero]) boolTy lhsj
    let hfPos := mkApp (mkConst ``Nat.zero_lt_succ) (lit (fj - 1))
    accPf := mkAppN (mkConst ``sortedFrom_add_of)
      #[labelsC, lit fj, lit accLen, hfPos, lit rj, prevj, pfj, accPf]
    accLen := fj + accLen
  return accPf

/-- Emit `skNm : X64ChunkSketch` for Pass 1 on one directive slice `ds`. -/
def emitX64SketchShard (declNm : Name) (rcE progE : Lean.Expr) (br0 : Nat := 0) :
    MetaM Unit := do
  let (items, byteLen, brEnd) ← sketchProgram rcE progE 0 br0
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let mut lblEs : Array Lean.Expr := #[]
  for it in items do
    if it.kind == 0 then
      lblEs := lblEs.push (mkPair (mkConst ``String) natTy (mkStrLit it.name) (lit it.pc))
  let lblListE := lblEs.toList.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) pairTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) pairTy)
  let skVal := mkApp3 (mkConst ``X64ChunkSketch.mk) (lit byteLen) (lit (brEnd - br0)) lblListE
  addNoncomputableDef declNm (mkConst ``X64ChunkSketch) skVal

/-- Build global label tree, entries, chunk start coordinates, and sortedness proof from `sks`. -/
def emitX64ImgMeta (metaNm : Name) (sksE exportsE : Lean.Expr) (sortSlices : Nat := 1)
    (emitSorted : Bool := true) : MetaM Unit := do
  let globals ← strListOf exportsE
  let skEs ← exprListOf "sketches" sksE
  let mut labels : Array (String × Nat) := #[]
  let mut idxOf : Std.HashMap String Nat := {}
  let mut starts : Array (Nat × Nat × Nat) := #[(0, 0, 1)]
  let mut pc := 0
  let mut br := 0
  let mut li := 1
  for skE in skEs do
    let (byteLen, brCount, chunkLbls) ← readSketchExpr skE
    for (name, locPc) in chunkLbls do
      if idxOf.contains name then
        throwError "x64_img_meta: duplicate label '{name}'"
      labels := labels.push (name, pc + locPc)
      idxOf := idxOf.insert name labels.size
    pc := pc + byteLen
    br := br + brCount
    li := li + chunkLbls.size
    starts := starts.push (pc, br, li)
  let (treeE, entriesE, entryHintsE, _, _) ← buildLabelTreeAndEntries labels idxOf globals
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let startsElemTy := mkPairTy natTy (mkPairTy natTy natTy)
  let startsE := starts.toList.foldr
    (fun (p, b, l) acc => mkApp3 (mkConst ``List.cons [.zero]) startsElemTy
      (mkPair natTy (mkPairTy natTy natTy) (lit p) (mkPair natTy natTy (lit b) (lit l))) acc)
    (mkApp (mkConst ``List.nil [.zero]) startsElemTy)
  let labelsNm := metaNm ++ `labels
  let nLabelsNm := metaNm ++ `nLabels
  let lenNm := metaNm ++ `len
  let entriesNm := metaNm ++ `entries
  let entryHintsNm := metaNm ++ `entryHints
  addNoncomputableDef labelsNm (mkConst ``LabelTree) treeE
  addComputableDef nLabelsNm natTy (lit labels.size)
  addComputableDef lenNm natTy (lit pc)
  addComputableDef entriesNm entriesTy entriesE
  addNoncomputableDef entryHintsNm (mkListTy natTy) entryHintsE
  addNoncomputableDef (metaNm ++ `starts) (mkListTy startsElemTy) startsE
  let labelsC := mkConst labelsNm
  let nLabelsC := mkConst nLabelsNm
  let entriesC := mkConst entriesNm
  let entryHintsC := mkConst entryHintsNm
  if emitSorted then
    let sortedTy := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst ``sortedFrom) labelsC nLabelsC (lit 1) (lit 0)) (mkConst ``Bool.true)
    addThm (metaNm ++ `sorted) sortedTy (← proveSortedSliced labelsC labels.size sortSlices)
  addEqThm (metaNm ++ `entriesOk) (mkConst ``Bool)
    (mkApp4 (mkConst ``entriesOk) labelsC nLabelsC entriesC entryHintsC) (mkConst ``Bool.true)
  addEqThm (metaNm ++ `entryNamesOk) (mkListTy pairTy)
    (mkApp2 (mkConst ``entryPairs) entriesC entryHintsC)
    (mkApp2 (mkConst ``ImageWitness.expectedOf) labelsC entryHintsC)

/-- Emit an independent `sortedFrom` slice theorem `thmNm` for `metaNm` (`idx` of `total`). -/
def emitX64SortedShard (thmNm metaNm : Name) (idx total : Nat) : MetaM Unit := do
  let nL ← natOf "nLabels" (mkConst (metaNm ++ `nLabels))
  let labelsC := mkConst (metaNm ++ `labels)
  let boolTy := mkConst ``Bool
  if nL == 0 then
    unless idx == 0 && total == 1 do
      throwError "x64_sorted_shard: empty label table requires `at 0 of 1` (got {idx} of {total})"
    let lhs := mkApp4 (mkConst ``sortedFrom) labelsC (lit 0) (lit 1) (lit 0)
    addEqThm thmNm boolTy lhs (mkConst ``Bool.true)
    return
  unless 0 < total && total ≤ nL && idx < total do
    throwError "x64_sorted_shard: invalid slice {idx} of {total} for nLabels={nL}"
  let bounds := sortedSliceBounds nL total
  let (rj, fj) := bounds[idx]!
  let prevj := if idx == 0 then lit 0 else mkApp2 (mkConst ``sortedLastKey) labelsC (lit (rj - 1))
  let lhs := mkApp4 (mkConst ``sortedFrom) labelsC (lit fj) (lit rj) prevj
  addEqThm thmNm boolTy lhs (mkConst ``Bool.true)

/-- Compose adjacent `x64_sorted_shard` proofs into `thmNm : sortedFrom m.labels ... = true`. -/
def emitX64ChainSorted (thmNm metaNm : Name) (shardEs : Array Lean.Expr) : MetaM Unit := do
  let nL ← natOf "nLabels" (mkConst (metaNm ++ `nLabels))
  let labelsC := mkConst (metaNm ++ `labels)
  let nLabelsC := mkConst (metaNm ++ `nLabels)
  let boolTy := mkConst ``Bool
  let sortedTy := mkApp3 (mkConst ``Eq [.succ .zero]) boolTy
    (mkApp4 (mkConst ``sortedFrom) labelsC nLabelsC (lit 1) (lit 0)) (mkConst ``Bool.true)
  if nL == 0 then
    if shardEs.isEmpty then
      addEqThm thmNm boolTy
        (mkApp4 (mkConst ``sortedFrom) labelsC nLabelsC (lit 1) (lit 0)) (mkConst ``Bool.true)
      return
    unless shardEs.size == 1 do
      throwError "x64_chain_sorted: expected at most 1 shard for nLabels=0"
    let sE := shardEs[0]!
    let sTy ← inferType sE
    unless (Kernel.isDefEq (← getEnv) {} sTy sortedTy) matches .ok true do
      throwError "x64_chain_sorted: shard type mismatch{indentExpr sTy}"
    addThm thmNm sortedTy sE
    return
  if shardEs.isEmpty then
    throwError "x64_chain_sorted: expected at least one sorted shard"
  let env ← getEnv
  let mut slices : Array (Nat × Nat × Lean.Expr × Lean.Expr) := #[]
  let mut expR := 1
  for i in [0:shardEs.size] do
    let sE := shardEs[i]!
    let sTy := (← inferType sE).consumeMData
    unless sTy.isAppOfArity ``Eq 3 do
      throwError "x64_chain_sorted: shard {i} is not an equality{indentExpr sTy}"
    let lhs := (sTy.getArg! 1).consumeMData
    let rhs := (sTy.getArg! 2).consumeMData
    unless lhs.isAppOfArity ``sortedFrom 4 && rhs.isConstOf ``Bool.true do
      throwError "x64_chain_sorted: shard {i} must prove `sortedFrom ... = true`{indentExpr sTy}"
    let lblE := (lhs.getArg! 0).consumeMData
    unless lblE.isConstOf (metaNm ++ `labels) do
      throwError "x64_chain_sorted: shard {i} references wrong label tree{indentExpr lblE}"
    let fj ← natOf s!"shard {i} len" (lhs.getArg! 1)
    let rj ← natOf s!"shard {i} start" (lhs.getArg! 2)
    unless 0 < fj && rj == expR do
      throwError "x64_chain_sorted: shard {i} range ({rj}, {fj}) does not continue from {expR}"
    let prevj := (lhs.getArg! 3).consumeMData
    let expPrev := if i == 0 then lit 0 else mkApp2 (mkConst ``sortedLastKey) labelsC (lit (rj - 1))
    unless prevj == expPrev || (Kernel.isDefEq env {} prevj expPrev matches .ok true) do
      throwError "x64_chain_sorted: shard {i} prev key mismatch{indentExpr prevj}"
    slices := slices.push (rj, fj, prevj, sE)
    expR := expR + fj
  unless expR == nL + 1 do
    throwError "x64_chain_sorted: covered ranks 1..{expR - 1}, expected 1..{nL}"
  let mut accPf := slices[slices.size - 1]!.2.2.2
  let mut accLen := slices[slices.size - 1]!.2.1
  for revIdx in [1:slices.size] do
    let j := slices.size - 1 - revIdx
    let (rj, fj, prevj, pfj) := slices[j]!
    let hfPos := mkApp (mkConst ``Nat.zero_lt_succ) (lit (fj - 1))
    accPf := mkAppN (mkConst ``sortedFrom_add_of)
      #[labelsC, lit fj, lit accLen, hfPos, lit rj, prevj, pfj, accPf]
    accLen := fj + accLen
  addThm thmNm sortedTy accPf

/-- Emit `encNm.{rawNat, hints, syms}` for Pass 2 on chunk `idx` using `metaNm`. -/
def emitX64EncodeShard (encNm : Name) (rcE progE : Lean.Expr) (metaNm : Name) (idx : Nat) :
    MetaM Unit := do
  let starts ← readStarts metaNm
  unless idx + 1 < starts.size do
    throwError "x64_encode_shard: chunk index {idx} out of range (starts={starts.size})"
  let (pc0, br0, li0) := starts[idx]!
  let (pc1, br1, li1) := starts[idx + 1]!
  let nL ← natOf "nLabels" (mkConst (metaNm ++ `nLabels))
  let (labels, idxOf) ← readLabelTable metaNm nL
  let (items, pcEnd, brEnd) ← sketchProgram rcE progE pc0 br0
  unless pcEnd == pc1 && brEnd == br1 do
    throwError "x64_encode_shard: chunk {idx} layout mismatch ({pcEnd},{brEnd}) != ({pc1},{br1})"
  let (text, hints, syms, liEnd) ← encodePass2 rcE items labels idxOf (pc1 - pc0) li0
  unless liEnd == li1 do
    throwError "x64_encode_shard: chunk {idx} label count mismatch {liEnd} != {li1}"
  let natTy := mkConst ``Nat
  addComputableDef (encNm ++ `rawNat) natTy (lit (littleEndianByteArray text))
  addNoncomputableDef (encNm ++ `hints) (mkListTy natTy) (mkNatList hints.toList)
  addNoncomputableDef (encNm ++ `syms) (mkListTy natTy) (mkNatList syms)

/-- Emit `imgNm.{textNat, len, entries, valid, shift_ok, len_lt}` and `imgNm : CodeImage`. -/
def emitX64ImgLit (imgNm metaNm : Name) (encsE exportsE : Lean.Expr) : MetaM Unit := do
  let starts ← readStarts metaNm
  let encEs ← exprListOf "encoded shards" encsE
  unless encEs.size + 1 == starts.size do
    throwError "x64_img_lit: expected {starts.size - 1} shards, got {encEs.size}"
  let totalLen ← natOf "meta len" (mkConst (metaNm ++ `len))
  let mut acc : Nat := 1 <<< (8 * totalLen)
  for i in [0:encEs.size] do
    let raw ← natOf s!"shard {i} rawNat" (encEs[i]!)
    acc := acc + (raw <<< (8 * starts[i]!.1))
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  addComputableDef textNm natTy (lit acc)
  addComputableDef lenNm natTy (lit totalLen)
  addComputableDef entriesNm entriesTy (mkConst (metaNm ++ `entries))
  addComputableDef imgNm (mkConst ``CodeImage)
    (mkApp3 (mkConst ``CodeImage.ofNat) (mkConst ``NativeArch.x86_64)
      (mkConst textNm) (mkConst entriesNm))
  let validNm := imgNm ++ `valid
  addEqThm validNm (mkConst ``Bool)
    (mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
      (mkConst entriesNm) exportsE) (mkConst ``Bool.true)
  let shiftLhs ← mkAppM ``HShiftRight.hShiftRight
    #[mkConst textNm, ← mkAppM ``HMul.hMul #[lit 8, mkConst lenNm]]
  addEqThm (imgNm ++ `shift_ok) natTy shiftLhs (lit 1)
  let specPf := mkAppN (mkConst ``CodeImage.checkValidNat_spec)
    #[mkConst ``NativeArch.x86_64, mkConst textNm, mkConst lenNm, mkConst entriesNm,
      exportsE, mkConst validNm]
  let hmaxPf ← mkAppM ``And.left #[← mkAppM ``And.right #[← mkAppM ``And.right #[specPf]]]
  let h40lt64 ← mkAppOptM ``Nat.lt_add_of_pos_right
    #[some (lit 24), some (lit 40), some (mkApp (mkConst ``Nat.zero_lt_succ) (lit 23))]
  let hpow ← mkAppM ``Nat.pow_lt_pow_right #[mkApp (mkConst ``Nat.lt_succ_self) (lit 1), h40lt64]
  let hlenPf ← mkAppM ``Nat.lt_trans #[hmaxPf, hpow]
  addThm (imgNm ++ `len_lt) (← instantiateMVars (← inferType hlenPf)) hlenPf

/-- Emit kernel-checked `DirChunkOk` theorem `chkNm` for chunk `idx`. -/
def emitX64CheckShard (chkNm : Name) (rcE progE : Lean.Expr) (encNm imgNm metaNm : Name)
    (idx : Nat) : MetaM Unit := do
  let starts ← readStarts metaNm
  unless idx + 1 < starts.size do
    throwError "x64_check_shard: chunk index {idx} out of range"
  let (pc0, br0, li0) := starts[idx]!
  let (pc1, br1, li1) := starts[idx + 1]!
  let labelsC := mkConst (metaNm ++ `labels)
  let nLabelsC := mkConst (metaNm ++ `nLabels)
  let textC := mkConst (imgNm ++ `textNat)
  let hintsC := mkConst (encNm ++ `hints)
  let symsC := mkConst (encNm ++ `syms)
  let natTy := mkConst ``Nat
  let lenLhs := mkApp (mkConst ``List.length [.zero]) natTy |>.app hintsC
  let lenRhs := mkApp (mkConst ``instrCount) progE
  let lenPf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy lenLhs
  let dirsLhs := mkAppN (mkConst ``checkDirs)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit br0, lit li0,
      mkApp (mkConst ``List.nil [.zero]) (mkPairTy (mkConst ``String) natTy)]
  let dirsRhs := mkApp2 (mkConst ``Option.some [.zero])
    (mkListTy (mkPairTy (mkConst ``String) natTy))
    (mkApp2 (mkConst ``ImageWitness.expectedOf) labelsC symsC)
  let dirsTy := mkApp (mkConst ``Option [.zero])
    (mkPairTy natTy (mkPairTy natTy
      (mkPairTy natTy (mkListTy (mkPairTy (mkConst ``String) natTy)))))
  let dirsPf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) dirsTy dirsLhs
  let ty := mkAppN (mkConst ``DirChunkOk)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC]
  let val := mkAppN (mkConst ``DirChunkOk.mk)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC, lenPf, dirsPf]
  let _ := lenRhs
  let _ := dirsRhs
  addThm chkNm ty val

/-- Compose `[chk_0, ..., chk_{K-1}]` into `imgNm.chain`, `imgNm.hostOf`, and `imgNm.loaded`. -/
def emitX64ChainImage (imgNm metaNm : Name) (rcE progE chunksE : Lean.Expr)
    (chkEs : Array Lean.Expr) (hprogE : Lean.Expr)
    (sortedPf? : Option Lean.Expr := none) : MetaM Unit := do
  let starts ← readStarts metaNm
  let dsEs ← exprListOf "chunk programs" chunksE
  unless dsEs.size == chkEs.size && dsEs.size + 1 == starts.size do
    throwError "x64_chain_image: chunk/proof count mismatch"
  let labelsC := mkConst (metaNm ++ `labels)
  let nLabelsC := mkConst (metaNm ++ `nLabels)
  let textC := mkConst (imgNm ++ `textNat)
  let lenC := mkConst (imgNm ++ `len)
  let entriesC := mkConst (imgNm ++ `entries)
  let entryHintsC := mkConst (metaNm ++ `entryHints)
  let (pcEnd, brEnd, liEnd) := starts[dsEs.size]!
  let natTy := mkConst ``Nat
  let progTy := mkConst ``_root_.Program
  let mut tailDs := mkApp (mkConst ``List.nil [.zero]) progTy
  let mut chainPf : Lean.Expr ← mkAppM ``And.intro
    #[mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy (lit pcEnd),
      ← mkAppM ``And.intro
        #[mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy (lit brEnd),
          mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy (lit liEnd)]]
  for revIdx in [0:dsEs.size] do
    let i := dsEs.size - 1 - revIdx
    let dsE := dsEs[i]!
    let chkE := chkEs[i]!
    let (pc0, br0, li0) := starts[i]!
    let (pc1, br1, li1) := starts[i + 1]!
    let chkTy ← whnf (← inferType chkE)
    unless chkTy.isAppOfArity ``DirChunkOk 13 do
      throwError "x64_chain_image: proof {i} is not a DirChunkOk"
    let hsE := chkTy.getArg! 5
    let symsE := chkTy.getArg! 12
    let pAnd ← mkAppM ``And.intro #[chkE, chainPf]
    let pLi := mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkConst ``Nat)
      (.lam `liMid (mkConst ``Nat) (mkAppN (mkConst ``And)
        #[mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE, hsE,
            lit pc0, lit pc1, lit br0, lit br1, lit li0, .bvar 0, symsE],
          mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
            lit pc1, lit pcEnd, lit br1, lit brEnd, .bvar 0, lit liEnd]]) .default)
      (lit li1) pAnd
    let pBr := mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkConst ``Nat)
      (.lam `brMid (mkConst ``Nat)
        (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
          (.lam `liMid (mkConst ``Nat) (mkAppN (mkConst ``And)
            #[mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE, hsE,
                lit pc0, lit pc1, lit br0, .bvar 1, lit li0, .bvar 0, symsE],
              mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
                lit pc1, lit pcEnd, .bvar 1, lit brEnd, .bvar 0, lit liEnd]]) .default))
        .default)
      (lit br1) pLi
    let pPc := mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkConst ``Nat)
      (.lam `pcMid (mkConst ``Nat)
        (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
          (.lam `brMid (mkConst ``Nat)
            (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
              (.lam `liMid (mkConst ``Nat) (mkAppN (mkConst ``And)
                #[mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE, hsE,
                    lit pc0, .bvar 2, lit br0, .bvar 1, lit li0, .bvar 0, symsE],
                  mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
                    .bvar 2, lit pcEnd, .bvar 1, lit brEnd, .bvar 0, lit liEnd]]) .default))
            .default))
        .default)
      (lit pc1) pBr
    let pSyms := mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkListTy (mkConst ``Nat))
      (.lam `syms (mkListTy (mkConst ``Nat))
        (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
          (.lam `pcMid (mkConst ``Nat)
            (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
              (.lam `brMid (mkConst ``Nat)
                (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
                  (.lam `liMid (mkConst ``Nat) (mkAppN (mkConst ``And)
                    #[mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE, hsE,
                        lit pc0, .bvar 2, lit br0, .bvar 1, lit li0, .bvar 0, .bvar 3],
                      mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
                        .bvar 2, lit pcEnd, .bvar 1, lit brEnd, .bvar 0, lit liEnd]]) .default))
                .default))
            .default))
        .default)
      symsE pPc
    let pHs := mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkListTy (mkConst ``Nat))
      (.lam `hs (mkListTy (mkConst ``Nat))
        (mkApp2 (mkConst ``Exists [.succ .zero]) (mkListTy (mkConst ``Nat))
          (.lam `syms (mkListTy (mkConst ``Nat))
            (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
              (.lam `pcMid (mkConst ``Nat)
                (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
                  (.lam `brMid (mkConst ``Nat)
                    (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat)
                      (.lam `liMid (mkConst ``Nat) (mkAppN (mkConst ``And)
                        #[mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE,
                            .bvar 4, lit pc0, .bvar 2, lit br0, .bvar 1, lit li0, .bvar 0,
                            .bvar 3],
                          mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
                            .bvar 2, lit pcEnd, .bvar 1, lit brEnd, .bvar 0, lit liEnd]])
                        .default))
                    .default))
                .default))
            .default))
        .default)
      hsE pSyms
    chainPf := pHs
    tailDs := mkApp3 (mkConst ``List.cons [.zero]) progTy dsE tailDs
  let chainNm := imgNm ++ `chain
  let chainTy := mkAppN (mkConst ``DirChainOk)
    #[rcE, labelsC, nLabelsC, textC, chunksE, lit 0, lenC, lit 0, lit brEnd, lit 1,
      mkApp2 (mkConst ``Nat.add) nLabelsC (lit 1)]
  addThm chainNm chainTy chainPf
  let hsh := mkConst (imgNm ++ `shift_ok)
  let hlen := mkConst (imgNm ++ `len_lt)
  let hsorted := sortedPf?.getD (mkConst (metaNm ++ `sorted))
  let hostE := mkAppN (mkConst ``x64V2HostOfChain)
    #[rcE, progE, chunksE, labelsC, nLabelsC, textC, lenC, lit brEnd, entriesC, entryHintsC,
      hprogE, hsh, hlen, hsorted, mkConst (metaNm ++ `entriesOk),
      mkConst (metaNm ++ `entryNamesOk), mkConst chainNm]
  let loadedE := mkAppN (mkConst ``checkImage_hostsImage_of_chain)
    #[rcE, progE, chunksE, labelsC, nLabelsC, textC, lenC, lit brEnd, entriesC, entryHintsC,
      hprogE, hsh, hlen, hsorted, mkConst (metaNm ++ `entriesOk),
      mkConst (metaNm ++ `entryNamesOk), mkConst chainNm]
  addNoncomputableDef (imgNm ++ `hostOf)
    (.forallE `base (mkConst ``Int64) (mkConst ``_root_.Host) .default) hostE
  addThm (imgNm ++ `loaded) (← instantiateMVars (← inferType loadedE)) loadedE

/-- `x64_native_image img := prog exports gs` (optionally `(rc := choices)` before `:=`) emits
the image literal `img : CodeImage` of the closed x86-64 program `prog` with entry table `gs`,
and the kernel-checked facts `img.check`, `img.valid`, `img.hostOf`, `img.loaded` (see the
module docstring). Nothing is trusted: the kernel validates the literal with `checkImage`. -/
scoped syntax "x64_native_image " ident ("(" &"rc" " := " term ")")? " := " term
  " exports " term : command

scoped elab_rules : command
  | `(x64_native_image $name:ident $[(rc := $rc?)]? := $prog exports $gs) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      let gsE ← Term.elabTermEnsuringType gs (mkListTy (mkConst ``String))
      Term.synthesizeSyntheticMVarsNoPostponing
      emitX64NativeImage declNm rcE progE (← instantiateMVars gsE)

/-- Pass 1 shard command: `x64_sketch_shard sk [(rc := ...)] [(br0 := ...)] := ds`. -/
scoped syntax "x64_sketch_shard " ident ("(" &"rc" " := " term ")")?
  ("(" &"br0" " := " num ")")? " := " term : command

scoped elab_rules : command
  | `(x64_sketch_shard $name:ident $[(rc := $rc?)]? $[(br0 := $br0?)]? := $prog) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      let br0 := match br0? with | some n => n.getNat | none => 0
      emitX64SketchShard declNm rcE progE br0

/-- Global layout/tree builder: `x64_img_meta m := sks exports gs [(sortSlices := k)] ...`. -/
scoped syntax "x64_img_meta " ident " := " term " exports " term:max
  ("(" &"sortSlices" " := " num ")")? (&" deferSorted")? : command

scoped elab_rules : command
  | `(x64_img_meta $name:ident := $sks exports $gs $[(sortSlices := $k?)]?
        $[deferSorted%$def?]?) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    liftTermElabM do
      let sksE ← Term.elabTermEnsuringType sks (mkListTy (mkConst ``X64ChunkSketch))
      let gsE ← Term.elabTermEnsuringType gs (mkListTy (mkConst ``String))
      Term.synthesizeSyntheticMVarsNoPostponing
      let slices := match k? with | some k => k.getNat | none => 1
      emitX64ImgMeta declNm (← instantiateMVars sksE) (← instantiateMVars gsE) slices def?.isNone

/-- Independent `sortedFrom` slice theorem: `x64_sorted_shard s := m at i of total`. -/
scoped syntax "x64_sorted_shard " ident " := " ident " at " num " of " num : command

scoped elab_rules : command
  | `(x64_sorted_shard $name:ident := $metaId at $idx of $total) => do
    let thmNm := (← getCurrNamespace) ++ name.getId
    let metaLenNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `len))
    liftTermElabM do
      emitX64SortedShard thmNm metaLenNm.getPrefix idx.getNat total.getNat

/-- Compose `x64_sorted_shard` proofs: `x64_chain_sorted thm := m with [s0, ...]`. -/
scoped syntax "x64_chain_sorted " ident " := " ident " with " "[" term,* "]" : command

scoped elab_rules : command
  | `(x64_chain_sorted $name:ident := $metaId with [$shards,*]) => do
    let thmNm := (← getCurrNamespace) ++ name.getId
    let metaLenNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `len))
    liftTermElabM do
      let mut shardEs : Array Lean.Expr := #[]
      for s in shards.getElems do
        shardEs := shardEs.push (← instantiateMVars (← Term.elabTerm s none))
      Term.synthesizeSyntheticMVarsNoPostponing
      emitX64ChainSorted thmNm metaLenNm.getPrefix shardEs

/-- Pass 2 shard command: `x64_encode_shard enc [(rc := ...)] := ds from m at i`. -/
scoped syntax "x64_encode_shard " ident ("(" &"rc" " := " term ")")?
  " := " term " from " ident " at " num : command

scoped elab_rules : command
  | `(x64_encode_shard $name:ident $[(rc := $rc?)]? := $prog from $metaId at $idx) => do
    let ns ← getCurrNamespace
    let encNm := ns ++ name.getId
    let metaLenNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `len))
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      emitX64EncodeShard encNm rcE progE metaLenNm.getPrefix idx.getNat

/-- Assemble computable `CodeImage`: `x64_img_lit img := m with encs exports gs`. -/
scoped syntax "x64_img_lit " ident " := " ident " with " term " exports " term : command

scoped elab_rules : command
  | `(x64_img_lit $name:ident := $metaId with $encs exports $gs) => do
    let ns ← getCurrNamespace
    let imgNm := ns ++ name.getId
    let metaNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `len))
    let metaBase := metaNm.getPrefix
    liftTermElabM do
      let encsE ← Term.elabTermEnsuringType encs (mkListTy (mkConst ``Nat))
      let gsE ← Term.elabTermEnsuringType gs (mkListTy (mkConst ``String))
      Term.synthesizeSyntheticMVarsNoPostponing
      emitX64ImgLit imgNm metaBase (← instantiateMVars encsE) (← instantiateMVars gsE)

/-- Pass 3 kernel shard: `x64_check_shard chk [(rc := ...)] := ds with enc on img using m at i`. -/
scoped syntax "x64_check_shard " ident ("(" &"rc" " := " term ")")?
  " := " term " with " ident " on " ident " using " ident " at " num : command

scoped elab_rules : command
  | `(x64_check_shard $name:ident $[(rc := $rc?)]? := $prog with $encId on $imgId
        using $metaId at $idx) => do
    let ns ← getCurrNamespace
    let chkNm := ns ++ name.getId
    let encLenNm ← liftCoreM <|
      Lean.resolveGlobalConstNoOverload (mkIdent (encId.getId ++ `rawNat))
    let imgTextNm ← liftCoreM <|
      Lean.resolveGlobalConstNoOverload (mkIdent (imgId.getId ++ `textNat))
    let metaLenNm ← liftCoreM <|
      Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `len))
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      emitX64CheckShard chkNm rcE progE encLenNm.getPrefix imgTextNm.getPrefix
        metaLenNm.getPrefix idx.getNat

/-- Chain `DirChunkOk` shards: `x64_chain_image img := prog from chunks with [c0, ...] ...`. -/
scoped syntax "x64_chain_image " ident ("(" &"rc" " := " term ")")?
  " := " term " from " term " with " "[" term,* "]" " using " ident
  ("(" &"sorted" " := " term ")")? " proof " term : command

scoped elab_rules : command
  | `(x64_chain_image $imgId $[(rc := $rc?)]? := $prog from $chunks with [$chks,*]
        using $metaId $[(sorted := $sorted?)]? proof $hprog) => do
    let imgNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload imgId
    let metaLenNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `len))
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      let chunksE ← Term.elabTermEnsuringType chunks (mkListTy (mkConst ``_root_.Program))
      let mut chkEs : Array Lean.Expr := #[]
      for c in chks.getElems do
        chkEs := chkEs.push (← instantiateMVars (← Term.elabTerm c none))
      let sortedPf? ← sorted?.mapM fun s => do
        instantiateMVars (← Term.elabTerm s none)
      let hprogE ← Term.elabTerm hprog none
      Term.synthesizeSyntheticMVarsNoPostponing
      emitX64ChainImage imgNm metaLenNm.getPrefix rcE progE (← instantiateMVars chunksE)
        chkEs (← instantiateMVars hprogE) sortedPf?

end

end LeanQbe.T.Amd64.AsmV2.ImageCheck

end
