module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public meta import Lean
public meta import LeanQbe.T.Amd64.AsmV2.ImageCheck
public meta import LeanQbe.T.AsmV2.ImageCheckElabCore

/-!
# `x64_native_image` & Sharded Image Elaborators (`Amd64.AsmV2.ImageCheckElab`)

`x64_native_image img := prog exports ["f", "g"]` turns a closed Kraken x86-64 program term into
a kernel-validated code image, with **zero** `unsafe`, **zero** compiled evaluation of `prog`, and
**zero** trusted assembler: every number it computes is untrusted and is accepted only because
the kernel evaluates `checkImage` on the result.

Also provides composable sharded elaboration commands (`x64_sketch_shard`, `x64_img_meta`,
`x64_sorted_shard`, `x64_chain_sorted`, `x64_encode_shard`, `x64_img_lit`, `x64_check_shard`,
`x64_chain_image`) and the one-shot auto-sharded `x64_auto_chain_image` command backed by
`LeanQbe.T.AsmV2.ImageCheckElabCore`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2.ImageCheck

/-! ## 0. Pure Core Proof Combinators for `x64_auto_chain_image` -/

/-- Base case for sharded `List.flatten` membership proofs (`<= std3`). -/
theorem x64AutoChain_forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

/-- Inductive step for sharded `List.flatten` membership proofs (`<= std3`). -/
theorem x64AutoChain_forall_mem_cons {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x :=
  fun _ h => match List.mem_cons.mp h with
    | .inl rfl => ha
    | .inr h' => has _ h'

/-- Transport a `Bool` predicate along a sharded `List.flatten` equality (`<= std3`). -/
theorem x64AutoChain_bool_pred_of_eq {α : Type} (p : α → Bool) {a b : α}
    (heq : a = b) (hb : p b = true) : p a = true :=
  heq ▸ hb

/-- Transport an equality `f b = p` across `a = b` (`<= std3`, `Type 1 → Type`). -/
theorem x64AutoChain_eq_of_fn_eq {α : Type 1} {β : Type} (f : α → β) {a b : α} {p : β}
    (hab : a = b) (hp : f b = p) : f a = p :=
  hab ▸ hp

/-- Grouped-chunk step: `a = b ++ c` and `c = tail.flatten` yield `a = (b :: tail).flatten`
(`<= std3`). -/
theorem x64AutoChain_append_cons_flatten {α : Type} {a b c : List α} {tail : List (List α)}
    (hab : a = b ++ c) (hc : c = tail.flatten) : a = (b :: tail).flatten := by
  rw [hab, hc, List.flatten_cons]

/-- Single-chunk split step: `a = b ++ c`, `b = slices.flatten`, `c = tail.flatten` yield
`a = (slices ++ tail).flatten` (`<= std3`). -/
theorem x64AutoChain_cons_split_flatten {α : Type} {a b c : List α} {slices tail : List (List α)}
    (hab : a = b ++ c) (hb : b = slices.flatten) (hc : c = tail.flatten) :
    a = (slices ++ tail).flatten := by
  rw [hab, hb, hc, List.flatten_append]

private theorem x64AutoChain_drop_take_append_drop {α : Type} (l : List α) (s k : Nat) :
    (l.drop s).take k ++ l.drop (s + k) = l.drop s := by
  rw [show l.drop (s + k) = (l.drop s).drop k by rw [List.drop_drop, Nat.add_comm],
    List.take_append_drop]

/-- Step lemma for contiguous `List.drop`/`List.take` slice chains (`<= std3`). -/
theorem x64AutoChain_slice_cons_eq {α : Type} {l rest : List α} {s k : Nat}
    (h : l.drop (s + k) = rest) : l.drop s = (l.drop s).take k ++ rest := by
  rw [← h, x64AutoChain_drop_take_append_drop]

/-- Base lemma for contiguous `List.drop` slice chains (`<= std3`). -/
theorem x64AutoChain_slice_last_eq {α : Type} (l : List α) (s : Nat) :
    l.drop s = l.drop s ++ [] :=
  (List.append_nil _).symm

meta section

open Lean Meta Elab Command
open LeanQbe.T.Native LeanQbe.T.AsmV2.ImageCheckElabCore

/-- One directive of the program, as laid out by the elaborator. -/
structure X64SketchItem where
  kind : Nat
  isInstr : Bool
  pc : Nat
  br : Nat
  len : Nat
  val : Nat
  name : String
  ins : Lean.Expr
  deriving Inhabited

/-- Pass 1: reduce `dirSketch` on every directive and lay the program out from `(pc0, br0)`. -/
def sketchProgram (rcE progE : Lean.Expr) (pc0 : Nat := 0) (br0 : Nat := 0) :
    MetaM (Array X64SketchItem × Nat × Nat) := do
  let rawDs ← exprListOf "x64_native_image" "program" progE
  let mut ds : Array Lean.Expr := Array.mkEmpty rawDs.size
  let mut needIdx : Array Nat := #[]
  let mut needEs : Array Lean.Expr := #[]
  for i in [0:rawDs.size] do
    let d0 := rawDs[i]!.consumeMData
    ds := ds.push d0
    unless d0.isAppOfArity ``Kraken.Directive.label 3 ||
        d0.isAppOfArity ``Kraken.Directive.instr 3 do
      needIdx := needIdx.push i
      needEs := needEs.push d0
  if !needEs.isEmpty then
    let reduced ← parKwhnfBatch "x64_native_image" needEs
    for k in [0:needIdx.size] do
      ds := ds.set! needIdx[k]! reduced[k]!
  let isAllRel32 := rcE.consumeMData.isConstOf ``LeanQbe.T.Asm.RelaxChoices.allRel32
  if isAllRel32 then
    let mut skIdx : Array Nat := #[]
    let mut skReqs : Array Lean.Expr := #[]
    for i in [0:ds.size] do
      let d := ds[i]!
      unless d.isAppOfArity ``Kraken.Directive.label 3 do
        skIdx := skIdx.push i
        skReqs := skReqs.push (mkApp3 (mkConst ``dirSketch) rcE (lit 0) d)
    let skRes ← parKwhnfBatch "x64_native_image" skReqs
    let mut skVals : Array Nat := Array.replicate ds.size 0
    let mut tgtIdx : Array Nat := #[]
    let mut tgtReqs : Array Lean.Expr := #[]
    for k in [0:skIdx.size] do
      let i := skIdx[k]!
      let sk ← natOf "x64_native_image" "directive summary" skRes[k]!
      skVals := skVals.set! i sk
      let kind := sk % 8
      if kind == 3 || kind == 4 || kind == 5 then
        let d := ds[i]!
        let ins := if d.isAppOfArity ``Kraken.Directive.instr 3 then d.getArg! 2 else default
        tgtIdx := tgtIdx.push i
        tgtReqs := tgtReqs.push
          (mkApp (mkConst (if kind == 5 then ``ripLabel else ``instrTarget)) ins)
    let tgtRes ← parKwhnfBatch "x64_native_image" tgtReqs
    let mut tgtMap : Std.HashMap Nat Lean.Expr := {}
    for k in [0:tgtIdx.size] do
      tgtMap := tgtMap.insert tgtIdx[k]! tgtRes[k]!
    let mut items : Array X64SketchItem := Array.mkEmpty ds.size
    let mut pc := pc0
    let mut br := br0
    for i in [0:ds.size] do
      let d := ds[i]!
      let sk := skVals[i]!
      let kind := sk % 8
      let v := sk / 8
      let isInstr := d.isAppOfArity ``Kraken.Directive.instr 3
      let ins := if isInstr then d.getArg! 2 else default
      if kind == 0 then
        unless d.isAppOfArity ``Kraken.Directive.label 3 do
          throwError "x64_native_image: malformed label directive{indentExpr d}"
        let name ← strOfExpr "x64_native_image" "label name" (d.getArg! 2)
        items := items.push { kind, isInstr, pc, br, len := 0, val := 0, name, ins }
      else if kind == 1 || kind == 2 then
        let (len, val) := unpackBytes v
        items := items.push { kind, isInstr, pc, br, len, val, name := "", ins }
        pc := pc + len
        if kind == 2 then br := br + 1
      else if kind == 3 || kind == 4 || kind == 5 then
        let t := tgtMap[i]!
        unless t.isAppOfArity ``Option.some 2 do
          throwError "x64_native_image: cannot find the label referenced by{indentExpr d}"
        let name ← strOfExpr "x64_native_image" "referenced label" (t.getArg! 1)
        items := items.push { kind, isInstr, pc, br, len := v, val := 0, name, ins }
        pc := pc + v
        if kind == 3 then br := br + 1
      else
        throwError "x64_native_image: directive {items.size} is not encodable:{indentExpr d}"
    return (items, pc, br)
  let mut items : Array X64SketchItem := Array.mkEmpty ds.size
  let mut pc := pc0
  let mut br := br0
  for d in ds do
    Core.checkSystem "x64_native_image"
    let isInstr := d.isAppOfArity ``Kraken.Directive.instr 3
    let ins := if isInstr then d.getArg! 2 else default
    if d.isAppOfArity ``Kraken.Directive.label 3 then
      let name ← strOfExpr "x64_native_image" "label name" (d.getArg! 2)
      items := items.push { kind := 0, isInstr, pc, br, len := 0, val := 0, name, ins }
    else
      let sk ← natOf "x64_native_image" "directive summary"
        (mkApp3 (mkConst ``dirSketch) rcE (lit br) d)
      let kind := sk % 8
      let v := sk / 8
      if kind == 0 then
        throwError "x64_native_image: malformed label directive{indentExpr d}"
      else if kind == 1 || kind == 2 then
        let (len, val) := unpackBytes v
        items := items.push { kind, isInstr, pc, br, len, val, name := "", ins }
        pc := pc + len
        if kind == 2 then br := br + 1
      else if kind == 3 || kind == 4 || kind == 5 then
        let t ← kwhnf "x64_native_image"
          (mkApp (mkConst (if kind == 5 then ``ripLabel else ``instrTarget)) ins)
        unless t.isAppOfArity ``Option.some 2 do
          throwError "x64_native_image: cannot find the label referenced by{indentExpr d}"
        let name ← strOfExpr "x64_native_image" "referenced label" (t.getArg! 1)
        items := items.push { kind, isInstr, pc, br, len := v, val := 0, name, ins }
        pc := pc + v
        if kind == 3 then br := br + 1
      else
        throwError "x64_native_image: directive {items.size} is not encodable:{indentExpr d}"
  return (items, pc, br)

/-- Pack a `List Nat` of 32-bit indices into chained 256-entry `unpackNat32Onto` `Nat` chunks. -/
private def mkPackedNat32List (ns : List Nat) : Lean.Expr :=
  if ns.isEmpty then mkListNil (mkConst ``Nat)
  else if ns.any (· ≥ (1 <<< 32)) then mkNatList ns
  else Id.run do
    let arr := ns.toArray
    let nChunks := (arr.size + 255) / 256
    let mut acc := mkListNil (mkConst ``Nat)
    for revIdx in [0:nChunks] do
      let ci := nChunks - 1 - revIdx
      let lo := ci * 256
      let hi := min (lo + 256) arr.size
      let cnt := hi - lo
      let mut packed : Nat := 0
      for k in [0:cnt] do
        packed := packed ||| (arr[lo + k]! <<< (32 * k))
      acc := mkApp3 (mkConst ``unpackNat32Onto) (lit cnt) (lit packed) acc
    return acc

/-- Path-indexed `LabelTree` literal over 32-label `LabelBlock`s `bs` (`k` at index `k + 1`). -/
private partial def mkTree (bs : Array Lean.Expr) (d b : Nat) : Lean.Expr :=
  let idx := b + (1 <<< d)
  if idx > bs.size then mkConst ``LabelTree.leaf
  else mkApp3 (mkConst ``LabelTree.node) (mkTree bs (d + 1) b) bs[idx - 1]!
    (mkTree bs (d + 1) idx)

private def isPureAsciiStr (s : String) : Bool := Id.run do
  let ba := s.toByteArray
  for i in [0:ba.size] do
    if ba[i]!.toNat ≥ 128 then return false
  return true

private def buildLabelTreeAndEntries (labels : Array (String × Nat))
    (idxOf : Std.HashMap String Nat) (globals : List String) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Array (String × Nat) × Array Nat) := do
  let nL := labels.size
  unless nL < (1 <<< 32) do
    throwError "x64_native_image: label count {nL} exceeds 32-bit packed rank limit"
  let keys := labels.map fun p => labelKey p.1
  let order := (Array.range nL).qsort (fun i j => keys[i]! < keys[j]!)
  let mut rank : Array Nat := Array.replicate nL 0
  for r in [0:nL] do
    rank := rank.set! order[r]! (r + 1)
  let nBlocks := (nL + 31) / 32
  let emptyStrE := mkStrLit ""
  let mut blockEs : Array Lean.Expr := Array.mkEmpty nBlocks
  for bi in [0:nBlocks] do
    let mut allAscii := true
    let mut allOff32 := true
    let mut maxBytes : Nat := 0
    for si in [0:32] do
      let idx := bi * 32 + si
      if idx < nL then
        let (nm, off) := labels[idx]!
        unless off < (1 <<< 64) do
          throwError "x64_native_image: label '{nm}' offset {off} exceeds 64 bits"
        if !isPureAsciiStr nm then allAscii := false
        if off ≥ (1 <<< 32) then allOff32 := false
        let bsz := nm.toByteArray.size
        if bsz > maxBytes then maxBytes := bsz
    if allAscii then
      let offBits := if allOff32 then 32 else 64
      let keyBits := 8 * (maxBytes + 1)
      let mut infos : Nat := 0
      let mut packedKeys : Nat := 0
      for si in [0:32] do
        let idx := bi * 32 + si
        if idx < nL then
          let (_, off) := labels[idx]!
          let recBits :=
            off ||| (rank[idx]! <<< offBits) ||| ((order[idx]! + 1) <<< (offBits + 32))
          infos := infos ||| (recBits <<< ((offBits + 64) * si))
          packedKeys := packedKeys ||| (keys[idx]! <<< (keyBits * si))
      blockEs := blockEs.push <| mkApp5 (mkConst ``LabelBlock.ascii)
        (lit offBits) (lit maxBytes) (lit keyBits) (lit infos) (lit packedKeys)
    else
      let mut infos : Nat := 0
      let mut loArgs : Array Lean.Expr := Array.mkEmpty 16
      let mut hiArgs : Array Lean.Expr := Array.mkEmpty 16
      for si in [0:32] do
        let idx := bi * 32 + si
        let strE ← if idx < nL then
          let (nm, off) := labels[idx]!
          let recBits := off ||| (rank[idx]! <<< 64) ||| ((order[idx]! + 1) <<< 96)
          infos := infos ||| (recBits <<< (128 * si))
          pure (mkStrLit nm)
        else
          pure emptyStrE
        if si < 16 then loArgs := loArgs.push strE else hiArgs := hiArgs.push strE
      let loE := mkAppN (mkConst ``LabelRaw16.mk) loArgs
      let hiE := mkAppN (mkConst ``LabelRaw16.mk) hiArgs
      blockEs := blockEs.push (mkApp3 (mkConst ``LabelBlock.raw32) (lit infos) loE hiE)
  let (entries, entryHints) ← resolveExportEntries "x64_native_image" "missing entry symbol"
    globals.toArray idxOf fun h => labels[h - 1]!.2
  return (mkTree blockEs 0 0, mkStrNatList entries, mkNatList entryHints.toList,
    entries, entryHints)

/-- Pass 2: resolve label references via `instrBytesAt` and collect bytes, hints, and syms. -/
private def encodePass2 (rcE : Lean.Expr) (items : Array X64SketchItem)
    (labels : Array (String × Nat)) (idxOf : Std.HashMap String Nat)
    (totalBytes startLi : Nat) (pcBase : Nat := 0) (brBase : Nat := 0) :
    MetaM (ByteArray × Array Nat × List Nat × Nat) := do
  let mut encIdx : Array Nat := #[]
  let mut encHs : Array Nat := #[]
  let mut encReqs : Array Lean.Expr := #[]
  for i in [0:items.size] do
    let it := items[i]!
    if it.kind ≥ 3 then
      let some h := idxOf[it.name]?
        | throwError "x64_native_image: undefined label '{it.name}'"
      encIdx := encIdx.push i
      encHs := encHs.push h
      encReqs := encReqs.push (mkApp5 (mkConst ``instrBytesAt) rcE
        (lit labels[h - 1]!.2) (lit (pcBase + it.pc)) (lit (brBase + it.br)) it.ins)
  let encRes ← parKwhnfBatch "x64_native_image" encReqs
  let mut encMap : Std.HashMap Nat (Nat × Nat) := {}
  for k in [0:encIdx.size] do
    let v ← natOf "x64_native_image" "instruction bytes" encRes[k]!
    encMap := encMap.insert encIdx[k]! (encHs[k]!, v)
  let mut text := ByteArray.emptyWithCapacity totalBytes
  let mut hints : Array Nat := #[]
  let mut syms : List Nat := []
  let mut li := startLi
  for i in [0:items.size] do
    let it := items[i]!
    let mut val := it.val
    if it.kind == 0 then
      syms := li :: syms
      li := li + 1
    else if it.kind ≥ 3 then
      let (h, v) := encMap[i]!
      let (len, val') := unpackBytes v
      unless v != 0 && len == it.len do
        throwError "x64_native_image: cannot encode the reference to '{it.name}' at byte \
          {pcBase + it.pc}"
      val := val'
      hints := hints.push h
      if it.kind != 5 then syms := h :: syms
    else if it.isInstr then
      hints := hints.push 0
    for j in [0:it.len] do
      text := text.push (UInt8.ofNat ((val >>> (8 * j)) % 256))
  unless text.size == totalBytes do
    throwError "x64_native_image: internal layout error"
  return (text, hints, syms, li)

private def emitX64HostAndLoaded (declNm : Name) (hostE loadedE : Lean.Expr) : MetaM Unit := do
  addDef (declNm ++ `hostOf)
    (.forallE `base (mkConst ``Int64) (mkConst ``_root_.Host) .default) hostE false
  addThm (declNm ++ `loaded) loadedE

/-- Core of `x64_native_image`: build the literal and witness for `progE` and emit all
declarations under `declNm`. -/
def emitX64NativeImage (declNm : Name) (rcE progE exportsE : Lean.Expr) : MetaM Unit := do
  let globals ← strListOf "x64_native_image" exportsE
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
  let pairTy := mkPairTy (mkConst ``String) (mkConst ``Nat)
  let entriesTy := mkListTy pairTy
  let witnessE := mkApp5 (mkConst ``ImageWitness.mk) treeE (lit labels.size)
    (mkPackedNat32List hints.toList) entryHintsE
    (mkPackedNat32List (syms ++ entryHints.toList))
  let textNm := declNm ++ `textNat
  let lenNm := declNm ++ `len
  let entriesNm := declNm ++ `entries
  let witnessNm := declNm ++ `witness
  let checkNm := declNm ++ `check
  let resTy := mkApp (mkConst ``Option [.zero]) entriesTy
  let checkLhs := mkApp6 (mkConst ``checkImage) rcE progE (mkConst witnessNm) (mkConst textNm)
    (mkConst lenNm) (mkConst entriesNm)
  let checkRhs := mkApp2 (mkConst ``Option.some [.zero]) entriesTy
    (mkApp (mkConst ``ImageWitness.expected) (mkConst witnessNm))
  addDef witnessNm (mkConst ``ImageWitness) witnessE false (expose := false)
  emitCodeImageDecls (mkConst ``NativeArch.x86_64) declNm (encodeByteArray text) total entriesE
    exportsE
  addEqThm checkNm resTy checkLhs checkRhs
  let hostArgs := #[rcE, progE, mkConst witnessNm, mkConst textNm, mkConst lenNm,
    mkConst entriesNm, mkConst checkNm]
  emitX64HostAndLoaded declNm (mkAppN (mkConst ``x64V2HostOfCheck) hostArgs)
    (mkAppN (mkConst ``checkImage_hostsImage) hostArgs)

/-! ## Sharded Image Elaboration Commands -/

private def elabRc? (rc? : Option Term) : TermElabM Lean.Expr := do
  match rc? with
  | some rc => elabChecked rc (mkConst ``LeanQbe.T.Asm.RelaxChoices)
  | none => pure (mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32)

private def elabProg (prog : Term) : TermElabM Lean.Expr :=
  elabChecked prog (mkConst ``Kraken.X64.Program)

private def readSketchExpr (e : Lean.Expr) : MetaM (Nat × Nat × Array (String × Nat)) := do
  if let .const skNm [] := e.consumeMData then
    if let some payload ← readSynMeta? skNm then
      let lines := splitLinesExact payload
      unless lines.size ≥ 1 do
        throwError "x64_img_meta: empty sketch metadata for '{skNm}'"
      let hdr := (lines[0]!.splitOn "\t").toArray
      unless hdr.size == 3 do
        throwError "x64_img_meta: malformed sketch metadata header for '{skNm}'"
      let byteLen ← natFromHex "x64_img_meta" "byteLen" hdr[0]!
      let brCount ← natFromHex "x64_img_meta" "brCount" hdr[1]!
      let nLbls ← natFromHex "x64_img_meta" "label count" hdr[2]!
      let lblLines := lines.extract 1 lines.size
      unless lblLines.size == nLbls do
        throwError "x64_img_meta: sketch label count mismatch for '{skNm}'"
      let lbls ← decodeStrNatLines "x64_img_meta" "sketch labels" lblLines
      return (byteLen, brCount, lbls)
  let w ← kwhnf "x64_img_meta" e
  unless w.isAppOfArity ``X64ChunkSketch.mk 3 do
    throwError "x64_img_meta: expected X64ChunkSketch.mk, got{indentExpr w}"
  return (← natOf "x64_img_meta" "byteLen" (w.getArg! 0),
    ← natOf "x64_img_meta" "brCount" (w.getArg! 1),
    ← readStrNatList "x64_img_meta" "sketch labels" (w.getArg! 2))

private def decodeAsciiKeyMeta (maxBytes k : Nat) : String := Id.run do
  let mut ba := ByteArray.emptyWithCapacity maxBytes
  let mut cur := k
  for _ in [0:maxBytes] do
    if cur ≤ 1 then break
    ba := ba.push (UInt8.ofNat (cur % 128))
    cur := cur >>> 8
  return String.fromUTF8! ba

private def natArgFast (what : String) (e : Lean.Expr) : MetaM Nat := do
  match e.consumeMData with
  | .lit (.natVal n) => pure n
  | x => natOf "x64_encode_shard" what x

private partial def collectTreeLabels (e : Lean.Expr) (d b : Nat)
    (out : Array (Nat × String × Nat)) : MetaM (Array (Nat × String × Nat)) := do
  Core.checkSystem "x64_encode_shard"
  let cur := e.consumeMData
  if cur.isAppOfArity ``LabelTree.leaf 0 then return out
  unless cur.isAppOfArity ``LabelTree.node 3 do
    let w ← kwhnf "x64_encode_shard" cur
    if w.isAppOfArity ``LabelTree.leaf 0 then return out
    unless w.isAppOfArity ``LabelTree.node 3 do
      throwError "x64_encode_shard: malformed LabelTree node{indentExpr w}"
    return (← collectTreeLabels w d b out)
  let blkIdx := b + (1 <<< d)
  let blk := (cur.getArg! 1).consumeMData
  let mut out ← collectTreeLabels (cur.getArg! 0) (d + 1) b out
  if blk.isAppOfArity ``LabelBlock.ascii 5 then
    let args := blk.getAppArgs
    let offBits ← natArgFast "block offBits" args[0]!
    let maxBytes ← natArgFast "block maxBytes" args[1]!
    let keyBits ← natArgFast "block keyBits" args[2]!
    let infos ← natArgFast "block infos" args[3]!
    let keys ← natArgFast "block keys" args[4]!
    let keyMask := 1 <<< keyBits
    for si in [0:32] do
      let w := infos >>> ((offBits + 64) * si)
      if (w >>> (offBits + 32)) % (1 <<< 32) != 0 then
        let idx := (blkIdx - 1) * 32 + si + 1
        let k := (keys >>> (keyBits * si)) % keyMask
        out := out.push (idx, decodeAsciiKeyMeta maxBytes k, w % (1 <<< offBits))
  else if blk.isAppOfArity ``LabelBlock.raw32 3 then
    let args := blk.getAppArgs
    let infos ← natArgFast "block infos" args[0]!
    let lo := args[1]!.consumeMData
    let hi := args[2]!.consumeMData
    unless lo.isAppOfArity ``LabelRaw16.mk 16 && hi.isAppOfArity ``LabelRaw16.mk 16 do
      throwError "x64_encode_shard: malformed LabelRaw16 in{indentExpr blk}"
    let loArgs := lo.getAppArgs
    let hiArgs := hi.getAppArgs
    for si in [0:32] do
      let w := infos >>> (128 * si)
      let sorted := (w >>> 96) % (1 <<< 32)
      if sorted != 0 then
        let idx := (blkIdx - 1) * 32 + si + 1
        let off := w % (1 <<< 64)
        let strArg := if si < 16 then loArgs[si]! else hiArgs[si - 16]!
        let name ← match strArg.consumeMData with
          | .lit (.strVal s) => pure s
          | x => strOfExpr "x64_encode_shard" "label name" x
        out := out.push (idx, name, off)
  else
    throwError "x64_encode_shard: malformed LabelBlock{indentExpr blk}"
  collectTreeLabels (cur.getArg! 2) (d + 1) blkIdx out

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

private def foldSortedSlices (labelsC : Lean.Expr)
    (slices : Array (Nat × Nat × Lean.Expr × Lean.Expr)) : Lean.Expr := Id.run do
  let mut accPf := slices[slices.size - 1]!.2.2.2
  let mut accLen := slices[slices.size - 1]!.2.1
  for revIdx in [1:slices.size] do
    let j := slices.size - 1 - revIdx
    let (rj, fj, prevj, pfj) := slices[j]!
    let hfPos := mkApp (mkConst ``Nat.zero_lt_succ) (lit (fj - 1))
    accPf := mkAppN (mkConst ``sortedFrom_add_of)
      #[labelsC, lit fj, lit accLen, hfPos, lit rj, prevj, pfj, accPf]
    accLen := fj + accLen
  return accPf

private def proveSortedSliced (labelsC : Lean.Expr) (nL slices : Nat) : MetaM Lean.Expr := do
  let boolTy := mkConst ``Bool
  let bounds := sortedSliceBounds nL slices
  let s := bounds.size
  if s ≤ 1 || nL == 0 then
    return mkEqRefl boolTy (mkApp4 (mkConst ``sortedFrom) labelsC (lit nL) (lit 1) (lit 0))
  let mut slicePfs := Array.mkEmpty s
  for j in [0:s] do
    let (rj, fj) := bounds[j]!
    let prevj := if j == 0 then lit 0 else mkApp2 (mkConst ``sortedLastKey) labelsC (lit (rj - 1))
    let pfj := mkEqRefl boolTy (mkApp4 (mkConst ``sortedFrom) labelsC (lit fj) (lit rj) prevj)
    slicePfs := slicePfs.push (rj, fj, prevj, pfj)
  return foldSortedSlices labelsC slicePfs

/-- Emit `skNm : X64ChunkSketch` (unexposed, with compiled `_synMeta`) for Pass 1 on `ds`. -/
def emitX64SketchShard (declNm : Name) (rcE progE : Lean.Expr) (br0 : Nat := 0) :
    MetaM Unit := do
  let (items, byteLen, brEnd) ← sketchProgram rcE progE 0 br0
  let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
  let brCount := brEnd - br0
  let skVal := mkApp3 (mkConst ``X64ChunkSketch.mk) (lit byteLen) (lit brCount)
    (mkStrNatList lbls)
  addDef declNm (mkConst ``X64ChunkSketch) skVal false (expose := false)
  let hdr := s!"{natToHex byteLen}\t{natToHex brCount}\t{natToHex lbls.size}"
  emitSynMeta declNm (String.intercalate "\n" (hdr :: encodeStrNatLines lbls))

/-- Core metadata builder from precomputed `(byteLen, brCount, labels)` chunk sketches. -/
def emitX64ImgMetaFromSketches (metaNm : Name) (sketches : Array (Nat × Nat × Array (String × Nat)))
    (exportsE : Lean.Expr) (sortSlices : Nat := 1) (emitSorted : Bool := true)
    (exposeMeta : Bool := true) (emitStarts : Bool := true) :
    MetaM (Array (String × Nat) × Std.HashMap String Nat × Array (Nat × Nat × Nat)) := do
  let globals ← strListOf "x64_img_meta" exportsE
  let mut labels : Array (String × Nat) := #[]
  let mut idxOf : Std.HashMap String Nat := {}
  let mut starts : Array (Nat × Nat × Nat) := #[(0, 0, 1)]
  let mut pc := 0
  let mut br := 0
  let mut li := 1
  for (byteLen, brCount, chunkLbls) in sketches do
    Core.checkSystem "x64_img_meta"
    for (name, locPc) in chunkLbls do
      if idxOf.contains name then throwError "x64_img_meta: duplicate label '{name}'"
      labels := labels.push (name, pc + locPc)
      idxOf := idxOf.insert name labels.size
    pc := pc + byteLen
    br := br + brCount
    li := li + chunkLbls.size
    starts := starts.push (pc, br, li)
  let (treeE, entriesE, entryHintsE, _, _) ← buildLabelTreeAndEntries labels idxOf globals
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let (labelsNm, nLabelsNm, entryHintsNm) :=
    (metaNm ++ `labels, metaNm ++ `nLabels, metaNm ++ `entryHints)
  let (entriesNm, startsNm) := (metaNm ++ `entries, metaNm ++ `starts)
  addDef labelsNm (mkConst ``LabelTree) treeE false (expose := exposeMeta)
  addDef nLabelsNm natTy (lit labels.size) false (expose := exposeMeta)
  addDef (metaNm ++ `len) natTy (lit pc) false (expose := exposeMeta)
  addDef entriesNm (mkListTy pairTy) entriesE true
  addDef entryHintsNm (mkListTy natTy) entryHintsE false (expose := false)
  if emitStarts then
    let startsElemTy := mkPairTy natTy (mkPairTy natTy natTy)
    let startsE := mkListExpr startsElemTy <| starts.toList.map fun (p, b, l) =>
      mkPair natTy (mkPairTy natTy natTy) (lit p) (mkPair natTy natTy (lit b) (lit l))
    addDef startsNm (mkListTy startsElemTy) startsE false (expose := false)
    emitSynMeta startsNm (encodeNatTriples starts)
  let (labelsC, nLabelsC, entriesC, entryHintsC) :=
    (mkConst labelsNm, mkConst nLabelsNm, mkConst entriesNm, mkConst entryHintsNm)
  if emitSorted then
    let sortedTy := mkEqProp (mkConst ``Bool)
      (mkApp4 (mkConst ``sortedFrom) labelsC nLabelsC (lit 1) (lit 0)) (mkConst ``Bool.true)
    addThm (metaNm ++ `sorted) (← proveSortedSliced labelsC labels.size sortSlices) (some sortedTy)
  addEqTrue (metaNm ++ `entriesOk)
    (mkApp4 (mkConst ``entriesOk) labelsC nLabelsC entriesC entryHintsC)
  addEqThm (metaNm ++ `entryNamesOk) (mkListTy pairTy)
    (mkApp2 (mkConst ``entryPairs) entriesC entryHintsC)
    (mkApp2 (mkConst ``ImageWitness.expectedOf) labelsC entryHintsC)
  return (labels, idxOf, starts)

/-- Build global label tree, entries, chunk start coordinates, and sortedness proof from `sks`. -/
def emitX64ImgMeta (metaNm : Name) (sksE exportsE : Lean.Expr) (sortSlices : Nat := 1)
    (emitSorted : Bool := true) : MetaM Unit := do
  let skEs ← exprListOf "x64_img_meta" "sketches" sksE
  let sketches ← skEs.mapM readSketchExpr
  discard <| emitX64ImgMetaFromSketches metaNm sketches exportsE sortSlices emitSorted

/-- Emit an independent `sortedFrom` slice theorem `thmNm` for `metaNm` (`idx` of `total`). -/
def emitX64SortedShard (thmNm metaNm : Name) (idx total : Nat) : MetaM Unit := do
  let nL ← natOf "x64_sorted_shard" "nLabels" (mkConst (metaNm ++ `nLabels))
  let labelsC := mkConst (metaNm ++ `labels)
  if nL == 0 then
    unless idx == 0 && total == 1 do
      throwError "x64_sorted_shard: empty label table requires `at 0 of 1` (got {idx} of {total})"
    addEqTrue thmNm (mkApp4 (mkConst ``sortedFrom) labelsC (lit 0) (lit 1) (lit 0))
    return
  unless 0 < total && total ≤ nL && idx < total do
    throwError "x64_sorted_shard: invalid slice {idx} of {total} for nLabels={nL}"
  let (rj, fj) := (sortedSliceBounds nL total)[idx]!
  let prevj := if idx == 0 then lit 0 else mkApp2 (mkConst ``sortedLastKey) labelsC (lit (rj - 1))
  addEqTrue thmNm (mkApp4 (mkConst ``sortedFrom) labelsC (lit fj) (lit rj) prevj)

/-- Compose adjacent `x64_sorted_shard` proofs into `thmNm : sortedFrom m.labels ... = true`. -/
def emitX64ChainSorted (thmNm metaNm : Name) (shardEs : Array Lean.Expr) : MetaM Unit := do
  let nL ← natOf "x64_chain_sorted" "nLabels" (mkConst (metaNm ++ `nLabels))
  let labelsC := mkConst (metaNm ++ `labels)
  let nLabelsC := mkConst (metaNm ++ `nLabels)
  let sortedTy := mkEqProp (mkConst ``Bool)
    (mkApp4 (mkConst ``sortedFrom) labelsC nLabelsC (lit 1) (lit 0)) (mkConst ``Bool.true)
  if nL == 0 then
    if shardEs.isEmpty then
      addEqTrue thmNm (mkApp4 (mkConst ``sortedFrom) labelsC nLabelsC (lit 1) (lit 0))
      return
    unless shardEs.size == 1 do
      throwError "x64_chain_sorted: expected at most 1 shard for nLabels=0"
    let sE := shardEs[0]!
    let sTy ← inferType sE
    unless (Kernel.isDefEq (← getEnv) {} sTy sortedTy) matches .ok true do
      throwError "x64_chain_sorted: shard type mismatch{indentExpr sTy}"
    addThm thmNm sE (some sortedTy)
    return
  if shardEs.isEmpty then
    throwError "x64_chain_sorted: expected at least one sorted shard"
  let env ← getEnv
  let mut slices : Array (Nat × Nat × Lean.Expr × Lean.Expr) := #[]
  let mut expR := 1
  for i in [0:shardEs.size] do
    Core.checkSystem "x64_chain_sorted"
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
    let fj ← natOf "x64_chain_sorted" s!"shard {i} len" (lhs.getArg! 1)
    let rj ← natOf "x64_chain_sorted" s!"shard {i} start" (lhs.getArg! 2)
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
  addThm thmNm (foldSortedSlices labelsC slices) (some sortedTy)

/-- Emit `encNm.{hints, syms}` directly from precomputed Pass-1 `items` and `(labels, idxOf)`,
returning `littleEndianByteArray text` without re-sketching or emitting dead `rawNat`. -/
def emitX64EncodeShardFromItems (encNm : Name) (rcE : Lean.Expr) (items : Array X64SketchItem)
    (labels : Array (String × Nat)) (idxOf : Std.HashMap String Nat)
    (range : (Nat × Nat × Nat) × (Nat × Nat × Nat)) (idx : Nat) : MetaM Nat := do
  let ((pc0, br0, li0), (pc1, _, li1)) := range
  let (text, hints, syms, liEnd) ←
    encodePass2 rcE items labels idxOf (pc1 - pc0) li0 (pcBase := pc0) (brBase := br0)
  unless liEnd == li1 do
    throwError "x64_encode_shard: chunk {idx} label count mismatch {liEnd} != {li1}"
  let natTy := mkConst ``Nat
  addDef (encNm ++ `hints) (mkListTy natTy) (mkPackedNat32List hints.toList) false (expose := false)
  addDef (encNm ++ `syms) (mkListTy natTy) (mkPackedNat32List syms) false (expose := false)
  return littleEndianByteArray text

/-- Emit `encNm.{rawNat, hints, syms}` for Pass 2 on chunk `idx` using `metaNm`. -/
def emitX64EncodeShard (encNm : Name) (rcE progE : Lean.Expr) (metaNm : Name) (idx : Nat) :
    MetaM Unit := do
  let starts ← readStarts3 "x64_encode_shard" metaNm
  let ((pc0, br0, li0), (pc1, br1, li1)) ← checkShardRange "x64_encode_shard" starts idx
  let nL ← natOf "x64_encode_shard" "nLabels" (mkConst (metaNm ++ `nLabels))
  let (labels, idxOf) ← readLabelTable metaNm nL
  let (items, pcEnd, brEnd) ← sketchProgram rcE progE pc0 br0
  unless pcEnd == pc1 && brEnd == br1 do
    throwError "x64_encode_shard: chunk {idx} layout mismatch ({pcEnd},{brEnd}) != ({pc1},{br1})"
  let (text, hints, syms, liEnd) ← encodePass2 rcE items labels idxOf (pc1 - pc0) li0
  unless liEnd == li1 do
    throwError "x64_encode_shard: chunk {idx} label count mismatch {liEnd} != {li1}"
  let natTy := mkConst ``Nat
  let rawVal := littleEndianByteArray text
  addDef (encNm ++ `rawNat) natTy (lit rawVal) false (expose := false)
  emitSynMeta (encNm ++ `rawNat) (natToHex rawVal)
  addDef (encNm ++ `hints) (mkListTy natTy) (mkPackedNat32List hints.toList) false
  addDef (encNm ++ `syms) (mkListTy natTy) (mkPackedNat32List syms) false

/-- Emit `imgNm.{textNat, len, entries, valid, shift_ok, len_lt}` and `imgNm : CodeImage` from
pre-assembled `(acc, totalLen)`. -/
def emitX64ImgLitFromAcc (imgNm metaNm : Name) (acc totalLen : Nat) (exportsE : Lean.Expr) :
    MetaM Unit := do
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  let validNm := imgNm ++ `valid
  emitCodeImageDecls (mkConst ``NativeArch.x86_64) imgNm acc totalLen
    (mkConst (metaNm ++ `entries)) exportsE
  let shiftLhs ← mkAppM ``HShiftRight.hShiftRight
    #[mkConst textNm, ← mkAppM ``HMul.hMul #[lit 8, mkConst lenNm]]
  addEqThm (imgNm ++ `shift_ok) (mkConst ``Nat) shiftLhs (lit 1)
  let specPf := mkAppN (mkConst ``CodeImage.checkValidNat_spec)
    #[mkConst ``NativeArch.x86_64, mkConst textNm, mkConst lenNm, mkConst entriesNm,
      exportsE, mkConst validNm]
  let hmaxPf ← mkAppM ``And.left #[← mkAppM ``And.right #[← mkAppM ``And.right #[specPf]]]
  let h40lt64 ← mkAppOptM ``Nat.lt_add_of_pos_right
    #[some (lit 24), some (lit 40), some (mkApp (mkConst ``Nat.zero_lt_succ) (lit 23))]
  let hpow ← mkAppM ``Nat.pow_lt_pow_right #[mkApp (mkConst ``Nat.lt_succ_self) (lit 1), h40lt64]
  addThm (imgNm ++ `len_lt) (← mkAppM ``Nat.lt_trans #[hmaxPf, hpow])

/-- Emit `imgNm.{textNat, len, entries, valid, shift_ok, len_lt}` and `imgNm : CodeImage`. -/
def emitX64ImgLit (imgNm metaNm : Name) (encsE exportsE : Lean.Expr) : MetaM Unit := do
  let starts ← readStarts3 "x64_img_lit" metaNm
  let totalLen ← natOf "x64_img_lit" "meta len" (mkConst (metaNm ++ `len))
  let acc ← assembleShardedNat "x64_img_lit" (starts.map (·.1)) encsE (1 <<< (8 * totalLen)) false
  emitX64ImgLitFromAcc imgNm metaNm acc totalLen exportsE

/-- Emit kernel-checked `DirChunkOk` theorem `chkNm` from explicit start/end range. -/
def emitX64CheckShardWithRange (chkNm : Name) (rcE progE : Lean.Expr) (encNm imgNm metaNm : Name)
    (range : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : MetaM Unit := do
  let ((pc0, br0, li0), (pc1, br1, li1)) := range
  let (labelsC, nLabelsC, textC) :=
    (mkConst (metaNm ++ `labels), mkConst (metaNm ++ `nLabels), mkConst (imgNm ++ `textNat))
  let (hintsC, symsC) := (mkConst (encNm ++ `hints), mkConst (encNm ++ `syms))
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let lenPf := mkEqRefl natTy (mkApp (mkConst ``List.length [.zero]) natTy |>.app hintsC)
  let dirsLhs := mkAppN (mkConst ``checkDirs)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit br0, lit li0,
      mkListNil pairTy]
  let dirsTy := mkOptionTy (mkPairTy natTy (mkPairTy natTy (mkPairTy natTy (mkListTy pairTy))))
  let dirsPf := mkEqRefl dirsTy dirsLhs
  let ty := mkAppN (mkConst ``DirChunkOk)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC]
  let val := mkAppN (mkConst ``DirChunkOk.mk)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC, lenPf, dirsPf]
  addThm chkNm val (some ty)

/-- Emit kernel-checked `DirChunkOk` theorem `chkNm` for chunk `idx`. -/
def emitX64CheckShard (chkNm : Name) (rcE progE : Lean.Expr) (encNm imgNm metaNm : Name)
    (idx : Nat) : MetaM Unit := do
  let starts ← readStarts3 "x64_check_shard" metaNm
  let range ← checkShardRange "x64_check_shard" starts idx
  emitX64CheckShardWithRange chkNm rcE progE encNm imgNm metaNm range

/-- Compose `[chk_0, ..., chk_{K-1}]` from `starts` into `imgNm.{chain, hostOf, loaded}`. -/
def emitX64ChainImageWithStarts (imgNm metaNm : Name) (rcE progE chunksE : Lean.Expr)
    (chkEs : Array Lean.Expr) (hprogE : Lean.Expr) (starts : Array (Nat × Nat × Nat))
    (sortedPf? : Option Lean.Expr := none) : MetaM Unit := do
  let dsEs ← exprListOf "x64_chain_image" "chunk programs" chunksE
  unless dsEs.size == chkEs.size && dsEs.size + 1 == starts.size do
    throwError "x64_chain_image: chunk/proof count mismatch"
  let (labelsC, nLabelsC, textC) :=
    (mkConst (metaNm ++ `labels), mkConst (metaNm ++ `nLabels), mkConst (imgNm ++ `textNat))
  let (lenC, entriesC, entryHintsC) :=
    (mkConst (imgNm ++ `len), mkConst (imgNm ++ `entries), mkConst (metaNm ++ `entryHints))
  let (pcEnd, brEnd, liEnd) := starts[dsEs.size]!
  let natTy := mkConst ``Nat
  let progTy := mkConst ``Kraken.X64.Program
  let listNatTy := mkListTy natTy
  let basePf ← mkNatEqAndBase [lit pcEnd, lit brEnd, lit liEnd]
  let chainPf ← foldBackwardChain "x64_chain_image" dsEs chkEs
    (mkListNil progTy) (mkListCons progTy) basePf
    fun i dsE _ chkTy tailDs => do
      unless chkTy.isAppOfArity ``DirChunkOk 13 do
        throwError "x64_chain_image: proof {i} is not a DirChunkOk"
      let (pc0, br0, li0) := starts[i]!
      let (pc1, br1, li1) := starts[i + 1]!
      let vars := #[(`hs, listNatTy, chkTy.getArg! 5), (`syms, listNatTy, chkTy.getArg! 12),
        (`pcMid, natTy, lit pc1), (`brMid, natTy, lit br1), (`liMid, natTy, lit li1)]
      let mkConj (xs : Array Lean.Expr) : MetaM Lean.Expr := mkAppM ``And #[
        mkAppN (mkConst ``DirChunkOk) #[rcE, labelsC, nLabelsC, textC, dsE, xs[0]!,
          lit pc0, xs[2]!, lit br0, xs[3]!, lit li0, xs[4]!, xs[1]!],
        mkAppN (mkConst ``DirChainOk) #[rcE, labelsC, nLabelsC, textC, tailDs,
          xs[2]!, lit pcEnd, xs[3]!, lit brEnd, xs[4]!, lit liEnd]]
      return (vars, mkConj)
  let chainNm := imgNm ++ `chain
  let chainTy := mkAppN (mkConst ``DirChainOk)
    #[rcE, labelsC, nLabelsC, textC, chunksE, lit 0, lenC, lit 0, lit brEnd, lit 1,
      mkApp2 (mkConst ``Nat.add) nLabelsC (lit 1)]
  addThm chainNm chainPf (some chainTy)
  let hostArgs := #[rcE, progE, chunksE, labelsC, nLabelsC, textC, lenC, lit brEnd, entriesC,
    entryHintsC, hprogE, mkConst (imgNm ++ `shift_ok), mkConst (imgNm ++ `len_lt),
    sortedPf?.getD (mkConst (metaNm ++ `sorted)), mkConst (metaNm ++ `entriesOk),
    mkConst (metaNm ++ `entryNamesOk), mkConst chainNm]
  emitX64HostAndLoaded imgNm (mkAppN (mkConst ``x64V2HostOfChain) hostArgs)
    (mkAppN (mkConst ``checkImage_hostsImage_of_chain) hostArgs)

/-- Compose `[chk_0, ..., chk_{K-1}]` into `imgNm.chain`, `imgNm.hostOf`, and `imgNm.loaded`. -/
def emitX64ChainImage (imgNm metaNm : Name) (rcE progE chunksE : Lean.Expr)
    (chkEs : Array Lean.Expr) (hprogE : Lean.Expr)
    (sortedPf? : Option Lean.Expr := none) : MetaM Unit := do
  let starts ← readStarts3 "x64_chain_image" metaNm
  emitX64ChainImageWithStarts imgNm metaNm rcE progE chunksE chkEs hprogE starts sortedPf?

/-- `x64_native_image img := prog exports gs` (optionally `(rc := choices)` before `:=`) emits
the image literal `img : CodeImage` of the closed x86-64 program `prog` with entry table `gs`,
and the kernel-checked facts `img.check`, `img.valid`, `img.hostOf`, `img.loaded`. -/
scoped syntax "x64_native_image " ident ("(" &"rc" " := " term ")")? " := " term
  " exports " term : command

scoped elab_rules : command
  | `(x64_native_image $name:ident $[(rc := $rc?)]? := $prog exports $gs) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    liftTermElabM do
      let gsE ← elabChecked gs (mkListTy (mkConst ``String))
      emitX64NativeImage declNm (← elabRc? rc?) (← elabProg prog) gsE

/-- Pass 1 shard command: `x64_sketch_shard sk [(rc := ...)] [(br0 := ...)] := ds`. -/
scoped syntax "x64_sketch_shard " ident ("(" &"rc" " := " term ")")?
  ("(" &"br0" " := " num ")")? " := " term : command

scoped elab_rules : command
  | `(x64_sketch_shard $name:ident $[(rc := $rc?)]? $[(br0 := $br0?)]? := $prog) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    let br0 := match br0? with | some n => n.getNat | none => 0
    liftTermElabM do emitX64SketchShard declNm (← elabRc? rc?) (← elabProg prog) br0

/-- Global layout/tree builder: `x64_img_meta m := sks exports gs [(sortSlices := k)] ...`. -/
scoped syntax "x64_img_meta " ident " := " term " exports " term:max
  ("(" &"sortSlices" " := " num ")")? (&" deferSorted")? : command

scoped elab_rules : command
  | `(x64_img_meta $name:ident := $sks exports $gs $[(sortSlices := $k?)]?
        $[deferSorted%$def?]?) => do
    let declNm := (← getCurrNamespace) ++ name.getId
    let slices := match k? with | some k => k.getNat | none => 1
    liftTermElabM do
      let sksE ← elabChecked sks (mkListTy (mkConst ``X64ChunkSketch))
      let gsE ← elabChecked gs (mkListTy (mkConst ``String))
      emitX64ImgMeta declNm sksE gsE slices def?.isNone

/-- Independent `sortedFrom` slice theorem: `x64_sorted_shard s := m at i of total`. -/
scoped syntax "x64_sorted_shard " ident " := " ident " at " num " of " num : command

scoped elab_rules : command
  | `(x64_sorted_shard $name:ident := $metaId at $idx of $total) => do
    let thmNm := (← getCurrNamespace) ++ name.getId
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do emitX64SortedShard thmNm metaBase idx.getNat total.getNat

/-- Compose `x64_sorted_shard` proofs: `x64_chain_sorted thm := m with [s0, ...]`. -/
scoped syntax "x64_chain_sorted " ident " := " ident " with " "[" term,* "]" : command

scoped elab_rules : command
  | `(x64_chain_sorted $name:ident := $metaId with [$shards,*]) => do
    let thmNm := (← getCurrNamespace) ++ name.getId
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do emitX64ChainSorted thmNm metaBase (← elabTermArray shards.getElems)

/-- Pass 2 shard command: `x64_encode_shard enc [(rc := ...)] := ds from m at i`. -/
scoped syntax "x64_encode_shard " ident ("(" &"rc" " := " term ")")?
  " := " term " from " ident " at " num : command

scoped elab_rules : command
  | `(x64_encode_shard $name:ident $[(rc := $rc?)]? := $prog from $metaId at $idx) => do
    let encNm := (← getCurrNamespace) ++ name.getId
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do
      emitX64EncodeShard encNm (← elabRc? rc?) (← elabProg prog) metaBase idx.getNat

/-- Assemble computable `CodeImage`: `x64_img_lit img := m with encs exports gs`. -/
scoped syntax "x64_img_lit " ident " := " ident " with " term " exports " term : command

scoped elab_rules : command
  | `(x64_img_lit $name:ident := $metaId with $encs exports $gs) => do
    let imgNm := (← getCurrNamespace) ++ name.getId
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do
      let encsE ← elabChecked encs (mkListTy (mkConst ``Nat))
      let gsE ← elabChecked gs (mkListTy (mkConst ``String))
      emitX64ImgLit imgNm metaBase encsE gsE

/-- Pass 3 kernel shard: `x64_check_shard chk [(rc := ...)] := ds with enc on img using m at i`. -/
scoped syntax "x64_check_shard " ident ("(" &"rc" " := " term ")")?
  " := " term " with " ident " on " ident " using " ident " at " num : command

scoped elab_rules : command
  | `(x64_check_shard $name:ident $[(rc := $rc?)]? := $prog with $encId on $imgId
        using $metaId at $idx) => do
    let chkNm := (← getCurrNamespace) ++ name.getId
    let encBase ← resolveNsPrefix encId `rawNat
    let imgBase ← resolveNsPrefix imgId `textNat
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do
      emitX64CheckShard chkNm (← elabRc? rc?) (← elabProg prog) encBase imgBase metaBase
        idx.getNat

/-- Chain `DirChunkOk` shards: `x64_chain_image img := prog from chunks with [c0, ...] ...`. -/
scoped syntax "x64_chain_image " ident ("(" &"rc" " := " term ")")?
  " := " term " from " term " with " "[" term,* "]" " using " ident
  ("(" &"sorted" " := " term ")")? " proof " term : command

scoped elab_rules : command
  | `(x64_chain_image $imgId $[(rc := $rc?)]? := $prog from $chunks with [$chks,*]
        using $metaId $[(sorted := $sorted?)]? proof $hprog) => do
    let imgNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload imgId
    let metaBase ← resolveNsPrefix metaId `len
    liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      let chunksE ← elabChecked chunks (mkListTy (mkConst ``Kraken.X64.Program))
      let chkEs ← elabTermArray chks.getElems
      let sortedPf? ← sorted?.mapM elabUncheckedTerm
      let hprogE ← elabUncheckedTerm hprog
      emitX64ChainImage imgNm metaBase rcE progE chunksE chkEs hprogE sortedPf?

/-! ## Auto-Sharded One-Shot Image Elaborator (`x64_auto_chain_image`) -/

/-- Default directive-count threshold above which `x64_auto_chain_image` auto-shards checking. -/
def defaultX64AutoShardThreshold : Nat := 600

private def nmLinkedCertCode : Name := Name.mkStr4 "LeanQbe" "T" "LinkedCert" "code"
private def nmLinkedCertChunks : Name := Name.mkStr4 "LeanQbe" "T" "LinkedCert" "chunks"
private def nmCompiledChunk : Name := Name.mkStr3 "LeanQbe" "T" "CompiledChunk"
private def nmCompiledChunkCompiled : Name := Name.mkStr4 "LeanQbe" "T" "CompiledChunk" "compiled"
private def nmCompiledCode : Name := Name.mkStr4 "LeanQbe" "T" "Compiled" "code"
private def nmChunksCode : Name := Name.mkStr3 "LeanQbe" "T" "chunksCode"
private def nmChunksCodeAppend : Name := Name.mkStr4 "LeanQbe" "T" "SegChunks" "chunksCode_append"
private def nmX64AbiClean : Name := Name.mkStr5 "LeanQbe" "T" "Amd64" "Native" "abiClean"
private def nmX64AbiCleanFlat : Name :=
  Name.mkStr5 "LeanQbe" "T" "Amd64" "Native" "abiClean_flatten"
private def nmX64NoBareRel : Name :=
  Name.mkStr5 "LeanQbe" "T" "Amd64" "Native" "noBareRelLabelProg"
private def nmX64NoBareRelFlat : Name :=
  Name.mkStr5 "LeanQbe" "T" "Amd64" "Native" "noBareRelLabelProg_flatten"

private def countListExprFast (e : Lean.Expr) : MetaM (Option Nat) := do
  let mut cur := e.consumeMData
  let mut n : Nat := 0
  while true do
    if cur.isAppOfArity ``List.cons 3 then
      n := n + 1
      cur := (cur.getArg! 2).consumeMData
    else if cur.isAppOfArity ``List.nil 1 then
      return some n
    else
      let w ← match Lean.Kernel.whnf (← getEnv) (← getLCtx) cur with
        | .ok w => pure w.consumeMData
        | .error _ => return none
      if w.isAppOfArity ``List.cons 3 then
        n := n + 1
        cur := (w.getArg! 2).consumeMData
      else if w.isAppOfArity ``List.nil 1 then
        return some n
      else
        return none
  return none

private def tryPeelListFast (e : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let mut cur := e.consumeMData
  let mut acc : Array Lean.Expr := #[]
  while true do
    if cur.isAppOfArity ``List.cons 3 then
      acc := acc.push (cur.getArg! 1)
      cur := (cur.getArg! 2).consumeMData
    else if cur.isAppOfArity ``List.nil 1 then
      return some acc
    else
      let w ← match Lean.Kernel.whnf (← getEnv) (← getLCtx) cur with
        | .ok w => pure w.consumeMData
        | .error _ => return none
      if w.isAppOfArity ``List.cons 3 then
        acc := acc.push (w.getArg! 1)
        cur := (w.getArg! 2).consumeMData
      else if w.isAppOfArity ``List.nil 1 then
        return some acc
      else
        return none
  return none

private def mkChunkCodeExprDyn (cE : Lean.Expr) : MetaM Lean.Expr := do
  let compiledE ← mkAppM nmCompiledChunkCompiled #[cE]
  mkAppM nmCompiledCode #[compiledE]

private def mkListExprU (u : Level) (elemTy : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
  es.foldr (fun h t => mkApp3 (mkConst ``List.cons [u]) elemTy h t)
    (mkApp (mkConst ``List.nil [u]) elemTy)

private def mkSliceExprU0 (elemTy baseE : Lean.Expr) (startIdx cnt : Nat)
    (isLast : Bool) : Lean.Expr :=
  let dropE := mkApp3 (mkConst ``List.drop [.zero]) elemTy (mkNatLit startIdx) baseE
  if isLast then dropE else mkApp3 (mkConst ``List.take [.zero]) elemTy (mkNatLit cnt) dropE

private def autoEvenSlices (n k : Nat) : Array (Nat × Nat) := Id.run do
  let s := max 1 (min k n)
  let mut out : Array (Nat × Nat) := Array.mkEmpty s
  let mut pos := 0
  for j in [:s] do
    let rem := n - pos
    let remS := s - j
    let cnt := (rem + remS - 1) / remS
    out := out.push (pos, cnt)
    pos := pos + cnt
  return out

private def autoTargetShards (nDirs : Nat) (shards? : Option Nat) (threshold : Nat) : Nat :=
  match shards? with
  | some k => if k ≤ 1 || nDirs == 0 then 1 else min k nDirs
  | none =>
    if nDirs > threshold then (nDirs + threshold - 1) / threshold else 1

private inductive X64AutoSeg where
  | group (cs : Array Lean.Expr)
  | split (c : Lean.Expr) (slices : Array (Nat × Nat))
  deriving Inhabited

private def X64AutoSeg.numShards : X64AutoSeg → Nat
  | .group _ => 1
  | .split _ slices => slices.size

private inductive X64AutoPlan where
  | unsharded
  | chunked (targE ltE exitsE nXE chunksE : Lean.Expr) (segs : Array X64AutoSeg)
  | fallbackSlices (slices : Array (Nat × Nat))
  deriving Inhabited

private def planAutoChunkSegs (chunks : Array Lean.Expr) (counts : Array Nat)
    (targetShards : Nat) : Array X64AutoSeg := Id.run do
  let totalDirs := counts.foldl (· + ·) 0
  let targetPerShard := max 1 ((totalDirs + targetShards - 1) / targetShards)
  let splitThresh := max (targetPerShard + targetPerShard / 4) 1
  if chunks.size == 1 && targetShards ≥ 2 && counts[0]! ≥ 2 then
    return #[.split chunks[0]! (autoEvenSlices counts[0]! (min targetShards counts[0]!))]
  let mut segs : Array X64AutoSeg := #[]
  let mut cur : Array Lean.Expr := #[]
  let mut curDirs : Nat := 0
  for i in [:chunks.size] do
    let c := chunks[i]!
    let cnt := counts[i]!
    if cnt > splitThresh && cnt ≥ 2 then
      if !cur.isEmpty then
        segs := segs.push (.group cur)
        cur := #[]
        curDirs := 0
      let m := max 2 ((cnt + targetPerShard - 1) / targetPerShard)
      segs := segs.push (.split c (autoEvenSlices cnt m))
    else
      if !cur.isEmpty && cnt > 0 && curDirs + cnt > targetPerShard then
        segs := segs.push (.group cur)
        cur := #[c]
        curDirs := cnt
      else
        cur := cur.push c
        curDirs := curDirs + cnt
  if !cur.isEmpty then
    segs := segs.push (.group cur)
  return segs

private def planX64AutoShards (progE : Lean.Expr) (shards? : Option Nat)
    (threshold : Nat) : MetaM X64AutoPlan := do
  let progE' := progE.consumeMData
  let env ← getEnv
  if progE'.isAppOfArity nmLinkedCertCode 10 && env.contains nmChunksCodeAppend then
    let args := progE'.getAppArgs
    let (targE, ltE, exitsE, nXE) := (args[0]!, args[2]!, args[6]!, args[7]!)
    let chunksE := mkAppN (mkConst nmLinkedCertChunks) args
    if let some chunkEs ← withCurrHeartbeats <| tryPeelListFast chunksE then
      let mut counts : Array Nat := Array.mkEmpty chunkEs.size
      let mut allCounted := true
      for cE in chunkEs do
        let cCodeE ← withCurrHeartbeats <| mkChunkCodeExprDyn cE
        match ← withCurrHeartbeats <| countListExprFast cCodeE with
        | some n => counts := counts.push n
        | none =>
          allCounted := false
          break
      if allCounted then
        let nDirs := counts.foldl (· + ·) 0
        let targetShards := autoTargetShards nDirs shards? threshold
        if targetShards ≤ 1 then
          return .unsharded
        let segs := planAutoChunkSegs chunkEs counts targetShards
        let totalShards : Nat := segs.foldl (fun acc s => acc + s.numShards) 0
        if totalShards ≤ 1 then
          return .unsharded
        return .chunked targE ltE exitsE nXE chunksE segs
  let some nDirs ← withCurrHeartbeats <| countListExprFast progE
    | throwError
        "x64_auto_chain_image: program does not reduce to a list literal:{indentExpr progE}"
  let targetShards := autoTargetShards nDirs shards? threshold
  if targetShards ≤ 1 then
    return .unsharded
  return .fallbackSlices (autoEvenSlices nDirs targetShards)

private structure X64AutoEmittedShards where
  dsConsts : Array Lean.Expr
  chunksListE : Lean.Expr
  codeEqFlatNm : Name
  deriving Inhabited

private def mkAutoSliceChainProof (dirTy baseE : Lean.Expr) (slices : Array (Nat × Nat))
    (sliceConsts : Array Lean.Expr) : Lean.Expr := Id.run do
  let m := slices.size
  let mut flatPf : Lean.Expr := default
  let mut restE := mkApp (mkConst ``List.nil [.zero]) dirTy
  for revIdx in [:m] do
    let k := m - 1 - revIdx
    let (st, cnt) := slices[k]!
    flatPf := if revIdx == 0 then
      mkApp3 (mkConst ``x64AutoChain_slice_last_eq) dirTy baseE (lit st)
    else
      mkApp6 (mkConst ``x64AutoChain_slice_cons_eq)
        dirTy baseE restE (lit st) (lit cnt) flatPf
    restE := mkApp3 (mkConst ``List.append [.zero]) dirTy sliceConsts[k]! restE
  return flatPf

private def emitX64AutoShards (shardNs : Name) (dirTy progTy progE : Lean.Expr)
    (plan : X64AutoPlan) : MetaM X64AutoEmittedShards := do
  match plan with
  | .unsharded =>
    throwError "x64_auto_chain_image: internal error (emitX64AutoShards on unsharded plan)"
  | .chunked targE ltE exitsE nXE chunksE segs =>
    let chunkTy := mkAppN (mkConst nmCompiledChunk) #[targE, ltE, exitsE, nXE]
    let chunksCodeFnE := mkAppN (mkConst nmChunksCode) #[targE, ltE, exitsE, nXE]
    let mut dsConsts : Array Lean.Expr := #[]
    let mut segRanges : Array (Nat × Nat) := Array.mkEmpty segs.size
    let mut splitCodes : Array (Option Lean.Expr) := Array.mkEmpty segs.size
    for seg in segs do
      match seg with
      | .group cs =>
        let j0 := dsConsts.size
        let gE := mkListExprU .one chunkTy cs.toList
        let dsVal := mkApp chunksCodeFnE gE
        let dsNm := shardNs ++ Name.mkSimple s!"ds{j0}"
        withCurrHeartbeats <| addDef dsNm progTy dsVal false (expose := false)
        dsConsts := dsConsts.push (mkConst dsNm)
        segRanges := segRanges.push (j0, 1)
        splitCodes := splitCodes.push none
      | .split c slices =>
        let j0 := dsConsts.size
        let cCodeE ← withCurrHeartbeats <| mkChunkCodeExprDyn c
        let m := slices.size
        for k in [:m] do
          let (st, cnt) := slices[k]!
          let sliceE := mkSliceExprU0 dirTy cCodeE st cnt (k + 1 == m)
          let dsNm := shardNs ++ Name.mkSimple s!"ds{j0 + k}"
          withCurrHeartbeats <| addDef dsNm progTy sliceE false (expose := false)
          dsConsts := dsConsts.push (mkConst dsNm)
        segRanges := segRanges.push (j0, m)
        splitCodes := splitCodes.push (some cCodeE)
    let chunksListE := mkListExpr progTy dsConsts.toList
    let mut restChunksE := mkApp (mkConst ``List.nil [.one]) chunkTy
    let mut tailDsE := mkApp (mkConst ``List.nil [.zero]) progTy
    let mut flatPf :=
      mkApp2 (mkConst ``Eq.refl [.succ .zero]) progTy (mkApp (mkConst ``List.nil [.zero]) dirTy)
    for revIdx in [:segs.size] do
      let sIdx := segs.size - 1 - revIdx
      let (j0, m) := segRanges[sIdx]!
      match segs[sIdx]! with
      | .group cs =>
        let gE := mkListExprU .one chunkTy cs.toList
        let dsC := dsConsts[j0]!
        let newRestChunksE := cs.foldr
          (fun c acc => mkApp3 (mkConst ``List.cons [.one]) chunkTy c acc) restChunksE
        let aE := mkApp chunksCodeFnE newRestChunksE
        let cE := mkApp chunksCodeFnE restChunksE
        let hab := mkAppN (mkConst nmChunksCodeAppend) #[targE, ltE, exitsE, nXE, gE, restChunksE]
        flatPf := mkAppN (mkConst ``x64AutoChain_append_cons_flatten)
          #[dirTy, aE, dsC, cE, tailDsE, hab, flatPf]
        restChunksE := newRestChunksE
        tailDsE := mkApp3 (mkConst ``List.cons [.zero]) progTy dsC tailDsE
      | .split c slices =>
        let cCodeE := splitCodes[sIdx]!.get!
        let sliceConsts := dsConsts.extract j0 (j0 + m)
        let slicesListE := mkListExpr progTy sliceConsts.toList
        let hcPf := mkAutoSliceChainProof dirTy cCodeE slices sliceConsts
        let newRestChunksE := mkApp3 (mkConst ``List.cons [.one]) chunkTy c restChunksE
        let aE := mkApp chunksCodeFnE newRestChunksE
        let cE := mkApp chunksCodeFnE restChunksE
        let bcE := mkApp3 (mkConst ``List.append [.zero]) dirTy cCodeE cE
        let hab := mkApp2 (mkConst ``Eq.refl [.succ .zero]) progTy bcE
        flatPf := mkAppN (mkConst ``x64AutoChain_cons_split_flatten)
          #[dirTy, aE, cCodeE, cE, slicesListE, tailDsE, hab, hcPf, flatPf]
        restChunksE := newRestChunksE
        tailDsE := sliceConsts.foldr
          (fun d acc => mkApp3 (mkConst ``List.cons [.zero]) progTy d acc) tailDsE
    let listChunkTy := mkApp (mkConst ``List [.one]) chunkTy
    let chunksEqNm := shardNs ++ `chunks_eq
    withCurrHeartbeats <| addDecl (.thmDecl {
      name := chunksEqNm, levelParams := [],
      type := mkApp3 (mkConst ``Eq [.succ .one]) listChunkTy chunksE restChunksE,
      value := mkApp2 (mkConst ``Eq.refl [.succ .one]) listChunkTy chunksE })
    let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE
    let fullPf := mkAppN (mkConst ``x64AutoChain_eq_of_fn_eq)
      #[listChunkTy, progTy, chunksCodeFnE, chunksE, restChunksE, flatE,
        mkConst chunksEqNm, flatPf]
    let codeEqFlatNm := shardNs ++ `code_eq_flatten
    let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy progE flatE
    withCurrHeartbeats <| addThm codeEqFlatNm fullPf (some flatEqTy)
    return { dsConsts, chunksListE, codeEqFlatNm }
  | .fallbackSlices slices =>
    let numShards := slices.size
    let mut dsConsts : Array Lean.Expr := Array.mkEmpty numShards
    for j in [:numShards] do
      let (st, cnt) := slices[j]!
      let dsNm := shardNs ++ Name.mkSimple s!"ds{j}"
      let sliceE := mkSliceExprU0 dirTy progE st cnt (j + 1 == numShards)
      withCurrHeartbeats <| addDef dsNm progTy sliceE false (expose := false)
      dsConsts := dsConsts.push (mkConst dsNm)
    let chunksListE := mkListExpr progTy dsConsts.toList
    let flatPf := mkAutoSliceChainProof dirTy progE slices dsConsts
    let codeEqFlatNm := shardNs ++ `code_eq_flatten
    let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy progE
      (mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE)
    withCurrHeartbeats <| addThm codeEqFlatNm flatPf (some flatEqTy)
    return { dsConsts, chunksListE, codeEqFlatNm }

private def emitX64AutoShardedBoolPred (shardNs : Name) (pfx : String)
    (dirTy progTy progE : Lean.Expr) (predFnNm flattenThmNm : Name)
    (shards : X64AutoEmittedShards) : MetaM Unit := do
  let predFnE := mkConst predFnNm
  let mut shardThms : Array Name := Array.mkEmpty shards.dsConsts.size
  for j in [:shards.dsConsts.size] do
    let sNm := shardNs ++ Name.mkSimple s!"{pfx}_{j}"
    withCurrHeartbeats <| addEqTrue sNm (mkApp predFnE shards.dsConsts[j]!)
    shardThms := shardThms.push sNm
  let boolTy := mkConst ``Bool
  let predLam := Lean.mkLambda `ds .default progTy
    (mkApp3 (mkConst ``Eq [.succ .zero]) boolTy (mkApp predFnE (Lean.mkBVar 0))
      (mkConst ``Bool.true))
  let mut tailE := mkApp (mkConst ``List.nil [.zero]) progTy
  let mut allPf := mkApp2 (mkConst ``x64AutoChain_forall_mem_nil) progTy predLam
  for revIdx in [:shards.dsConsts.size] do
    let j := shards.dsConsts.size - 1 - revIdx
    let dsE := shards.dsConsts[j]!
    allPf := mkAppN (mkConst ``x64AutoChain_forall_mem_cons)
      #[progTy, predLam, dsE, tailE, mkConst shardThms[j]!, allPf]
    tailE := mkApp3 (mkConst ``List.cons [.zero]) progTy dsE tailE
  let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy shards.chunksListE
  let flatPf := mkApp2 (mkConst flattenThmNm) shards.chunksListE allPf
  let progNm := shardNs ++ Name.mkSimple s!"{pfx}_prog"
  withCurrHeartbeats <| addThm progNm
    (mkAppN (mkConst ``x64AutoChain_bool_pred_of_eq)
      #[progTy, predFnE, progE, flatE, mkConst shards.codeEqFlatNm, flatPf])

/-- Auto-shard `progE`, emit `<imgNm>.{textNat,len,entries,valid,hostOf,loaded}` plus
`<imgNm>.shards.{abiClean_prog,noBareRel_prog}` (when `Amd64.Native.{abiClean,noBareRelLabelProg}`
are in scope), resetting heartbeats per shard so large modules validate in linear kernel time. -/
def emitX64AutoChainImage (imgNm : Name) (rcE progE exportsE : Lean.Expr)
    (shards? : Option Nat := none) (threshold : Nat := defaultX64AutoShardThreshold) :
    CommandElabM Unit := do
  let shardNs := imgNm ++ `shards
  let dirTy := mkConst ``Kraken.X64.Directive
  let progTy := mkConst ``Kraken.X64.Program
  let plan ← liftTermElabM <| planX64AutoShards progE shards? threshold
  let env ← getEnv
  let hasAbi := env.contains nmX64AbiClean && env.contains nmX64AbiCleanFlat
  let hasRel := env.contains nmX64NoBareRel && env.contains nmX64NoBareRelFlat
  match plan with
  | .unsharded =>
    liftTermElabM <| withCurrHeartbeats <| emitX64NativeImage imgNm rcE progE exportsE
    if hasAbi then
      liftTermElabM <| withCurrHeartbeats <|
        addEqTrue (shardNs ++ `abiClean_prog) (mkApp (mkConst nmX64AbiClean) progE)
    if hasRel then
      liftTermElabM <| withCurrHeartbeats <|
        addEqTrue (shardNs ++ `noBareRel_prog) (mkApp (mkConst nmX64NoBareRel) progE)
  | _ =>
    let shards ← liftTermElabM <| emitX64AutoShards shardNs dirTy progTy progE plan
    let numShards := shards.dsConsts.size
    let mut shardItems : Array (Array X64SketchItem) := Array.mkEmpty numShards
    let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty numShards
    for j in [:numShards] do
      let (items, byteLen, brEnd) ← liftTermElabM <|
        withCurrHeartbeats <| sketchProgram rcE shards.dsConsts[j]!
      let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
      shardItems := shardItems.push items
      sketches := sketches.push (byteLen, brEnd, lbls)
    let metaNm := shardNs ++ `meta
    let (labels, idxOf, starts) ← liftTermElabM <| withCurrHeartbeats <|
      emitX64ImgMetaFromSketches metaNm sketches exportsE (sortSlices := 1) (emitSorted := false)
        (exposeMeta := false) (emitStarts := false)
    let nLabels := labels.size
    let sortedNm := shardNs ++ `sorted
    if nLabels == 0 then
      liftTermElabM <| withCurrHeartbeats <| emitX64ChainSorted sortedNm metaNm #[]
    else
      let nSort := min (max numShards ((nLabels + 199) / 200)) nLabels
      let mut sortConsts : Array Lean.Expr := Array.mkEmpty nSort
      for j in [:nSort] do
        let sNm := shardNs ++ Name.mkSimple s!"sort{j}"
        liftTermElabM <| withCurrHeartbeats <| emitX64SortedShard sNm metaNm j nSort
        sortConsts := sortConsts.push (mkConst sNm)
      liftTermElabM <| withCurrHeartbeats <| emitX64ChainSorted sortedNm metaNm sortConsts
    let totalLen := starts[numShards]!.1
    let mut acc := 1 <<< (8 * totalLen)
    let mut encNms : Array Name := Array.mkEmpty numShards
    for j in [:numShards] do
      let encNm := shardNs ++ Name.mkSimple s!"enc{j}"
      let range := (starts[j]!, starts[j + 1]!)
      let rawVal ← liftTermElabM <| withCurrHeartbeats <|
        emitX64EncodeShardFromItems encNm rcE shardItems[j]! labels idxOf range j
      acc := acc + (rawVal <<< (8 * range.1.1))
      encNms := encNms.push encNm
    liftTermElabM <| withCurrHeartbeats <| emitX64ImgLitFromAcc imgNm metaNm acc totalLen exportsE
    let mut chkConsts : Array Lean.Expr := Array.mkEmpty numShards
    for j in [:numShards] do
      let chkNm := shardNs ++ Name.mkSimple s!"chk{j}"
      liftTermElabM <| withCurrHeartbeats <|
        emitX64CheckShardWithRange chkNm rcE shards.dsConsts[j]! encNms[j]! imgNm metaNm
          (starts[j]!, starts[j + 1]!)
      chkConsts := chkConsts.push (mkConst chkNm)
    liftTermElabM <| withCurrHeartbeats <|
      emitX64ChainImageWithStarts imgNm metaNm rcE progE shards.chunksListE chkConsts
        (mkConst shards.codeEqFlatNm) starts (sortedPf? := some (mkConst sortedNm))
    if hasAbi then
      liftTermElabM <| emitX64AutoShardedBoolPred shardNs "abiClean" dirTy progTy progE
        nmX64AbiClean nmX64AbiCleanFlat shards
    if hasRel then
      liftTermElabM <| emitX64AutoShardedBoolPred shardNs "noBareRel" dirTy progTy progE
        nmX64NoBareRel nmX64NoBareRelFlat shards

/-- One-shot auto-sharded x86-64 `CodeImage` command:
`x64_auto_chain_image img [(rc := ...)] [(shards := k)] [(threshold := t)] := prog exports gs`. -/
scoped syntax "x64_auto_chain_image " ident ("(" ident " := " term ")")*
  " := " term " exports " term : command

scoped elab_rules : command
  | `(x64_auto_chain_image $name:ident $[($optKeys := $optVals)]* := $prog exports $gs) => do
    let imgNm := (← getCurrNamespace) ++ name.getId
    let mut rc? : Option Term := none
    let mut shards? : Option Nat := none
    let mut threshold : Nat := defaultX64AutoShardThreshold
    for i in [:optKeys.size] do
      let k := optKeys[i]!.getId.eraseMacroScopes
      let v := optVals[i]!
      match k with
      | `rc => rc? := some v
      | `shards =>
        let n ← liftTermElabM do
          let e ← elabChecked v (mkConst ``Nat)
          natOf "x64_auto_chain_image" "shards" e
        shards? := some n
      | `threshold =>
        let n ← liftTermElabM do
          let e ← elabChecked v (mkConst ``Nat)
          natOf "x64_auto_chain_image" "threshold" e
        threshold := n
      | _ =>
        throwErrorAt optKeys[i]!
          "x64_auto_chain_image: unknown option '{k}'; expected rc, shards, threshold"
    let (rcE, progE, exportsE) ← liftTermElabM do
      let rcE ← elabRc? rc?
      let progE ← elabProg prog
      let exportsE ← elabChecked gs (mkListTy (mkConst ``String))
      return (rcE, progE, exportsE)
    emitX64AutoChainImage imgNm rcE progE exportsE shards? threshold

end

end LeanQbe.T.Amd64.AsmV2.ImageCheck

end
