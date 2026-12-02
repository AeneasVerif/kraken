module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public meta import Lean
public meta import LeanQbe.T.Arm64.AsmV2.ImageCheck

/-!
# `arm64_image_check` & Sharded Image Elaborators (`LeanQbe.T.Arm64.AsmV2.ImageCheckElab`)

`arm64_image_check name := dirs exports ["f", "g"]` turns a closed AArch64 directive list
`dirs : Program` into a checked code image:

- `name : ImageLit`: the literal (text and label tables as `Nat` literals, pool, entries).
- `name.checked : checkImage dirs name ["f", "g"] = true`, proved by `Eq.refl` (kernel
  evaluation).
- `name.core : checkImageCore dirs name ["f", "g"] = true`.
- `name.loaded : ∀ base, base.toUInt64.toNat + name.image.text.size < 2 ^ 64 →
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel name.image base (imageHostOf name.core base)`.
- `name.hosts`: the same with `dirs.IsInfixAt (imageHostOf name.core base).prog 0 ∧ …` as the
  conclusion, the form in which a realization takes its host family.

With `unique h`, where `h` proves that no label is defined twice in `dirs` (for instance from a
`LinkedCert`), the label-uniqueness scan is skipped: `name.core` is proved by `Eq.refl` and
`name.checked` is not emitted.

Also provides composable sharded elaboration commands (`arm64_meta_shard`, `arm64_img_meta`,
`arm64_encode_shard`, `arm64_img_lit`, `arm64_walk_shard`, `arm64_chain_image`) splitting Pass 1,
`ImageLit.encodeCodeSlice` Pass 2 (`O(N/K)` shift widths), and `ImageLit.walk` across `K`
independent shards for large images (`~400 KiB`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AsmV2.ImageCheck

meta section

open Lean Meta Elab Command

private def kwhnf (e : Lean.Expr) : MetaM Lean.Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "arm64_image_check: kernel reduction failed for{indentExpr e}"

private def natOf (e : Lean.Expr) : MetaM Nat := do
  let w ← kwhnf e
  match w with
  | .lit (.natVal n) => return n
  | _ =>
    if let some n ← Meta.evalNat w then return n
    throwError "arm64_image_check: expected a Nat literal, got{indentExpr w}"

private def strOf (e : Lean.Expr) : MetaM String := do
  let w ← kwhnf e
  match w with
  | .lit (.strVal s) => return s
  | _ => throwError "arm64_image_check: expected a String literal, got{indentExpr w}"

/-- Elements of a list expression, by kernel reduction of its spine. -/
private partial def listElems (e : Lean.Expr) (acc : Array Lean.Expr) :
    MetaM (Array Lean.Expr) := do
  let w ← kwhnf e
  if w.isAppOfArity ``List.cons 3 then listElems (w.getArg! 2) (acc.push (w.getArg! 1))
  else if w.isAppOfArity ``List.nil 1 then return acc
  else throwError "arm64_image_check: directive list does not reduce to a literal:{indentExpr w}"

private def quoteLit (d : ImageLit) : Lean.Expr :=
  mkAppN (mkConst ``ImageLit.mk) #[mkNatLit d.textNat, mkNatLit d.textLen, mkNatLit d.codeEnd,
    mkNatLit d.numLabels, mkNatLit d.keyBits, mkNatLit d.lblKeys, mkNatLit d.lblOffs,
    mkNatLit d.hints, toExpr d.pool, toExpr d.entries]

/-- Pass 1 scan on one directive list `dirsE`. -/
private def scanDirsMeta (dirsE : Lean.Expr) : MetaM Arm64ChunkMeta := do
  let heads ← listElems dirsE #[]
  let mut pc := 0
  let mut labels : Array (String × Nat) := #[]
  let mut refs : Array (Nat × String) := #[]
  let mut pool : Array UInt64 := #[]
  for h in heads do
    let tag ← natOf (mkApp (mkConst ``dirTag) h)
    if tag == 0 then
      labels := labels.push (← strOf (mkApp (mkConst ``dirName) h), pc)
    else if tag == 1 || tag == 2 then
      if tag == 2 then
        refs := refs.push (pc, ← strOf (mkApp (mkConst ``dirName) h))
      let pv ← natOf (mkApp (mkConst ``dirPool) h)
      if pv != 0 then
        let u := UInt64.ofNat (pv - 1)
        unless pool.contains u do pool := pool.push u
      pc := pc + 4
    else
      throwError "arm64_image_check: unsupported data directive{indentExpr h}"
  return { codeBytes := pc, labels := labels.toList, refs := refs.toList, pool := pool.toList }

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
  for i in [0:labels.size] do
    lblKeys := lblKeys ||| (keys[i]! <<< (keyBits * i))
    lblOffs := lblOffs ||| (labels[i]!.2 <<< (64 * i))
  let mut hints := 0
  for (rpc, l) in refs do
    match ordOf.get? l with
    | some i => hints := hints ||| (i <<< (8 * rpc))
    | none => throwError "arm64_image_check: undefined label '{l}'"
  let mut entries : Array (String × Nat) := #[]
  for g in globals do
    match ordOf.get? g with
    | some i => entries := entries.push (g, labels[i]!.2)
    | none => throwError "arm64_image_check: exported entry '{g}' is not a label"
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

/-- Build the image literal of `dirsE` exporting `globals`. `checkDup` rejects duplicate labels
(required unless uniqueness is supplied separately). -/
private def buildLit (dirsE : Lean.Expr) (globals : Array String) (checkDup : Bool) :
    MetaM ImageLit := do
  let m ← scanDirsMeta dirsE
  let (d0, _) ← packImageMeta #[m] globals checkDup
  let codeE ← kwhnf (mkApp4 (mkConst ``ImageLit.encodeCode) (quoteLit d0) dirsE (mkNatLit 0)
    (mkNatLit 0))
  unless codeE.isAppOfArity ``Option.some 2 do
    throwError "arm64_image_check: an instruction does not encode (unsupported operation or \
      out-of-range operand)"
  return finishImageLit d0 (← natOf (codeE.getArg! 1))

private def addDef (name : Name) (type value : Lean.Expr) (compileIt : Bool) : CoreM Unit := do
  let d := Declaration.defnDecl {
    name, levelParams := [], type, value, hints := ReducibilityHints.abbrev,
    safety := DefinitionSafety.safe }
  addDecl d (forceExpose := true)
  if compileIt then compileDecl d else modifyEnv (Lean.addNoncomputable · name)

private def addThm (name : Name) (value : Lean.Expr) (type? : Option Lean.Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some t => pure t
    | none => instantiateMVars (← inferType value)
  addDecl (Declaration.thmDecl { name, levelParams := [], type, value })

private def addEqTrue (name : Name) (lhs : Lean.Expr) : MetaM Unit :=
  let boolTy := mkConst ``Bool
  addThm name (mkApp2 (mkConst ``Eq.refl [Level.one]) boolTy lhs)
    (some (mkApp3 (mkConst ``Eq [Level.one]) boolTy lhs (mkConst ``Bool.true)))

private def elabClosedDirs (dirsStx : Term) : TermElabM Lean.Expr := do
  let progTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Directive)
  let dirsE ← Term.elabTermEnsuringType dirsStx progTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let dirsE ← instantiateMVars dirsE
  if dirsE.hasExprMVar || dirsE.hasFVar then
    throwError "arm64_image_check: the directive list must be a closed term"
  return dirsE

private def elabUnique? (dirsStx : Term) (unique? : Option Term) :
    TermElabM (Option Lean.Expr) :=
  unique?.mapM fun u => do
    let ty ← Term.elabTerm (← `(∀ (i j : Nat) (l : String),
      ($dirsStx)[i]? = some (Kraken.Directive.label l) →
      ($dirsStx)[j]? = some (Kraken.Directive.label l) → i = j)) none
    let e ← Term.elabTermEnsuringType u ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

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
      addThm (declNm ++ `loaded) (← mkAppM ``checkImageCore_loaded #[mkConst coreNm, hu])
      addThm (declNm ++ `hosts) (← mkAppM ``checkImageCore_hosts #[mkConst coreNm, hu])

/-! ## Sharded Image Elaboration Commands -/

private def unquoteMeta (e : Lean.Expr) : MetaM Arm64ChunkMeta := do
  let w ← kwhnf e
  unless w.isAppOfArity ``Arm64ChunkMeta.mk 4 do
    throwError "arm64_img_meta: expected Arm64ChunkMeta.mk, got{indentExpr w}"
  let codeBytes ← natOf (w.getArg! 0)
  let lblEs ← listElems (w.getArg! 1) #[]
  let mut labels : Array (String × Nat) := #[]
  for pe in lblEs do
    let pw ← kwhnf pe
    unless pw.isAppOfArity ``Prod.mk 4 do
      throwError "arm64_img_meta: malformed label pair{indentExpr pw}"
    labels := labels.push (← strOf (pw.getArg! 2), ← natOf (pw.getArg! 3))
  let refEs ← listElems (w.getArg! 2) #[]
  let mut refs : Array (Nat × String) := #[]
  for re in refEs do
    let rw ← kwhnf re
    unless rw.isAppOfArity ``Prod.mk 4 do
      throwError "arm64_img_meta: malformed ref pair{indentExpr rw}"
    refs := refs.push (← natOf (rw.getArg! 2), ← strOf (rw.getArg! 3))
  let poolEs ← listElems (w.getArg! 3) #[]
  let mut pool : Array UInt64 := #[]
  for ue in poolEs do
    let u ← natOf (← mkAppM ``UInt64.toNat #[ue])
    pool := pool.push (UInt64.ofNat u)
  return { codeBytes, labels := labels.toList, refs := refs.toList, pool := pool.toList }

private def unquoteImageLit (e : Lean.Expr) : MetaM ImageLit := do
  let w ← kwhnf e
  unless w.isAppOfArity ``ImageLit.mk 10 do
    throwError "arm64_image_check: expected ImageLit.mk, got{indentExpr w}"
  let poolEs ← listElems (w.getArg! 8) #[]
  let mut pool : Array UInt64 := #[]
  for ue in poolEs do
    let u ← natOf (← mkAppM ``UInt64.toNat #[ue])
    pool := pool.push (UInt64.ofNat u)
  let entEs ← listElems (w.getArg! 9) #[]
  let mut entries : Array (String × Nat) := #[]
  for ee in entEs do
    let ew ← kwhnf ee
    entries := entries.push (← strOf (ew.getArg! 2), ← natOf (ew.getArg! 3))
  return {
    textNat := ← natOf (w.getArg! 0), textLen := ← natOf (w.getArg! 1),
    codeEnd := ← natOf (w.getArg! 2), numLabels := ← natOf (w.getArg! 3),
    keyBits := ← natOf (w.getArg! 4), lblKeys := ← natOf (w.getArg! 5),
    lblOffs := ← natOf (w.getArg! 6), hints := ← natOf (w.getArg! 7),
    pool := pool.toList, entries := entries.toList }

private def readStarts (metaNm : Name) : MetaM (Array (Nat × Nat)) := do
  let es ← listElems (mkConst (metaNm ++ `starts)) #[]
  let mut out : Array (Nat × Nat) := #[]
  for e in es do
    let w ← kwhnf e
    unless w.isAppOfArity ``Prod.mk 4 do
      throwError "arm64_img_meta: malformed starts pair{indentExpr w}"
    out := out.push (← natOf (w.getArg! 2), ← natOf (w.getArg! 3))
  return out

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
      addDef declNm (mkConst ``Arm64ChunkMeta) val false

/-- Merge `Arm64ChunkMeta` shards into `metaNm.d0` and `metaNm.starts`. -/
scoped syntax "arm64_img_meta " ident " := " term " exports " "[" str,* "]"
  (&" allowDup")? : command

scoped elab_rules : command
  | `(arm64_img_meta $name:ident := $sks exports [$gs,*] $[allowDup%$dup?]?) => do
    let metaNm := (← getCurrNamespace) ++ name.getId
    let globals := gs.getElems.map (·.getString)
    liftTermElabM do
      let sksE ← Term.elabTermEnsuringType sks
        (mkApp (mkConst ``List [.zero]) (mkConst ``Arm64ChunkMeta))
      Term.synthesizeSyntheticMVarsNoPostponing
      let skEs ← listElems (← instantiateMVars sksE) #[]
      let metas ← (skEs.mapM unquoteMeta : MetaM _)
      let (d0, starts) ← packImageMeta metas globals dup?.isNone
      addDef (metaNm ++ `d0) (mkConst ``ImageLit) (quoteLit d0) false
      let natPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat)
      addDef (metaNm ++ `starts) (mkApp (mkConst ``List [.zero]) natPairTy)
        (toExpr starts.toList) false

/-- Pass-2 instruction encoder using `ImageLit.encodeCodeSlice` (`locPc = 0`). -/
scoped syntax "arm64_encode_shard " ident " := " term:max " from " ident " at " num : command

scoped elab_rules : command
  | `(arm64_encode_shard $name:ident := $dirs from $metaId at $idx) => do
    let sliceNm := (← getCurrNamespace) ++ name.getId
    let metaD0Nm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `d0))
    let metaNm := metaD0Nm.getPrefix
    liftTermElabM do
      let dirsE ← elabClosedDirs dirs
      let starts ← readStarts metaNm
      let i := idx.getNat
      unless i + 1 < starts.size do
        throwError "arm64_encode_shard: shard index {i} out of range"
      let (pc0, _) := starts[i]!
      let codeE ← kwhnf (mkApp5 (mkConst ``ImageLit.encodeCodeSlice)
        (mkConst (metaNm ++ `d0)) dirsE (mkNatLit pc0) (mkNatLit 0) (mkNatLit 0))
      unless codeE.isAppOfArity ``Option.some 2 do
        throwError "arm64_encode_shard: shard {i} instruction encoding failed"
      let sliceNat ← natOf (codeE.getArg! 1)
      addDef sliceNm (mkConst ``Nat) (mkRawNatLit sliceNat) true

/-- Assemble computable `litNm : ImageLit` and `litNm.metaOk` from encoded slices. -/
scoped syntax "arm64_img_lit " ident " := " ident " with " term " exports " "[" str,* "]" : command

scoped elab_rules : command
  | `(arm64_img_lit $name:ident := $metaId with $slices exports [$gs,*]) => do
    let litNm := (← getCurrNamespace) ++ name.getId
    let globals := gs.getElems.map (·.getString)
    let metaD0Nm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `d0))
    let metaNm := metaD0Nm.getPrefix
    liftTermElabM do
      let slicesE ← Term.elabTermEnsuringType slices
        (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let sliceEs ← listElems (← instantiateMVars slicesE) #[]
      let starts ← readStarts metaNm
      unless sliceEs.size + 1 == starts.size do
        throwError "arm64_img_lit: expected {starts.size - 1} slices, got {sliceEs.size}"
      let d0 ← unquoteImageLit (mkConst (metaNm ++ `d0))
      let mut codeNat := 0
      for i in [0:sliceEs.size] do
        let s ← natOf (sliceEs[i]!)
        codeNat := codeNat ||| (s <<< (8 * starts[i]!.1))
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
    let metaD0Nm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (metaId.getId ++ `d0))
    let metaNm := metaD0Nm.getPrefix
    liftTermElabM do
      let dirsE ← elabClosedDirs dirs
      let starts ← readStarts metaNm
      let i := idx.getNat
      unless i + 1 < starts.size do
        throwError "arm64_walk_shard: shard index {i} out of range"
      let (pc0, m0) := starts[i]!
      let (pc1, m1) := starts[i + 1]!
      let natTy := mkConst ``Nat
      let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) natTy natTy
      let optTy := mkApp (mkConst ``Option [.zero]) pairTy
      let lhs := mkApp4 (mkConst ``ImageLit.walk) (mkConst litNm) dirsE (mkNatLit pc0) (mkNatLit m0)
      let rhs := mkApp2 (mkConst ``Option.some [.zero]) pairTy
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy natTy (mkNatLit pc1) (mkNatLit m1))
      addThm walkNm (mkApp2 (mkConst ``Eq.refl [.succ .zero]) optTy lhs)
        (some (mkApp3 (mkConst ``Eq [.succ .zero]) optTy lhs rhs))

/-- Compose `arm64_walk_shard`s into `litNm.{core, loaded, hosts}`. -/
scoped syntax "arm64_chain_image " ident " := " term:max " from " term:max
  " with " "[" term,* "]" " unique " term:max " proof " term:max : command

scoped elab_rules : command
  | `(arm64_chain_image $litId := $dirs from $chunks with [$walks,*]
        unique $u proof $hprog) => do
    let litNm ← liftCoreM <| Lean.resolveGlobalConstNoOverload litId
    liftTermElabM do
      let _ ← elabClosedDirs dirs
      let progTy := mkApp (mkConst ``List [.zero]) (mkConst ``Directive)
      let chunksE ← Term.elabTermEnsuringType chunks (mkApp (mkConst ``List [.zero]) progTy)
      let mut walkEs : Array Lean.Expr := #[]
      for w in walks.getElems do
        walkEs := walkEs.push (← instantiateMVars (← Term.elabTerm w none))
      let uE ← elabUnique? dirs (some u)
      let some uPf := uE | throwError "arm64_chain_image: missing uniqueness proof"
      let hprogE ← Term.elabTerm hprog none
      Term.synthesizeSyntheticMVarsNoPostponing
      let hprogE ← instantiateMVars hprogE
      let chunksE ← instantiateMVars chunksE
      let chunkEs ← listElems chunksE #[]
      unless chunkEs.size == walkEs.size do
        throwError "arm64_chain_image: chunk/walk count mismatch"
      let litC := mkConst litNm
      let natTy := mkConst ``Nat
      let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) natTy natTy
      let optTy := mkApp (mkConst ``Option [.zero]) pairTy
      let codeEndC := mkApp (mkConst ``ImageLit.codeEnd) litC
      let numLblC := mkApp (mkConst ``ImageLit.numLabels) litC
      let mut tailChunks := mkApp (mkConst ``List.nil [.zero]) progTy
      let mut chainPf ← mkAppM ``And.intro
        #[mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy codeEndC,
          mkApp2 (mkConst ``Eq.refl [.succ .zero]) natTy numLblC]
      for revIdx in [0:chunkEs.size] do
        let i := chunkEs.size - 1 - revIdx
        let dsE := chunkEs[i]!
        let wE := walkEs[i]!
        let wTy ← whnf (← inferType wE)
        unless wTy.isAppOfArity ``Eq 3 do
          throwError "arm64_chain_image: walk {i} is not an equality"
        let lhs := wTy.getArg! 1
        let rhs := wTy.getArg! 2
        let pc0 := lhs.getArg! 2
        let m0 := lhs.getArg! 3
        let rhsPair := rhs.getArg! 1
        let pc1 := rhsPair.getArg! 2
        let m1 := rhsPair.getArg! 3
        let pAnd ← mkAppM ``And.intro #[wE, chainPf]
        let pM := mkApp4 (mkConst ``Exists.intro [.succ .zero]) natTy
          (.lam `mMid natTy (mkAppN (mkConst ``And)
            #[mkApp3 (mkConst ``Eq [.succ .zero]) optTy
                (mkApp4 (mkConst ``ImageLit.walk) litC dsE pc0 m0)
                (mkApp2 (mkConst ``Option.some [.zero]) pairTy
                  (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy natTy pc1 (.bvar 0))),
              mkAppN (mkConst ``WalkChainOk) #[litC, tailChunks, pc1, codeEndC, .bvar 0, numLblC]])
            .default)
          m1 pAnd
        let pPc := mkApp4 (mkConst ``Exists.intro [.succ .zero]) natTy
          (.lam `pcMid natTy
            (mkApp2 (mkConst ``Exists [.succ .zero]) natTy
              (.lam `mMid natTy (mkAppN (mkConst ``And)
                #[mkApp3 (mkConst ``Eq [.succ .zero]) optTy
                    (mkApp4 (mkConst ``ImageLit.walk) litC dsE pc0 m0)
                    (mkApp2 (mkConst ``Option.some [.zero]) pairTy
                      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy natTy (.bvar 1) (.bvar 0))),
                  mkAppN (mkConst ``WalkChainOk)
                    #[litC, tailChunks, .bvar 1, codeEndC, .bvar 0, numLblC]])
                .default))
            .default)
          pc1 pM
        chainPf := pPc
        tailChunks := mkApp3 (mkConst ``List.cons [.zero]) progTy dsE tailChunks
      let walkAll ← mkAppM ``ImageLit.walk_of_chain #[litC, chunksE, mkNatLit 0, codeEndC,
        mkNatLit 0, numLblC, chainPf]
      let walkDirs ← mkAppM ``Eq.mp #[← mkAppM ``congrArg
        #[.lam `p progTy (mkApp3 (mkConst ``Eq [.succ .zero]) optTy
            (mkApp4 (mkConst ``ImageLit.walk) litC (.bvar 0) (mkNatLit 0) (mkNatLit 0))
            (mkApp2 (mkConst ``Option.some [.zero]) pairTy
              (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natTy natTy codeEndC numLblC))) .default,
          ← mkAppM ``Eq.symm #[hprogE]],
        walkAll]
      let coreNm := litNm ++ `core
      addThm coreNm (← mkAppM ``checkImageCore_of_walk #[mkConst (litNm ++ `metaOk), walkDirs])
      let hu ← mkAppM ``ImageLit.prog_labelsUnique #[litC, uPf]
      addThm (litNm ++ `loaded) (← mkAppM ``checkImageCore_loaded #[mkConst coreNm, hu])
      addThm (litNm ++ `hosts) (← mkAppM ``checkImageCore_hosts #[mkConst coreNm, hu])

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
