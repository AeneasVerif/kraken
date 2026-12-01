module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public meta import Lean
public meta import LeanQbe.T.Amd64.AsmV2.ImageCheck

/-!
# `x64_native_image`: Emit and Validate an x86-64 Image Literal (`Amd64.AsmV2.ImageCheckElab`)

`x64_native_image img := prog exports ["f", "g"]` turns a closed Kraken x86-64 program term into
a kernel-validated code image, with **zero** `unsafe`, **zero** compiled evaluation of `prog`, and
**zero** trusted assembler: every number it computes is untrusted and is accepted only because
the kernel evaluates `checkImage` on the result.

Steps (all reductions by `Lean.Kernel.whnf`):
1. Walk `prog`, reducing `dirSketch` on each directive to one `Nat` literal (kind, length, bytes).
2. Lay the program out natively, resolve every label reference, and reduce `instrBytesAt` for the
   instructions whose bytes depend on a label offset.
3. Emit `img.textNat` (sentineled `Nat` literal), `img.len`, `img.entries`, `img.witness`,
   `img : CodeImage := CodeImage.ofNat .x86_64 img.textNat img.entries`, and the kernel-checked
   - `img.check : checkImage rc prog img.witness img.textNat img.len img.entries =
       some img.witness.expected` (`Eq.refl`),
   - `img.valid : CodeImage.checkValidNat img.textNat img.len img.entries exports = true`,
   - `img.hostOf : Int64 → Host := x64V2HostOfCheck img.check`,
   - `img.loaded`: at every non-wrapping base, `prog.IsInfixAt (img.hostOf base).prog 0` and
     `X64V2CodeLoaded XedKrakenDecodeRel img base (img.hostOf base)`.

`img.valid` and `img.loaded` are exactly the image-side arguments of `Amd64.Native.realize`.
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
  | w => throwError "x64_native_image: {what} did not reduce to a Nat literal:{indentExpr w}"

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

/-- Pass 1: reduce `dirSketch` on every directive and lay the program out. -/
private def sketchProgram (rcE progE : Lean.Expr) : MetaM (Array Item × Nat) := do
  let mut cur ← kwhnf progE
  let mut items : Array Item := #[]
  let mut pc := 0
  let mut br := 0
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
  return (items, pc)

private def mkNatList (ns : List Nat) : Lean.Expr :=
  ns.foldr (fun n acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (lit n) acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

/-- Path-indexed `LabelTree` literal over `es` (entry `k` at index `k + 1`). -/
private partial def mkTree (es : Array Lean.Expr) (d b : Nat) : Lean.Expr :=
  let idx := b + (1 <<< d)
  if idx > es.size then mkConst ``LabelTree.leaf
  else mkApp3 (mkConst ``LabelTree.node) (mkTree es (d + 1) b) es[idx - 1]!
    (mkTree es (d + 1) idx)

private def addDef (declNm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  addDecl (.defnDecl {
    name := declNm, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }) (forceExpose := true)
  modifyEnv (Lean.addNoncomputable · declNm)

private def addEqThm (declNm : Name) (ty lhs rhs : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl {
    name := declNm, levelParams := [],
    type := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs,
    value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty lhs })

/-- Core of `x64_native_image`: build the literal and witness for `progE` and emit all
declarations under `declNm`. -/
def emitX64NativeImage (declNm : Name) (rcE progE exportsE : Lean.Expr) : MetaM Unit := do
  let globals ← strListOf exportsE
  let (items, total) ← sketchProgram rcE progE
  -- Label table in program order.
  let mut labels : Array (String × Nat) := #[]
  let mut idxOf : Std.HashMap String Nat := {}
  for it in items do
    if it.kind == 0 then
      if idxOf.contains it.name then
        throwError "x64_native_image: duplicate label '{it.name}'"
      labels := labels.push (it.name, it.pc)
      idxOf := idxOf.insert it.name labels.size
  let nL := labels.size
  -- Pass 2: bytes of label-dependent instructions; hints; collected-pair indices; text bytes.
  let mut text := ByteArray.emptyWithCapacity total
  let mut hints : Array Nat := #[]
  let mut syms : List Nat := []
  let mut li := 1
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
  unless text.size == total do
    throwError "x64_native_image: internal layout error"
  -- Rank permutation by `codeKey`.
  let codes := labels.map fun p => p.1.toList.map Char.toNat
  let keys := codes.map codeKey
  let order := (Array.range nL).qsort (fun i j => keys[i]! < keys[j]!)
  let mut rank : Array Nat := Array.replicate nL 0
  for r in [0:nL] do
    rank := rank.set! order[r]! (r + 1)
  let entryEs : Array Lean.Expr := (Array.range nL).map fun i =>
    mkApp4 (mkConst ``LabelEntry.mk) (mkNatList codes[i]!) (lit labels[i]!.2) (lit rank[i]!)
      (lit (order[i]! + 1))
  -- Exported entries.
  let mut entries : Array (String × Nat) := #[]
  let mut entryHints : Array Nat := #[]
  for g in globals do
    let some h := idxOf[g]? | throwError "x64_native_image: missing entry symbol '{g}'"
    entries := entries.push (g, labels[h - 1]!.2)
    entryHints := entryHints.push h
  -- Declarations.
  let natTy := mkConst ``Nat
  let strTy := mkConst ``String
  let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) strTy natTy
  let entriesTy := mkApp (mkConst ``List [.zero]) pairTy
  let entriesE := entries.toList.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) pairTy
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) strTy natTy (mkStrLit e.1) (lit e.2)) acc)
    (mkApp (mkConst ``List.nil [.zero]) pairTy)
  let witnessE := mkApp5 (mkConst ``ImageWitness.mk) (mkTree entryEs 0 0) (lit nL)
    (mkNatList hints.toList) (mkNatList entryHints.toList) (mkNatList (syms ++ entryHints.toList))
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
  addDef textNm natTy (lit (encodeByteArray text))
  addDef lenNm natTy (lit total)
  addDef entriesNm entriesTy entriesE
  addDef witnessNm (mkConst ``ImageWitness) witnessE
  addDef declNm (mkConst ``CodeImage) imgE
  addEqThm checkNm resTy checkLhs checkRhs
  addEqThm (declNm ++ `valid) (mkConst ``Bool) validLhs (mkConst ``Bool.true)
  addDef (declNm ++ `hostOf)
    (.forallE `base (mkConst ``Int64) (mkConst ``_root_.Host) .default) hostE
  let loadedTy ← inferType loadedE
  addDecl (.thmDecl {
    name := declNm ++ `loaded, levelParams := [], type := loadedTy, value := loadedE })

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
      let rcE ← match rc? with
        | some rc => Term.elabTermEnsuringType rc (mkConst ``LeanQbe.T.Asm.RelaxChoices)
        | none => pure (mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32)
      let progE ← Term.elabTermEnsuringType prog (mkConst ``_root_.Program)
      let gsE ← Term.elabTermEnsuringType gs (mkApp (mkConst ``List [.zero]) (mkConst ``String))
      Term.synthesizeSyntheticMVarsNoPostponing
      emitX64NativeImage declNm (← instantiateMVars rcE) (← instantiateMVars progE)
        (← instantiateMVars gsE)

end

end LeanQbe.T.Amd64.AsmV2.ImageCheck

end
