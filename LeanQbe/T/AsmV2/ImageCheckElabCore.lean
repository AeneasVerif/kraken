module

public meta import Lean
public meta import LeanQbe.T.Native.Image

/-!
# Shared ISA-Agnostic Image Elaborator Core (`ImageCheckElabCore`)

Zero `Amd64` / `Arm64` / `Kraken` imports (`0/15` strict ISA firewall): provides the shared
`MetaM` / `CommandElabM` infrastructure used by both `LeanQbe.T.Amd64.AsmV2.ImageCheckElab` and
`LeanQbe.T.Arm64.AsmV2.ImageCheckElab`:

- Kernel reduction & literal unquoting (`kwhnf`, `natOf`, `strOf`, `exprListOf`, `strListOf`,
  `readProd2`, `readStrNatList`, `readStarts2`, `readStarts3`, `codesExprToString`).
- Expression & declaration emitters (`lit`, `mkPairTy`, `mkPair`, `mkListTy`, `mkListExpr`,
  `mkNatList`, `mkStrNatList`, `addDef`, `addThm`, `addEqThm`, `addEqTrue`,
  `emitCodeImageDecls`).
- Shared command & shard combinators (`elabChecked`, `elabTermArray`, `resolveNsPrefix`,
  `checkShardRange`, `assembleShardedNat`, `introExistsTower`, `foldBackwardChain`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.AsmV2.ImageCheckElabCore

meta section

open Lean Meta Elab Command
open LeanQbe.T.Native

/-! ## 1. Kernel Reduction & Literal Extraction -/

/-- Reduce `e` to WHNF in the Lean kernel and strip metadata. -/
def kwhnf (cmd : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "{cmd}: kernel reduction failed on{indentExpr e}"

/-- Extract a `Nat` literal from `e` via kernel WHNF (with `Meta.evalNat` fallback). -/
def natOf (cmd what : String) (e : Lean.Expr) : MetaM Nat := do
  let w ← kwhnf cmd e
  match w with
  | .lit (.natVal n) => return n
  | _ =>
    if let some n ← Meta.evalNat w then return n
    throwError "{cmd}: {what} did not reduce to a Nat literal:{indentExpr w}"

/-- Extract a `String` literal from `e` via kernel WHNF. -/
def strOfExpr (cmd what : String) (e : Lean.Expr) : MetaM String := do
  match ← kwhnf cmd e with
  | .lit (.strVal s) => return s
  | w => throwError "{cmd}: {what} is not a string literal:{indentExpr w}"

/-- Extract element expressions of a kernel-reducible `List` literal. -/
def exprListOf (cmd what : String) (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut cur ← kwhnf cmd e
  let mut acc : Array Lean.Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (cur.getArg! 1)
    cur ← kwhnf cmd (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "{cmd}: {what} does not reduce to a list literal:{indentExpr cur}"
  return acc

/-- Extract a `List String` literal from `e`. -/
def strListOf (cmd : String) (e : Lean.Expr) : MetaM (List String) := do
  let es ← exprListOf cmd "exports" e
  es.toList.mapM (strOfExpr cmd "export name")

/-- Decode a literal `List Nat` of Unicode scalar values into a `String`. -/
def codesExprToString (cmd : String) (e : Lean.Expr) : MetaM String := do
  let mut cur := e.consumeMData
  let mut cs : Array Char := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let c ← match (cur.getArg! 1).consumeMData with
      | .lit (.natVal n) => pure (Char.ofNat n)
      | x => Char.ofNat <$> natOf cmd "char code" x
    cs := cs.push c
    cur := (cur.getArg! 2).consumeMData
  return String.ofList cs.toList

/-! ## 2. Byte Packing & `Expr` / Declaration Builders -/

/-- Raw `Nat` literal expression. -/
def lit (n : Nat) : Lean.Expr := mkRawNatLit n

/-- Split a sentineled byte literal into `(length, little-endian value)`. -/
def unpackBytes (v : Nat) : Nat × Nat :=
  let len := v.log2 / 8
  (len, v - 2 ^ (8 * len))

/-- Unsentineled little-endian `Nat` encoding of `ba`. -/
def littleEndianByteArray (ba : ByteArray) : Nat :=
  encodeByteArray ba - (1 <<< (8 * ba.size))

/-- Build `Prod a b` type in `Type 0`. -/
def mkPairTy (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) a b

/-- Build `Prod.mk a b` value in `Type 0`. -/
def mkPair (aTy bTy a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) aTy bTy a b

/-- Build `List a` type in `Type 0`. -/
def mkListTy (a : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``List [.zero]) a

/-- Build a `List elemTy` literal expression from element expressions. -/
def mkListExpr (elemTy : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
  es.foldr (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) elemTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) elemTy)

/-- Build a `List Nat` literal expression. -/
def mkNatList (ns : List Nat) : Lean.Expr :=
  mkListExpr (mkConst ``Nat) (ns.map lit)

/-- Build a `List (String × Nat)` literal expression. -/
def mkStrNatList (ps : Array (String × Nat)) : Lean.Expr :=
  let strTy := mkConst ``String
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy strTy natTy
  mkListExpr pairTy (ps.toList.map fun p => mkPair strTy natTy (mkStrLit p.1) (lit p.2))

/-- Add an exposed definition (`compileIt = true` compiles it; `false` marks noncomputable). -/
def addDef (declNm : Name) (ty val : Lean.Expr) (compileIt : Bool) : CoreM Unit := do
  let d := Declaration.defnDecl {
    name := declNm, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }
  addDecl d (forceExpose := true)
  if compileIt then compileDecl d else modifyEnv (Lean.addNoncomputable · declNm)

/-- Add a theorem declaration, inferring its type when `type?` is `none`. -/
def addThm (declNm : Name) (val : Lean.Expr) (type? : Option Lean.Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some t => pure t
    | none => instantiateMVars (← inferType val)
  addDecl (.thmDecl { name := declNm, levelParams := [], type, value := val })

/-- Add an equality theorem `declNm : lhs = rhs` proved by `Eq.refl lhs`. -/
def addEqThm (declNm : Name) (ty lhs rhs : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl {
    name := declNm, levelParams := [],
    type := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs,
    value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty lhs })

/-- Add a boolean equality theorem `declNm : lhs = true` proved by `Eq.refl lhs`. -/
def addEqTrue (declNm : Name) (lhs : Lean.Expr) : CoreM Unit :=
  addEqThm declNm (mkConst ``Bool) lhs (mkConst ``Bool.true)

/-- Emit `imgNm.{textNat, len, entries, valid}` and `imgNm : CodeImage`. -/
def emitCodeImageDecls (archE : Lean.Expr) (imgNm : Name) (textVal totalLen : Nat)
    (entriesE exportsE : Lean.Expr) : CoreM Unit := do
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  addDef textNm natTy (lit textVal) true
  addDef lenNm natTy (lit totalLen) true
  addDef entriesNm entriesTy entriesE true
  addDef imgNm (mkConst ``CodeImage)
    (mkApp3 (mkConst ``CodeImage.ofNat) archE (mkConst textNm) (mkConst entriesNm)) true
  addEqTrue (imgNm ++ `valid)
    (mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
      (mkConst entriesNm) exportsE)

/-! ## 3. Term Elaboration, Name Resolution, and Metadata Unquoting -/

/-- Elaborate `stx` at expected type `ty`, optionally checking it is closed
(`hasExprMVar`/`hasFVar`). -/
def elabChecked (stx : Term) (ty : Lean.Expr) (closedErr? : Option String := none) :
    TermElabM Lean.Expr := do
  let e ← Term.elabTermEnsuringType stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if let some err := closedErr? then
    if e.hasExprMVar || e.hasFVar then
      throwError "{err}"
  return e

/-- Elaborate an array of untyped term arguments and instantiate metavariables. -/
def elabTermArray (stxs : Array Term) : TermElabM (Array Lean.Expr) := do
  let mut out := Array.mkEmpty stxs.size
  for s in stxs do
    out := out.push (← Term.elabTerm s none)
  Term.synthesizeSyntheticMVarsNoPostponing
  out.mapM instantiateMVars

/-- Resolve `id.suffix` in the global environment and return its declaration prefix. -/
def resolveNsPrefix (id : Ident) (suffix : Name) : CommandElabM Name := do
  let nm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (id.getId ++ suffix))
  return nm.getPrefix

/-- Unquote a `Prod.mk` pair expression via kernel WHNF. -/
def readProd2 (cmd what : String) (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let w ← kwhnf cmd e
  unless w.isAppOfArity ``Prod.mk 4 do
    throwError "{cmd}: expected {what} pair, got{indentExpr w}"
  return (w.getArg! 2, w.getArg! 3)

/-- Unquote a `List (String × Nat)` expression via kernel WHNF. -/
def readStrNatList (cmd what : String) (e : Lean.Expr) :
    MetaM (Array (String × Nat)) := do
  let es ← exprListOf cmd what e
  let mut out := Array.mkEmpty es.size
  for pe in es do
    let (sE, nE) ← readProd2 cmd what pe
    out := out.push (← strOfExpr cmd "label name" sE, ← natOf cmd "label offset" nE)
  return out

/-- Read `metaNm.starts : List (Nat × Nat)`. -/
def readStarts2 (cmd : String) (metaNm : Name) : MetaM (Array (Nat × Nat)) := do
  let es ← exprListOf cmd "meta starts" (mkConst (metaNm ++ `starts))
  let mut out := Array.mkEmpty es.size
  for e in es do
    let (aE, bE) ← readProd2 cmd "starts" e
    out := out.push (← natOf cmd "start pc" aE, ← natOf cmd "start m" bE)
  return out

/-- Read `metaNm.starts : List (Nat × Nat × Nat)`. -/
def readStarts3 (cmd : String) (metaNm : Name) : MetaM (Array (Nat × Nat × Nat)) := do
  let es ← exprListOf cmd "meta starts" (mkConst (metaNm ++ `starts))
  let mut out := Array.mkEmpty es.size
  for e in es do
    let (pcE, restE) ← readProd2 cmd "starts triple" e
    let (brE, liE) ← readProd2 cmd "starts pair" restE
    out := out.push
      (← natOf cmd "start pc" pcE, ← natOf cmd "start br" brE, ← natOf cmd "start li" liE)
  return out

/-! ## 4. Sharded Assembly & Existential Chain Builders -/

/-- Validate chunk index `idx` and return `(starts[idx]!, starts[idx + 1]!)`. -/
def checkShardRange {α : Type} (cmd : String) (starts : Array α) (idx : Nat) :
    MetaM (α × α) := do
  if h : idx + 1 < starts.size then
    return (starts[idx], starts[idx + 1])
  else
    throwError "{cmd}: chunk index {idx} out of range (starts={starts.size})"

/-- Assemble per-shard `Nat` byte slices shifted by `8 * offsets[i]` into one `Nat`. -/
def assembleShardedNat (cmd : String) (offsets : Array Nat) (shardsE : Lean.Expr)
    (initVal : Nat := 0) (useOr : Bool := true) : MetaM Nat := do
  let shardEs ← exprListOf cmd "encoded shards" shardsE
  unless shardEs.size + 1 == offsets.size do
    throwError "{cmd}: expected {offsets.size - 1} shards, got {shardEs.size}"
  let mut acc := initVal
  for i in [0:shardEs.size] do
    let s ← natOf cmd s!"shard {i}" shardEs[i]!
    let shifted := s <<< (8 * offsets[i]!)
    acc := if useOr then acc ||| shifted else acc + shifted
  return acc

/-- Wrap `proof : mkConj wits` in nested `Exists.intro`s for `vars = #[(nm, ty, wit), ...]`. -/
def introExistsTower (vars : Array (Name × Lean.Expr × Lean.Expr))
    (mkConj : Array Lean.Expr → MetaM Lean.Expr) (proof : Lean.Expr) :
    MetaM Lean.Expr := do
  let declInfos := vars.map fun (nm, ty, _) => (nm, fun _ => pure ty)
  Meta.withLocalDeclsD declInfos fun fvars => do
    let wits := vars.map (·.2.2)
    let mut exProp ← mkConj fvars
    let mut curPf := proof
    for revIdx in [0:vars.size] do
      let i := vars.size - 1 - revIdx
      let (nm, ty, wit) := vars[i]!
      let bodyFull := exProp.abstract #[fvars[i]!]
      let lamFull := Lean.Expr.lam nm ty bodyFull .default
      let mut bodyIntro := exProp
      for k in [0:i] do
        bodyIntro := (bodyIntro.abstract #[fvars[k]!]).instantiate1 wits[k]!
      let lamIntro := Lean.Expr.lam nm ty (bodyIntro.abstract #[fvars[i]!]) .default
      curPf := mkApp4 (mkConst ``Exists.intro [.succ .zero]) ty lamIntro wit curPf
      exProp := mkApp2 (mkConst ``Exists [.succ .zero]) ty lamFull
    return curPf

/-- Fold chunk proofs backwards from `basePf` into a nested existential `ChainOk` proof. -/
def foldBackwardChain (cmd : String) (dsEs chkEs : Array Lean.Expr) (nilList : Lean.Expr)
    (consList : Lean.Expr → Lean.Expr → Lean.Expr) (basePf : Lean.Expr)
    (stepFn : Nat → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr →
      MetaM (Array (Name × Lean.Expr × Lean.Expr) × (Array Lean.Expr → MetaM Lean.Expr))) :
    MetaM Lean.Expr := do
  unless dsEs.size == chkEs.size do
    throwError "{cmd}: chunk/proof count mismatch"
  let mut tail := nilList
  let mut chainPf := basePf
  for revIdx in [0:dsEs.size] do
    let i := dsEs.size - 1 - revIdx
    let dsE := dsEs[i]!
    let chkE := chkEs[i]!
    let chkTy ← whnf (← inferType chkE)
    let (vars, mkConj) ← stepFn i dsE chkE chkTy tail
    let pAnd ← mkAppM ``And.intro #[chkE, chainPf]
    chainPf ← introExistsTower vars mkConj pAnd
    tail := consList dsE tail
  return chainPf

end

end LeanQbe.T.AsmV2.ImageCheckElabCore

end
