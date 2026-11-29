module

public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.LayoutElab
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public meta import LeanQbe.T.Frontend.C0.Parser
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.LayoutElab
public meta import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public meta import Lean.Elab.Command

/-!
# `c0_record_bytes!`: C0 struct-to-bytes views and `@[fc_bytes]` lemmas

Generates for each supported non-union C0 `struct S`:
* `structure S` with `BitVec (8 * sizeof f)` fields for all scalar fields (including recursively
  flattened embedded non-union structs as `<outer>_<inner>`) plus explicit `_pad<k> : BitVec _ := 0`
  slots tiling every alignment gap and trailing padding byte;
* `S.sizeof : Nat`, `S.toBytes : S → List UInt8` (balanced binary tree of `Int.toBytes`), and
  `S.fromBytes : List UInt8 → S`;
* Direct kernel-checked proof terms (depth `≤ ⌈log₂ N⌉`, no tactics):
  - `[grind hom] S.toBytes_length`
  - `@[fc_bytes] S.slice_<f>` and `@[fc_bytes] S.set_<f>_toBytes` for every non-pad field `f`
  - `S.fromBytes_toBytes`, `S.toBytes_fromBytes`, `S.toBytes_inj`, and `S.of_region`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open Lean Elab Command Meta

/-- A contiguous byte slot in a laid-out struct (either a scalar C field or explicit padding). -/
meta structure Slot where
  name : String
  off : Nat
  bytes : Nat
  bits : Nat
  isPad : Bool
  deriving Repr, Inhabited

/-- Balanced binary tree over contiguous struct slots (`depth ≤ ⌈log₂ N⌉`). -/
meta inductive BTree where
  | leaf (idx : Nat) (slot : Slot)
  | node (left right : BTree) (startOff leftBytes totalBytes : Nat)
  deriving Inhabited

meta def BTree.startOff : BTree → Nat
  | .leaf _ s => s.off
  | .node _ _ o _ _ => o

meta def BTree.totalBytes : BTree → Nat
  | .leaf _ s => s.bytes
  | .node _ _ _ _ t => t

meta partial def buildBTree (slots : Array Slot) (lo hi : Nat) : BTree :=
  if lo + 1 == hi then
    .leaf lo slots[lo]!
  else
    let mid := (lo + hi) / 2
    let l := buildBTree slots lo mid
    let r := buildBTree slots mid hi
    .node l r l.startOff l.totalBytes (l.totalBytes + r.totalBytes)

/-- Strict recursive scalar-field flattener. Rejects unions, floats, bitfields, and arrays rather
than silently dropping bytes. Supports `8/16/32/64`-bit integers, pointers, `bool` (8 bits), and
recursively flattened embedded non-union structs. -/
meta def collectScalarFields? (env : LayoutEnv) (lay : AggregateLayout) :
    Except String (List LayoutField) :=
  go 64 "" 0 lay
where
  go : Nat → String → Nat → AggregateLayout → Except String (List LayoutField)
    | 0, _, _, _ => throw "struct nesting depth exceeded"
    | fuel + 1, pfx, baseOff, lay => do
      if lay.isUnion then
        throw "unsupported union aggregate"
      let mut out : List LayoutField := []
      for (nm, loc) in lay.fields do
        let full := if pfx.isEmpty then nm else s!"{pfx}_{nm}"
        match loc with
        | .bitfield .. =>
          throw s!"unsupported bitfield '{full}'"
        | .regular off ty _ =>
          let absOff := baseOff + off
          match scalarBits env ty with
          | some b =>
            out := out ++ [⟨full, absOff, b⟩]
          | none =>
            match ← resolveType env ty with
            | .bool =>
              out := out ++ [⟨full, absOff, 8⟩]
            | .structRef tag =>
              match env.structs.get? tag with
              | some subLay =>
                out := out ++ (← go fuel full absOff subLay)
              | none =>
                throw s!"incomplete or unknown struct '{tag}' for field '{full}'"
            | .anonAggregate false fields =>
              let subLay ← layoutAggregate env false fields
              out := out ++ (← go fuel full absOff subLay)
            | .anonAggregate true _ =>
              throw s!"unsupported union field '{full}'"
            | .unionRef tag =>
              throw s!"unsupported union field '{full}' (union '{tag}')"
            | .array _ _ =>
              throw s!"unsupported array field '{full}'"
            | .f64 =>
              throw s!"unsupported float field '{full}'"
            | other =>
              throw s!"unsupported field '{full}' of type {repr other}"
      return out

/-- Sort scalar fields by offset, verify non-overlap, and tile `[0, totalSize)` contiguously with
explicit `_pad<k>` slots for alignment gaps and trailing padding. -/
meta def buildSlots? (structName : String) (totalSize : Nat) (fs : List LayoutField) :
    Except String (Array Slot) := do
  if totalSize == 0 then
    throw s!"struct '{structName}' has size 0"
  let sorted := fs.toArray.qsort (fun a b => a.off < b.off)
  let mut curOff : Nat := 0
  let mut padIdx : Nat := 0
  let mut slots : Array Slot := #[]
  for f in sorted do
    let fBytes := f.bits / 8
    if fBytes == 0 || f.bits != 8 * fBytes then
      throw s!"unsupported field bit width {f.bits} for '{f.name}' in struct '{structName}'"
    if f.off < curOff then
      throw s!"overlapping fields in struct '{structName}' at offset {f.off} < {curOff}"
    if f.off > curOff then
      let gap := f.off - curOff
      slots := slots.push {
        name := s!"_pad{padIdx}", off := curOff, bytes := gap, bits := 8 * gap, isPad := true
      }
      padIdx := padIdx + 1
    slots := slots.push {
      name := f.name, off := f.off, bytes := fBytes, bits := f.bits, isPad := false
    }
    curOff := f.off + fBytes
  if curOff > totalSize then
    throw s!"fields exceed struct '{structName}' size ({curOff} > {totalSize})"
  if curOff < totalSize then
    let gap := totalSize - curOff
    slots := slots.push {
      name := s!"_pad{padIdx}", off := curOff, bytes := gap, bits := 8 * gap, isPad := true
    }
    curOff := totalSize
  if slots.isEmpty then
    throw s!"struct '{structName}' produced 0 slots"
  -- Sanity check: contiguous tiling of `[0, totalSize)` and unique slot names.
  let mut checkOff : Nat := 0
  let mut seen : Std.HashSet String := {}
  for sl in slots do
    if sl.off != checkOff || sl.bytes == 0 || sl.bits != 8 * sl.bytes then
      throw s!"internal error: non-contiguous slot '{sl.name}' in struct '{structName}'"
    if seen.contains sl.name then
      throw s!"duplicate field/slot name '{sl.name}' in struct '{structName}'"
    seen := seen.insert sl.name
    checkOff := checkOff + sl.bytes
  if checkOff != totalSize then
    throw s!"internal error: slots cover {checkOff} bytes, expected {totalSize} in '{structName}'"
  return slots

private meta def q (s : String) : String := s!"«{s}»"

private meta def treeToBytesSrc : BTree → String
  | .leaf _ slot => s!"Int.toBytes {slot.bytes} s.{q slot.name}.toInt"
  | .node l r _ _ _ => s!"({treeToBytesSrc l} ++ {treeToBytesSrc r})"

private meta def elabRecordCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_record_bytes!>" with
  | .ok stx => elabCommand stx
  | .error err => throwError "c0_record_bytes!: generated code does not parse: {err}\n{src}"

/-- Pre-cached `Lean.Expr` constants and instances for fast O(1) proof-term construction. -/
private meta structure ProofCtx where
  u8Ty : Lean.Expr
  listU8Ty : Lean.Expr
  natTy : Lean.Expr
  boolTy : Lean.Expr
  instAppendU8 : Lean.Expr
  instAddNat : Lean.Expr
  instSubNat : Lean.Expr
  instLENat : Lean.Expr
  bvToIntC : Lean.Expr
  intToBytesC : Lean.Expr
  intOfBytesC : Lean.Expr
  bvOfIntC : Lean.Expr
  listTakeC : Lean.Expr
  listDropC : Lean.Expr
  listLenC : Lean.Expr

private meta def mkProofCtx : MetaM ProofCtx := do
  let u8Ty := mkConst ``UInt8
  let listU8Ty := mkApp (mkConst ``List [.zero]) u8Ty
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let dummyL ← mkFreshExprMVar listU8Ty
  let dummyN ← mkFreshExprMVar natTy
  let appE ← mkAppM ``HAppend.hAppend #[dummyL, dummyL]
  let addE ← mkAppM ``HAdd.hAdd #[dummyN, dummyN]
  let subE ← mkAppM ``HSub.hSub #[dummyN, dummyN]
  let leE ← mkAppM ``LE.le #[dummyN, dummyN]
  return {
    u8Ty, listU8Ty, natTy, boolTy
    instAppendU8 := appE.getArg! 3
    instAddNat := addE.getArg! 3
    instSubNat := subE.getArg! 3
    instLENat := leE.getArg! 1
    bvToIntC := mkConst ``BitVec.toInt
    intToBytesC := mkConst ``Int.toBytes
    intOfBytesC := mkConst ``Int.ofBytes
    bvOfIntC := mkConst ``BitVec.ofInt
    listTakeC := mkApp (mkConst ``List.take [.zero]) u8Ty
    listDropC := mkApp (mkConst ``List.drop [.zero]) u8Ty
    listLenC := mkApp (mkConst ``List.length [.zero]) u8Ty
  }

namespace ProofCtx

private meta def mkAppend (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HAppend.hAppend [.zero, .zero, .zero])
    c.listU8Ty c.listU8Ty c.listU8Ty c.instAppendU8 a b

private meta def mkAdd (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero])
    c.natTy c.natTy c.natTy c.instAddNat a b

private meta def mkSub (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HSub.hSub [.zero, .zero, .zero])
    c.natTy c.natTy c.natTy c.instSubNat a b

private meta def mkLE (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) c.natTy c.instLENat a b

private meta def mkTake (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listTakeC n l

private meta def mkDrop (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listDropC n l

private meta def mkLen (c : ProofCtx) (l : Lean.Expr) : Lean.Expr :=
  mkApp c.listLenC l

private meta def mkLeafBytes (c : ProofCtx) (slot : Slot) (v : Lean.Expr) : Lean.Expr :=
  mkApp2 c.intToBytesC (mkNatLit slot.bytes) (mkApp2 c.bvToIntC (mkNatLit slot.bits) v)

private meta def mkEqNat (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.one]) c.natTy a b

private meta def mkEqList (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.one]) c.listU8Ty a b

private meta def mkNatRefl (c : ProofCtx) (a : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) c.natTy a

private meta def mkTrans (_ : ProofCtx) (u : Level) (α a b c_e h1 h2 : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``Eq.trans [u]) α a b c_e h1 h2

private meta def mkSymm (_ : ProofCtx) (u : Level) (α a b h : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Eq.symm [u]) α a b h

private meta def mkCongrArg (_ : ProofCtx) (u v : Level) (α β a1 a2 f h : Lean.Expr) :
    Lean.Expr :=
  mkApp6 (mkConst ``congrArg [u, v]) α β a1 a2 f h

private meta def mkNatLeProof (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  let prop := c.mkLE a b
  let dec := mkApp2 (mkConst ``Nat.decLe) a b
  let eqRefl := mkApp2 (mkConst ``Eq.refl [.one]) c.boolTy (mkConst ``Bool.true)
  mkApp3 (mkConst ``of_decide_eq_true) prop dec eqRefl

/-- Rewrite `lhs ≤ rhs` using `h : rhs = rhs'` given a proof of `lhs ≤ rhs'`. -/
private meta def mkLeRightRw (c : ProofCtx) (lhs rhs rhs' hEq hLe : Lean.Expr) : Lean.Expr :=
  let p := mkLambda `n .default c.natTy (c.mkLE lhs (mkBVar 0))
  let hPropEq := mkApp6 (mkConst ``congrArg [.one, .one])
    c.natTy (mkSort .zero) rhs rhs' p hEq
  mkApp4 (mkConst ``Eq.mpr [.zero]) (c.mkLE lhs rhs) (c.mkLE lhs rhs') hPropEq hLe

/-- Rewrite `lhs ≤ rhs` using `h : lhs = lhs'` given a proof of `lhs' ≤ rhs`. -/
private meta def mkLeLeftRw (c : ProofCtx) (lhs lhs' rhs hEq hLe : Lean.Expr) : Lean.Expr :=
  let p := mkLambda `n .default c.natTy (c.mkLE (mkBVar 0) rhs)
  let hPropEq := mkApp6 (mkConst ``congrArg [.one, .one])
    c.natTy (mkSort .zero) lhs lhs' p hEq
  mkApp4 (mkConst ``Eq.mpr [.zero]) (c.mkLE lhs rhs) (c.mkLE lhs' rhs) hPropEq hLe

end ProofCtx

/-- Cached `Lean.Expr` and length proof for every node of a `BTree` instantiated at `s`. -/
private meta inductive BTreeInfo where
  | leaf (idx : Nat) (slot : Slot) (expr lenPf : Lean.Expr)
  | node (left right : BTreeInfo) (startOff leftBytes totalBytes : Nat) (expr lenPf : Lean.Expr)

private meta def BTreeInfo.expr : BTreeInfo → Lean.Expr
  | .leaf _ _ e _ => e
  | .node _ _ _ _ _ e _ => e

private meta def BTreeInfo.lenPf : BTreeInfo → Lean.Expr
  | .leaf _ _ _ p => p
  | .node _ _ _ _ _ _ p => p

private meta def buildBTreeInfo (c : ProofCtx) (fieldVals : Array Lean.Expr) : BTree → BTreeInfo
  | .leaf idx slot =>
    let v := fieldVals[idx]!
    let vInt := mkApp2 c.bvToIntC (mkNatLit slot.bits) v
    let e := mkApp2 c.intToBytesC (mkNatLit slot.bytes) vInt
    let pf := mkApp2 (mkConst ``Int.toBytes_length) (mkNatLit slot.bytes) vInt
    .leaf idx slot e pf
  | .node l r startOff leftBytes totalBytes =>
    let li := buildBTreeInfo c fieldVals l
    let ri := buildBTreeInfo c fieldVals r
    let e := c.mkAppend li.expr ri.expr
    let h1 := mkApp3 (mkConst ``List.length_append [.zero]) c.u8Ty li.expr ri.expr
    let lLen := c.mkLen li.expr
    let rLen := c.mkLen ri.expr
    let lb := mkNatLit leftBytes
    let rb := mkNatLit (totalBytes - leftBytes)
    let fLeft := mkLambda `n .default c.natTy (c.mkAdd (mkBVar 0) rLen)
    let h2 := c.mkCongrArg .one .one c.natTy c.natTy lLen lb fLeft li.lenPf
    let fRight := mkLambda `n .default c.natTy (c.mkAdd lb (mkBVar 0))
    let h3 := c.mkCongrArg .one .one c.natTy c.natTy rLen rb fRight ri.lenPf
    let h23 := c.mkTrans .one c.natTy (c.mkAdd lLen rLen) (c.mkAdd lb rLen) (c.mkAdd lb rb) h2 h3
    let pf := c.mkTrans .one c.natTy (c.mkLen e) (c.mkAdd lLen rLen) (c.mkAdd lb rb) h1 h23
    .node li ri startOff leftBytes totalBytes e pf

/-- Build a kernel proof of `(tree.expr.take w = leaf)` (`isRootZero = true`) or
`((tree.expr.drop relOff).take w = leaf)` (`isRootZero = false`). -/
private meta def mkSliceProof (c : ProofCtx) (info : BTreeInfo)
    (relOff w : Nat) (isRootZero : Bool) : Lean.Expr :=
  match info with
  | .leaf _ _ e lenPf =>
    if isRootZero then
      mkApp4 (mkConst ``LeanQbe.T.FC.take_self [.zero]) c.u8Ty e (mkNatLit w) lenPf
    else
      mkApp4 (mkConst ``LeanQbe.T.FC.drop_take_self [.zero]) c.u8Ty e (mkNatLit w) lenPf
  | .node li ri _ leftBytes _ _ _ =>
    let wE := mkNatLit w
    let lbE := mkNatLit leftBytes
    if isRootZero then
      let hle := c.mkLeRightRw wE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof wE lbE)
      let h1 := mkApp5 (mkConst ``LeanQbe.T.FC.take_append_left [.zero])
        c.u8Ty li.expr ri.expr wE hle
      let h2 := mkSliceProof c li 0 w true
      let lhs := c.mkTake wE (c.mkAppend li.expr ri.expr)
      let mid := c.mkTake wE li.expr
      let rhs := mkLeafExprAt li 0
      c.mkTrans .one c.listU8Ty lhs mid rhs h1 h2
    else if relOff + w ≤ leftBytes then
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeRightRw sumE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof sumE lbE)
      let h1 := mkApp6 (mkConst ``LeanQbe.T.FC.drop_take_append_left [.zero])
        c.u8Ty li.expr ri.expr offE wE hle
      let h2 := mkSliceProof c li relOff w false
      let lhs := c.mkTake wE (c.mkDrop offE (c.mkAppend li.expr ri.expr))
      let mid := c.mkTake wE (c.mkDrop offE li.expr)
      let rhs := mkLeafExprAt li relOff
      c.mkTrans .one c.listU8Ty lhs mid rhs h1 h2
    else
      let offE := mkNatLit relOff
      let hle := c.mkLeLeftRw (c.mkLen li.expr) lbE offE li.lenPf (c.mkNatLeProof lbE offE)
      let h1 := mkApp6 (mkConst ``LeanQbe.T.FC.drop_take_append_right [.zero])
        c.u8Ty li.expr ri.expr offE wE hle
      let fSub := mkLambda `n .default c.natTy
        (c.mkTake wE (c.mkDrop (c.mkSub offE (mkBVar 0)) ri.expr))
      let h2 := c.mkCongrArg .one .one c.natTy c.listU8Ty (c.mkLen li.expr) lbE fSub li.lenPf
      let newOff := relOff - leftBytes
      let h3 := mkSliceProof c ri newOff w false
      let lhs := c.mkTake wE (c.mkDrop offE (c.mkAppend li.expr ri.expr))
      let m1 := c.mkTake wE (c.mkDrop (c.mkSub offE (c.mkLen li.expr)) ri.expr)
      let m2 := c.mkTake wE (c.mkDrop (c.mkSub offE lbE) ri.expr)
      let rhs := mkLeafExprAt ri newOff
      c.mkTrans .one c.listU8Ty lhs m2 rhs
        (c.mkTrans .one c.listU8Ty lhs m1 m2 h1 h2) h3
where
  mkLeafExprAt : BTreeInfo → Nat → Lean.Expr
    | .leaf _ _ e _, _ => e
    | .node li ri _ leftBytes _ _ _, rOff =>
      if rOff < leftBytes then mkLeafExprAt li rOff else mkLeafExprAt ri (rOff - leftBytes)

/-- Build a kernel proof of `vBytes ++ orig.drop w = upd` (`isRootZero = true`) or
`orig.take relOff ++ vBytes ++ orig.drop (relOff + w) = upd` (`isRootZero = false`), returning
`(updSubtreeExpr, proof)`. -/
private meta def mkSetProof (c : ProofCtx) (info : BTreeInfo)
    (relOff w : Nat) (vBytes : Lean.Expr) (isRootZero : Bool) : Lean.Expr × Lean.Expr :=
  match info with
  | .leaf _ _ e lenPf =>
    let pf :=
      if isRootZero then
        mkApp5 (mkConst ``LeanQbe.T.FC.prefix_replace_self [.zero])
          c.u8Ty e vBytes (mkNatLit w) lenPf
      else
        mkApp5 (mkConst ``LeanQbe.T.FC.replace_self [.zero])
          c.u8Ty e vBytes (mkNatLit w) lenPf
    (vBytes, pf)
  | .node li ri _ leftBytes _ _ _ =>
    let wE := mkNatLit w
    let lbE := mkNatLit leftBytes
    if isRootZero then
      let hle := c.mkLeRightRw wE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof wE lbE)
      let h1 := mkApp6 (mkConst ``LeanQbe.T.FC.prefix_replace_append_left [.zero])
        c.u8Ty li.expr ri.expr vBytes wE hle
      let (lUpd, h2) := mkSetProof c li 0 w vBytes true
      let lLhs := c.mkAppend vBytes (c.mkDrop wE li.expr)
      let fAppR := mkLambda `x .default c.listU8Ty (c.mkAppend (mkBVar 0) ri.expr)
      let h3 := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty lLhs lUpd fAppR h2
      let lhs := c.mkAppend vBytes (c.mkDrop wE (c.mkAppend li.expr ri.expr))
      let mid := c.mkAppend lLhs ri.expr
      let rhs := c.mkAppend lUpd ri.expr
      (rhs, c.mkTrans .one c.listU8Ty lhs mid rhs h1 h3)
    else if relOff + w ≤ leftBytes then
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeRightRw sumE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof sumE lbE)
      let h1 := mkApp7 (mkConst ``LeanQbe.T.FC.replace_append_left [.zero])
        c.u8Ty li.expr ri.expr vBytes offE wE hle
      let (lUpd, h2) := mkSetProof c li relOff w vBytes false
      let lLhs := c.mkAppend (c.mkAppend (c.mkTake offE li.expr) vBytes) (c.mkDrop sumE li.expr)
      let fAppR := mkLambda `x .default c.listU8Ty (c.mkAppend (mkBVar 0) ri.expr)
      let h3 := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty lLhs lUpd fAppR h2
      let origE := c.mkAppend li.expr ri.expr
      let lhs := c.mkAppend (c.mkAppend (c.mkTake offE origE) vBytes) (c.mkDrop sumE origE)
      let mid := c.mkAppend lLhs ri.expr
      let rhs := c.mkAppend lUpd ri.expr
      (rhs, c.mkTrans .one c.listU8Ty lhs mid rhs h1 h3)
    else
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeLeftRw (c.mkLen li.expr) lbE offE li.lenPf (c.mkNatLeProof lbE offE)
      let h1 := mkApp7 (mkConst ``LeanQbe.T.FC.replace_append_right [.zero])
        c.u8Ty li.expr ri.expr vBytes offE wE hle
      let fSub := mkLambda `n .default c.natTy (
        let d := c.mkSub offE (mkBVar 0)
        c.mkAppend li.expr
          (c.mkAppend (c.mkAppend (c.mkTake d ri.expr) vBytes) (c.mkDrop (c.mkAdd d wE) ri.expr)))
      let h2 := c.mkCongrArg .one .one c.natTy c.listU8Ty (c.mkLen li.expr) lbE fSub li.lenPf
      let newOff := relOff - leftBytes
      let (rUpd, h3) := mkSetProof c ri newOff w vBytes false
      let dLit := c.mkSub offE lbE
      let rLhs := c.mkAppend (c.mkAppend (c.mkTake dLit ri.expr) vBytes)
        (c.mkDrop (c.mkAdd dLit wE) ri.expr)
      let fAppL := mkLambda `x .default c.listU8Ty (c.mkAppend li.expr (mkBVar 0))
      let h4 := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty rLhs rUpd fAppL h3
      let origE := c.mkAppend li.expr ri.expr
      let lhs := c.mkAppend (c.mkAppend (c.mkTake offE origE) vBytes) (c.mkDrop sumE origE)
      let dLen := c.mkSub offE (c.mkLen li.expr)
      let m1 := c.mkAppend li.expr
        (c.mkAppend (c.mkAppend (c.mkTake dLen ri.expr) vBytes)
          (c.mkDrop (c.mkAdd dLen wE) ri.expr))
      let m2 := c.mkAppend li.expr rLhs
      let rhs := c.mkAppend li.expr rUpd
      let h12 := c.mkTrans .one c.listU8Ty lhs m1 m2 h1 h2
      (rhs, c.mkTrans .one c.listU8Ty lhs m2 rhs h12 h4)

/-- Bottom-up proof over `BTree` that `subtree (fromBytes bs) = (bs.drop startOff).take totalBytes`,
returning `(subtreeExpr, proof)`. -/
private meta def mkToFromProof (c : ProofCtx) (bs hLen : Lean.Expr) (totalSize : Nat) :
    BTree → Lean.Expr × Lean.Expr
  | .leaf _ slot =>
    let offE := mkNatLit slot.off
    let wE := mkNatLit slot.bytes
    let dropBs := c.mkDrop offE bs
    let slice := c.mkTake wE dropBs
    let decoded := mkApp2 c.bvOfIntC (mkNatLit slot.bits) (mkApp c.intOfBytesC slice)
    let subE := mkApp2 c.intToBytesC wE (mkApp2 c.bvToIntC (mkNatLit slot.bits) decoded)
    let hDrop := mkApp3 (mkConst ``List.length_drop [.zero]) c.u8Ty offE bs
    let fSub := mkLambda `n .default c.natTy (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hDropEq := c.mkTrans .one c.natTy (c.mkLen dropBs)
      (c.mkSub (c.mkLen bs) offE) (c.mkSub (mkNatLit totalSize) offE) hDrop hSub
    let hLe := c.mkLeRightRw wE (c.mkLen dropBs) (c.mkSub (mkNatLit totalSize) offE) hDropEq
      (c.mkNatLeProof wE (c.mkSub (mkNatLit totalSize) offE))
    let hSliceLen := mkApp4 (mkConst ``List.length_take_of_le [.zero]) wE c.u8Ty dropBs hLe
    let pf := mkApp3 (mkConst ``LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq) wE slice hSliceLen
    (subE, pf)
  | .node l r startOff leftBytes totalBytes =>
    let (el, pfl) := mkToFromProof c bs hLen totalSize l
    let (er, pfr) := mkToFromProof c bs hLen totalSize r
    let rightBytes := totalBytes - leftBytes
    let offE := mkNatLit startOff
    let lbE := mkNatLit leftBytes
    let rbE := mkNatLit rightBytes
    let sumE := c.mkAdd lbE rbE
    let parentSlice := c.mkTake sumE (c.mkDrop offE bs)
    let fSub := mkLambda `n .default c.natTy (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hBound := c.mkLeRightRw sumE (c.mkSub (c.mkLen bs) offE)
      (c.mkSub (mkNatLit totalSize) offE) hSub
      (c.mkNatLeProof sumE (c.mkSub (mkNatLit totalSize) offE))
    let hLeft := mkApp6 (mkConst ``LeanQbe.T.FC.drop_take_of_take_eq [.zero])
      c.u8Ty bs offE lbE rbE hBound
    let hRight := mkApp6 (mkConst ``LeanQbe.T.FC.drop_drop_of_take_eq [.zero])
      c.u8Ty bs offE lbE rbE hBound
    let lSlice := c.mkTake lbE (c.mkDrop offE bs)
    let rSlice := c.mkTake rbE (c.mkDrop (c.mkAdd offE lbE) bs)
    let ha := c.mkTrans .one c.listU8Ty el lSlice (c.mkTake lbE parentSlice)
      pfl (c.mkSymm .one c.listU8Ty (c.mkTake lbE parentSlice) lSlice hLeft)
    let hb := c.mkTrans .one c.listU8Ty er rSlice (c.mkDrop lbE parentSlice)
      pfr (c.mkSymm .one c.listU8Ty (c.mkDrop lbE parentSlice) rSlice hRight)
    let pf := mkApp7 (mkConst ``LeanQbe.T.FC.append_take_drop_eq [.zero])
      c.u8Ty el er parentSlice lbE ha hb
    (c.mkAppend el er, pf)

/-- Emit `structure S`, `S.sizeof`, `S.toBytes`, `S.fromBytes`, and all direct-proof theorems
for a single laid-out struct `S`. -/
private meta def emitStructRecordBytes (S : String) (totalSize : Nat) (slots : Array Slot) :
    CommandElabM Unit := do
  let sQ := q S
  let tree := buildBTree slots 0 slots.size
  -- 1. `structure «S»`
  let fieldLines := slots.toList.map fun sl =>
    if sl.isPad then s!"  {q sl.name} : BitVec {sl.bits} := 0"
    else s!"  {q sl.name} : BitVec {sl.bits}"
  elabRecordCmd (s!"structure {sQ} where\n" ++ String.intercalate "\n" fieldLines)
  -- 2. `def «S».sizeof`
  elabRecordCmd s!"def {sQ}.sizeof : Nat := {totalSize}"
  -- 3. `def «S».toBytes`
  elabRecordCmd s!"def {sQ}.toBytes (s : {sQ}) : List UInt8 :=\n  {treeToBytesSrc tree}"
  -- 4. `def «S».fromBytes`
  let fromLines := slots.toList.map fun sl =>
    let sliceSrc :=
      if sl.off == 0 then s!"bs.take {sl.bytes}"
      else s!"(bs.drop {sl.off}).take {sl.bytes}"
    s!"  {q sl.name} := BitVec.ofInt {sl.bits} (Int.ofBytes ({sliceSrc}))"
  elabRecordCmd (s!"def {sQ}.fromBytes (bs : List UInt8) : {sQ} := \{\n" ++
    String.intercalate ",\n" fromLines ++ "\n}")
  -- Resolve actual constant name (handles both `public section` and private `module`).
  let ns ← getCurrNamespace
  let env ← getEnv
  let pubName := ns ++ Name.mkSimple S
  let sName := if env.contains pubName then pubName else mkPrivateName env pubName
  let isPub := !isPrivateName sName
  let attrKind : AttributeKind := if isPub then .global else .local
  let toBytesName := sName ++ `toBytes
  let fromBytesName := sName ++ `fromBytes
  let mkName := sName ++ `mk
  -- 5. Direct `MetaM` proof construction for all theorems.
  liftTermElabM do
    let c ← mkProofCtx
    let sTy := mkConst sName
    let toBytesC := mkConst toBytesName
    let fromBytesC := mkConst fromBytesName
    let mkC := mkConst mkName
    let some fcBytesExt ← getSimpExtension? `fc_bytes
      | throwError "c0_record_bytes!: simp attribute `fc_bytes` is not registered"
    -- (a) `«S».toBytes_length`
    let lenThmName := sName ++ `toBytes_length
    withLocalDeclD `s sTy fun s => do
      let fieldVals := slots.map fun sl => mkApp (mkConst (sName ++ Name.mkSimple sl.name)) s
      let info := buildBTreeInfo c fieldVals tree
      let thmTy ← mkForallFVars #[s]
        (c.mkEqNat (c.mkLen (mkApp toBytesC s)) (mkNatLit totalSize))
      let thmVal ← mkLambdaFVars #[s] info.lenPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := lenThmName, levelParams := [], type := thmTy, value := thmVal
        }
      -- (b) `«S».slice_<f>` and `«S».set_<f>_toBytes` for every non-pad field
      for idx in [:slots.size] do
        let sl := slots[idx]!
        if sl.isPad then continue
        let isZero := sl.off == 0
        let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
        let sliceLhs :=
          if isZero then c.mkTake (mkNatLit sl.bytes) (mkApp toBytesC s)
          else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) (mkApp toBytesC s))
        let sliceRhs := c.mkLeafBytes sl fieldVals[idx]!
        let sliceTy ← mkForallFVars #[s] (c.mkEqList sliceLhs sliceRhs)
        let slicePf := mkSliceProof c info sl.off sl.bytes isZero
        let sliceVal ← mkLambdaFVars #[s] slicePf
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := sliceThmName, levelParams := [], type := sliceTy, value := sliceVal
          }
        addSimpTheorem fcBytesExt sliceThmName (post := true) (inv := false)
          attrKind (eval_prio default)
        let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
        let bvTy := mkApp (mkConst ``BitVec) (mkNatLit sl.bits)
        withLocalDeclD `v bvTy fun v => do
          let vBytes := c.mkLeafBytes sl v
          let updVals := fieldVals.set! idx v
          let updS := mkAppN mkC updVals
          let setLhs :=
            if isZero then
              c.mkAppend vBytes (c.mkDrop (mkNatLit sl.bytes) (mkApp toBytesC s))
            else
              c.mkAppend
                (c.mkAppend (c.mkTake (mkNatLit sl.off) (mkApp toBytesC s)) vBytes)
                (c.mkDrop (mkNatLit (sl.off + sl.bytes)) (mkApp toBytesC s))
          let setRhs := mkApp toBytesC updS
          let setTy ← mkForallFVars #[s, v] (c.mkEqList setLhs setRhs)
          let (_, setPf) := mkSetProof c info sl.off sl.bytes vBytes isZero
          let setVal ← mkLambdaFVars #[s, v] setPf
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := setThmName, levelParams := [], type := setTy, value := setVal
            }
          addSimpTheorem fcBytesExt setThmName (post := true) (inv := false)
            attrKind (eval_prio default)
      -- (c) `«S».fromBytes_toBytes`
      let fromToName := sName ++ `fromBytes_toBytes
      let fromToTy ← mkForallFVars #[s]
        (mkApp3 (mkConst ``Eq [.one]) sTy (mkApp fromBytesC (mkApp toBytesC s)) s)
      let mut accPf ← mkEqRefl mkC
      for idx in [:slots.size] do
        let sl := slots[idx]!
        let isZero := sl.off == 0
        let hSlice := mkSliceProof c info sl.off sl.bytes isZero
        let sliceE :=
          if isZero then c.mkTake (mkNatLit sl.bytes) info.expr
          else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) info.expr)
        let leafE := c.mkLeafBytes sl fieldVals[idx]!
        let bvTy := mkApp (mkConst ``BitVec) (mkNatLit sl.bits)
        let fDec := mkLambda `bs .default c.listU8Ty
          (mkApp2 c.bvOfIntC (mkNatLit sl.bits) (mkApp c.intOfBytesC (mkBVar 0)))
        let h1 := c.mkCongrArg .one .one c.listU8Ty bvTy sliceE leafE fDec hSlice
        let h2 := mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
          (mkNatLit sl.bits) (mkNatLit sl.bytes) (c.mkNatRefl (mkNatLit sl.bits)) fieldVals[idx]!
        let decSlice := mkApp2 c.bvOfIntC (mkNatLit sl.bits) (mkApp c.intOfBytesC sliceE)
        let decLeaf := mkApp2 c.bvOfIntC (mkNatLit sl.bits) (mkApp c.intOfBytesC leafE)
        let hField := c.mkTrans .one bvTy decSlice decLeaf fieldVals[idx]! h1 h2
        accPf ← mkCongr accPf hField
      let fromToVal ← mkLambdaFVars #[s] accPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := fromToName, levelParams := [], type := fromToTy, value := fromToVal
        }
    -- (d) `«S».toBytes_fromBytes`
    let toFromName := sName ++ `toBytes_fromBytes
    withLocalDeclD `bs c.listU8Ty fun bs => do
      withLocalDeclD `h (c.mkEqNat (c.mkLen bs) (mkNatLit totalSize)) fun h => do
        let (rootE, pfRoot) := mkToFromProof c bs h totalSize tree
        let pfDrop := mkApp4 (mkConst ``LeanQbe.T.FC.drop_take_self [.zero])
          c.u8Ty bs (mkNatLit totalSize) h
        let pfFinal := c.mkTrans .one c.listU8Ty rootE
          (c.mkTake (mkNatLit totalSize) (c.mkDrop (mkNatLit 0) bs)) bs pfRoot pfDrop
        let toFromTy ← mkForallFVars #[bs, h]
          (c.mkEqList (mkApp toBytesC (mkApp fromBytesC bs)) bs)
        let toFromVal ← mkLambdaFVars #[bs, h] pfFinal
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := toFromName, levelParams := [], type := toFromTy, value := toFromVal
          }
    -- (e) `«S».toBytes_inj`
    let injName := sName ++ `toBytes_inj
    let fromToC := mkConst (sName ++ `fromBytes_toBytes)
    withLocalDecl `s₁ .implicit sTy fun s₁ => do
      withLocalDecl `s₂ .implicit sTy fun s₂ => do
        withLocalDeclD `h (c.mkEqList (mkApp toBytesC s₁) (mkApp toBytesC s₂)) fun h => do
          let h1 := c.mkSymm .one sTy (mkApp fromBytesC (mkApp toBytesC s₁)) s₁ (mkApp fromToC s₁)
          let h2 := c.mkCongrArg .one .one c.listU8Ty sTy
            (mkApp toBytesC s₁) (mkApp toBytesC s₂) fromBytesC h
          let h3 := mkApp fromToC s₂
          let h12 := c.mkTrans .one sTy s₁ (mkApp fromBytesC (mkApp toBytesC s₁))
            (mkApp fromBytesC (mkApp toBytesC s₂)) h1 h2
          let pf := c.mkTrans .one sTy s₁ (mkApp fromBytesC (mkApp toBytesC s₂)) s₂ h12 h3
          let injTy ← mkForallFVars #[s₁, s₂, h] (mkApp3 (mkConst ``Eq [.one]) sTy s₁ s₂)
          let injVal ← mkLambdaFVars #[s₁, s₂, h] pf
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := injName, levelParams := [], type := injTy, value := injVal
            }
    -- (f) `«S».of_region`
    let ofRegName := sName ++ `of_region
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
    withLocalDecl `a .implicit bv64Ty fun a => do
      withLocalDecl `m .implicit mem64Ty fun m => do
        let regTy := mkApp3 (mkConst ``LeanQbe.T.region) a (mkNatLit totalSize) m
        withLocalDeclD `h regTy fun h => do
          let body := mkLambda `s .default sTy
            (mkApp3 (mkConst ``LeanQbe.T.bytes) a (mkApp toBytesC (mkBVar 0)) m)
          let exTy := mkApp2 (mkConst ``Exists [.one]) sTy body
          let pf := mkApp8 (mkConst ``LeanQbe.T.FC.bytes_of_region_bij)
            sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a m h
          let ofRegTy ← mkForallFVars #[a, m, h] exTy
          let ofRegVal ← mkLambdaFVars #[a, m, h] pf
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := ofRegName, levelParams := [], type := ofRegTy, value := ofRegVal
            }
  -- Register `[grind hom]` on `«S».toBytes_length` (global if public, local if private).
  let grindAttr := if isPub then "grind hom" else "local grind hom"
  elabRecordCmd s!"attribute [{grindAttr}] {sQ}.toBytes_length"
  -- For 1-field structs with no padding, also emit `[grind hom]` `toBytes_eq` so whole-buffer
  -- loads/stores (where `bytesSlice` does not split) see `S.toBytes s = Int.toBytes w s.f.toInt`.
  if slots.size == 1 && !slots[0]!.isPad then
    let sl := slots[0]!
    let eqName := sName ++ `toBytes_eq
    liftTermElabM do
      let c ← mkProofCtx
      let sTy := mkConst sName
      let toBytesC := mkConst toBytesName
      withLocalDeclD `s sTy fun s => do
        let fieldVal := mkApp (mkConst (sName ++ Name.mkSimple sl.name)) s
        let rhs := c.mkLeafBytes sl fieldVal
        let eqTy ← mkForallFVars #[s] (c.mkEqList (mkApp toBytesC s) rhs)
        let eqPf ← mkLambdaFVars #[s] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty rhs)
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := eqName, levelParams := [], type := eqTy, value := eqPf
          }
    elabRecordCmd s!"attribute [{grindAttr}] {sQ}.toBytes_eq"

/-- Elaborate record-to-bytes structures and theorems from C0 source `src`.
When `filter? = some names`, emit only those structs (failing if any is missing or unsupported).
When `filter? = none`, emit all supported structs (skipping structs with arrays/unions). -/
meta def elabC0RecordBytes (filter? : Option (List String)) (src : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let env ← match buildLayoutEnv tu with
    | .ok e => pure e
    | .error err => throwError err
  let lays ← match structLayouts tu env with
    | .ok l => pure l
    | .error err => throwError err
  match filter? with
  | some reqNames =>
    if reqNames.isEmpty then
      throwError "c0_record_bytes!: empty struct filter"
    let mut layMap : Std.HashMap String AggregateLayout := {}
    for (S, lay) in lays do
      layMap := layMap.insert S lay
    for S in reqNames do
      let some lay := layMap.get? S
        | throwError "c0_record_bytes!: struct '{S}' not found"
      let fs ← match collectScalarFields? env lay with
        | .ok fs => pure fs
        | .error err => throwError "c0_record_bytes!: struct '{S}': {err}"
      let slots ← match buildSlots? S lay.size fs with
        | .ok sl => pure sl
        | .error err => throwError "c0_record_bytes!: {err}"
      emitStructRecordBytes S lay.size slots
  | none =>
    if lays.isEmpty then
      throwError "c0_record_bytes!: no struct definitions found"
    let mut emitted : Nat := 0
    for (S, lay) in lays do
      let .ok fs := collectScalarFields? env lay | continue
      let .ok slots := buildSlots? S lay.size fs | continue
      emitStructRecordBytes S lay.size slots
      emitted := emitted + 1
    if emitted == 0 then
      throwError "c0_record_bytes!: no supported struct definitions found"

/-- Elaborate both `c0_record_bytes!` and `c0_decl!` from a single combined C0 source string. -/
meta def elabC0DeclAndRecordBytes (modPrefix? : Option Name) (filter? : Option (List String))
    (src : String) (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true) : CommandElabM Unit := do
  elabC0RecordBytes filter? src
  elabC0Module modPrefix? src exits forceExpose registerShapes emitModule

/-- Elaborate `c0_record_bytes!` directly from a registered `c0_header!` header name. -/
meta def elabC0HeaderRecordBytes (filter? : Option (List String)) (hdrName : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let some hdrSrc := hdrMap.get? hdrName
    | throwError "c0_header_record_bytes!: unknown C0 header '{hdrName}'"
  elabC0RecordBytes filter? hdrSrc

/-- `c0_record_bytes! [S1, S2] "<C0 source>"`: generate `toBytes`/`fromBytes` record views and
`@[fc_bytes]` / `[grind hom]` lemmas for C0 structs. -/
syntax "c0_record_bytes! " ("[" ident,* "]")? str : command

/-- `c0_decl_and_record_bytes! [pfx] [S1, S2] "<C0 source>"`: elaborate both `c0_record_bytes!`
and `c0_decl!` from a single combined C0 source string. -/
syntax "c0_decl_and_record_bytes! " (ident)? ("[" ident,* "]")? str : command

/-- `c0_header_record_bytes! [S1, S2] "<header.h>"`: generate record-to-bytes views and lemmas
directly from a registered `c0_header!` header. -/
syntax "c0_header_record_bytes! " ("[" ident,* "]")? str : command

elab_rules : command
  | `(c0_record_bytes! $[ [ $ss:ident,* ] ]? $src:str) =>
    elabC0RecordBytes (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
  | `(c0_decl_and_record_bytes! $[$pfx:ident]? $[ [ $ss:ident,* ] ]? $src:str) =>
    elabC0DeclAndRecordBytes (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
  | `(c0_header_record_bytes! $[ [ $ss:ident,* ] ]? $hdr:str) =>
    elabC0HeaderRecordBytes (ss.map fun xs => xs.getElems.toList.map (·.getId.toString))
      hdr.getString

end LeanQbe.T.Frontend.C0
