/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.LayoutElab
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.LayoutElab
public meta import LeanQbe.T.Frontend.C0.RecordBytesSpecElab
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public meta import Lean.Meta.Sym.ProofInstInfo

/-!
# `c0_record_bytes!`: C0 Struct/Union/Array/Bitfield/`f64` Byte Views & `@[fc_bytes]` Rules

Generates for each supported C0 `struct` or `union` `S`:
* `structure S` (`deriving Inhabited`) with scalar `BitVec` fields (including `f64` as `BitVec 64`),
  structural nested aggregate fields `f : Sub` (both nested structs and nested unions), fixed-size
  array fields `f : C0Arr Elem N` (1D, multidimensional, and arrays of structs/unions), packed
  storage-unit slots `_bf_<off>` for bitfields, and `_pad<k>` slots tiling alignment/trailing gaps;
* `S.sizeof : Nat`, canonical `@[reducible] S.At`, `S.toBytes : S → List UInt8` (balanced binary
  tree), `S.fromBytes : List UInt8 → S`, 2-arg `S.set_<path>` setters, typed bitfield projections
  `S.<bf>` / `S.set_<bf>` (`@[simp, grind =] S.<bf>_set_<bf>`), and typed union member overlays
  `S.<m>` / `S.set_<m>` (`@[simp, grind =] S.<m>_set_<m>`);
* Direct kernel-checked proof terms:
  - `[grind hom] S.toBytes_length` (plus `toBytes_eq` for 1-slot unpadded aggregates)
  - `@[fc_bytes]` `S.slice_<path>` and `S.set_<path>_toBytes` for direct fields, nested sub-paths,
    fixed-array elements (`N ≤ 16`), and sub-width union overlay slices
  - `S.fromBytes_toBytes`, `S.toBytes_fromBytes`, `S.toBytes_inj`, `S.of_region`, and
    `S.of_region_frame`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option backward.match.sparseCases false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

public section

/-- `c0_record_bytes! [S1, S2] "<C0 source>"`: generate `toBytes`/`fromBytes` record views and
`@[fc_bytes]` / `[grind hom]` lemmas for C0 structs and unions. -/
syntax (name := c0RecordBytesCmd) "c0_record_bytes! " ("[" ident,* "]")? str : command

/-- `c0_decl_and_record_bytes! [(opts)] [pfx] [S1, S2] "<C0 source>"`: elaborate both
`c0_record_bytes!` and `c0_decl!` from a single combined C0 source string. -/
syntax (name := c0DeclAndRecordBytesCmd)
  "c0_decl_and_record_bytes! " (c0DeclOpts)? (ident)? ("[" ident,* "]")? str : command

/-- `c0_header_record_bytes! [S1, S2] "<header.h>"`: generate record-to-bytes views and lemmas
directly from a registered `c0_header!` header. -/
syntax (name := c0HeaderRecordBytesCmd) "c0_header_record_bytes! " ("[" ident,* "]")? str : command

end

meta section

open Lean Elab Command Meta

@[noinline] private def failRecCmd {α : Type} (msg : String) : CommandElabM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def mkQbeTC (s : String) : Lean.Expr :=
  mkConst (.str (.str (.str .anonymous "LeanQbe") "T") s)

@[noinline] private def mkFcC (s : String) : Lean.Expr :=
  mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "FC") s)

@[noinline] private def mkFcC0 (s : String) : Lean.Expr :=
  mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "FC") s) [.zero]

@[noinline] private def mkListC (s : String) : Lean.Expr :=
  mkConst (.str (.str .anonymous "List") s) [.zero]

@[noinline] private def mkChildC (p : Name) (s : String) : Lean.Expr :=
  mkConst (.str p s)

private def assocGet? {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (x, v) :: rest => if x == k then some v else assocGet? k rest

private def assocGet! {α : Type} [Inhabited α] (k : String) (m : List (String × α)) : α :=
  (assocGet? k m).getD default

private def assocSet {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (x, old) :: rest => if x == k then (k, v) :: rest else (x, old) :: assocSet k v rest

private def strMem (k : String) : List String → Bool
  | [] => false
  | x :: rest => x == k || strMem k rest

private def findSlotIdxGo (slots : Array Slot) (nm : String) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, i =>
    if h : i < slots.size then
      if slots[i].name == nm then some i else findSlotIdxGo slots nm rem (i + 1)
    else none

private def findSlotIdx? (slots : Array Slot) (nm : String) : Option Nat :=
  findSlotIdxGo slots nm slots.size 0

private def q (s : String) : String := "«" ++ s ++ "»"

/-- Threshold on fixed-array length up to which per-index `@[fc_bytes]` element slice/replace
theorems (`slice_<f>_<i>` / `set_<f>_<i>_toBytes`) are emitted automatically. -/
private def maxInlineArrayFcElems : Nat := 16

/-- Threshold on slot count at or below which `@[fc_bytes] S.set_<path>_toBytes` rewrites directly
to native `{ s with ... }` (`S.mk ...`) instead of the compact 2-arg `S.set_<path>` setter. -/
private def smallStructMaxSlots : Nat := 8

private def ElemCodec.tySyntax : ElemCodec → String
  | .scalar bits => "BitVec " ++ toString bits
  | .nested subName => q subName
  | .fixedArr elem _ len =>
    "LeanQbe.T.FC.C0Arr (" ++ elem.tySyntax ++ ") " ++ toString len

private def elabRecordCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_record_bytes!>" with
  | .ok stx => elabCommand stx
  | .error err =>
    failRecCmd ("c0_record_bytes!: generated code does not parse: " ++ err ++ "\n" ++ src)

/-- Pre-cached `Lean.Expr` constants and instances for fast `O(1)` proof-term construction. -/
private structure ProofCtx where
  u8Ty : Lean.Expr
  listU8Ty : Lean.Expr
  natTy : Lean.Expr
  boolTy : Lean.Expr
  instAppendU8 : Lean.Expr
  instAddNat : Lean.Expr
  instSubNat : Lean.Expr
  instLENat : Lean.Expr
  instLTNat : Lean.Expr
  bvToIntC : Lean.Expr
  intToBytesC : Lean.Expr
  intOfBytesC : Lean.Expr
  bvOfIntC : Lean.Expr
  listTakeC : Lean.Expr
  listDropC : Lean.Expr
  listLenC : Lean.Expr

private def mkProofCtx : MetaM ProofCtx := do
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
  let ltE ← mkAppM ``LT.lt #[dummyN, dummyN]
  return {
    u8Ty, listU8Ty, natTy, boolTy
    instAppendU8 := appE.getArg! 3
    instAddNat := addE.getArg! 3
    instSubNat := subE.getArg! 3
    instLENat := leE.getArg! 1
    instLTNat := ltE.getArg! 1
    bvToIntC := mkConst ``BitVec.toInt
    intToBytesC := mkConst ``Int.toBytes
    intOfBytesC := mkConst ``Int.ofBytes
    bvOfIntC := mkConst ``BitVec.ofInt
    listTakeC := mkApp (mkListC "take") u8Ty
    listDropC := mkApp (mkListC "drop") u8Ty
    listLenC := mkApp (mkListC "length") u8Ty
  }

namespace ProofCtx

@[noinline] private def mkAppend (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HAppend.hAppend [.zero, .zero, .zero])
    c.listU8Ty c.listU8Ty c.listU8Ty c.instAppendU8 a b

@[noinline] private def mkAdd (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero])
    c.natTy c.natTy c.natTy c.instAddNat a b

@[noinline] private def mkSub (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HSub.hSub [.zero, .zero, .zero])
    c.natTy c.natTy c.natTy c.instSubNat a b

@[noinline] private def mkLE (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) c.natTy c.instLENat a b

@[noinline] private def mkLT (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LT.lt [.zero]) c.natTy c.instLTNat a b

@[noinline] private def mkTake (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listTakeC n l

@[noinline] private def mkDrop (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listDropC n l

@[noinline] private def mkLen (c : ProofCtx) (l : Lean.Expr) : Lean.Expr :=
  mkApp c.listLenC l

@[noinline] private def mkEqNat (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.one]) c.natTy a b

@[noinline] private def mkEqList (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.one]) c.listU8Ty a b

@[noinline] private def mkNatRefl (c : ProofCtx) (a : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) c.natTy a

@[noinline] private def mkTrans (_ : ProofCtx) (α a b c_e h1 h2 : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``Eq.trans [.one]) α a b c_e h1 h2

@[noinline] private def mkSymm (_ : ProofCtx) (α a b h : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Eq.symm [.one]) α a b h

@[noinline] private def mkCongrArg (_ : ProofCtx) (α β a1 a2 f h : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``congrArg [.one, .one]) α β a1 a2 f h

@[noinline] private def mkLamNat (c : ProofCtx) (body : Lean.Expr) : Lean.Expr :=
  mkLambda `n .default c.natTy body

@[noinline] private def mkLamList (c : ProofCtx) (body : Lean.Expr) : Lean.Expr :=
  mkLambda `x .default c.listU8Ty body

@[noinline] private def mkDecProof (c : ProofCtx) (prop dec : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) prop dec
    (mkApp2 (mkConst ``Eq.refl [.one]) c.boolTy (mkConst ``Bool.true))

@[noinline] private def mkNatLeProof (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  c.mkDecProof (c.mkLE a b) (mkApp2 (mkConst ``Nat.decLe) a b)

@[noinline] private def mkNatLtProof (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  c.mkDecProof (c.mkLT a b) (mkApp2 (mkConst ``Nat.decLt) a b)

@[noinline] private def mkLeRw (c : ProofCtx) (p a b pOld pNew hEq hLe : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Eq.mpr [.zero]) pOld pNew
    (mkApp6 (mkConst ``congrArg [.one, .one]) c.natTy (mkSort .zero) a b p hEq) hLe

@[noinline] private def mkLeRightRw (c : ProofCtx) (lhs rhs rhs' hEq hLe : Lean.Expr) : Lean.Expr :=
  c.mkLeRw (c.mkLamNat (c.mkLE lhs (mkBVar 0))) rhs rhs'
    (c.mkLE lhs rhs) (c.mkLE lhs rhs') hEq hLe

@[noinline] private def mkSlice (c : ProofCtx) (off w : Nat) (l : Lean.Expr) : Lean.Expr :=
  let wE := mkNatLit w
  if off == 0 then c.mkTake wE l
  else c.mkTake wE (c.mkDrop (mkNatLit off) l)

@[noinline] private def mkReplace (c : ProofCtx) (off w : Nat) (vBytes l : Lean.Expr) : Lean.Expr :=
  let endDrop := c.mkDrop (mkNatLit (off + w)) l
  if off == 0 then c.mkAppend vBytes endDrop
  else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit off) l) vBytes) endDrop

@[noinline] private def mkLeLeftRw (c : ProofCtx) (lhs lhs' rhs hEq hLe : Lean.Expr) : Lean.Expr :=
  c.mkLeRw (c.mkLamNat (c.mkLE (mkBVar 0) rhs)) lhs lhs'
    (c.mkLE lhs rhs) (c.mkLE lhs' rhs) hEq hLe

end ProofCtx

@[noinline] private def withMetaDecl {α : Type} (n : Name) (bi : BinderInfo) (ty : Lean.Expr)
    (k : Lean.Expr → MetaM α) : MetaM α :=
  withLocalDecl n bi ty k

@[noinline] private def withMetaDeclD {α : Type} (n : Name) (ty : Lean.Expr)
    (k : Lean.Expr → MetaM α) : MetaM α :=
  withLocalDecl n .default ty k

private def mkFieldValsGo (sName : Name) (s : Lean.Expr) (slots : Array Slot) :
    Nat → Nat → Array Lean.Expr → Array Lean.Expr
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    if h : j < slots.size then
      mkFieldValsGo sName s slots rem (j + 1) (acc.push (mkApp (mkChildC sName slots[j].name) s))
    else acc

@[noinline] private def mkFieldVals (sName : Name) (s : Lean.Expr) (slots : Array Slot) :
    Array Lean.Expr :=
  mkFieldValsGo sName s slots slots.size 0 (Array.mkEmpty slots.size)

private def mkSlotProjsGo (sName : Name) (s : Lean.Expr) :
    Nat → Nat → Array Lean.Expr → Array Lean.Expr
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    mkSlotProjsGo sName s rem (j + 1) (acc.push (Lean.Expr.proj sName j s))

@[noinline] private def mkSlotProjs (sName : Name) (s : Lean.Expr) (n : Nat) : Array Lean.Expr :=
  mkSlotProjsGo sName s n 0 (Array.mkEmpty n)

/-- One accessible `@[fc_bytes]` field, array-element, or sub-slice path of emitted struct `S`. -/
private structure SubPathInfo where
  pathName : String
  relOff : Nat
  bytes : Nat
  fieldTy : Lean.Expr
  isWhole : Bool
  hasNamedSetter : Bool
  sliceThm : Name
  setDef : Name
  setToBytesThm : Name
  mkProj : Lean.Expr → Lean.Expr
  mkSetExpr : Lean.Expr → Lean.Expr → Lean.Expr
  mkValBytes : ProofCtx → Lean.Expr → Lean.Expr

/-- Metadata for an already-emitted aggregate `S`, enabling `O(1)` nested-record composition. -/
private structure EmittedStructInfo where
  sName : Name
  totalSize : Nat
  isSingleUnpadded : Bool
  paths : Array SubPathInfo

private instance : Inhabited EmittedStructInfo :=
  ⟨⟨.anonymous, 0, false, #[]⟩⟩

/-! ## 1. Recursive `ElemCodec` Term & Proof Builders -/

private def mkCodecTy (emitted : List (String × EmittedStructInfo)) :
    ElemCodec → Lean.Expr
  | .scalar bits => mkApp (mkConst ``BitVec) (mkNatLit bits)
  | .nested subName => mkConst (assocGet! subName emitted).sName
  | .fixedArr elem _ len =>
    mkApp2 (mkFcC "C0Arr") (mkCodecTy emitted elem) (mkNatLit len)

private def mkCodecToBytesFn (_c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) : ElemCodec → Lean.Expr
  | .scalar bits =>
    mkApp2 (mkFcC "c0ScalarToBytes") (mkNatLit (bits / 8)) (mkNatLit bits)
  | .nested subName =>
    mkChildC (assocGet! subName emitted).sName "toBytes"
  | .fixedArr elem _ len =>
    let elemTy := mkCodecTy emitted elem
    let elemFn := mkCodecToBytesFn _c emitted elem
    mkApp3 (mkFcC "c0ArrToBytes") elemTy (mkNatLit len) elemFn

private def mkCodecValBytes (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) (codec : ElemCodec) (v : Lean.Expr) :
    Lean.Expr :=
  match codec with
  | .scalar bits =>
    mkApp2 c.intToBytesC (mkNatLit (bits / 8)) (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .nested subName =>
    mkApp (mkChildC (assocGet! subName emitted).sName "toBytes") v
  | .fixedArr elem _ len =>
    let elemTy := mkCodecTy emitted elem
    let elemFn := mkCodecToBytesFn c emitted elem
    mkApp4 (mkFcC "c0ArrToBytes") elemTy (mkNatLit len) elemFn v

private def mkCodecLenPf (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) : ElemCodec → Lean.Expr → Lean.Expr
  | .scalar bits, v =>
    mkApp2 (mkConst ``Int.toBytes_length) (mkNatLit (bits / 8))
      (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .nested subName, v =>
    mkApp (mkChildC (assocGet! subName emitted).sName "toBytes_length") v
  | .fixedArr elem elemBytes len, v =>
    let elemTy := mkCodecTy emitted elem
    let elemFn := mkCodecToBytesFn c emitted elem
    let hElem := mkLambda `x .default elemTy (mkCodecLenPf c emitted elem (mkBVar 0))
    mkAppN (mkFcC "c0ArrToBytes_length")
      #[elemTy, mkNatLit elemBytes, mkNatLit len, elemFn, hElem, v]

private def mkCodecFromBytesFn (_c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) : ElemCodec → Lean.Expr
  | .scalar bits =>
    mkApp (mkFcC "c0ScalarFromBytes") (mkNatLit bits)
  | .nested subName =>
    mkChildC (assocGet! subName emitted).sName "fromBytes"
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemFrom := mkCodecFromBytesFn _c emitted elem
    mkApp4 (mkFcC "c0ArrFromBytes")
      elemTy elemFrom (mkNatLit elemBytes) (mkNatLit len)

private def mkCodecDecode (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) (codec : ElemCodec) (slice : Lean.Expr) :
    Lean.Expr :=
  match codec with
  | .scalar bits => mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
  | .nested subName => mkApp (mkChildC (assocGet! subName emitted).sName "fromBytes") slice
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemFrom := mkCodecFromBytesFn c emitted elem
    mkAppN (mkFcC "c0ArrFromBytes")
      #[elemTy, elemFrom, mkNatLit elemBytes, mkNatLit len, slice]

private def mkCodecFromToPf (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) : ElemCodec → Lean.Expr → Lean.Expr
  | .scalar bits, v =>
    mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
      (mkNatLit bits) (mkNatLit (bits / 8)) (c.mkNatRefl (mkNatLit bits)) v
  | .nested subName, v =>
    mkApp (mkChildC (assocGet! subName emitted).sName "fromBytes_toBytes") v
  | .fixedArr elem elemBytes len, v =>
    let elemTy := mkCodecTy emitted elem
    let elemTo := mkCodecToBytesFn c emitted elem
    let elemFrom := mkCodecFromBytesFn c emitted elem
    let hLen := mkLambda `x .default elemTy (mkCodecLenPf c emitted elem (mkBVar 0))
    let hFromTo := mkLambda `x .default elemTy (mkCodecFromToPf c emitted elem (mkBVar 0))
    mkAppN (mkFcC "c0ArrFromBytes_toBytes")
      #[elemTy, mkNatLit elemBytes, mkNatLit len, elemTo, elemFrom, hLen, hFromTo, v]

private def mkCodecToFromPf (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) :
    ElemCodec → Lean.Expr → Lean.Expr → Lean.Expr
  | .scalar bits, slice, hSliceLen =>
    mkApp3 (mkFcC "toBytes_ofInt_ofBytes_eq")
      (mkNatLit (bits / 8)) slice hSliceLen
  | .nested subName, slice, hSliceLen =>
    mkApp2 (mkChildC (assocGet! subName emitted).sName "toBytes_fromBytes") slice hSliceLen
  | .fixedArr elem elemBytes len, slice, hSliceLen =>
    let elemTy := mkCodecTy emitted elem
    let elemTo := mkCodecToBytesFn c emitted elem
    let elemFrom := mkCodecFromBytesFn c emitted elem
    let hLen := mkLambda `x .default elemTy (mkCodecLenPf c emitted elem (mkBVar 0))
    let eqLenTy := c.mkEqNat (c.mkLen (mkBVar 0)) (mkNatLit elemBytes)
    let hToFrom := c.mkLamList
      (mkLambda `hbs .default eqLenTy (mkCodecToFromPf c emitted elem (mkBVar 1) (mkBVar 0)))
    mkAppN (mkFcC "c0ArrToBytes_fromBytes")
      #[elemTy, mkNatLit elemBytes, mkNatLit len, elemTo, elemFrom, hLen, hToFrom, slice, hSliceLen]

private def mkSlotTy (emitted : List (String × EmittedStructInfo)) (slot : Slot) :
    Lean.Expr :=
  match slot.kind with
  | .pad bits => mkApp (mkConst ``BitVec) (mkNatLit bits)
  | .data codec => mkCodecTy emitted codec

private def mkSlotValBytes (c : ProofCtx) (emitted : List (String × EmittedStructInfo))
    (slot : Slot) (v : Lean.Expr) : Lean.Expr :=
  match slot.kind with
  | .pad bits =>
    mkApp2 c.intToBytesC (mkNatLit slot.bytes) (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .data codec => mkCodecValBytes c emitted codec v

private def mkSlotLenPf (c : ProofCtx) (emitted : List (String × EmittedStructInfo))
    (slot : Slot) (v : Lean.Expr) : Lean.Expr :=
  match slot.kind with
  | .pad bits =>
    mkApp2 (mkConst ``Int.toBytes_length) (mkNatLit slot.bytes)
      (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .data codec => mkCodecLenPf c emitted codec v

/-! ## 2. Balanced `BTree` Slice, Replace, and Round-Trip Proof Builders -/

private inductive BTreeInfo where
  | leaf (idx : Nat) (slot : Slot) (expr lenPf : Lean.Expr)
  | node (left right : BTreeInfo) (startOff leftBytes totalBytes : Nat) (expr lenPf : Lean.Expr)

private def BTreeInfo.expr : BTreeInfo → Lean.Expr
  | .leaf _ _ e _ => e
  | .node _ _ _ _ _ e _ => e

private def BTreeInfo.lenPf : BTreeInfo → Lean.Expr
  | .leaf _ _ _ p => p
  | .node _ _ _ _ _ _ p => p

private def buildBTreeInfo (c : ProofCtx) (emitted : List (String × EmittedStructInfo))
    (fieldVals : Array Lean.Expr) : BTree → BTreeInfo
  | .leaf idx slot =>
    let v := fieldVals.getD idx default
    .leaf idx slot (mkSlotValBytes c emitted slot v) (mkSlotLenPf c emitted slot v)
  | .node l r startOff leftBytes totalBytes =>
    let li := buildBTreeInfo c emitted fieldVals l
    let ri := buildBTreeInfo c emitted fieldVals r
    let e := c.mkAppend li.expr ri.expr
    let h1 := mkApp3 (mkListC "length_append") c.u8Ty li.expr ri.expr
    let lLen := c.mkLen li.expr
    let rLen := c.mkLen ri.expr
    let lb := mkNatLit leftBytes
    let rb := mkNatLit (totalBytes - leftBytes)
    let fLeft := c.mkLamNat (c.mkAdd (mkBVar 0) rLen)
    let h2 := c.mkCongrArg c.natTy c.natTy lLen lb fLeft li.lenPf
    let fRight := c.mkLamNat (c.mkAdd lb (mkBVar 0))
    let h3 := c.mkCongrArg c.natTy c.natTy rLen rb fRight ri.lenPf
    let h23 := c.mkTrans c.natTy (c.mkAdd lLen rLen) (c.mkAdd lb rLen) (c.mkAdd lb rb) h2 h3
    let pf := c.mkTrans c.natTy (c.mkLen e) (c.mkAdd lLen rLen) (c.mkAdd lb rb) h1 h23
    .node li ri startOff leftBytes totalBytes e pf

private def mkLeafExprAt : BTreeInfo → Nat → Lean.Expr
  | .leaf _ _ e _, _ => e
  | .node li ri _ leftBytes _ _ _, rOff =>
    if rOff < leftBytes then mkLeafExprAt li rOff else mkLeafExprAt ri (rOff - leftBytes)

private def mkSliceProof (c : ProofCtx) (info : BTreeInfo)
    (relOff w : Nat) (isRootZero : Bool) : Lean.Expr :=
  match info with
  | .leaf _ _ e lenPf =>
    if isRootZero then
      mkApp4 (mkFcC0 "take_self") c.u8Ty e (mkNatLit w) lenPf
    else
      mkApp4 (mkFcC0 "drop_take_self") c.u8Ty e (mkNatLit w) lenPf
  | .node li ri _ leftBytes _ _ _ =>
    let wE := mkNatLit w
    let lbE := mkNatLit leftBytes
    if isRootZero then
      let hle := c.mkLeRightRw wE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof wE lbE)
      let h1 := mkApp5 (mkFcC0 "take_append_left")
        c.u8Ty li.expr ri.expr wE hle
      let h2 := mkSliceProof c li 0 w true
      let lhs := c.mkTake wE (c.mkAppend li.expr ri.expr)
      let mid := c.mkTake wE li.expr
      let rhs := mkLeafExprAt li 0
      c.mkTrans c.listU8Ty lhs mid rhs h1 h2
    else if relOff + w ≤ leftBytes then
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeRightRw sumE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof sumE lbE)
      let h1 := mkApp6 (mkFcC0 "drop_take_append_left")
        c.u8Ty li.expr ri.expr offE wE hle
      let h2 := mkSliceProof c li relOff w false
      let lhs := c.mkTake wE (c.mkDrop offE (c.mkAppend li.expr ri.expr))
      let mid := c.mkTake wE (c.mkDrop offE li.expr)
      let rhs := mkLeafExprAt li relOff
      c.mkTrans c.listU8Ty lhs mid rhs h1 h2
    else
      let offE := mkNatLit relOff
      let hle := c.mkLeLeftRw (c.mkLen li.expr) lbE offE li.lenPf (c.mkNatLeProof lbE offE)
      let h1 := mkApp6 (mkFcC0 "drop_take_append_right")
        c.u8Ty li.expr ri.expr offE wE hle
      let fSub := mkLambda `n .default c.natTy
        (c.mkTake wE (c.mkDrop (c.mkSub offE (mkBVar 0)) ri.expr))
      let h2 := c.mkCongrArg c.natTy c.listU8Ty (c.mkLen li.expr) lbE fSub li.lenPf
      let newOff := relOff - leftBytes
      let h3 := mkSliceProof c ri newOff w false
      let lhs := c.mkTake wE (c.mkDrop offE (c.mkAppend li.expr ri.expr))
      let m1 := c.mkTake wE (c.mkDrop (c.mkSub offE (c.mkLen li.expr)) ri.expr)
      let m2 := c.mkTake wE (c.mkDrop (c.mkSub offE lbE) ri.expr)
      let rhs := mkLeafExprAt ri newOff
      c.mkTrans c.listU8Ty lhs m2 rhs
        (c.mkTrans c.listU8Ty lhs m1 m2 h1 h2) h3

private def mkSetProof (c : ProofCtx) (info : BTreeInfo)
    (relOff w : Nat) (vBytes : Lean.Expr) (isRootZero : Bool) : Lean.Expr × Lean.Expr :=
  match info with
  | .leaf _ _ e lenPf =>
    let pf :=
      if isRootZero then
        mkApp5 (mkFcC0 "prefix_replace_self")
          c.u8Ty e vBytes (mkNatLit w) lenPf
      else
        mkApp5 (mkFcC0 "replace_self")
          c.u8Ty e vBytes (mkNatLit w) lenPf
    (vBytes, pf)
  | .node li ri _ leftBytes _ _ _ =>
    let wE := mkNatLit w
    let lbE := mkNatLit leftBytes
    if isRootZero then
      let hle := c.mkLeRightRw wE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof wE lbE)
      let h1 := mkApp6 (mkFcC0 "prefix_replace_append_left")
        c.u8Ty li.expr ri.expr vBytes wE hle
      let (lUpd, h2) := mkSetProof c li 0 w vBytes true
      let lLhs := c.mkAppend vBytes (c.mkDrop wE li.expr)
      let fAppR := c.mkLamList (c.mkAppend (mkBVar 0) ri.expr)
      let h3 := c.mkCongrArg c.listU8Ty c.listU8Ty lLhs lUpd fAppR h2
      let lhs := c.mkAppend vBytes (c.mkDrop wE (c.mkAppend li.expr ri.expr))
      let mid := c.mkAppend lLhs ri.expr
      let rhs := c.mkAppend lUpd ri.expr
      (rhs, c.mkTrans c.listU8Ty lhs mid rhs h1 h3)
    else if relOff + w ≤ leftBytes then
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeRightRw sumE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof sumE lbE)
      let h1 := mkApp7 (mkFcC0 "replace_append_left")
        c.u8Ty li.expr ri.expr vBytes offE wE hle
      let (lUpd, h2) := mkSetProof c li relOff w vBytes false
      let lLhs := c.mkAppend (c.mkAppend (c.mkTake offE li.expr) vBytes) (c.mkDrop sumE li.expr)
      let fAppR := c.mkLamList (c.mkAppend (mkBVar 0) ri.expr)
      let h3 := c.mkCongrArg c.listU8Ty c.listU8Ty lLhs lUpd fAppR h2
      let origE := c.mkAppend li.expr ri.expr
      let lhs := c.mkAppend (c.mkAppend (c.mkTake offE origE) vBytes) (c.mkDrop sumE origE)
      let mid := c.mkAppend lLhs ri.expr
      let rhs := c.mkAppend lUpd ri.expr
      (rhs, c.mkTrans c.listU8Ty lhs mid rhs h1 h3)
    else
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeLeftRw (c.mkLen li.expr) lbE offE li.lenPf (c.mkNatLeProof lbE offE)
      let h1 := mkApp7 (mkFcC0 "replace_append_right")
        c.u8Ty li.expr ri.expr vBytes offE wE hle
      let fSub := c.mkLamNat (
        let d := c.mkSub offE (mkBVar 0)
        c.mkAppend li.expr
          (c.mkAppend (c.mkAppend (c.mkTake d ri.expr) vBytes) (c.mkDrop (c.mkAdd d wE) ri.expr)))
      let h2 := c.mkCongrArg c.natTy c.listU8Ty (c.mkLen li.expr) lbE fSub li.lenPf
      let newOff := relOff - leftBytes
      let (rUpd, h3) := mkSetProof c ri newOff w vBytes false
      let dLit := c.mkSub offE lbE
      let rLhs := c.mkAppend (c.mkAppend (c.mkTake dLit ri.expr) vBytes)
        (c.mkDrop (c.mkAdd dLit wE) ri.expr)
      let fAppL := c.mkLamList (c.mkAppend li.expr (mkBVar 0))
      let h4 := c.mkCongrArg c.listU8Ty c.listU8Ty rLhs rUpd fAppL h3
      let origE := c.mkAppend li.expr ri.expr
      let lhs := c.mkAppend (c.mkAppend (c.mkTake offE origE) vBytes) (c.mkDrop sumE origE)
      let dLen := c.mkSub offE (c.mkLen li.expr)
      let m1 := c.mkAppend li.expr
        (c.mkAppend (c.mkAppend (c.mkTake dLen ri.expr) vBytes)
          (c.mkDrop (c.mkAdd dLen wE) ri.expr))
      let m2 := c.mkAppend li.expr rLhs
      let rhs := c.mkAppend li.expr rUpd
      let h12 := c.mkTrans c.listU8Ty lhs m1 m2 h1 h2
      (rhs, c.mkTrans c.listU8Ty lhs m2 rhs h12 h4)

private def mkToFromProof (c : ProofCtx) (emitted : List (String × EmittedStructInfo))
    (bs hLen : Lean.Expr) (totalSize : Nat) : BTree → Lean.Expr × Lean.Expr
  | .leaf _ slot =>
    let offE := mkNatLit slot.off
    let wE := mkNatLit slot.bytes
    let dropBs := c.mkDrop offE bs
    let slice := c.mkTake wE dropBs
    let hDrop := mkApp3 (mkListC "length_drop") c.u8Ty offE bs
    let fSub := c.mkLamNat (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hDropEq := c.mkTrans c.natTy (c.mkLen dropBs)
      (c.mkSub (c.mkLen bs) offE) (c.mkSub (mkNatLit totalSize) offE) hDrop hSub
    let hLe := c.mkLeRightRw wE (c.mkLen dropBs) (c.mkSub (mkNatLit totalSize) offE) hDropEq
      (c.mkNatLeProof wE (c.mkSub (mkNatLit totalSize) offE))
    let hSliceLen := mkApp4 (mkListC "length_take_of_le") wE c.u8Ty dropBs hLe
    match slot.kind with
    | .pad bits =>
      let decoded := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
      let subE := mkApp2 c.intToBytesC wE (mkApp2 c.bvToIntC (mkNatLit bits) decoded)
      let pf := mkApp3 (mkFcC "toBytes_ofInt_ofBytes_eq") wE slice hSliceLen
      (subE, pf)
    | .data codec =>
      let decoded := mkCodecDecode c emitted codec slice
      let subE := mkCodecValBytes c emitted codec decoded
      let pf := mkCodecToFromPf c emitted codec slice hSliceLen
      (subE, pf)
  | .node l r startOff leftBytes totalBytes =>
    let (el, pfl) := mkToFromProof c emitted bs hLen totalSize l
    let (er, pfr) := mkToFromProof c emitted bs hLen totalSize r
    let rightBytes := totalBytes - leftBytes
    let offE := mkNatLit startOff
    let lbE := mkNatLit leftBytes
    let rbE := mkNatLit rightBytes
    let sumE := c.mkAdd lbE rbE
    let parentSlice := c.mkTake sumE (c.mkDrop offE bs)
    let fSub := c.mkLamNat (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hBound := c.mkLeRightRw sumE (c.mkSub (c.mkLen bs) offE)
      (c.mkSub (mkNatLit totalSize) offE) hSub
      (c.mkNatLeProof sumE (c.mkSub (mkNatLit totalSize) offE))
    let hLeft := mkApp6 (mkFcC0 "drop_take_of_take_eq")
      c.u8Ty bs offE lbE rbE hBound
    let hRight := mkApp6 (mkFcC0 "drop_drop_of_take_eq")
      c.u8Ty bs offE lbE rbE hBound
    let lSlice := c.mkTake lbE (c.mkDrop offE bs)
    let rSlice := c.mkTake rbE (c.mkDrop (c.mkAdd offE lbE) bs)
    let ha := c.mkTrans c.listU8Ty el lSlice (c.mkTake lbE parentSlice)
      pfl (c.mkSymm c.listU8Ty (c.mkTake lbE parentSlice) lSlice hLeft)
    let hb := c.mkTrans c.listU8Ty er rSlice (c.mkDrop lbE parentSlice)
      pfr (c.mkSymm c.listU8Ty (c.mkDrop lbE parentSlice) rSlice hRight)
    let pf := mkApp7 (mkFcC0 "append_take_drop_eq")
      c.u8Ty el er parentSlice lbE ha hb
    (c.mkAppend el er, pf)

/-! ## 3. Shared `O(1)` Sub-Slice / Sub-Replace Proof Combinators & `@[fc_bytes]` Registration -/

/-- Compose outer slice `hOuter` (`outerOff, outerW`) with inner slice `hSub` (`subOff, subW`). -/
private def mkComposedSubSlicePf (c : ProofCtx) (sBytes innerE spSliceRhs : Lean.Expr)
    (outerOff outerW subOff subW : Nat) (hOuter hSub : Lean.Expr) : Lean.Expr × Lean.Expr :=
  let absOff := outerOff + subOff
  let outerOffE := mkNatLit outerOff
  let outerWE := mkNatLit outerW
  let subOffE := mkNatLit subOff
  let subWE := mkNatLit subW
  let isZero := outerOff == 0
  let subIsZero := subOff == 0
  let spSliceLhs := c.mkSlice absOff subW sBytes
  let hNest :=
    if isZero && subIsZero then
      mkApp7 (mkFcC0 "nested_prefix_from_prefix")
        c.u8Ty sBytes innerE outerWE subWE hOuter (c.mkNatLeProof subWE outerWE)
    else if isZero then
      mkApp8 (mkFcC0 "nested_slice_from_prefix")
        c.u8Ty sBytes innerE outerWE subOffE subWE hOuter
        (c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE)
    else if subIsZero then
      mkApp8 (mkFcC0 "nested_slice_from_slice_zero")
        c.u8Ty sBytes innerE outerOffE outerWE subWE hOuter
        (c.mkNatLeProof subWE outerWE)
    else
      mkApp9 (mkFcC0 "nested_slice_from_slice")
        c.u8Ty sBytes innerE outerOffE outerWE subOffE subWE hOuter
        (c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE)
  let midSlice := c.mkSlice subOff subW innerE
  (spSliceLhs, c.mkTrans c.listU8Ty spSliceLhs midSlice spSliceRhs hNest hSub)

/-- Compose outer replace `hSetOuter` with inner replace `hInner` (`subOff, subW`). -/
private def mkComposedSubReplacePf (c : ProofCtx)
    (sBytes innerE inner' vBytes l' : Lean.Expr)
    (totalSize outerOff outerW subOff subW : Nat) (isSubWhole : Bool)
    (hOuter hInner hSetOuter hInnerLen hOuterLen : Lean.Expr) : Lean.Expr × Lean.Expr :=
  let absOff := outerOff + subOff
  let outerOffE := mkNatLit outerOff
  let outerWE := mkNatLit outerW
  let subOffE := mkNatLit subOff
  let subWE := mkNatLit subW
  let isZero := outerOff == 0
  let subIsZero := subOff == 0
  let spSetLhs := c.mkReplace absOff subW vBytes sBytes
  let spSetPf :=
    if isSubWhole then
      if isZero then
        mkApp8 (mkFcC0 "nested_whole_prefix_replace")
          c.u8Ty sBytes inner' vBytes l' outerWE hInner hSetOuter
      else
        mkApp9 (mkFcC0 "nested_whole_slice_replace")
          c.u8Ty sBytes inner' vBytes l' outerOffE outerWE hInner hSetOuter
    else if isZero && subIsZero then
      mkAppN (mkFcC0 "nested_prefix_replace_from_prefix")
        #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerWE, subWE,
          hOuter, hInner, hSetOuter, c.mkNatLeProof subWE outerWE, hInnerLen]
    else if isZero then
      mkAppN (mkFcC0 "nested_replace_from_prefix")
        #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerWE, subOffE, subWE,
          hOuter, hInner, hSetOuter,
          c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE, hInnerLen]
    else
      let sumOuter := c.mkAdd outerOffE outerWE
      let hFit := c.mkLeRightRw sumOuter (c.mkLen sBytes) (mkNatLit totalSize)
        hOuterLen (c.mkNatLeProof sumOuter (mkNatLit totalSize))
      if subIsZero then
        mkAppN (mkFcC0 "nested_replace_from_slice_zero")
          #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerOffE, outerWE, subWE,
            hOuter, hInner, hSetOuter, c.mkNatLeProof subWE outerWE, hInnerLen, hFit]
      else
        mkAppN (mkFcC0 "nested_replace_from_slice")
          #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerOffE, outerWE,
            subOffE, subWE, hOuter, hInner, hSetOuter,
            c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE, hInnerLen, hFit]
  (spSetLhs, spSetPf)

private def addSafeDef (nm : Name) (ty val : Lean.Expr) (isPub : Bool)
    (isAbbrev : Bool := false) : MetaM Unit := do
  let env ← getEnv
  let hints := if isAbbrev then .abbrev else .regular (getMaxHeight env val + 1)
  withCurrHeartbeats do
    addDecl (.defnDecl { name := nm, levelParams := [], type := ty, value := val
                         hints, safety := .safe }) (forceExpose := isPub)

private def addKernelThm (nm : Name) (vars : Array Lean.Expr)
    (concl pf : Lean.Expr) : MetaM Unit := do
  let ty ← mkForallFVars vars concl
  let val ← mkLambdaFVars vars pf
  withCurrHeartbeats do
    addDecl <| .thmDecl { name := nm, levelParams := [], type := ty, value := val }

/-- Register a kernel-checked equality theorem and attach `@[fc_bytes]`. -/
@[noinline] private def addFcEqTheorem (c : ProofCtx) (addFcSimp : Name → MetaM Unit)
    (nm : Name) (vars : Array Lean.Expr) (lhs rhs pf : Lean.Expr) : MetaM Unit := do
  addKernelThm nm vars (c.mkEqList lhs rhs) pf
  addFcSimp nm

private def mkFcFnInfosGo :
    List Name → AssocList Name Sym.ProofInstInfo → MetaM (AssocList Name Sym.ProofInstInfo)
  | [], acc => pure acc
  | fnNm :: rest, acc => do
    let acc' ← match ← Sym.mkProofInstInfo? fnNm with
      | some info => pure (acc.insertNew fnNm info)
      | none => pure acc
    mkFcFnInfosGo rest acc'

private def mkFcFnInfos (hasArrays : Bool) : MetaM (AssocList Name Sym.ProofInstInfo) :=
  let baseFns : List Name := [``HAppend.hAppend, ``OfNat.ofNat, ``List.take, ``List.drop,
    ``Int.toBytes, ``BitVec.toInt]
  let fns := if hasArrays then
      baseFns ++ [``LeanQbe.T.FC.c0ArrToBytes, ``LeanQbe.T.FC.c0ScalarToBytes]
    else baseFns
  mkFcFnInfosGo fns {}

private def peelForallTypes (ty : Lean.Expr) (vars : Array Lean.Expr) :
    Array Lean.Expr × Lean.Expr :=
  match ty with
  | .forallE _ d b _ => peelForallTypes b (vars.push d)
  | _ => (vars, ty)

@[noinline] private def addFcBytesTheorem (fcFnInfos : AssocList Name Sym.ProofInstInfo)
    (attrKind : AttributeKind) (nm : Name) : MetaM Unit := do
  let some info := (← getEnv).find? nm | return
  let (varTypes, body) := peelForallTypes info.type #[]
  let some (_, lhs, rhs) := body.eq?
    | Sym.Simp.addSymSimpTheorem FC.Bytes.fcBytesExt nm attrKind; return
  let pat : Sym.Pattern := {
    levelParams := []
    varTypes
    varInfos? := none
    pattern := lhs
    fnInfos := fcFnInfos
    checkTypeMask? := none
  }
  let thm : Sym.Simp.Theorem := {
    expr := mkConst nm
    pattern := pat
    rhs
    perm := false
    rhsVarMask := (1 <<< varTypes.size) - 1
  }
  FC.Bytes.fcBytesExt.add thm attrKind

/-! ## 4. `SubPathInfo` Metadata Construction -/

private def buildDirectSetFn (spec : StructSpec) (sName : Name) (mkC : Lean.Expr)
    (isSmall : Bool) (slotIdx : Nat) (slotName : String) : Lean.Expr → Lean.Expr → Lean.Expr :=
  let directSetDef := sName ++ Name.mkSimple ("set_" ++ slotName)
  if isSmall then
    fun s v => mkAppN mkC ((mkFieldVals sName s spec.slots).set! slotIdx v)
  else
    fun s v => mkApp2 (mkConst directSetDef) s v

private def appendNestedSubPaths (sName : Name) (sl : Slot) (isSingle isSmall : Bool)
    (mkDirectProj : Lean.Expr → Lean.Expr) (mkDirectSet : Lean.Expr → Lean.Expr → Lean.Expr)
    (subPaths : Array SubPathInfo) :
    Nat → Nat → List String → Array SubPathInfo → List String × Array SubPathInfo
  | 0, _, seen, paths => (seen, paths)
  | rem + 1, j, seen, paths =>
    if h : j < subPaths.size then
      let sp := subPaths[j]
      let fullName := sl.name ++ "_" ++ sp.pathName
      if strMem fullName seen then
        appendNestedSubPaths sName sl isSingle isSmall mkDirectProj mkDirectSet subPaths
          rem (j + 1) seen paths
      else
        let fullSetDef := sName ++ Name.mkSimple ("set_" ++ fullName)
        let mkNestedSet : Lean.Expr → Lean.Expr → Lean.Expr :=
          if isSmall || !sp.hasNamedSetter then
            fun s v => mkDirectSet s (sp.mkSetExpr (mkDirectProj s) v)
          else
            fun s v => mkApp2 (mkConst fullSetDef) s v
        let info : SubPathInfo := {
          pathName := fullName
          relOff := sl.off + sp.relOff
          bytes := sp.bytes
          fieldTy := sp.fieldTy
          isWhole := isSingle && sp.isWhole
          hasNamedSetter := sp.hasNamedSetter
          sliceThm := sName ++ Name.mkSimple ("slice_" ++ fullName)
          setDef := fullSetDef
          setToBytesThm := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
          mkProj := fun s => sp.mkProj (mkDirectProj s)
          mkSetExpr := mkNestedSet
          mkValBytes := sp.mkValBytes
        }
        appendNestedSubPaths sName sl isSingle isSmall mkDirectProj mkDirectSet subPaths
          rem (j + 1) (fullName :: seen) (paths.push info)
    else (seen, paths)

private def appendArrElemSubPaths (emitted : List (String × EmittedStructInfo)) (sName : Name)
    (sl : Slot) (isSingle : Bool) (elemCodec : ElemCodec) (elemBytes len : Nat)
    (elemTy instInh : Lean.Expr)
    (mkDirectProj : Lean.Expr → Lean.Expr) (mkDirectSet : Lean.Expr → Lean.Expr → Lean.Expr) :
    Nat → Nat → List String → Array SubPathInfo → List String × Array SubPathInfo
  | 0, _, seen, paths => (seen, paths)
  | rem + 1, k, seen, paths =>
    let fullName := sl.name ++ "_" ++ toString k
    if strMem fullName seen then
      appendArrElemSubPaths emitted sName sl isSingle elemCodec elemBytes len elemTy instInh
        mkDirectProj mkDirectSet rem (k + 1) seen paths
    else
      let kE := mkNatLit k
      let info : SubPathInfo := {
        pathName := fullName
        relOff := sl.off + elemBytes * k
        bytes := elemBytes
        fieldTy := elemTy
        isWhole := isSingle && len == 1
        hasNamedSetter := false
        sliceThm := sName ++ Name.mkSimple ("slice_" ++ fullName)
        setDef := Name.anonymous
        setToBytesThm := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
        mkProj := fun s =>
          mkAppN (mkConst ``LeanQbe.T.FC.C0Arr.get)
            #[elemTy, mkNatLit len, instInh, mkDirectProj s, kE]
        mkSetExpr := fun s v =>
          mkDirectSet s (mkAppN (mkConst ``LeanQbe.T.FC.C0Arr.set)
            #[elemTy, mkNatLit len, mkDirectProj s, kE, v])
        mkValBytes := fun c v => mkCodecValBytes c emitted elemCodec v
      }
      appendArrElemSubPaths emitted sName sl isSingle elemCodec elemBytes len elemTy instInh
        mkDirectProj mkDirectSet rem (k + 1) (fullName :: seen) (paths.push info)

private def buildSlotSubPathsGo (spec : StructSpec) (sName : Name)
    (emitted : List (String × EmittedStructInfo)) (instMap : List (String × Lean.Expr))
    (isSingle isSmall : Bool) (mkC : Lean.Expr) :
    Nat → Nat → List String → Array SubPathInfo → Except String (List String × Array SubPathInfo)
  | 0, _, seen, paths => .ok (seen, paths)
  | rem + 1, idx, seen, paths =>
    if h : idx < spec.slots.size then
      let sl := spec.slots[idx]
      if sl.isPad then
        buildSlotSubPathsGo spec sName emitted instMap isSingle isSmall mkC rem (idx + 1) seen paths
      else if strMem sl.name seen then
        .error ("duplicate field/path name '" ++ sl.name ++ "' in struct '" ++ spec.name ++ "'")
      else
        let seen1 := sl.name :: seen
        let fieldProjName := sName ++ Name.mkSimple sl.name
        let mkDirectProj := fun s => mkApp (mkConst fieldProjName) s
        let directSetDef := sName ++ Name.mkSimple ("set_" ++ sl.name)
        let mkDirectSet := buildDirectSetFn spec sName mkC isSmall idx sl.name
        let mkDirectBytes := fun c v => mkSlotValBytes c emitted sl v
        let paths1 := paths.push {
          pathName := sl.name
          relOff := sl.off
          bytes := sl.bytes
          fieldTy := mkSlotTy emitted sl
          isWhole := isSingle
          hasNamedSetter := true
          sliceThm := sName ++ Name.mkSimple ("slice_" ++ sl.name)
          setDef := directSetDef
          setToBytesThm := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
          mkProj := mkDirectProj
          mkSetExpr := mkDirectSet
          mkValBytes := mkDirectBytes
        }
        let (seen2, paths2) :=
          match sl.kind with
          | .data (.nested subName) =>
            let subInfo := assocGet! subName emitted
            appendNestedSubPaths sName sl isSingle isSmall mkDirectProj mkDirectSet
              subInfo.paths subInfo.paths.size 0 seen1 paths1
          | .data (.fixedArr elemCodec elemBytes len) =>
            if len ≤ maxInlineArrayFcElems then
              match assocGet? sl.name instMap with
              | some instInh =>
                let elemTy := mkCodecTy emitted elemCodec
                appendArrElemSubPaths emitted sName sl isSingle elemCodec elemBytes len
                  elemTy instInh mkDirectProj mkDirectSet len 0 seen1 paths1
              | none => (seen1, paths1)
            else (seen1, paths1)
          | _ => (seen1, paths1)
        buildSlotSubPathsGo spec sName emitted instMap isSingle isSmall mkC
          rem (idx + 1) seen2 paths2
    else .ok (seen, paths)

private def appendOverlaySubSlicePaths (spec : StructSpec) (sName : Name)
    (isSmall : Bool) (mkC : Lean.Expr) :
    Nat → Nat → List String → Array SubPathInfo → Array SubPathInfo
  | 0, _, _, paths => paths
  | rem + 1, j, seen, paths =>
    if h : j < spec.overlaySubSlices.size then
      let ss := spec.overlaySubSlices[j]
      let fullName := "_ov_" ++ ss.slotName ++ "_" ++ toString ss.relByteOff ++ "_" ++
        toString ss.widthBytes
      if strMem fullName seen then
        appendOverlaySubSlicePaths spec sName isSmall mkC rem (j + 1) seen paths
      else
        match findSlotIdx? spec.slots ss.slotName with
        | none =>
          appendOverlaySubSlicePaths spec sName isSmall mkC rem (j + 1) (fullName :: seen) paths
        | some slotIdx =>
          let mkDirectProj := fun s => mkApp (mkChildC sName ss.slotName) s
          let mkDirectSet := buildDirectSetFn spec sName mkC isSmall slotIdx ss.slotName
          let wBits := 8 * ss.widthBytes
          let info : SubPathInfo := {
            pathName := fullName
            relOff := ss.slotOff + ss.relByteOff
            bytes := ss.widthBytes
            fieldTy := mkApp (mkConst ``BitVec) (mkNatLit wBits)
            isWhole := false
            hasNamedSetter := false
            sliceThm := sName ++ Name.mkSimple ("slice_" ++ fullName)
            setDef := Name.anonymous
            setToBytesThm := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
            mkProj := fun s =>
              mkApp4 (mkFcC "c0OverlayGetBv")
                (mkNatLit ss.slotBytes) (mkNatLit ss.relByteOff) (mkNatLit ss.widthBytes)
                (mkDirectProj s)
            mkSetExpr := fun s v =>
              mkDirectSet s (mkApp5 (mkFcC "c0OverlaySetBv")
                (mkNatLit ss.slotBytes) (mkNatLit ss.relByteOff) (mkNatLit ss.widthBytes)
                (mkDirectProj s) v)
            mkValBytes := fun c v =>
              mkApp2 c.intToBytesC (mkNatLit ss.widthBytes)
                (mkApp2 c.bvToIntC (mkNatLit wBits) v)
          }
          appendOverlaySubSlicePaths spec sName isSmall mkC rem (j + 1) (fullName :: seen)
            (paths.push info)
    else paths

/-- Build `EmittedStructInfo` metadata for `spec` with resolved Lean name `sName`, including
direct slots, nested struct/union sub-paths, small fixed-array element sub-paths (`len ≤ 16`),
and union sub-width `@[fc_bytes]` slices. -/
private def buildStructInfo (spec : StructSpec) (sName : Name)
    (emitted : List (String × EmittedStructInfo))
    (instMap : List (String × Lean.Expr)) : Except String EmittedStructInfo :=
  let isSingle := spec.slots.size == 1 && !(spec.slots.getD 0 default).isPad
  let isSmall := spec.slots.size ≤ smallStructMaxSlots
  let mkC := mkConst (sName ++ `mk)
  match buildSlotSubPathsGo spec sName emitted instMap isSingle isSmall mkC
      spec.slots.size 0 [] #[] with
  | .error err => .error err
  | .ok (seen, paths1) =>
    let paths := appendOverlaySubSlicePaths spec sName isSmall mkC
      spec.overlaySubSlices.size 0 seen paths1
    .ok { sName, totalSize := spec.totalSize, isSingleUnpadded := isSingle, paths }

/-! ## 5. Modular Theorem Emitters (Arrays, Bitfields, Union Overlays, Bijections) -/

private def emitArrayElemTheoremsGo (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) (addFcSimp : Name → MetaM Unit)
    (sName : Name) (totalSize : Nat) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr) (fieldVals : Array Lean.Expr)
    (idx : Nat) (sl : Slot) (elemCodec : ElemCodec) (elemBytes len : Nat)
    (elemTy elemTo hElemLen arrVal innerE hOuter hInnerLen setOuterThmC setOuterDefC
      lenE elemBytesE hPos instInh : Lean.Expr) : Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, k => do
    let fullName := sl.name ++ "_" ++ toString k
    let kE := mkNatLit k
    let subOff := elemBytes * k
    let absOff := sl.off + subOff
    let getElemE := mkAppN (mkConst ``LeanQbe.T.FC.C0Arr.get) #[elemTy, lenE, instInh, arrVal, kE]
    let elemValBytes := mkCodecValBytes c emitted elemCodec getElemE
    let rawSubSlice :=
      if k == 0 then
        mkAppN (mkFcC "c0Arr_slice_elem_zero")
          #[elemTy, instInh, elemBytesE, lenE, elemTo, hElemLen, arrVal, hPos]
      else
        let hk := c.mkNatLtProof kE lenE
        mkAppN (mkFcC "c0Arr_slice_elem")
          #[elemTy, instInh, elemBytesE, lenE, elemTo, hElemLen, arrVal, kE, hk]
    let subMidTy := c.mkEqList (c.mkSlice subOff elemBytes innerE) elemValBytes
    let hSub ← mkExpectedTypeHint rawSubSlice subMidTy
    let (spSliceLhs, spSlicePf) ←
      if isSingle then
        let lhs := c.mkSlice absOff elemBytes sBytes
        pure (lhs, ← mkExpectedTypeHint hSub (c.mkEqList lhs elemValBytes))
      else
        pure (mkComposedSubSlicePf c sBytes innerE elemValBytes
          sl.off sl.bytes subOff elemBytes hOuter hSub)
    let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
    addFcEqTheorem c addFcSimp spSliceName #[s] spSliceLhs elemValBytes spSlicePf
    let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
    withMetaDeclD `v elemTy fun v => do
      let vBytes := mkCodecValBytes c emitted elemCodec v
      let updArr := mkAppN (mkConst ``LeanQbe.T.FC.C0Arr.set) #[elemTy, lenE, arrVal, kE, v]
      let inner' := mkCodecValBytes c emitted (.fixedArr elemCodec elemBytes len) updArr
      let rawInner :=
        if k == 0 then
          mkAppN (mkFcC "c0Arr_replace_elem_zero")
            #[elemTy, elemBytesE, lenE, elemTo, hElemLen, arrVal, hPos, v]
        else
          let hk := c.mkNatLtProof kE lenE
          mkAppN (mkFcC "c0Arr_replace_elem")
            #[elemTy, elemBytesE, lenE, elemTo, hElemLen, arrVal, kE, hk, v]
      let innerEqTy := c.mkEqList (c.mkReplace subOff elemBytes vBytes innerE) inner'
      let hInner ← mkExpectedTypeHint rawInner innerEqTy
      let updOuter :=
        if isSmall then mkAppN mkC (fieldVals.set! idx updArr)
        else mkApp2 setOuterDefC s updArr
      let l' := mkApp toBytesC updOuter
      let (spSetLhs, spSetPf) ←
        if isSingle && len == 1 then
          let lhs := mkApp2 (mkFcC "wholeReplace") sBytes vBytes
          let reflPf := mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty vBytes
          pure (lhs, ← mkExpectedTypeHint reflPf (c.mkEqList lhs l'))
        else if isSingle then
          let lhs := c.mkReplace absOff elemBytes vBytes sBytes
          pure (lhs, ← mkExpectedTypeHint hInner (c.mkEqList lhs l'))
        else
          let hSetOuter := mkApp2 setOuterThmC s updArr
          pure (mkComposedSubReplacePf c sBytes innerE inner' vBytes l'
            totalSize sl.off sl.bytes subOff elemBytes (len == 1)
            hOuter hInner hSetOuter hInnerLen hOuterLen)
      addFcEqTheorem c addFcSimp spSetName #[s, v] spSetLhs l' spSetPf
    emitArrayElemTheoremsGo c emitted addFcSimp sName totalSize isSingle isSmall
      s sBytes mkC toBytesC hOuterLen fieldVals idx sl elemCodec elemBytes len
      elemTy elemTo hElemLen arrVal innerE hOuter hInnerLen setOuterThmC setOuterDefC
      lenE elemBytesE hPos instInh rem (k + 1)

/-- Emit per-element `@[fc_bytes]` `slice_<arr>_<k>` and `set_<arr>_<k>_toBytes` theorems for
fixed-size arrays with `len ≤ maxInlineArrayFcElems`. -/
private def emitArrayElemTheorems (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo))
    (addFcSimp : Name → MetaM Unit)
    (sName : Name) (totalSize : Nat) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr) (fieldVals : Array Lean.Expr)
    (idx : Nat) (sl : Slot) (elemCodec : ElemCodec) (elemBytes len : Nat)
    (instInh : Lean.Expr) : MetaM Unit :=
  let elemTy := mkCodecTy emitted elemCodec
  let elemTo := mkCodecToBytesFn c emitted elemCodec
  let hElemLen := mkLambda `x .default elemTy (mkCodecLenPf c emitted elemCodec (mkBVar 0))
  let arrVal := fieldVals.getD idx default
  let innerE := mkCodecValBytes c emitted (.fixedArr elemCodec elemBytes len) arrVal
  let hOuter := mkApp (mkChildC sName ("slice_" ++ sl.name)) s
  let hInnerLen := mkCodecLenPf c emitted (.fixedArr elemCodec elemBytes len) arrVal
  let setOuterThmC := mkChildC sName ("set_" ++ sl.name ++ "_toBytes")
  let setOuterDefC := mkChildC sName ("set_" ++ sl.name)
  let lenE := mkNatLit len
  let elemBytesE := mkNatLit elemBytes
  let hPos := c.mkNatLtProof (mkNatLit 0) lenE
  emitArrayElemTheoremsGo c emitted addFcSimp sName totalSize isSingle isSmall
    s sBytes mkC toBytesC hOuterLen fieldVals idx sl elemCodec elemBytes len
    elemTy elemTo hElemLen arrVal innerE hOuter hInnerLen setOuterThmC setOuterDefC
    lenE elemBytesE hPos instInh len 0

private def emitOverlaySubSliceTheoremsGo (c : ProofCtx)
    (addFcSimp : Name → MetaM Unit)
    (spec : StructSpec) (sName : Name) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr) (fieldVals : Array Lean.Expr) :
    Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < spec.overlaySubSlices.size then
      let ss := spec.overlaySubSlices[j]
      match findSlotIdx? spec.slots ss.slotName with
      | none =>
        emitOverlaySubSliceTheoremsGo c addFcSimp spec sName isSingle isSmall
          s sBytes mkC toBytesC hOuterLen fieldVals rem (j + 1)
      | some slotIdx =>
        let fullName := "_ov_" ++ ss.slotName ++ "_" ++ toString ss.relByteOff ++ "_" ++
          toString ss.widthBytes
        let rawVal := fieldVals.getD slotIdx default
        let slotBytesE := mkNatLit ss.slotBytes
        let relOffE := mkNatLit ss.relByteOff
        let wBytesE := mkNatLit ss.widthBytes
        let wBits := 8 * ss.widthBytes
        let wBitsE := mkNatLit wBits
        let innerE := mkApp2 c.intToBytesC slotBytesE
          (mkApp2 c.bvToIntC (mkNatLit (8 * ss.slotBytes)) rawVal)
        let ovGetE := mkApp4 (mkFcC "c0OverlayGetBv") slotBytesE relOffE wBytesE rawVal
        let subRhs := mkApp2 c.intToBytesC wBytesE (mkApp2 c.bvToIntC wBitsE ovGetE)
        let hSub :=
          if ss.relByteOff == 0 then
            mkApp4 (mkFcC "c0Overlay_take")
              slotBytesE wBytesE (c.mkNatLeProof wBytesE slotBytesE) rawVal
          else
            mkApp5 (mkFcC "c0Overlay_slice")
              slotBytesE relOffE wBytesE
              (c.mkNatLeProof (c.mkAdd relOffE wBytesE) slotBytesE) rawVal
        let hOuter := mkApp (mkChildC sName ("slice_" ++ ss.slotName)) s
        let absOff := ss.slotOff + ss.relByteOff
        let (spSliceLhs, spSlicePf) ←
          if isSingle then
            let lhs := c.mkSlice absOff ss.widthBytes sBytes
            pure (lhs, ← mkExpectedTypeHint hSub (c.mkEqList lhs subRhs))
          else
            pure (mkComposedSubSlicePf c sBytes innerE subRhs
              ss.slotOff ss.slotBytes ss.relByteOff ss.widthBytes hOuter hSub)
        let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
        addFcEqTheorem c addFcSimp spSliceName #[s] spSliceLhs subRhs spSlicePf
        let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
        let vTy := mkApp (mkConst ``BitVec) wBitsE
        let setOuterThmC := mkChildC sName ("set_" ++ ss.slotName ++ "_toBytes")
        let setOuterDefC := mkChildC sName ("set_" ++ ss.slotName)
        let hInnerLen := mkApp2 (mkConst ``Int.toBytes_length) slotBytesE
          (mkApp2 c.bvToIntC (mkNatLit (8 * ss.slotBytes)) rawVal)
        withMetaDeclD `v vTy fun v => do
          let vBytes := mkApp2 c.intToBytesC wBytesE (mkApp2 c.bvToIntC wBitsE v)
          let updRaw := mkApp5 (mkFcC "c0OverlaySetBv")
            slotBytesE relOffE wBytesE rawVal v
          let inner' := mkApp2 c.intToBytesC slotBytesE
            (mkApp2 c.bvToIntC (mkNatLit (8 * ss.slotBytes)) updRaw)
          let rawInner :=
            if ss.relByteOff == 0 then
              mkApp5 (mkFcC "c0Overlay_prefix_replace")
                slotBytesE wBytesE (c.mkNatLeProof wBytesE slotBytesE) rawVal v
            else
              mkAppN (mkFcC "c0Overlay_replace")
                #[slotBytesE, relOffE, wBytesE,
                  c.mkNatLeProof (c.mkAdd relOffE wBytesE) slotBytesE, rawVal, v]
          let innerEqTy := c.mkEqList (c.mkReplace ss.relByteOff ss.widthBytes vBytes innerE) inner'
          let hInner ← mkExpectedTypeHint rawInner innerEqTy
          let updOuter :=
            if isSmall then mkAppN mkC (fieldVals.set! slotIdx updRaw)
            else mkApp2 setOuterDefC s updRaw
          let l' := mkApp toBytesC updOuter
          let (spSetLhs, spSetPf) ←
            if isSingle then
              let lhs := c.mkReplace absOff ss.widthBytes vBytes sBytes
              pure (lhs, ← mkExpectedTypeHint hInner (c.mkEqList lhs l'))
            else
              let hSetOuter := mkApp2 setOuterThmC s updRaw
              pure (mkComposedSubReplacePf c sBytes innerE inner' vBytes l'
                spec.totalSize ss.slotOff ss.slotBytes ss.relByteOff ss.widthBytes false
                hOuter hInner hSetOuter hInnerLen hOuterLen)
          addFcEqTheorem c addFcSimp spSetName #[s, v] spSetLhs l' spSetPf
        emitOverlaySubSliceTheoremsGo c addFcSimp spec sName isSingle isSmall
          s sBytes mkC toBytesC hOuterLen fieldVals rem (j + 1)

/-- Emit sub-width `@[fc_bytes]` slice/replace theorems on union / inline-union slots. -/
private def emitOverlaySubSliceTheorems (c : ProofCtx)
    (addFcSimp : Name → MetaM Unit)
    (spec : StructSpec) (sName : Name) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr) (fieldVals : Array Lean.Expr) :
    MetaM Unit :=
  emitOverlaySubSliceTheoremsGo c addFcSimp spec sName isSingle isSmall
    s sBytes mkC toBytesC hOuterLen fieldVals spec.overlaySubSlices.size 0

private def emitAccessorTriple (sQ exposePfx grindSimpAttr : String) (isSmall : Bool)
    (fieldNm slotNm : String) (w : Nat) (getBody updRaw pfBody : String) :
    CommandElabM Unit := do
  let fQ := q fieldNm; let slQ := q slotNm
  let setQ := q ("set_" ++ fieldNm); let setSlQ := q ("set_" ++ slotNm)
  let thmQ := q (fieldNm ++ "_set_" ++ fieldNm)
  let wS := toString w
  let updBody :=
    if isSmall then "{ s with " ++ slQ ++ " := " ++ updRaw ++ " }"
    else sQ ++ "." ++ setSlQ ++ " s (" ++ updRaw ++ ")"
  elabRecordCmd (exposePfx ++ "def " ++ sQ ++ "." ++ fQ ++ " (s : " ++ sQ ++
    ") : BitVec " ++ wS ++ " :=\n  " ++ getBody)
  elabRecordCmd (exposePfx ++ "def " ++ sQ ++ "." ++ setQ ++ " (s : " ++ sQ ++
    ") (v : BitVec " ++ wS ++ ") : " ++ sQ ++ " :=\n  " ++ updBody)
  elabRecordCmd (grindSimpAttr ++ "theorem " ++ sQ ++ "." ++ thmQ ++ " (s : " ++ sQ ++
    ") (v : BitVec " ++ wS ++ ") :\n    (" ++ sQ ++ "." ++ setQ ++ " s v)." ++ fQ ++
    " = v :=\n  " ++ pfBody)

private def emitBitfieldsGo (sQ exposePfx grindSimpAttr : String) (isSmall : Bool)
    (bfs : Array BitfieldSpec) : Nat → Nat → CommandElabM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < bfs.size then
      let bf := bfs[j]
      let slQ := q bf.slotName
      let boS := toString bf.bitOff
      let wS := toString bf.width
      emitAccessorTriple sQ exposePfx grindSimpAttr isSmall bf.fieldName bf.slotName bf.width
        ("LeanQbe.T.FC.c0BfGet " ++ boS ++ " " ++ wS ++ " s." ++ slQ)
        ("LeanQbe.T.FC.c0BfSet " ++ boS ++ " " ++ wS ++ " s." ++ slQ ++ " v")
        ("LeanQbe.T.FC.c0BfGet_c0BfSet_same " ++ boS ++ " " ++ wS ++ " (by decide) s." ++ slQ ++
          " v")
      emitBitfieldsGo sQ exposePfx grindSimpAttr isSmall bfs rem (j + 1)

private def emitScalarOverlaysGo (sQ exposePfx grindSimpAttr : String) (isSmall : Bool)
    (ovs : Array OverlaySpec) : Nat → Nat → CommandElabM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < ovs.size then
      let ov := ovs[j]
      let slQ := q ov.slotName
      match ov.kind with
      | .scalarOverlay rOff mBytes =>
        let mBits := 8 * mBytes
        if rOff == 0 && mBytes == ov.slotBytes then
          emitAccessorTriple sQ exposePfx grindSimpAttr isSmall ov.memberName ov.slotName mBits
            ("s." ++ slQ) "v" "rfl"
        else
          let sbS := toString ov.slotBytes
          let roS := toString rOff
          let mbS := toString mBytes
          let rBitsS := toString (8 * rOff)
          let mBitsS := toString mBits
          emitAccessorTriple sQ exposePfx grindSimpAttr isSmall ov.memberName ov.slotName mBits
            ("LeanQbe.T.FC.c0OverlayGetBv " ++ sbS ++ " " ++ roS ++ " " ++ mbS ++ " s." ++ slQ)
            ("LeanQbe.T.FC.c0OverlaySetBv " ++ sbS ++ " " ++ roS ++ " " ++ mbS ++ " s." ++ slQ ++
              " v")
            ("LeanQbe.T.FC.c0BfGet_c0BfSet_same " ++ rBitsS ++ " " ++ mBitsS ++
              " (by decide) s." ++ slQ ++ " v")
      | .bitfieldOverlay totalBitOff width =>
        let tbS := toString totalBitOff
        let wS := toString width
        emitAccessorTriple sQ exposePfx grindSimpAttr isSmall ov.memberName ov.slotName width
          ("LeanQbe.T.FC.c0BfGet " ++ tbS ++ " " ++ wS ++ " s." ++ slQ)
          ("LeanQbe.T.FC.c0BfSet " ++ tbS ++ " " ++ wS ++ " s." ++ slQ ++ " v")
          ("LeanQbe.T.FC.c0BfGet_c0BfSet_same " ++ tbS ++ " " ++ wS ++ " (by decide) s." ++ slQ ++
            " v")
      | .codecPrefix _ _ => pure ()
      emitScalarOverlaysGo sQ exposePfx grindSimpAttr isSmall ovs rem (j + 1)

/-- Emit typed bitfield projections, setters, and `[simp, grind =]` read-over-write theorems,
plus typed union / inline-union member projections, setters, and read-over-write theorems. -/
private def emitBitfieldAndOverlayCmds (spec : StructSpec)
    (exposePfx grindSimpAttr : String) : CommandElabM Unit := do
  let sQ := q spec.name
  let isSmall := spec.slots.size ≤ smallStructMaxSlots
  emitBitfieldsGo sQ exposePfx grindSimpAttr isSmall spec.bitfields spec.bitfields.size 0
  emitScalarOverlaysGo sQ exposePfx grindSimpAttr isSmall spec.overlays spec.overlays.size 0

private def emitCodecOverlayDeclsGo (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo))
    (spec : StructSpec) (sName : Name) (isPub isSmall : Bool)
    (sTy mkC : Lean.Expr) : Nat → Nat → Array Name → MetaM (Array Name)
  | 0, _, acc => pure acc
  | rem + 1, j, acc => do
    if h : j < spec.overlays.size then
      let ov := spec.overlays[j]
      match ov.kind with
      | .codecPrefix codec mBytes =>
        match findSlotIdx? spec.slots ov.slotName with
        | none =>
          emitCodecOverlayDeclsGo c emitted spec sName isPub isSmall sTy mkC rem (j + 1) acc
        | some slotIdx =>
          let mTy := mkCodecTy emitted codec
          let encFn := mkCodecToBytesFn c emitted codec
          let decFn := mkCodecFromBytesFn c emitted codec
          let slotBytesE := mkNatLit ov.slotBytes
          let slotBitsE := mkNatLit (8 * ov.slotBytes)
          let mBytesE := mkNatLit mBytes
          let projName := sName ++ Name.mkSimple ov.memberName
          let setName := sName ++ Name.mkSimple ("set_" ++ ov.memberName)
          let thmName := sName ++ Name.mkSimple (ov.memberName ++ "_set_" ++ ov.memberName)
          let slotProjC := mkChildC sName ov.slotName
          let setSlotC := mkChildC sName ("set_" ++ ov.slotName)
          withMetaDeclD `s sTy fun s => do
            let rawS := mkApp slotProjC s
            let rawBytes := mkApp2 c.intToBytesC slotBytesE (mkApp2 c.bvToIntC slotBitsE rawS)
            let projBody := mkApp decFn (c.mkTake mBytesE rawBytes)
            addSafeDef projName (← mkForallFVars #[s] mTy) (← mkLambdaFVars #[s] projBody) isPub
            withMetaDeclD `v mTy fun v => do
              let vBytes := mkApp encFn v
              let combBytes := c.mkAppend vBytes (c.mkDrop mBytesE rawBytes)
              let newRaw := mkApp2 c.bvOfIntC slotBitsE (mkApp c.intOfBytesC combBytes)
              let setBody :=
                if isSmall then
                  mkAppN mkC ((mkFieldVals sName s spec.slots).set! slotIdx newRaw)
                else
                  mkApp2 setSlotC s newRaw
              addSafeDef setName (← mkForallFVars #[s, v] sTy) (← mkLambdaFVars #[s, v] setBody)
                isPub
              let vLenPf := mkCodecLenPf c emitted codec v
              let rawLenPf := mkApp2 (mkConst ``Int.toBytes_length) slotBytesE
                (mkApp2 c.bvToIntC slotBitsE rawS)
              let dropRaw := c.mkDrop mBytesE rawBytes
              let hDropLen := mkApp3 (mkListC "length_drop") c.u8Ty mBytesE rawBytes
              let hApp := mkApp3 (mkListC "length_append") c.u8Ty vBytes dropRaw
              let f1 := c.mkLamNat (c.mkAdd (mkBVar 0) (c.mkLen dropRaw))
              let s1 := c.mkCongrArg c.natTy c.natTy (c.mkLen vBytes) mBytesE f1 vLenPf
              let f2 := c.mkLamNat (c.mkAdd mBytesE (mkBVar 0))
              let s2 := c.mkCongrArg c.natTy c.natTy (c.mkLen dropRaw)
                (c.mkSub (c.mkLen rawBytes) mBytesE) f2 hDropLen
              let f3 := c.mkLamNat (c.mkAdd mBytesE (c.mkSub (mkBVar 0) mBytesE))
              let s3 := c.mkCongrArg c.natTy c.natTy (c.mkLen rawBytes) slotBytesE f3
                rawLenPf
              let p12 := c.mkTrans c.natTy (c.mkAdd (c.mkLen vBytes) (c.mkLen dropRaw))
                (c.mkAdd mBytesE (c.mkLen dropRaw))
                (c.mkAdd mBytesE (c.mkSub (c.mkLen rawBytes) mBytesE)) s1 s2
              let p123 := c.mkTrans c.natTy (c.mkAdd (c.mkLen vBytes) (c.mkLen dropRaw))
                (c.mkAdd mBytesE (c.mkSub (c.mkLen rawBytes) mBytesE))
                (c.mkAdd mBytesE (c.mkSub slotBytesE mBytesE)) p12 s3
              let totEq := c.mkTrans c.natTy (c.mkLen combBytes)
                (c.mkAdd (c.mkLen vBytes) (c.mkLen dropRaw))
                (c.mkAdd mBytesE (c.mkSub slotBytesE mBytesE)) hApp p123
              let hCombLen ← mkExpectedTypeHint totEq (c.mkEqNat (c.mkLen combBytes) slotBytesE)
              let hRound := mkApp3 (mkFcC "toBytes_ofInt_ofBytes_eq")
                slotBytesE combBytes hCombLen
              let hLeV := c.mkLeRightRw mBytesE (c.mkLen vBytes) mBytesE vLenPf
                (c.mkNatLeProof mBytesE mBytesE)
              let hTakeApp := mkApp5 (mkFcC0 "take_append_left")
                c.u8Ty vBytes dropRaw mBytesE hLeV
              let hTakeSelf := mkApp4 (mkFcC0 "take_self")
                c.u8Ty vBytes mBytesE vLenPf
              let roundBytes := mkApp2 c.intToBytesC slotBytesE
                (mkApp2 c.bvToIntC slotBitsE newRaw)
              let fTake := c.mkLamList (c.mkTake mBytesE (mkBVar 0))
              let hTakeRound := c.mkCongrArg c.listU8Ty c.listU8Ty
                roundBytes combBytes fTake hRound
              let hTakeComb := c.mkTrans c.listU8Ty (c.mkTake mBytesE combBytes)
                (c.mkTake mBytesE vBytes) vBytes hTakeApp hTakeSelf
              let hSliceEq := c.mkTrans c.listU8Ty (c.mkTake mBytesE roundBytes)
                (c.mkTake mBytesE combBytes) vBytes hTakeRound hTakeComb
              let hDecCongr := c.mkCongrArg c.listU8Ty mTy
                (c.mkTake mBytesE roundBytes) vBytes decFn hSliceEq
              let hFromTo := mkCodecFromToPf c emitted codec v
              let fullPf := c.mkTrans mTy (mkApp decFn (c.mkTake mBytesE roundBytes))
                (mkApp decFn vBytes) v hDecCongr hFromTo
              let lhsE := mkApp (mkConst projName) (mkApp2 (mkConst setName) s v)
              let eqConcl := mkApp3 (mkConst ``Eq [.one]) mTy lhsE v
              addKernelThm thmName #[s, v] eqConcl (← mkExpectedTypeHint fullPf eqConcl)
          emitCodecOverlayDeclsGo c emitted spec sName isPub isSmall sTy mkC rem (j + 1)
            (acc.push thmName)
      | _ =>
        emitCodecOverlayDeclsGo c emitted spec sName isPub isSmall sTy mkC rem (j + 1) acc
    else pure acc

/-- Emit `MetaM` accessors, setters, and read-over-write theorems for non-scalar union members
(`.codecPrefix`, e.g. struct or fixed-array arms of a union). -/
private def emitCodecOverlayDecls (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo))
    (spec : StructSpec) (sName : Name) (isPub isSmall : Bool)
    (mkC : Lean.Expr) : MetaM (Array Name) :=
  emitCodecOverlayDeclsGo c emitted spec sName isPub isSmall (mkConst sName) mkC
    spec.overlays.size 0 #[]

private def foldFromToCongr (c : ProofCtx) (emitted : List (String × EmittedStructInfo))
    (slots : Array Slot) (fieldVals : Array Lean.Expr) (info : BTreeInfo) :
    Nat → Nat → Lean.Expr → MetaM Lean.Expr
  | 0, _, accPf => pure accPf
  | rem + 1, idx, accPf => do
    if h : idx < slots.size then
      let sl := slots[idx]
      let fv := fieldVals.getD idx default
      let isZero := sl.off == 0
      let hSlice := mkSliceProof c info sl.off sl.bytes isZero
      let sliceE := c.mkSlice sl.off sl.bytes info.expr
      let leafE := mkSlotValBytes c emitted sl fv
      let hField := match sl.kind with
        | .pad bits =>
          let bvTy := mkApp (mkConst ``BitVec) (mkNatLit bits)
          let fDec := c.mkLamList
            (mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC (mkBVar 0)))
          let h1 := c.mkCongrArg c.listU8Ty bvTy sliceE leafE fDec hSlice
          let h2 := mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
            (mkNatLit bits) (mkNatLit sl.bytes) (c.mkNatRefl (mkNatLit bits)) fv
          let decSlice := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC sliceE)
          let decLeaf := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC leafE)
          c.mkTrans bvTy decSlice decLeaf fv h1 h2
        | .data codec =>
          let fTy := mkCodecTy emitted codec
          let decFn := mkCodecFromBytesFn c emitted codec
          let h1 := c.mkCongrArg c.listU8Ty fTy sliceE leafE decFn hSlice
          let h2 := mkCodecFromToPf c emitted codec fv
          let decSlice := mkCodecDecode c emitted codec sliceE
          let decLeaf := mkCodecDecode c emitted codec leafE
          c.mkTrans fTy decSlice decLeaf fv h1 h2
      let accPf' ← mkCongr accPf hField
      foldFromToCongr c emitted slots fieldVals info rem (idx + 1) accPf'
    else pure accPf

/-- Emit `fromBytes_toBytes`, `toBytes_fromBytes`, `toBytes_inj`, `of_region`, and
`of_region_frame` for `sName`. -/
private def emitBijectionAndRegionTheorems (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) (sName : Name) (totalSize : Nat)
    (slots : Array Slot) (tree : BTree) : MetaM Unit := do
  let sTy := mkConst sName
  let mkC := mkConst (sName ++ `mk)
  let toBytesC := mkConst (sName ++ `toBytes)
  let fromBytesC := mkConst (sName ++ `fromBytes)
  let fromToName := sName ++ `fromBytes_toBytes
  withMetaDeclD `s sTy fun s => do
    let sBytes := mkApp toBytesC s
    let fieldVals := mkFieldVals sName s slots
    let projVals := mkSlotProjs sName s slots.size
    let info := buildBTreeInfo c emitted projVals tree
    let accPf ← foldFromToCongr c emitted slots fieldVals info slots.size 0 (← mkEqRefl mkC)
    addKernelThm fromToName #[s] (mkApp3 (mkConst ``Eq [.one]) sTy (mkApp fromBytesC sBytes) s)
      accPf
  let toFromName := sName ++ `toBytes_fromBytes
  withMetaDeclD `bs c.listU8Ty fun bs => do
    withMetaDeclD `h (c.mkEqNat (c.mkLen bs) (mkNatLit totalSize)) fun h => do
      let (rootE, pfRoot) := mkToFromProof c emitted bs h totalSize tree
      let pfDrop := mkApp4 (mkFcC0 "drop_take_self")
        c.u8Ty bs (mkNatLit totalSize) h
      let pfFinal := c.mkTrans c.listU8Ty rootE
        (c.mkTake (mkNatLit totalSize) (c.mkDrop (mkNatLit 0) bs)) bs pfRoot pfDrop
      addKernelThm toFromName #[bs, h]
        (c.mkEqList (mkApp toBytesC (mkApp fromBytesC bs)) bs) pfFinal
  let injName := sName ++ `toBytes_inj
  let fromToC := mkConst fromToName
  withMetaDecl `s₁ .implicit sTy fun s₁ => do
    withMetaDecl `s₂ .implicit sTy fun s₂ => do
      withMetaDeclD `h (c.mkEqList (mkApp toBytesC s₁) (mkApp toBytesC s₂)) fun h => do
        let h1 := c.mkSymm sTy (mkApp fromBytesC (mkApp toBytesC s₁)) s₁ (mkApp fromToC s₁)
        let h2 := c.mkCongrArg c.listU8Ty sTy
          (mkApp toBytesC s₁) (mkApp toBytesC s₂) fromBytesC h
        let h12 := c.mkTrans sTy s₁ (mkApp fromBytesC (mkApp toBytesC s₁))
          (mkApp fromBytesC (mkApp toBytesC s₂)) h1 h2
        let pf := c.mkTrans sTy s₁ (mkApp fromBytesC (mkApp toBytesC s₂)) s₂
          h12 (mkApp fromToC s₂)
        addKernelThm injName #[s₁, s₂, h] (mkApp3 (mkConst ``Eq [.one]) sTy s₁ s₂) pf
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
  withMetaDecl `a .implicit bv64Ty fun a => do
    let regP := mkApp2 (mkQbeTC "region") a (mkNatLit totalSize)
    withMetaDecl `m .implicit mem64Ty fun m => do
      withMetaDeclD `h (mkApp regP m) fun h => do
        let body := mkLambda `s .default sTy
          (mkApp3 (mkQbeTC "bytes") a (mkApp toBytesC (mkBVar 0)) m)
        let pf := mkApp8 (mkFcC "bytes_of_region_bij")
          sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a m h
        addKernelThm (sName ++ `of_region) #[a, m, h] (mkApp2 (mkConst ``Exists [.one]) sTy body) pf
    let rTy ← mkArrow mem64Ty (mkSort .zero)
    withMetaDecl `R .implicit rTy fun R => do
      withMetaDecl `m .implicit mem64Ty fun m => do
        let hypTy := mkApp (← mkAppM ``Std.ExtHashMap.sep #[regP, R]) m
        withMetaDeclD `h hypTy fun h => do
          let bytesP := mkApp2 (mkQbeTC "bytes") a (mkApp toBytesC (mkBVar 0))
          let sepBytes ← mkAppM ``Std.ExtHashMap.sep #[bytesP, R]
          let exTy := mkApp2 (mkConst ``Exists [.one]) sTy
            (mkLambda `s .default sTy (mkApp sepBytes m))
          let pf := mkApp9 (mkFcC "bytes_of_region_bij_frame")
            sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a R m h
          addKernelThm (sName ++ `of_region_frame) #[a, R, m, h] exTy pf

/-! ## 6. Direct & Nested `@[fc_bytes]` Slice/Replace Emission (`emitSlotSliceAndSetTheorems`) -/

private def emitSingleNestedPathsGo (c : ProofCtx) (addFcSimp : Name → MetaM Unit)
    (sName : Name) (slName : String) (s sBytes mkC toBytesC subVal : Lean.Expr)
    (paths : Array SubPathInfo) : Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < paths.size then
      let sp := paths[j]
      let fullName := slName ++ "_" ++ sp.pathName
      let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
      let spSliceLhs := c.mkSlice sp.relOff sp.bytes sBytes
      let spSliceRhs := sp.mkValBytes c (sp.mkProj subVal)
      addFcEqTheorem c addFcSimp spSliceName #[s] spSliceLhs spSliceRhs
        (mkApp (mkConst sp.sliceThm) subVal)
      let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
      withMetaDeclD `v sp.fieldTy fun v => do
        let vBytes := sp.mkValBytes c v
        let spSetLhs :=
          if sp.isWhole then mkApp2 (mkFcC "wholeReplace") sBytes vBytes
          else c.mkReplace sp.relOff sp.bytes vBytes sBytes
        let spSetRhs := mkApp toBytesC (mkApp mkC (sp.mkSetExpr subVal v))
        addFcEqTheorem c addFcSimp spSetName #[s, v] spSetLhs spSetRhs
          (mkApp2 (mkConst sp.setToBytesThm) subVal v)
      emitSingleNestedPathsGo c addFcSimp sName slName s sBytes mkC toBytesC subVal paths
        rem (j + 1)

private def emitMultiNestedPathsGo (c : ProofCtx) (addFcSimp : Name → MetaM Unit)
    (sName : Name) (totalSize : Nat) (isSmall : Bool) (idx : Nat) (sl : Slot)
    (setThmName : Name) (setDefC s sBytes mkC toBytesC hOuterLen : Lean.Expr)
    (fieldVals : Array Lean.Expr) (subInfo : EmittedStructInfo)
    (subVal innerE hOuter hInnerLen : Lean.Expr) : Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < subInfo.paths.size then
      let sp := subInfo.paths[j]
      let fullName := sl.name ++ "_" ++ sp.pathName
      let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
      let spSliceRhs := sp.mkValBytes c (sp.mkProj subVal)
      let hSub := mkApp (mkConst sp.sliceThm) subVal
      let (spSliceLhs, spSlicePf) := mkComposedSubSlicePf c sBytes innerE spSliceRhs
        sl.off sl.bytes sp.relOff sp.bytes hOuter hSub
      addFcEqTheorem c addFcSimp spSliceName #[s] spSliceLhs spSliceRhs spSlicePf
      let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
      let spSetDefC := mkChildC sName ("set_" ++ fullName)
      withMetaDeclD `v sp.fieldTy fun v => do
        let vBytes := sp.mkValBytes c v
        let updSub := sp.mkSetExpr subVal v
        let inner' := mkApp (mkChildC subInfo.sName "toBytes") updSub
        let updOuter :=
          if isSmall || !sp.hasNamedSetter then
            if isSmall then mkAppN mkC (fieldVals.set! idx updSub)
            else mkApp2 setDefC s updSub
          else
            mkApp2 spSetDefC s v
        let l' := mkApp toBytesC updOuter
        let hInner := mkApp2 (mkConst sp.setToBytesThm) subVal v
        let hSetOuter := mkApp2 (mkConst setThmName) s updSub
        let (spSetLhs, spSetPf) := mkComposedSubReplacePf c sBytes innerE inner' vBytes l'
          totalSize sl.off sl.bytes sp.relOff sp.bytes sp.isWhole
          hOuter hInner hSetOuter hInnerLen hOuterLen
        addFcEqTheorem c addFcSimp spSetName #[s, v] spSetLhs l' spSetPf
      emitMultiNestedPathsGo c addFcSimp sName totalSize isSmall idx sl setThmName setDefC
        s sBytes mkC toBytesC hOuterLen fieldVals subInfo subVal innerE hOuter hInnerLen
        rem (j + 1)

private def emitMultiSlotTheoremsGo (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo)) (instMap : List (String × Lean.Expr))
    (addFcSimp : Name → MetaM Unit) (slots : Array Slot) (sName : Name)
    (totalSize : Nat) (isSmall : Bool) (s sBytes mkC toBytesC hOuterLen : Lean.Expr)
    (fieldVals : Array Lean.Expr) (info : BTreeInfo) : Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, idx => do
    if h : idx < slots.size then
      let sl := slots[idx]
      if sl.isPad then
        emitMultiSlotTheoremsGo c emitted instMap addFcSimp slots sName totalSize isSmall
          s sBytes mkC toBytesC hOuterLen fieldVals info rem (idx + 1)
      else
        let isZero := sl.off == 0
        let fv := fieldVals.getD idx default
        let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
        let sliceLhs := c.mkSlice sl.off sl.bytes sBytes
        let sliceRhs := mkSlotValBytes c emitted sl fv
        addFcEqTheorem c addFcSimp sliceThmName #[s] sliceLhs sliceRhs
          (mkSliceProof c info sl.off sl.bytes isZero)
        let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
        let setDefC := mkChildC sName ("set_" ++ sl.name)
        let fTy := mkSlotTy emitted sl
        withMetaDeclD `v fTy fun v => do
          let vBytes := mkSlotValBytes c emitted sl v
          let setLhs := c.mkReplace sl.off sl.bytes vBytes sBytes
          let updStruct :=
            if isSmall then mkAppN mkC (fieldVals.set! idx v)
            else mkApp2 setDefC s v
          let setRhs := mkApp toBytesC updStruct
          let (_, setPf) := mkSetProof c info sl.off sl.bytes vBytes isZero
          addFcEqTheorem c addFcSimp setThmName #[s, v] setLhs setRhs setPf
        match sl.kind with
        | .data (.nested subName) =>
          let subInfo := assocGet! subName emitted
          let innerE := mkApp (mkChildC subInfo.sName "toBytes") fv
          let hOuter := mkApp (mkConst sliceThmName) s
          let hInnerLen := mkApp (mkChildC subInfo.sName "toBytes_length") fv
          emitMultiNestedPathsGo c addFcSimp sName totalSize isSmall idx sl setThmName setDefC
            s sBytes mkC toBytesC hOuterLen fieldVals subInfo fv innerE hOuter hInnerLen
            subInfo.paths.size 0
        | .data (.fixedArr elemCodec elemBytes len) =>
          if len ≤ maxInlineArrayFcElems then
            if let some instInh := assocGet? sl.name instMap then
              emitArrayElemTheorems c emitted addFcSimp sName totalSize false isSmall
                s sBytes mkC toBytesC hOuterLen fieldVals idx sl elemCodec elemBytes len instInh
        | _ => pure ()
        emitMultiSlotTheoremsGo c emitted instMap addFcSimp slots sName totalSize isSmall
          s sBytes mkC toBytesC hOuterLen fieldVals info rem (idx + 1)

private def emitSlotSliceAndSetTheorems (c : ProofCtx)
    (emitted : List (String × EmittedStructInfo))
    (instMap : List (String × Lean.Expr))
    (addFcSimp : Name → MetaM Unit)
    (spec : StructSpec) (sName : Name) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr)
    (fieldVals : Array Lean.Expr) (info : BTreeInfo) : MetaM Unit := do
  let slots := spec.slots
  let totalSize := spec.totalSize
  if isSingle then
    let sl := slots.getD 0 default
    let fv0 := fieldVals.getD 0 default
    let leafE := mkSlotValBytes c emitted sl fv0
    let reflLeaf := mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty leafE
    addKernelThm (sName ++ `toBytes_eq) #[s] (c.mkEqList sBytes leafE) reflLeaf
    addFcEqTheorem c addFcSimp (sName ++ Name.mkSimple ("whole_" ++ sl.name)) #[s]
      (mkApp (mkFcC "wholeSlice") sBytes) leafE reflLeaf
    let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
    let sliceLhs := c.mkTake (mkNatLit totalSize) sBytes
    addFcEqTheorem c addFcSimp sliceThmName #[s] sliceLhs leafE
      (mkSliceProof c info 0 totalSize true)
    let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
    let fTy := mkSlotTy emitted sl
    withMetaDeclD `v fTy fun v => do
      let vBytes := mkSlotValBytes c emitted sl v
      let setLhs := mkApp2 (mkFcC "wholeReplace") sBytes vBytes
      let setRhs := mkApp toBytesC (mkApp mkC v)
      let setPf := mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty vBytes
      addFcEqTheorem c addFcSimp setThmName #[s, v] setLhs setRhs setPf
    match sl.kind with
    | .data (.nested subName) =>
      let subInfo := assocGet! subName emitted
      emitSingleNestedPathsGo c addFcSimp sName sl.name s sBytes mkC toBytesC fv0
        subInfo.paths subInfo.paths.size 0
    | .data (.fixedArr elemCodec elemBytes len) =>
      if len ≤ maxInlineArrayFcElems then
        if let some instInh := assocGet? sl.name instMap then
          emitArrayElemTheorems c emitted addFcSimp sName totalSize true isSmall
            s sBytes mkC toBytesC hOuterLen fieldVals 0 sl elemCodec elemBytes len instInh
    | _ => pure ()
  else
    emitMultiSlotTheoremsGo c emitted instMap addFcSimp slots sName totalSize isSmall
      s sBytes mkC toBytesC hOuterLen fieldVals info slots.size 0
  emitOverlaySubSliceTheorems c addFcSimp spec sName isSingle isSmall
    s sBytes mkC toBytesC hOuterLen fieldVals

/-! ## 7. Top-Level Aggregate Emission (`emitStructRecordBytes` & Command Elaborators) -/

private def synthArraySlotInstancesGo (slots : Array Slot)
    (emitted : List (String × EmittedStructInfo)) :
    Nat → Nat → List (String × Lean.Expr) → MetaM (List (String × Lean.Expr))
  | 0, _, acc => pure acc
  | rem + 1, j, acc => do
    if h : j < slots.size then
      let sl := slots[j]
      let acc' ← match sl.kind with
        | .data (.fixedArr elemCodec _ len) =>
          if len ≤ maxInlineArrayFcElems then
            let elemTy := mkCodecTy emitted elemCodec
            match ← trySynthInstance (mkApp (mkConst ``Inhabited [.one]) elemTy) with
            | .some inst => pure (assocSet sl.name inst acc)
            | _ => pure acc
          else pure acc
        | _ => pure acc
      synthArraySlotInstancesGo slots emitted rem (j + 1) acc'
    else pure acc

/-- Resolve `Inhabited` instances for any small fixed-size array slots (`len ≤ 16`) on `spec`. -/
private def synthArraySlotInstances (spec : StructSpec)
    (emitted : List (String × EmittedStructInfo)) :
    MetaM (List (String × Lean.Expr)) :=
  synthArraySlotInstancesGo spec.slots emitted spec.slots.size 0 []

private def emitNestedSettersGo (sName : Name) (slName : String) (isPub : Bool)
    (sTy s setOuterC subVal : Lean.Expr) (paths : Array SubPathInfo) :
    Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < paths.size then
      let sp := paths[j]
      if sp.hasNamedSetter then
        let spSetName := sName ++ Name.mkSimple ("set_" ++ slName ++ "_" ++ sp.pathName)
        withMetaDeclD `v sp.fieldTy fun v => do
          let updSub := mkApp2 (mkConst sp.setDef) subVal v
          addSafeDef spSetName (← mkForallFVars #[s, v] sTy)
            (← mkLambdaFVars #[s, v] (mkApp2 setOuterC s updSub)) isPub
      emitNestedSettersGo sName slName isPub sTy s setOuterC subVal paths rem (j + 1)

private def emitSlotSettersGo (emitted : List (String × EmittedStructInfo))
    (slots : Array Slot) (sName : Name) (isPub : Bool) (sTy mkC s bV : Lean.Expr)
    (baseProjs projVals : Array Lean.Expr) : Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, idx => do
    if h : idx < slots.size then
      let sl := slots[idx]
      if !sl.isPad then
        let fTy := mkSlotTy emitted sl
        let setName := sName ++ Name.mkSimple ("set_" ++ sl.name)
        let setTy := mkForall `s .default sTy (mkForall `v .default fTy sTy)
        let setVal :=
          mkLambda `s .default sTy (mkLambda `v .default fTy (mkAppN mkC (baseProjs.set! idx bV)))
        addSafeDef setName setTy setVal isPub
        match sl.kind with
        | .data (.nested subName) =>
          let subInfo := assocGet! subName emitted
          emitNestedSettersGo sName sl.name isPub sTy s (mkConst setName)
            (projVals.getD idx default) subInfo.paths subInfo.paths.size 0
        | _ => pure ()
      emitSlotSettersGo emitted slots sName isPub sTy mkC s bV baseProjs projVals rem (idx + 1)

private def emitCodecSimpAttrsGo (sQ simpGrindAttr : String) (thms : Array Name) :
    Nat → Nat → CommandElabM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    if h : j < thms.size then
      let shortNm := q thms[j].getString!
      elabRecordCmd ("attribute [" ++ simpGrindAttr ++ "] " ++ sQ ++ "." ++ shortNm)
      emitCodecSimpAttrsGo sQ simpGrindAttr thms rem (j + 1)

private def hasArraySlotGo (slots : Array Slot) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, j =>
    if h : j < slots.size then
      match slots[j].kind with
      | .data (.fixedArr ..) => true
      | _ => hasArraySlotGo slots rem (j + 1)
    else false

private def formatStructFieldLines (isUnion : Bool) : List Slot → List String
  | [] => []
  | sl :: rest =>
    let ln :=
      match sl.kind with
      | .pad bits => "  " ++ q sl.name ++ " : BitVec " ++ toString bits ++ " := 0"
      | .data (.scalar bits) =>
        if isUnion then "  " ++ q sl.name ++ " : BitVec " ++ toString bits ++ " := 0"
        else "  " ++ q sl.name ++ " : BitVec " ++ toString bits
      | .data codec => "  " ++ q sl.name ++ " : " ++ codec.tySyntax
    ln :: formatStructFieldLines isUnion rest

private def mkFromArgsGo (c : ProofCtx) (emitted : List (String × EmittedStructInfo))
    (slots : Array Slot) (bBs : Lean.Expr) :
    Nat → Nat → Array Lean.Expr → Array Lean.Expr
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    if h : j < slots.size then
      let sl := slots[j]
      let slice := c.mkSlice sl.off sl.bytes bBs
      let arg := match sl.kind with
        | .pad bits => mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
        | .data codec => mkCodecDecode c emitted codec slice
      mkFromArgsGo c emitted slots bBs rem (j + 1) (acc.push arg)
    else acc

@[noinline] private def emitStructMeta (spec : StructSpec)
    (emitted : List (String × EmittedStructInfo)) (instMap : List (String × Lean.Expr))
    (sName : Name) (isPub isSingle isSmall hasArrays : Bool)
    (tree : BTree) : MetaM (Array Name) := do
  let slots := spec.slots
  let totalSize := spec.totalSize
  let attrKind : AttributeKind := if isPub then .global else .local
  let toBytesName := sName ++ `toBytes
  let fromBytesName := sName ++ `fromBytes
  let mkName := sName ++ `mk
  let c ← mkProofCtx
  let sTy := mkConst sName
  let toBytesC := mkConst toBytesName
  let mkC := mkConst mkName
  let fcFnInfos ← mkFcFnInfos hasArrays
  let addFcSimp (nm : Name) : MetaM Unit := addFcBytesTheorem fcFnInfos attrKind nm
  let bBs := mkBVar 0
  let fromArgs := mkFromArgsGo c emitted slots bBs slots.size 0 (Array.mkEmpty slots.size)
  let fromBytesTy := mkForall `bs .default c.listU8Ty sTy
  let fromBytesVal := c.mkLamList (mkAppN mkC fromArgs)
  addSafeDef fromBytesName fromBytesTy fromBytesVal isPub
  let lenThmName := sName ++ `toBytes_length
  withMetaDeclD `s sTy fun s => do
    let fieldVals := mkFieldVals sName s slots
    let projVals := mkSlotProjs sName s slots.size
    let info := buildBTreeInfo c emitted projVals tree
    addSafeDef toBytesName (← mkForallFVars #[s] c.listU8Ty) (← mkLambdaFVars #[s] info.expr)
      isPub
    let atName := sName ++ `At
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
    withMetaDeclD `a bv64Ty fun a => do
      let atBody ← mkAppM ``List.At #[mkApp toBytesC s, a]
      addSafeDef atName (← mkForallFVars #[s, a] mem64Ty) (← mkLambdaFVars #[s, a] atBody)
        isPub (isAbbrev := true)
      setReducibleAttribute atName
    let bS := mkBVar 1
    let bV := mkBVar 0
    let baseProjs := mkSlotProjs sName bS slots.size
    emitSlotSettersGo emitted slots sName isPub sTy mkC s bV baseProjs projVals slots.size 0
    let sBytes := mkApp toBytesC s
    addKernelThm lenThmName #[s] (c.mkEqNat (c.mkLen sBytes) (mkNatLit totalSize)) info.lenPf
    let hOuterLen := mkApp (mkConst lenThmName) s
    emitSlotSliceAndSetTheorems c emitted instMap addFcSimp spec sName isSingle isSmall
      s sBytes mkC toBytesC hOuterLen fieldVals info
  emitBijectionAndRegionTheorems c emitted sName totalSize slots tree
  emitCodecOverlayDecls c emitted spec sName isPub isSmall mkC

/-- Emit `structure S`, `S.sizeof`, `S.At`, `S.toBytes`, `S.fromBytes`, setters, bitfield/union
accessors, and all direct-proof theorems for a single laid-out struct or union `spec`. -/
private def emitStructRecordBytes (spec : StructSpec)
    (emitted : List (String × EmittedStructInfo)) : CommandElabM EmittedStructInfo := do
  let S := spec.name
  let totalSize := spec.totalSize
  let slots := spec.slots
  let sQ := q S
  let tree := buildBTree slots 0 slots.size
  let isSingle := slots.size == 1 && !(slots.getD 0 default).isPad
  let isSmall := slots.size ≤ smallStructMaxSlots
  let hasArrays := hasArraySlotGo slots slots.size 0
  let fieldLines := formatStructFieldLines spec.isUnion slots.toList
  elabRecordCmd ("structure " ++ sQ ++ " where\n" ++ String.intercalate "\n" fieldLines)
  let ns ← getCurrNamespace
  let env ← getEnv
  let pubName := ns ++ Name.mkSimple S
  let sName := if env.contains pubName then pubName else mkPrivateName env pubName
  let isPub := !isPrivateName sName
  let exposePfx := if isPub then "@[expose] " else ""
  let grindSimpAttr := if isPub then "@[simp, grind =] " else "@[local simp, local grind =] "
  let instMap ← if hasArrays then liftTermElabM (synthArraySlotInstances spec emitted) else pure []
  let structInfo ← match buildStructInfo spec sName emitted instMap with
    | .ok i => pure i
    | .error err => failRecCmd ("c0_record_bytes!: " ++ err)
  elabRecordCmd (exposePfx ++ "def " ++ sQ ++ ".sizeof : Nat := " ++ toString totalSize)
  let codecSimpThms ← liftTermElabM <|
    emitStructMeta spec emitted instMap sName isPub isSingle isSmall hasArrays tree
  if isSmall then
    elabRecordCmd ("noncomputable instance : Inhabited " ++ sQ ++ " := ⟨" ++ sQ ++ ".fromBytes []⟩")
  emitBitfieldAndOverlayCmds spec exposePfx grindSimpAttr
  let grindAttr := if isPub then "grind hom" else "local grind hom"
  let grindInjAttr := if isPub then "@[grind inj] " else "@[local grind inj] "
  elabRecordCmd (grindInjAttr ++ "theorem " ++ sQ ++ ".toBytes_injective : Function.Injective " ++
    sQ ++ ".toBytes :=\n  fun _ _ h => " ++ sQ ++ ".toBytes_inj h")
  elabRecordCmd ("attribute [" ++ grindAttr ++ "] " ++ sQ ++ ".toBytes_length")
  if isSingle then
    elabRecordCmd ("attribute [" ++ grindAttr ++ "] " ++ sQ ++ ".toBytes_eq")
  let simpGrindAttr := if isPub then "simp, grind =" else "local simp, local grind ="
  emitCodecSimpAttrsGo sQ simpGrindAttr codecSimpThms codecSimpThms.size 0
  return structInfo

private def findExistingStructName? (S : String) : CommandElabM (Option Name) := do
  let ns ← getCurrNamespace
  let env ← getEnv
  let pubName := ns ++ Name.mkSimple S
  let found? :=
    if env.contains pubName then some pubName
    else
      let privName := mkPrivateName env pubName
      if env.contains privName then some privName
      else none
  match found? with
  | none => return none
  | some existingName =>
    if env.contains (existingName ++ `toBytes) then
      return some existingName
    else
      failRecCmd ("c0_record_bytes!: existing '" ++ S ++ "' has no 'toBytes' helper (cannot reuse)")

private structure ReqTopoState where
  specs : List (String × StructSpec)
  topo : Array String
  visiting : List String
  visited : List String

private def listEraseStr (k : String) : List String → List String
  | [] => []
  | x :: rest => if x == k then listEraseStr k rest else x :: listEraseStr k rest

private def visitReqDeps (visitOne : String → ReqTopoState → CommandElabM ReqTopoState)
    (deps : Array String) : Nat → Nat → ReqTopoState → CommandElabM ReqTopoState
  | 0, _, st => pure st
  | rem + 1, j, st => do
    if h : j < deps.size then
      let st' ← visitOne deps[j] st
      visitReqDeps visitOne deps rem (j + 1) st'
    else pure st

private def visitReqGo (env : LayoutEnv) (tbl : RawStructTable) :
    Nat → String → ReqTopoState → CommandElabM ReqTopoState
  | 0, S, _ => failRecCmd ("c0_record_bytes!: struct dependency depth exceeded at '" ++ S ++ "'")
  | fuel + 1, S, st => do
    if strMem S st.visited then return st
    if strMem S st.visiting then
      failRecCmd ("c0_record_bytes!: cyclic struct dependency involving '" ++ S ++ "'")
    let spec ← match buildStructSpec? env tbl S with
      | .ok sp => pure sp
      | .error err => failRecCmd ("c0_record_bytes!: struct '" ++ S ++ "': " ++ err)
    let st1 : ReqTopoState := { st with visiting := S :: st.visiting }
    let st2 ← visitReqDeps (visitReqGo env tbl fuel) spec.deps spec.deps.size 0 st1
    return {
      specs := assocSet S spec st2.specs
      topo := st2.topo.push S
      visiting := listEraseStr S st2.visiting
      visited := S :: st2.visited
    }

private def visitReqList (env : LayoutEnv) (tbl : RawStructTable) :
    List String → ReqTopoState → CommandElabM ReqTopoState
  | [], st => pure st
  | S :: rest, st => do
    let st' ← visitReqGo env tbl 256 S st
    visitReqList env tbl rest st'

private def emitReqTopoGo (reqSet : List String) (specs : List (String × StructSpec))
    (topo : Array String) :
    Nat → Nat → List (String × EmittedStructInfo) →
    CommandElabM (List (String × EmittedStructInfo))
  | 0, _, emitted => pure emitted
  | rem + 1, j, emitted => do
    if h : j < topo.size then
      let S := topo[j]
      let spec := assocGet! S specs
      if !strMem S reqSet then
        match ← findExistingStructName? S with
        | some existingName =>
          let instMap ← liftTermElabM (synthArraySlotInstances spec emitted)
          let info ← match buildStructInfo spec existingName emitted instMap with
            | .ok i => pure i
            | .error err => failRecCmd ("c0_record_bytes!: " ++ err)
          emitReqTopoGo reqSet specs topo rem (j + 1) (assocSet S info emitted)
        | none =>
          let info ← emitStructRecordBytes spec emitted
          emitReqTopoGo reqSet specs topo rem (j + 1) (assocSet S info emitted)
      else
        let info ← emitStructRecordBytes spec emitted
        emitReqTopoGo reqSet specs topo rem (j + 1) (assocSet S info emitted)
    else pure emitted

private structure AllTopoState where
  specs : List (String × Option StructSpec)
  topo : Array String
  visiting : List String

private def tryVisitDeps (visitOne : String → AllTopoState → Bool × AllTopoState)
    (deps : Array String) : Nat → Nat → Bool → AllTopoState → Bool × AllTopoState
  | 0, _, ok, st => (ok, st)
  | rem + 1, j, ok, st =>
    if h : j < deps.size then
      let (depOk, st') := visitOne deps[j] st
      tryVisitDeps visitOne deps rem (j + 1) (ok && depOk) st'
    else (ok, st)

private def tryVisitGo (env : LayoutEnv) (tbl : RawStructTable) :
    Nat → String → AllTopoState → Bool × AllTopoState
  | 0, _, st => (false, st)
  | fuel + 1, S, st =>
    match assocGet? S st.specs with
    | some res => (res.isSome, st)
    | none =>
      if strMem S st.visiting then (false, st)
      else
        match buildStructSpec? env tbl S with
        | .error _ => (false, { st with specs := assocSet S none st.specs })
        | .ok spec =>
          let st1 : AllTopoState := { st with visiting := S :: st.visiting }
          let (ok, st2) := tryVisitDeps (tryVisitGo env tbl fuel) spec.deps spec.deps.size 0
            true st1
          let vg := listEraseStr S st2.visiting
          if ok then
            (true, { specs := assocSet S (some spec) st2.specs, topo := st2.topo.push S,
                     visiting := vg })
          else
            (false, { st2 with specs := assocSet S none st2.specs, visiting := vg })

private def tryVisitOrderGo (env : LayoutEnv) (tbl : RawStructTable) (order : Array String) :
    Nat → Nat → AllTopoState → AllTopoState
  | 0, _, st => st
  | rem + 1, j, st =>
    if h : j < order.size then
      let (_, st') := tryVisitGo env tbl 256 order[j] st
      tryVisitOrderGo env tbl order rem (j + 1) st'
    else st

private def emitAllTopoGo (specs : List (String × Option StructSpec)) (topo : Array String) :
    Nat → Nat → List (String × EmittedStructInfo) →
    CommandElabM (List (String × EmittedStructInfo))
  | 0, _, emitted => pure emitted
  | rem + 1, j, emitted => do
    if h : j < topo.size then
      let S := topo[j]
      match assocGet? S specs with
      | some (some spec) =>
        let info ← emitStructRecordBytes spec emitted
        emitAllTopoGo specs topo rem (j + 1) (assocSet S info emitted)
      | _ => emitAllTopoGo specs topo rem (j + 1) emitted
    else pure emitted

private def resolveReqName (tbl : RawStructTable) (S : String) : String :=
  match tbl.typedefToCanon.get? S with
  | some c => c
  | none =>
    match tbl.tagToCanon.get? S with
    | some c => c
    | none =>
      match tbl.unionTagToCanon.get? S with
      | some c => c
      | none => S

private def mapResolveReq (tbl : RawStructTable) : List String → List String
  | [] => []
  | S :: rest => resolveReqName tbl S :: mapResolveReq tbl rest

/-- Elaborate record-to-bytes structures and theorems from C0 source `src`. -/
public def elabC0RecordBytes (filter? : Option (List String)) (src : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => failRecCmd err
  let env ← match buildLayoutEnv tu with
    | .ok e => pure e
    | .error err => failRecCmd err
  let tbl ← match collectRawStructs tu env with
    | .ok t => pure t
    | .error err => failRecCmd ("c0_record_bytes!: " ++ err)
  match filter? with
  | some reqNames =>
    if reqNames.isEmpty then
      failRecCmd "c0_record_bytes!: empty struct filter"
    let canonReqs := mapResolveReq tbl reqNames
    let st ← visitReqList env tbl canonReqs
      { specs := [], topo := #[], visiting := [], visited := [] }
    discard <| emitReqTopoGo canonReqs st.specs st.topo st.topo.size 0 []
  | none =>
    if tbl.order.isEmpty then
      failRecCmd "c0_record_bytes!: no struct definitions found"
    let st := tryVisitOrderGo env tbl tbl.order tbl.order.size 0
      { specs := [], topo := #[], visiting := [] }
    if st.topo.isEmpty then
      failRecCmd "c0_record_bytes!: no supported struct definitions found"
    discard <| emitAllTopoGo st.specs st.topo st.topo.size 0 []

/-- Elaborate both `c0_record_bytes!` and `c0_decl!` from a single combined C0 source string. -/
public def elabC0DeclAndRecordBytes (modPrefix? : Option Name) (filter? : Option (List String))
    (src : String) (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true) : CommandElabM Unit := do
  elabC0RecordBytes filter? src
  elabC0Module modPrefix? src exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch

/-- Elaborate `c0_record_bytes!` directly from a registered `c0_header!` header name. -/
public def elabC0HeaderRecordBytes (filter? : Option (List String)) (hdrName : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  match hdrMap.get? hdrName with
  | none => failRecCmd ("c0_header_record_bytes!: unknown C0 header '" ++ hdrName ++ "'")
  | some hdrSrc => elabC0RecordBytes filter? hdrSrc

private def collectIdentStrs (elems : Array (TSyntax `ident)) :
    Nat → Nat → List String → List String
  | 0, _, acc => acc.reverse
  | rem + 1, j, acc =>
    if h : j < elems.size then
      collectIdentStrs elems rem (j + 1) (elems[j].getId.toString :: acc)
    else acc.reverse

private def parseRecordFilterOpt (opt : Syntax) : Option (List String) :=
  if opt.getNumArgs == 0 then none
  else
    let xs : Syntax.TSepArray `ident "," := ⟨(opt.getArg 1).getArgs⟩
    let elems := xs.getElems
    some (collectIdentStrs elems elems.size 0 [])

@[command_elab c0RecordBytesCmd] public def elabC0RecordBytesCmd : CommandElab := fun stx => do
  unless stx.isOfKind ``c0RecordBytesCmd do throw (.internal unsupportedSyntaxExceptionId)
  let filter? := parseRecordFilterOpt (stx.getArg 1)
  let src : TSyntax `str := ⟨stx.getArg 2⟩
  elabC0RecordBytes filter? src.getString

@[command_elab c0DeclAndRecordBytesCmd] public def elabC0DeclAndRecordBytesCmd : CommandElab :=
  fun stx => do
    unless stx.isOfKind ``c0DeclAndRecordBytesCmd do throw (.internal unsupportedSyntaxExceptionId)
    let optsOpt := stx.getArg 1
    let opts? : Option (TSyntax ``c0DeclOpts) :=
      if optsOpt.getNumArgs == 1 then some ⟨optsOpt.getArg 0⟩ else none
    let pfxOpt := stx.getArg 2
    let pfx? : Option Name := if pfxOpt.getNumArgs == 1 then some (pfxOpt.getArg 0).getId else none
    let filter? := parseRecordFilterOpt (stx.getArg 3)
    let src : TSyntax `str := ⟨stx.getArg 4⟩
    let cfg ← parseC0DeclOpts opts?
    elabC0DeclAndRecordBytes pfx? filter? src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)

@[command_elab c0HeaderRecordBytesCmd] public def elabC0HeaderRecordBytesCmd : CommandElab :=
  fun stx => do
    unless stx.isOfKind ``c0HeaderRecordBytesCmd do throw (.internal unsupportedSyntaxExceptionId)
    let filter? := parseRecordFilterOpt (stx.getArg 1)
    let hdr : TSyntax `str := ⟨stx.getArg 2⟩
    elabC0HeaderRecordBytes filter? hdr.getString

end

end LeanQbe.T.Frontend.C0
