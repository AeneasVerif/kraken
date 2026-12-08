/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.LayoutElab
public import LeanQbe.T.Frontend.C0.RecordBytesSpecElab
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public meta import LeanQbe.T.Frontend.C0.Parser
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.LayoutElab
public meta import LeanQbe.T.Frontend.C0.RecordBytesSpecElab
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public meta import Lean.Elab.Command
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

public section

namespace LeanQbe.T.Frontend.C0

open Lean Elab Command Meta

private meta def q (s : String) : String := s!"«{s}»"

/-- Threshold on fixed-array length up to which per-index `@[fc_bytes]` element slice/replace
theorems (`slice_<f>_<i>` / `set_<f>_<i>_toBytes`) are emitted automatically. -/
private meta def maxInlineArrayFcElems : Nat := 16

/-- Threshold on slot count at or below which `@[fc_bytes] S.set_<path>_toBytes` rewrites directly
to native `{ s with ... }` (`S.mk ...`) instead of the compact 2-arg `S.set_<path>` setter. -/
private meta def smallStructMaxSlots : Nat := 8

private meta def ElemCodec.tySyntax : ElemCodec → String
  | .scalar bits => s!"BitVec {bits}"
  | .nested subName => q subName
  | .fixedArr elem _ len => s!"LeanQbe.T.FC.C0Arr ({elem.tySyntax}) {len}"

private meta def elabRecordCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_record_bytes!>" with
  | .ok stx => elabCommand stx
  | .error err => throwError "c0_record_bytes!: generated code does not parse: {err}\n{src}"

/-- Pre-cached `Lean.Expr` constants and instances for fast `O(1)` proof-term construction. -/
private meta structure ProofCtx where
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

private meta def mkLT (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LT.lt [.zero]) c.natTy c.instLTNat a b

private meta def mkTake (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listTakeC n l

private meta def mkDrop (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listDropC n l

private meta def mkLen (c : ProofCtx) (l : Lean.Expr) : Lean.Expr :=
  mkApp c.listLenC l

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

private meta def mkNatLtProof (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  let prop := c.mkLT a b
  let dec := mkApp2 (mkConst ``Nat.decLt) a b
  let eqRefl := mkApp2 (mkConst ``Eq.refl [.one]) c.boolTy (mkConst ``Bool.true)
  mkApp3 (mkConst ``of_decide_eq_true) prop dec eqRefl

private meta def mkLeRightRw (c : ProofCtx) (lhs rhs rhs' hEq hLe : Lean.Expr) : Lean.Expr :=
  let p := mkLambda `n .default c.natTy (c.mkLE lhs (mkBVar 0))
  let hPropEq := mkApp6 (mkConst ``congrArg [.one, .one])
    c.natTy (mkSort .zero) rhs rhs' p hEq
  mkApp4 (mkConst ``Eq.mpr [.zero]) (c.mkLE lhs rhs) (c.mkLE lhs rhs') hPropEq hLe

private meta def mkLeLeftRw (c : ProofCtx) (lhs lhs' rhs hEq hLe : Lean.Expr) : Lean.Expr :=
  let p := mkLambda `n .default c.natTy (c.mkLE (mkBVar 0) rhs)
  let hPropEq := mkApp6 (mkConst ``congrArg [.one, .one])
    c.natTy (mkSort .zero) lhs lhs' p hEq
  mkApp4 (mkConst ``Eq.mpr [.zero]) (c.mkLE lhs rhs) (c.mkLE lhs' rhs) hPropEq hLe

end ProofCtx

/-- One accessible `@[fc_bytes]` field, array-element, or sub-slice path of emitted struct `S`. -/
private meta structure SubPathInfo where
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
private meta structure EmittedStructInfo where
  sName : Name
  totalSize : Nat
  isSingleUnpadded : Bool
  paths : Array SubPathInfo
  deriving Inhabited

/-! ## 1. Recursive `ElemCodec` Term & Proof Builders -/

private meta def mkCodecTy (emitted : Std.HashMap String EmittedStructInfo) :
    ElemCodec → Lean.Expr
  | .scalar bits => mkApp (mkConst ``BitVec) (mkNatLit bits)
  | .nested subName => mkConst (emitted.get! subName).sName
  | .fixedArr elem _ len =>
    mkApp2 (mkConst ``LeanQbe.T.FC.C0Arr) (mkCodecTy emitted elem) (mkNatLit len)

private meta partial def mkCodecToBytesFn (_c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) : ElemCodec → Lean.Expr
  | .scalar bits =>
    mkApp2 (mkConst ``LeanQbe.T.FC.c0ScalarToBytes) (mkNatLit (bits / 8)) (mkNatLit bits)
  | .nested subName =>
    mkConst ((emitted.get! subName).sName ++ `toBytes)
  | .fixedArr elem _ len =>
    let elemTy := mkCodecTy emitted elem
    let elemFn := mkCodecToBytesFn _c emitted elem
    mkApp3 (mkConst ``LeanQbe.T.FC.c0ArrToBytes) elemTy (mkNatLit len) elemFn

private meta def mkCodecValBytes (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (codec : ElemCodec) (v : Lean.Expr) :
    Lean.Expr :=
  match codec with
  | .scalar bits =>
    mkApp2 c.intToBytesC (mkNatLit (bits / 8)) (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .nested subName =>
    mkApp (mkConst ((emitted.get! subName).sName ++ `toBytes)) v
  | .fixedArr elem _ len =>
    let elemTy := mkCodecTy emitted elem
    let elemFn := mkCodecToBytesFn c emitted elem
    mkApp4 (mkConst ``LeanQbe.T.FC.c0ArrToBytes) elemTy (mkNatLit len) elemFn v

private meta partial def mkCodecLenPf (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (codec : ElemCodec) (v : Lean.Expr) :
    Lean.Expr :=
  match codec with
  | .scalar bits =>
    mkApp2 (mkConst ``Int.toBytes_length) (mkNatLit (bits / 8))
      (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .nested subName =>
    mkApp (mkConst ((emitted.get! subName).sName ++ `toBytes_length)) v
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemFn := mkCodecToBytesFn c emitted elem
    let hElem := mkLambda `x .default elemTy (mkCodecLenPf c emitted elem (mkBVar 0))
    mkAppN (mkConst ``LeanQbe.T.FC.c0ArrToBytes_length)
      #[elemTy, mkNatLit elemBytes, mkNatLit len, elemFn, hElem, v]

private meta partial def mkCodecFromBytesFn (_c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) : ElemCodec → Lean.Expr
  | .scalar bits =>
    mkApp (mkConst ``LeanQbe.T.FC.c0ScalarFromBytes) (mkNatLit bits)
  | .nested subName =>
    mkConst ((emitted.get! subName).sName ++ `fromBytes)
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemFrom := mkCodecFromBytesFn _c emitted elem
    mkApp4 (mkConst ``LeanQbe.T.FC.c0ArrFromBytes)
      elemTy elemFrom (mkNatLit elemBytes) (mkNatLit len)

private meta def mkCodecDecode (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (codec : ElemCodec) (slice : Lean.Expr) :
    Lean.Expr :=
  match codec with
  | .scalar bits => mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
  | .nested subName => mkApp (mkConst ((emitted.get! subName).sName ++ `fromBytes)) slice
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemFrom := mkCodecFromBytesFn c emitted elem
    mkAppN (mkConst ``LeanQbe.T.FC.c0ArrFromBytes)
      #[elemTy, elemFrom, mkNatLit elemBytes, mkNatLit len, slice]

private meta partial def mkCodecFromToPf (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (codec : ElemCodec) (v : Lean.Expr) :
    Lean.Expr :=
  match codec with
  | .scalar bits =>
    mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
      (mkNatLit bits) (mkNatLit (bits / 8)) (c.mkNatRefl (mkNatLit bits)) v
  | .nested subName =>
    mkApp (mkConst ((emitted.get! subName).sName ++ `fromBytes_toBytes)) v
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemTo := mkCodecToBytesFn c emitted elem
    let elemFrom := mkCodecFromBytesFn c emitted elem
    let hLen := mkLambda `x .default elemTy (mkCodecLenPf c emitted elem (mkBVar 0))
    let hFromTo := mkLambda `x .default elemTy (mkCodecFromToPf c emitted elem (mkBVar 0))
    mkAppN (mkConst ``LeanQbe.T.FC.c0ArrFromBytes_toBytes)
      #[elemTy, mkNatLit elemBytes, mkNatLit len, elemTo, elemFrom, hLen, hFromTo, v]

private meta partial def mkCodecToFromPf (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (codec : ElemCodec)
    (slice hSliceLen : Lean.Expr) : Lean.Expr :=
  match codec with
  | .scalar bits =>
    mkApp3 (mkConst ``LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq)
      (mkNatLit (bits / 8)) slice hSliceLen
  | .nested subName =>
    mkApp2 (mkConst ((emitted.get! subName).sName ++ `toBytes_fromBytes)) slice hSliceLen
  | .fixedArr elem elemBytes len =>
    let elemTy := mkCodecTy emitted elem
    let elemTo := mkCodecToBytesFn c emitted elem
    let elemFrom := mkCodecFromBytesFn c emitted elem
    let hLen := mkLambda `x .default elemTy (mkCodecLenPf c emitted elem (mkBVar 0))
    let eqLenTy := c.mkEqNat (c.mkLen (mkBVar 0)) (mkNatLit elemBytes)
    let hToFrom := mkLambda `bs .default c.listU8Ty
      (mkLambda `hbs .default eqLenTy (mkCodecToFromPf c emitted elem (mkBVar 1) (mkBVar 0)))
    mkAppN (mkConst ``LeanQbe.T.FC.c0ArrToBytes_fromBytes)
      #[elemTy, mkNatLit elemBytes, mkNatLit len, elemTo, elemFrom, hLen, hToFrom, slice, hSliceLen]

private meta def mkSlotTy (emitted : Std.HashMap String EmittedStructInfo) (slot : Slot) :
    Lean.Expr :=
  match slot.kind with
  | .pad bits => mkApp (mkConst ``BitVec) (mkNatLit bits)
  | .data codec => mkCodecTy emitted codec

private meta def mkSlotValBytes (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (slot : Slot) (v : Lean.Expr) : Lean.Expr :=
  match slot.kind with
  | .pad bits =>
    mkApp2 c.intToBytesC (mkNatLit slot.bytes) (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .data codec => mkCodecValBytes c emitted codec v

private meta def mkSlotLenPf (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (slot : Slot) (v : Lean.Expr) : Lean.Expr :=
  match slot.kind with
  | .pad bits =>
    mkApp2 (mkConst ``Int.toBytes_length) (mkNatLit slot.bytes)
      (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .data codec => mkCodecLenPf c emitted codec v

/-! ## 2. Balanced `BTree` Slice, Replace, and Round-Trip Proof Builders -/

private meta inductive BTreeInfo where
  | leaf (idx : Nat) (slot : Slot) (expr lenPf : Lean.Expr)
  | node (left right : BTreeInfo) (startOff leftBytes totalBytes : Nat) (expr lenPf : Lean.Expr)

private meta def BTreeInfo.expr : BTreeInfo → Lean.Expr
  | .leaf _ _ e _ => e
  | .node _ _ _ _ _ e _ => e

private meta def BTreeInfo.lenPf : BTreeInfo → Lean.Expr
  | .leaf _ _ _ p => p
  | .node _ _ _ _ _ _ p => p

private meta def buildBTreeInfo (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (fieldVals : Array Lean.Expr) : BTree → BTreeInfo
  | .leaf idx slot =>
    let v := fieldVals[idx]!
    .leaf idx slot (mkSlotValBytes c emitted slot v) (mkSlotLenPf c emitted slot v)
  | .node l r startOff leftBytes totalBytes =>
    let li := buildBTreeInfo c emitted fieldVals l
    let ri := buildBTreeInfo c emitted fieldVals r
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

private meta def mkToFromProof (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (bs hLen : Lean.Expr) (totalSize : Nat) : BTree → Lean.Expr × Lean.Expr
  | .leaf _ slot =>
    let offE := mkNatLit slot.off
    let wE := mkNatLit slot.bytes
    let dropBs := c.mkDrop offE bs
    let slice := c.mkTake wE dropBs
    let hDrop := mkApp3 (mkConst ``List.length_drop [.zero]) c.u8Ty offE bs
    let fSub := mkLambda `n .default c.natTy (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hDropEq := c.mkTrans .one c.natTy (c.mkLen dropBs)
      (c.mkSub (c.mkLen bs) offE) (c.mkSub (mkNatLit totalSize) offE) hDrop hSub
    let hLe := c.mkLeRightRw wE (c.mkLen dropBs) (c.mkSub (mkNatLit totalSize) offE) hDropEq
      (c.mkNatLeProof wE (c.mkSub (mkNatLit totalSize) offE))
    let hSliceLen := mkApp4 (mkConst ``List.length_take_of_le [.zero]) wE c.u8Ty dropBs hLe
    match slot.kind with
    | .pad bits =>
      let decoded := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
      let subE := mkApp2 c.intToBytesC wE (mkApp2 c.bvToIntC (mkNatLit bits) decoded)
      let pf := mkApp3 (mkConst ``LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq) wE slice hSliceLen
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

/-! ## 3. Shared `O(1)` Sub-Slice / Sub-Replace Proof Combinators & `@[fc_bytes]` Registration -/

/-- Compose outer slice `hOuter` (`outerOff, outerW`) with inner slice `hSub` (`subOff, subW`). -/
private meta def mkComposedSubSlicePf (c : ProofCtx) (sBytes innerE spSliceRhs : Lean.Expr)
    (outerOff outerW subOff subW : Nat) (hOuter hSub : Lean.Expr) : Lean.Expr × Lean.Expr :=
  let absOff := outerOff + subOff
  let outerOffE := mkNatLit outerOff
  let outerWE := mkNatLit outerW
  let subOffE := mkNatLit subOff
  let subWE := mkNatLit subW
  let isZero := outerOff == 0
  let subIsZero := subOff == 0
  let spSliceLhs :=
    if absOff == 0 then c.mkTake subWE sBytes
    else c.mkTake subWE (c.mkDrop (mkNatLit absOff) sBytes)
  let hNest :=
    if isZero && subIsZero then
      mkApp7 (mkConst ``LeanQbe.T.FC.nested_prefix_from_prefix [.zero])
        c.u8Ty sBytes innerE outerWE subWE hOuter (c.mkNatLeProof subWE outerWE)
    else if isZero then
      mkApp8 (mkConst ``LeanQbe.T.FC.nested_slice_from_prefix [.zero])
        c.u8Ty sBytes innerE outerWE subOffE subWE hOuter
        (c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE)
    else if subIsZero then
      mkApp8 (mkConst ``LeanQbe.T.FC.nested_slice_from_slice_zero [.zero])
        c.u8Ty sBytes innerE outerOffE outerWE subWE hOuter
        (c.mkNatLeProof subWE outerWE)
    else
      mkApp9 (mkConst ``LeanQbe.T.FC.nested_slice_from_slice [.zero])
        c.u8Ty sBytes innerE outerOffE outerWE subOffE subWE hOuter
        (c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE)
  let midSlice :=
    if subIsZero then c.mkTake subWE innerE
    else c.mkTake subWE (c.mkDrop subOffE innerE)
  (spSliceLhs, c.mkTrans .one c.listU8Ty spSliceLhs midSlice spSliceRhs hNest hSub)

/-- Compose outer replace `hSetOuter` with inner replace `hInner` (`subOff, subW`). -/
private meta def mkComposedSubReplacePf (c : ProofCtx)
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
  let spSetLhs :=
    if absOff == 0 then c.mkAppend vBytes (c.mkDrop subWE sBytes)
    else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit absOff) sBytes) vBytes)
      (c.mkDrop (mkNatLit (absOff + subW)) sBytes)
  let spSetPf :=
    if isSubWhole then
      if isZero then
        mkApp8 (mkConst ``LeanQbe.T.FC.nested_whole_prefix_replace [.zero])
          c.u8Ty sBytes inner' vBytes l' outerWE hInner hSetOuter
      else
        mkApp9 (mkConst ``LeanQbe.T.FC.nested_whole_slice_replace [.zero])
          c.u8Ty sBytes inner' vBytes l' outerOffE outerWE hInner hSetOuter
    else if isZero && subIsZero then
      mkAppN (mkConst ``LeanQbe.T.FC.nested_prefix_replace_from_prefix [.zero])
        #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerWE, subWE,
          hOuter, hInner, hSetOuter, c.mkNatLeProof subWE outerWE, hInnerLen]
    else if isZero then
      mkAppN (mkConst ``LeanQbe.T.FC.nested_replace_from_prefix [.zero])
        #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerWE, subOffE, subWE,
          hOuter, hInner, hSetOuter,
          c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE, hInnerLen]
    else
      let sumOuter := c.mkAdd outerOffE outerWE
      let hFit := c.mkLeRightRw sumOuter (c.mkLen sBytes) (mkNatLit totalSize)
        hOuterLen (c.mkNatLeProof sumOuter (mkNatLit totalSize))
      if subIsZero then
        mkAppN (mkConst ``LeanQbe.T.FC.nested_replace_from_slice_zero [.zero])
          #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerOffE, outerWE, subWE,
            hOuter, hInner, hSetOuter, c.mkNatLeProof subWE outerWE, hInnerLen, hFit]
      else
        mkAppN (mkConst ``LeanQbe.T.FC.nested_replace_from_slice [.zero])
          #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerOffE, outerWE,
            subOffE, subWE, hOuter, hInner, hSetOuter,
            c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE, hInnerLen, hFit]
  (spSetLhs, spSetPf)

private meta def mkFcFnInfos (hasArrays : Bool) : MetaM (AssocList Name Sym.ProofInstInfo) := do
  let mut fcFnInfos : AssocList Name Sym.ProofInstInfo := {}
  let baseFns := #[``HAppend.hAppend, ``OfNat.ofNat, ``List.take, ``List.drop,
    ``Int.toBytes, ``BitVec.toInt]
  let fns := if hasArrays then
      baseFns ++ #[``LeanQbe.T.FC.c0ArrToBytes, ``LeanQbe.T.FC.c0ScalarToBytes]
    else baseFns
  for fnNm in fns do
    if let some info ← Sym.mkProofInstInfo? fnNm then
      fcFnInfos := fcFnInfos.insertNew fnNm info
  return fcFnInfos

private meta def addFcBytesTheorem (fcFnInfos : AssocList Name Sym.ProofInstInfo)
    (attrKind : AttributeKind) (nm : Name) : MetaM Unit := do
  let info ← getConstInfo nm
  let rec peel (ty : Lean.Expr) (vars : Array Lean.Expr) : Array Lean.Expr × Lean.Expr :=
    match ty with
    | .forallE _ d b _ => peel b (vars.push d)
    | _ => (vars, ty)
  let (varTypes, body) := peel info.type #[]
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

/-- Build `EmittedStructInfo` metadata for `spec` with resolved Lean name `sName`, including
direct slots, nested struct/union sub-paths, small fixed-array element sub-paths (`len ≤ 16`),
and union sub-width `@[fc_bytes]` slices. -/
private meta def buildStructInfo (spec : StructSpec) (sName : Name)
    (emitted : Std.HashMap String EmittedStructInfo)
    (instMap : Std.HashMap String Lean.Expr) : Except String EmittedStructInfo := do
  let isSingle := spec.slots.size == 1 && !spec.slots[0]!.isPad
  let isSmall := spec.slots.size ≤ smallStructMaxSlots
  let mkC := mkConst (sName ++ `mk)
  let mut paths : Array SubPathInfo := #[]
  let mut seen : Std.HashSet String := {}
  for idx in [:spec.slots.size] do
    let sl := spec.slots[idx]!
    if sl.isPad then continue
    if seen.contains sl.name then
      throw s!"duplicate field/path name '{sl.name}' in struct '{spec.name}'"
    seen := seen.insert sl.name
    let fieldProjName := sName ++ Name.mkSimple sl.name
    let mkDirectProj := fun s => mkApp (mkConst fieldProjName) s
    let directSetDef := sName ++ Name.mkSimple ("set_" ++ sl.name)
    let mkDirectSet : Lean.Expr → Lean.Expr → Lean.Expr :=
      if isSmall then
        fun s v =>
          let fVals := spec.slots.map fun sl' =>
            mkApp (mkConst (sName ++ Name.mkSimple sl'.name)) s
          mkAppN mkC (fVals.set! idx v)
      else
        fun s v => mkApp2 (mkConst directSetDef) s v
    let mkDirectBytes := fun c v => mkSlotValBytes c emitted sl v
    paths := paths.push {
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
    if let .data (.nested subName) := sl.kind then
      let subInfo := emitted.get! subName
      for sp in subInfo.paths do
        let fullName := sl.name ++ "_" ++ sp.pathName
        if seen.contains fullName then continue
        seen := seen.insert fullName
        let fullSetDef := sName ++ Name.mkSimple ("set_" ++ fullName)
        let mkNestedSet : Lean.Expr → Lean.Expr → Lean.Expr :=
          if isSmall || !sp.hasNamedSetter then
            fun s v => mkDirectSet s (sp.mkSetExpr (mkDirectProj s) v)
          else
            fun s v => mkApp2 (mkConst fullSetDef) s v
        paths := paths.push {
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
    if let .data (.fixedArr elemCodec elemBytes len) := sl.kind then
      if len ≤ maxInlineArrayFcElems then
        if let some instInh := instMap.get? sl.name then
          let elemTy := mkCodecTy emitted elemCodec
          for k in [:len] do
            let fullName := s!"{sl.name}_{k}"
            if seen.contains fullName then continue
            seen := seen.insert fullName
            let kE := mkNatLit k
            paths := paths.push {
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
  -- Union sub-width `@[fc_bytes]` slices (for outer nested composition when `S` is a union).
  for ss in spec.overlaySubSlices do
    let fullName := s!"_ov_{ss.slotName}_{ss.relByteOff}_{ss.widthBytes}"
    if seen.contains fullName then continue
    seen := seen.insert fullName
    let SomeIdx? := spec.slots.findIdx? (·.name == ss.slotName)
    let some slotIdx := SomeIdx? | continue
    let fieldProjName := sName ++ Name.mkSimple ss.slotName
    let mkDirectProj := fun s => mkApp (mkConst fieldProjName) s
    let directSetDef := sName ++ Name.mkSimple ("set_" ++ ss.slotName)
    let mkDirectSet : Lean.Expr → Lean.Expr → Lean.Expr :=
      if isSmall then
        fun s v =>
          let fVals := spec.slots.map fun sl' =>
            mkApp (mkConst (sName ++ Name.mkSimple sl'.name)) s
          mkAppN mkC (fVals.set! slotIdx v)
      else
        fun s v => mkApp2 (mkConst directSetDef) s v
    let wBits := 8 * ss.widthBytes
    paths := paths.push {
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
        mkApp4 (mkConst ``LeanQbe.T.FC.c0OverlayGetBv)
          (mkNatLit ss.slotBytes) (mkNatLit ss.relByteOff) (mkNatLit ss.widthBytes) (mkDirectProj s)
      mkSetExpr := fun s v =>
        mkDirectSet s (mkApp5 (mkConst ``LeanQbe.T.FC.c0OverlaySetBv)
          (mkNatLit ss.slotBytes) (mkNatLit ss.relByteOff) (mkNatLit ss.widthBytes)
          (mkDirectProj s) v)
      mkValBytes := fun c v =>
        mkApp2 c.intToBytesC (mkNatLit ss.widthBytes) (mkApp2 c.bvToIntC (mkNatLit wBits) v)
    }
  return { sName, totalSize := spec.totalSize, isSingleUnpadded := isSingle, paths }

/-! ## 5. Modular Theorem Emitters (Arrays, Bitfields, Union Overlays, Bijections) -/

/-- Emit per-element `@[fc_bytes]` `slice_<arr>_<k>` and `set_<arr>_<k>_toBytes` theorems for
fixed-size arrays with `len ≤ maxInlineArrayFcElems`. -/
private meta def emitArrayElemTheorems (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo)
    (addFcSimp : Name → TermElabM Unit)
    (sName : Name) (totalSize : Nat) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr) (fieldVals : Array Lean.Expr)
    (idx : Nat) (sl : Slot) (elemCodec : ElemCodec) (elemBytes len : Nat)
    (instInh : Lean.Expr) : TermElabM Unit := do
  let elemTy := mkCodecTy emitted elemCodec
  let elemTo := mkCodecToBytesFn c emitted elemCodec
  let hElemLen := mkLambda `x .default elemTy (mkCodecLenPf c emitted elemCodec (mkBVar 0))
  let arrVal := fieldVals[idx]!
  let innerE := mkCodecValBytes c emitted (.fixedArr elemCodec elemBytes len) arrVal
  let hOuter := mkApp (mkConst (sName ++ Name.mkSimple ("slice_" ++ sl.name))) s
  let hInnerLen := mkCodecLenPf c emitted (.fixedArr elemCodec elemBytes len) arrVal
  let setOuterThmC := mkConst (sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes"))
  let setOuterDefC := mkConst (sName ++ Name.mkSimple ("set_" ++ sl.name))
  let lenE := mkNatLit len
  let elemBytesE := mkNatLit elemBytes
  let hPos := c.mkNatLtProof (mkNatLit 0) lenE
  for k in [:len] do
    let fullName := s!"{sl.name}_{k}"
    let kE := mkNatLit k
    let subOff := elemBytes * k
    let absOff := sl.off + subOff
    let getElemE := mkAppN (mkConst ``LeanQbe.T.FC.C0Arr.get)
      #[elemTy, lenE, instInh, arrVal, kE]
    let elemValBytes := mkCodecValBytes c emitted elemCodec getElemE
    -- 1. `slice_<arr>_<k>`
    let rawSubSlice :=
      if k == 0 then
        mkAppN (mkConst ``LeanQbe.T.FC.c0Arr_slice_elem_zero)
          #[elemTy, instInh, elemBytesE, lenE, elemTo, hElemLen, arrVal, hPos]
      else
        let hk := c.mkNatLtProof kE lenE
        mkAppN (mkConst ``LeanQbe.T.FC.c0Arr_slice_elem)
          #[elemTy, instInh, elemBytesE, lenE, elemTo, hElemLen, arrVal, kE, hk]
    let subMidTy :=
      if subOff == 0 then c.mkEqList (c.mkTake elemBytesE innerE) elemValBytes
      else c.mkEqList (c.mkTake elemBytesE (c.mkDrop (mkNatLit subOff) innerE)) elemValBytes
    let hSub ← mkExpectedTypeHint rawSubSlice subMidTy
    let (spSliceLhs, spSlicePf) ←
      if isSingle then
        let lhs :=
          if absOff == 0 then c.mkTake elemBytesE sBytes
          else c.mkTake elemBytesE (c.mkDrop (mkNatLit absOff) sBytes)
        pure (lhs, ← mkExpectedTypeHint hSub (c.mkEqList lhs elemValBytes))
      else
        pure (mkComposedSubSlicePf c sBytes innerE elemValBytes
          sl.off sl.bytes subOff elemBytes hOuter hSub)
    let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
    let spSliceTy ← mkForallFVars #[s] (c.mkEqList spSliceLhs elemValBytes)
    let spSliceVal ← mkLambdaFVars #[s] spSlicePf
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := spSliceName, levelParams := [], type := spSliceTy, value := spSliceVal
      }
    addFcSimp spSliceName
    -- 2. `set_<arr>_<k>_toBytes`
    let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
    withLocalDeclD `v elemTy fun v => do
      let vBytes := mkCodecValBytes c emitted elemCodec v
      let updArr := mkAppN (mkConst ``LeanQbe.T.FC.C0Arr.set) #[elemTy, lenE, arrVal, kE, v]
      let inner' := mkCodecValBytes c emitted (.fixedArr elemCodec elemBytes len) updArr
      let rawInner :=
        if k == 0 then
          mkAppN (mkConst ``LeanQbe.T.FC.c0Arr_replace_elem_zero)
            #[elemTy, elemBytesE, lenE, elemTo, hElemLen, arrVal, hPos, v]
        else
          let hk := c.mkNatLtProof kE lenE
          mkAppN (mkConst ``LeanQbe.T.FC.c0Arr_replace_elem)
            #[elemTy, elemBytesE, lenE, elemTo, hElemLen, arrVal, kE, hk, v]
      let innerEqTy :=
        if subOff == 0 then
          c.mkEqList (c.mkAppend vBytes (c.mkDrop elemBytesE innerE)) inner'
        else
          c.mkEqList
            (c.mkAppend (c.mkAppend (c.mkTake (mkNatLit subOff) innerE) vBytes)
              (c.mkDrop (mkNatLit (subOff + elemBytes)) innerE))
            inner'
      let hInner ← mkExpectedTypeHint rawInner innerEqTy
      let updOuter :=
        if isSmall then mkAppN mkC (fieldVals.set! idx updArr)
        else mkApp2 setOuterDefC s updArr
      let l' := mkApp toBytesC updOuter
      let (spSetLhs, spSetPf) ←
        if isSingle && len == 1 then
          let lhs := mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) sBytes vBytes
          let reflPf := mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty vBytes
          pure (lhs, ← mkExpectedTypeHint reflPf (c.mkEqList lhs l'))
        else if isSingle then
          let lhs :=
            if absOff == 0 then c.mkAppend vBytes (c.mkDrop elemBytesE sBytes)
            else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit absOff) sBytes) vBytes)
              (c.mkDrop (mkNatLit (absOff + elemBytes)) sBytes)
          pure (lhs, ← mkExpectedTypeHint hInner (c.mkEqList lhs l'))
        else
          let hSetOuter := mkApp2 setOuterThmC s updArr
          pure (mkComposedSubReplacePf c sBytes innerE inner' vBytes l'
            totalSize sl.off sl.bytes subOff elemBytes (len == 1)
            hOuter hInner hSetOuter hInnerLen hOuterLen)
      let spSetTy ← mkForallFVars #[s, v] (c.mkEqList spSetLhs l')
      let spSetVal ← mkLambdaFVars #[s, v] spSetPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := spSetName, levelParams := [], type := spSetTy, value := spSetVal
        }
      addFcSimp spSetName

/-- Emit sub-width `@[fc_bytes]` slice/replace theorems on union / inline-union slots. -/
private meta def emitOverlaySubSliceTheorems (c : ProofCtx)
    (addFcSimp : Name → TermElabM Unit)
    (spec : StructSpec) (sName : Name) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr) (fieldVals : Array Lean.Expr) :
    TermElabM Unit := do
  for ss in spec.overlaySubSlices do
    let some slotIdx := spec.slots.findIdx? (·.name == ss.slotName) | continue
    let fullName := s!"_ov_{ss.slotName}_{ss.relByteOff}_{ss.widthBytes}"
    let rawVal := fieldVals[slotIdx]!
    let slotBytesE := mkNatLit ss.slotBytes
    let relOffE := mkNatLit ss.relByteOff
    let wBytesE := mkNatLit ss.widthBytes
    let wBits := 8 * ss.widthBytes
    let wBitsE := mkNatLit wBits
    let innerE := mkApp2 c.intToBytesC slotBytesE
      (mkApp2 c.bvToIntC (mkNatLit (8 * ss.slotBytes)) rawVal)
    let ovGetE := mkApp4 (mkConst ``LeanQbe.T.FC.c0OverlayGetBv)
      slotBytesE relOffE wBytesE rawVal
    let subRhs := mkApp2 c.intToBytesC wBytesE (mkApp2 c.bvToIntC wBitsE ovGetE)
    let hSub :=
      if ss.relByteOff == 0 then
        mkApp4 (mkConst ``LeanQbe.T.FC.c0Overlay_take)
          slotBytesE wBytesE (c.mkNatLeProof wBytesE slotBytesE) rawVal
      else
        mkApp5 (mkConst ``LeanQbe.T.FC.c0Overlay_slice)
          slotBytesE relOffE wBytesE
          (c.mkNatLeProof (c.mkAdd relOffE wBytesE) slotBytesE) rawVal
    let hOuter := mkApp (mkConst (sName ++ Name.mkSimple ("slice_" ++ ss.slotName))) s
    let absOff := ss.slotOff + ss.relByteOff
    let (spSliceLhs, spSlicePf) ←
      if isSingle then
        let lhs :=
          if absOff == 0 then c.mkTake wBytesE sBytes
          else c.mkTake wBytesE (c.mkDrop (mkNatLit absOff) sBytes)
        pure (lhs, ← mkExpectedTypeHint hSub (c.mkEqList lhs subRhs))
      else
        pure (mkComposedSubSlicePf c sBytes innerE subRhs
          ss.slotOff ss.slotBytes ss.relByteOff ss.widthBytes hOuter hSub)
    let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
    let spSliceTy ← mkForallFVars #[s] (c.mkEqList spSliceLhs subRhs)
    let spSliceVal ← mkLambdaFVars #[s] spSlicePf
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := spSliceName, levelParams := [], type := spSliceTy, value := spSliceVal
      }
    addFcSimp spSliceName
    -- Sub-width replace theorem
    let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
    let vTy := mkApp (mkConst ``BitVec) wBitsE
    let setOuterThmC := mkConst (sName ++ Name.mkSimple ("set_" ++ ss.slotName ++ "_toBytes"))
    let setOuterDefC := mkConst (sName ++ Name.mkSimple ("set_" ++ ss.slotName))
    let hInnerLen := mkApp2 (mkConst ``Int.toBytes_length) slotBytesE
      (mkApp2 c.bvToIntC (mkNatLit (8 * ss.slotBytes)) rawVal)
    withLocalDeclD `v vTy fun v => do
      let vBytes := mkApp2 c.intToBytesC wBytesE (mkApp2 c.bvToIntC wBitsE v)
      let updRaw := mkApp5 (mkConst ``LeanQbe.T.FC.c0OverlaySetBv)
        slotBytesE relOffE wBytesE rawVal v
      let inner' := mkApp2 c.intToBytesC slotBytesE
        (mkApp2 c.bvToIntC (mkNatLit (8 * ss.slotBytes)) updRaw)
      let rawInner :=
        if ss.relByteOff == 0 then
          mkApp5 (mkConst ``LeanQbe.T.FC.c0Overlay_prefix_replace)
            slotBytesE wBytesE (c.mkNatLeProof wBytesE slotBytesE) rawVal v
        else
          mkAppN (mkConst ``LeanQbe.T.FC.c0Overlay_replace)
            #[slotBytesE, relOffE, wBytesE,
              c.mkNatLeProof (c.mkAdd relOffE wBytesE) slotBytesE, rawVal, v]
      let innerEqTy :=
        if ss.relByteOff == 0 then
          c.mkEqList (c.mkAppend vBytes (c.mkDrop wBytesE innerE)) inner'
        else
          c.mkEqList
            (c.mkAppend (c.mkAppend (c.mkTake relOffE innerE) vBytes)
              (c.mkDrop (mkNatLit (ss.relByteOff + ss.widthBytes)) innerE))
            inner'
      let hInner ← mkExpectedTypeHint rawInner innerEqTy
      let updOuter :=
        if isSmall then mkAppN mkC (fieldVals.set! slotIdx updRaw)
        else mkApp2 setOuterDefC s updRaw
      let l' := mkApp toBytesC updOuter
      let (spSetLhs, spSetPf) ←
        if isSingle then
          let lhs :=
            if absOff == 0 then c.mkAppend vBytes (c.mkDrop wBytesE sBytes)
            else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit absOff) sBytes) vBytes)
              (c.mkDrop (mkNatLit (absOff + ss.widthBytes)) sBytes)
          pure (lhs, ← mkExpectedTypeHint hInner (c.mkEqList lhs l'))
        else
          let hSetOuter := mkApp2 setOuterThmC s updRaw
          pure (mkComposedSubReplacePf c sBytes innerE inner' vBytes l'
            spec.totalSize ss.slotOff ss.slotBytes ss.relByteOff ss.widthBytes false
            hOuter hInner hSetOuter hInnerLen hOuterLen)
      let spSetTy ← mkForallFVars #[s, v] (c.mkEqList spSetLhs l')
      let spSetVal ← mkLambdaFVars #[s, v] spSetPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := spSetName, levelParams := [], type := spSetTy, value := spSetVal
        }
      addFcSimp spSetName

/-- Emit typed bitfield projections, setters, and `[simp, grind =]` read-over-write theorems,
plus typed union / inline-union member projections, setters, and read-over-write theorems. -/
private meta def emitBitfieldAndOverlayCmds (spec : StructSpec)
    (exposePfx grindSimpAttr : String) : CommandElabM Unit := do
  let sQ := q spec.name
  let isSmall := spec.slots.size ≤ smallStructMaxSlots
  -- 1. Bitfields
  for bf in spec.bitfields do
    let fQ := q bf.fieldName
    let slQ := q bf.slotName
    let setQ := q ("set_" ++ bf.fieldName)
    let setSlQ := q ("set_" ++ bf.slotName)
    let thmQ := q (bf.fieldName ++ "_set_" ++ bf.fieldName)
    let updBody :=
      if isSmall then
        s!"\{ s with {slQ} := LeanQbe.T.FC.c0BfSet {bf.bitOff} {bf.width} s.{slQ} v }"
      else
        s!"{sQ}.{setSlQ} s (LeanQbe.T.FC.c0BfSet {bf.bitOff} {bf.width} s.{slQ} v)"
    elabRecordCmd <|
      s!"{exposePfx}def {sQ}.{fQ} (s : {sQ}) : BitVec {bf.width} :=\n" ++
      s!"  LeanQbe.T.FC.c0BfGet {bf.bitOff} {bf.width} s.{slQ}"
    elabRecordCmd
      s!"{exposePfx}def {sQ}.{setQ} (s : {sQ}) (v : BitVec {bf.width}) : {sQ} :=\n  {updBody}"
    elabRecordCmd <|
      s!"{grindSimpAttr}theorem {sQ}.{thmQ} (s : {sQ}) (v : BitVec {bf.width}) :\n" ++
      s!"    ({sQ}.{setQ} s v).{fQ} = v :=\n" ++
      s!"  LeanQbe.T.FC.c0BfGet_c0BfSet_same {bf.bitOff} {bf.width} (by decide) s.{slQ} v"
  -- 2. Union & inline-union member overlays
  for ov in spec.overlays do
    let mQ := q ov.memberName
    let slQ := q ov.slotName
    let setQ := q ("set_" ++ ov.memberName)
    let setSlQ := q ("set_" ++ ov.slotName)
    let thmQ := q (ov.memberName ++ "_set_" ++ ov.memberName)
    let mkSlotUpd (newRaw : String) : String :=
      if isSmall then s!"\{ s with {slQ} := {newRaw} }"
      else s!"{sQ}.{setSlQ} s ({newRaw})"
    match ov.kind with
    | .scalarOverlay rOff mBytes =>
      let mBits := 8 * mBytes
      if rOff == 0 && mBytes == ov.slotBytes then
        elabRecordCmd s!"{exposePfx}def {sQ}.{mQ} (s : {sQ}) : BitVec {mBits} := s.{slQ}"
        elabRecordCmd <|
          s!"{exposePfx}def {sQ}.{setQ} (s : {sQ}) (v : BitVec {mBits}) : {sQ} :=\n" ++
          s!"  {mkSlotUpd "v"}"
        elabRecordCmd <|
          s!"{grindSimpAttr}theorem {sQ}.{thmQ} (s : {sQ}) (v : BitVec {mBits}) :\n" ++
          s!"    ({sQ}.{setQ} s v).{mQ} = v := rfl"
      else
        elabRecordCmd <|
          s!"{exposePfx}def {sQ}.{mQ} (s : {sQ}) : BitVec {mBits} :=\n" ++
          s!"  LeanQbe.T.FC.c0OverlayGetBv {ov.slotBytes} {rOff} {mBytes} s.{slQ}"
        let updRaw := s!"LeanQbe.T.FC.c0OverlaySetBv {ov.slotBytes} {rOff} {mBytes} s.{slQ} v"
        elabRecordCmd <|
          s!"{exposePfx}def {sQ}.{setQ} (s : {sQ}) (v : BitVec {mBits}) : {sQ} :=\n" ++
          s!"  {mkSlotUpd updRaw}"
        elabRecordCmd <|
          s!"{grindSimpAttr}theorem {sQ}.{thmQ} (s : {sQ}) (v : BitVec {mBits}) :\n" ++
          s!"    ({sQ}.{setQ} s v).{mQ} = v :=\n" ++
          s!"  LeanQbe.T.FC.c0BfGet_c0BfSet_same {8 * rOff} {mBits} (by decide) s.{slQ} v"
    | .bitfieldOverlay totalBitOff width =>
      elabRecordCmd <|
        s!"{exposePfx}def {sQ}.{mQ} (s : {sQ}) : BitVec {width} :=\n" ++
        s!"  LeanQbe.T.FC.c0BfGet {totalBitOff} {width} s.{slQ}"
      let updRaw := s!"LeanQbe.T.FC.c0BfSet {totalBitOff} {width} s.{slQ} v"
      elabRecordCmd <|
        s!"{exposePfx}def {sQ}.{setQ} (s : {sQ}) (v : BitVec {width}) : {sQ} :=\n" ++
        s!"  {mkSlotUpd updRaw}"
      elabRecordCmd <|
        s!"{grindSimpAttr}theorem {sQ}.{thmQ} (s : {sQ}) (v : BitVec {width}) :\n" ++
        s!"    ({sQ}.{setQ} s v).{mQ} = v :=\n" ++
        s!"  LeanQbe.T.FC.c0BfGet_c0BfSet_same {totalBitOff} {width} (by decide) s.{slQ} v"
    | .codecPrefix _ _ => pure ()

/-- Emit `MetaM` accessors, setters, and read-over-write theorems for non-scalar union members
(`.codecPrefix`, e.g. struct or fixed-array arms of a union). -/
private meta def emitCodecOverlayDecls (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo)
    (spec : StructSpec) (sName : Name) (isPub isSmall : Bool)
    (mkC : Lean.Expr) : TermElabM (Array Name) := do
  let sTy := mkConst sName
  let simpThmsRef ← IO.mkRef (#[] : Array Name)
  for ov in spec.overlays do
    let .codecPrefix codec mBytes := ov.kind | continue
    let some slotIdx := spec.slots.findIdx? (·.name == ov.slotName) | continue
    let mTy := mkCodecTy emitted codec
    let encFn := mkCodecToBytesFn c emitted codec
    let decFn := mkCodecFromBytesFn c emitted codec
    let slotBytesE := mkNatLit ov.slotBytes
    let slotBitsE := mkNatLit (8 * ov.slotBytes)
    let mBytesE := mkNatLit mBytes
    let projName := sName ++ Name.mkSimple ov.memberName
    let setName := sName ++ Name.mkSimple ("set_" ++ ov.memberName)
    let thmName := sName ++ Name.mkSimple (ov.memberName ++ "_set_" ++ ov.memberName)
    let slotProjC := mkConst (sName ++ Name.mkSimple ov.slotName)
    let setSlotC := mkConst (sName ++ Name.mkSimple ("set_" ++ ov.slotName))
    -- 1. `U.<m>`
    withLocalDeclD `s sTy fun s => do
      let rawS := mkApp slotProjC s
      let rawBytes := mkApp2 c.intToBytesC slotBytesE (mkApp2 c.bvToIntC slotBitsE rawS)
      let projBody := mkApp decFn (c.mkTake mBytesE rawBytes)
      let projTy ← mkForallFVars #[s] mTy
      let projVal ← mkLambdaFVars #[s] projBody
      let h := getMaxHeight (← getEnv) projVal + 1
      withCurrHeartbeats do
        addDecl (.defnDecl {
          name := projName, levelParams := [], type := projTy, value := projVal
          hints := .regular h, safety := .safe
        }) (forceExpose := isPub)
      -- 2. `U.set_<m>`
      withLocalDeclD `v mTy fun v => do
        let vBytes := mkApp encFn v
        let combBytes := c.mkAppend vBytes (c.mkDrop mBytesE rawBytes)
        let newRaw := mkApp2 c.bvOfIntC slotBitsE (mkApp c.intOfBytesC combBytes)
        let setBody :=
          if isSmall then
            let fVals := spec.slots.map fun sl' =>
              mkApp (mkConst (sName ++ Name.mkSimple sl'.name)) s
            mkAppN mkC (fVals.set! slotIdx newRaw)
          else
            mkApp2 setSlotC s newRaw
        let setTy ← mkForallFVars #[s, v] sTy
        let setVal ← mkLambdaFVars #[s, v] setBody
        let hs := getMaxHeight (← getEnv) setVal + 1
        withCurrHeartbeats do
          addDecl (.defnDecl {
            name := setName, levelParams := [], type := setTy, value := setVal
            hints := .regular hs, safety := .safe
          }) (forceExpose := isPub)
        -- 3. `U.<m>_set_<m>`
        let vLenPf := mkCodecLenPf c emitted codec v
        let rawLenPf := mkApp2 (mkConst ``Int.toBytes_length) slotBytesE
          (mkApp2 c.bvToIntC slotBitsE rawS)
        let dropRaw := c.mkDrop mBytesE rawBytes
        let hDropLen := mkApp3 (mkConst ``List.length_drop [.zero]) c.u8Ty mBytesE rawBytes
        let hCombLen ← do
          let hApp := mkApp3 (mkConst ``List.length_append [.zero]) c.u8Ty vBytes dropRaw
          let f1 := mkLambda `n .default c.natTy (c.mkAdd (mkBVar 0) (c.mkLen dropRaw))
          let s1 := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen vBytes) mBytesE f1 vLenPf
          let f2 := mkLambda `n .default c.natTy (c.mkAdd mBytesE (mkBVar 0))
          let s2 := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen dropRaw)
            (c.mkSub (c.mkLen rawBytes) mBytesE) f2 hDropLen
          let f3 := mkLambda `n .default c.natTy (c.mkAdd mBytesE (c.mkSub (mkBVar 0) mBytesE))
          let s3 := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen rawBytes) slotBytesE f3 rawLenPf
          let p12 := c.mkTrans .one c.natTy (c.mkAdd (c.mkLen vBytes) (c.mkLen dropRaw))
            (c.mkAdd mBytesE (c.mkLen dropRaw))
            (c.mkAdd mBytesE (c.mkSub (c.mkLen rawBytes) mBytesE)) s1 s2
          let p123 := c.mkTrans .one c.natTy (c.mkAdd (c.mkLen vBytes) (c.mkLen dropRaw))
            (c.mkAdd mBytesE (c.mkSub (c.mkLen rawBytes) mBytesE))
            (c.mkAdd mBytesE (c.mkSub slotBytesE mBytesE)) p12 s3
          let totEq := c.mkTrans .one c.natTy (c.mkLen combBytes)
            (c.mkAdd (c.mkLen vBytes) (c.mkLen dropRaw))
            (c.mkAdd mBytesE (c.mkSub slotBytesE mBytesE)) hApp p123
          mkExpectedTypeHint totEq (c.mkEqNat (c.mkLen combBytes) slotBytesE)
        let hRound := mkApp3 (mkConst ``LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq)
          slotBytesE combBytes hCombLen
        let hLeV := c.mkLeRightRw mBytesE (c.mkLen vBytes) mBytesE vLenPf
          (c.mkNatLeProof mBytesE mBytesE)
        let hTakeApp := mkApp5 (mkConst ``LeanQbe.T.FC.take_append_left [.zero])
          c.u8Ty vBytes dropRaw mBytesE hLeV
        let hTakeSelf := mkApp4 (mkConst ``LeanQbe.T.FC.take_self [.zero])
          c.u8Ty vBytes mBytesE vLenPf
        let roundBytes := mkApp2 c.intToBytesC slotBytesE (mkApp2 c.bvToIntC slotBitsE newRaw)
        let fTake := mkLambda `l .default c.listU8Ty (c.mkTake mBytesE (mkBVar 0))
        let hTakeRound := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty
          roundBytes combBytes fTake hRound
        let hTakeComb := c.mkTrans .one c.listU8Ty (c.mkTake mBytesE combBytes)
          (c.mkTake mBytesE vBytes) vBytes hTakeApp hTakeSelf
        let hSliceEq := c.mkTrans .one c.listU8Ty (c.mkTake mBytesE roundBytes)
          (c.mkTake mBytesE combBytes) vBytes hTakeRound hTakeComb
        let hDecCongr := c.mkCongrArg .one .one c.listU8Ty mTy
          (c.mkTake mBytesE roundBytes) vBytes decFn hSliceEq
        let hFromTo := mkCodecFromToPf c emitted codec v
        let fullPf := c.mkTrans .one mTy (mkApp decFn (c.mkTake mBytesE roundBytes))
          (mkApp decFn vBytes) v hDecCongr hFromTo
        let lhsE := mkApp (mkConst projName) (mkApp2 (mkConst setName) s v)
        let thmTy ← mkForallFVars #[s, v] (mkApp3 (mkConst ``Eq [.one]) mTy lhsE v)
        let pfChecked ← mkExpectedTypeHint fullPf (mkApp3 (mkConst ``Eq [.one]) mTy lhsE v)
        let thmVal ← mkLambdaFVars #[s, v] pfChecked
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := thmName, levelParams := [], type := thmTy, value := thmVal
          }
        simpThmsRef.modify (·.push thmName)
  simpThmsRef.get

/-- Emit `fromBytes_toBytes`, `toBytes_fromBytes`, `toBytes_inj`, `of_region`, and
`of_region_frame` for `sName`. -/
private meta def emitBijectionAndRegionTheorems (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (sName : Name) (totalSize : Nat)
    (slots : Array Slot) (tree : BTree) : TermElabM Unit := do
  let sTy := mkConst sName
  let mkC := mkConst (sName ++ `mk)
  let toBytesC := mkConst (sName ++ `toBytes)
  let fromBytesC := mkConst (sName ++ `fromBytes)
  -- (c) `«S».fromBytes_toBytes`
  let fromToName := sName ++ `fromBytes_toBytes
  withLocalDeclD `s sTy fun s => do
    let sBytes := mkApp toBytesC s
    let fieldVals := slots.map fun sl => mkApp (mkConst (sName ++ Name.mkSimple sl.name)) s
    let projVals := slots.mapIdx fun idx _ => Lean.Expr.proj sName idx s
    let info := buildBTreeInfo c emitted projVals tree
    let fromToTy ← mkForallFVars #[s]
      (mkApp3 (mkConst ``Eq [.one]) sTy (mkApp fromBytesC sBytes) s)
    let mut accPf ← mkEqRefl mkC
    for idx in [:slots.size] do
      let sl := slots[idx]!
      let isZero := sl.off == 0
      let hSlice := mkSliceProof c info sl.off sl.bytes isZero
      let sliceE :=
        if isZero then c.mkTake (mkNatLit sl.bytes) info.expr
        else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) info.expr)
      let leafE := mkSlotValBytes c emitted sl fieldVals[idx]!
      let hField := match sl.kind with
        | .pad bits =>
          let bvTy := mkApp (mkConst ``BitVec) (mkNatLit bits)
          let fDec := mkLambda `bs .default c.listU8Ty
            (mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC (mkBVar 0)))
          let h1 := c.mkCongrArg .one .one c.listU8Ty bvTy sliceE leafE fDec hSlice
          let h2 := mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
            (mkNatLit bits) (mkNatLit sl.bytes) (c.mkNatRefl (mkNatLit bits)) fieldVals[idx]!
          let decSlice := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC sliceE)
          let decLeaf := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC leafE)
          c.mkTrans .one bvTy decSlice decLeaf fieldVals[idx]! h1 h2
        | .data codec =>
          let fTy := mkCodecTy emitted codec
          let decFn := mkCodecFromBytesFn c emitted codec
          let h1 := c.mkCongrArg .one .one c.listU8Ty fTy sliceE leafE decFn hSlice
          let h2 := mkCodecFromToPf c emitted codec fieldVals[idx]!
          let decSlice := mkCodecDecode c emitted codec sliceE
          let decLeaf := mkCodecDecode c emitted codec leafE
          c.mkTrans .one fTy decSlice decLeaf fieldVals[idx]! h1 h2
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
      let (rootE, pfRoot) := mkToFromProof c emitted bs h totalSize tree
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
  let fromToC := mkConst fromToName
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
  -- (f) `«S».of_region` & `«S».of_region_frame`
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
  withLocalDecl `a .implicit bv64Ty fun a => do
    withLocalDecl `m .implicit mem64Ty fun m => do
      let regP := mkApp2 (mkConst ``LeanQbe.T.region) a (mkNatLit totalSize)
      withLocalDeclD `h (mkApp regP m) fun h => do
        let body := mkLambda `s .default sTy
          (mkApp3 (mkConst ``LeanQbe.T.bytes) a (mkApp toBytesC (mkBVar 0)) m)
        let exTy := mkApp2 (mkConst ``Exists [.one]) sTy body
        let pf := mkApp8 (mkConst ``LeanQbe.T.FC.bytes_of_region_bij)
          sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a m h
        let ofRegTy ← mkForallFVars #[a, m, h] exTy
        let ofRegVal ← mkLambdaFVars #[a, m, h] pf
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := sName ++ `of_region, levelParams := [], type := ofRegTy, value := ofRegVal
          }
    let rTy ← mkArrow mem64Ty (mkSort .zero)
    withLocalDecl `R .implicit rTy fun R => do
      withLocalDecl `m .implicit mem64Ty fun m => do
        let regP := mkApp2 (mkConst ``LeanQbe.T.region) a (mkNatLit totalSize)
        let hypTy := mkApp (← mkAppM ``Std.ExtHashMap.sep #[regP, R]) m
        withLocalDeclD `h hypTy fun h => do
          let bytesP := mkApp2 (mkConst ``LeanQbe.T.bytes) a (mkApp toBytesC (mkBVar 0))
          let sepBytes ← mkAppM ``Std.ExtHashMap.sep #[bytesP, R]
          let exTy := mkApp2 (mkConst ``Exists [.one]) sTy
            (mkLambda `s .default sTy (mkApp sepBytes m))
          let pf := mkApp9 (mkConst ``LeanQbe.T.FC.bytes_of_region_bij_frame)
            sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a R m h
          let ofRegFTy ← mkForallFVars #[a, R, m, h] exTy
          let ofRegFVal ← mkLambdaFVars #[a, R, m, h] pf
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := sName ++ `of_region_frame, levelParams := []
              type := ofRegFTy, value := ofRegFVal
            }

/-! ## 6. Direct & Nested `@[fc_bytes]` Slice/Replace Emission (`emitSlotSliceAndSetTheorems`) -/

private meta def emitSlotSliceAndSetTheorems (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo)
    (instMap : Std.HashMap String Lean.Expr)
    (addFcSimp : Name → TermElabM Unit)
    (spec : StructSpec) (sName : Name) (isSingle isSmall : Bool)
    (s sBytes mkC toBytesC hOuterLen : Lean.Expr)
    (fieldVals : Array Lean.Expr) (info : BTreeInfo) : TermElabM Unit := do
  let slots := spec.slots
  let totalSize := spec.totalSize
  if isSingle then
    let sl := slots[0]!
    let leafE := mkSlotValBytes c emitted sl fieldVals[0]!
    let eqName := sName ++ `toBytes_eq
    let eqTy ← mkForallFVars #[s] (c.mkEqList sBytes leafE)
    let eqPf ← mkLambdaFVars #[s] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty leafE)
    withCurrHeartbeats do
      addDecl <| .thmDecl { name := eqName, levelParams := [], type := eqTy, value := eqPf }
    let wholeName := sName ++ Name.mkSimple ("whole_" ++ sl.name)
    let wholeLhs := mkApp (mkConst ``LeanQbe.T.FC.wholeSlice) sBytes
    let wholeTy ← mkForallFVars #[s] (c.mkEqList wholeLhs leafE)
    let wholePf ← mkLambdaFVars #[s] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty leafE)
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := wholeName, levelParams := [], type := wholeTy, value := wholePf
      }
    addFcSimp wholeName
    let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
    let sliceLhs := c.mkTake (mkNatLit totalSize) sBytes
    let sliceTy ← mkForallFVars #[s] (c.mkEqList sliceLhs leafE)
    let sliceVal ← mkLambdaFVars #[s] (mkSliceProof c info 0 totalSize true)
    withCurrHeartbeats do
      addDecl <| .thmDecl {
        name := sliceThmName, levelParams := [], type := sliceTy, value := sliceVal
      }
    addFcSimp sliceThmName
    let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
    let fTy := mkSlotTy emitted sl
    withLocalDeclD `v fTy fun v => do
      let vBytes := mkSlotValBytes c emitted sl v
      let setLhs := mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) sBytes vBytes
      let setRhs := mkApp toBytesC (mkApp mkC v)
      let setTy ← mkForallFVars #[s, v] (c.mkEqList setLhs setRhs)
      let setVal ← mkLambdaFVars #[s, v] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty vBytes)
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := setThmName, levelParams := [], type := setTy, value := setVal
        }
      addFcSimp setThmName
    if let .data (.nested subName) := sl.kind then
      let subInfo := emitted.get! subName
      let subVal := fieldVals[0]!
      for sp in subInfo.paths do
        let fullName := sl.name ++ "_" ++ sp.pathName
        let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
        let spSliceLhs :=
          if sp.relOff == 0 then c.mkTake (mkNatLit sp.bytes) sBytes
          else c.mkTake (mkNatLit sp.bytes) (c.mkDrop (mkNatLit sp.relOff) sBytes)
        let spSliceRhs := sp.mkValBytes c (sp.mkProj subVal)
        let spSliceTy ← mkForallFVars #[s] (c.mkEqList spSliceLhs spSliceRhs)
        let spSliceVal ← mkLambdaFVars #[s] (mkApp (mkConst sp.sliceThm) subVal)
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := spSliceName, levelParams := [], type := spSliceTy, value := spSliceVal
          }
        addFcSimp spSliceName
        let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
        withLocalDeclD `v sp.fieldTy fun v => do
          let vBytes := sp.mkValBytes c v
          let spSetLhs :=
            if sp.isWhole then mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) sBytes vBytes
            else if sp.relOff == 0 then c.mkAppend vBytes (c.mkDrop (mkNatLit sp.bytes) sBytes)
            else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit sp.relOff) sBytes) vBytes)
              (c.mkDrop (mkNatLit (sp.relOff + sp.bytes)) sBytes)
          let spSetRhs := mkApp toBytesC (mkApp mkC (sp.mkSetExpr subVal v))
          let spSetTy ← mkForallFVars #[s, v] (c.mkEqList spSetLhs spSetRhs)
          let spSetVal ← mkLambdaFVars #[s, v] (mkApp2 (mkConst sp.setToBytesThm) subVal v)
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := spSetName, levelParams := [], type := spSetTy, value := spSetVal
            }
          addFcSimp spSetName
    if let .data (.fixedArr elemCodec elemBytes len) := sl.kind then
      if len ≤ maxInlineArrayFcElems then
        if let some instInh := instMap.get? sl.name then
          emitArrayElemTheorems c emitted addFcSimp sName totalSize true isSmall
            s sBytes mkC toBytesC hOuterLen fieldVals 0 sl elemCodec elemBytes len instInh
  else
    for idx in [:slots.size] do
      let sl := slots[idx]!
      if sl.isPad then continue
      let isZero := sl.off == 0
      let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
      let sliceLhs :=
        if isZero then c.mkTake (mkNatLit sl.bytes) sBytes
        else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) sBytes)
      let sliceRhs := mkSlotValBytes c emitted sl fieldVals[idx]!
      let sliceTy ← mkForallFVars #[s] (c.mkEqList sliceLhs sliceRhs)
      let sliceVal ← mkLambdaFVars #[s] (mkSliceProof c info sl.off sl.bytes isZero)
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := sliceThmName, levelParams := [], type := sliceTy, value := sliceVal
        }
      addFcSimp sliceThmName
      let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
      let setDefC := mkConst (sName ++ Name.mkSimple ("set_" ++ sl.name))
      let fTy := mkSlotTy emitted sl
      withLocalDeclD `v fTy fun v => do
        let vBytes := mkSlotValBytes c emitted sl v
        let setLhs :=
          if isZero then c.mkAppend vBytes (c.mkDrop (mkNatLit sl.bytes) sBytes)
          else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit sl.off) sBytes) vBytes)
            (c.mkDrop (mkNatLit (sl.off + sl.bytes)) sBytes)
        let updStruct :=
          if isSmall then mkAppN mkC (fieldVals.set! idx v)
          else mkApp2 setDefC s v
        let setRhs := mkApp toBytesC updStruct
        let setTy ← mkForallFVars #[s, v] (c.mkEqList setLhs setRhs)
        let (_, setPf) := mkSetProof c info sl.off sl.bytes vBytes isZero
        let setVal ← mkLambdaFVars #[s, v] setPf
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := setThmName, levelParams := [], type := setTy, value := setVal
          }
        addFcSimp setThmName
      if let .data (.nested subName) := sl.kind then
        let subInfo := emitted.get! subName
        let subVal := fieldVals[idx]!
        let innerE := mkApp (mkConst (subInfo.sName ++ `toBytes)) subVal
        let hOuter := mkApp (mkConst sliceThmName) s
        let hInnerLen := mkApp (mkConst (subInfo.sName ++ `toBytes_length)) subVal
        for sp in subInfo.paths do
          let fullName := sl.name ++ "_" ++ sp.pathName
          let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
          let spSliceRhs := sp.mkValBytes c (sp.mkProj subVal)
          let hSub := mkApp (mkConst sp.sliceThm) subVal
          let (spSliceLhs, spSlicePf) := mkComposedSubSlicePf c sBytes innerE spSliceRhs
            sl.off sl.bytes sp.relOff sp.bytes hOuter hSub
          let spSliceTy ← mkForallFVars #[s] (c.mkEqList spSliceLhs spSliceRhs)
          let spSliceVal ← mkLambdaFVars #[s] spSlicePf
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := spSliceName, levelParams := [], type := spSliceTy, value := spSliceVal
            }
          addFcSimp spSliceName
          let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
          let spSetDefC := mkConst (sName ++ Name.mkSimple ("set_" ++ fullName))
          withLocalDeclD `v sp.fieldTy fun v => do
            let vBytes := sp.mkValBytes c v
            let updSub := sp.mkSetExpr subVal v
            let inner' := mkApp (mkConst (subInfo.sName ++ `toBytes)) updSub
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
            let spSetTy ← mkForallFVars #[s, v] (c.mkEqList spSetLhs l')
            let spSetVal ← mkLambdaFVars #[s, v] spSetPf
            withCurrHeartbeats do
              addDecl <| .thmDecl {
                name := spSetName, levelParams := [], type := spSetTy, value := spSetVal
              }
            addFcSimp spSetName
      if let .data (.fixedArr elemCodec elemBytes len) := sl.kind then
        if len ≤ maxInlineArrayFcElems then
          if let some instInh := instMap.get? sl.name then
            emitArrayElemTheorems c emitted addFcSimp sName totalSize false isSmall
              s sBytes mkC toBytesC hOuterLen fieldVals idx sl elemCodec elemBytes len instInh
  emitOverlaySubSliceTheorems c addFcSimp spec sName isSingle isSmall
    s sBytes mkC toBytesC hOuterLen fieldVals

/-! ## 7. Top-Level Aggregate Emission (`emitStructRecordBytes` & Command Elaborators) -/

/-- Resolve `Inhabited` instances for any small fixed-size array slots (`len ≤ 16`) on `spec`. -/
private meta def synthArraySlotInstances (spec : StructSpec)
    (emitted : Std.HashMap String EmittedStructInfo) :
    TermElabM (Std.HashMap String Lean.Expr) := do
  let mut instMap : Std.HashMap String Lean.Expr := {}
  for sl in spec.slots do
    if let .data (.fixedArr elemCodec _ len) := sl.kind then
      if len ≤ maxInlineArrayFcElems then
        let elemTy := mkCodecTy emitted elemCodec
        if let .some inst ← trySynthInstance (mkApp (mkConst ``Inhabited [.one]) elemTy) then
          instMap := instMap.insert sl.name inst
  return instMap

/-- Emit `structure S`, `S.sizeof`, `S.At`, `S.toBytes`, `S.fromBytes`, setters, bitfield/union
accessors, and all direct-proof theorems for a single laid-out struct or union `spec`. -/
private meta def emitStructRecordBytes (spec : StructSpec)
    (emitted : Std.HashMap String EmittedStructInfo) : CommandElabM EmittedStructInfo := do
  let S := spec.name
  let totalSize := spec.totalSize
  let slots := spec.slots
  let sQ := q S
  let tree := buildBTree slots 0 slots.size
  let isSingle := slots.size == 1 && !slots[0]!.isPad
  let isSmall := slots.size ≤ smallStructMaxSlots
  let hasArrays := slots.any fun sl => sl.kind matches .data (.fixedArr ..)
  -- 1. `structure «S»`
  let fieldLines := slots.toList.map fun sl =>
    match sl.kind with
    | .pad bits => s!"  {q sl.name} : BitVec {bits} := 0"
    | .data (.scalar bits) =>
      if spec.isUnion then s!"  {q sl.name} : BitVec {bits} := 0"
      else s!"  {q sl.name} : BitVec {bits}"
    | .data codec => s!"  {q sl.name} : {codec.tySyntax}"
  elabRecordCmd (s!"structure {sQ} where\n" ++ String.intercalate "\n" fieldLines)
  let ns ← getCurrNamespace
  let env ← getEnv
  let pubName := ns ++ Name.mkSimple S
  let sName := if env.contains pubName then pubName else mkPrivateName env pubName
  let isPub := !isPrivateName sName
  let exposePfx := if isPub then "@[expose] " else ""
  let attrKind : AttributeKind := if isPub then .global else .local
  let grindSimpAttr := if isPub then "@[simp, grind =] " else "@[local simp, local grind =] "
  let instMap ← if hasArrays then liftTermElabM (synthArraySlotInstances spec emitted) else pure {}
  let structInfo ← match buildStructInfo spec sName emitted instMap with
    | .ok i => pure i
    | .error err => throwError "c0_record_bytes!: {err}"
  -- 2. `def «S».sizeof`
  elabRecordCmd s!"{exposePfx}def {sQ}.sizeof : Nat := {totalSize}"
  -- 3. `MetaM` emission for `Inhabited`, `fromBytes`, `toBytes`, `At`, setters, `@[fc_bytes]` & bij
  let toBytesName := sName ++ `toBytes
  let fromBytesName := sName ++ `fromBytes
  let mkName := sName ++ `mk
  let codecSimpThms ← liftTermElabM do
    let c ← mkProofCtx
    let sTy := mkConst sName
    let toBytesC := mkConst toBytesName
    let mkC := mkConst mkName
    let fcFnInfos ← mkFcFnInfos hasArrays
    let addFcSimp (nm : Name) : TermElabM Unit := addFcBytesTheorem fcFnInfos attrKind nm
    -- Fast `O(slots)` `Inhabited S` instance (`⟨S.fromBytes []⟩`, `O(1)` AST size!).
    let bBs := mkBVar 0
    let fromArgs := slots.map fun sl =>
      let slice :=
        if sl.off == 0 then c.mkTake (mkNatLit sl.bytes) bBs
        else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) bBs)
      match sl.kind with
      | .pad bits => mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
      | .data codec => mkCodecDecode c emitted codec slice
    let fromBytesTy := mkForall `bs .default c.listU8Ty sTy
    let fromBytesVal := mkLambda `bs .default c.listU8Ty (mkAppN mkC fromArgs)
    let fromBytesH := getMaxHeight (← getEnv) fromBytesVal + 1
    withCurrHeartbeats do
      addDecl (.defnDecl {
        name := fromBytesName, levelParams := [], type := fromBytesTy, value := fromBytesVal
        hints := .regular fromBytesH, safety := .safe
      }) (forceExpose := isPub)
    let lenThmName := sName ++ `toBytes_length
    withLocalDeclD `s sTy fun s => do
      let fieldVals := slots.map fun sl => mkApp (mkConst (sName ++ Name.mkSimple sl.name)) s
      let projVals := slots.mapIdx fun idx _ => Lean.Expr.proj sName idx s
      let info := buildBTreeInfo c emitted projVals tree
      let toBytesTy ← mkForallFVars #[s] c.listU8Ty
      let toBytesVal ← mkLambdaFVars #[s] info.expr
      let toBytesH := getMaxHeight (← getEnv) toBytesVal + 1
      withCurrHeartbeats do
        addDecl (.defnDecl {
          name := toBytesName, levelParams := [], type := toBytesTy, value := toBytesVal
          hints := .regular toBytesH, safety := .safe
        }) (forceExpose := isPub)
      let atName := sName ++ `At
      let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
      withLocalDeclD `a bv64Ty fun a => do
        let atBody ← mkAppM ``List.At #[mkApp toBytesC s, a]
        let atTy ← mkForallFVars #[s, a] mem64Ty
        let atVal ← mkLambdaFVars #[s, a] atBody
        withCurrHeartbeats do
          addDecl (.defnDecl {
            name := atName, levelParams := [], type := atTy, value := atVal
            hints := .abbrev, safety := .safe
          }) (forceExpose := isPub)
        setReducibleAttribute atName
      let bS := mkBVar 1
      let bV := mkBVar 0
      let baseProjs := slots.mapIdx fun j _ => Lean.Expr.proj sName j bS
      for idx in [:slots.size] do
        let sl := slots[idx]!
        if sl.isPad then continue
        let fTy := mkSlotTy emitted sl
        let setName := sName ++ Name.mkSimple ("set_" ++ sl.name)
        let setTy := mkForall `s .default sTy (mkForall `v .default fTy sTy)
        let setVal :=
          mkLambda `s .default sTy (mkLambda `v .default fTy (mkAppN mkC (baseProjs.set! idx bV)))
        let setH := getMaxHeight (← getEnv) setVal + 1
        withCurrHeartbeats do
          addDecl (.defnDecl {
            name := setName, levelParams := [], type := setTy, value := setVal
            hints := .regular setH, safety := .safe
          }) (forceExpose := isPub)
        if let .data (.nested subName) := sl.kind then
          let subInfo := emitted.get! subName
          let setOuterC := mkConst setName
          let subVal := projVals[idx]!
          for sp in subInfo.paths do
            if !sp.hasNamedSetter then continue
            let fullName := sl.name ++ "_" ++ sp.pathName
            let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName)
            withLocalDeclD `v sp.fieldTy fun v => do
              let updSub := mkApp2 (mkConst sp.setDef) subVal v
              let setTy ← mkForallFVars #[s, v] sTy
              let setVal ← mkLambdaFVars #[s, v] (mkApp2 setOuterC s updSub)
              let spSetH := getMaxHeight (← getEnv) setVal + 1
              withCurrHeartbeats do
                addDecl (.defnDecl {
                  name := spSetName, levelParams := [], type := setTy, value := setVal
                  hints := .regular spSetH, safety := .safe
                }) (forceExpose := isPub)
      let sBytes := mkApp toBytesC s
      let thmTy ← mkForallFVars #[s] (c.mkEqNat (c.mkLen sBytes) (mkNatLit totalSize))
      let thmVal ← mkLambdaFVars #[s] info.lenPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := lenThmName, levelParams := [], type := thmTy, value := thmVal
        }
      let hOuterLen := mkApp (mkConst lenThmName) s
      emitSlotSliceAndSetTheorems c emitted instMap addFcSimp spec sName isSingle isSmall
        s sBytes mkC toBytesC hOuterLen fieldVals info
    emitBijectionAndRegionTheorems c emitted sName totalSize slots tree
    emitCodecOverlayDecls c emitted spec sName isPub isSmall mkC
  -- 4. Emit `Inhabited` on small structs (for `C0Arr` of structs), bitfield & union overlays
  if isSmall then
    elabRecordCmd s!"noncomputable instance : Inhabited {sQ} := ⟨{sQ}.fromBytes []⟩"
  emitBitfieldAndOverlayCmds spec exposePfx grindSimpAttr
  let grindAttr := if isPub then "grind hom" else "local grind hom"
  let grindInjAttr := if isPub then "@[grind inj] " else "@[local grind inj] "
  elabRecordCmd <|
    s!"{grindInjAttr}theorem {sQ}.toBytes_injective : Function.Injective {sQ}.toBytes :=\n" ++
    s!"  fun _ _ h => {sQ}.toBytes_inj h"
  elabRecordCmd s!"attribute [{grindAttr}] {sQ}.toBytes_length"
  if isSingle then
    elabRecordCmd s!"attribute [{grindAttr}] {sQ}.toBytes_eq"
  let simpGrindAttr := if isPub then "simp, grind =" else "local simp, local grind ="
  for thmNm in codecSimpThms do
    let shortNm := q thmNm.getString!
    elabRecordCmd s!"attribute [{simpGrindAttr}] {sQ}.{shortNm}"
  return structInfo

private meta def findExistingStructName? (S : String) : CommandElabM (Option Name) := do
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
      throwError "c0_record_bytes!: existing '{S}' has no 'toBytes' helper (cannot reuse)"

/-- Elaborate record-to-bytes structures and theorems from C0 source `src`. -/
meta def elabC0RecordBytes (filter? : Option (List String)) (src : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let env ← match buildLayoutEnv tu with
    | .ok e => pure e
    | .error err => throwError err
  let tbl ← match collectRawStructs tu env with
    | .ok t => pure t
    | .error err => throwError "c0_record_bytes!: {err}"
  let mut emitted : Std.HashMap String EmittedStructInfo := {}
  match filter? with
  | some reqNames =>
    if reqNames.isEmpty then
      throwError "c0_record_bytes!: empty struct filter"
    let resolveReq (S : String) : String :=
      if let some c := tbl.typedefToCanon.get? S then c
      else if let some c := tbl.tagToCanon.get? S then c
      else if let some c := tbl.unionTagToCanon.get? S then c
      else S
    let canonReqs := reqNames.map resolveReq
    let reqSet : Std.HashSet String := canonReqs.foldl (·.insert ·) {}
    let stRef ← IO.mkRef
      (({} : Std.HashMap String StructSpec), (#[] : Array String),
       ({} : Std.HashSet String), ({} : Std.HashSet String))
    let rec visit : Nat → String → CommandElabM Unit
      | 0, S => throwError "c0_record_bytes!: struct dependency depth exceeded at '{S}'"
      | fuel + 1, S => do
        let (_, _, visiting, visited) ← stRef.get
        if visited.contains S then return
        if visiting.contains S then
          throwError "c0_record_bytes!: cyclic struct dependency involving '{S}'"
        let spec ← match buildStructSpec? env tbl S with
          | .ok sp => pure sp
          | .error err => throwError "c0_record_bytes!: struct '{S}': {err}"
        stRef.modify fun (sp, tp, vg, vd) => (sp, tp, vg.insert S, vd)
        for dep in spec.deps do
          visit fuel dep
        stRef.modify fun (sp, tp, vg, vd) =>
          (sp.insert S spec, tp.push S, vg.erase S, vd.insert S)
    for S in canonReqs do
      visit 256 S
    let (specs, topo, _, _) ← stRef.get
    for S in topo do
      let spec := specs.get! S
      if !reqSet.contains S then
        if let some existingName ← findExistingStructName? S then
          let instMap ← liftTermElabM (synthArraySlotInstances spec emitted)
          let info ← match buildStructInfo spec existingName emitted instMap with
            | .ok i => pure i
            | .error err => throwError "c0_record_bytes!: {err}"
          emitted := emitted.insert S info
          continue
      let info ← emitStructRecordBytes spec emitted
      emitted := emitted.insert S info
  | none =>
    if tbl.order.isEmpty then
      throwError "c0_record_bytes!: no struct definitions found"
    let stRef ← IO.mkRef
      (({} : Std.HashMap String (Option StructSpec)), (#[] : Array String),
       ({} : Std.HashSet String))
    let rec tryVisit : Nat → String → CommandElabM Bool
      | 0, _ => return false
      | fuel + 1, S => do
        let (specs, _, visiting) ← stRef.get
        if let some res := specs.get? S then return res.isSome
        if visiting.contains S then return false
        let .ok spec := buildStructSpec? env tbl S |
          stRef.modify fun (sp, tp, vg) => (sp.insert S none, tp, vg)
          return false
        stRef.modify fun (sp, tp, vg) => (sp, tp, vg.insert S)
        let mut ok := true
        for dep in spec.deps do
          if !(← tryVisit fuel dep) then ok := false
        if ok then
          stRef.modify fun (sp, tp, vg) => (sp.insert S (some spec), tp.push S, vg.erase S)
          return true
        else
          stRef.modify fun (sp, tp, vg) => (sp.insert S none, tp, vg.erase S)
          return false
    for S in tbl.order do
      discard <| tryVisit 256 S
    let (specs, topo, _) ← stRef.get
    if topo.isEmpty then
      throwError "c0_record_bytes!: no supported struct definitions found"
    for S in topo do
      let spec := (specs.get! S).get!
      let info ← emitStructRecordBytes spec emitted
      emitted := emitted.insert S info

/-- Elaborate both `c0_record_bytes!` and `c0_decl!` from a single combined C0 source string. -/
meta def elabC0DeclAndRecordBytes (modPrefix? : Option Name) (filter? : Option (List String))
    (src : String) (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true) : CommandElabM Unit := do
  elabC0RecordBytes filter? src
  elabC0Module modPrefix? src exits forceExpose registerShapes emitModule
    emitWf pruneInline flattenElseIf balancedSwitch

/-- Elaborate `c0_record_bytes!` directly from a registered `c0_header!` header name. -/
meta def elabC0HeaderRecordBytes (filter? : Option (List String)) (hdrName : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let some hdrSrc := hdrMap.get? hdrName
    | throwError "c0_header_record_bytes!: unknown C0 header '{hdrName}'"
  elabC0RecordBytes filter? hdrSrc

/-- `c0_record_bytes! [S1, S2] "<C0 source>"`: generate `toBytes`/`fromBytes` record views and
`@[fc_bytes]` / `[grind hom]` lemmas for C0 structs and unions. -/
syntax "c0_record_bytes! " ("[" ident,* "]")? str : command

/-- `c0_decl_and_record_bytes! [(opts)] [pfx] [S1, S2] "<C0 source>"`: elaborate both
`c0_record_bytes!` and `c0_decl!` from a single combined C0 source string. -/
syntax "c0_decl_and_record_bytes! " (c0DeclOpts)? (ident)? ("[" ident,* "]")? str : command

/-- `c0_header_record_bytes! [S1, S2] "<header.h>"`: generate record-to-bytes views and lemmas
directly from a registered `c0_header!` header. -/
syntax "c0_header_record_bytes! " ("[" ident,* "]")? str : command

elab_rules : command
  | `(c0_record_bytes! $[ [ $ss:ident,* ] ]? $src:str) =>
    elabC0RecordBytes (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
  | `(c0_decl_and_record_bytes! $[$opts:c0DeclOpts]? $[$pfx:ident]?
        $[ [ $ss:ident,* ] ]? $src:str) => do
    let cfg ← parseC0DeclOpts opts
    elabC0DeclAndRecordBytes (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
  | `(c0_header_record_bytes! $[ [ $ss:ident,* ] ]? $hdr:str) =>
    elabC0HeaderRecordBytes (ss.map fun xs => xs.getElems.toList.map (·.getId.toString))
      hdr.getString

end LeanQbe.T.Frontend.C0
