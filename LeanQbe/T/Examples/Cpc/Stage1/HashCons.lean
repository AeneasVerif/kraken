/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec

/-!
# CPC Stage-1 Linear DAG Hash-Consing & Sort-Checked Term Arena (`Cpc.Stage1.HashCons`)

`O(1)` amortized DAG interning for `CPC1` sorts, declared/bound symbols, arbitrary-width
canonical literals, and operator applications. Enforces Ruling 2 invariants on construction:
1. Strictly topological IDs (`child < self` for all composite sorts and term nodes).
2. Intrinsic bottom-up sort checking (`typeOf`) on every node.
3. Canonical `u64` limb encodings (`INT_POS`/`INT_NEG` with nonzero top limb and `0` limbs
   for `0`; `BV_LIT` with `ceil(w / 64)` limbs and clear high bits; `STR_LIT` code points).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Maximum BitVec bit-width permitted by Ruling 2 (`1 ≤ w < 2^28`). -/
public def maxBvWidth : Nat := Wire.maxBvWidth - 1

namespace Stage1Wire

/-- `CPC1` 16-byte `Sort` record `kind` codes (canonical `Cpc.Wire.SortKind`). -/
public def sortKindBool : UInt32 := Wire.SortKind.bool.toUInt32
public def sortKindInt : UInt32 := Wire.SortKind.int.toUInt32
public def sortKindReal : UInt32 := Wire.SortKind.real.toUInt32
public def sortKindBv : UInt32 := Wire.SortKind.bv.toUInt32
public def sortKindArray : UInt32 := Wire.SortKind.array.toUInt32
public def sortKindUsort : UInt32 := Wire.SortKind.usort.toUInt32
public def sortKindSeq : UInt32 := Wire.SortKind.seq.toUInt32
public def sortKindChar : UInt32 := Wire.SortKind.char.toUInt32
public def sortKindReglan : UInt32 := Wire.SortKind.reglan.toUInt32
public def sortKindDt : UInt32 := Wire.SortKind.dt.toUInt32

/-- `CPC1` 16-byte `Symbol` record `kind` codes (canonical `Cpc.Wire.SymKind`). -/
public def symKindFun : UInt32 := Wire.SymKind.funSym.toUInt8.toUInt32
public def symKindVar : UInt32 := Wire.SymKind.varSym.toUInt8.toUInt32
public def symKindCtor : UInt32 := Wire.SymKind.ctorSym.toUInt8.toUInt32
public def symKindSel : UInt32 := Wire.SymKind.selSym.toUInt8.toUInt32

/-- `CPC1` 16-byte `Node` record arity codes (canonical `Cpc.Wire.ArityCode`). -/
public def arInline0 : UInt32 := Wire.ArityCode.inline0.toUInt16.toUInt32
public def arInline1 : UInt32 := Wire.ArityCode.inline1.toUInt16.toUInt32
public def arInline2 : UInt32 := Wire.ArityCode.inline2.toUInt16.toUInt32
public def arPooled : UInt32 := Wire.ArityCode.pooled.toUInt16.toUInt32
public def arLiteral : UInt32 := Wire.ArityCode.literal.toUInt16.toUInt32
public def arSymRef : UInt32 := Wire.ArityCode.symRef.toUInt16.toUInt32
public def arSymApp : UInt32 := Wire.ArityCode.symApp.toUInt16.toUInt32

end Stage1Wire

/-- Canonical sort key in the `Stage1` DAG arena (mirrors Ruling 2 `Sort` record fields). -/
public inductive SortDesc where
  | bool
  | int
  | real
  | bv (width : UInt32)
  | array (idxSort elemSort : UInt32)
  | usort (ordinal : UInt32)
  | seq (elemSort : UInt32)
  | char
  | reglan
  | dt (ordinal : UInt32)
  deriving BEq, Hashable, Repr, Inhabited

namespace SortDesc

/-- Encode `(kind, a, b)` words `(w1, w2, w3)` of a 16-byte `CPC1` `Sort` record. -/
public def toWords : SortDesc → UInt32 × UInt32 × UInt32
  | .bool => (Stage1Wire.sortKindBool, 0, 0)
  | .int => (Stage1Wire.sortKindInt, 0, 0)
  | .real => (Stage1Wire.sortKindReal, 0, 0)
  | .bv w => (Stage1Wire.sortKindBv, w, 0)
  | .array a b => (Stage1Wire.sortKindArray, a, b)
  | .usort ord => (Stage1Wire.sortKindUsort, ord, 0)
  | .seq a => (Stage1Wire.sortKindSeq, a, 0)
  | .char => (Stage1Wire.sortKindChar, 0, 0)
  | .reglan => (Stage1Wire.sortKindReglan, 0, 0)
  | .dt ord => (Stage1Wire.sortKindDt, ord, 0)

/-- Decode `(kind, a, b)` words `(w1, w2, w3)` of a 16-byte `CPC1` `Sort` record. -/
public def ofWords? (kind a b : UInt32) : Option SortDesc :=
  if kind == Stage1Wire.sortKindBool && a == 0 && b == 0 then some .bool
  else if kind == Stage1Wire.sortKindInt && a == 0 && b == 0 then some .int
  else if kind == Stage1Wire.sortKindReal && a == 0 && b == 0 then some .real
  else if kind == Stage1Wire.sortKindBv && 1 ≤ a.toNat && a.toNat ≤ maxBvWidth && b == 0 then
    some (.bv a)
  else if kind == Stage1Wire.sortKindArray then some (.array a b)
  else if kind == Stage1Wire.sortKindUsort && b == 0 then some (.usort a)
  else if kind == Stage1Wire.sortKindSeq && b == 0 then some (.seq a)
  else if kind == Stage1Wire.sortKindChar && a == 0 && b == 0 then some .char
  else if kind == Stage1Wire.sortKindReglan && a == 0 && b == 0 then some .reglan
  else if kind == Stage1Wire.sortKindDt && b == 0 then some (.dt a)
  else none

/-- Immediate child `SortId`s referenced by a composite sort. -/
public def childSorts : SortDesc → Array UInt32
  | .array a b => #[a, b]
  | .seq a => #[a]
  | _ => #[]

end SortDesc

/-- `CPC1` node operator tag (`op` in low 16 bits of `Node.w2`). Grouped by theory so
integration with `Wire.Opcodes` is a direct 1-to-1 constant alias. -/
public inductive NodeOp where
  -- Core, symbols & literals (0x00..0x1F)
  | symRef
  | symApp
  | boolTrue
  | boolFalse
  | intPos
  | intNeg
  | ratPos
  | ratNeg
  | bvLit
  | strLit
  | charLit
  | not
  | and
  | or
  | xor
  | implies
  | eq
  | distinct
  | ite
  -- Int & Real arithmetic (0x20..0x3F)
  | neg
  | add
  | sub
  | mul
  | intDiv
  | intMod
  | intDivTotal
  | intModTotal
  | realDiv
  | realDivTotal
  | abs
  | lt
  | le
  | gt
  | ge
  | toReal
  | toInt
  | isInt
  | intDivisible
  | intPow2
  | intLog2
  | intIsPow2
  | intDivByZero
  | intModByZero
  -- BitVectors (0x40..0x6F)
  | atBv
  | bvSize
  | bvNot
  | bvNeg
  | bvAnd
  | bvOr
  | bvXor
  | bvNand
  | bvNor
  | bvXnor
  | bvAdd
  | bvSub
  | bvMul
  | bvUdiv
  | bvUrem
  | bvSdiv
  | bvSrem
  | bvSmod
  | bvShl
  | bvLshr
  | bvAshr
  | bvComp
  | bvConcat
  | bvIte
  | bvUlt
  | bvUle
  | bvUgt
  | bvUge
  | bvSlt
  | bvSle
  | bvSgt
  | bvSge
  | bvUaddo
  | bvSaddo
  | bvUsubo
  | bvSsubo
  | bvUmulo
  | bvSmulo
  | bvSdivo
  | bvNego
  | bvExtract
  | bvZeroExt
  | bvSignExt
  | bvRepeat
  | bvRotateLeft
  | bvRotateRight
  | intToBv
  | ubvToInt
  | sbvToInt
  -- Arrays (0x70..0x7F)
  | select
  | store
  | arrayConst
  | arrayDeqDiff
  -- Sequences & Strings (0x80..0x9F)
  | seqEmpty
  | seqUnit
  | seqLen
  | seqConcat
  | seqAt
  | seqNth
  | seqExtract
  | seqReplace
  | seqReplaceAll
  | seqIndexof
  | seqContains
  | seqPrefixOf
  | seqSuffixOf
  | seqRev
  | seqUpdate
  | strLt
  | strLe
  | strToCode
  | strFromCode
  | strToInt
  | strFromInt
  | strIsDigit
  | strToLower
  | strToUpper
  -- Skolems & Binders (0xA0..0xAF)
  | purify
  | forallB
  | existsB
  | lambdaB
  deriving BEq, Hashable, Repr, Inhabited

namespace NodeOp

/-- Canonical `Cpc.Wire.NodeOp` wire code (`u16` widened to `UInt32`), disambiguating
Int vs Real arithmetic operators by `isReal` (eliminating `Stage1` vs `Wire.Opcodes` drift). -/
public def toWireCode (op : NodeOp) (isReal : Bool := false) : UInt32 :=
  match op with
  | .symRef => Wire.NodeOp.symRef.toUInt16.toUInt32
  | .symApp => Wire.NodeOp.symApp.toUInt16.toUInt32
  | .boolTrue => Wire.NodeOp.boolTrue.toUInt16.toUInt32
  | .boolFalse => Wire.NodeOp.boolFalse.toUInt16.toUInt32
  | .intPos => Wire.NodeOp.intPos.toUInt16.toUInt32
  | .intNeg => Wire.NodeOp.intNeg.toUInt16.toUInt32
  | .ratPos | .ratNeg => Wire.NodeOp.realLit.toUInt16.toUInt32
  | .bvLit => Wire.NodeOp.bvLit.toUInt16.toUInt32
  | .strLit => Wire.NodeOp.strLit.toUInt16.toUInt32
  | .not => Wire.NodeOp.not.toUInt16.toUInt32
  | .and => Wire.NodeOp.and.toUInt16.toUInt32
  | .or => Wire.NodeOp.or.toUInt16.toUInt32
  | .xor => Wire.NodeOp.xor.toUInt16.toUInt32
  | .implies => Wire.NodeOp.implies.toUInt16.toUInt32
  | .eq => Wire.NodeOp.eq.toUInt16.toUInt32
  | .distinct => Wire.NodeOp.distinct.toUInt16.toUInt32
  | .ite => Wire.NodeOp.ite.toUInt16.toUInt32
  | .neg => (if isReal then Wire.NodeOp.realNegOp else Wire.NodeOp.intNegOp).toUInt16.toUInt32
  | .abs => (if isReal then Wire.NodeOp.realAbs else Wire.NodeOp.intAbs).toUInt16.toUInt32
  | .add => (if isReal then Wire.NodeOp.realAdd else Wire.NodeOp.intAdd).toUInt16.toUInt32
  | .sub => (if isReal then Wire.NodeOp.realSub else Wire.NodeOp.intSub).toUInt16.toUInt32
  | .mul => (if isReal then Wire.NodeOp.realMul else Wire.NodeOp.intMul).toUInt16.toUInt32
  | .intDiv => Wire.NodeOp.intDiv.toUInt16.toUInt32
  | .intMod => Wire.NodeOp.intMod.toUInt16.toUInt32
  | .intDivTotal => Wire.NodeOp.intDivTotal.toUInt16.toUInt32
  | .intModTotal => Wire.NodeOp.intModTotal.toUInt16.toUInt32
  | .realDiv => Wire.NodeOp.realDiv.toUInt16.toUInt32
  | .realDivTotal => Wire.NodeOp.realDivTotal.toUInt16.toUInt32
  | .lt => (if isReal then Wire.NodeOp.realLt else Wire.NodeOp.intLt).toUInt16.toUInt32
  | .le => (if isReal then Wire.NodeOp.realLe else Wire.NodeOp.intLe).toUInt16.toUInt32
  | .gt => (if isReal then Wire.NodeOp.realGt else Wire.NodeOp.intGt).toUInt16.toUInt32
  | .ge => (if isReal then Wire.NodeOp.realGe else Wire.NodeOp.intGe).toUInt16.toUInt32
  | .toReal => Wire.NodeOp.toReal.toUInt16.toUInt32
  | .toInt => Wire.NodeOp.toInt.toUInt16.toUInt32
  | .isInt => Wire.NodeOp.isInt.toUInt16.toUInt32
  | .intPow2 => Wire.NodeOp.intPow2.toUInt16.toUInt32
  | .intLog2 => Wire.NodeOp.intLog2.toUInt16.toUInt32
  | .intIsPow2 => Wire.NodeOp.intIsPow2.toUInt16.toUInt32
  | .intDivByZero => Wire.NodeOp.intDivByZero.toUInt16.toUInt32
  | .intModByZero => Wire.NodeOp.modByZero.toUInt16.toUInt32
  | .bvSize => Wire.NodeOp.bvSize.toUInt16.toUInt32
  | .bvNot => Wire.NodeOp.bvnot.toUInt16.toUInt32
  | .bvNeg => Wire.NodeOp.bvneg.toUInt16.toUInt32
  | .bvAnd => Wire.NodeOp.bvand.toUInt16.toUInt32
  | .bvOr => Wire.NodeOp.bvor.toUInt16.toUInt32
  | .bvXor => Wire.NodeOp.bvxor.toUInt16.toUInt32
  | .bvNand => Wire.NodeOp.bvnand.toUInt16.toUInt32
  | .bvNor => Wire.NodeOp.bvnor.toUInt16.toUInt32
  | .bvXnor => Wire.NodeOp.bvxnor.toUInt16.toUInt32
  | .bvAdd => Wire.NodeOp.bvadd.toUInt16.toUInt32
  | .bvSub => Wire.NodeOp.bvsub.toUInt16.toUInt32
  | .bvMul => Wire.NodeOp.bvmul.toUInt16.toUInt32
  | .bvUdiv => Wire.NodeOp.bvudiv.toUInt16.toUInt32
  | .bvUrem => Wire.NodeOp.bvurem.toUInt16.toUInt32
  | .bvSdiv => Wire.NodeOp.bvsdiv.toUInt16.toUInt32
  | .bvSrem => Wire.NodeOp.bvsrem.toUInt16.toUInt32
  | .bvSmod => Wire.NodeOp.bvsmod.toUInt16.toUInt32
  | .bvShl => Wire.NodeOp.bvshl.toUInt16.toUInt32
  | .bvLshr => Wire.NodeOp.bvlshr.toUInt16.toUInt32
  | .bvAshr => Wire.NodeOp.bvashr.toUInt16.toUInt32
  | .bvComp => Wire.NodeOp.bvcomp.toUInt16.toUInt32
  | .bvConcat => Wire.NodeOp.bvconcat.toUInt16.toUInt32
  | .bvUlt => Wire.NodeOp.bvult.toUInt16.toUInt32
  | .bvUle => Wire.NodeOp.bvule.toUInt16.toUInt32
  | .bvUgt => Wire.NodeOp.bvugt.toUInt16.toUInt32
  | .bvUge => Wire.NodeOp.bvuge.toUInt16.toUInt32
  | .bvSlt => Wire.NodeOp.bvslt.toUInt16.toUInt32
  | .bvSle => Wire.NodeOp.bvsle.toUInt16.toUInt32
  | .bvSgt => Wire.NodeOp.bvsgt.toUInt16.toUInt32
  | .bvSge => Wire.NodeOp.bvsge.toUInt16.toUInt32
  | .bvUaddo => Wire.NodeOp.bvuaddo.toUInt16.toUInt32
  | .bvSaddo => Wire.NodeOp.bvsaddo.toUInt16.toUInt32
  | .bvUsubo => Wire.NodeOp.bvusubo.toUInt16.toUInt32
  | .bvSsubo => Wire.NodeOp.bvssubo.toUInt16.toUInt32
  | .bvUmulo => Wire.NodeOp.bvumulo.toUInt16.toUInt32
  | .bvSmulo => Wire.NodeOp.bvsmulo.toUInt16.toUInt32
  | .bvSdivo => Wire.NodeOp.bvsdivo.toUInt16.toUInt32
  | .bvNego => Wire.NodeOp.bvnego.toUInt16.toUInt32
  | .bvExtract => Wire.NodeOp.bvextract.toUInt16.toUInt32
  | .bvZeroExt => Wire.NodeOp.bvZeroExtend.toUInt16.toUInt32
  | .bvSignExt => Wire.NodeOp.bvSignExtend.toUInt16.toUInt32
  | .bvRepeat => Wire.NodeOp.bvRepeat.toUInt16.toUInt32
  | .bvRotateLeft => Wire.NodeOp.bvRotateLeft.toUInt16.toUInt32
  | .bvRotateRight => Wire.NodeOp.bvRotateRight.toUInt16.toUInt32
  | .intToBv => Wire.NodeOp.intToBv.toUInt16.toUInt32
  | .ubvToInt => Wire.NodeOp.ubvToInt.toUInt16.toUInt32
  | .sbvToInt => Wire.NodeOp.sbvToInt.toUInt16.toUInt32
  | .select => Wire.NodeOp.arraySelect.toUInt16.toUInt32
  | .store => Wire.NodeOp.arrayStore.toUInt16.toUInt32
  | .arrayConst => Wire.NodeOp.arrayConst.toUInt16.toUInt32
  | .arrayDeqDiff => Wire.NodeOp.arrayDeqDiff.toUInt16.toUInt32
  | .seqEmpty => Wire.NodeOp.seqEmpty.toUInt16.toUInt32
  | .seqUnit => Wire.NodeOp.seqUnit.toUInt16.toUInt32
  | .seqLen => Wire.NodeOp.seqLen.toUInt16.toUInt32
  | .seqConcat => Wire.NodeOp.seqConcat.toUInt16.toUInt32
  | .seqAt => Wire.NodeOp.seqAt.toUInt16.toUInt32
  | .seqNth => Wire.NodeOp.seqNth.toUInt16.toUInt32
  | .seqExtract => Wire.NodeOp.seqExtract.toUInt16.toUInt32
  | .seqReplace => Wire.NodeOp.seqReplace.toUInt16.toUInt32
  | .seqReplaceAll => Wire.NodeOp.seqReplaceAll.toUInt16.toUInt32
  | .seqIndexof => Wire.NodeOp.seqIndexOf.toUInt16.toUInt32
  | .seqContains => Wire.NodeOp.seqContains.toUInt16.toUInt32
  | .seqPrefixOf => Wire.NodeOp.seqPrefixOf.toUInt16.toUInt32
  | .seqSuffixOf => Wire.NodeOp.seqSuffixOf.toUInt16.toUInt32
  | .seqRev => Wire.NodeOp.seqRev.toUInt16.toUInt32
  | .seqUpdate => Wire.NodeOp.seqUpdate.toUInt16.toUInt32
  | .strLt => Wire.NodeOp.strLt.toUInt16.toUInt32
  | .strLe => Wire.NodeOp.strLe.toUInt16.toUInt32
  | .strToCode => Wire.NodeOp.strToCode.toUInt16.toUInt32
  | .strFromCode => Wire.NodeOp.strFromCode.toUInt16.toUInt32
  | .strToInt => Wire.NodeOp.strToInt.toUInt16.toUInt32
  | .strFromInt => Wire.NodeOp.strFromInt.toUInt16.toUInt32
  | .strIsDigit => Wire.NodeOp.strIsDigit.toUInt16.toUInt32
  | .strToLower => Wire.NodeOp.strToLower.toUInt16.toUInt32
  | .strToUpper => Wire.NodeOp.strToUpper.toUInt16.toUInt32
  | .purify => Wire.NodeOp.purify.toUInt16.toUInt32
  | .forallB => Wire.NodeOp.forallOp.toUInt16.toUInt32
  | .existsB => Wire.NodeOp.existsOp.toUInt16.toUInt32
  | .lambdaB => Wire.NodeOp.lambdaOp.toUInt16.toUInt32
  -- Stage-1 surface-only ops outside Phase-0 `Wire.NodeOp` (non-colliding high block)
  | .charLit => 0x00F0
  | .intDivisible => 0x00F1
  | .atBv => 0x00F2
  | .bvIte => 0x00F3

/-- Canonical wire opcode (`< 0x10000`) for `NodeOp` (defaults to Int for polymorphic arith). -/
public def toCode (op : NodeOp) : UInt32 :=
  op.toWireCode false

end NodeOp

/-- Symbol entry stored in `DagArena`. -/
public structure RawSymRec where
  name : String
  kind : UInt32
  argSorts : Array UInt32
  resSort : UInt32
  inProbDecl : Bool := false
  deriving BEq, Repr, Inhabited

/-- Structural payload of a DAG node prior to `PROB`/`CERT` pool & limb layout. -/
public inductive NodePayload where
  | inline0
  | inline1 (c0 : UInt32)
  | inline2 (c0 c1 : UInt32)
  | pooled (children : Array UInt32)
  | literal (limbs : Array UInt64)
  | symRef (symId : UInt32)
  | symApp (symId : UInt32) (args : Array UInt32)
  deriving BEq, Hashable, Repr, Inhabited

namespace NodePayload

/-- Ruling 2 arity code `ar` (`0..6`) for this `NodePayload`. -/
public def arityCode : NodePayload → UInt32
  | .inline0 => Stage1Wire.arInline0
  | .inline1 _ => Stage1Wire.arInline1
  | .inline2 _ _ => Stage1Wire.arInline2
  | .pooled _ => Stage1Wire.arPooled
  | .literal _ => Stage1Wire.arLiteral
  | .symRef _ => Stage1Wire.arSymRef
  | .symApp _ _ => Stage1Wire.arSymApp

/-- Direct child `TermId`s referenced by this `NodePayload`. -/
public def children : NodePayload → Array UInt32
  | .inline0 | .literal _ | .symRef _ => #[]
  | .inline1 c0 => #[c0]
  | .inline2 c0 c1 => #[c0, c1]
  | .pooled cs => cs
  | .symApp _ args => args

end NodePayload

/-- Canonical hash-cons key uniquely identifying a typed DAG node. -/
public structure NodeKey where
  op : NodeOp
  sortId : UInt32
  payload : NodePayload
  deriving BEq, Hashable, Repr, Inhabited

/-- Convert a non-negative `Nat` magnitude to canonical little-endian `u64` limbs (`0` -> `#[]`,
`n > 0` -> limbs with nonzero top limb). -/
public partial def natToLimbsLE (n : Nat) : Array UInt64 :=
  if n == 0 then
    #[]
  else
    let rec loop (cur : Nat) (acc : Array UInt64) : Array UInt64 :=
      if cur == 0 then acc
      else loop (cur >>> 64) (acc.push (cur &&& 0xFFFFFFFFFFFFFFFF).toUInt64)
    loop n #[]

/-- Reconstruct a `Nat` from little-endian `u64` limbs. -/
public def limbsLEToNat (limbs : Array UInt64) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  for limb in limbs do
    acc := acc + (limb.toNat <<< shift)
    shift := shift + 64
  return acc

/-- Encode a BitVec value `val < 2^width` into `ceil(width / 64)` little-endian `u64` limbs. -/
public def bvNatToLimbsLE (width val : Nat) : Array UInt64 := Id.run do
  let nLimbs := (width + 63) / 64
  let mut cur := val
  let mut out : Array UInt64 := Array.emptyWithCapacity nLimbs
  for _ in [0:nLimbs] do
    out := out.push (cur &&& 0xFFFFFFFFFFFFFFFF).toUInt64
    cur := cur >>> 64
  return out

/-- Hash-consed DAG arena used during Stage-1 parsing and lowering. -/
public structure DagArena where
  sorts : Array SortDesc := #[]
  sortMap : Std.HashMap SortDesc UInt32 := {}
  probDeclSorts : Array UInt32 := #[]
  syms : Array RawSymRec := #[]
  nodes : Array NodeKey := #[]
  nodeMap : Std.HashMap NodeKey UInt32 := {}
  deriving Inhabited

namespace DagArena

/-- Intern a `SortDesc`, assigning a topological `SortId` on first sight. -/
public def internSort (a : DagArena) (sd : SortDesc) : DagArena × UInt32 :=
  match a.sortMap[sd]? with
  | some sid => (a, sid)
  | none =>
    let sid := a.sorts.size.toUInt32
    ({ a with sorts := a.sorts.push sd, sortMap := a.sortMap.insert sd sid }, sid)

/-- Mark a `SortId` as explicitly declared in the problem preamble (`declare-sort`). -/
public def markProbSort (a : DagArena) (sid : UInt32) : DagArena :=
  { a with probDeclSorts := a.probDeclSorts.push sid }

/-- Look up the `SortDesc` for `sid`. -/
public def sortDesc? (a : DagArena) (sid : UInt32) : Option SortDesc :=
  a.sorts[sid.toNat]?

/-- Look up the `SortId` of an already-interned node `tid`. -/
public def nodeSort? (a : DagArena) (tid : UInt32) : Option UInt32 :=
  (a.nodes[tid.toNat]?).map (·.sortId)

/-- Extract the non-negative `Nat` value of an `INT_POS` literal node, if `tid` is one. -/
public def nonNegIntLit? (a : DagArena) (tid : UInt32) : Option Nat :=
  match a.nodes[tid.toNat]? with
  | some { op := .intPos, payload := .literal limbs, .. } => some (limbsLEToNat limbs)
  | _ => none

/-- Extract the `Bool` constant value of `boolTrue` / `boolFalse`, if `tid` is one. -/
public def boolLit? (a : DagArena) (tid : UInt32) : Option Bool :=
  match a.nodes[tid.toNat]? with
  | some { op := .boolTrue, payload := .inline0, .. } => some true
  | some { op := .boolFalse, payload := .inline0, .. } => some false
  | _ => none

/-- Append a declared or bound symbol (`FUN` or `VAR`), returning its raw `SymId`. -/
public def addSym (a : DagArena) (rec : RawSymRec) : DagArena × UInt32 :=
  let symId := a.syms.size.toUInt32
  ({ a with syms := a.syms.push rec }, symId)

/-- Intern an arbitrary pre-validated `NodeKey` in `O(1)` amortized time. -/
public def internKey (a : DagArena) (k : NodeKey) : DagArena × UInt32 :=
  match a.nodeMap[k]? with
  | some tid => (a, tid)
  | none =>
    let tid := a.nodes.size.toUInt32
    ({ a with nodes := a.nodes.push k, nodeMap := a.nodeMap.insert k tid }, tid)

/-- Intern `true` or `false` (`BOOL` sort). -/
public def internBoolLit (a : DagArena) (b : Bool) : DagArena × UInt32 :=
  let (a, boolSid) := a.internSort .bool
  let op : NodeOp := if b then .boolTrue else .boolFalse
  a.internKey { op, sortId := boolSid, payload := .inline0 }

/-- Intern a signed arbitrary-precision `Int` literal (`INT` sort). -/
public def internIntLit (a : DagArena) (z : Int) : DagArena × UInt32 :=
  let (a, intSid) := a.internSort .int
  match z with
  | .ofNat n =>
    a.internKey { op := .intPos, sortId := intSid, payload := .literal (natToLimbsLE n) }
  | .negSucc k =>
    a.internKey { op := .intNeg, sortId := intSid, payload := .literal (natToLimbsLE (k + 1)) }

/-- Intern a signed rational literal `(-1)^neg * (numMag / denMag)` (`REAL` sort) using
canonical `Cpc.Wire.ratToLimbsLE?` (`[sign | (pLen << 1)] ++ pLimbs ++ qLimbs`). -/
public def internRatLit (a : DagArena) (isNeg : Bool) (numMag denMag : Nat) :
    Except String (DagArena × UInt32) := do
  if denMag == 0 then
    throw "rational literal cannot have zero denominator"
  let (a, realSid) := a.internSort .real
  let signedNum : Int := if isNeg then -(Int.ofNat numMag) else Int.ofNat numMag
  let some limbsL := Wire.ratToLimbsLE? (mkRat signedNum denMag)
    | throw "rational literal numerator limb count exceeds wire bound"
  let limbs := limbsL.toArray
  let op : NodeOp := if isNeg && !limbs.isEmpty then .ratNeg else .ratPos
  return a.internKey { op, sortId := realSid, payload := .literal limbs }

/-- Intern a BitVec literal of width `1 ≤ width ≤ maxBvWidth` and `val < 2^width`. -/
public def internBvLit (a : DagArena) (width val : Nat) :
    Except String (DagArena × UInt32) := do
  if width == 0 || width > maxBvWidth then
    throw s!"BitVec literal width out of range [1, {maxBvWidth}]: {width}"
  if val ≥ (1 <<< width) then
    throw s!"BitVec literal value out of range for width {width}"
  let (a, bvSid) := a.internSort (.bv width.toUInt32)
  let limbs := bvNatToLimbsLE width val
  return a.internKey { op := .bvLit, sortId := bvSid, payload := .literal limbs }

/-- Intern a String literal (`SEQ(CHAR)` sort) from validated scalar values `< 0x30000`. -/
public def internStrLit (a : DagArena) (chars : Array UInt32) : DagArena × UInt32 :=
  let (a, charSid) := a.internSort .char
  let (a, strSid) := a.internSort (.seq charSid)
  let limbs := chars.map (·.toUInt64)
  a.internKey { op := .strLit, sortId := strSid, payload := .literal limbs }

/-- Intern a single character constant `(_ char #x...)` (`CHAR` sort). -/
public def internCharLit (a : DagArena) (cp : UInt32) :
    Except String (DagArena × UInt32) := do
  if cp.toNat ≥ 0x30000 then
    throw s!"character literal code point out of SMT-LIB range: {cp}"
  let (a, charSid) := a.internSort .char
  return a.internKey { op := .charLit, sortId := charSid, payload := .literal #[cp.toUInt64] }

/-- Intern a 0-arity symbol reference (`FUN` constant or `VAR` variable). -/
public def internSymRef (a : DagArena) (symId : UInt32) :
    Except String (DagArena × UInt32) := do
  let some sym := a.syms[symId.toNat]?
    | throw s!"unknown symbol id {symId}"
  if !sym.argSorts.isEmpty then
    throw s!"function symbol '{sym.name}' expects {sym.argSorts.size} arguments, got 0"
  return a.internKey { op := .symRef, sortId := sym.resSort, payload := .symRef symId }

/-- Intern a `k`-ary (`k ≥ 1`) uninterpreted function application `(f a_1 ... a_k)`. -/
public def internSymApp (a : DagArena) (symId : UInt32) (args : Array UInt32) :
    Except String (DagArena × UInt32) := do
  let some sym := a.syms[symId.toNat]?
    | throw s!"unknown symbol id {symId}"
  if args.isEmpty then
    internSymRef a symId
  else
    if args.size != sym.argSorts.size then
      throw s!"symbol '{sym.name}' expects {sym.argSorts.size} arguments, got {args.size}"
    for i in [0:args.size] do
      let argTid := args[i]!
      let some gotSid := a.nodeSort? argTid
        | throw s!"invalid child TermId {argTid}"
      if gotSid != sym.argSorts[i]! then
        throw s!"argument {i} of '{sym.name}' sort mismatch"
    return a.internKey { op := .symApp, sortId := sym.resSort, payload := .symApp symId args }

end DagArena

/-- Build the inline/pooled `NodePayload` from a flat array of child `TermId`s. -/
public def mkOpPayload (children : Array UInt32) : NodePayload :=
  if children.size == 0 then
    .inline0
  else if children.size == 1 then
    .inline1 children[0]!
  else if children.size == 2 then
    .inline2 children[0]! children[1]!
  else
    .pooled children

private def expectAllSameSort (sids : Array UInt32) (label : String) :
    Except String UInt32 := do
  if sids.isEmpty then
    throw s!"'{label}' requires at least 1 argument"
  let s0 := sids[0]!
  for i in [1:sids.size] do
    if sids[i]! != s0 then
      throw s!"'{label}' requires uniform argument sorts"
  return s0

private def expectArity {α : Type} (children : Array α) (want : Nat) (label : String) :
    Except String Unit := do
  if children.size != want then
    throw s!"'{label}' expects {want} argument(s), got {children.size}"

private def expectMinArity {α : Type} (children : Array α) (minWant : Nat) (label : String) :
    Except String Unit := do
  if children.size < minWant then
    throw s!"'{label}' expects at least {minWant} argument(s), got {children.size}"

private def expectBvSort (a : DagArena) (sid : UInt32) (label : String) :
    Except String Nat := do
  match a.sortDesc? sid with
  | some (.bv w) => return w.toNat
  | _ => throw s!"'{label}' expects a BitVec argument"

private def expectSeqElemSort (a : DagArena) (sid : UInt32) (label : String) :
    Except String UInt32 := do
  match a.sortDesc? sid with
  | some (.seq elem) => return elem
  | _ => throw s!"'{label}' expects a Seq/String argument"

private def inferCoreAndArithSort (a : DagArena) (op : NodeOp)
    (children : Array UInt32) (childSids : Array UInt32) :
    Except String (Option (DagArena × UInt32)) := do
  let (a, boolSid) := a.internSort .bool
  let (a, intSid) := a.internSort .int
  let (a, realSid) := a.internSort .real
  match op with
  | .not =>
    expectArity children 1 "not"
    if childSids[0]! != boolSid then throw "'not' expects Bool"
    return some (a, boolSid)
  | .and | .or | .xor =>
    expectMinArity children 2 "bool-nary"
    let s ← expectAllSameSort childSids "bool-nary"
    if s != boolSid then throw "boolean connective expects Bool arguments"
    return some (a, boolSid)
  | .implies =>
    expectArity children 2 "=>"
    if childSids[0]! != boolSid || childSids[1]! != boolSid then
      throw "'=>' expects two Bool arguments"
    return some (a, boolSid)
  | .eq | .distinct =>
    expectMinArity children 2 "eq/distinct"
    let _ ← expectAllSameSort childSids "eq/distinct"
    return some (a, boolSid)
  | .ite =>
    expectArity children 3 "ite"
    if childSids[0]! != boolSid then throw "'ite' condition must be Bool"
    if childSids[1]! != childSids[2]! then throw "'ite' branch sorts differ"
    return some (a, childSids[1]!)
  | .neg | .abs =>
    expectArity children 1 "neg/abs"
    let s := childSids[0]!
    if s != intSid && s != realSid then throw "unary arithmetic expects Int or Real"
    return some (a, s)
  | .add | .mul =>
    expectMinArity children 2 "add/mul"
    let s ← expectAllSameSort childSids "add/mul"
    if s != intSid && s != realSid then throw "'+'/'*' expects Int or Real"
    return some (a, s)
  | .sub =>
    expectArity children 2 "-"
    let s ← expectAllSameSort childSids "-"
    if s != intSid && s != realSid then throw "'-' expects Int or Real"
    return some (a, s)
  | .intDiv | .intMod | .intDivTotal | .intModTotal =>
    expectArity children 2 "div/mod"
    if childSids[0]! != intSid || childSids[1]! != intSid then
      throw "integer div/mod expects Int arguments"
    return some (a, intSid)
  | .realDiv | .realDivTotal =>
    expectArity children 2 "/"
    if childSids[0]! != realSid || childSids[1]! != realSid then
      throw "real '/' expects Real arguments"
    return some (a, realSid)
  | .lt | .le | .gt | .ge =>
    expectArity children 2 "arith-cmp"
    let s ← expectAllSameSort childSids "arith-cmp"
    if s != intSid && s != realSid then throw "arithmetic comparison expects Int or Real"
    return some (a, boolSid)
  | .toReal =>
    expectArity children 1 "to_real"
    if childSids[0]! != intSid then throw "'to_real' expects Int"
    return some (a, realSid)
  | .toInt =>
    expectArity children 1 "to_int"
    if childSids[0]! != realSid then throw "'to_int' expects Real"
    return some (a, intSid)
  | .isInt =>
    expectArity children 1 "is_int"
    if childSids[0]! != realSid then throw "'is_int' expects Real"
    return some (a, boolSid)
  | .intDivisible =>
    expectArity children 2 "divisible"
    let some n := a.nonNegIntLit? children[0]!
      | throw "'divisible' expects a positive numeral index"
    if n == 0 || childSids[1]! != intSid then
      throw "'divisible' requires positive divisor and Int argument"
    return some (a, boolSid)
  | .intPow2 | .intLog2 | .intDivByZero | .intModByZero =>
    expectArity children 1 "int-unop"
    if childSids[0]! != intSid then throw "integer unary operator expects Int"
    return some (a, intSid)
  | .intIsPow2 =>
    expectArity children 1 "int.ispow2"
    if childSids[0]! != intSid then throw "'int.ispow2' expects Int"
    return some (a, boolSid)
  | _ => return none

private def inferBvSort (a : DagArena) (op : NodeOp)
    (children : Array UInt32) (childSids : Array UInt32) :
    Except String (Option (DagArena × UInt32)) := do
  let (a, boolSid) := a.internSort .bool
  let (a, intSid) := a.internSort .int
  match op with
  | .atBv =>
    expectArity children 2 "@bv"
    if childSids[0]! != intSid then throw "'@bv' value must have Int sort"
    let some w := a.nonNegIntLit? children[1]!
      | throw "'@bv' width must be a numeral literal"
    if w == 0 || w > maxBvWidth then throw s!"'@bv' width out of range: {w}"
    let (a, bvSid) := a.internSort (.bv w.toUInt32)
    return some (a, bvSid)
  | .bvSize | .ubvToInt | .sbvToInt =>
    expectArity children 1 "bv->int"
    let _ ← expectBvSort a childSids[0]! "bv->int"
    return some (a, intSid)
  | .bvNot | .bvNeg =>
    expectArity children 1 "bvnot/bvneg"
    let _ ← expectBvSort a childSids[0]! "bvnot/bvneg"
    return some (a, childSids[0]!)
  | .bvNego =>
    expectArity children 1 "bvnego"
    let _ ← expectBvSort a childSids[0]! "bvnego"
    return some (a, boolSid)
  | .bvAnd | .bvOr | .bvXor | .bvAdd | .bvMul =>
    expectMinArity children 2 "bv-nary"
    let s ← expectAllSameSort childSids "bv-nary"
    let _ ← expectBvSort a s "bv-nary"
    return some (a, s)
  | .bvNand | .bvNor | .bvXnor | .bvSub
  | .bvUdiv | .bvUrem | .bvSdiv | .bvSrem | .bvSmod
  | .bvShl | .bvLshr | .bvAshr =>
    expectArity children 2 "bv-binop"
    let s ← expectAllSameSort childSids "bv-binop"
    let _ ← expectBvSort a s "bv-binop"
    return some (a, s)
  | .bvComp =>
    expectArity children 2 "bvcomp"
    let s ← expectAllSameSort childSids "bvcomp"
    let _ ← expectBvSort a s "bvcomp"
    let (a, bv1Sid) := a.internSort (.bv 1)
    return some (a, bv1Sid)
  | .bvConcat =>
    expectMinArity children 2 "concat"
    let mut totalW : Nat := 0
    for sid in childSids do
      let w ← expectBvSort a sid "concat"
      totalW := totalW + w
    if totalW == 0 || totalW > maxBvWidth then
      throw s!"'concat' result width out of range: {totalW}"
    let (a, resSid) := a.internSort (.bv totalW.toUInt32)
    return some (a, resSid)
  | .bvIte =>
    expectArity children 3 "bvite"
    let cw ← expectBvSort a childSids[0]! "bvite"
    if cw != 1 then throw "'bvite' condition must have sort (_ BitVec 1)"
    if childSids[1]! != childSids[2]! then throw "'bvite' branch sorts differ"
    return some (a, childSids[1]!)
  | .bvUlt | .bvUle | .bvUgt | .bvUge | .bvSlt | .bvSle | .bvSgt | .bvSge
  | .bvUaddo | .bvSaddo | .bvUsubo | .bvSsubo | .bvUmulo | .bvSmulo | .bvSdivo =>
    expectArity children 2 "bv-pred"
    let s ← expectAllSameSort childSids "bv-pred"
    let _ ← expectBvSort a s "bv-pred"
    return some (a, boolSid)
  | .bvExtract =>
    expectArity children 3 "extract"
    let some hi := a.nonNegIntLit? children[0]! | throw "'extract' high index must be numeral"
    let some lo := a.nonNegIntLit? children[1]! | throw "'extract' low index must be numeral"
    let w ← expectBvSort a childSids[2]! "extract"
    if !(lo ≤ hi && hi < w) then
      throw s!"invalid 'extract {hi} {lo}' on BitVec of width {w}"
    let (a, resSid) := a.internSort (.bv (hi - lo + 1).toUInt32)
    return some (a, resSid)
  | .bvZeroExt | .bvSignExt =>
    expectArity children 2 "zero/sign_extend"
    let some k := a.nonNegIntLit? children[0]! | throw "extend count must be numeral"
    let w ← expectBvSort a childSids[1]! "zero/sign_extend"
    if w + k > maxBvWidth then throw "extended BitVec width exceeds maxBvWidth"
    let (a, resSid) := a.internSort (.bv (w + k).toUInt32)
    return some (a, resSid)
  | .bvRepeat =>
    expectArity children 2 "repeat"
    let some k := a.nonNegIntLit? children[0]! | throw "'repeat' count must be numeral"
    let w ← expectBvSort a childSids[1]! "repeat"
    if k == 0 || k * w > maxBvWidth then throw s!"invalid 'repeat {k}' at width {w}"
    let (a, resSid) := a.internSort (.bv (k * w).toUInt32)
    return some (a, resSid)
  | .bvRotateLeft | .bvRotateRight =>
    expectArity children 2 "rotate"
    let some _ := a.nonNegIntLit? children[0]! | throw "rotate count must be numeral"
    let _ ← expectBvSort a childSids[1]! "rotate"
    return some (a, childSids[1]!)
  | .intToBv =>
    expectArity children 2 "int_to_bv"
    let some w := a.nonNegIntLit? children[0]! | throw "'int_to_bv' width must be numeral"
    if w == 0 || w > maxBvWidth then throw s!"'int_to_bv' width out of range: {w}"
    if childSids[1]! != intSid then throw "'int_to_bv' argument must have Int sort"
    let (a, resSid) := a.internSort (.bv w.toUInt32)
    return some (a, resSid)
  | _ => return none

private def inferArraySeqBinderSort (a : DagArena) (op : NodeOp) (hintSort? : Option UInt32)
    (children : Array UInt32) (childSids : Array UInt32) :
    Except String (DagArena × UInt32) := do
  let (a, boolSid) := a.internSort .bool
  let (a, intSid) := a.internSort .int
  let (a, charSid) := a.internSort .char
  let (a, strSid) := a.internSort (.seq charSid)
  match op with
  | .select =>
    expectArity children 2 "select"
    match a.sortDesc? childSids[0]! with
    | some (.array idxSid elemSid) =>
      if childSids[1]! != idxSid then throw "'select' index sort mismatch"
      return (a, elemSid)
    | _ => throw "'select' first argument must have Array sort"
  | .store =>
    expectArity children 3 "store"
    match a.sortDesc? childSids[0]! with
    | some (.array idxSid elemSid) =>
      if childSids[1]! != idxSid || childSids[2]! != elemSid then
        throw "'store' index/value sort mismatch"
      return (a, childSids[0]!)
    | _ => throw "'store' first argument must have Array sort"
  | .arrayConst =>
    expectArity children 1 "as const Array"
    let some arrSid := hintSort? | throw "'as const' requires explicit target Array sort"
    match a.sortDesc? arrSid with
    | some (.array _ elemSid) =>
      if childSids[0]! != elemSid then throw "'as const' value sort mismatch"
      return (a, arrSid)
    | _ => throw "'as const' target sort must be an Array sort"
  | .arrayDeqDiff =>
    expectArity children 2 "@array_deq_diff"
    if childSids[0]! != childSids[1]! then throw "'@array_deq_diff' array sorts differ"
    match a.sortDesc? childSids[0]! with
    | some (.array idxSid _) => return (a, idxSid)
    | _ => throw "'@array_deq_diff' expects Array arguments"
  | .seqEmpty =>
    expectArity children 0 "seq.empty"
    let targetSid := hintSort?.getD strSid
    let _ ← expectSeqElemSort a targetSid "seq.empty"
    return (a, targetSid)
  | .seqUnit =>
    expectArity children 1 "seq.unit"
    let (a, seqSid) := a.internSort (.seq childSids[0]!)
    return (a, seqSid)
  | .seqLen =>
    expectArity children 1 "str.len/seq.len"
    let _ ← expectSeqElemSort a childSids[0]! "seq.len"
    return (a, intSid)
  | .seqRev =>
    expectArity children 1 "str.rev/seq.rev"
    let _ ← expectSeqElemSort a childSids[0]! "seq.rev"
    return (a, childSids[0]!)
  | .seqConcat =>
    expectMinArity children 2 "str.++/seq.++"
    let s ← expectAllSameSort childSids "seq.++"
    let _ ← expectSeqElemSort a s "seq.++"
    return (a, s)
  | .seqAt =>
    expectArity children 2 "str.at/seq.at"
    let _ ← expectSeqElemSort a childSids[0]! "seq.at"
    if childSids[1]! != intSid then throw "'seq.at' index must be Int"
    return (a, childSids[0]!)
  | .seqNth =>
    expectArity children 2 "seq.nth"
    let elemSid ← expectSeqElemSort a childSids[0]! "seq.nth"
    if childSids[1]! != intSid then throw "'seq.nth' index must be Int"
    return (a, elemSid)
  | .seqExtract =>
    expectArity children 3 "str.substr/seq.extract"
    let _ ← expectSeqElemSort a childSids[0]! "seq.extract"
    if childSids[1]! != intSid || childSids[2]! != intSid then
      throw "'seq.extract' offset/length must be Int"
    return (a, childSids[0]!)
  | .seqReplace | .seqReplaceAll =>
    expectArity children 3 "str.replace"
    let s ← expectAllSameSort childSids "str.replace"
    let _ ← expectSeqElemSort a s "str.replace"
    return (a, s)
  | .seqIndexof =>
    expectArity children 3 "str.indexof"
    let _ ← expectSeqElemSort a childSids[0]! "str.indexof"
    if childSids[0]! != childSids[1]! || childSids[2]! != intSid then
      throw "'str.indexof' sort mismatch"
    return (a, intSid)
  | .seqContains | .seqPrefixOf | .seqSuffixOf =>
    expectArity children 2 "seq-pred2"
    let s ← expectAllSameSort childSids "seq-pred2"
    let _ ← expectSeqElemSort a s "seq-pred2"
    return (a, boolSid)
  | .seqUpdate =>
    expectArity children 3 "seq.update"
    let elemSid ← expectSeqElemSort a childSids[0]! "seq.update"
    if childSids[1]! != intSid then throw "'seq.update' index must be Int"
    if childSids[2]! != childSids[0]! && childSids[2]! != elemSid then
      throw "'seq.update' replacement sort mismatch"
    return (a, childSids[0]!)
  | .strLt | .strLe =>
    expectArity children 2 "str.</str.<="
    if childSids[0]! != strSid || childSids[1]! != strSid then
      throw "'str.<'/'str.<=' expects two String arguments"
    return (a, boolSid)
  | .strToCode | .strToInt =>
    expectArity children 1 "str.to_code/to_int"
    if childSids[0]! != strSid then throw "'str.to_code'/'str.to_int' expects String"
    return (a, intSid)
  | .strFromCode | .strFromInt =>
    expectArity children 1 "str.from_code/from_int"
    if childSids[0]! != intSid then throw "'str.from_code'/'str.from_int' expects Int"
    return (a, strSid)
  | .strIsDigit =>
    expectArity children 1 "str.is_digit"
    if childSids[0]! != strSid then throw "'str.is_digit' expects String"
    return (a, boolSid)
  | .strToLower | .strToUpper =>
    expectArity children 1 "str.to_lower/to_upper"
    if childSids[0]! != strSid then throw "string case conversion expects String"
    return (a, strSid)
  | .purify =>
    expectArity children 1 "@purify"
    return (a, childSids[0]!)
  | .forallB | .existsB =>
    expectMinArity children 2 "forall/exists"
    for i in [0:children.size - 1] do
      match a.nodes[children[i]!.toNat]? with
      | some { op := .symRef, payload := .symRef symId, .. } =>
        match a.syms[symId.toNat]? with
        | some sym =>
          if sym.kind != Stage1Wire.symKindVar then
            throw "quantifier binder variable must have VAR symbol kind"
        | none => throw "invalid binder symbol id"
      | _ => throw "quantifier binder child must be a VAR symbol reference"
    if childSids[children.size - 1]! != boolSid then
      throw "quantifier body must have Bool sort"
    return (a, boolSid)
  | .lambdaB =>
    expectMinArity children 2 "lambda"
    return (a, childSids[children.size - 1]!)
  | _ =>
    throw s!"internal: unexpected literal/symbol NodeOp in operator typing ({repr op})"

/-- Infer and validate the result `SortId` of applying `op` to `children`. -/
public def inferOpSort (a : DagArena) (op : NodeOp) (children : Array UInt32)
    (hintSort? : Option UInt32 := none) : Except String (DagArena × UInt32) := do
  let mut childSids : Array UInt32 := Array.emptyWithCapacity children.size
  for c in children do
    let some sid := a.nodeSort? c
      | throw s!"operator references out-of-range TermId {c}"
    childSids := childSids.push sid
  if let some res ← inferCoreAndArithSort a op children childSids then
    return res
  if let some res ← inferBvSort a op children childSids then
    return res
  inferArraySeqBinderSort a op hintSort? children childSids

/-- Sort-check and hash-cons an operator node `(op children...)` in `O(arity)` time. -/
public def DagArena.internOp (a : DagArena) (op : NodeOp) (children : Array UInt32)
    (hintSort? : Option UInt32 := none) : Except String (DagArena × UInt32) := do
  let (a, resSid) ← inferOpSort a op children hintSort?
  let payload : NodePayload :=
    match op with
    | .forallB | .existsB | .lambdaB => .pooled children
    | _ => mkOpPayload children
  return a.internKey { op, sortId := resSid, payload }

end LeanQbe.T.Examples.Cpc.Stage1
