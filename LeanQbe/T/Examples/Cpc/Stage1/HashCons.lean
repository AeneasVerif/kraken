/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap.Basic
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
set_option genSizeOf false
set_option genSizeOfSpec false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Maximum BitVec bit-width permitted by Ruling 2 (`1 ≤ w < 2^28`). -/
public def maxBvWidth : Nat := Wire.maxBvWidth - 1

namespace Stage1Wire

/-- `CPC1` 16-byte `Sort` record `kind` codes (canonical `Cpc.Wire.SortKind`). -/
private def sortKindBool : UInt32 := Wire.SortKind.bool.toUInt32
private def sortKindInt : UInt32 := Wire.SortKind.int.toUInt32
private def sortKindReal : UInt32 := Wire.SortKind.real.toUInt32
private def sortKindBv : UInt32 := Wire.SortKind.bv.toUInt32
private def sortKindArray : UInt32 := Wire.SortKind.array.toUInt32
private def sortKindUsort : UInt32 := Wire.SortKind.usort.toUInt32
private def sortKindSeq : UInt32 := Wire.SortKind.seq.toUInt32
private def sortKindChar : UInt32 := Wire.SortKind.char.toUInt32
private def sortKindReglan : UInt32 := Wire.SortKind.reglan.toUInt32
private def sortKindDt : UInt32 := Wire.SortKind.dt.toUInt32

/-- `CPC1` 16-byte `Symbol` record `kind` codes (canonical `Cpc.Wire.SymKind`). -/
public def symKindFun : UInt32 := Wire.SymKind.funSym.toUInt8.toUInt32
public def symKindVar : UInt32 := Wire.SymKind.varSym.toUInt8.toUInt32
private def symKindCtor : UInt32 := Wire.SymKind.ctorSym.toUInt8.toUInt32
private def symKindSel : UInt32 := Wire.SymKind.selSym.toUInt8.toUInt32

/-- `CPC1` 16-byte `Node` record arity codes (canonical `Cpc.Wire.ArityCode`). -/
private def arInline0 : UInt32 := Wire.ArityCode.inline0.toUInt16.toUInt32
private def arInline1 : UInt32 := Wire.ArityCode.inline1.toUInt16.toUInt32
private def arInline2 : UInt32 := Wire.ArityCode.inline2.toUInt16.toUInt32
private def arPooled : UInt32 := Wire.ArityCode.pooled.toUInt16.toUInt32
private def arLiteral : UInt32 := Wire.ArityCode.literal.toUInt16.toUInt32
private def arSymRef : UInt32 := Wire.ArityCode.symRef.toUInt16.toUInt32
private def arSymApp : UInt32 := Wire.ArityCode.symApp.toUInt16.toUInt32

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
  deriving Inhabited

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

public instance : BEq SortDesc := ⟨fun a b => a.toWords == b.toWords⟩
public instance : Hashable SortDesc := ⟨fun s => hash s.toWords⟩

/-- Decode `(kind, a, b)` words `(w1, w2, w3)` of a 16-byte `CPC1` `Sort` record. -/
private def ofWords? (kind a b : UInt32) : Option SortDesc :=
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

/-- `CPC1` node operator tag (`op` in low 16 bits of `Node.w2`), packed as an unboxed `UInt8`
tag (`0..123`) to avoid quadratic 124-constructor recursor/matcher `.olean` bloat. Grouped by
theory so integration with `Wire.Opcodes` is a direct 1-to-1 constant alias. -/
public structure NodeOp where
  val : UInt8
  deriving DecidableEq, BEq, Hashable, Inhabited

namespace NodeOp

@[expose] public def ofNat (n : Nat) : NodeOp := ⟨n.toUInt8⟩

-- Core, symbols & literals (0x00..0x1F)
@[match_pattern, expose] public def symRef : NodeOp := ⟨0⟩
@[match_pattern, expose] public def symApp : NodeOp := ⟨1⟩
@[match_pattern, expose] public def boolTrue : NodeOp := ⟨2⟩
@[match_pattern, expose] public def boolFalse : NodeOp := ⟨3⟩
@[match_pattern, expose] public def intPos : NodeOp := ⟨4⟩
@[match_pattern, expose] public def intNeg : NodeOp := ⟨5⟩
@[match_pattern, expose] public def ratPos : NodeOp := ⟨6⟩
@[match_pattern, expose] public def ratNeg : NodeOp := ⟨7⟩
@[match_pattern, expose] public def bvLit : NodeOp := ⟨8⟩
@[match_pattern, expose] public def strLit : NodeOp := ⟨9⟩
@[match_pattern, expose] public def charLit : NodeOp := ⟨10⟩
@[match_pattern, expose] public def not : NodeOp := ⟨11⟩
@[match_pattern, expose] public def and : NodeOp := ⟨12⟩
@[match_pattern, expose] public def or : NodeOp := ⟨13⟩
@[match_pattern, expose] public def xor : NodeOp := ⟨14⟩
@[match_pattern, expose] public def implies : NodeOp := ⟨15⟩
@[match_pattern, expose] public def eq : NodeOp := ⟨16⟩
@[match_pattern, expose] public def distinct : NodeOp := ⟨17⟩
@[match_pattern, expose] public def ite : NodeOp := ⟨18⟩
-- Int & Real arithmetic (0x20..0x3F)
@[match_pattern, expose] public def neg : NodeOp := ⟨19⟩
@[match_pattern, expose] public def add : NodeOp := ⟨20⟩
@[match_pattern, expose] public def sub : NodeOp := ⟨21⟩
@[match_pattern, expose] public def mul : NodeOp := ⟨22⟩
@[match_pattern, expose] public def intDiv : NodeOp := ⟨23⟩
@[match_pattern, expose] public def intMod : NodeOp := ⟨24⟩
@[match_pattern, expose] public def intDivTotal : NodeOp := ⟨25⟩
@[match_pattern, expose] public def intModTotal : NodeOp := ⟨26⟩
@[match_pattern, expose] public def realDiv : NodeOp := ⟨27⟩
@[match_pattern, expose] public def realDivTotal : NodeOp := ⟨28⟩
@[match_pattern, expose] public def abs : NodeOp := ⟨29⟩
@[match_pattern, expose] public def lt : NodeOp := ⟨30⟩
@[match_pattern, expose] public def le : NodeOp := ⟨31⟩
@[match_pattern, expose] public def gt : NodeOp := ⟨32⟩
@[match_pattern, expose] public def ge : NodeOp := ⟨33⟩
@[match_pattern, expose] public def toReal : NodeOp := ⟨34⟩
@[match_pattern, expose] public def toInt : NodeOp := ⟨35⟩
@[match_pattern, expose] public def isInt : NodeOp := ⟨36⟩
@[match_pattern, expose] public def intDivisible : NodeOp := ⟨37⟩
@[match_pattern, expose] public def intPow2 : NodeOp := ⟨38⟩
@[match_pattern, expose] public def intLog2 : NodeOp := ⟨39⟩
@[match_pattern, expose] public def intIsPow2 : NodeOp := ⟨40⟩
@[match_pattern, expose] public def intDivByZero : NodeOp := ⟨41⟩
@[match_pattern, expose] public def intModByZero : NodeOp := ⟨42⟩
-- BitVectors (0x40..0x6F)
@[match_pattern, expose] public def atBv : NodeOp := ⟨43⟩
@[match_pattern, expose] public def bvSize : NodeOp := ⟨44⟩
@[match_pattern, expose] public def bvNot : NodeOp := ⟨45⟩
@[match_pattern, expose] public def bvNeg : NodeOp := ⟨46⟩
@[match_pattern, expose] public def bvAnd : NodeOp := ⟨47⟩
@[match_pattern, expose] public def bvOr : NodeOp := ⟨48⟩
@[match_pattern, expose] public def bvXor : NodeOp := ⟨49⟩
@[match_pattern, expose] public def bvNand : NodeOp := ⟨50⟩
@[match_pattern, expose] public def bvNor : NodeOp := ⟨51⟩
@[match_pattern, expose] public def bvXnor : NodeOp := ⟨52⟩
@[match_pattern, expose] public def bvAdd : NodeOp := ⟨53⟩
@[match_pattern, expose] public def bvSub : NodeOp := ⟨54⟩
@[match_pattern, expose] public def bvMul : NodeOp := ⟨55⟩
@[match_pattern, expose] public def bvUdiv : NodeOp := ⟨56⟩
@[match_pattern, expose] public def bvUrem : NodeOp := ⟨57⟩
@[match_pattern, expose] public def bvSdiv : NodeOp := ⟨58⟩
@[match_pattern, expose] public def bvSrem : NodeOp := ⟨59⟩
@[match_pattern, expose] public def bvSmod : NodeOp := ⟨60⟩
@[match_pattern, expose] public def bvShl : NodeOp := ⟨61⟩
@[match_pattern, expose] public def bvLshr : NodeOp := ⟨62⟩
@[match_pattern, expose] public def bvAshr : NodeOp := ⟨63⟩
@[match_pattern, expose] public def bvComp : NodeOp := ⟨64⟩
@[match_pattern, expose] public def bvConcat : NodeOp := ⟨65⟩
@[match_pattern, expose] public def bvIte : NodeOp := ⟨66⟩
@[match_pattern, expose] public def bvUlt : NodeOp := ⟨67⟩
@[match_pattern, expose] public def bvUle : NodeOp := ⟨68⟩
@[match_pattern, expose] public def bvUgt : NodeOp := ⟨69⟩
@[match_pattern, expose] public def bvUge : NodeOp := ⟨70⟩
@[match_pattern, expose] public def bvSlt : NodeOp := ⟨71⟩
@[match_pattern, expose] public def bvSle : NodeOp := ⟨72⟩
@[match_pattern, expose] public def bvSgt : NodeOp := ⟨73⟩
@[match_pattern, expose] public def bvSge : NodeOp := ⟨74⟩
@[match_pattern, expose] public def bvUaddo : NodeOp := ⟨75⟩
@[match_pattern, expose] public def bvSaddo : NodeOp := ⟨76⟩
@[match_pattern, expose] public def bvUsubo : NodeOp := ⟨77⟩
@[match_pattern, expose] public def bvSsubo : NodeOp := ⟨78⟩
@[match_pattern, expose] public def bvUmulo : NodeOp := ⟨79⟩
@[match_pattern, expose] public def bvSmulo : NodeOp := ⟨80⟩
@[match_pattern, expose] public def bvSdivo : NodeOp := ⟨81⟩
@[match_pattern, expose] public def bvNego : NodeOp := ⟨82⟩
@[match_pattern, expose] public def bvExtract : NodeOp := ⟨83⟩
@[match_pattern, expose] public def bvZeroExt : NodeOp := ⟨84⟩
@[match_pattern, expose] public def bvSignExt : NodeOp := ⟨85⟩
@[match_pattern, expose] public def bvRepeat : NodeOp := ⟨86⟩
@[match_pattern, expose] public def bvRotateLeft : NodeOp := ⟨87⟩
@[match_pattern, expose] public def bvRotateRight : NodeOp := ⟨88⟩
@[match_pattern, expose] public def intToBv : NodeOp := ⟨89⟩
@[match_pattern, expose] public def ubvToInt : NodeOp := ⟨90⟩
@[match_pattern, expose] public def sbvToInt : NodeOp := ⟨91⟩
-- Arrays (0x70..0x7F)
@[match_pattern, expose] public def select : NodeOp := ⟨92⟩
@[match_pattern, expose] public def store : NodeOp := ⟨93⟩
@[match_pattern, expose] public def arrayConst : NodeOp := ⟨94⟩
@[match_pattern, expose] public def arrayDeqDiff : NodeOp := ⟨95⟩
-- Sequences & Strings (0x80..0x9F)
@[match_pattern, expose] public def seqEmpty : NodeOp := ⟨96⟩
@[match_pattern, expose] public def seqUnit : NodeOp := ⟨97⟩
@[match_pattern, expose] public def seqLen : NodeOp := ⟨98⟩
@[match_pattern, expose] public def seqConcat : NodeOp := ⟨99⟩
@[match_pattern, expose] public def seqAt : NodeOp := ⟨100⟩
@[match_pattern, expose] public def seqNth : NodeOp := ⟨101⟩
@[match_pattern, expose] public def seqExtract : NodeOp := ⟨102⟩
@[match_pattern, expose] public def seqReplace : NodeOp := ⟨103⟩
@[match_pattern, expose] public def seqReplaceAll : NodeOp := ⟨104⟩
@[match_pattern, expose] public def seqIndexof : NodeOp := ⟨105⟩
@[match_pattern, expose] public def seqContains : NodeOp := ⟨106⟩
@[match_pattern, expose] public def seqPrefixOf : NodeOp := ⟨107⟩
@[match_pattern, expose] public def seqSuffixOf : NodeOp := ⟨108⟩
@[match_pattern, expose] public def seqRev : NodeOp := ⟨109⟩
@[match_pattern, expose] public def seqUpdate : NodeOp := ⟨110⟩
@[match_pattern, expose] public def strLt : NodeOp := ⟨111⟩
@[match_pattern, expose] public def strLe : NodeOp := ⟨112⟩
@[match_pattern, expose] public def strToCode : NodeOp := ⟨113⟩
@[match_pattern, expose] public def strFromCode : NodeOp := ⟨114⟩
@[match_pattern, expose] public def strToInt : NodeOp := ⟨115⟩
@[match_pattern, expose] public def strFromInt : NodeOp := ⟨116⟩
@[match_pattern, expose] public def strIsDigit : NodeOp := ⟨117⟩
@[match_pattern, expose] public def strToLower : NodeOp := ⟨118⟩
@[match_pattern, expose] public def strToUpper : NodeOp := ⟨119⟩
-- Skolems & Binders (0xA0..0xAF)
@[match_pattern, expose] public def purify : NodeOp := ⟨120⟩
@[match_pattern, expose] public def forallB : NodeOp := ⟨121⟩
@[match_pattern, expose] public def existsB : NodeOp := ⟨122⟩
@[match_pattern, expose] public def lambdaB : NodeOp := ⟨123⟩

end NodeOp

private def nodeOpNamesCsv : String :=
  "symRef,symApp,boolTrue,boolFalse,intPos,intNeg,ratPos,ratNeg,bvLit,strLit,charLit,not,and," ++
  "or,xor,implies,eq,distinct,ite,neg,add,sub,mul,intDiv,intMod,intDivTotal,intModTotal," ++
  "realDiv,realDivTotal,abs,lt,le,gt,ge,toReal,toInt,isInt,intDivisible,intPow2,intLog2," ++
  "intIsPow2,intDivByZero,intModByZero,atBv,bvSize,bvNot,bvNeg,bvAnd,bvOr,bvXor,bvNand,bvNor," ++
  "bvXnor,bvAdd,bvSub,bvMul,bvUdiv,bvUrem,bvSdiv,bvSrem,bvSmod,bvShl,bvLshr,bvAshr,bvComp," ++
  "bvConcat,bvIte,bvUlt,bvUle,bvUgt,bvUge,bvSlt,bvSle,bvSgt,bvSge,bvUaddo,bvSaddo,bvUsubo," ++
  "bvSsubo,bvUmulo,bvSmulo,bvSdivo,bvNego,bvExtract,bvZeroExt,bvSignExt,bvRepeat," ++
  "bvRotateLeft,bvRotateRight,intToBv,ubvToInt,sbvToInt,select,store,arrayConst,arrayDeqDiff," ++
  "seqEmpty,seqUnit,seqLen,seqConcat,seqAt,seqNth,seqExtract,seqReplace,seqReplaceAll," ++
  "seqIndexof,seqContains,seqPrefixOf,seqSuffixOf,seqRev,seqUpdate,strLt,strLe,strToCode," ++
  "strFromCode,strToInt,strFromInt,strIsDigit,strToLower,strToUpper,purify,forallB,existsB," ++
  "lambdaB"

private def nodeOpNamesArr : Array String :=
  (nodeOpNamesCsv.splitOn ",").toArray

public def NodeOp.reprPrec (op : NodeOp) (_ : Nat) : Std.Format :=
  Std.Format.text ("LeanQbe.T.Examples.Cpc.Stage1.NodeOp." ++ nodeOpNamesArr.getD op.val.toNat "")

public instance : Repr NodeOp := ⟨NodeOp.reprPrec⟩

private def hexNibbleHC (b : UInt8) : UInt16 :=
  if b ≥ 0x30 && b ≤ 0x39 then (b - 0x30).toUInt16
  else if b ≥ 0x41 && b ≤ 0x46 then (b - 0x37).toUInt16
  else if b ≥ 0x61 && b ≤ 0x66 then (b - 0x57).toUInt16
  else 0

private def nodeOpWireHex : String :=
  "0001020304053E3E0607F008090A0B0C0D0E0F20222324252627283839212A292C2B303132F12D2E" ++
  "2F9192F26E4041434445464748494A4B4C4D4E4F505152535455F35C5D5E5F606162636465686966" ++
  "676A42565758595A5B6B6C6D80818294B0B1B3B2B6B7B4BBBCB5B8B9BABEBDBFC0C1C2C3C4C7C6C5" ++
  "90A0A1A2"

private def nodeOpWireCodes : Array UInt16 := Id.run do
  let bs := nodeOpWireHex.toUTF8
  let n := bs.size / 2
  let mut out : Array UInt16 := Array.emptyWithCapacity n
  for i in [0:n] do
    out := out.push ((hexNibbleHC bs[2 * i]! <<< 4) ||| hexNibbleHC bs[2 * i + 1]!)
  return out

namespace NodeOp

/-- Canonical `Cpc.Wire.NodeOp` wire code (`u16` widened to `UInt32`), disambiguating
Int vs Real arithmetic operators by `isReal` (eliminating `Stage1` vs `Wire.Opcodes` drift). -/
public def toWireCode (op : NodeOp) (isReal : Bool := false) : UInt32 :=
  if isReal then
    let v := op.val
    if v == 19 then Wire.NodeOp.realNegOp.toUInt16.toUInt32
    else if v == 20 then Wire.NodeOp.realAdd.toUInt16.toUInt32
    else if v == 21 then Wire.NodeOp.realSub.toUInt16.toUInt32
    else if v == 22 then Wire.NodeOp.realMul.toUInt16.toUInt32
    else if v == 29 then Wire.NodeOp.realAbs.toUInt16.toUInt32
    else if v == 30 then Wire.NodeOp.realLt.toUInt16.toUInt32
    else if v == 31 then Wire.NodeOp.realLe.toUInt16.toUInt32
    else if v == 32 then Wire.NodeOp.realGt.toUInt16.toUInt32
    else if v == 33 then Wire.NodeOp.realGe.toUInt16.toUInt32
    else (nodeOpWireCodes.getD v.toNat 0).toUInt32
  else
    (nodeOpWireCodes.getD op.val.toNat 0).toUInt32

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
  deriving Inhabited

/-- Structural payload of a DAG node prior to `PROB`/`CERT` pool & limb layout. -/
public inductive NodePayload where
  | inline0
  | inline1 (c0 : UInt32)
  | inline2 (c0 c1 : UInt32)
  | pooled (children : Array UInt32)
  | literal (limbs : Array UInt64)
  | symRef (symId : UInt32)
  | symApp (symId : UInt32) (args : Array UInt32)
  deriving BEq, Hashable, Inhabited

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
  deriving BEq, Hashable, Inhabited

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
@[noinline] public def internSort (a : DagArena) (sd : SortDesc) : DagArena × UInt32 :=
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
  | some n =>
    if n.op == .intPos then
      match n.payload with
      | .literal limbs => some (limbsLEToNat limbs)
      | _ => none
    else none
  | none => none

/-- Extract the `Bool` constant value of `boolTrue` / `boolFalse`, if `tid` is one. -/
public def boolLit? (a : DagArena) (tid : UInt32) : Option Bool :=
  match a.nodes[tid.toNat]? with
  | some n =>
    match n.payload with
    | .inline0 =>
      if n.op == .boolTrue then some true
      else if n.op == .boolFalse then some false
      else none
    | _ => none
  | none => none

/-- Append a declared or bound symbol (`FUN` or `VAR`), returning its raw `SymId`. -/
public def addSym (a : DagArena) (rec : RawSymRec) : DagArena × UInt32 :=
  let symId := a.syms.size.toUInt32
  ({ a with syms := a.syms.push rec }, symId)

/-- Intern an arbitrary pre-validated `NodeKey` in `O(1)` amortized time. -/
@[noinline] private def internKey (a : DagArena) (k : NodeKey) : DagArena × UInt32 :=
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
private def mkOpPayload (children : Array UInt32) : NodePayload :=
  if children.size == 0 then
    .inline0
  else if children.size == 1 then
    .inline1 children[0]!
  else if children.size == 2 then
    .inline2 children[0]! children[1]!
  else
    .pooled children

@[noinline] private def expectAllSameSort (sids : Array UInt32) (label : String) :
    Except String UInt32 := do
  if sids.isEmpty then
    throw s!"'{label}' requires at least 1 argument"
  let s0 := sids.getD 0 0
  for i in [1:sids.size] do
    if sids.getD i 0 != s0 then
      throw s!"'{label}' requires uniform argument sorts"
  return s0

@[noinline] private def expectArity {α : Type} (children : Array α) (want : Nat) (label : String) :
    Except String Unit := do
  if children.size != want then
    throw s!"'{label}' expects {want} argument(s), got {children.size}"

@[noinline] private def expectMinArity {α : Type} (children : Array α) (minWant : Nat)
    (label : String) : Except String Unit := do
  if children.size < minWant then
    throw s!"'{label}' expects at least {minWant} argument(s), got {children.size}"

@[noinline] private def expectBvSort (a : DagArena) (sid : UInt32) (label : String) :
    Except String Nat := do
  match a.sortDesc? sid with
  | some (.bv w) => return w.toNat
  | _ => throw s!"'{label}' expects a BitVec argument"

@[noinline] private def expectSeqElemSort (a : DagArena) (sid : UInt32) (label : String) :
    Except String UInt32 := do
  match a.sortDesc? sid with
  | some (.seq elem) => return elem
  | _ => throw s!"'{label}' expects a Seq/String argument"

@[noinline] private def expectUnSort (children childSids : Array UInt32) (argSid resSid : UInt32)
    (lbl msg : String) : Except String UInt32 := do
  expectArity children 1 lbl
  if childSids.getD 0 0 != argSid then throw msg
  return resSid

@[noinline] private def expectBinSort (children childSids : Array UInt32) (argSid resSid : UInt32)
    (lbl msg : String) : Except String UInt32 := do
  expectArity children 2 lbl
  if childSids.getD 0 0 != argSid || childSids.getD 1 0 != argSid then throw msg
  return resSid

@[noinline] private def expectBvUniform (a : DagArena) (children childSids : Array UInt32)
    (minArity : Bool) (lbl : String) : Except String UInt32 := do
  if minArity then expectMinArity children 2 lbl else expectArity children 2 lbl
  let s ← expectAllSameSort childSids lbl
  let _ ← expectBvSort a s lbl
  return s

private def opTypingClassBytes : ByteArray :=
  ("000000000001222344567879999AA6BBBBCDEFGGHGGIJKKMMMNNNMNMNNNNNN" ++
   "NNOPQRRRRRRRRRRRRRRRLSTTUVVWJJXYZabcdfghijjklllemnnopopqrrsttu").toUTF8

private def opTypingClass (op : NodeOp) : UInt8 :=
  if h : op.val.toNat < opTypingClassBytes.size then
    opTypingClassBytes.get op.val.toNat h
  else 0

private def inferCoreAndArithSort (a : DagArena) (cls : UInt8)
    (children : Array UInt32) (childSids : Array UInt32) :
    Except String (Option (DagArena × UInt32)) := do
  let (a, boolSid) := a.internSort .bool
  let (a, intSid) := a.internSort .int
  let (a, realSid) := a.internSort .real
  let s0 := childSids.getD 0 0
  let s1 := childSids.getD 1 0
  let s2 := childSids.getD 2 0
  match cls with
  | 0x31 => -- not
    return some (a, ← expectUnSort children childSids boolSid boolSid "not" "'not' expects Bool")
  | 0x32 => -- and, or, xor
    expectMinArity children 2 "bool-nary"
    let s ← expectAllSameSort childSids "bool-nary"
    if s != boolSid then throw "boolean connective expects Bool arguments"
    return some (a, boolSid)
  | 0x33 => -- implies
    return some (a, ← expectBinSort children childSids boolSid boolSid "=>"
      "'=>' expects two Bool arguments")
  | 0x34 => -- eq, distinct
    expectMinArity children 2 "eq/distinct"
    let _ ← expectAllSameSort childSids "eq/distinct"
    return some (a, boolSid)
  | 0x35 => -- ite
    expectArity children 3 "ite"
    if s0 != boolSid then throw "'ite' condition must be Bool"
    if s1 != s2 then throw "'ite' branch sorts differ"
    return some (a, s1)
  | 0x36 => -- neg, abs
    expectArity children 1 "neg/abs"
    if s0 != intSid && s0 != realSid then throw "unary arithmetic expects Int or Real"
    return some (a, s0)
  | 0x37 => -- add, mul
    expectMinArity children 2 "add/mul"
    let s ← expectAllSameSort childSids "add/mul"
    if s != intSid && s != realSid then throw "'+'/'*' expects Int or Real"
    return some (a, s)
  | 0x38 => -- sub
    expectArity children 2 "-"
    let s ← expectAllSameSort childSids "-"
    if s != intSid && s != realSid then throw "'-' expects Int or Real"
    return some (a, s)
  | 0x39 => -- intDiv, intMod, intDivTotal, intModTotal
    return some (a, ← expectBinSort children childSids intSid intSid "div/mod"
      "integer div/mod expects Int arguments")
  | 0x41 => -- realDiv, realDivTotal
    return some (a, ← expectBinSort children childSids realSid realSid "/"
      "real '/' expects Real arguments")
  | 0x42 => -- lt, le, gt, ge
    expectArity children 2 "arith-cmp"
    let s ← expectAllSameSort childSids "arith-cmp"
    if s != intSid && s != realSid then throw "arithmetic comparison expects Int or Real"
    return some (a, boolSid)
  | 0x43 => -- toReal
    return some (a, ← expectUnSort children childSids intSid realSid "to_real"
      "'to_real' expects Int")
  | 0x44 => -- toInt
    return some (a, ← expectUnSort children childSids realSid intSid "to_int"
      "'to_int' expects Real")
  | 0x45 => -- isInt
    return some (a, ← expectUnSort children childSids realSid boolSid "is_int"
      "'is_int' expects Real")
  | 0x46 => -- intDivisible
    expectArity children 2 "divisible"
    let some n := a.nonNegIntLit? (children.getD 0 0)
      | throw "'divisible' expects a positive numeral index"
    if n == 0 || s1 != intSid then
      throw "'divisible' requires positive divisor and Int argument"
    return some (a, boolSid)
  | 0x47 => -- intPow2, intLog2, intDivByZero, intModByZero
    return some (a, ← expectUnSort children childSids intSid intSid "int-unop"
      "integer unary operator expects Int")
  | 0x48 => -- intIsPow2
    return some (a, ← expectUnSort children childSids intSid boolSid "int.ispow2"
      "'int.ispow2' expects Int")
  | _ => return none

private def inferBvSort (a : DagArena) (cls : UInt8)
    (children : Array UInt32) (childSids : Array UInt32) :
    Except String (Option (DagArena × UInt32)) := do
  let (a, boolSid) := a.internSort .bool
  let (a, intSid) := a.internSort .int
  let c0 := children.getD 0 0
  let c1 := children.getD 1 0
  let s0 := childSids.getD 0 0
  let s1 := childSids.getD 1 0
  let s2 := childSids.getD 2 0
  match cls with
  | 0x49 => -- atBv
    expectArity children 2 "@bv"
    if s0 != intSid then throw "'@bv' value must have Int sort"
    let some w := a.nonNegIntLit? c1 | throw "'@bv' width must be a numeral literal"
    if w == 0 || w > maxBvWidth then throw s!"'@bv' width out of range: {w}"
    return some (a.internSort (.bv w.toUInt32))
  | 0x4A => -- bvSize, ubvToInt, sbvToInt
    expectArity children 1 "bv->int"
    let _ ← expectBvSort a s0 "bv->int"
    return some (a, intSid)
  | 0x4B => -- bvNot, bvNeg
    expectArity children 1 "bvnot/bvneg"
    let _ ← expectBvSort a s0 "bvnot/bvneg"
    return some (a, s0)
  | 0x4C => -- bvNego
    expectArity children 1 "bvnego"
    let _ ← expectBvSort a s0 "bvnego"
    return some (a, boolSid)
  | 0x4D => -- bvAnd, bvOr, bvXor, bvAdd, bvMul
    return some (a, ← expectBvUniform a children childSids true "bv-nary")
  | 0x4E => -- bvNand..bvAshr
    return some (a, ← expectBvUniform a children childSids false "bv-binop")
  | 0x4F => -- bvComp
    let _ ← expectBvUniform a children childSids false "bvcomp"
    return some (a.internSort (.bv 1))
  | 0x50 => -- bvConcat
    expectMinArity children 2 "concat"
    let mut totalW : Nat := 0
    for sid in childSids do
      let w ← expectBvSort a sid "concat"
      totalW := totalW + w
    if totalW == 0 || totalW > maxBvWidth then
      throw s!"'concat' result width out of range: {totalW}"
    return some (a.internSort (.bv totalW.toUInt32))
  | 0x51 => -- bvIte
    expectArity children 3 "bvite"
    let cw ← expectBvSort a s0 "bvite"
    if cw != 1 then throw "'bvite' condition must have sort (_ BitVec 1)"
    if s1 != s2 then throw "'bvite' branch sorts differ"
    return some (a, s1)
  | 0x52 => -- bvUlt..bvSdivo
    let _ ← expectBvUniform a children childSids false "bv-pred"
    return some (a, boolSid)
  | 0x53 => -- bvExtract
    expectArity children 3 "extract"
    let some hi := a.nonNegIntLit? c0 | throw "'extract' high index must be numeral"
    let some lo := a.nonNegIntLit? c1 | throw "'extract' low index must be numeral"
    let w ← expectBvSort a s2 "extract"
    if !(lo ≤ hi && hi < w) then
      throw s!"invalid 'extract {hi} {lo}' on BitVec of width {w}"
    return some (a.internSort (.bv (hi - lo + 1).toUInt32))
  | 0x54 => -- bvZeroExt, bvSignExt
    expectArity children 2 "zero/sign_extend"
    let some k := a.nonNegIntLit? c0 | throw "extend count must be numeral"
    let w ← expectBvSort a s1 "zero/sign_extend"
    if w + k > maxBvWidth then throw "extended BitVec width exceeds maxBvWidth"
    return some (a.internSort (.bv (w + k).toUInt32))
  | 0x55 => -- bvRepeat
    expectArity children 2 "repeat"
    let some k := a.nonNegIntLit? c0 | throw "'repeat' count must be numeral"
    let w ← expectBvSort a s1 "repeat"
    if k == 0 || k * w > maxBvWidth then throw s!"invalid 'repeat {k}' at width {w}"
    return some (a.internSort (.bv (k * w).toUInt32))
  | 0x56 => -- bvRotateLeft, bvRotateRight
    expectArity children 2 "rotate"
    let some _ := a.nonNegIntLit? c0 | throw "rotate count must be numeral"
    let _ ← expectBvSort a s1 "rotate"
    return some (a, s1)
  | 0x57 => -- intToBv
    expectArity children 2 "int_to_bv"
    let some w := a.nonNegIntLit? c0 | throw "'int_to_bv' width must be numeral"
    if w == 0 || w > maxBvWidth then throw s!"'int_to_bv' width out of range: {w}"
    if s1 != intSid then throw "'int_to_bv' argument must have Int sort"
    return some (a.internSort (.bv w.toUInt32))
  | _ => return none

private def inferArraySeqBinderSort (a : DagArena) (op : NodeOp) (cls : UInt8)
    (hintSort? : Option UInt32) (children : Array UInt32) (childSids : Array UInt32) :
    Except String (DagArena × UInt32) := do
  let (a, boolSid) := a.internSort .bool
  let (a, intSid) := a.internSort .int
  let (a, charSid) := a.internSort .char
  let (a, strSid) := a.internSort (.seq charSid)
  let s0 := childSids.getD 0 0
  let s1 := childSids.getD 1 0
  let s2 := childSids.getD 2 0
  match cls with
  | 0x58 => -- select
    expectArity children 2 "select"
    match a.sortDesc? s0 with
    | some (.array idxSid elemSid) =>
      if s1 != idxSid then throw "'select' index sort mismatch"
      return (a, elemSid)
    | _ => throw "'select' first argument must have Array sort"
  | 0x59 => -- store
    expectArity children 3 "store"
    match a.sortDesc? s0 with
    | some (.array idxSid elemSid) =>
      if s1 != idxSid || s2 != elemSid then
        throw "'store' index/value sort mismatch"
      return (a, s0)
    | _ => throw "'store' first argument must have Array sort"
  | 0x5A => -- arrayConst
    expectArity children 1 "as const Array"
    let some arrSid := hintSort? | throw "'as const' requires explicit target Array sort"
    match a.sortDesc? arrSid with
    | some (.array _ elemSid) =>
      if s0 != elemSid then throw "'as const' value sort mismatch"
      return (a, arrSid)
    | _ => throw "'as const' target sort must be an Array sort"
  | 0x61 => -- arrayDeqDiff
    expectArity children 2 "@array_deq_diff"
    if s0 != s1 then throw "'@array_deq_diff' array sorts differ"
    match a.sortDesc? s0 with
    | some (.array idxSid _) => return (a, idxSid)
    | _ => throw "'@array_deq_diff' expects Array arguments"
  | 0x62 => -- seqEmpty
    expectArity children 0 "seq.empty"
    let targetSid := hintSort?.getD strSid
    let _ ← expectSeqElemSort a targetSid "seq.empty"
    return (a, targetSid)
  | 0x63 => -- seqUnit
    expectArity children 1 "seq.unit"
    return a.internSort (.seq s0)
  | 0x64 => -- seqLen
    expectArity children 1 "str.len/seq.len"
    let _ ← expectSeqElemSort a s0 "seq.len"
    return (a, intSid)
  | 0x65 => -- seqRev
    expectArity children 1 "str.rev/seq.rev"
    let _ ← expectSeqElemSort a s0 "seq.rev"
    return (a, s0)
  | 0x66 => -- seqConcat
    expectMinArity children 2 "str.++/seq.++"
    let s ← expectAllSameSort childSids "seq.++"
    let _ ← expectSeqElemSort a s "seq.++"
    return (a, s)
  | 0x67 => -- seqAt
    expectArity children 2 "str.at/seq.at"
    let _ ← expectSeqElemSort a s0 "seq.at"
    if s1 != intSid then throw "'seq.at' index must be Int"
    return (a, s0)
  | 0x68 => -- seqNth
    expectArity children 2 "seq.nth"
    let elemSid ← expectSeqElemSort a s0 "seq.nth"
    if s1 != intSid then throw "'seq.nth' index must be Int"
    return (a, elemSid)
  | 0x69 => -- seqExtract
    expectArity children 3 "str.substr/seq.extract"
    let _ ← expectSeqElemSort a s0 "seq.extract"
    if s1 != intSid || s2 != intSid then
      throw "'seq.extract' offset/length must be Int"
    return (a, s0)
  | 0x6A => -- seqReplace, seqReplaceAll
    expectArity children 3 "str.replace"
    let s ← expectAllSameSort childSids "str.replace"
    let _ ← expectSeqElemSort a s "str.replace"
    return (a, s)
  | 0x6B => -- seqIndexof
    expectArity children 3 "str.indexof"
    let _ ← expectSeqElemSort a s0 "str.indexof"
    if s0 != s1 || s2 != intSid then
      throw "'str.indexof' sort mismatch"
    return (a, intSid)
  | 0x6C => -- seqContains, seqPrefixOf, seqSuffixOf
    expectArity children 2 "seq-pred2"
    let s ← expectAllSameSort childSids "seq-pred2"
    let _ ← expectSeqElemSort a s "seq-pred2"
    return (a, boolSid)
  | 0x6D => -- seqUpdate
    expectArity children 3 "seq.update"
    let elemSid ← expectSeqElemSort a s0 "seq.update"
    if s1 != intSid then throw "'seq.update' index must be Int"
    if s2 != s0 && s2 != elemSid then
      throw "'seq.update' replacement sort mismatch"
    return (a, s0)
  | 0x6E => -- strLt, strLe
    return (a, ← expectBinSort children childSids strSid boolSid "str.</str.<="
      "'str.<'/'str.<=' expects two String arguments")
  | 0x6F => -- strToCode, strToInt
    return (a, ← expectUnSort children childSids strSid intSid "str.to_code/to_int"
      "'str.to_code'/'str.to_int' expects String")
  | 0x70 => -- strFromCode, strFromInt
    return (a, ← expectUnSort children childSids intSid strSid "str.from_code/from_int"
      "'str.from_code'/'str.from_int' expects Int")
  | 0x71 => -- strIsDigit
    return (a, ← expectUnSort children childSids strSid boolSid "str.is_digit"
      "'str.is_digit' expects String")
  | 0x72 => -- strToLower, strToUpper
    return (a, ← expectUnSort children childSids strSid strSid "str.to_lower/to_upper"
      "string case conversion expects String")
  | 0x73 => -- purify
    expectArity children 1 "@purify"
    return (a, s0)
  | 0x74 => -- forallB, existsB
    expectMinArity children 2 "forall/exists"
    for i in [0:children.size - 1] do
      match a.nodes[(children.getD i 0).toNat]? with
      | some n =>
        if n.op == .symRef then
          match n.payload with
          | .symRef symId =>
            match a.syms[symId.toNat]? with
            | some sym =>
              if sym.kind != Stage1Wire.symKindVar then
                throw "quantifier binder variable must have VAR symbol kind"
            | none => throw "invalid binder symbol id"
          | _ => throw "quantifier binder child must be a VAR symbol reference"
        else throw "quantifier binder child must be a VAR symbol reference"
      | none => throw "quantifier binder child must be a VAR symbol reference"
    if childSids.getD (children.size - 1) 0 != boolSid then
      throw "quantifier body must have Bool sort"
    return (a, boolSid)
  | 0x75 => -- lambdaB
    expectMinArity children 2 "lambda"
    return (a, childSids.getD (children.size - 1) 0)
  | _ =>
    throw s!"internal: unexpected literal/symbol NodeOp in operator typing ({repr op})"

/-- Infer and validate the result `SortId` of applying `op` to `children`. -/
private def inferOpSort (a : DagArena) (op : NodeOp) (children : Array UInt32)
    (hintSort? : Option UInt32 := none) : Except String (DagArena × UInt32) := do
  let mut childSids : Array UInt32 := Array.emptyWithCapacity children.size
  for c in children do
    let some sid := a.nodeSort? c
      | throw s!"operator references out-of-range TermId {c}"
    childSids := childSids.push sid
  let cls := opTypingClass op
  if let some res ← inferCoreAndArithSort a cls children childSids then
    return res
  if let some res ← inferBvSort a cls children childSids then
    return res
  inferArraySeqBinderSort a op cls hintSort? children childSids

/-- Sort-check and hash-cons an operator node `(op children...)` in `O(arity)` time. -/
public def DagArena.internOp (a : DagArena) (op : NodeOp) (children : Array UInt32)
    (hintSort? : Option UInt32 := none) : Except String (DagArena × UInt32) := do
  let (a, resSid) ← inferOpSort a op children hintSort?
  let payload : NodePayload :=
    if op == .forallB || op == .existsB || op == .lambdaB then .pooled children
    else mkOpPayload children
  return a.internKey { op, sortId := resSid, payload }

end LeanQbe.T.Examples.Cpc.Stage1
