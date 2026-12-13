module

public import LeanQbe.T.LeanLCNF.Basic

/-!
# Canonical Primitive Tag Inductives & String Decoders (`LeanLCNF.PrimOp`)

Parses built-in extern primitive names (`Nat.*`, `UIntN.*`/`USize.*`, `Array.*`, `ByteArray.*`,
`String.*`, `Char.*`, `Int.*`, `Int64.*`, `Float.*`, `getObjTagNat`,
`System.Platform.getNumBits`, `outOfBounds._redArg`) once from `String` / `List String` into small
finite tag enums via `==` classifiers (zero large string-literal pattern matchers).

All downstream lowering (`Lower`), pure/resource semantics (`Sem/P`, `Sem/ValRep`, `Sem/RcCheck`),
heap semantics (`Sem/HPrimCore`, `Sem/LowerSound0`), monomorphic boxing (`Mono/ExplicitBoxing`),
and compiler passes (`Passes/PassKit`, `Passes/SimpValue`, `Passes/Control/*`) dispatch on these
finite tag enums so proofs use single `casesOn` splits instead of 20–40-arm string `dite` trees.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.LeanLCNF

@[expose] public section

/-! ## 1. Dotted-Name Splitter, `UIntN`/`USize` Widths, and Top-Level Family Classifier -/

/-- Kernel-reducible `s.splitOn "."` (`String.splitOn` is opaque under kernel `Eq.refl`). -/
def splitDot (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | c :: cs, acc =>
      if c == '.' then String.ofList acc.reverse :: go cs [] else go cs (c :: acc)
  go s.toList []

/-- Bit width of a `UIntN` / `USize` type prefix. -/
def uintWidth? : String → Option Nat
  | "UInt8" => some 8 | "UInt16" => some 16 | "UInt32" => some 32
  | "UInt64" => some 64 | "USize" => some 64
  | _ => none

/-- Top-level built-in primitive family decoded from `splitDot name`. -/
inductive PrimFamily where
  | nat (op : String)
  | array (op : String)
  | byteArray (op : String)
  | float (op : String)
  | char (op : String)
  | int (op : String)
  | int64 (op : String)
  | uint (w : Nat) (op : String)
  | string (rest : List String)
  | getObjTagNat
  | getNumBits
  | outOfBounds

/-- Classify `splitDot name` segments into a built-in `PrimFamily` without string matchers. -/
def classifyPrimParts : List String → Option PrimFamily
  | p0 :: rest =>
    if p0 == "String" then some (.string rest)
    else if p0 == "System" then
      if rest == ["Platform", "getNumBits"] then some .getNumBits else none
    else match rest with
      | [] => if p0 == "getObjTagNat" then some .getObjTagNat else none
      | [op] =>
        if p0 == "Nat" then some (.nat op)
        else if p0 == "Array" then some (.array op)
        else if p0 == "ByteArray" then some (.byteArray op)
        else if p0 == "Float" then some (.float op)
        else if p0 == "Char" then some (.char op)
        else if p0 == "Int" then some (.int op)
        else if p0 == "Int64" then some (.int64 op)
        else if p0 == "outOfBounds" && op == "_redArg" then some .outOfBounds
        else match uintWidth? p0 with
          | some w => some (.uint w op)
          | none => none
      | _ :: _ :: _ => none
  | [] => none

/-- Classify a dotted primitive name into a built-in `PrimFamily`. -/
def classifyPrim (name : String) : Option PrimFamily :=
  classifyPrimParts (splitDot name)

/-! ## 2. `Nat.*` Primitive Tags -/

/-- Canonical `Nat.*` primitive operations (`beq`/`blt`/`ble` alias `decEq`/`decLt`/`decLe`). -/
inductive NatPrimOp where
  | add | sub | mul | div | mod
  | decEq | decLt | decLe
  | shiftRight | shiftLeft | land | lor | xor
  | pow | gcd | pred | log2 | reprFast

/-- Parse a `Nat.<op>` suffix into `NatPrimOp`. -/
def parseNatOp? (op : String) : Option NatPrimOp :=
  if op == "add" then some .add
  else if op == "sub" then some .sub
  else if op == "mul" then some .mul
  else if op == "div" then some .div
  else if op == "mod" then some .mod
  else if op == "decEq" || op == "beq" then some .decEq
  else if op == "decLt" || op == "blt" then some .decLt
  else if op == "decLe" || op == "ble" then some .decLe
  else if op == "shiftRight" then some .shiftRight
  else if op == "shiftLeft" then some .shiftLeft
  else if op == "land" then some .land
  else if op == "lor" then some .lor
  else if op == "xor" then some .xor
  else if op == "pow" then some .pow
  else if op == "gcd" then some .gcd
  else if op == "pred" then some .pred
  else if op == "log2" then some .log2
  else if op == "reprFast" then some .reprFast
  else none

/-- Runtime `lcnf_nat_slow` numeric opcode of a `NatPrimOp` (`0` for `reprFast`). -/
def NatPrimOp.opCode : NatPrimOp → Nat
  | .add => 1 | .sub => 2 | .mul => 3 | .div => 4 | .mod => 5
  | .decEq => 6 | .decLt => 7 | .decLe => 8
  | .shiftRight => 9 | .land => 10 | .lor => 11 | .xor => 12
  | .shiftLeft => 15 | .pow => 16 | .pred => 17 | .gcd => 18 | .log2 => 19
  | .reprFast => 0

/-- Binary `NatPrimOp` slow-path metadata `(code, resW, isBits)`. -/
def NatPrimOp.slowInfo? : NatPrimOp → Option (Nat × Nat × Bool)
  | .add => some (1, 64, false) | .sub => some (2, 64, false)
  | .mul => some (3, 64, false) | .div => some (4, 64, false)
  | .mod => some (5, 64, false)
  | .decEq => some (6, 8, false) | .decLt => some (7, 8, false) | .decLe => some (8, 8, false)
  | .shiftRight => some (9, 64, true)
  | .land => some (10, 64, true) | .lor => some (11, 64, true) | .xor => some (12, 64, true)
  | .shiftLeft => some (15, 64, true)
  | .pow | .gcd | .pred | .log2 | .reprFast => none

/-- `lcnf_nat_slow` operation codes by raw string name (`"ofNat" = 13`, `"toNat" = 14`). -/
def natOpCode (op : String) : Nat :=
  if op == "add" then 1 else if op == "sub" then 2 else if op == "mul" then 3
  else if op == "div" then 4 else if op == "mod" then 5 else if op == "decEq" then 6
  else if op == "decLt" then 7 else if op == "decLe" then 8 else if op == "shiftRight" then 9
  else if op == "land" then 10 else if op == "lor" then 11 else if op == "xor" then 12
  else if op == "ofNat" then 13 else if op == "toNat" then 14 else if op == "shiftLeft" then 15
  else if op == "pow" then 16 else if op == "pred" then 17 else if op == "gcd" then 18
  else if op == "log2" then 19 else 0

/-! ## 3. `UIntN.*` / `USize.*` Primitive Tags -/

/-- Canonical `UIntN.*` / `USize.*` primitive operations. -/
inductive UintPrimOp where
  | add | sub | mul | land | lor | xor | shiftLeft | shiftRight
  | div | mod | complement | neg
  | decEq | decLt | decLe
  | fromNat | ofNatLT | ofBitVec | toNat | repr
  | toUInt8 | toUInt16 | toUInt32 | toUInt64 | toFloat

/-- Parse a `UIntN.<op>` / `USize.<op>` suffix into `UintPrimOp`. -/
def parseUintOp? (op : String) : Option UintPrimOp :=
  if op == "add" then some .add
  else if op == "sub" then some .sub
  else if op == "mul" then some .mul
  else if op == "land" then some .land
  else if op == "lor" then some .lor
  else if op == "xor" then some .xor
  else if op == "shiftLeft" then some .shiftLeft
  else if op == "shiftRight" then some .shiftRight
  else if op == "div" then some .div
  else if op == "mod" then some .mod
  else if op == "complement" then some .complement
  else if op == "neg" then some .neg
  else if op == "decEq" || op == "beq" then some .decEq
  else if op == "decLt" || op == "blt" then some .decLt
  else if op == "decLe" || op == "ble" then some .decLe
  else if op == "ofNat" then some .fromNat
  else if op == "ofNatLT" then some .ofNatLT
  else if op == "ofBitVec" then some .ofBitVec
  else if op == "toNat" || op == "toBitVec" then some .toNat
  else if op == "repr" then some .repr
  else if op == "toUInt8" then some .toUInt8
  else if op == "toUInt16" then some .toUInt16
  else if op == "toUInt32" then some .toUInt32
  else if op == "toUInt64" || op == "toUSize" then some .toUInt64
  else if op == "toFloat" then some .toFloat
  else none

/-! ## 4. `Int.*`, `Int64.*`, `Char.*`, and `Float.*` Primitive Tags -/

/-- Canonical `Int.*` primitive operations (`tdiv` = arity 2, `divExact` = arity 3). -/
inductive IntPrimOp where
  | fromNat | negSucc | neg | add | sub | mul
  | ediv | emod | tdiv | divExact | tmod
  | natAbs | decEq | decLt | decLe | decNonneg

/-- Parse an `Int.<op>` suffix into `IntPrimOp`. -/
def parseIntOp? (op : String) : Option IntPrimOp :=
  if op == "ofNat" then some .fromNat
  else if op == "negSucc" then some .negSucc
  else if op == "neg" then some .neg
  else if op == "add" then some .add
  else if op == "sub" then some .sub
  else if op == "mul" then some .mul
  else if op == "ediv" then some .ediv
  else if op == "emod" then some .emod
  else if op == "tdiv" then some .tdiv
  else if op == "divExact" then some .divExact
  else if op == "tmod" then some .tmod
  else if op == "natAbs" then some .natAbs
  else if op == "decEq" then some .decEq
  else if op == "decLt" then some .decLt
  else if op == "decLe" then some .decLe
  else if op == "decNonneg" then some .decNonneg
  else none

/-- Runtime `lcnf_int_op` numeric opcode of an `IntPrimOp`. -/
def IntPrimOp.opCode : IntPrimOp → Nat
  | .fromNat => 1 | .negSucc => 2 | .neg => 3 | .add => 4 | .sub => 5 | .mul => 6
  | .ediv => 7 | .emod => 8 | .natAbs => 9
  | .decEq => 10 | .decLt => 11 | .decLe => 12
  | .tdiv | .divExact => 14 | .tmod => 15 | .decNonneg => 16

/-- `lcnf_int_op` operation codes by raw string name (`"ofInt64" = 13`). -/
def intOpCode (op : String) : Nat :=
  match parseIntOp? op with
  | some t => t.opCode
  | none => if op == "ofInt64" then 13 else 0

/-- Canonical Phase-1 `Int64.*` primitive operations. -/
inductive Int64PrimOp where
  | fromNat | toInt | decEq | decLt | decLe
  | add | sub | mul | land | lor | xor | neg | complement

/-- Parse an `Int64.<op>` suffix into `Int64PrimOp`. -/
def parseInt64Op? (op : String) : Option Int64PrimOp :=
  if op == "ofNat" then some .fromNat
  else if op == "toInt" then some .toInt
  else if op == "decEq" then some .decEq
  else if op == "decLt" then some .decLt
  else if op == "decLe" then some .decLe
  else if op == "add" then some .add
  else if op == "sub" then some .sub
  else if op == "mul" then some .mul
  else if op == "land" then some .land
  else if op == "lor" then some .lor
  else if op == "xor" then some .xor
  else if op == "neg" then some .neg
  else if op == "complement" then some .complement
  else none

/-- Map two's-complement wrapping `Int64PrimOp` operations to `UintPrimOp`. -/
def Int64PrimOp.toUintOp? : Int64PrimOp → Option UintPrimOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .land => some .land | .lor => some .lor | .xor => some .xor
  | .neg => some .neg | .complement => some .complement
  | .fromNat | .toInt | .decEq | .decLt | .decLe => none

/-- Canonical `Char.*` primitive operations. -/
inductive CharPrimOp where
  | fromNat | ofNatAux | utf8Size

/-- Parse a `Char.<op>` suffix into `CharPrimOp`. -/
def parseCharOp? (op : String) : Option CharPrimOp :=
  if op == "ofNat" then some .fromNat
  else if op == "ofNatAux" then some .ofNatAux
  else if op == "utf8Size" then some .utf8Size
  else none

/-- Canonical `Float.*` primitive operations (`idCast` covers `{to,of}{Bits,Model}`;
`binExt` / `unExt` group `libm` / `toString` runtime-only operations by `(code, resW)`). -/
inductive FloatPrimOp where
  | idCast | ofScientific
  | add | sub | mul | div | beq | decLt | decLe
  | neg | abs | sqrt | isNaN | isInf | isFinite
  | toUInt64 | toUInt32 | toUInt16 | toUInt8 | toInt64
  | binExt (code : Nat)
  | unExt (code : Nat)

/-- Parse a `Float.<op>` suffix into `FloatPrimOp`. -/
def parseFloatOp? (op : String) : Option FloatPrimOp :=
  if op == "toBits" || op == "ofBits" || op == "toModel" || op == "ofModel" then some .idCast
  else if op == "ofScientific" then some .ofScientific
  else if op == "add" then some .add
  else if op == "sub" then some .sub
  else if op == "mul" then some .mul
  else if op == "div" then some .div
  else if op == "beq" then some .beq
  else if op == "decLt" || op == "lt" then some .decLt
  else if op == "decLe" || op == "le" then some .decLe
  else if op == "pow" then some (.binExt 7)
  else if op == "atan2" then some (.binExt 8)
  else if op == "minimum" then some (.binExt 9)
  else if op == "maximum" then some (.binExt 10)
  else if op == "neg" then some .neg
  else if op == "abs" then some .abs
  else if op == "sqrt" then some .sqrt
  else if op == "sin" then some (.unExt 3)
  else if op == "cos" then some (.unExt 4)
  else if op == "tan" then some (.unExt 5)
  else if op == "exp" then some (.unExt 6)
  else if op == "log" then some (.unExt 7)
  else if op == "floor" then some (.unExt 8)
  else if op == "ceil" then some (.unExt 9)
  else if op == "round" then some (.unExt 10)
  else if op == "isNaN" then some .isNaN
  else if op == "isInf" then some .isInf
  else if op == "isFinite" then some .isFinite
  else if op == "toUInt64" then some .toUInt64
  else if op == "toUInt32" then some .toUInt32
  else if op == "toUInt16" then some .toUInt16
  else if op == "toUInt8" then some .toUInt8
  else if op == "toInt64" then some .toInt64
  else if op == "toString" then some (.unExt 20)
  else none

/-- Binary `lcnf_float_bin` `(opcode, resW)` of a `FloatPrimOp`. -/
def FloatPrimOp.binCode? : FloatPrimOp → Option (Nat × Nat)
  | .add => some (0, 64) | .sub => some (1, 64) | .mul => some (2, 64) | .div => some (3, 64)
  | .beq => some (4, 8) | .decLt => some (5, 8) | .decLe => some (6, 8)
  | .binExt c => some (c, 64)
  | _ => none

/-- Unary `lcnf_float_un` `(opcode, resW)` of a `FloatPrimOp`. -/
def FloatPrimOp.unCode? : FloatPrimOp → Option (Nat × Nat)
  | .neg => some (0, 64) | .abs => some (1, 64) | .sqrt => some (2, 64)
  | .isNaN => some (11, 8) | .isInf => some (12, 8) | .isFinite => some (13, 8)
  | .toUInt64 => some (14, 64) | .toUInt32 => some (16, 32)
  | .toUInt16 => some (17, 16) | .toUInt8 => some (18, 8)
  | .toInt64 => some (19, 64) | .unExt c => some (c, 64)
  | _ => none

/-! ## 5. `String.*`, `Array.*`, and `ByteArray.*` Primitive Tags -/

/-- Canonical Phase-1 `String.*` primitive operations (6 base + 12 cursor/list extensions). -/
inductive StringPrimOp where
  | length | utf8ByteSize | propagateMark | append | decEq | decidableLT
  | toList | ofList | push | compare
  | posGet2 | posGet3 | posNext2 | posNext3 | posAtEnd | posIsValid | posExtract | posUtf8Byte

/-- Parse `String.<rest>` segments into `StringPrimOp`. -/
def parseStringOp? (parts : List String) : Option StringPrimOp :=
  if parts == ["length"] || parts == ["Internal", "length"] then some .length
  else if parts == ["utf8ByteSize"] then some .utf8ByteSize
  else if parts == ["propagateMark"] then some .propagateMark
  else if parts == ["append"] || parts == ["Internal", "append"] then some .append
  else if parts == ["decEq"] then some .decEq
  else if parts == ["decidableLT"] then some .decidableLT
  else if parts == ["toListImpl"] || parts == ["data"] then some .toList
  else if parts == ["ofList"] || parts == ["mk"] then some .ofList
  else if parts == ["push"] then some .push
  else if parts == ["compare"] then some .compare
  else if parts == ["get"] || parts == ["get!"] || parts == ["Internal", "get"] ||
      parts == ["Pos", "Raw", "get"] || parts == ["Pos", "Raw", "get!"] then some .posGet2
  else if parts == ["get'"] || parts == ["decodeChar"] ||
      parts == ["Pos", "Raw", "get'"] then some .posGet3
  else if parts == ["next"] || parts == ["Internal", "next"] ||
      parts == ["Pos", "Raw", "next"] then some .posNext2
  else if parts == ["Pos", "next"] || parts == ["Pos", "Raw", "next'"] then some .posNext3
  else if parts == ["atEnd"] || parts == ["Internal", "atEnd"] ||
      parts == ["Pos", "Raw", "atEnd"] then some .posAtEnd
  else if parts == ["Pos", "Raw", "isValid"] then some .posIsValid
  else if parts == ["extract"] || parts == ["Internal", "extract"] ||
      parts == ["Pos", "Raw", "extract"] then some .posExtract
  else if parts == ["getUTF8Byte"] || parts == ["getUtf8Byte"] ||
      parts == ["Internal", "getUTF8Byte"] then some .posUtf8Byte
  else none

/-- Canonical `Array.*` primitive operations (preserving exact arities). -/
inductive ArrayPrimOp where
  | empty | mkEmpty | mk | toList | push | replicate | size | usize
  | getBang | getBangBorrowed | get | getBorrowed | uget | ugetBorrowed
  | setBang | set | uset | pop | swap | swapIfInBounds | propagateMark

/-- Parse an `Array.<op>` suffix into `ArrayPrimOp`. -/
def parseArrayOp? (op : String) : Option ArrayPrimOp :=
  if op == "empty" then some .empty
  else if op == "mkEmpty" || op == "emptyWithCapacity" then some .mkEmpty
  else if op == "mk" then some .mk
  else if op == "toList" then some .toList
  else if op == "push" then some .push
  else if op == "replicate" then some .replicate
  else if op == "size" then some .size
  else if op == "usize" then some .usize
  else if op == "get!Internal" then some .getBang
  else if op == "get!InternalBorrowed" then some .getBangBorrowed
  else if op == "getInternal" then some .get
  else if op == "getInternalBorrowed" then some .getBorrowed
  else if op == "uget" then some .uget
  else if op == "ugetBorrowed" then some .ugetBorrowed
  else if op == "set!" then some .setBang
  else if op == "set" then some .set
  else if op == "uset" then some .uset
  else if op == "pop" then some .pop
  else if op == "swap" then some .swap
  else if op == "swapIfInBounds" then some .swapIfInBounds
  else if op == "propagateMark" then some .propagateMark
  else none

/-- Canonical Phase-1 `ByteArray.*` primitive operations (preserving exact arities). -/
inductive ByteArrayPrimOp where
  | empty | emptyWithCapacity | mk | data | push | size | usize
  | getBang | get | uget | setBang | set | uset
  | decEq | decidableLT | compare | propagateMark

/-- Parse a `ByteArray.<op>` suffix into `ByteArrayPrimOp`. -/
def parseByteArrayOp? (op : String) : Option ByteArrayPrimOp :=
  if op == "empty" then some .empty
  else if op == "emptyWithCapacity" then some .emptyWithCapacity
  else if op == "mk" then some .mk
  else if op == "data" then some .data
  else if op == "push" then some .push
  else if op == "size" then some .size
  else if op == "usize" then some .usize
  else if op == "get!" then some .getBang
  else if op == "get" then some .get
  else if op == "uget" then some .uget
  else if op == "set!" then some .setBang
  else if op == "set" then some .set
  else if op == "uset" then some .uset
  else if op == "beq" || op == "decEq" then some .decEq
  else if op == "decidableLT" then some .decidableLT
  else if op == "compare" then some .compare
  else if op == "propagateMark" then some .propagateMark
  else none

end

public section

/-- Exhaustive `(typeName, width)` characterization of `uintWidth? ty = some w`. -/
theorem uintWidth?_eq_some_iff {ty : String} {w : Nat} :
    uintWidth? ty = some w ↔
      (ty = "UInt8" ∧ w = 8) ∨ (ty = "UInt16" ∧ w = 16) ∨
      (ty = "UInt32" ∧ w = 32) ∨ (ty = "UInt64" ∧ w = 64) ∨
      (ty = "USize" ∧ w = 64) := by
  constructor
  · intro hw
    unfold uintWidth? uintWidth?.match_1 at hw
    by_cases h1 : ty = "UInt8"; · subst h1; cases hw; exact Or.inl ⟨rfl, rfl⟩
    rw [dite_eq_right h1] at hw
    by_cases h2 : ty = "UInt16"; · subst h2; cases hw; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [dite_eq_right h2] at hw
    by_cases h3 : ty = "UInt32"; · subst h3; cases hw; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [dite_eq_right h3] at hw
    by_cases h4 : ty = "UInt64"
    · subst h4; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [dite_eq_right h4] at hw
    by_cases h5 : ty = "USize"
    · subst h5; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    rw [dite_eq_right h5] at hw; cases hw
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

end

end LeanQbe.T.LeanLCNF
