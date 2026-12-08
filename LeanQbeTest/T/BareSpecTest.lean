/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.Bare.Syntax
import LeanQbe.T.Frontend.Bare.Parser
import LeanQbe.T.Frontend.Bare.Wf
import LeanQbe.T.Frontend.Bare.Utf8
import LeanQbe.T.Frontend.Bare.Varint
import LeanQbe.T.Frontend.Bare.Denote
import LeanQbe.T.Frontend.Bare.Rom
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.Bare.Syntax
meta import LeanQbe.T.Frontend.Bare.Parser
meta import LeanQbe.T.Frontend.Bare.Wf
meta import LeanQbe.T.Frontend.Bare.Utf8
meta import LeanQbe.T.Frontend.Bare.Varint
meta import LeanQbe.T.Frontend.Bare.Denote
meta import LeanQbe.T.Frontend.Bare.Rom
meta import LeanQbe.T.Native.Std3Guard

/-!
# Comprehensive BARE (`draft-devault-bare-15`) Specification & Codec Test Suite

M6-isolated leaf test covering:
* `#assert_std3` axiom / `isUnsafe` audit across `Wf`, `Utf8`, `Varint`, `Denote`, and `Rom`.
* Official `baremessages.org` schema end-to-end parse, Wf check, `"BAR1"` ROM compile/decode,
  tag lookups, type reconstruction, and concrete wire round-trips.
* Strict `draft-devault-bare-15` §3.1/3.2 ABNF parser positive and negative tests.
* Static well-formedness (`checkSchema`) positive and negative tests (acyclicity, def-before-use,
  `void` placement, `N >= 1`, empty aggregates, `map` key rules, §2.3 nominal union uniqueness).
* Canonical varint/ZigZag, IEEE 754 `f32`/`f64` bit preservation, strict `bool`/`optional`,
  strict RFC 3629 UTF-8, wire-order-preserving duplicate-rejecting `map`, `enum`/`union` tags,
  trailing bytes, and malformed `"BAR1"` ROM rejection.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BareSpecTest

open LeanQbe.T.Frontend.Bare
open LeanQbe.T.Native.Std3Guard

/-! ## 1. Kernel Axiom & Purity Guards (`<= std3`, `0` unsafe) -/

#assert_std3 LeanQbe.T.Frontend.Bare.checkSchema_wf
#assert_std3 LeanQbe.T.Frontend.Bare.minWireBytes_pos_of_ne_void
#assert_std3 LeanQbe.T.Frontend.Bare.fromUTF8?_toUTF8
#assert_std3 LeanQbe.T.Frontend.Bare.toUTF8_of_fromUTF8?
#assert_std3 LeanQbe.T.Frontend.Bare.decodeUintAt_encodeUint_append
#assert_std3 LeanQbe.T.Frontend.Bare.encodeUint_of_decodeUintAt
#assert_std3 LeanQbe.T.Frontend.Bare.decodeIntAt_encodeInt_append
#assert_std3 LeanQbe.T.Frontend.Bare.encodeInt_of_decodeIntAt
#assert_std3 LeanQbe.T.Frontend.Bare.minWireBytes_le_encode
#assert_std3 LeanQbe.T.Frontend.Bare.decode_encode
#assert_std3 LeanQbe.T.Frontend.Bare.decodeExact_encode
#assert_std3 LeanQbe.T.Frontend.Bare.encode_of_decodeAt
#assert_std3 LeanQbe.T.Frontend.Bare.decode_encode_inj
#assert_std3 LeanQbe.T.Frontend.Bare.encode_of_decodeExact
#assert_std3 LeanQbe.T.Frontend.Bare.decodeExact_encode_iff
#assert_std3 LeanQbe.T.Frontend.Bare.decodeRom_encodeRom
#assert_std3 LeanQbe.T.Frontend.Bare.encodeRom_of_decodeRom
#assert_std3 LeanQbe.T.Frontend.Bare.decodeRom_encodeRom_inj
#assert_std3 LeanQbe.T.Frontend.Bare.romNode_child_lt
#assert_std3 LeanQbe.T.Frontend.Bare.compileResolvedTy_wf
#assert_std3 LeanQbe.T.Frontend.Bare.compileSchema_wf

/-! ## 2. Helpers -/

private def mkBytes (xs : List UInt8) : ByteArray :=
  ⟨⟨xs⟩⟩

private def checkParseOk (src : String) : Bool :=
  (parseSchema src).toOption.isSome

private def checkParseErr (src : String) : Bool :=
  !(parseSchema src).toOption.isSome

private def checkExprOk (src : String) : Bool :=
  (parseTypeExpr src).toOption.isSome

private def checkExprErr (src : String) : Bool :=
  !(parseTypeExpr src).toOption.isSome

private def checkWfOk (src : String) : Bool :=
  match parseSchema src with
  | .error _ => false
  | .ok raw => (checkSchema raw).toOption.isSome

private def checkWfErr (src : String) : Bool :=
  match parseSchema src with
  | .error _ => false
  | .ok raw => !(checkSchema raw).toOption.isSome

private def resolveDecl? (src decl : String) : Option ResolvedTy :=
  match parseSchema src with
  | .error _ => none
  | .ok raw =>
    match checkSchema raw with
    | .error _ => none
    | .ok rs => (rs.findDecl? decl).map (·.ty)

private def roundTripOk (t : ResolvedTy) (v : BareVal) : Bool :=
  valWfB t v && decodeExact t (encode t v) == some v

private def enumNormAux (k : Nat) : List UInt64 → List (String × UInt64)
  | [] => []
  | t :: ts => (s!"V{k}", t) :: enumNormAux (k + 1) ts

private def normEnumTags (vs : List (String × UInt64)) : List (String × UInt64) :=
  enumNormAux 0 (sortU64List (vs.map Prod.snd))

private def stripKeyNames : KeyTy → KeyTy
  | .enum vs => .enum (normEnumTags vs)
  | k => k

mutual
  private def stripNames (t : ResolvedTy) : ResolvedTy :=
    match t with
    | .enum vs => .enum (normEnumTags vs)
    | .optional inner => .optional (stripNames inner)
    | .list elem len? => .list (stripNames elem) len?
    | .map k v => .map (stripKeyNames k) (stripNames v)
    | .union arms => .union (stripArms arms)
    | .struct fs => .struct (stripFields 0 fs)
    | other => other
  termination_by sizeOf t

  private def stripArms (arms : List (UInt64 × ResolvedTy)) : List (UInt64 × ResolvedTy) :=
    match arms with
    | [] => []
    | (tag, ty) :: rest => (tag, stripNames ty) :: stripArms rest
  termination_by sizeOf arms

  private def stripFields (k : Nat) (fs : List (String × ResolvedTy)) :
      List (String × ResolvedTy) :=
    match fs with
    | [] => []
    | (_, ty) :: rest => (s!"f{k}", stripNames ty) :: stripFields (k + 1) rest
  termination_by sizeOf fs
end

/-! ## 3. Official `baremessages.org` End-to-End Schema & Wire Vectors -/

private def bareMessagesSchema : String :=
"# Official baremessages.org specification example\n" ++
"type PublicKey data[128]\n" ++
"type Time str # ISO 8601\n\n" ++
"type Department enum {\n" ++
"  ACCOUNTING\n" ++
"  ADMINISTRATION\n" ++
"  CUSTOMER_SERVICE\n" ++
"  DEVELOPMENT\n" ++
"  JUNIT = 99\n" ++
"}\n\n" ++
"type Address struct {\n" ++
"  address: list<str>[4] # Street, city, state, country\n" ++
"  city: str\n" ++
"  state: str\n" ++
"  country: str\n" ++
"}\n\n" ++
"type Customer struct {\n" ++
"  name: str\n" ++
"  email: str\n" ++
"  address: Address\n" ++
"  orders: list<struct {\n" ++
"    orderId: i64\n" ++
"    quantity: i32\n" ++
"  }>\n" ++
"  metadata: map<str><data>\n" ++
"}\n\n" ++
"type Employee struct {\n" ++
"  name: str\n" ++
"  email: str\n" ++
"  address: Address\n" ++
"  department: Department\n" ++
"  hireDate: Time\n" ++
"  publicKey: optional<PublicKey>\n" ++
"  metadata: map<str><data>\n" ++
"}\n\n" ++
"type TerminatedEmployee void\n\n" ++
"type Person union {\n" ++
"  | Customer\n" ++
"  | Employee\n" ++
"  | TerminatedEmployee\n" ++
"}\n"

#guard checkWfOk bareMessagesSchema

private def compiledOfficial? : Option CompiledSchema :=
  match parseSchema bareMessagesSchema with
  | .ok raw =>
    match checkSchema raw with
    | .ok rs => (compileSchema rs).toOption
    | .error _ => none
  | .error _ => none

#guard compiledOfficial?.isSome
#guard (compiledOfficial?.map (·.declTids.length)) == some 8
#guard match compiledOfficial? with
  | some cs => romWfB cs.rom && decodeRom (encodeRom cs.rom) == some cs.rom
  | none => false

private def sampleAddr : BareVal :=
  .struct [
    .list [.str "1600 Amphitheatre", .str "Suite A", .str "CA", .str "US"],
    .str "Mountain View",
    .str "CA",
    .str "US"
  ]

private def sampleKey128 : ByteArray :=
  mkBytes (List.replicate 128 0x5A)

private def sampleCustomerPerson : BareVal :=
  .union 0 (.struct [
    .str "Alice Example",
    .str "alice@example.org",
    sampleAddr,
    .list [.struct [.i64 42, .i32 (-3)]],
    .map [(.str "tier", .data (mkBytes [0x01, 0x02]))]
  ])

private def sampleEmployeePerson : BareVal :=
  .union 1 (.struct [
    .str "Bob Builder",
    .str "bob@example.org",
    sampleAddr,
    .enum 99,
    .str "2026-01-15T00:00:00Z",
    .optional (some (.data sampleKey128)),
    .map []
  ])

private def sampleTerminatedPerson : BareVal :=
  .union 2 .void

#guard match compiledOfficial?, resolveDecl? bareMessagesSchema "Person" with
  | some cs, some personTy =>
    match cs.declTids.find? (fun p => p.1 == "Person") with
    | some (_, tid) =>
      (match romToResolvedTy? cs.rom tid with
       | some rty =>
         stripNames rty == stripNames personTy &&
         encode rty sampleCustomerPerson == encode personTy sampleCustomerPerson &&
         roundTripOk rty sampleCustomerPerson
       | none => false) &&
        if h : tid < cs.rom.nodes.size then
          let pnode := cs.rom.nodes[tid]
          (romUnionFindTag? cs.rom pnode 0).isSome &&
          (romUnionFindTag? cs.rom pnode 1).isSome &&
          (romUnionFindTag? cs.rom pnode 2).isSome &&
          (romUnionFindTag? cs.rom pnode 3).isNone
        else false
    | none => false
  | _, _ => false

#guard match compiledOfficial? with
  | some cs =>
    match cs.declTids.find? (fun p => p.1 == "Department") with
    | some (_, tid) =>
      if h : tid < cs.rom.nodes.size then
        let dnode := cs.rom.nodes[tid]
        romEnumHasTagB cs.rom dnode 0 &&
        romEnumHasTagB cs.rom dnode 3 &&
        romEnumHasTagB cs.rom dnode 99 &&
        !romEnumHasTagB cs.rom dnode 4
      else false
    | none => false
  | none => false

#guard match resolveDecl? bareMessagesSchema "Person" with
  | some personTy =>
    roundTripOk personTy sampleCustomerPerson &&
    roundTripOk personTy sampleEmployeePerson &&
    roundTripOk personTy sampleTerminatedPerson &&
    encode personTy sampleTerminatedPerson == mkBytes [0x02] &&
    (decodeExact personTy (mkBytes [0x02, 0x00])).isNone
  | none => false

#guard match resolveDecl? bareMessagesSchema "Person" with
  | some personTy =>
    let badAddr : BareVal :=
      .struct [.list [.str "only", .str "three", .str "items"], .str "c", .str "s", .str "u"]
    let badCust : BareVal :=
      .union 0 (.struct [.str "A", .str "e", badAddr, .list [], .map []])
    !valWfB personTy badCust &&
    !(valWfB personTy (.union 1 (.struct [
      .str "Bob", .str "b@e", sampleAddr, .enum 4, .str "2026", .optional none, .map []])))
  | none => false

/-! ## 4. Strict `draft-devault-bare-15` §3.1/3.2 ABNF Parser Tests -/

#guard checkParseOk "# leading\ntype\tA\t u8\n# trailing without LF"
#guard checkParseOk "type A # comment\r\n u8"
#guard checkParseOk "type Foo2Bar struct {\n  x:u8\n  alphaBeta : str\n}"
#guard checkParseOk "type E enum {\n  FOO_1\n  BAR_2 = 10\n}"
#guard checkParseOk "type U union { | u8 | str | }"
#guard checkParseOk "type U union { u8 | str }"
#guard checkParseOk "type U union { u8 = 5 | bool = 10 | void }"
#guard checkParseOk "type M map<str><list<optional<data[4]>>[2]>"

-- Lowercase primitive names vs uppercase user-type-names (§3.2 case sensitivity)
#guard checkParseErr ""
#guard checkParseErr "# comment only\n   \t\n"
#guard checkParseErr "Type A u8"
#guard checkParseOk "type A U8"
#guard checkWfErr "type A U8"
#guard checkWfErr "type A Bool"
#guard checkWfErr "type A Void"
#guard checkWfErr "type A String"
#guard checkWfOk "type Bool u8\ntype A Bool"
#guard checkParseErr "type A u8\r\n"
#guard checkParseErr "type foo u8"
#guard checkParseErr "type Foo_Bar u8"
#guard checkParseErr "type E enum { foo }"
#guard checkParseErr "type S struct { foo1: u8 }"
#guard checkParseErr "type S struct { foo_bar: u8 }"
#guard checkParseErr "type A []u8"
#guard checkParseErr "type A data<4>"
#guard checkParseErr "type A map[u8]str"
#guard checkParseErr "type E enum u8 { A }"
#guard checkParseErr "type E enum {}"
#guard checkParseErr "type S struct {}"
#guard checkParseErr "type U union {}"
#guard checkParseOk "type A u8 type B u8"
#guard checkParseErr "type A struct { x: u8 }type B u8"
#guard checkParseErr "type A u8; type B u8"
#guard checkExprOk "list<list<u8>[2]>[3]"
#guard checkExprErr "list<u8> trailing"
#guard checkExprErr "list<u8>[0x10]"

/-! ## 5. Static Well-Formedness (`Wf`) Tests -/

-- Recursive & out-of-order definitions rejected
#guard checkWfErr "type A list<A>"
#guard checkWfErr "type A optional<A>"
#guard checkWfErr "type A struct { a: A }"
#guard checkWfErr "type A union { A | u8 }"
#guard checkWfErr "type A map<A><u8>"
#guard checkWfErr "type A B\ntype B A"
#guard checkWfErr "type A B\ntype B u8"
#guard checkWfErr "type A u8\ntype A str"

-- `void` permitted ONLY top-level or inside `union`
#guard checkWfOk "type V void"
#guard checkWfOk "type U union { void | u8 }"
#guard checkWfOk "type V void\ntype U union { V | u8 }"
#guard checkWfErr "type Ov optional<void>"
#guard checkWfErr "type Lv list<void>"
#guard checkWfErr "type Lfv list<void>[1]"
#guard checkWfErr "type Mk map<void><u8>"
#guard checkWfErr "type Mv map<str><void>"
#guard checkWfErr "type Sv struct { x: void }"
#guard checkWfErr "type V void\ntype Sv struct { x: V }"
#guard checkWfErr "type V void\ntype Lv list<V>"
#guard checkWfErr "type V void\ntype Ov optional<V>"
#guard checkWfErr "type V void\ntype Mv map<str><V>"

-- Fixed length `1 <= N <= 2^64 - 1`
#guard checkWfErr "type D0 data[0]"
#guard checkWfErr "type L0 list<u8>[0]"
#guard checkWfErr "type Dbig data[18446744073709551616]"
#guard checkWfOk "type D1 data[1]\ntype Dmax data[18446744073709551615]"

-- Enum / struct / union duplicates & sequential tag assignment
#guard checkWfErr "type E enum { A A }"
#guard checkWfErr "type E enum { A = 1 B = 1 }"
#guard checkWfErr "type E enum { A B = 0 }"
#guard checkWfErr "type E enum { A = 18446744073709551615 B }"
#guard checkWfErr "type S struct { x: u8 x: str }"
#guard checkWfErr "type U union { u8 = 1 | str = 1 }"
#guard checkWfErr "type U union { u8 | str = 0 }"
#guard checkWfErr "type U union { u8 = 2 | str | bool = 3 }"
#guard checkWfErr "type U union { u8 = 18446744073709551615 | str }"

-- §2.3 Union uniqueness: nominal on user types, structural on anonymous types
#guard checkWfOk "type A u8\ntype B u8\ntype U union { A | B }"
#guard checkWfOk "type V1 void\ntype V2 void\ntype U union { V1 | V2 }"
#guard checkWfOk "type A u8\ntype U union { A | u8 }"
#guard checkWfErr "type A u8\ntype U union { A | A }"
#guard checkWfErr "type U union { u8 | u8 }"
#guard checkWfErr "type U union { void | void }"
#guard checkWfErr "type U union { list<u8> | list<u8> }"
#guard checkWfErr "type U union { struct { x: u8 } | struct { x: u8 } }"

-- §2.4 `map<K><V>` key restrictions (13 valid key classes; floats/data/void/aggregates rejected)
#guard checkWfOk (
  "type E enum { A B }\n" ++
  "type K str\n" ++
  "type S struct {\n" ++
  "  a: map<uint><u8> b: map<int><u8> c: map<u8><u8> d: map<u16><u8>\n" ++
  "  e: map<u32><u8> f: map<u64><u8> g: map<i8><u8> h: map<i16><u8>\n" ++
  "  i: map<i32><u8> j: map<i64><u8> k: map<bool><u8> l: map<K><u8> m: map<E><u8>\n}"
)
#guard checkWfErr "type M map<f32><u8>"
#guard checkWfErr "type M map<f64><u8>"
#guard checkWfErr "type M map<data><u8>"
#guard checkWfErr "type M map<data[4]><u8>"
#guard checkWfErr "type M map<optional<u8>><u8>"
#guard checkWfErr "type M map<list<u8>><u8>"
#guard checkWfErr "type M map<map<u8><u8>><u8>"
#guard checkWfErr "type M map<struct { x: u8 }><u8>"
#guard checkWfErr "type M map<union { u8 | str }><u8>"
#guard checkWfErr "type F f64\ntype M map<F><u8>"

-- Verified enum auto-tags & minWireBytes
#guard match resolveDecl? "type E enum { A B = 5 C }" "E" with
  | some (.enum vs) => vs == [("A", 0), ("B", 5), ("C", 6)]
  | _ => false
#guard (resolveDecl? "type V void" "V").map ResolvedTy.minWireBytes == some 0
#guard (resolveDecl? "type U union { void }" "U").map ResolvedTy.minWireBytes == some 1

/-! ## 6. Canonical Varint, ZigZag, IEEE 754, & UTF-8 Primitives -/

-- ULEB128 exact octets & negative vectors
#guard encodeUint 0 == mkBytes [0x00]
#guard encodeUint 127 == mkBytes [0x7F]
#guard encodeUint 128 == mkBytes [0x80, 0x01]
#guard encodeUint 16383 == mkBytes [0xFF, 0x7F]
#guard encodeUint 16384 == mkBytes [0x80, 0x80, 0x01]
#guard encodeUint (UInt64.ofNat (2^64 - 1)) ==
  mkBytes [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01]

#guard decodeUintAt (encodeUint 0) 0 == some (0, 1)
#guard decodeUintAt (encodeUint (UInt64.ofNat (2^64 - 1))) 0 ==
  some (UInt64.ofNat (2^64 - 1), 10)
-- Overlong / 10th-byte >= 0x02 / 11-byte / truncated varints rejected
#guard (decodeUintAt (mkBytes [0x80, 0x00]) 0).isNone
#guard (decodeUintAt (mkBytes [0x81, 0x00]) 0).isNone
#guard (decodeUintAt (mkBytes [0x80, 0x80, 0x00]) 0).isNone
#guard (decodeUintAt
  (mkBytes [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02]) 0).isNone
#guard (decodeUintAt (mkBytes [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01])
  0).isNone
#guard (decodeUintAt (mkBytes []) 0).isNone
#guard (decodeUintAt (mkBytes [0x80]) 0).isNone

-- ZigZag signed 64-bit extremes & rejection of non-canonical encoding
#guard encodeInt 0 == mkBytes [0x00]
#guard encodeInt (-1) == mkBytes [0x01]
#guard encodeInt 1 == mkBytes [0x02]
#guard encodeInt (-2) == mkBytes [0x03]
#guard decodeIntAt (encodeInt (Int64.ofInt (-(2^63)))) 0 ==
  some (Int64.ofInt (-(2^63)), 10)
#guard decodeIntAt (encodeInt (Int64.ofInt (2^63 - 1))) 0 ==
  some (Int64.ofInt (2^63 - 1), 10)
#guard (decodeIntAt (mkBytes [0x80, 0x00]) 0).isNone

-- Strict RFC 3629 UTF-8 (`utf8ValidBytes` & `decodeExact .str`)
#guard utf8ValidBytes (mkBytes []) == true
#guard utf8ValidBytes ("€🦀".toUTF8) == true
-- Overlong 2/3/4-byte
#guard utf8ValidBytes (mkBytes [0xC0, 0x80]) == false
#guard utf8ValidBytes (mkBytes [0xC1, 0xBF]) == false
#guard utf8ValidBytes (mkBytes [0xE0, 0x80, 0x80]) == false
#guard utf8ValidBytes (mkBytes [0xE0, 0x9F, 0xBF]) == false
#guard utf8ValidBytes (mkBytes [0xF0, 0x80, 0x80, 0x80]) == false
#guard utf8ValidBytes (mkBytes [0xF0, 0x8F, 0xBF, 0xBF]) == false
-- UTF-16 surrogates U+D800..U+DFFF
#guard utf8ValidBytes (mkBytes [0xED, 0xA0, 0x80]) == false
#guard utf8ValidBytes (mkBytes [0xED, 0xBF, 0xBF]) == false
-- > U+10FFFF, stray continuations, truncated multibyte
#guard utf8ValidBytes (mkBytes [0xF4, 0x90, 0x80, 0x80]) == false
#guard utf8ValidBytes (mkBytes [0x80]) == false
#guard utf8ValidBytes (mkBytes [0xC2]) == false
#guard utf8ValidBytes (mkBytes [0xE2, 0x82]) == false
#guard utf8ValidBytes (mkBytes [0xF0, 0x9F, 0x92]) == false

/-! ## 7. Wire Codec Positive & Negative Vectors (`Denote`) -/

-- IEEE 754 `f32`/`f64` exact bit preservation (incl. `-0.0` and distinct NaN payloads)
#guard roundTripOk .f32 (.f32 0x80000000)
#guard roundTripOk .f32 (.f32 0x7FC00001)
#guard roundTripOk .f32 (.f32 0x7F800001)
#guard roundTripOk .f64 (.f64 0x8000000000000000)
#guard roundTripOk .f64 (.f64 0x7FF8123456789ABC)
#guard roundTripOk .f32 (BareVal.ofFloat32 (1.5 : Float32))
#guard roundTripOk .f64 (BareVal.ofFloat64 (-3.25 : Float))

-- Little-endian fixed widths
#guard encode .u16 (.u16 0x1234) == mkBytes [0x34, 0x12]
#guard encode .i8 (.i8 (-1)) == mkBytes [0xFF]
#guard encode .i16 (.i16 (-2)) == mkBytes [0xFE, 0xFF]
#guard (decodeExact .u32 (mkBytes [0x01, 0x02, 0x03])).isNone
#guard (decodeExact .u32 (mkBytes [0x01, 0x02, 0x03, 0x04, 0x05])).isNone

-- Strict `bool` & `optional` (reject >= 0x02 and trailing bytes)
#guard roundTripOk .bool (.bool false) && roundTripOk .bool (.bool true)
#guard (decodeExact .bool (mkBytes [0x02])).isNone
#guard (decodeExact .bool (mkBytes [0xFF])).isNone
#guard (decodeExact .bool (mkBytes [0x00, 0x00])).isNone

#guard roundTripOk (.optional .u8) (.optional none)
#guard roundTripOk (.optional .u8) (.optional (some (.u8 42)))
#guard (decodeExact (.optional .u8) (mkBytes [0x02])).isNone
#guard (decodeExact (.optional .u8) (mkBytes [0x01])).isNone
#guard (decodeExact (.optional .u8) (mkBytes [0x00, 0x2A])).isNone

-- Strict `str`, `data`, `data[N]`, `list`, `list[N]`
#guard roundTripOk .str (.str "€🦀")
#guard (decodeExact .str (mkBytes [0x02, 0xC0, 0x80])).isNone
#guard (decodeExact .str (mkBytes [0x03, 0xED, 0xA0, 0x80])).isNone
#guard (decodeExact .str (mkBytes [0x01, 0x80])).isNone

#guard encode (.data (some 4)) (.data (mkBytes [1, 2, 3, 4])) == mkBytes [1, 2, 3, 4]
#guard decodeExact (.data (some 4)) (mkBytes [1, 2, 3, 4]) == some (.data (mkBytes [1, 2, 3, 4]))
#guard (decodeExact (.data (some 4)) (mkBytes [1, 2, 3])).isNone
#guard (decodeExact (.data (some 4)) (mkBytes [1, 2, 3, 4, 5])).isNone

#guard encode (.list .u16 (some 2)) (.list [.u16 1, .u16 2]) == mkBytes [1, 0, 2, 0]
#guard decodeExact (.list .u16 (some 2)) (mkBytes [1, 0, 2, 0]) ==
  some (.list [.u16 1, .u16 2])
#guard (decodeExact (.list .u16 (some 2)) (mkBytes [1, 0])).isNone

-- Wire-order-preserving duplicate-key-rejecting `map`
#guard
  let mty := ResolvedTy.map .str .u8
  let mv : BareVal := .map [(.str "z", .u8 9), (.str "a", .u8 1)]
  roundTripOk mty mv
#guard
  let mty := ResolvedTy.map .str .u8
  let dupBs := mkBytes [0x02, 0x01, 0x61, 0x01, 0x01, 0x61, 0x02]
  (decodeExact mty dupBs).isNone &&
  !valWfB mty (.map [(.str "a", .u8 1), (.str "a", .u8 2)])

-- `enum` & `union` tag validation & trailing bytes rejection
#guard
  let ety := ResolvedTy.enum [("A", 0), ("B", 7)]
  roundTripOk ety (.enum 7) && (decodeExact ety (mkBytes [0x01])).isNone
#guard
  let uty := ResolvedTy.union [(0, .void), (2, .u8)]
  roundTripOk uty (.union 0 .void) &&
  roundTripOk uty (.union 2 (.u8 99)) &&
  (decodeExact uty (mkBytes [0x01])).isNone &&
  (decodeExact uty (mkBytes [0x00, 0x01])).isNone

/-! ## 8. `"BAR1"` Binary ROM Negative & Standalone Tests -/

#guard match resolveDecl? "type S struct { x: u8 y: optional<str> }" "S" with
  | some sty =>
    match compileResolvedTy sty with
    | .ok (rom, tid) =>
      romWfB rom &&
      decodeRom (encodeRom rom) == some rom &&
      romToResolvedTy? rom tid == some (.struct [("f0", .u8), ("f1", .optional .str)])
    | .error _ => false
  | none => false

-- Corrupted magic, truncated header, trailing byte, cyclic node, unsorted enum tags
#guard (decodeRom (mkBytes [0x42, 0x41, 0x52, 0x32])).isNone
#guard match compiledOfficial? with
  | some cs =>
    let img := encodeRom cs.rom
    let badMagic := mkBytes (0x43 :: img.data.toList.drop 1)
    let truncated := img.extract 0 (img.size - 1)
    let trailing := img ++ mkBytes [0x00]
    (decodeRom badMagic).isNone &&
    (decodeRom truncated).isNone &&
    (decodeRom trailing).isNone
  | none => false

#guard
  let cycRom : BareRom :=
    { maxDepth := 1
      nodes := #[{ opc := opOpt, flags := 0, minBytes := 1, a := 0, b := 0 }]
      tags := #[]
      fields := #[] }
  !romWfB cycRom && (decodeRom (encodeRom cycRom)).isNone

#guard
  let unsortedEnumRom : BareRom :=
    { maxDepth := 0
      nodes := #[{ opc := opEnum, flags := 0, minBytes := 1, a := 0, b := 2 }]
      tags := #[5, 5]
      fields := #[] }
  !romWfB unsortedEnumRom && (decodeRom (encodeRom unsortedEnumRom)).isNone

end LeanQbeTest.T.BareSpecTest
