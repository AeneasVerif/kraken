/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Syntax

/-!
# BARE (`draft-devault-bare-15`) Static Well-Formedness Validator (`Frontend.Bare.Wf`)

Pure `Init`-only static validator implementing Sections 2.1, 2.3, and 2.4 of
IETF `draft-devault-bare-15`:
* Non-empty schema with unique `user-type-name`s.
* Definition-before-use and strict acyclicity (all direct/indirect recursive types rejected).
* `void` forbidden inside `optional`, `list`, `list[N]`, `map` keys/values, and `struct` fields;
  permitted only as a top-level alias RHS or inside a `union`.
* Fixed lengths `1 ≤ N ≤ 2^64 - 1` (`data[N]` and `list<T>[N]`).
* Non-empty `enum`, `union`, `struct`; sequential `u64` tag assignment (`0`, `prev + 1`, `< 2^64`);
  unique names & tags in `enum`, unique field names in `struct`, unique tags in `union`.
* Exact Section 2.3 nominal-on-user-types / structural-on-anonymous-types uniqueness in `union`.
* `map<K><V>` key restriction to primitive/enum types (excluding `f32`, `f64`, `data`, `void`,
  aggregates).
* Proves `checkSchema_wf` and `minWireBytes_pos_of_ne_void` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Bare

@[expose] public section

/-- Exclusive upper bound `2^64` for fixed lengths and enum/union tags. -/
def u64Limit : Nat := 18446744073709551616

/-- Static well-formedness error pointing to the offending declaration & spec section. -/
structure WfError where
  typeName   : String
  sectionRef : String
  msg        : String
  deriving DecidableEq, Repr, BEq, Inhabited

instance : ToString WfError where
  toString e := s!"type {e.typeName} ({e.sectionRef}): {e.msg}"

/-- Decidable list duplicate-free predicate using `BEq`. -/
def hasNoDupsB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDupsB xs

/-- Legal BARE `map` key types per `draft-devault-bare-15` §§2.1 & 2.4. -/
inductive KeyTy : Type where
  | uint | int
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  | bool | str
  | enum (variants : List (String × UInt64))
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Normalized BARE AST preserving nominal `userRef` names for §2.3 union uniqueness
and topological indices for ROM compilation. -/
inductive NormTy : Type where
  | uint | int
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  | f32 | f64
  | bool | str
  | data (len? : Option UInt64)
  | void
  | enum (variants : List (String × UInt64))
  | optional (inner : NormTy)
  | list (elem : NormTy) (len? : Option UInt64)
  | map (key : NormTy) (val : NormTy)
  | union (arms : List (UInt64 × NormTy))
  | struct (fields : List (String × NormTy))
  | userRef (name : String) (idx : Nat)
  deriving Repr, Inhabited

end

public section

mutual
  def NormTy.beq (a b : NormTy) : Bool :=
    match a with
    | .uint => match b with | .uint => true | _ => false
    | .int => match b with | .int => true | _ => false
    | .u8 => match b with | .u8 => true | _ => false
    | .u16 => match b with | .u16 => true | _ => false
    | .u32 => match b with | .u32 => true | _ => false
    | .u64 => match b with | .u64 => true | _ => false
    | .i8 => match b with | .i8 => true | _ => false
    | .i16 => match b with | .i16 => true | _ => false
    | .i32 => match b with | .i32 => true | _ => false
    | .i64 => match b with | .i64 => true | _ => false
    | .f32 => match b with | .f32 => true | _ => false
    | .f64 => match b with | .f64 => true | _ => false
    | .bool => match b with | .bool => true | _ => false
    | .str => match b with | .str => true | _ => false
    | .void => match b with | .void => true | _ => false
    | .data x => match b with | .data y => x == y | _ => false
    | .enum x => match b with | .enum y => x == y | _ => false
    | .optional x => match b with | .optional y => NormTy.beq x y | _ => false
    | .list e1 l1 => match b with | .list e2 l2 => NormTy.beq e1 e2 && l1 == l2 | _ => false
    | .map k1 v1 => match b with | .map k2 v2 => NormTy.beq k1 k2 && NormTy.beq v1 v2 | _ => false
    | .union x => match b with | .union y => beqArms x y | _ => false
    | .struct x => match b with | .struct y => beqFields x y | _ => false
    | .userRef n1 i1 => match b with | .userRef n2 i2 => n1 == n2 && i1 == i2 | _ => false
  termination_by structural a

  def NormTy.beqArms : List (UInt64 × NormTy) → List (UInt64 × NormTy) → Bool
    | [], [] => true
    | (t1, a1) :: xs, (t2, a2) :: ys => t1 == t2 && NormTy.beq a1 a2 && beqArms xs ys
    | _, _ => false
  termination_by structural xs => xs

  def NormTy.beqFields : List (String × NormTy) → List (String × NormTy) → Bool
    | [], [] => true
    | (n1, a1) :: xs, (n2, a2) :: ys => n1 == n2 && NormTy.beq a1 a2 && beqFields xs ys
    | _, _ => false
  termination_by structural xs => xs
end

instance : BEq NormTy := ⟨NormTy.beq⟩

end

@[expose] public section

/-- Self-contained resolved BARE wire type (user type aliases unfolded, map keys validated). -/
inductive ResolvedTy : Type where
  | uint | int
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  | f32 | f64
  | bool | str
  | data (len? : Option UInt64)
  | void
  | enum (variants : List (String × UInt64))
  | optional (inner : ResolvedTy)
  | list (elem : ResolvedTy) (len? : Option UInt64)
  | map (key : KeyTy) (val : ResolvedTy)
  | union (arms : List (UInt64 × ResolvedTy))
  | struct (fields : List (String × ResolvedTy))
  deriving Repr, Inhabited

end

public section

mutual
  def ResolvedTy.beq (a b : ResolvedTy) : Bool :=
    match a with
    | .uint => match b with | .uint => true | _ => false
    | .int => match b with | .int => true | _ => false
    | .u8 => match b with | .u8 => true | _ => false
    | .u16 => match b with | .u16 => true | _ => false
    | .u32 => match b with | .u32 => true | _ => false
    | .u64 => match b with | .u64 => true | _ => false
    | .i8 => match b with | .i8 => true | _ => false
    | .i16 => match b with | .i16 => true | _ => false
    | .i32 => match b with | .i32 => true | _ => false
    | .i64 => match b with | .i64 => true | _ => false
    | .f32 => match b with | .f32 => true | _ => false
    | .f64 => match b with | .f64 => true | _ => false
    | .bool => match b with | .bool => true | _ => false
    | .str => match b with | .str => true | _ => false
    | .void => match b with | .void => true | _ => false
    | .data x => match b with | .data y => x == y | _ => false
    | .enum x => match b with | .enum y => x == y | _ => false
    | .optional x => match b with | .optional y => ResolvedTy.beq x y | _ => false
    | .list e1 l1 => match b with | .list e2 l2 => ResolvedTy.beq e1 e2 && l1 == l2 | _ => false
    | .map k1 v1 => match b with | .map k2 v2 => k1 == k2 && ResolvedTy.beq v1 v2 | _ => false
    | .union x => match b with | .union y => beqArms x y | _ => false
    | .struct x => match b with | .struct y => beqFields x y | _ => false
  termination_by structural a

  def ResolvedTy.beqArms : List (UInt64 × ResolvedTy) → List (UInt64 × ResolvedTy) → Bool
    | [], [] => true
    | (t1, a1) :: xs, (t2, a2) :: ys => t1 == t2 && ResolvedTy.beq a1 a2 && beqArms xs ys
    | _, _ => false
  termination_by structural xs => xs

  def ResolvedTy.beqFields : List (String × ResolvedTy) → List (String × ResolvedTy) → Bool
    | [], [] => true
    | (n1, a1) :: xs, (n2, a2) :: ys => n1 == n2 && ResolvedTy.beq a1 a2 && beqFields xs ys
    | _, _ => false
  termination_by structural xs => xs
end

instance : BEq ResolvedTy := ⟨ResolvedTy.beq⟩

end

@[expose] public section

/-- Embed a `KeyTy` into `ResolvedTy`. -/
def KeyTy.toResolvedTy : KeyTy → ResolvedTy
  | .uint => .uint
  | .int => .int
  | .u8 => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64
  | .i8 => .i8
  | .i16 => .i16
  | .i32 => .i32
  | .i64 => .i64
  | .bool => .bool
  | .str => .str
  | .enum vs => .enum vs

/-- Extract a legal `KeyTy` from a `ResolvedTy`, or `none` if illegal as a map key. -/
def ResolvedTy.asKeyTy? : ResolvedTy → Option KeyTy
  | .uint => some .uint
  | .int => some .int
  | .u8 => some .u8
  | .u16 => some .u16
  | .u32 => some .u32
  | .u64 => some .u64
  | .i8 => some .i8
  | .i16 => some .i16
  | .i32 => some .i32
  | .i64 => some .i64
  | .bool => some .bool
  | .str => some .str
  | .enum vs => some (.enum vs)
  | _ => none

/-- Check whether `t` is `.void`. -/
def ResolvedTy.isVoidB : ResolvedTy → Bool
  | .void => true
  | _ => false

/-- Check whether `k : KeyTy` is well-formed (non-empty enum with unique names & tags). -/
def KeyTy.wfB : KeyTy → Bool
  | .enum vs =>
    !vs.isEmpty && hasNoDupsB (vs.map Prod.fst) && hasNoDupsB (vs.map Prod.snd)
  | _ => true

mutual
  /-- Check structural invariants on `ResolvedTy` (`1 ≤ N`, non-empty enums/unions/structs,
  unique field/enum names & tags, no `void` inside `optional`/`list`/`map`/`struct`). -/
  def ResolvedTy.wfB : ResolvedTy → Bool
    | .data (some n) => n != 0
    | .enum vs =>
      !vs.isEmpty && hasNoDupsB (vs.map Prod.fst) && hasNoDupsB (vs.map Prod.snd)
    | .optional inner => !inner.isVoidB && inner.wfB
    | .list elem len? =>
      !elem.isVoidB && elem.wfB &&
        match len? with
        | none => true
        | some n => n != 0
    | .map key val => key.wfB && !val.isVoidB && val.wfB
    | .union arms =>
      !arms.isEmpty && hasNoDupsB (arms.map Prod.fst) && ResolvedTy.wfB.wfArmList arms
    | .struct fields =>
      !fields.isEmpty && hasNoDupsB (fields.map Prod.fst) && ResolvedTy.wfB.wfFieldList fields
    | _ => true
  termination_by structural t => t

  def ResolvedTy.wfB.wfArmList : List (UInt64 × ResolvedTy) → Bool
    | [] => true
    | (_, ty) :: rest => ty.wfB && ResolvedTy.wfB.wfArmList rest
  termination_by structural xs => xs

  def ResolvedTy.wfB.wfFieldList : List (String × ResolvedTy) → Bool
    | [] => true
    | (_, ty) :: rest => !ty.isVoidB && ty.wfB && ResolvedTy.wfB.wfFieldList rest
  termination_by structural xs => xs
end

def ResolvedTy.wfB.wfUnionArmsB (arms : List (UInt64 × ResolvedTy)) : Bool :=
  !arms.isEmpty && hasNoDupsB (arms.map Prod.fst) && ResolvedTy.wfB.wfArmList arms

def ResolvedTy.wfB.wfStructFieldsB (fields : List (String × ResolvedTy)) : Bool :=
  !fields.isEmpty && hasNoDupsB (fields.map Prod.fst) && ResolvedTy.wfB.wfFieldList fields

/-- Well-formedness proposition on `ResolvedTy`. -/
def ResolvedTy.Wf (t : ResolvedTy) : Prop :=
  t.wfB = true

/-- Minimum wire size in bytes of any valid encoding of `t` (`≥ 1` whenever `t ≠ .void`). -/
def ResolvedTy.minWireBytes : ResolvedTy → Nat
  | .void => 0
  | .uint | .int | .u8 | .i8 | .bool | .str | .data none => 1
  | .u16 | .i16 => 2
  | .u32 | .i32 | .f32 => 4
  | .u64 | .i64 | .f64 => 8
  | .data (some n) => n.toNat
  | .enum _ | .optional _ | .list _ none | .map _ _ | .union _ => 1
  | .list elem (some n) => n.toNat * elem.minWireBytes
  | .struct fields => sumFieldMinBytes fields
where
  sumFieldMinBytes : List (String × ResolvedTy) → Nat
    | [] => 0
    | (_, ty) :: rest => ty.minWireBytes + sumFieldMinBytes rest

mutual
  /-- Maximum structural AST depth of `t` (for stack-sizing in VM/ROM). -/
  def ResolvedTy.maxDepth : ResolvedTy → Nat
    | .optional inner => inner.maxDepth + 1
    | .list elem _ => elem.maxDepth + 1
    | .map _ val => val.maxDepth + 1
    | .union arms => ResolvedTy.maxDepth.maxArmDepth arms + 1
    | .struct fields => ResolvedTy.maxDepth.maxFieldDepth fields + 1
    | _ => 0
  termination_by structural t => t

  def ResolvedTy.maxDepth.maxArmDepth : List (UInt64 × ResolvedTy) → Nat
    | [] => 0
    | (_, ty) :: rest => max ty.maxDepth (ResolvedTy.maxDepth.maxArmDepth rest)
  termination_by structural xs => xs

  def ResolvedTy.maxDepth.maxFieldDepth : List (String × ResolvedTy) → Nat
    | [] => 0
    | (_, ty) :: rest => max ty.maxDepth (ResolvedTy.maxDepth.maxFieldDepth rest)
  termination_by structural xs => xs
end

/-- True iff `t` has a fixed, total byte-size representation with zero padding or tags. -/
def ResolvedTy.isFixedTotal : ResolvedTy → Bool
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 | .f32 | .f64 => true
  | .data (some _) => true
  | .list elem (some _) => elem.isFixedTotal
  | .struct fields => fixedFields fields
  | _ => false
where
  fixedFields : List (String × ResolvedTy) → Bool
    | [] => true
    | (_, ty) :: rest => ty.isFixedTotal && fixedFields rest

/-- Validated top-level user type declaration. -/
structure ResolvedDecl where
  name     : String
  normTy   : NormTy
  ty       : ResolvedTy
  isVoid   : Bool
  minBytes : Nat
  maxDepth : Nat
  deriving Repr, BEq, Inhabited

/-- Complete statically validated BARE schema (`decls` in topological order). -/
structure ResolvedSchema where
  decls : List ResolvedDecl
  deriving Repr, BEq, Inhabited

end

public section

/-- Helper scanning `env` for `name` starting at index `idx`. -/
def lookupDeclIdxGo (name : String) (idx : Nat) :
    List ResolvedDecl → Option (Nat × ResolvedDecl)
  | [] => none
  | d :: ds => if d.name == name then some (idx, d) else lookupDeclIdxGo name (idx + 1) ds

/-- Look up a previously defined declaration along with its 0-based topological index. -/
def lookupDeclIdx? (env : List ResolvedDecl) (name : String) :
    Option (Nat × ResolvedDecl) :=
  lookupDeclIdxGo name 0 env

/-- Look up a user type declaration by name in a `ResolvedSchema`. -/
def ResolvedSchema.findDecl? (rs : ResolvedSchema) (name : String) : Option ResolvedDecl :=
  (lookupDeclIdx? rs.decls name).map Prod.snd

def wfErr {α : Type} (tn sec msg : String) : Except WfError α :=
  .error { typeName := tn, sectionRef := sec, msg := msg }

def checkFixedLen (tn : String) (n : Nat) : Except WfError UInt64 :=
  if n == 0 then
    wfErr tn "Section 2.4" "fixed length [N] MUST be >= 1"
  else if n ≥ u64Limit then
    wfErr tn "Section 2.4" s!"fixed length [{n}] exceeds u64 max (2^64 - 1)"
  else
    .ok (UInt64.ofNat n)

def resolveTag (tn kind : String) (tag? : Option Nat) (nextVal : Nat) :
    Except WfError Nat :=
  match tag? with
  | some n =>
    if n ≥ u64Limit then wfErr tn "Section 2.4" s!"{kind} tag {n} exceeds u64 max"
    else .ok n
  | none =>
    if nextVal ≥ u64Limit then wfErr tn "Section 2.4" s!"{kind} tag overflows u64 max"
    else .ok nextVal

def checkEnumValues (tn : String) :
    List EnumValDecl → Nat → List String → List UInt64 →
    Except WfError (List (String × UInt64))
  | [], _, _, _ => .ok []
  | ev :: rest, nextVal, seenNames, seenTags =>
    if seenNames.contains ev.name then
      wfErr tn "Section 2.4" s!"duplicate enum value name '{ev.name}'"
    else
      match resolveTag tn "enum" ev.val? nextVal with
      | .error e => .error e
      | .ok rawTag =>
        let tag := UInt64.ofNat rawTag
        if seenTags.contains tag then
          wfErr tn "Section 2.4" s!"duplicate enum numeric value {rawTag} at {ev.name}"
        else
          match checkEnumValues tn rest (rawTag + 1) (ev.name :: seenNames) (tag :: seenTags) with
          | .error e => .error e
          | .ok tail => .ok ((ev.name, tag) :: tail)

mutual
  def checkRawTy (tn : String) (env : List ResolvedDecl) :
      RawTy → Except WfError (NormTy × ResolvedTy)
    | .uint => .ok (.uint, .uint)
    | .int => .ok (.int, .int)
    | .u8 => .ok (.u8, .u8)
    | .u16 => .ok (.u16, .u16)
    | .u32 => .ok (.u32, .u32)
    | .u64 => .ok (.u64, .u64)
    | .i8 => .ok (.i8, .i8)
    | .i16 => .ok (.i16, .i16)
    | .i32 => .ok (.i32, .i32)
    | .i64 => .ok (.i64, .i64)
    | .f32 => .ok (.f32, .f32)
    | .f64 => .ok (.f64, .f64)
    | .bool => .ok (.bool, .bool)
    | .str => .ok (.str, .str)
    | .void => .ok (.void, .void)
    | .data none => .ok (.data none, .data none)
    | .data (some n) =>
      match checkFixedLen tn n with
      | .error e => .error e
      | .ok u => .ok (.data (some u), .data (some u))
    | .enum vs =>
      if vs.isEmpty then
        wfErr tn "Section 2.4" "enum MUST have at least one value"
      else
        match checkEnumValues tn vs 0 [] [] with
        | .error e => .error e
        | .ok resolved => .ok (.enum resolved, .enum resolved)
    | .optional inner =>
      match checkRawTy tn env inner with
      | .error e => .error e
      | .ok (nInner, rInner) =>
        if rInner.isVoidB then
          wfErr tn "Section 2.4" "optional<T> inner type MUST NOT be void"
        else .ok (.optional nInner, .optional rInner)
    | .list elem len? =>
      match checkRawTy tn env elem with
      | .error e => .error e
      | .ok (nElem, rElem) =>
        if rElem.isVoidB then
          wfErr tn "Section 2.4" "list element type MUST NOT be void"
        else
          match len? with
          | none => .ok (.list nElem none, .list rElem none)
          | some n =>
            match checkFixedLen tn n with
            | .error e => .error e
            | .ok u => .ok (.list nElem (some u), .list rElem (some u))
    | .map key val =>
      match checkRawTy tn env key with
      | .error e => .error e
      | .ok (nKey, rKey) =>
        match rKey.asKeyTy? with
        | none =>
          wfErr tn "Section 2.4"
            "map key MUST be uint/int/u8..u64/i8..i64/bool/str/enum (not f32/f64/data/void/agg)"
        | some kty =>
          match checkRawTy tn env val with
          | .error e => .error e
          | .ok (nVal, rVal) =>
            if rVal.isVoidB then
              wfErr tn "Section 2.4" "map value type MUST NOT be void"
            else .ok (.map nKey nVal, .map kty rVal)
    | .union members =>
      if members.isEmpty then
        wfErr tn "Section 2.4" "union MUST have at least one member"
      else
        match checkUnionMembers tn env members 0 [] [] with
        | .error e => .error e
        | .ok arms =>
          .ok (.union (arms.map fun p => (p.1, p.2.1)),
            .union (arms.map fun p => (p.1, p.2.2)))
    | .struct fields =>
      if fields.isEmpty then
        wfErr tn "Section 2.4" "struct MUST have at least one field"
      else
        match checkStructFields tn env fields [] with
        | .error e => .error e
        | .ok fs =>
          .ok (.struct (fs.map fun p => (p.1, p.2.1)),
            .struct (fs.map fun p => (p.1, p.2.2)))
    | .userRef refName =>
      match lookupDeclIdx? env refName with
      | some (idx, d) => .ok (.userRef refName idx, d.ty)
      | none =>
        wfErr tn "Section 2.4"
          s!"unknown or forward/recursive reference to '{refName}' (def-before-use required)"
  termination_by structural rty => rty

  def checkUnionMembers (tn : String) (env : List ResolvedDecl) :
      List UnionArmDecl → Nat → List UInt64 → List NormTy →
      Except WfError (List (UInt64 × NormTy × ResolvedTy))
    | [], _, _, _ => .ok []
    | { ty := armTy, tag? := armTag? } :: rest, nextTag, seenTags, seenNorms =>
      match checkRawTy tn env armTy with
      | .error e => .error e
      | .ok (nTy, rTy) =>
        match resolveTag tn "union" armTag? nextTag with
        | .error e => .error e
        | .ok rawTag =>
          let tag := UInt64.ofNat rawTag
          if seenTags.contains tag then
            wfErr tn "Section 2.4" s!"duplicate union tag {rawTag}"
          else if seenNorms.contains nTy then
            wfErr tn "Section 2.3" "duplicate member type in union"
          else
            match checkUnionMembers tn env rest (rawTag + 1)
                (tag :: seenTags) (nTy :: seenNorms) with
            | .error e => .error e
            | .ok tail => .ok ((tag, nTy, rTy) :: tail)
  termination_by structural xs => xs

  def checkStructFields (tn : String) (env : List ResolvedDecl) :
      List StructFieldDecl → List String →
      Except WfError (List (String × NormTy × ResolvedTy))
    | [], _ => .ok []
    | { name := fname, ty := fty } :: rest, seenNames =>
      match checkRawTy tn env fty with
      | .error e => .error e
      | .ok (nTy, rTy) =>
        if seenNames.contains fname then
          wfErr tn "Section 2.4" s!"duplicate struct field '{fname}'"
        else if rTy.isVoidB then
          wfErr tn "Section 2.4" s!"struct field '{fname}' MUST NOT be void"
        else
          match checkStructFields tn env rest (fname :: seenNames) with
          | .error e => .error e
          | .ok tail => .ok ((fname, nTy, rTy) :: tail)
  termination_by structural xs => xs
end

def checkDecls : List RawTypeDecl → List ResolvedDecl → Except WfError (List ResolvedDecl)
  | [], acc => .ok acc
  | decl :: rest, acc =>
    if (lookupDeclIdx? acc decl.name).isSome then
      wfErr decl.name "Section 2.4" s!"duplicate user type declaration '{decl.name}'"
    else
      match checkRawTy decl.name acc decl.ty with
      | .error e => .error e
      | .ok (nTy, rTy) =>
        let rd : ResolvedDecl :=
          { name := decl.name
            normTy := nTy
            ty := rTy
            isVoid := rTy.isVoidB
            minBytes := rTy.minWireBytes
            maxDepth := rTy.maxDepth }
        checkDecls rest (acc ++ [rd])

/-- Validate a parsed `RawSchema` against every `draft-devault-bare-15` §§2.3–2.4 invariant. -/
def checkSchema (s : RawSchema) : Except WfError ResolvedSchema :=
  if s.decls.isEmpty then
    wfErr "<schema>" "Section 3.2" "schema MUST define at least one user type"
  else
    match checkDecls s.decls [] with
    | .error e => .error e
    | .ok decls => .ok { decls := decls }

end

private theorem contains_eq_false_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have ht : xs.contains x = true := List.contains_iff_mem.mpr hmem
  rw [h] at ht
  cases ht

public theorem hasNoDupsB_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), hasNoDupsB xs = true ↔ xs.Nodup
  | [] => by simp [hasNoDupsB]
  | x :: xs => by
    simp only [hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    have ih := hasNoDupsB_eq_true_iff xs
    constructor
    · rintro ⟨hnot, hrest⟩
      exact ⟨contains_eq_false_not_mem hnot, ih.mp hrest⟩
    · rintro ⟨hnot, hrest⟩
      refine ⟨?_, ih.mpr hrest⟩
      cases hc : xs.contains x with
      | false => rfl
      | true => exact False.elim (hnot (List.contains_iff_mem.mp hc))

private theorem wf_of_lookup {env : List ResolvedDecl}
    (henv : ∀ d ∈ env, d.ty.Wf) {name : String} {idx : Nat} {d : ResolvedDecl}
    (hl : lookupDeclIdx? env name = some (idx, d)) : d.ty.Wf := by
  unfold lookupDeclIdx? at hl
  suffices h : ∀ (k : Nat) (xs : List ResolvedDecl),
      (∀ x ∈ xs, x.ty.Wf) → lookupDeclIdxGo name k xs = some (idx, d) → d.ty.Wf from
    h 0 env henv hl
  intro k xs hxs hgo
  induction xs generalizing k with
  | nil => dsimp only [lookupDeclIdxGo] at hgo; cases hgo
  | cons x xs ih =>
    dsimp only [lookupDeclIdxGo] at hgo
    split at hgo
    · simp only [Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨_, rfl⟩
      exact hxs x List.mem_cons_self
    · exact ih (k + 1) (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hgo

private theorem checkFixedLen_ne_zero {tn : String} {n : Nat} {u : UInt64}
    (h : checkFixedLen tn n = .ok u) : u ≠ 0 := by
  unfold checkFixedLen at h
  by_cases hz : n == 0
  · simp [hz, wfErr] at h
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hhi : n ≥ u64Limit
    · simp [hhi, wfErr] at h
    · simp only [hhi, ↓reduceIte, Except.ok.injEq] at h
      subst h
      intro hu
      have hNat := congrArg UInt64.toNat hu
      rw [UInt64.toNat_ofNat', UInt64.toNat_zero] at hNat
      have hlt : n < 2 ^ 64 := by unfold u64Limit at hhi; omega
      rw [Nat.mod_eq_of_lt hlt] at hNat
      have hne0 : n ≠ 0 := by simp_all
      exact hne0 hNat

private theorem checkEnumValues_props (tn : String) (evs : List EnumValDecl) :
    ∀ (nextVal : Nat) (seenN : List String) (seenT : List UInt64) (out : List (String × UInt64)),
      checkEnumValues tn evs nextVal seenN seenT = .ok out →
      (evs = [] → out = []) ∧
      (evs ≠ [] → out ≠ []) ∧
      hasNoDupsB (out.map Prod.fst) = true ∧
      hasNoDupsB (out.map Prod.snd) = true ∧
      (∀ p ∈ out, p.1 ∉ seenN ∧ p.2 ∉ seenT) := by
  induction evs with
  | nil =>
    intro nextVal seenN seenT out h
    dsimp only [checkEnumValues] at h
    cases h
    exact ⟨fun _ => rfl, fun hne => absurd rfl hne, rfl, rfl, fun _ hp => by cases hp⟩
  | cons ev rest ih =>
    intro nextVal seenN seenT out h
    unfold checkEnumValues at h
    split at h
    · cases h
    · rename_i hn
      cases hbind : resolveTag tn "enum" ev.val? nextVal with
      | error e => rw [hbind] at h; cases h
      | ok rawTag =>
        rw [hbind] at h
        dsimp only at h
        let tag := UInt64.ofNat rawTag
        split at h
        · cases h
        · rename_i ht
          cases htail : checkEnumValues tn rest (rawTag + 1) (ev.name :: seenN) (tag :: seenT) with
          | error e => rw [htail] at h; cases h
          | ok tail =>
            rw [htail] at h
            simp only [Except.ok.injEq] at h
            subst h
            rcases ih (rawTag + 1) (ev.name :: seenN) (tag :: seenT) tail htail with
              ⟨_, _, ihN, ihT, ihSeen⟩
            have hnotN : ∀ p ∈ tail, p.1 ≠ ev.name := fun p hp heq =>
              (ihSeen p hp).1 (by rw [heq]; exact List.mem_cons_self)
            have hnotT : ∀ p ∈ tail, p.2 ≠ tag := fun p hp heq =>
              (ihSeen p hp).2 (by rw [heq]; exact List.mem_cons_self)
            have hcN : (tail.map Prod.fst).contains ev.name = false := by
              cases hc : (tail.map Prod.fst).contains ev.name with
              | false => rfl
              | true =>
                obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
                exact absurd hpe (hnotN p hp)
            have hcT : (tail.map Prod.snd).contains tag = false := by
              cases hc : (tail.map Prod.snd).contains tag with
              | false => rfl
              | true =>
                obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
                exact absurd hpe (hnotT p hp)
            have hneOut : (ev.name, tag) :: tail ≠ [] := List.cons_ne_nil _ _
            have hnotMemN : ev.name ∉ seenN := contains_eq_false_not_mem (Bool.eq_false_iff.mpr hn)
            have hnotMemT : tag ∉ seenT := contains_eq_false_not_mem (Bool.eq_false_iff.mpr ht)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro hnil; cases hnil
            · intro _; exact hneOut
            · rw [List.map_cons, hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true', hcN, ihN]
              trivial
            · rw [List.map_cons, hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true', hcT, ihT]
              trivial
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact ⟨hnotMemN, hnotMemT⟩
              · obtain ⟨hn', ht'⟩ := ihSeen p hmem
                exact ⟨fun h1 => hn' (List.mem_cons_of_mem _ h1),
                  fun h2 => ht' (List.mem_cons_of_mem _ h2)⟩

private theorem wf_asKeyTy {rKey : ResolvedTy} {kty : KeyTy}
    (hr : rKey.Wf) (hk : rKey.asKeyTy? = some kty) : kty.wfB = true := by
  cases rKey <;> dsimp only [ResolvedTy.asKeyTy?] at hk <;> cases hk
  all_goals first | rfl | (unfold ResolvedTy.Wf ResolvedTy.wfB at hr; exact hr)

private theorem wfArmList_of_forall :
    ∀ (xs : List (UInt64 × NormTy × ResolvedTy)),
      (∀ p ∈ xs, p.2.2.Wf) →
      ResolvedTy.wfB.wfArmList (xs.map fun p => (p.1, p.2.2)) = true
  | [], _ => by unfold ResolvedTy.wfB.wfArmList; rfl
  | p :: xs, h => by
    rw [List.map_cons]
    unfold ResolvedTy.wfB.wfArmList
    rw [Bool.and_eq_true]
    exact ⟨h p List.mem_cons_self,
      wfArmList_of_forall xs (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

private theorem wfFieldList_of_forall :
    ∀ (xs : List (String × NormTy × ResolvedTy)),
      (∀ p ∈ xs, p.2.2.isVoidB = false ∧ p.2.2.Wf) →
      ResolvedTy.wfB.wfFieldList (xs.map fun p => (p.1, p.2.2)) = true
  | [], _ => by unfold ResolvedTy.wfB.wfFieldList; rfl
  | p :: xs, h => by
    rw [List.map_cons]
    unfold ResolvedTy.wfB.wfFieldList
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    have hp := h p List.mem_cons_self
    exact ⟨hp, wfFieldList_of_forall xs (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

mutual
  private theorem checkRawTy_wf (tn : String) (env : List ResolvedDecl)
      (henv : ∀ d ∈ env, d.ty.Wf) :
      ∀ (rty : RawTy) {nTy : NormTy} {res : ResolvedTy},
        checkRawTy tn env rty = .ok (nTy, res) → res.Wf := by
    intro rty nTy res h
    match rty with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .f32 | .f64 | .bool | .str | .void | .data none =>
      unfold checkRawTy at h; cases h; unfold ResolvedTy.Wf ResolvedTy.wfB; rfl
    | .data (some n) =>
      unfold checkRawTy at h
      cases hfl : checkFixedLen tn n with
      | error e => rw [hfl] at h; cases h
      | ok u =>
        rw [hfl] at h; cases h
        unfold ResolvedTy.Wf ResolvedTy.wfB
        exact bne_iff_ne.mpr (checkFixedLen_ne_zero hfl)
    | .enum vs =>
      unfold checkRawTy at h
      by_cases he : vs.isEmpty
      · rw [ite_eq_left he] at h; cases h
      · rw [ite_eq_right he] at h
        cases hc : checkEnumValues tn vs 0 [] [] with
        | error e => rw [hc] at h; cases h
        | ok out =>
          rw [hc] at h; cases h
          obtain ⟨_, hne, hn1, hn2, _⟩ := checkEnumValues_props tn vs 0 [] [] out hc
          have hne_b : out.isEmpty = false := by
            cases out with
            | nil => exact absurd rfl (hne (fun h0 => he (by subst h0; rfl)))
            | cons _ _ => rfl
          unfold ResolvedTy.Wf ResolvedTy.wfB
          rw [hne_b, hn1, hn2]; rfl
    | .optional inner =>
      unfold checkRawTy at h
      cases hc : checkRawTy tn env inner with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nInner, rInner⟩
        rw [hc] at h; dsimp only at h
        by_cases hv : rInner.isVoidB = true
        · rw [ite_eq_left hv] at h; cases h
        · rw [ite_eq_right hv] at h; cases h
          have ih := checkRawTy_wf tn env henv inner hc
          have hvf : rInner.isVoidB = false := Bool.eq_false_iff.mpr hv
          unfold ResolvedTy.Wf ResolvedTy.wfB
          rw [hvf, ih]; rfl
    | .list elem len? =>
      unfold checkRawTy at h
      cases hc : checkRawTy tn env elem with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nElem, rElem⟩
        rw [hc] at h; dsimp only at h
        have ih := checkRawTy_wf tn env henv elem hc
        by_cases hv : rElem.isVoidB = true
        · rw [ite_eq_left hv] at h; cases h
        · rw [ite_eq_right hv] at h
          have hvf : rElem.isVoidB = false := Bool.eq_false_iff.mpr hv
          cases len? with
          | none =>
            dsimp only at h; cases h
            unfold ResolvedTy.Wf ResolvedTy.wfB
            rw [hvf, ih]; rfl
          | some n =>
            dsimp only at h
            cases hfl : checkFixedLen tn n with
            | error e => rw [hfl] at h; cases h
            | ok u =>
              rw [hfl] at h; cases h
              have hne : (u != 0) = true := bne_iff_ne.mpr (checkFixedLen_ne_zero hfl)
              unfold ResolvedTy.Wf ResolvedTy.wfB; dsimp only
              rw [hvf, ih, hne]; rfl
    | .map key val =>
      unfold checkRawTy at h
      cases hck : checkRawTy tn env key with
      | error e => rw [hck] at h; cases h
      | ok prK =>
        rcases prK with ⟨nKey, rKey⟩
        rw [hck] at h; dsimp only at h
        cases hkey : rKey.asKeyTy? with
        | none => rw [hkey] at h; cases h
        | some kty =>
          rw [hkey] at h; dsimp only at h
          cases hcv : checkRawTy tn env val with
          | error e => rw [hcv] at h; cases h
          | ok prV =>
            rcases prV with ⟨nVal, rVal⟩
            rw [hcv] at h; dsimp only at h
            by_cases hv : rVal.isVoidB = true
            · rw [ite_eq_left hv] at h; cases h
            · rw [ite_eq_right hv] at h; cases h
              have hkWf := wf_asKeyTy (checkRawTy_wf tn env henv key hck) hkey
              have ihV := checkRawTy_wf tn env henv val hcv
              have hvf : rVal.isVoidB = false := Bool.eq_false_iff.mpr hv
              unfold ResolvedTy.Wf ResolvedTy.wfB
              rw [hkWf, hvf, ihV]; rfl
    | .union members =>
      unfold checkRawTy at h
      by_cases he : members.isEmpty
      · rw [ite_eq_left he] at h; cases h
      · rw [ite_eq_right he] at h
        cases hc : checkUnionMembers tn env members 0 [] [] with
        | error e => rw [hc] at h; cases h
        | ok arms =>
          rw [hc] at h; cases h
          obtain ⟨_, hne, hnodup, hwfArms, _⟩ :=
            checkUnionMembers_props tn env henv members 0 [] [] arms hc
          have hne_b : (arms.map fun p => (p.1, p.2.2)).isEmpty = false := by
            cases arms with
            | nil => exact absurd rfl (hne (fun h0 => he (by subst h0; rfl)))
            | cons _ _ => rfl
          have hmap_fst : (arms.map fun p => (p.1, p.2.2)).map Prod.fst = arms.map Prod.fst := by
            simp [List.map_map]
          unfold ResolvedTy.Wf ResolvedTy.wfB
          rw [hne_b, hmap_fst, hnodup, wfArmList_of_forall arms hwfArms]; rfl
    | .struct fields =>
      unfold checkRawTy at h
      by_cases he : fields.isEmpty
      · rw [ite_eq_left he] at h; cases h
      · rw [ite_eq_right he] at h
        cases hc : checkStructFields tn env fields [] with
        | error e => rw [hc] at h; cases h
        | ok fs =>
          rw [hc] at h; cases h
          obtain ⟨_, hne, hnodup, hwfFs, _⟩ :=
            checkStructFields_props tn env henv fields [] fs hc
          have hne_b : (fs.map fun p => (p.1, p.2.2)).isEmpty = false := by
            cases fs with
            | nil => exact absurd rfl (hne (fun h0 => he (by subst h0; rfl)))
            | cons _ _ => rfl
          have hmap_fst : (fs.map fun p => (p.1, p.2.2)).map Prod.fst = fs.map Prod.fst := by
            simp [List.map_map]
          unfold ResolvedTy.Wf ResolvedTy.wfB
          rw [hne_b, hmap_fst, hnodup, wfFieldList_of_forall fs hwfFs]; rfl
    | .userRef refName =>
      unfold checkRawTy at h
      cases hl : lookupDeclIdx? env refName with
      | none => rw [hl] at h; cases h
      | some pr =>
        rcases pr with ⟨idx, d⟩
        rw [hl] at h; cases h
        exact wf_of_lookup henv hl
    termination_by rty => sizeOf rty

  private theorem checkUnionMembers_props (tn : String) (env : List ResolvedDecl)
      (henv : ∀ d ∈ env, d.ty.Wf) :
      ∀ (arms : List UnionArmDecl) (nextTag : Nat) (seenT : List UInt64)
        (seenN : List NormTy) (out : List (UInt64 × NormTy × ResolvedTy)),
        checkUnionMembers tn env arms nextTag seenT seenN = .ok out →
        (arms = [] → out = []) ∧
        (arms ≠ [] → out ≠ []) ∧
        hasNoDupsB (out.map Prod.fst) = true ∧
        (∀ p ∈ out, p.2.2.Wf) ∧
        (∀ p ∈ out, p.1 ∉ seenT)
    | [], _, _, _, out, h => by
      unfold checkUnionMembers at h; cases h
      exact ⟨fun _ => rfl, fun hne => absurd rfl hne, rfl,
        (fun _ hp => by cases hp), (fun _ hp => by cases hp)⟩
    | { ty := armTy, tag? := armTag? } :: rest, nextTag, seenT, seenN, out, h => by
      unfold checkUnionMembers at h
      cases hc : checkRawTy tn env armTy with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nTy, rTy⟩; rw [hc] at h; dsimp only at h
        cases htag : resolveTag tn "union" armTag? nextTag with
        | error e => rw [htag] at h; cases h
        | ok rawTag =>
          rw [htag] at h; dsimp only at h
          let tag := UInt64.ofNat rawTag
          split at h
          · cases h
          · rename_i ht
            split at h
            · cases h
            · cases htail : checkUnionMembers tn env rest (rawTag + 1)
                  (tag :: seenT) (nTy :: seenN) with
              | error e => rw [htail] at h; cases h
              | ok tail =>
                rw [htail] at h; cases h
                have ⟨_, _, ihDup, ihWf, ihSeen⟩ :=
                  checkUnionMembers_props tn env henv rest (rawTag + 1)
                    (tag :: seenT) (nTy :: seenN) tail htail
                have htyWf := checkRawTy_wf tn env henv armTy hc
                have hcT : (tail.map Prod.fst).contains tag = false := by
                  cases hct : (tail.map Prod.fst).contains tag with
                  | false => rfl
                  | true =>
                    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.contains_iff_mem.mp hct)
                    exact absurd hpe fun heq =>
                    ihSeen p hp (by rw [heq]; exact List.mem_cons_self)
                have hnotMemT : tag ∉ seenT := contains_eq_false_not_mem (Bool.eq_false_iff.mpr ht)
                refine ⟨(fun h0 => nomatch h0), (fun _ => List.cons_ne_nil _ _), ?_, ?_, ?_⟩
                · rw [List.map_cons, hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true', hcT, ihDup]
                  trivial
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hmem
                  · exact htyWf
                  · exact ihWf p hmem
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hmem
                  · exact hnotMemT
                  · exact fun h2 => ihSeen p hmem (List.mem_cons_of_mem _ h2)
    termination_by arms => sizeOf arms

  private theorem checkStructFields_props (tn : String) (env : List ResolvedDecl)
      (henv : ∀ d ∈ env, d.ty.Wf) :
      ∀ (fs : List StructFieldDecl) (seenN : List String)
        (out : List (String × NormTy × ResolvedTy)),
        checkStructFields tn env fs seenN = .ok out →
        (fs = [] → out = []) ∧
        (fs ≠ [] → out ≠ []) ∧
        hasNoDupsB (out.map Prod.fst) = true ∧
        (∀ p ∈ out, p.2.2.isVoidB = false ∧ p.2.2.Wf) ∧
        (∀ p ∈ out, p.1 ∉ seenN)
    | [], _, out, h => by
      unfold checkStructFields at h; cases h
      exact ⟨fun _ => rfl, fun hne => absurd rfl hne, rfl,
        (fun _ hp => by cases hp), (fun _ hp => by cases hp)⟩
    | { name := fname, ty := fty } :: rest, seenN, out, h => by
      unfold checkStructFields at h
      cases hc : checkRawTy tn env fty with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nTy, rTy⟩; rw [hc] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hn
          split at h
          · cases h
          · rename_i hv
            cases htail : checkStructFields tn env rest (fname :: seenN) with
            | error e => rw [htail] at h; cases h
            | ok tail =>
              rw [htail] at h; cases h
              have ⟨_, _, ihDup, ihWf, ihSeen⟩ :=
                checkStructFields_props tn env henv rest (fname :: seenN) tail htail
              have htyWf := checkRawTy_wf tn env henv fty hc
              have hvFalse : rTy.isVoidB = false := Bool.eq_false_iff.mpr hv
              have hcN : (tail.map Prod.fst).contains fname = false := by
                cases hcn : (tail.map Prod.fst).contains fname with
                | false => rfl
                | true =>
                  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.contains_iff_mem.mp hcn)
                  exact absurd hpe fun heq =>
                    ihSeen p hp (by rw [heq]; exact List.mem_cons_self)
              have hnotMemN : fname ∉ seenN := contains_eq_false_not_mem (Bool.eq_false_iff.mpr hn)
              refine ⟨(fun h0 => nomatch h0), (fun _ => List.cons_ne_nil _ _), ?_, ?_, ?_⟩
              · rw [List.map_cons, hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true', hcN, ihDup]
                trivial
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact ⟨hvFalse, htyWf⟩
                · exact ihWf p hmem
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact hnotMemN
                · exact fun h2 => ihSeen p hmem (List.mem_cons_of_mem _ h2)
    termination_by fs => sizeOf fs
end

private theorem checkDecls_wf (raws : List RawTypeDecl) :
    ∀ (acc out : List ResolvedDecl),
      (∀ d ∈ acc, d.ty.Wf) →
      checkDecls raws acc = .ok out →
      ∀ d ∈ out, d.ty.Wf := by
  induction raws with
  | nil =>
    intro acc out hacc h
    dsimp only [checkDecls] at h; cases h; exact hacc
  | cons decl rest ih =>
    intro acc out hacc h
    unfold checkDecls at h
    by_cases hdup : (lookupDeclIdx? acc decl.name).isSome
    · rw [ite_eq_left hdup] at h; cases h
    · rw [ite_eq_right hdup] at h
      cases hc : checkRawTy decl.name acc decl.ty with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rw [hc] at h; dsimp only at h
        have htyWf := checkRawTy_wf decl.name acc hacc decl.ty hc
        refine ih _ out (fun d hd => ?_) h
        rcases List.mem_append.mp hd with h1 | h2
        · exact hacc d h1
        · simp only [List.mem_singleton] at h2; subst h2; exact htyWf

/-- Every type in a statically validated `ResolvedSchema` satisfies `ResolvedTy.Wf` (`<= std3`). -/
public theorem checkSchema_wf {s : RawSchema} {rs : ResolvedSchema}
    (h : checkSchema s = .ok rs) :
    ∀ d ∈ rs.decls, d.ty.Wf := by
  unfold checkSchema at h
  by_cases he : s.decls.isEmpty = true
  · rw [ite_eq_left he] at h; cases h
  · rw [ite_eq_right he] at h
    cases hc : checkDecls s.decls [] with
    | error e => rw [hc] at h; cases h
    | ok decls =>
      rw [hc] at h; cases h
      exact checkDecls_wf s.decls [] decls (fun _ hp => by cases hp) hc

mutual
  /-- Every well-formed non-`void` BARE type has wire size at least `1` byte (`<= std3`). -/
  public theorem minWireBytes_pos_of_ne_void :
      ∀ {t : ResolvedTy}, t.Wf → t ≠ .void → 1 ≤ t.minWireBytes := by
    intro t hwf hne
    match t with
    | .void => exact absurd rfl hne
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .f32 | .f64 | .bool | .str | .data none | .enum _
    | .optional _ | .list _ none | .map _ _ | .union _ =>
      unfold ResolvedTy.minWireBytes; decide
    | .data (some n) =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      have hne : n ≠ 0 := bne_iff_ne.mp hwf
      have hpos : 0 < n.toNat := Nat.pos_of_ne_zero fun hz => hne (UInt64.toNat_inj.mp hz)
      unfold ResolvedTy.minWireBytes; omega
    | .list elem (some n) =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hwf
      rcases hwf with ⟨⟨hnotVoid, helemWf⟩, hn⟩
      have helemPos := minWireBytes_pos_of_ne_void helemWf fun hz => by
        subst hz; cases hnotVoid
      have hnpos : 1 ≤ n.toNat :=
        Nat.pos_of_ne_zero fun hz => hn (UInt64.toNat_inj.mp hz)
      unfold ResolvedTy.minWireBytes
      exact Nat.le_trans helemPos (Nat.le_mul_of_pos_left _ hnpos)
    | .struct fields =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      have hne : fields ≠ [] := by
        cases fields with | nil => cases hwf.1.1 | cons _ _ => exact List.cons_ne_nil _ _
      exact sumFieldMinBytes_pos fields hne hwf.2
  termination_by t => sizeOf t

  private theorem sumFieldMinBytes_pos :
      ∀ (fs : List (String × ResolvedTy)),
        fs ≠ [] →
        ResolvedTy.wfB.wfFieldList fs = true →
        1 ≤ ResolvedTy.minWireBytes.sumFieldMinBytes fs
    | [], hne, _ => absurd rfl hne
    | (_, ty) :: _, _, hfl => by
      unfold ResolvedTy.wfB.wfFieldList at hfl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
      have hneVoid : ty ≠ .void := by
        intro hz; subst hz; cases hfl.1.1
      have h1 := minWireBytes_pos_of_ne_void hfl.1.2 hneVoid
      unfold ResolvedTy.minWireBytes.sumFieldMinBytes
      omega
  termination_by fs => sizeOf fs
end

end LeanQbe.T.Frontend.Bare
