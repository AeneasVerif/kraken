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

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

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
  deriving Repr, BEq, Inhabited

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
  deriving Repr, BEq, Inhabited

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
  | .union arms => wfUnionArmsB arms
  | .struct fields => wfStructFieldsB fields
  | _ => true
where
  wfUnionArmsB (arms : List (UInt64 × ResolvedTy)) : Bool :=
    !arms.isEmpty && hasNoDupsB (arms.map Prod.fst) && wfArmList arms
  wfArmList : List (UInt64 × ResolvedTy) → Bool
    | [] => true
    | (_, ty) :: rest => ty.wfB && wfArmList rest
  wfStructFieldsB (fields : List (String × ResolvedTy)) : Bool :=
    !fields.isEmpty && hasNoDupsB (fields.map Prod.fst) && wfFieldList fields
  wfFieldList : List (String × ResolvedTy) → Bool
    | [] => true
    | (_, ty) :: rest => !ty.isVoidB && ty.wfB && wfFieldList rest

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

/-- Maximum structural AST depth of `t` (for stack-sizing in VM/ROM). -/
def ResolvedTy.maxDepth : ResolvedTy → Nat
  | .optional inner => inner.maxDepth + 1
  | .list elem _ => elem.maxDepth + 1
  | .map _ val => val.maxDepth + 1
  | .union arms => maxArmDepth arms + 1
  | .struct fields => maxFieldDepth fields + 1
  | _ => 0
termination_by t => sizeOf t
where
  maxArmDepth : List (UInt64 × ResolvedTy) → Nat
    | [] => 0
    | (_, ty) :: rest => max ty.maxDepth (maxArmDepth rest)
  termination_by xs => sizeOf xs
  maxFieldDepth : List (String × ResolvedTy) → Nat
    | [] => 0
    | (_, ty) :: rest => max ty.maxDepth (maxFieldDepth rest)
  termination_by xs => sizeOf xs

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
  termination_by rty => sizeOf rty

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
  termination_by xs => sizeOf xs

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
  termination_by xs => sizeOf xs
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

end LeanQbe.T.Frontend.Bare

end

public section

namespace LeanQbe.T.Frontend.Bare

private theorem contains_eq_false_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have ht : xs.contains x = true := List.contains_iff_mem.mpr hmem
  rw [h] at ht
  cases ht

theorem hasNoDupsB_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] :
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
  | nil => simp [lookupDeclIdxGo] at hgo
  | cons x xs ih =>
    simp only [lookupDeclIdxGo] at hgo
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

private theorem checkEnumValues_props :
    ∀ (tn : String) (evs : List EnumValDecl) (nextVal : Nat)
      (seenN : List String) (seenT : List UInt64) (out : List (String × UInt64)),
      checkEnumValues tn evs nextVal seenN seenT = .ok out →
      (evs = [] → out = []) ∧
      (evs ≠ [] → out ≠ []) ∧
      hasNoDupsB (out.map Prod.fst) = true ∧
      hasNoDupsB (out.map Prod.snd) = true ∧
      (∀ p ∈ out, p.1 ∉ seenN ∧ p.2 ∉ seenT)
  | _, [], _, _, _, out, h => by
    simp only [checkEnumValues, Except.ok.injEq] at h
    subst h
    refine ⟨fun _ => rfl, fun hne => absurd rfl hne, rfl, rfl, fun _ hp => by cases hp⟩
  | tn, ev :: rest, nextVal, seenN, seenT, out, h => by
    unfold checkEnumValues at h
    split at h
    · simp [wfErr] at h
    · rename_i hn
      cases hbind : resolveTag tn "enum" ev.val? nextVal with
      | error e => rw [hbind] at h; cases h
      | ok rawTag =>
        rw [hbind] at h
        dsimp only at h
        let tag := UInt64.ofNat rawTag
        split at h
        · simp [wfErr] at h
        · rename_i ht
          cases htail : checkEnumValues tn rest (rawTag + 1) (ev.name :: seenN) (tag :: seenT) with
          | error e => rw [htail] at h; cases h
          | ok tail =>
            rw [htail] at h
            simp only [Except.ok.injEq] at h
            subst h
            have ih := checkEnumValues_props tn rest (rawTag + 1)
              (ev.name :: seenN) (tag :: seenT) tail htail
            rcases ih with ⟨_, _, ihN, ihT, ihSeen⟩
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
  cases rKey <;> cases kty <;>
    simp_all [ResolvedTy.asKeyTy?, KeyTy.wfB, ResolvedTy.Wf, ResolvedTy.wfB]

private theorem wfArmList_of_forall :
    ∀ (xs : List (UInt64 × NormTy × ResolvedTy)),
      (∀ p ∈ xs, p.2.2.Wf) →
      ResolvedTy.wfB.wfArmList (xs.map fun p => (p.1, p.2.2)) = true
  | [], _ => by simp [ResolvedTy.wfB.wfArmList]
  | p :: xs, h => by
    simp only [List.map_cons, ResolvedTy.wfB.wfArmList, Bool.and_eq_true]
    exact ⟨h p List.mem_cons_self,
      wfArmList_of_forall xs (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

private theorem wfFieldList_of_forall :
    ∀ (xs : List (String × NormTy × ResolvedTy)),
      (∀ p ∈ xs, p.2.2.isVoidB = false ∧ p.2.2.Wf) →
      ResolvedTy.wfB.wfFieldList (xs.map fun p => (p.1, p.2.2)) = true
  | [], _ => by simp [ResolvedTy.wfB.wfFieldList]
  | p :: xs, h => by
    simp only [List.map_cons, ResolvedTy.wfB.wfFieldList, Bool.and_eq_true, Bool.not_eq_true']
    have hp := h p List.mem_cons_self
    exact ⟨hp, wfFieldList_of_forall xs (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

mutual
  private theorem checkRawTy_wf (tn : String) (env : List ResolvedDecl)
      (henv : ∀ d ∈ env, d.ty.Wf) :
      ∀ (rty : RawTy) {nTy : NormTy} {res : ResolvedTy},
        checkRawTy tn env rty = .ok (nTy, res) → res.Wf
    | .uint, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .int, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .u8, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .u16, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .u32, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .u64, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .i8, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .i16, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .i32, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .i64, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .f32, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .f64, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .bool, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .str, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .void, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .data none, _, _, h => by
      simp [checkRawTy] at h; rcases h with ⟨_, rfl⟩; simp [ResolvedTy.Wf, ResolvedTy.wfB]
    | .data (some n), _, _, h => by
      simp only [checkRawTy] at h
      cases hc : checkFixedLen tn n with
      | error e => rw [hc] at h; cases h
      | ok u =>
        rw [hc] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have hne := checkFixedLen_ne_zero hc
        simp [ResolvedTy.Wf, ResolvedTy.wfB, hne]
    | .enum vs, _, _, h => by
      simp only [checkRawTy] at h
      by_cases he : vs.isEmpty
      · simp [he, wfErr] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases hc : checkEnumValues tn vs 0 [] [] with
        | error e => rw [hc] at h; cases h
        | ok out =>
          rw [hc] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hne_list : vs ≠ [] := by intro h0; subst h0; simp at he
          obtain ⟨_, hne, hn1, hn2, _⟩ := checkEnumValues_props tn vs 0 [] [] out hc
          have hout_ne := hne hne_list
          have hne_b : out.isEmpty = false := by
            cases out with | nil => exact absurd rfl hout_ne | cons _ _ => rfl
          simp [ResolvedTy.Wf, ResolvedTy.wfB, hne_b, hn1, hn2]
    | .optional inner, _, _, h => by
      simp only [checkRawTy] at h
      cases hc : checkRawTy tn env inner with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nInner, rInner⟩
        rw [hc] at h
        dsimp only at h
        by_cases hv : rInner.isVoidB
        · simp [hv, wfErr] at h
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have ih := checkRawTy_wf tn env henv inner hc
          simpa [ResolvedTy.Wf, ResolvedTy.wfB, hv] using ih
    | .list elem len?, _, _, h => by
      simp only [checkRawTy] at h
      cases hc : checkRawTy tn env elem with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nElem, rElem⟩
        rw [hc] at h
        dsimp only at h
        by_cases hv : rElem.isVoidB
        · simp [hv, wfErr] at h
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          have ih := checkRawTy_wf tn env henv elem hc
          cases len? with
          | none =>
            dsimp only at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            simpa [ResolvedTy.Wf, ResolvedTy.wfB, hv] using ih
          | some n =>
            dsimp only at h
            cases hl : checkFixedLen tn n with
            | error e => rw [hl] at h; cases h
            | ok u =>
              rw [hl] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have hne := checkFixedLen_ne_zero hl
              simpa [ResolvedTy.Wf, ResolvedTy.wfB, hv, hne] using ih
    | .map key val, _, _, h => by
      simp only [checkRawTy] at h
      cases hck : checkRawTy tn env key with
      | error e => rw [hck] at h; cases h
      | ok prK =>
        rcases prK with ⟨nKey, rKey⟩
        rw [hck] at h
        dsimp only at h
        cases hkey : rKey.asKeyTy? with
        | none => rw [hkey] at h; simp [wfErr] at h
        | some kty =>
          rw [hkey] at h
          dsimp only at h
          cases hcv : checkRawTy tn env val with
          | error e => rw [hcv] at h; cases h
          | ok prV =>
            rcases prV with ⟨nVal, rVal⟩
            rw [hcv] at h
            dsimp only at h
            by_cases hv : rVal.isVoidB
            · simp [hv, wfErr] at h
            · simp only [hv, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have ihK := checkRawTy_wf tn env henv key hck
              have ihV := checkRawTy_wf tn env henv val hcv
              have hkWf := wf_asKeyTy ihK hkey
              simpa [ResolvedTy.Wf, ResolvedTy.wfB, hkWf, hv] using ihV
    | .union members, _, _, h => by
      simp only [checkRawTy] at h
      by_cases he : members.isEmpty
      · simp [he, wfErr] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases hc : checkUnionMembers tn env members 0 [] [] with
        | error e => rw [hc] at h; cases h
        | ok arms =>
          rw [hc] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hne_list : members ≠ [] := by intro h0; subst h0; simp at he
          obtain ⟨_, hne, hnodup, hwfArms, _⟩ :=
            checkUnionMembers_props tn env henv members 0 [] [] arms hc
          have harms_ne := hne hne_list
          have hne_b : (arms.map fun p => (p.1, p.2.2)).isEmpty = false := by
            cases arms with | nil => exact absurd rfl harms_ne | cons _ _ => rfl
          have hmap_fst : (arms.map fun p => (p.1, p.2.2)).map Prod.fst = arms.map Prod.fst := by
            simp [List.map_map]
          have hwfList := wfArmList_of_forall arms hwfArms
          simp [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfUnionArmsB,
            hne_b, hmap_fst, hnodup, hwfList]
    | .struct fields, _, _, h => by
      simp only [checkRawTy] at h
      by_cases he : fields.isEmpty
      · simp [he, wfErr] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases hc : checkStructFields tn env fields [] with
        | error e => rw [hc] at h; cases h
        | ok fs =>
          rw [hc] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hne_list : fields ≠ [] := by intro h0; subst h0; simp at he
          obtain ⟨_, hne, hnodup, hwfFs, _⟩ :=
            checkStructFields_props tn env henv fields [] fs hc
          have hfs_ne := hne hne_list
          have hne_b : (fs.map fun p => (p.1, p.2.2)).isEmpty = false := by
            cases fs with | nil => exact absurd rfl hfs_ne | cons _ _ => rfl
          have hmap_fst : (fs.map fun p => (p.1, p.2.2)).map Prod.fst = fs.map Prod.fst := by
            simp [List.map_map]
          have hwfList := wfFieldList_of_forall fs hwfFs
          simp [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfStructFieldsB,
            hne_b, hmap_fst, hnodup, hwfList]
    | .userRef refName, _, _, h => by
      simp only [checkRawTy] at h
      cases hl : lookupDeclIdx? env refName with
      | none => rw [hl] at h; simp [wfErr] at h
      | some pr =>
        rw [hl] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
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
      simp only [checkUnionMembers, Except.ok.injEq] at h
      subst h
      refine ⟨?_, ?_, rfl, ?_, ?_⟩
      · intro _; rfl
      · intro hne; exact absurd rfl hne
      · intro _ hp; cases hp
      · intro _ hp; cases hp
    | { ty := armTy, tag? := armTag? } :: rest, nextTag, seenT, seenN, out, h => by
      unfold checkUnionMembers at h
      cases hc : checkRawTy tn env armTy with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nTy, rTy⟩
        rw [hc] at h
        dsimp only at h
        cases htag : resolveTag tn "union" armTag? nextTag with
        | error e => rw [htag] at h; cases h
        | ok rawTag =>
          rw [htag] at h
          dsimp only at h
          let tag := UInt64.ofNat rawTag
          split at h
          · simp [wfErr] at h
          · rename_i ht
            split at h
            · simp [wfErr] at h
            · cases htail : checkUnionMembers tn env rest (rawTag + 1)
                  (tag :: seenT) (nTy :: seenN) with
              | error e => rw [htail] at h; cases h
              | ok tail =>
                rw [htail] at h
                simp only [Except.ok.injEq] at h
                subst h
                have ih := checkUnionMembers_props tn env henv rest (rawTag + 1) (tag :: seenT)
                  (nTy :: seenN) tail htail
                rcases ih with ⟨_, _, ihDup, ihWf, ihSeen⟩
                have htyWf := checkRawTy_wf tn env henv armTy hc
                have hnotT : ∀ p ∈ tail, p.1 ≠ tag := fun p hp heq =>
                  ihSeen p hp (by rw [heq]; exact List.mem_cons_self)
                have hcT : (tail.map Prod.fst).contains tag = false := by
                  cases hct : (tail.map Prod.fst).contains tag with
                  | false => rfl
                  | true =>
                    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.contains_iff_mem.mp hct)
                    exact absurd hpe (hnotT p hp)
                have hneOut : (tag, nTy, rTy) :: tail ≠ [] := List.cons_ne_nil _ _
                have hnotMemT : tag ∉ seenT := contains_eq_false_not_mem (Bool.eq_false_iff.mpr ht)
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro h0; cases h0
                · intro _; exact hneOut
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
      simp only [checkStructFields, Except.ok.injEq] at h
      subst h
      refine ⟨?_, ?_, rfl, ?_, ?_⟩
      · intro _; rfl
      · intro hne; exact absurd rfl hne
      · intro _ hp; cases hp
      · intro _ hp; cases hp
    | { name := fname, ty := fty } :: rest, seenN, out, h => by
      unfold checkStructFields at h
      cases hc : checkRawTy tn env fty with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rcases pr with ⟨nTy, rTy⟩
        rw [hc] at h
        dsimp only at h
        split at h
        · simp [wfErr] at h
        · rename_i hn
          split at h
          · simp [wfErr] at h
          · rename_i hv
            cases htail : checkStructFields tn env rest (fname :: seenN) with
            | error e => rw [htail] at h; cases h
            | ok tail =>
              rw [htail] at h
              simp only [Except.ok.injEq] at h
              subst h
              have ih := checkStructFields_props tn env henv rest (fname :: seenN) tail htail
              rcases ih with ⟨_, _, ihDup, ihWf, ihSeen⟩
              have htyWf := checkRawTy_wf tn env henv fty hc
              have hvFalse : rTy.isVoidB = false := Bool.eq_false_iff.mpr hv
              have hnotN : ∀ p ∈ tail, p.1 ≠ fname := fun p hp heq =>
                ihSeen p hp (by rw [heq]; exact List.mem_cons_self)
              have hcN : (tail.map Prod.fst).contains fname = false := by
                cases hcn : (tail.map Prod.fst).contains fname with
                | false => rfl
                | true =>
                  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.contains_iff_mem.mp hcn)
                  exact absurd hpe (hnotN p hp)
              have hneOut : (fname, nTy, rTy) :: tail ≠ [] := List.cons_ne_nil _ _
              have hnotMemN : fname ∉ seenN := contains_eq_false_not_mem (Bool.eq_false_iff.mpr hn)
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro h0; cases h0
              · intro _; exact hneOut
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

private theorem checkDecls_wf :
    ∀ (raws : List RawTypeDecl) (acc out : List ResolvedDecl),
      (∀ d ∈ acc, d.ty.Wf) →
      checkDecls raws acc = .ok out →
      ∀ d ∈ out, d.ty.Wf
  | [], acc, out, hacc, h => by
    simp only [checkDecls, Except.ok.injEq] at h
    subst h
    exact hacc
  | decl :: rest, acc, out, hacc, h => by
    unfold checkDecls at h
    by_cases hdup : (lookupDeclIdx? acc decl.name).isSome
    · simp [hdup, wfErr] at h
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : checkRawTy decl.name acc decl.ty with
      | error e => rw [hc] at h; cases h
      | ok pr =>
        rw [hc] at h
        dsimp only at h
        have htyWf := checkRawTy_wf decl.name acc hacc decl.ty hc
        have hacc' : ∀ d ∈ acc ++ [{
            name := decl.name, normTy := pr.1, ty := pr.2,
            isVoid := pr.2.isVoidB, minBytes := pr.2.minWireBytes,
            maxDepth := pr.2.maxDepth }], d.ty.Wf := by
          intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hacc d h1
          · simp only [List.mem_singleton] at h2
            subst h2
            exact htyWf
        exact checkDecls_wf rest _ out hacc' h

/-- Every type in a statically validated `ResolvedSchema` satisfies `ResolvedTy.Wf` (`<= std3`). -/
theorem checkSchema_wf {s : RawSchema} {rs : ResolvedSchema}
    (h : checkSchema s = .ok rs) :
    ∀ d ∈ rs.decls, d.ty.Wf := by
  unfold checkSchema at h
  by_cases he : s.decls.isEmpty
  · simp [he, wfErr] at h
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : checkDecls s.decls [] with
    | error e => rw [hc] at h; cases h
    | ok decls =>
      rw [hc] at h
      simp only [Except.ok.injEq] at h
      subst h
      exact checkDecls_wf s.decls [] decls (fun _ hp => by cases hp) hc

mutual
  /-- Every well-formed non-`void` BARE type has wire size at least `1` byte (`<= std3`). -/
  theorem minWireBytes_pos_of_ne_void :
      ∀ {t : ResolvedTy}, t.Wf → t ≠ .void → 1 ≤ t.minWireBytes
    | .void, _, hne => absurd rfl hne
    | .uint, _, _ => by simp [ResolvedTy.minWireBytes]
    | .int, _, _ => by simp [ResolvedTy.minWireBytes]
    | .u8, _, _ => by simp [ResolvedTy.minWireBytes]
    | .u16, _, _ => by simp [ResolvedTy.minWireBytes]
    | .u32, _, _ => by simp [ResolvedTy.minWireBytes]
    | .u64, _, _ => by simp [ResolvedTy.minWireBytes]
    | .i8, _, _ => by simp [ResolvedTy.minWireBytes]
    | .i16, _, _ => by simp [ResolvedTy.minWireBytes]
    | .i32, _, _ => by simp [ResolvedTy.minWireBytes]
    | .i64, _, _ => by simp [ResolvedTy.minWireBytes]
    | .f32, _, _ => by simp [ResolvedTy.minWireBytes]
    | .f64, _, _ => by simp [ResolvedTy.minWireBytes]
    | .bool, _, _ => by simp [ResolvedTy.minWireBytes]
    | .str, _, _ => by simp [ResolvedTy.minWireBytes]
    | .data none, _, _ => by simp [ResolvedTy.minWireBytes]
    | .data (some n), hwf, _ => by
      have hne : n ≠ 0 := by simpa [ResolvedTy.Wf, ResolvedTy.wfB] using hwf
      have hpos : 0 < n.toNat := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        apply hne
        exact UInt64.toNat_inj.mp (by simpa using hz)
      simp only [ResolvedTy.minWireBytes]
      omega
    | .enum _, _, _ => by simp [ResolvedTy.minWireBytes]
    | .optional _, _, _ => by simp [ResolvedTy.minWireBytes]
    | .list _ none, _, _ => by simp [ResolvedTy.minWireBytes]
    | .list elem (some n), hwf, _ => by
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true, Bool.not_eq_true',
        bne_iff_ne, ne_eq] at hwf
      rcases hwf with ⟨⟨hnotVoid, helemWf⟩, hn⟩
      have hneVoid : elem ≠ .void := by
        intro hz; subst hz; simp [ResolvedTy.isVoidB] at hnotVoid
      have helemPos : 1 ≤ elem.minWireBytes := minWireBytes_pos_of_ne_void helemWf hneVoid
      have hnpos : 1 ≤ n.toNat := by
        have : n.toNat ≠ 0 := fun hz => hn (UInt64.toNat_inj.mp (by simpa using hz))
        omega
      simp only [ResolvedTy.minWireBytes]
      exact Nat.le_trans helemPos (Nat.le_mul_of_pos_left _ hnpos)
    | .map _ _, _, _ => by simp [ResolvedTy.minWireBytes]
    | .union _, _, _ => by simp [ResolvedTy.minWireBytes]
    | .struct fields, hwf, _ => by
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfStructFieldsB,
        Bool.and_eq_true, Bool.not_eq_true'] at hwf
      rcases hwf with ⟨⟨hneB, _⟩, hfl⟩
      have hne : fields ≠ [] := by
        cases fields with | nil => simp at hneB | cons _ _ => exact List.cons_ne_nil _ _
      exact sumFieldMinBytes_pos fields hne hfl
  termination_by t => sizeOf t

  private theorem sumFieldMinBytes_pos :
      ∀ (fs : List (String × ResolvedTy)),
        fs ≠ [] →
        ResolvedTy.wfB.wfFieldList fs = true →
        1 ≤ ResolvedTy.minWireBytes.sumFieldMinBytes fs
    | [], hne, _ => absurd rfl hne
    | (_, ty) :: _, _, hfl => by
      simp only [ResolvedTy.wfB.wfFieldList, Bool.and_eq_true, Bool.not_eq_true'] at hfl
      have hneVoid : ty ≠ .void := by
        intro hz; subst hz; simp [ResolvedTy.isVoidB] at hfl
      have h1 := minWireBytes_pos_of_ne_void hfl.1.2 hneVoid
      simp only [ResolvedTy.minWireBytes.sumFieldMinBytes]
      omega
  termination_by fs => sizeOf fs
end

end LeanQbe.T.Frontend.Bare

end
