/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast

/-!
# Intel XED Lowered Database & Decoding Domain Types (`Db/Types.lean`)

Core algebraic types shared by `Db/Lower.lean`, `Db/Semantics.lean`, and
downstream verified assembler bridges (`A0-XED` `xed-x64-db-bridge`):
- `XedMode`, `XedSpace`, `OpcodeCellKey`
- `FieldEnv` (canonical finite field-value map with `BEq` and
  constructive lookup/update lemmas)
- `LoweredForm`, `DecOp`, `XedDecodedInst`, `LowerCounts`, `LoweredXedDb`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db

open LeanQbe.T.Examples.Xed.Spec

/-- x86 operating mode (`MODE` field: `0` = 16-bit, `1` = 32-bit, `2` = 64-bit). -/
public inductive XedMode where
  | real16
  | legacy32
  | long64
  deriving Inhabited

public instance : BEq XedMode := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩

/-- Numeric `MODE` field value matching Intel XED (`0`, `1`, `2`). -/
@[expose] public def XedMode.toNat : XedMode → Nat
  | .real16 => 0
  | .legacy32 => 1
  | .long64 => 2

/-- Encoding space (`VEXVALID` field: `0` = legacy, `1` = VEX, `2` = EVEX, `3` = XOP). -/
public inductive XedSpace where
  | legacy
  | vex
  | evex
  | xop
  deriving Inhabited

private def XedSpace.fromIdx : Nat → XedSpace
  | 0 => .legacy | 1 => .vex | 2 => .evex | _ => .xop

public instance : DecidableEq XedSpace :=
  decEqInj XedSpace.ctorIdx fun x y h => by
    exact injOfRetract XedSpace.fromIdx (fun z => by cases z <;> rfl) x y h

-- Minimal `Repr` retained only for downstream `FormSig` (`DisjointSig.lean`).
public instance : Repr XedSpace where
  reprPrec s _ := Std.Format.text s!"XedSpace({s.ctorIdx})"

/-- Numeric `VEXVALID` field value matching Intel XED (`0..3`). -/
@[expose] public def XedSpace.toNat : XedSpace → Nat
  | .legacy => 0
  | .vex => 1
  | .evex => 2
  | .xop => 3

/-- Static `(space, mapNo, opcode)` lookup key for cell-indexed decode & `A0-XED` sharding. -/
public structure OpcodeCellKey where
  space : XedSpace
  mapNo : Nat
  opcode : UInt8
  deriving BEq, Inhabited

/-- Finite field environment mapping XED field names (`all-fields.txt`) to `Nat` values. -/
public structure FieldEnv where
  entries : List (String × Nat) := []
  deriving BEq, Inhabited

/-- Empty field environment (all fields default to `0`). -/
@[expose] public def FieldEnv.empty : FieldEnv := ⟨[]⟩

@[expose] public def FieldEnv.lookupAux (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupAux k rest

/-- Look up field `k`, returning `0` if unset (matching XED's zero-initialized storage). -/
@[expose] public def FieldEnv.get (env : FieldEnv) (k : String) : Nat :=
  (FieldEnv.lookupAux k env.entries).getD 0

/-- Check whether field `k` has been explicitly written in `env`. -/
@[expose] public def FieldEnv.has (env : FieldEnv) (k : String) : Bool :=
  (FieldEnv.lookupAux k env.entries).isSome

@[expose] public def FieldEnv.setAux (k : String) (v : Nat) :
    List (String × Nat) → List (String × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest else (k', v') :: setAux k v rest

/-- Update field `k` to `v` in-place (preserving insertion order and key uniqueness). -/
@[expose] public def FieldEnv.set (env : FieldEnv) (k : String) (v : Nat) : FieldEnv :=
  ⟨FieldEnv.setAux k v env.entries⟩

/-- Build a `FieldEnv` by folding `(k, v)` pairs from left to right. -/
@[expose] public def FieldEnv.ofList (xs : List (String × Nat)) : FieldEnv :=
  xs.foldl (fun e p => e.set p.1 p.2) FieldEnv.empty

public theorem FieldEnv.get_empty (k : String) : FieldEnv.empty.get k = 0 := rfl

private theorem FieldEnv.lookupAux_setAux_same (k : String) (v : Nat) :
    ∀ xs, FieldEnv.lookupAux k (FieldEnv.setAux k v xs) = some v
  | [] => by
    dsimp only [FieldEnv.setAux, FieldEnv.lookupAux]
    rw [beq_self_eq_true]
    simp only [↓reduceIte]
  | (k', v') :: rest => by
    unfold FieldEnv.setAux
    cases h : (k == k') with
    | true =>
      simp only [↓reduceIte]
      rw [FieldEnv.lookupAux, beq_self_eq_true]
      simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [FieldEnv.lookupAux, h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact FieldEnv.lookupAux_setAux_same k v rest

private theorem FieldEnv.lookupAux_setAux_ne {k1 k2 : String} (hne : k1 ≠ k2) (v : Nat) :
    ∀ xs, FieldEnv.lookupAux k1 (FieldEnv.setAux k2 v xs) = FieldEnv.lookupAux k1 xs
  | [] => by
    dsimp only [FieldEnv.setAux, FieldEnv.lookupAux]
    rw [beq_eq_false_iff_ne.mpr hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | (k', v') :: rest => by
    unfold FieldEnv.setAux
    cases h2 : (k2 == k') with
    | true =>
      have hk2 : k2 = k' := beq_iff_eq.mp h2
      subst hk2
      have h1 : (k1 == k2) = false := beq_eq_false_iff_ne.mpr hne
      simp only [↓reduceIte]
      rw [FieldEnv.lookupAux, h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [FieldEnv.lookupAux, h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [FieldEnv.lookupAux]
      cases h1 : (k1 == k') with
      | true =>
        simp only [↓reduceIte]
        rw [FieldEnv.lookupAux, h1]
        simp only [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [FieldEnv.lookupAux, h1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact FieldEnv.lookupAux_setAux_ne hne v rest

public theorem FieldEnv.get_set_same (env : FieldEnv) (k : String) (v : Nat) :
    (env.set k v).get k = v := by
  unfold FieldEnv.get FieldEnv.set
  rw [FieldEnv.lookupAux_setAux_same]
  rfl

public theorem FieldEnv.get_set_ne (env : FieldEnv) {k1 k2 : String} (hne : k1 ≠ k2) (v : Nat) :
    (env.set k2 v).get k1 = env.get k1 := by
  unfold FieldEnv.get FieldEnv.set
  rw [FieldEnv.lookupAux_setAux_ne hne]

/-- Lowered single instruction form in `LoweredXedDb` (post macro/range/UDELETE/VERSION/DS). -/
public structure LoweredForm where
  formId : Nat
  sectionNt : String
  iclass : String
  iform : String
  category : String
  extension : String
  isaSet : String
  cpl : Nat
  attributes : List String
  exceptions : Option String
  flags : List FlagClause
  uname : Option String
  version : Nat
  realOpcode : Bool
  pattern : List PatTok
  operands : List OpSpec
  space : XedSpace
  mapNo : Nat
  opcode? : Option UInt8
  deriving Inhabited

@[expose] public def LoweredForm.beq (a b : LoweredForm) : Bool :=
  a.formId == b.formId && a.sectionNt == b.sectionNt && a.iclass == b.iclass &&
  a.iform == b.iform && a.category == b.category && a.extension == b.extension &&
  a.isaSet == b.isaSet && a.cpl == b.cpl && a.attributes == b.attributes &&
  a.exceptions == b.exceptions && a.flags == b.flags && a.uname == b.uname &&
  a.version == b.version && a.realOpcode == b.realOpcode && a.pattern == b.pattern &&
  a.operands == b.operands && a.space == b.space && a.mapNo == b.mapNo &&
  a.opcode? == b.opcode?

public instance : BEq LoweredForm := ⟨LoweredForm.beq⟩

public instance : LawfulBEq LoweredForm where
  rfl {a} := by
    change LoweredForm.beq a a = true; unfold LoweredForm.beq
    simp only [beq_self_eq_true, Bool.and_self]
  eq_of_beq {a b} h := by
    rcases a with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    change LoweredForm.beq _ _ = true at h; unfold LoweredForm.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl

public instance : DecidableEq LoweredForm := decEqOfLawfulBEq

-- Minimal `Repr` retained only for downstream `FormEntry` (`DisjointSig.lean`).
public instance : Repr LoweredForm where
  reprPrec f _ := Std.Format.text (s!"LoweredForm({f.iform})")

/-- Decoded operand value produced by `XedDb.Decodes`. -/
public structure DecOp where
  lhs : String
  rhs : OpRhs
  rw : Option OpRw
  vis : OpVis
  oc2 : Option String
  xtype : Option String
  reg? : Option String := none
  imm? : Option Nat := none
  deriving BEq, Inhabited

/-- Complete decoded instruction record returned by `XedDb.Decodes`. -/
public structure XedDecodedInst where
  len : Nat
  formId : Nat
  iclass : String
  iform : String
  env : FieldEnv
  ops : List DecOp
  deriving BEq, Inhabited

/-- Exact record-count reconciliation summary matching Intel XED `v2026.08.23` (§2.4). -/
public structure LowerCounts where
  rawDecBlocks : Nat
  rawDecForms : Nat
  rawEncBlocks : Nat
  rawEncForms : Nat
  rawEnc2Blocks : Nat
  rawEnc2Forms : Nat
  udeleteDroppedDec : Nat
  versionDroppedDec : Nat
  rangeExpandedDec : Nat
  readXedDbCount : Nat
  generatorDecCount : Nat
  generatorTableNodes : Nat
  encDeleteDropped : Nat
  encRangeExpanded : Nat
  encFormsCount : Nat
  encStrictFormsCount : Nat
  deriving BEq, Inhabited

/-- Canonical lowered Intel XED database (`v2026.08.23`). -/
public structure LoweredXedDb where
  fields : Array FieldDecl
  registers : Array RegDecl
  widths : Array WidthDecl
  extraWidths : Array ExtraWidthDecl
  elemTypes : Array ElemType
  maps : Array MapDesc
  state : Array StateMacro
  convTables : Array ConvTable
  ptrNames : Array PtrName
  chips : Array ChipDecl
  cpuid : Array CpuidEntry
  decSpine : NtDef
  decNts : Array NtDef
  encDecNts : Array NtDef
  encNts : Array NtDef
  encSeqs : Array SeqDef
  decForms : Array LoweredForm
  encForms : Array LoweredForm
  enc2Forms : Array LoweredForm
  counts : LowerCounts
  compat : CompatMode

end LeanQbe.T.Examples.Xed.Db
