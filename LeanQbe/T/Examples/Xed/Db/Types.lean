/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.XedCore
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

export LeanQbe.T.XedCore (XedMode XedSpace FieldEnv)

namespace XedMode
export LeanQbe.T.XedCore.XedMode (real16 legacy32 long64 toNat)
end XedMode

namespace XedSpace
export LeanQbe.T.XedCore.XedSpace (legacy vex evex xop toNat)
end XedSpace

/-- Static `(space, mapNo, opcode)` lookup key for cell-indexed decode & `A0-XED` sharding. -/
public structure OpcodeCellKey where
  space : XedSpace
  mapNo : Nat
  opcode : UInt8
  deriving BEq, Inhabited

namespace FieldEnv
export LeanQbe.T.XedCore.FieldEnv
  (mk entries empty lookupAux get has setAux set ofList
   get_empty get_set_same get_set_eq get_set_ne get_set_iff)
end FieldEnv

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
