/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Intel XED `v2026.08.23` Formal Specification AST (`XedSpec`)

Pure Lean 4 algebraic data types representing the complete Intel XED datafile
grammar (`obj/dgen/all-*.txt` and `datafiles/*enum.txt`), plus `CompatMode`
flags for upstream `v2026.08.23` quirks (§2.5).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec

/-- Single pattern bit value (`0`, `1`, or lowercase capture/wildcard letter). -/
public inductive BitVal where
  | b0
  | b1
  | wild (var : Char)
  deriving DecidableEq, Repr, Inhabited

/-- Decoder / encoder field I/O tag in `all-fields.txt`. -/
public inductive FieldIo where
  | do_
  | di
  | ds
  | eo
  | ei
  deriving DecidableEq, Repr, Inhabited

/-- Operand read/write access mode in `OPERANDS:`. -/
public inductive OpRw where
  | r
  | w
  | rw
  | cr
  | cw
  | crw
  | rcw
  deriving DecidableEq, Repr, Inhabited

/-- Operand visibility modifier in `OPERANDS:`. -/
public inductive OpVis where
  | default
  | expl
  | impl
  | supp
  | econd
  deriving DecidableEq, Repr, Inhabited

/-- Right-hand side of an operand binding in `OPERANDS:`. -/
public inductive OpRhs where
  | bare
  | nt (name : String)
  | reg (name : String)
  | imm (val : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Relational comparison operator in pattern guards. -/
public inductive GuardOp where
  | eq
  | neq
  deriving DecidableEq, Repr, Inhabited

/-- Value expression in guards and field-binding actions. -/
public inductive GuardVal where
  | num (v : Nat) (bits : Option Nat)
  | ident (s : String)
  | ntCall (name : String) (arg : Option String)
  | any
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- Pattern token on the LHS of a rule or inside `PATTERN:`. -/
public inductive PatTok where
  | bits (bs : List BitVal)
  | capture (field : String) (bs : List BitVal)
  | captureEq (field : String) (bs : List BitVal) (op : GuardOp) (val : GuardVal)
  | range (field : String) (lo hi : Nat)
  | guard (field : String) (op : GuardOp) (val : GuardVal)
  | ntCall (name : String) (arg : Option String)
  | macro (name : String)
  | otherwise
  | reset
  | encDelete
  deriving DecidableEq, Repr, Inhabited

/-- Action on the RHS of a decode (`|`) or encode (`->`) rule. -/
public inductive Action where
  | bind (field : String) (val : GuardVal)
  | bindNt (field : String) (nt : String) (trailingColon : Bool := false)
  | call (nt : String) (arg : Option String)
  | emit (tok : PatTok)
  | ret (val : String)
  | noReturn
  | nothing
  | error
  | reset
  deriving DecidableEq, Repr, Inhabited

/-- Multi-register operand modifier (`MULTISOURCE4`, `MULTIDEST2`, `MULTISOURCEDESTn`). -/
public inductive MultiRegKind where
  | source (n : Nat)
  | dest (n : Nat)
  | sourceDest (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Parsed operand specifier in an instruction's `OPERANDS:` list. -/
public structure OpSpec where
  lhs : String
  rhs : OpRhs
  rw : Option OpRw
  vis : OpVis
  oc2 : Option String
  xtype : Option String
  txtCvt : Option String
  multiReg : Option MultiRegKind
  deriving DecidableEq, Repr, Inhabited

/-- Individual flag effect tag in `FLAGS:`. -/
public inductive FlagActionKind where
  | mod
  | zero
  | one
  | undef
  | tst
  | pop
  | ah
  deriving DecidableEq, Repr, Inhabited

/-- Single flag clause in `FLAGS:`. -/
public structure FlagClause where
  cond : Option String
  mode : String
  flags : List (String × FlagActionKind)
  nothing : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Single `PATTERN` / `OPERANDS` / `IFORM` variant inside an instruction block. -/
public structure InstForm where
  pattern : List PatTok
  operands : List OpSpec
  iform : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Top-level `{ ... }` instruction block in `all-{dec,enc}-instructions.txt`. -/
public structure InstBlock where
  sectionNt : String
  iclass : String
  category : String
  extension : String
  isaSet : Option String
  cpl : Nat
  attributes : List String
  exceptions : Option String
  flags : List FlagClause
  uname : Option String
  version : Nat
  realOpcode : Bool
  disasm : Option String
  disasmIntel : Option String
  disasmAtt : Option String
  forms : List InstForm
  deriving DecidableEq, Repr, Inhabited

/-- Top-level item in `all-{dec,enc,enc2}-instructions.txt`. -/
public inductive InstItem where
  | udelete (uname : String)
  | block (blk : InstBlock)
  deriving DecidableEq, Repr, Inhabited

/-- Field visibility tag in `all-fields.txt`. -/
public inductive FieldVis where
  | suppressed
  | explicit
  deriving DecidableEq, Repr, Inhabited

/-- Field print tag in `all-fields.txt`. -/
public inductive FieldPrint where
  | noprint
  | print
  deriving DecidableEq, Repr, Inhabited

/-- Field API visibility scope in `all-fields.txt`. -/
public inductive FieldScope where
  | internal
  | public_
  deriving DecidableEq, Repr, Inhabited

/-- Scalar operand storage field declaration from `all-fields.txt`. -/
public structure FieldDecl where
  name : String
  ctype : String
  bits : Nat
  vis : FieldVis
  printMode : FieldPrint
  scope : FieldScope
  decIo : FieldIo
  encIo : FieldIo
  deriving DecidableEq, Repr, Inhabited

/-- Register bit width specification in `all-registers.txt`. -/
public inductive RegWidth where
  | fixed (bits : Nat)
  | pair32_64
  | na
  deriving DecidableEq, Repr, Inhabited

/-- Register declaration from `all-registers.txt`. -/
public structure RegDecl where
  name : String
  regClass : String
  width : RegWidth
  enclosing : Option String
  enclSecondary : Option String
  regId : Option Nat
  idKind : Option String
  printName : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Width atom in `all-widths.txt`: explicit `Nbits` or byte count (`N`, i.e. `8*N` bits). -/
public inductive WidthAtom where
  | bits (n : Nat)
  | bytes (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Operand width code declaration from `all-widths.txt`. -/
public structure WidthDecl where
  name : String
  xtype : String
  w16 : WidthAtom
  scaled : Option (WidthAtom × WidthAtom)
  deriving DecidableEq, Repr, Inhabited

/-- Kind of fallback entry in `all-extra-widths.txt`. -/
public inductive ExtraWidthKind where
  | nt
  | reg
  | immConst
  deriving DecidableEq, Repr, Inhabited

/-- Fallback width declaration from `all-extra-widths.txt`. -/
public structure ExtraWidthDecl where
  kind : ExtraWidthKind
  name : String
  width : String
  deriving DecidableEq, Repr, Inhabited

/-- Element xtype declaration from `all-element-types.txt`. -/
public structure ElemType where
  name : String
  baseType : String
  bits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Directive in a `metaenum` file (`*enum.txt`, `all-errors.txt`, `all-element-type-base.txt`). -/
public inductive MetaDir where
  | cplusplus
  | namespace_ (val : String)
  | hfn (val : String)
  | cfn (val : String)
  | prefix_ (val : String)
  | typename_ (val : String)
  | density (val : String)
  | streamIfdef (val : String)
  | protoPrefix (val : String)
  | extraHeader (val : String)
  deriving DecidableEq, Repr, Inhabited

/-- Enumerator entry in a `metaenum` file. -/
public structure EnumVal where
  name : String
  value : Option String
  doc : Option String
  doubleLt : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Complete parsed `metaenum` file. -/
public structure MetaEnum where
  dirs : List MetaDir
  entries : List EnumVal
  deriving DecidableEq, Repr, Inhabited

/-- Single `key -> 'str' | error` entry in `all-conversion-table.txt`. -/
public structure ConvEntry where
  key : String
  val : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Conversion table block (`NAME(FIELD)::`) in `all-conversion-table.txt`. -/
public structure ConvTable where
  name : String
  argField : String
  entries : List ConvEntry
  deriving DecidableEq, Repr, Inhabited

/-- Pointer-size qualifier from `all-pointer-names.txt`. -/
public structure PtrName where
  bytes : Nat
  intelName : String
  attSuffix : String
  deriving DecidableEq, Repr, Inhabited

/-- RHS term in a chip model definition from `all-chip-models.txt`. -/
public inductive ChipExpr where
  | allOf (chip : String)
  | commonSubset (c1 c2 : String)
  | notExt (ext : String)
  | lit (ext : String)
  deriving DecidableEq, Repr, Inhabited

/-- Chip model definition from `all-chip-models.txt`. -/
public structure ChipDecl where
  name : String
  exprs : List ChipExpr
  deriving DecidableEq, Repr, Inhabited

/-- CPUID bit-level constraint inside a `CpuidRec`. -/
public inductive CpuidBitConstraint where
  | dotBit (bit : Nat)
  | bracketBit (bit : Nat)
  | rangeEq (hi lo val : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Single CPUID leaf/subleaf/register constraint from `all-cpuid.txt`. -/
public structure CpuidRec where
  feat : String
  leaf : String
  subleaf : String
  reg : String
  bits : CpuidBitConstraint
  deriving DecidableEq, Repr, Inhabited

/-- Optional tag on the LHS of an `all-cpuid.txt` line. -/
public inductive CpuidFlag where
  | fbit
  | avx10
  deriving DecidableEq, Repr, Inhabited

/-- ISA-set to CPUID constraint mapping from `all-cpuid.txt`. -/
public structure CpuidEntry where
  isaSet : String
  flag : Option CpuidFlag
  recs : List CpuidRec
  deriving DecidableEq, Repr, Inhabited

/-- Encoding space of an opcode map in `all-map-descriptions.txt`. -/
public inductive MapSpace where
  | legacy
  | vex
  | evex
  | xop
  deriving DecidableEq, Repr, Inhabited

/-- Map number in `all-map-descriptions.txt`. -/
public inductive MapNo where
  | num (n : Nat) (isHex : Bool := false)
  | amd3dnow
  deriving DecidableEq, Repr, Inhabited

/-- Static ModRM hint in `all-map-descriptions.txt`. -/
public inductive MapModrmHint where
  | var
  | yes
  | no
  deriving DecidableEq, Repr, Inhabited

/-- Static displacement hint in `all-map-descriptions.txt`. -/
public inductive MapDispHint where
  | var
  | no
  deriving DecidableEq, Repr, Inhabited

/-- Static immediate hint in `all-map-descriptions.txt`. -/
public inductive MapImmHint where
  | var
  | const (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Opcode map description from `all-map-descriptions.txt`. -/
public structure MapDesc where
  name : String
  space : MapSpace
  esc : Option String
  mapOpc : Option String
  mapNo : MapNo
  modrm : MapModrmHint
  disp : MapDispHint
  imm : MapImmHint
  opcPos : Int
  pattern : String
  deriving DecidableEq, Repr, Inhabited

/-- State macro definition from `all-state.txt`. -/
public structure StateMacro where
  name : String
  tokens : List String
  deriving DecidableEq, Repr, Inhabited

/-- Rule inside a nonterminal block (`|` for decode, `->` for encode). -/
public inductive Rule where
  | dec (lhs : List PatTok) (rhs : List Action)
  | enc (lhs : List PatTok) (rhs : List Action)
  deriving DecidableEq, Repr, Inhabited

/-- Nonterminal definition (`[RetType] Name()::` followed by rules). -/
public structure NtDef where
  retType : Option String
  name : String
  isEnc : Bool
  rules : List Rule
  deriving DecidableEq, Repr, Inhabited

/-- Encoder `SEQUENCE Name` definition from `all-enc-patterns.txt`. -/
public structure SeqDef where
  name : String
  items : List String
  deriving DecidableEq, Repr, Inhabited

/-- Top-level parsed contents of a pattern/spine/encoder-pattern file. -/
public inductive PatItem where
  | nt (def_ : NtDef)
  | seq (def_ : SeqDef)
  deriving DecidableEq, Repr, Inhabited

/-- Compatibility mode toggles for upstream Intel XED `v2026.08.23` quirks (§2.5). -/
public structure CompatMode where
  allowDupDfvs : Bool := true
  allowDupWidths : Bool := true
  allowDupElemTypes : Bool := true
  ignoreEncVersion : Bool := false
  fixRegWidthCmp : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Complete XED specification database (D0 metadata + patterns; D1 fills instructions). -/
public structure XedDb where
  fields : Array FieldDecl
  registers : Array RegDecl
  widths : Array WidthDecl
  extraWidths : Array ExtraWidthDecl
  elemTypes : Array ElemType
  elemTypeBases : MetaEnum
  errors : MetaEnum
  enums : Array (String × MetaEnum)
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
  decInsts : Array InstBlock := #[]
  encInsts : Array InstBlock := #[]
  decUDel : Array String := #[]
  encUDel : Array String := #[]
  deriving Repr

end LeanQbe.T.Examples.Xed.Spec
