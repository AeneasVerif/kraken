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

/-- Derive `DecidableEq` via an injective projection `to` (`hinj` stays in `.olean.private`). -/
@[expose] public def decEqInj {α β : Type} (to : α → β)
    (hinj : ∀ x y, to x = to y → x = y) [DecidableEq β] : DecidableEq α :=
  fun a b =>
    match decEq (to a) (to b) with
    | isTrue he => isTrue (hinj a b he)
    | isFalse hne => isFalse (fun he => hne (congrArg to he))

/-- Left inverse `from_` implies `to` is injective (signature-only `public theorem`). -/
public theorem injOfRetract {α β : Type} {to : α → β} (from_ : β → α)
    (hinv : ∀ x, from_ (to x) = x) (x y : α) (h : to x = to y) : x = y :=
  (hinv x).symm.trans ((congrArg from_ h).trans (hinv y))

/-- Derive `DecidableEq` from a lawful `BEq` instance (`O(1)` proof overhead). -/
@[expose] public def decEqOfLawfulBEq {α : Type} [BEq α] [LawfulBEq α] : DecidableEq α :=
  fun a b =>
    if h : a == b then isTrue (beq_iff_eq.mp h)
    else isFalse (fun heq => h (heq ▸ beq_self_eq_true a))

/-- Single pattern bit value (`0`, `1`, or lowercase capture/wildcard letter). -/
public inductive BitVal where
  | b0
  | b1
  | wild (var : Char)
  deriving Inhabited

@[expose] public def BitVal.toKey : BitVal → Nat × Char
  | .b0 => (0, 'a')
  | .b1 => (1, 'a')
  | .wild c => (2, c)

private def BitVal.fromKey (k : Nat × Char) : BitVal :=
  match k.1 with
  | 0 => .b0
  | 1 => .b1
  | _ => .wild k.2

public instance : DecidableEq BitVal :=
  decEqInj BitVal.toKey fun x y h => by
    exact injOfRetract BitVal.fromKey (fun z => by cases z <;> rfl) x y h

/-- Decoder / encoder field I/O tag in `all-fields.txt`. -/
public inductive FieldIo where
  | do_
  | di
  | ds
  | eo
  | ei
  deriving Inhabited

public instance : BEq FieldIo := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩

/-- Operand read/write access mode in `OPERANDS:`. -/
public inductive OpRw where
  | r
  | w
  | rw
  | cr
  | cw
  | crw
  | rcw
  deriving Inhabited

private def OpRw.fromIdx : Nat → OpRw
  | 0 => .r | 1 => .w | 2 => .rw | 3 => .cr | 4 => .cw | 5 => .crw | _ => .rcw

public instance : DecidableEq OpRw :=
  decEqInj OpRw.ctorIdx fun x y h => by
    exact injOfRetract OpRw.fromIdx (fun z => by cases z <;> rfl) x y h

/-- Operand visibility modifier in `OPERANDS:`. -/
public inductive OpVis where
  | default
  | expl
  | impl
  | supp
  | econd
  deriving Inhabited

private def OpVis.fromIdx : Nat → OpVis
  | 0 => .default | 1 => .expl | 2 => .impl | 3 => .supp | _ => .econd

public instance : DecidableEq OpVis :=
  decEqInj OpVis.ctorIdx fun x y h => by
    exact injOfRetract OpVis.fromIdx (fun z => by cases z <;> rfl) x y h

/-- Right-hand side of an operand binding in `OPERANDS:`. -/
public inductive OpRhs where
  | bare
  | nt (name : String)
  | reg (name : String)
  | imm (val : Nat)
  deriving Inhabited

@[expose] public def OpRhs.toKey : OpRhs → Nat × String × Nat
  | .bare => (0, "", 0)
  | .nt n => (1, n, 0)
  | .reg n => (2, n, 0)
  | .imm v => (3, "", v)

private def OpRhs.fromKey (k : Nat × String × Nat) : OpRhs :=
  match k.1 with
  | 0 => .bare
  | 1 => .nt k.2.1
  | 2 => .reg k.2.1
  | _ => .imm k.2.2

public instance : DecidableEq OpRhs :=
  decEqInj OpRhs.toKey fun x y h => by
    exact injOfRetract OpRhs.fromKey (fun z => by cases z <;> rfl) x y h

/-- Relational comparison operator in pattern guards. -/
public inductive GuardOp where
  | eq
  | neq
  deriving Inhabited

private def GuardOp.fromIdx : Nat → GuardOp
  | 0 => .eq | _ => .neq

public instance : DecidableEq GuardOp :=
  decEqInj GuardOp.ctorIdx fun x y h => by
    exact injOfRetract GuardOp.fromIdx (fun z => by cases z <;> rfl) x y h

/-- Value expression in guards and field-binding actions. -/
public inductive GuardVal where
  | num (v : Nat) (bits : Option Nat)
  | ident (s : String)
  | ntCall (name : String) (arg : Option String)
  | any
  | invalid
  deriving Inhabited

@[expose] public def GuardVal.toKey : GuardVal → Nat × Nat × Option Nat × String × Option String
  | .num v b => (0, v, b, "", none)
  | .ident s => (1, 0, none, s, none)
  | .ntCall n a => (2, 0, none, n, a)
  | .any => (3, 0, none, "", none)
  | .invalid => (4, 0, none, "", none)

private def GuardVal.fromKey (k : Nat × Nat × Option Nat × String × Option String) : GuardVal :=
  match k.1 with
  | 0 => .num k.2.1 k.2.2.1
  | 1 => .ident k.2.2.2.1
  | 2 => .ntCall k.2.2.2.1 k.2.2.2.2
  | 3 => .any
  | _ => .invalid

public instance : DecidableEq GuardVal :=
  decEqInj GuardVal.toKey fun x y h => by
    exact injOfRetract GuardVal.fromKey (fun z => by cases z <;> rfl) x y h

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
  deriving Inhabited

public abbrev PatTokKey :=
  (Nat × String × Option String) × (List BitVal × GuardOp × GuardVal) × (Nat × Nat)

@[expose] public def PatTok.toKey : PatTok → PatTokKey
  | .bits bs => ((0, "", none), (bs, .eq, .any), (0, 0))
  | .capture f bs => ((1, f, none), (bs, .eq, .any), (0, 0))
  | .captureEq f bs op v => ((2, f, none), (bs, op, v), (0, 0))
  | .range f lo hi => ((3, f, none), ([], .eq, .any), (lo, hi))
  | .guard f op v => ((4, f, none), ([], op, v), (0, 0))
  | .ntCall n a => ((5, n, a), ([], .eq, .any), (0, 0))
  | .macro n => ((6, n, none), ([], .eq, .any), (0, 0))
  | .otherwise => ((7, "", none), ([], .eq, .any), (0, 0))
  | .reset => ((8, "", none), ([], .eq, .any), (0, 0))
  | .encDelete => ((9, "", none), ([], .eq, .any), (0, 0))

private def PatTok.fromKey (k : PatTokKey) : PatTok :=
  match k.1.1 with
  | 0 => .bits k.2.1.1
  | 1 => .capture k.1.2.1 k.2.1.1
  | 2 => .captureEq k.1.2.1 k.2.1.1 k.2.1.2.1 k.2.1.2.2
  | 3 => .range k.1.2.1 k.2.2.1 k.2.2.2
  | 4 => .guard k.1.2.1 k.2.1.2.1 k.2.1.2.2
  | 5 => .ntCall k.1.2.1 k.1.2.2
  | 6 => .macro k.1.2.1
  | 7 => .otherwise
  | 8 => .reset
  | _ => .encDelete

public instance : DecidableEq PatTok :=
  decEqInj PatTok.toKey fun x y h => by
    exact injOfRetract PatTok.fromKey (fun z => by cases z <;> rfl) x y h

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
  deriving BEq, Inhabited

/-- Multi-register operand modifier (`MULTISOURCE4`, `MULTIDEST2`, `MULTISOURCEDESTn`). -/
public inductive MultiRegKind where
  | source (n : Nat)
  | dest (n : Nat)
  | sourceDest (n : Nat)
  deriving Inhabited

@[expose] public def MultiRegKind.toKey : MultiRegKind → Nat × Nat
  | .source n => (0, n)
  | .dest n => (1, n)
  | .sourceDest n => (2, n)

private def MultiRegKind.fromKey (k : Nat × Nat) : MultiRegKind :=
  match k.1 with
  | 0 => .source k.2
  | 1 => .dest k.2
  | _ => .sourceDest k.2

public instance : DecidableEq MultiRegKind :=
  decEqInj MultiRegKind.toKey fun x y h => by
    exact injOfRetract MultiRegKind.fromKey (fun z => by cases z <;> rfl) x y h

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
  deriving Inhabited

@[expose] public def OpSpec.beq (a b : OpSpec) : Bool :=
  a.lhs == b.lhs && a.rhs == b.rhs && a.rw == b.rw && a.vis == b.vis &&
  a.oc2 == b.oc2 && a.xtype == b.xtype && a.txtCvt == b.txtCvt && a.multiReg == b.multiReg

public instance : BEq OpSpec := ⟨OpSpec.beq⟩

public instance : LawfulBEq OpSpec where
  rfl {a} := by
    change OpSpec.beq a a = true; unfold OpSpec.beq
    simp only [beq_self_eq_true, Bool.and_self]
  eq_of_beq {a b} h := by
    rcases a with ⟨_, _, _, _, _, _, _, _⟩; rcases b with ⟨_, _, _, _, _, _, _, _⟩
    change OpSpec.beq _ _ = true at h; unfold OpSpec.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

public instance : DecidableEq OpSpec := decEqOfLawfulBEq

/-- Individual flag effect tag in `FLAGS:`. -/
public inductive FlagActionKind where
  | mod
  | zero
  | one
  | undef
  | tst
  | pop
  | ah
  deriving Inhabited

private def FlagActionKind.fromIdx : Nat → FlagActionKind
  | 0 => .mod | 1 => .zero | 2 => .one | 3 => .undef | 4 => .tst | 5 => .pop | _ => .ah

public instance : DecidableEq FlagActionKind :=
  decEqInj FlagActionKind.ctorIdx fun x y h => by
    exact injOfRetract FlagActionKind.fromIdx (fun z => by cases z <;> rfl) x y h

/-- Single flag clause in `FLAGS:`. -/
public structure FlagClause where
  cond : Option String
  mode : String
  flags : List (String × FlagActionKind)
  nothing : Bool := false
  deriving Inhabited

@[expose] public def FlagClause.beq (a b : FlagClause) : Bool :=
  a.cond == b.cond && a.mode == b.mode && a.flags == b.flags && a.nothing == b.nothing

public instance : BEq FlagClause := ⟨FlagClause.beq⟩

public instance : LawfulBEq FlagClause where
  rfl {a} := by
    change FlagClause.beq a a = true; unfold FlagClause.beq
    simp only [beq_self_eq_true, Bool.and_self]
  eq_of_beq {a b} h := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    change FlagClause.beq _ _ = true at h; unfold FlagClause.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

public instance : DecidableEq FlagClause := decEqOfLawfulBEq

/-- Single `PATTERN` / `OPERANDS` / `IFORM` variant inside an instruction block. -/
public structure InstForm where
  pattern : List PatTok
  operands : List OpSpec
  iform : Option String
  deriving Inhabited

@[expose] public def InstForm.beq (a b : InstForm) : Bool :=
  a.pattern == b.pattern && a.operands == b.operands && a.iform == b.iform

public instance : BEq InstForm := ⟨InstForm.beq⟩

public instance : LawfulBEq InstForm where
  rfl {a} := by
    change InstForm.beq a a = true; unfold InstForm.beq
    simp only [beq_self_eq_true, Bool.and_self]
  eq_of_beq {a b} h := by
    rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
    change InstForm.beq _ _ = true at h; unfold InstForm.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

public instance : DecidableEq InstForm := decEqOfLawfulBEq

-- Minimal `Repr` retained only for downstream `InstBlockAcc` (`InstParser.lean`).
public instance : Repr InstForm where
  reprPrec f _ := Std.Format.text (s!"InstForm({f.iform.getD ""})")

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
  deriving Inhabited

@[expose] public def InstBlock.beq (a b : InstBlock) : Bool :=
  a.sectionNt == b.sectionNt && a.iclass == b.iclass && a.category == b.category &&
  a.extension == b.extension && a.isaSet == b.isaSet && a.cpl == b.cpl &&
  a.attributes == b.attributes && a.exceptions == b.exceptions && a.flags == b.flags &&
  a.uname == b.uname && a.version == b.version && a.realOpcode == b.realOpcode &&
  a.disasm == b.disasm && a.disasmIntel == b.disasmIntel && a.disasmAtt == b.disasmAtt &&
  a.forms == b.forms

public instance : BEq InstBlock := ⟨InstBlock.beq⟩

public instance : LawfulBEq InstBlock where
  rfl {a} := by
    change InstBlock.beq a a = true; unfold InstBlock.beq
    simp only [beq_self_eq_true, Bool.and_self]
  eq_of_beq {a b} h := by
    rcases a with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    change InstBlock.beq _ _ = true at h; unfold InstBlock.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl

public instance : DecidableEq InstBlock := decEqOfLawfulBEq

-- Minimal `Repr` retained only for downstream `InstBlockAcc` (`InstParser.lean`).
public instance : Repr InstBlock where
  reprPrec b _ := Std.Format.text (s!"InstBlock({b.iclass})")

/-- Top-level item in `all-{dec,enc,enc2}-instructions.txt`. -/
public inductive InstItem where
  | udelete (uname : String)
  | block (blk : InstBlock)
  deriving BEq, Inhabited

/-- Field visibility tag in `all-fields.txt`. -/
public inductive FieldVis where
  | suppressed
  | explicit
  deriving BEq, Inhabited

/-- Field print tag in `all-fields.txt`. -/
public inductive FieldPrint where
  | noprint
  | print
  deriving BEq, Inhabited

/-- Field API visibility scope in `all-fields.txt`. -/
public inductive FieldScope where
  | internal
  | public_
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Register bit width specification in `all-registers.txt`. -/
public inductive RegWidth where
  | fixed (bits : Nat)
  | pair32_64
  | na
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Width atom in `all-widths.txt`: explicit `Nbits` or byte count (`N`, i.e. `8*N` bits). -/
public inductive WidthAtom where
  | bits (n : Nat)
  | bytes (n : Nat)
  deriving BEq, Inhabited

/-- Operand width code declaration from `all-widths.txt`. -/
public structure WidthDecl where
  name : String
  xtype : String
  w16 : WidthAtom
  scaled : Option (WidthAtom × WidthAtom)
  deriving BEq, Inhabited

/-- Kind of fallback entry in `all-extra-widths.txt`. -/
public inductive ExtraWidthKind where
  | nt
  | reg
  | immConst
  deriving Inhabited

public instance : BEq ExtraWidthKind := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩

/-- Fallback width declaration from `all-extra-widths.txt`. -/
public structure ExtraWidthDecl where
  kind : ExtraWidthKind
  name : String
  width : String
  deriving BEq, Inhabited

/-- Element xtype declaration from `all-element-types.txt`. -/
public structure ElemType where
  name : String
  baseType : String
  bits : Nat
  deriving BEq, Inhabited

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
  deriving Inhabited

private def MetaDir.toKey : MetaDir → Nat × String
  | .cplusplus => (0, "")
  | .namespace_ v => (1, v)
  | .hfn v => (2, v)
  | .cfn v => (3, v)
  | .prefix_ v => (4, v)
  | .typename_ v => (5, v)
  | .density v => (6, v)
  | .streamIfdef v => (7, v)
  | .protoPrefix v => (8, v)
  | .extraHeader v => (9, v)

public def MetaDir.beq (a b : MetaDir) : Bool := a.toKey == b.toKey

public instance : BEq MetaDir := ⟨MetaDir.beq⟩

/-- Enumerator entry in a `metaenum` file. -/
public structure EnumVal where
  name : String
  value : Option String
  doc : Option String
  doubleLt : Bool := false
  deriving BEq, Inhabited

/-- Complete parsed `metaenum` file. -/
public structure MetaEnum where
  dirs : List MetaDir
  entries : List EnumVal
  deriving BEq, Inhabited

/-- Single `key -> 'str' | error` entry in `all-conversion-table.txt`. -/
public structure ConvEntry where
  key : String
  val : Option String
  deriving BEq, Inhabited

/-- Conversion table block (`NAME(FIELD)::`) in `all-conversion-table.txt`. -/
public structure ConvTable where
  name : String
  argField : String
  entries : List ConvEntry
  deriving BEq, Inhabited

/-- Pointer-size qualifier from `all-pointer-names.txt`. -/
public structure PtrName where
  bytes : Nat
  intelName : String
  attSuffix : String
  deriving BEq, Inhabited

/-- RHS term in a chip model definition from `all-chip-models.txt`. -/
public inductive ChipExpr where
  | allOf (chip : String)
  | commonSubset (c1 c2 : String)
  | notExt (ext : String)
  | lit (ext : String)
  deriving BEq, Inhabited

/-- Chip model definition from `all-chip-models.txt`. -/
public structure ChipDecl where
  name : String
  exprs : List ChipExpr
  deriving BEq, Inhabited

/-- CPUID bit-level constraint inside a `CpuidRec`. -/
public inductive CpuidBitConstraint where
  | dotBit (bit : Nat)
  | bracketBit (bit : Nat)
  | rangeEq (hi lo val : Nat)
  deriving BEq, Inhabited

/-- Single CPUID leaf/subleaf/register constraint from `all-cpuid.txt`. -/
public structure CpuidRec where
  feat : String
  leaf : String
  subleaf : String
  reg : String
  bits : CpuidBitConstraint
  deriving BEq, Inhabited

/-- Optional tag on the LHS of an `all-cpuid.txt` line. -/
public inductive CpuidFlag where
  | fbit
  | avx10
  deriving BEq, Inhabited

/-- ISA-set to CPUID constraint mapping from `all-cpuid.txt`. -/
public structure CpuidEntry where
  isaSet : String
  flag : Option CpuidFlag
  recs : List CpuidRec
  deriving BEq, Inhabited

/-- Encoding space of an opcode map in `all-map-descriptions.txt`. -/
public inductive MapSpace where
  | legacy
  | vex
  | evex
  | xop
  deriving BEq, Inhabited

/-- Map number in `all-map-descriptions.txt`. -/
public inductive MapNo where
  | num (n : Nat) (isHex : Bool := false)
  | amd3dnow
  deriving BEq, Inhabited

/-- Static ModRM hint in `all-map-descriptions.txt`. -/
public inductive MapModrmHint where
  | var
  | yes
  | no
  deriving BEq, Inhabited

/-- Static displacement hint in `all-map-descriptions.txt`. -/
public inductive MapDispHint where
  | var
  | no
  deriving BEq, Inhabited

/-- Static immediate hint in `all-map-descriptions.txt`. -/
public inductive MapImmHint where
  | var
  | const (n : Nat)
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- State macro definition from `all-state.txt`. -/
public structure StateMacro where
  name : String
  tokens : List String
  deriving BEq, Inhabited

/-- Rule inside a nonterminal block (`|` for decode, `->` for encode). -/
public inductive Rule where
  | dec (lhs : List PatTok) (rhs : List Action)
  | enc (lhs : List PatTok) (rhs : List Action)
  deriving BEq, Inhabited

/-- Nonterminal definition (`[RetType] Name()::` followed by rules). -/
public structure NtDef where
  retType : Option String
  name : String
  isEnc : Bool
  rules : List Rule
  deriving BEq, Inhabited

/-- Encoder `SEQUENCE Name` definition from `all-enc-patterns.txt`. -/
public structure SeqDef where
  name : String
  items : List String
  deriving BEq, Inhabited

/-- Top-level parsed contents of a pattern/spine/encoder-pattern file. -/
public inductive PatItem where
  | nt (def_ : NtDef)
  | seq (def_ : SeqDef)
  deriving BEq, Inhabited

/-- Compatibility mode toggles for upstream Intel XED `v2026.08.23` quirks (§2.5). -/
public structure CompatMode where
  allowDupDfvs : Bool := true
  allowDupWidths : Bool := true
  allowDupElemTypes : Bool := true
  ignoreEncVersion : Bool := false
  fixRegWidthCmp : Bool := true
  deriving BEq, Inhabited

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

end LeanQbe.T.Examples.Xed.Spec
