module

public import LeanQbe.T.BlockLayout
public import LeanQbe.T.Arm64.Base

/-!
# AArch64 Profile-Free Block Placement & Branch-Polarity Layout (`Arm64/BlockLayout`)

Pure AAPCS64 instantiation of `LeanQbe.T.BlockLayout` (`armLayoutOps`, `armLayoutDirs`) with
zero `*Lemmas*` imports. Supports inverting `B.cond`, `CBZ`/`CBNZ`, and `TBZ`/`TBNZ` while
eliding redundant `B` jumps and preserving `STP`/`LDP` pairs verbatim.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T
open LeanQbe.T.BlockLayout

/-- Generalized AArch64 conditional-branch predicate (`B.cc`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`). -/
inductive ArmBrCond where
  | cond (c : ArmCond)
  | cbz (w : RegWidth) (r : RegOrZr w)
  | cbnz (w : RegWidth) (r : RegOrZr w)
  | tbz (w : RegWidth) (r : RegOrZr w) (bit : Nat)
  | tbnz (w : RegWidth) (r : RegOrZr w) (bit : Nat)
  deriving Repr, DecidableEq

/-- Logical negation of an `ArmBrCond`. -/
def ArmBrCond.neg : ArmBrCond → ArmBrCond
  | .cond c => .cond (armNegCond c)
  | .cbz w r => .cbnz w r
  | .cbnz w r => .cbz w r
  | .tbz w r b => .tbnz w r b
  | .tbnz w r b => .tbz w r b

/-- Convert a Kraken `CondCode` (excluding `.AL`/`.NV`) to `ArmCond`. -/
def armCondOfKraken? : CondCode → Option ArmCond
  | .EQ => some .eq | .NE => some .ne | .CS => some .cs | .CC => some .cc
  | .MI => some .mi | .PL => some .pl | .VS => some .vs | .VC => some .vc
  | .HI => some .hi | .LS => some .ls | .GE => some .ge | .LT => some .lt
  | .GT => some .gt | .LE => some .le | .AL | .NV => none

/-- True iff `e : ConstExpr` is completely independent of PC and `[Labels]`. -/
def armConstPure : ConstExpr → Bool
  | .int64 _ => true
  | .add e1 e2 | .sub e1 e2 => armConstPure e1 && armConstPure e2
  | .label _ | .lo12 _ | .pg_hi21 _ | .before_current_instruction | .after_current_instruction =>
    false

/-- True iff `a : AddrExpr` is PC- and label-independent. -/
def armAddrPure (a : AddrExpr) : Bool :=
  match a.off with
  | .imm ia => armConstPure ia.imm
  | .reg _ => true

/-- True iff `a : AddrOrLit` is PC- and label-independent (no literal-pool / label load). -/
def armAddrOrLitPure : AddrOrLit → Bool
  | .addr a => armAddrPure a
  | .lit _ => false

/-- True iff `x : ExtOrImmReg` is PC- and label-independent. -/
def armExtOrImmPure : ExtOrImmReg → Bool
  | .ext _ => true
  | .imm im => armConstPure im.imm

/-- True iff an AArch64 `Operation w` is straightline and PC/label-independent. -/
def armOpStraightPure {w : RegWidth} : Operation w → Bool
  | .LDR _ s => armAddrOrLitPure s
  | .LDRSW _ s => armAddrOrLitPure s
  | .STR _ a | .LDP _ _ a | .STP _ _ a | .LDRB _ a | .STRB _ a
  | .LDRSB _ a | .LDRH _ a | .STRH _ a | .LDRSH _ a | .LDPSW _ _ a | .PRFM _ a =>
    armAddrPure a
  | .LDUR _ u | .STUR _ u | .LDURB _ u | .STURB _ u | .LDURSB _ u
  | .LDURH _ u | .STURH _ u | .LDURSH _ u | .LDURSW _ u =>
    armConstPure u.imm
  | .ADD_e _ _ s2 | .ADDS_e _ _ s2 | .SUB_e _ _ s2 | .SUBS_e _ _ s2 =>
    armExtOrImmPure s2
  | .AND_i _ _ imm | .ANDS_i _ _ imm | .ORR_i _ _ imm | .EOR_i _ _ imm
  | .MOVZ _ imm _ | .MOVK _ imm _ | .MOVN _ imm _ =>
    armConstPure imm
  | .ADD_s .. | .ADDS_s .. | .SUB_s .. | .SUBS_s ..
  | .ADC .. | .ADCS .. | .SBC .. | .SBCS .. | .SDIV .. | .UDIV ..
  | .MADD .. | .MSUB .. | .SMULH .. | .UMULH ..
  | .SMADDL .. | .UMADDL .. | .SMSUBL .. | .UMSUBL ..
  | .AND_s .. | .ANDS_s .. | .ORR_s .. | .ORN_s ..
  | .EOR_s .. | .EON_s .. | .BIC_s .. | .BICS_s ..
  | .BFM .. | .SBFM .. | .UBFM .. | .CLZ .. | .CLS ..
  | .RBIT .. | .REV .. | .REV16 .. | .REV32 .. | .EXTR ..
  | .LSLV .. | .LSRV .. | .ASRV .. | .RORV ..
  | .CSEL .. | .CSINC .. | .CSINV .. | .CSNEG ..
  | .CCMP_reg .. | .CCMP_imm .. | .CCMN_reg .. | .CCMN_imm ..
  | .NOP => true
  | .ADR .. | .ADRP .. | .B .. | .B_cond .. | .BL .. | .BLR .. | .BR .. | .RET ..
  | .CBZ .. | .CBNZ .. | .TBZ .. | .TBNZ .. | .NEON .. => false

/-- True iff `cc : CondCode` is one of the 14 invertible architectural conditions
(excluding `.AL`/`.NV`). -/
def armCondInvertible : CondCode → Bool
  | .AL | .NV => false
  | _ => true

/-- True iff `d : Directive` is safely relocatable by `BlockLayout`. -/
def armDirRelocatable : Directive → Bool
  | .label _ => true
  | .byteArray _ | .word _ _ => false
  | .instr ⟨_, op⟩ =>
    match op with
    | .B (.label _) | .BL (.label _) | .RET _
    | .CBZ _ (.label _) | .CBNZ _ (.label _)
    | .TBZ _ _ (.label _) | .TBNZ _ _ (.label _) => true
    | .B_cond cc (.label _) => armCondInvertible cc
    | op => armOpStraightPure op

/-- Pure kernel-reducible prefix check on `List Char` (delegates to `stripPrefixChars`). -/
def armCharsHasPrefix (hay needle : List Char) : Bool :=
  (stripPrefixChars needle hay).isSome

/-- Pure kernel-reducible substring check on `List Char`. -/
def armCharsHasSubstr : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: t, needle => if armCharsHasPrefix (h :: t) needle then true else armCharsHasSubstr t needle

/-- Heuristic cold-callee recognizer (`oom`, `abort`, `fatal`, `error`, `panic`, `die`,
`_slow`, `deactivate_variable`, `tiers_init`, `rescale_scores`, `overflow`). -/
def isArmColdCalleeName (sym : Sym) : Bool :=
  let cs := sym.toList
  sym == "die" ||
  armCharsHasSubstr cs ['o', 'o', 'm'] ||
  armCharsHasSubstr cs ['a', 'b', 'o', 'r', 't'] ||
  armCharsHasSubstr cs ['f', 'a', 't', 'a', 'l'] ||
  armCharsHasSubstr cs ['e', 'r', 'r', 'o', 'r'] ||
  armCharsHasSubstr cs ['p', 'a', 'n', 'i', 'c'] ||
  armCharsHasSubstr cs ['_', 'd', 'i', 'e'] ||
  armCharsHasSubstr cs ['_', 's', 'l', 'o', 'w'] ||
  armCharsHasSubstr cs ['d', 'e', 'a', 'c', 't', 'i', 'v', 'a', 't', 'e', '_',
    'v', 'a', 'r', 'i', 'a', 'b', 'l', 'e'] ||
  armCharsHasSubstr cs ['t', 'i', 'e', 'r', 's', '_', 'i', 'n', 'i', 't'] ||
  armCharsHasSubstr cs ['r', 'e', 's', 'c', 'a', 'l', 'e', '_', 's', 'c', 'o', 'r', 'e', 's'] ||
  armCharsHasSubstr cs ['o', 'v', 'e', 'r', 'f', 'l', 'o', 'w']

/-- Canonical AArch64 `B l` directive. -/
def armMkJmp (l : Sym) : Directive :=
  .instr ⟨.W64, .B (.label l)⟩

/-- Canonical AArch64 conditional branch directive (`B.cc`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`). -/
def armMkCond (bc : ArmBrCond) (l : Sym) : Directive :=
  match bc with
  | .cond c => .instr ⟨.W64, .B_cond c.toKraken (.label l)⟩
  | .cbz w r => .instr ⟨w, .CBZ r (.label l)⟩
  | .cbnz w r => .instr ⟨w, .CBNZ r (.label l)⟩
  | .tbz w r bit => .instr ⟨w, .TBZ r bit (.label l)⟩
  | .tbnz w r bit => .instr ⟨w, .TBNZ r bit (.label l)⟩

/-- Heuristic memory-instruction detector (used only by untrusted planner `planOrder`). -/
def armDirHasMem : Directive → Bool
  | .instr ⟨_, .LDR ..⟩ | .instr ⟨_, .STR ..⟩ | .instr ⟨_, .LDUR ..⟩ | .instr ⟨_, .STUR ..⟩
  | .instr ⟨_, .LDP ..⟩ | .instr ⟨_, .STP ..⟩ | .instr ⟨_, .LDRB ..⟩ | .instr ⟨_, .STRB ..⟩
  | .instr ⟨_, .LDURB ..⟩ | .instr ⟨_, .STURB ..⟩ | .instr ⟨_, .LDRSB ..⟩ | .instr ⟨_, .LDURSB ..⟩
  | .instr ⟨_, .LDRH ..⟩ | .instr ⟨_, .STRH ..⟩ | .instr ⟨_, .LDURH ..⟩ | .instr ⟨_, .STURH ..⟩
  | .instr ⟨_, .LDRSH ..⟩ | .instr ⟨_, .LDURSH ..⟩ | .instr ⟨_, .LDRSW ..⟩ | .instr ⟨_, .LDURSW ..⟩
  | .instr ⟨_, .LDPSW ..⟩ => true
  | _ => false

/-- AAPCS64 AArch64 `LayoutOps` instantiation. -/
def armLayoutOps : LayoutOps Directive ArmBrCond where
  labelOf?
    | .label l => some l
    | _ => none
  mkLabel := .label
  jmpOf?
    | .instr ⟨.W64, .B (.label l)⟩ => some l
    | _ => none
  mkJmp := armMkJmp
  condOf?
    | .instr ⟨.W64, .B_cond c (.label l)⟩ =>
      (armCondOfKraken? c).map fun ac => (.cond ac, l)
    | .instr ⟨w, .CBZ r (.label l)⟩ => some (.cbz w r, l)
    | .instr ⟨w, .CBNZ r (.label l)⟩ => some (.cbnz w r, l)
    | .instr ⟨w, .TBZ r bit (.label l)⟩ => some (.tbz w r bit, l)
    | .instr ⟨w, .TBNZ r bit (.label l)⟩ => some (.tbnz w r bit, l)
    | _ => none
  mkCond := armMkCond
  negCond := ArmBrCond.neg
  isNoFall
    | .instr ⟨.W64, .RET _⟩ => true
    | .instr ⟨.W64, .B _⟩ => true
    | .instr ⟨.W64, .BR _⟩ => true
    | _ => false
  isCall
    | .instr ⟨.W64, .BL _⟩ => true
    | .instr ⟨.W64, .BLR _⟩ => true
    | _ => false
  isColdCall
    | .instr ⟨.W64, .BL (.label sym)⟩ => isArmColdCalleeName sym
    | _ => false
  hasMem := armDirHasMem
  isRelocatable := armDirRelocatable

/-- AAPCS64 AArch64 verified profile-free block-placement & branch-polarity layout pass. -/
def armLayoutDirs (dirs : List Directive) : List Directive :=
  layoutDirs armLayoutOps dirs

end LeanQbe.T.Arm64
