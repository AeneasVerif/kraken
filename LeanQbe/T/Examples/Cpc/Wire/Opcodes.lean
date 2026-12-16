/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `CPC1` Append-Only Opcode Tables (`Cpc.Wire.Opcodes`)

Stable, append-only opcode numbering tables for:
1. `NodeOp` (`u16` operator code in `NodeRec.w2 = op + (ar << 16)`), partitioned into reserved
   hex blocks per theory (Core/Bool/Eq, Int/Real, BitVec, Arrays, Skolems, Binders/DT, Strings/Re).
2. `StepOp` (`u16` rule opcode in `StepHeader.w0 = opc + (flags << 16)`), covering Phases 0-4
   (`ASSUME`/`LEMMA`/`PUSH`/`POP`, EqCore, Bool/CNF, Clauses, `EVAL1`, `RARE`, `SUB_*`, Arith,
   BitVec, Arrays, Quantifiers, Datatypes, Strings/Regex). By design, `0x0000` is invalid and
   there is NO opcode that accepts `trust` (Gate G4.4).
3. `RareOp` (`u8` ISA `0x00..0x10`) and auxiliary RARE sub-opcodes (`RareExprOp`, `RareRel`,
   `RareLitPred`, `RareBvxKind`, `RareSortGuard`) per Ruling 4.

Ownership convention (Section 4.0): this file is **append-only**. Future PRs may only append new
entries inside unused slots; existing numeric codes must never be renumbered or reused.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. DAG Term Node Operators (`NodeOp`, `u16`) -/

/-- Term node operator tag (`NodeRec.op`, `u16`). Append-only by hex block. -/
inductive NodeOp where
  -- 0x0000..0x001F: Symbols, Literals, Core Bool, Equality, ITE
  | symRef
  | symApp
  | boolTrue
  | boolFalse
  | intPos
  | intNeg
  | bvLit
  | strLit
  | not
  | and
  | or
  | xor
  | implies
  | eq
  | distinct
  | ite
  -- 0x0020..0x003F: Int & Real Arithmetic
  | intNegOp
  | intAbs
  | intAdd
  | intSub
  | intMul
  | intDiv
  | intMod
  | intDivTotal
  | intModTotal
  | intLe
  | intLt
  | intGe
  | intGt
  | intPow2
  | intLog2
  | intIsPow2
  | toReal
  | toInt
  | isInt
  | realNegOp
  | realAbs
  | realAdd
  | realSub
  | realMul
  | realDiv
  | realDivTotal
  | realLe
  | realLt
  | realGe
  | realGt
  | realLit
  -- 0x0040..0x007F: BitVec (indexed ops carry numeral-literal children per Ruling 2)
  | bvnot
  | bvneg
  | bvnego
  | bvand
  | bvor
  | bvxor
  | bvnand
  | bvnor
  | bvxnor
  | bvadd
  | bvsub
  | bvmul
  | bvudiv
  | bvurem
  | bvsdiv
  | bvsrem
  | bvsmod
  | bvshl
  | bvlshr
  | bvashr
  | bvcomp
  | bvconcat
  | bvextract
  | bvZeroExtend
  | bvSignExtend
  | bvRepeat
  | bvRotateLeft
  | bvRotateRight
  | bvult
  | bvule
  | bvugt
  | bvuge
  | bvslt
  | bvsle
  | bvsgt
  | bvsge
  | bvuaddo
  | bvsaddo
  | bvumulo
  | bvsmulo
  | bvusubo
  | bvssubo
  | bvsdivo
  | intToBv
  | ubvToInt
  | sbvToInt
  | bvSize
  -- 0x0080..0x008F: Arrays
  | arraySelect
  | arrayStore
  | arrayConst
  -- 0x0090..0x009F: Interpreted Choice / Skolem Operators (Ruling 3 & 5)
  | purify
  | intDivByZero
  | modByZero
  | realDivByZero
  | arrayDeqDiff
  | quantSkolemize
  -- 0x00A0..0x00AF: Binders & Datatypes (Phase 3)
  | forallOp
  | existsOp
  | lambdaOp
  | dtTester
  | dtUpdater
  -- 0x00B0..0x00DF: Sequences, Strings & Regular Languages (Phase 3)
  | seqEmpty
  | seqUnit
  | seqConcat
  | seqLen
  | seqExtract
  | seqIndexOf
  | seqAt
  | seqNth
  | seqContains
  | seqPrefixOf
  | seqSuffixOf
  | seqReplace
  | seqReplaceAll
  | seqUpdate
  | seqRev
  | strLt
  | strLe
  | strToCode
  | strFromCode
  | strToInt
  | strFromInt
  | strToUpper
  | strToLower
  | strIsDigit
  | strInRe
  | strToRe
  | reNone
  | reAll
  | reAllChar
  | reConcat
  | reUnion
  | reInter
  | reStar
  | rePlus
  | reOpt
  | reComp
  | reRange
  | reDiff

protected def NodeOp.ctorIdx (x : NodeOp) : Nat :=
  NodeOp.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5)
    (nat_lit 6) (nat_lit 7) (nat_lit 8) (nat_lit 9) (nat_lit 10) (nat_lit 11) (nat_lit 12)
    (nat_lit 13) (nat_lit 14) (nat_lit 15) (nat_lit 16) (nat_lit 17) (nat_lit 18) (nat_lit 19)
    (nat_lit 20) (nat_lit 21) (nat_lit 22) (nat_lit 23) (nat_lit 24) (nat_lit 25) (nat_lit 26)
    (nat_lit 27) (nat_lit 28) (nat_lit 29) (nat_lit 30) (nat_lit 31) (nat_lit 32) (nat_lit 33)
    (nat_lit 34) (nat_lit 35) (nat_lit 36) (nat_lit 37) (nat_lit 38) (nat_lit 39) (nat_lit 40)
    (nat_lit 41) (nat_lit 42) (nat_lit 43) (nat_lit 44) (nat_lit 45) (nat_lit 46) (nat_lit 47)
    (nat_lit 48) (nat_lit 49) (nat_lit 50) (nat_lit 51) (nat_lit 52) (nat_lit 53) (nat_lit 54)
    (nat_lit 55) (nat_lit 56) (nat_lit 57) (nat_lit 58) (nat_lit 59) (nat_lit 60) (nat_lit 61)
    (nat_lit 62) (nat_lit 63) (nat_lit 64) (nat_lit 65) (nat_lit 66) (nat_lit 67) (nat_lit 68)
    (nat_lit 69) (nat_lit 70) (nat_lit 71) (nat_lit 72) (nat_lit 73) (nat_lit 74) (nat_lit 75)
    (nat_lit 76) (nat_lit 77) (nat_lit 78) (nat_lit 79) (nat_lit 80) (nat_lit 81) (nat_lit 82)
    (nat_lit 83) (nat_lit 84) (nat_lit 85) (nat_lit 86) (nat_lit 87) (nat_lit 88) (nat_lit 89)
    (nat_lit 90) (nat_lit 91) (nat_lit 92) (nat_lit 93) (nat_lit 94) (nat_lit 95) (nat_lit 96)
    (nat_lit 97) (nat_lit 98) (nat_lit 99) (nat_lit 100) (nat_lit 101) (nat_lit 102)
    (nat_lit 103) (nat_lit 104) (nat_lit 105) (nat_lit 106) (nat_lit 107) (nat_lit 108)
    (nat_lit 109) (nat_lit 110) (nat_lit 111) (nat_lit 112) (nat_lit 113) (nat_lit 114)
    (nat_lit 115) (nat_lit 116) (nat_lit 117) (nat_lit 118) (nat_lit 119) (nat_lit 120)
    (nat_lit 121) (nat_lit 122) (nat_lit 123) (nat_lit 124) (nat_lit 125) (nat_lit 126)
    (nat_lit 127) (nat_lit 128) (nat_lit 129) (nat_lit 130) (nat_lit 131) (nat_lit 132)
    (nat_lit 133) (nat_lit 134) (nat_lit 135) (nat_lit 136) (nat_lit 137) (nat_lit 138)
    (nat_lit 139) (nat_lit 140) (nat_lit 141) (nat_lit 142) (nat_lit 143) (nat_lit 144)
    (nat_lit 145)

end

private def NodeOp.ofNatRows : Array (Array NodeOp) :=
  Array.mk
    [Array.mk [.symRef, .symApp, .boolTrue, .boolFalse, .intPos, .intNeg, .bvLit, .strLit,
       .not, .and, .or, .xor, .implies, .eq, .distinct, .ite],
     Array.mk [.intNegOp, .intAbs, .intAdd, .intSub, .intMul, .intDiv, .intMod, .intDivTotal,
       .intModTotal, .intLe, .intLt, .intGe, .intGt, .intPow2, .intLog2, .intIsPow2],
     Array.mk [.toReal, .toInt, .isInt, .realNegOp, .realAbs, .realAdd, .realSub, .realMul,
       .realDiv, .realDivTotal, .realLe, .realLt, .realGe, .realGt, .realLit, .bvnot],
     Array.mk [.bvneg, .bvnego, .bvand, .bvor, .bvxor, .bvnand, .bvnor, .bvxnor, .bvadd,
       .bvsub, .bvmul, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod],
     Array.mk [.bvshl, .bvlshr, .bvashr, .bvcomp, .bvconcat, .bvextract, .bvZeroExtend,
       .bvSignExtend, .bvRepeat, .bvRotateLeft, .bvRotateRight, .bvult, .bvule, .bvugt, .bvuge,
       .bvslt],
     Array.mk [.bvsle, .bvsgt, .bvsge, .bvuaddo, .bvsaddo, .bvumulo, .bvsmulo, .bvusubo,
       .bvssubo, .bvsdivo, .intToBv, .ubvToInt, .sbvToInt, .bvSize, .arraySelect, .arrayStore],
     Array.mk [.arrayConst, .purify, .intDivByZero, .modByZero, .realDivByZero, .arrayDeqDiff,
       .quantSkolemize, .forallOp, .existsOp, .lambdaOp, .dtTester, .dtUpdater, .seqEmpty,
       .seqUnit, .seqConcat, .seqLen],
     Array.mk [.seqExtract, .seqIndexOf, .seqAt, .seqNth, .seqContains, .seqPrefixOf,
       .seqSuffixOf, .seqReplace, .seqReplaceAll, .seqUpdate, .seqRev, .strLt, .strLe,
       .strToCode, .strFromCode, .strToInt],
     Array.mk [.strFromInt, .strToUpper, .strToLower, .strIsDigit, .strInRe, .strToRe, .reNone,
       .reAll, .reAllChar, .reConcat, .reUnion, .reInter, .reStar, .rePlus, .reOpt, .reComp],
     Array.mk [.reRange, .reDiff]]

public section

def NodeOp.ofNat (n : Nat) : NodeOp :=
  (NodeOp.ofNatRows.getD (n >>> 4) (Array.mk [])).getD (n &&& 15) .symRef

theorem NodeOp.ofNat_ctorIdx (x : NodeOp) : NodeOp.ofNat x.ctorIdx = x := by
  cases x <;> rfl

end

@[expose] public section

instance instDecidableEqNodeOp : DecidableEq NodeOp := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((NodeOp.ofNat_ctorIdx x).symm.trans
      ((congrArg NodeOp.ofNat h).trans (NodeOp.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg NodeOp.ctorIdx heq)

instance instBEqNodeOp : BEq NodeOp := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedNodeOp : Inhabited NodeOp := ⟨.symRef⟩

/-- Wire `u16` code for `NodeOp`. Append-only; never renumber existing entries. -/
def NodeOp.toUInt16 (op : NodeOp) : UInt16 :=
  NodeOp.casesOn op
    -- 0x0000..0x001F: Core
    0x0000 0x0001 0x0002 0x0003 0x0004 0x0005 0x0006 0x0007 0x0008 0x0009
    0x000A 0x000B 0x000C 0x000D 0x000E 0x000F
    -- 0x0020..0x003F: Int & Real
    0x0020 0x0021 0x0022 0x0023 0x0024 0x0025 0x0026 0x0027 0x0028 0x0029
    0x002A 0x002B 0x002C 0x002D 0x002E 0x002F 0x0030 0x0031 0x0032 0x0033
    0x0034 0x0035 0x0036 0x0037 0x0038 0x0039 0x003A 0x003B 0x003C 0x003D
    0x003E
    -- 0x0040..0x007F: BitVec
    0x0040 0x0041 0x0042 0x0043 0x0044 0x0045 0x0046 0x0047 0x0048 0x0049
    0x004A 0x004B 0x004C 0x004D 0x004E 0x004F 0x0050 0x0051 0x0052 0x0053
    0x0054 0x0055 0x0056 0x0057 0x0058 0x0059 0x005A 0x005B 0x005C 0x005D
    0x005E 0x005F 0x0060 0x0061 0x0062 0x0063 0x0064 0x0065 0x0066 0x0067
    0x0068 0x0069 0x006A 0x006B 0x006C 0x006D 0x006E
    -- 0x0080..0x008F: Arrays
    0x0080 0x0081 0x0082
    -- 0x0090..0x009F: Skolems / Choice
    0x0090 0x0091 0x0092 0x0093 0x0094 0x0095
    -- 0x00A0..0x00AF: Binders & Datatypes
    0x00A0 0x00A1 0x00A2 0x00A3 0x00A4
    -- 0x00B0..0x00DF: Strings, Sequences & RegLan
    0x00B0 0x00B1 0x00B2 0x00B3 0x00B4 0x00B5 0x00B6 0x00B7 0x00B8 0x00B9
    0x00BA 0x00BB 0x00BC 0x00BD 0x00BE 0x00BF 0x00C0 0x00C1 0x00C2 0x00C3
    0x00C4 0x00C5 0x00C6 0x00C7 0x00C8 0x00C9 0x00CA 0x00CB 0x00CC 0x00CD
    0x00CE 0x00CF 0x00D0 0x00D1 0x00D2 0x00D3 0x00D4 0x00D5

def NodeOp.ofUInt16Rows : Array (Array (Option NodeOp)) :=
  Array.mk
    [Array.mk [some .symRef, some .symApp, some .boolTrue, some .boolFalse, some .intPos,
       some .intNeg, some .bvLit, some .strLit, some .not, some .and, some .or, some .xor,
       some .implies, some .eq, some .distinct, some .ite],
     Array.mk [],
     Array.mk [some .intNegOp, some .intAbs, some .intAdd, some .intSub, some .intMul,
       some .intDiv, some .intMod, some .intDivTotal, some .intModTotal, some .intLe,
       some .intLt, some .intGe, some .intGt, some .intPow2, some .intLog2, some .intIsPow2],
     Array.mk [some .toReal, some .toInt, some .isInt, some .realNegOp, some .realAbs,
       some .realAdd, some .realSub, some .realMul, some .realDiv, some .realDivTotal,
       some .realLe, some .realLt, some .realGe, some .realGt, some .realLit],
     Array.mk [some .bvnot, some .bvneg, some .bvnego, some .bvand, some .bvor, some .bvxor,
       some .bvnand, some .bvnor, some .bvxnor, some .bvadd, some .bvsub, some .bvmul,
       some .bvudiv, some .bvurem, some .bvsdiv, some .bvsrem],
     Array.mk [some .bvsmod, some .bvshl, some .bvlshr, some .bvashr, some .bvcomp,
       some .bvconcat, some .bvextract, some .bvZeroExtend, some .bvSignExtend, some .bvRepeat,
       some .bvRotateLeft, some .bvRotateRight, some .bvult, some .bvule, some .bvugt,
       some .bvuge],
     Array.mk [some .bvslt, some .bvsle, some .bvsgt, some .bvsge, some .bvuaddo, some .bvsaddo,
       some .bvumulo, some .bvsmulo, some .bvusubo, some .bvssubo, some .bvsdivo, some .intToBv,
       some .ubvToInt, some .sbvToInt, some .bvSize],
     Array.mk [],
     Array.mk [some .arraySelect, some .arrayStore, some .arrayConst],
     Array.mk [some .purify, some .intDivByZero, some .modByZero, some .realDivByZero,
       some .arrayDeqDiff, some .quantSkolemize],
     Array.mk [some .forallOp, some .existsOp, some .lambdaOp, some .dtTester, some .dtUpdater],
     Array.mk [some .seqEmpty, some .seqUnit, some .seqConcat, some .seqLen, some .seqExtract,
       some .seqIndexOf, some .seqAt, some .seqNth, some .seqContains, some .seqPrefixOf,
       some .seqSuffixOf, some .seqReplace, some .seqReplaceAll, some .seqUpdate, some .seqRev,
       some .strLt],
     Array.mk [some .strLe, some .strToCode, some .strFromCode, some .strToInt, some .strFromInt,
       some .strToUpper, some .strToLower, some .strIsDigit, some .strInRe, some .strToRe,
       some .reNone, some .reAll, some .reAllChar, some .reConcat, some .reUnion, some .reInter],
     Array.mk [some .reStar, some .rePlus, some .reOpt, some .reComp, some .reRange,
       some .reDiff]]

/-- Decode a wire `u16` code into `NodeOp`, failing closed on unassigned codes. -/
def NodeOp.ofUInt16? (u : UInt16) : Option NodeOp :=
  (NodeOp.ofUInt16Rows.getD (u.toNat >>> 4) (Array.mk [])).getD (u.toNat &&& 15) none

end

public section

/-- Exhaustive list of all `NodeOp` constructors. -/
def NodeOp.all : List NodeOp :=
  (List.range 146).map NodeOp.ofNat

private def nodeOpNamesCsv : String :=
  "symRef,symApp,boolTrue,boolFalse,intPos,intNeg,bvLit,strLit,not,and,or,xor,implies," ++
  "eq,distinct,ite,intNegOp,intAbs,intAdd,intSub,intMul,intDiv,intMod,intDivTotal," ++
  "intModTotal,intLe,intLt,intGe,intGt,intPow2,intLog2,intIsPow2,toReal,toInt,isInt," ++
  "realNegOp,realAbs,realAdd,realSub,realMul,realDiv,realDivTotal,realLe,realLt,realGe," ++
  "realGt,realLit,bvnot,bvneg,bvnego,bvand,bvor,bvxor,bvnand,bvnor,bvxnor,bvadd,bvsub," ++
  "bvmul,bvudiv,bvurem,bvsdiv,bvsrem,bvsmod,bvshl,bvlshr,bvashr,bvcomp,bvconcat," ++
  "bvextract,bvZeroExtend,bvSignExtend,bvRepeat,bvRotateLeft,bvRotateRight,bvult,bvule," ++
  "bvugt,bvuge,bvslt,bvsle,bvsgt,bvsge,bvuaddo,bvsaddo,bvumulo,bvsmulo,bvusubo,bvssubo," ++
  "bvsdivo,intToBv,ubvToInt,sbvToInt,bvSize,arraySelect,arrayStore,arrayConst,purify," ++
  "intDivByZero,modByZero,realDivByZero,arrayDeqDiff,quantSkolemize,forallOp,existsOp," ++
  "lambdaOp,dtTester,dtUpdater,seqEmpty,seqUnit,seqConcat,seqLen,seqExtract,seqIndexOf," ++
  "seqAt,seqNth,seqContains,seqPrefixOf,seqSuffixOf,seqReplace,seqReplaceAll,seqUpdate," ++
  "seqRev,strLt,strLe,strToCode,strFromCode,strToInt,strFromInt,strToUpper,strToLower," ++
  "strIsDigit,strInRe,strToRe,reNone,reAll,reAllChar,reConcat,reUnion,reInter,reStar," ++
  "rePlus,reOpt,reComp,reRange,reDiff"

private def nodeOpNamesArr : Array String :=
  (nodeOpNamesCsv.splitOn ",").toArray

/-- Compact `ctorIdx`-indexed `Repr` for `NodeOp` (identical output to `deriving Repr`,
without exporting a 146-arm pattern-match IR closure). -/
def NodeOp.reprPrec (op : NodeOp) (_ : Nat) : Std.Format :=
  Std.Format.text ("LeanQbe.T.Examples.Cpc.Wire.NodeOp." ++ nodeOpNamesArr.getD op.ctorIdx "")

instance : Repr NodeOp := ⟨NodeOp.reprPrec⟩

end

@[expose] public section

/-! ## 2. Proof Step Opcodes (`StepOp`, `u16`) -/

/-- Proof step opcode (`StepHeader.opc`, `u16`). Append-only; `0x0000` is invalid and there is
intentionally NO `trust` opcode. -/
inductive StepOp where
  -- 0x0001..0x000F: Control & LEP (Phase 0.7 / 1.2)
  | assume
  | lemma
  | push
  | pop
  -- 0x0010..0x001F: Equality & Core (Phase 1.3)
  | refl
  | symm
  | trans
  | cong
  | naryCong
  | eqResolve
  | trueIntro
  | trueElim
  | falseIntro
  | falseElim
  | eqRefl
  -- 0x0020..0x005F: Bool, Eliminations & 22 CNF Rules (Phase 1.4)
  | andIntro
  | andElim
  | impliesElim
  | modusPonens
  | contra
  | split
  | notNotElim
  | notAnd
  | notOrElim
  | notImpliesElim1
  | notImpliesElim2
  | equivElim1
  | equivElim2
  | notEquivElim1
  | notEquivElim2
  | xorElim1
  | xorElim2
  | notXorElim1
  | notXorElim2
  | iteElim1
  | iteElim2
  | notIteElim1
  | notIteElim2
  | processScope
  | iteEq
  | boolDoubleNotElim
  | boolImplFalse1
  | boolImplTrue2
  | iteElseFalse
  | cnfAndPos
  | cnfAndNeg
  | cnfOrPos
  | cnfOrNeg
  | cnfImpliesPos
  | cnfImpliesNeg1
  | cnfImpliesNeg2
  | cnfEquivPos1
  | cnfEquivPos2
  | cnfEquivNeg1
  | cnfEquivNeg2
  | cnfXorPos1
  | cnfXorPos2
  | cnfXorNeg1
  | cnfXorNeg2
  | cnfItePos1
  | cnfItePos2
  | cnfItePos3
  | cnfIteNeg1
  | cnfIteNeg2
  | cnfIteNeg3
  -- 0x0060..0x006F: Clauses & Resolution (Phase 1.5)
  | resolution
  | chainResolution
  | chainMResolution
  | factoring
  | reordering
  -- 0x0070..0x007F: Constant Folding, Distinct & Absorb (Phase 1.6)
  | eval1
  | distinctValues
  | distinctCardConflict
  | absorb
  -- 0x0080..0x008F: RARE VM & Linked Engine Bridges (`SUB_*`, Phases 1, 2, 4)
  | rare
  | subAc
  | subCc
  | subLrat
  | subLfk
  | subBvp
  | subCrp
  | subLia
  | subArt
  -- 0x0090..0x009F: Arithmetic Structural Rules (Phase 2.8 / 3.8)
  | arithSumUb
  | arithMultPos
  | arithMultNeg
  | intTightUb
  | intTightLb
  | arithTrichotomy
  | arithMultSign
  | arithMultTangent
  | arithMultAbsComparison
  | arithIntEqConflict
  -- 0x00A0..0x00AF: BitVec Structural Rules (Phase 2.9 / 3.8)
  | bvRepeatElim
  | bvBitwiseSlicing
  | bvUmuloElim
  | bvSmuloElim
  | bvConcatMergeConst
  | ubvToIntElim
  | intToBvElim
  | ufInt2BvBv2Nat
  | ufBv2NatGeqElim
  | ufSbvToIntElim
  | bvMultSltMult1
  | bvMultSltMult2
  | bvExtractMultLeadingBit
  -- 0x00B0..0x00BF: Arrays (Phase 3.1)
  | arraysReadOverWrite
  | arraysReadOverWriteContra
  | arraysReadOverWrite1
  | arraysExt
  -- 0x00C0..0x00CF: Quantifiers & Binders (Phase 3.3-3.4)
  | instantiate
  | skolemize
  | skolemIntro
  | alphaEquiv
  | betaReduce
  | existsElim
  | gen
  | quantVarReordering
  | quantUnusedVars
  | quantMergePrenex
  | quantMiniscopeAnd
  | quantMiniscopeOr
  | quantMiniscopeIte
  | quantVarElimEq
  | quantDtSplit
  -- 0x00D0..0x00DF: Datatypes (Phase 3.5)
  | dtSplit
  | dtInjective
  | dtClash
  | dtCollapseSelector
  | dtCollapseTester
  | dtCollapseUpdater
  | dtCycle
  | dtTesterSplit
  | dtConsEq
  | dtUpdaterElim
  -- 0x00E0..0x00EF: Strings & Regex Structural Rules (Phase 3.7)
  | stringLengthPos
  | stringLengthNonEmpty
  | stringCodeInj
  | stringSeqUnitInj
  | stringDecompose
  | stringExt
  | stringConcatEq
  | stringReduction
  | reUnfoldPos
  | reUnfoldNeg

protected def StepOp.ctorIdx (x : StepOp) : Nat :=
  StepOp.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5)
    (nat_lit 6) (nat_lit 7) (nat_lit 8) (nat_lit 9) (nat_lit 10) (nat_lit 11) (nat_lit 12)
    (nat_lit 13) (nat_lit 14) (nat_lit 15) (nat_lit 16) (nat_lit 17) (nat_lit 18) (nat_lit 19)
    (nat_lit 20) (nat_lit 21) (nat_lit 22) (nat_lit 23) (nat_lit 24) (nat_lit 25) (nat_lit 26)
    (nat_lit 27) (nat_lit 28) (nat_lit 29) (nat_lit 30) (nat_lit 31) (nat_lit 32) (nat_lit 33)
    (nat_lit 34) (nat_lit 35) (nat_lit 36) (nat_lit 37) (nat_lit 38) (nat_lit 39) (nat_lit 40)
    (nat_lit 41) (nat_lit 42) (nat_lit 43) (nat_lit 44) (nat_lit 45) (nat_lit 46) (nat_lit 47)
    (nat_lit 48) (nat_lit 49) (nat_lit 50) (nat_lit 51) (nat_lit 52) (nat_lit 53) (nat_lit 54)
    (nat_lit 55) (nat_lit 56) (nat_lit 57) (nat_lit 58) (nat_lit 59) (nat_lit 60) (nat_lit 61)
    (nat_lit 62) (nat_lit 63) (nat_lit 64) (nat_lit 65) (nat_lit 66) (nat_lit 67) (nat_lit 68)
    (nat_lit 69) (nat_lit 70) (nat_lit 71) (nat_lit 72) (nat_lit 73) (nat_lit 74) (nat_lit 75)
    (nat_lit 76) (nat_lit 77) (nat_lit 78) (nat_lit 79) (nat_lit 80) (nat_lit 81) (nat_lit 82)
    (nat_lit 83) (nat_lit 84) (nat_lit 85) (nat_lit 86) (nat_lit 87) (nat_lit 88) (nat_lit 89)
    (nat_lit 90) (nat_lit 91) (nat_lit 92) (nat_lit 93) (nat_lit 94) (nat_lit 95) (nat_lit 96)
    (nat_lit 97) (nat_lit 98) (nat_lit 99) (nat_lit 100) (nat_lit 101) (nat_lit 102)
    (nat_lit 103) (nat_lit 104) (nat_lit 105) (nat_lit 106) (nat_lit 107) (nat_lit 108)
    (nat_lit 109) (nat_lit 110) (nat_lit 111) (nat_lit 112) (nat_lit 113) (nat_lit 114)
    (nat_lit 115) (nat_lit 116) (nat_lit 117) (nat_lit 118) (nat_lit 119) (nat_lit 120)
    (nat_lit 121) (nat_lit 122) (nat_lit 123) (nat_lit 124) (nat_lit 125) (nat_lit 126)
    (nat_lit 127) (nat_lit 128) (nat_lit 129) (nat_lit 130) (nat_lit 131) (nat_lit 132)
    (nat_lit 133) (nat_lit 134) (nat_lit 135) (nat_lit 136) (nat_lit 137) (nat_lit 138)
    (nat_lit 139) (nat_lit 140) (nat_lit 141) (nat_lit 142) (nat_lit 143) (nat_lit 144)

end

private def StepOp.ofNatRows : Array (Array StepOp) :=
  Array.mk
    [Array.mk [.assume, .lemma, .push, .pop, .refl, .symm, .trans, .cong, .naryCong,
       .eqResolve, .trueIntro, .trueElim, .falseIntro, .falseElim, .eqRefl, .andIntro],
     Array.mk [.andElim, .impliesElim, .modusPonens, .contra, .split, .notNotElim, .notAnd,
       .notOrElim, .notImpliesElim1, .notImpliesElim2, .equivElim1, .equivElim2,
       .notEquivElim1, .notEquivElim2, .xorElim1, .xorElim2],
     Array.mk [.notXorElim1, .notXorElim2, .iteElim1, .iteElim2, .notIteElim1, .notIteElim2,
       .processScope, .iteEq, .boolDoubleNotElim, .boolImplFalse1, .boolImplTrue2,
       .iteElseFalse, .cnfAndPos, .cnfAndNeg, .cnfOrPos, .cnfOrNeg],
     Array.mk [.cnfImpliesPos, .cnfImpliesNeg1, .cnfImpliesNeg2, .cnfEquivPos1, .cnfEquivPos2,
       .cnfEquivNeg1, .cnfEquivNeg2, .cnfXorPos1, .cnfXorPos2, .cnfXorNeg1, .cnfXorNeg2,
       .cnfItePos1, .cnfItePos2, .cnfItePos3, .cnfIteNeg1, .cnfIteNeg2],
     Array.mk [.cnfIteNeg3, .resolution, .chainResolution, .chainMResolution, .factoring,
       .reordering, .eval1, .distinctValues, .distinctCardConflict, .absorb, .rare, .subAc,
       .subCc, .subLrat, .subLfk, .subBvp],
     Array.mk [.subCrp, .subLia, .subArt, .arithSumUb, .arithMultPos, .arithMultNeg,
       .intTightUb, .intTightLb, .arithTrichotomy, .arithMultSign, .arithMultTangent,
       .arithMultAbsComparison, .arithIntEqConflict, .bvRepeatElim, .bvBitwiseSlicing,
       .bvUmuloElim],
     Array.mk [.bvSmuloElim, .bvConcatMergeConst, .ubvToIntElim, .intToBvElim, .ufInt2BvBv2Nat,
       .ufBv2NatGeqElim, .ufSbvToIntElim, .bvMultSltMult1, .bvMultSltMult2,
       .bvExtractMultLeadingBit, .arraysReadOverWrite, .arraysReadOverWriteContra,
       .arraysReadOverWrite1, .arraysExt, .instantiate, .skolemize],
     Array.mk [.skolemIntro, .alphaEquiv, .betaReduce, .existsElim, .gen, .quantVarReordering,
       .quantUnusedVars, .quantMergePrenex, .quantMiniscopeAnd, .quantMiniscopeOr,
       .quantMiniscopeIte, .quantVarElimEq, .quantDtSplit, .dtSplit, .dtInjective, .dtClash],
     Array.mk [.dtCollapseSelector, .dtCollapseTester, .dtCollapseUpdater, .dtCycle,
       .dtTesterSplit, .dtConsEq, .dtUpdaterElim, .stringLengthPos, .stringLengthNonEmpty,
       .stringCodeInj, .stringSeqUnitInj, .stringDecompose, .stringExt, .stringConcatEq,
       .stringReduction, .reUnfoldPos],
     Array.mk [.reUnfoldNeg]]

public section

def StepOp.ofNat (n : Nat) : StepOp :=
  (StepOp.ofNatRows.getD (n >>> 4) (Array.mk [])).getD (n &&& 15) .assume

theorem StepOp.ofNat_ctorIdx (x : StepOp) : StepOp.ofNat x.ctorIdx = x := by
  cases x <;> rfl

end

@[expose] public section

instance instDecidableEqStepOp : DecidableEq StepOp := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((StepOp.ofNat_ctorIdx x).symm.trans
      ((congrArg StepOp.ofNat h).trans (StepOp.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg StepOp.ctorIdx heq)

instance instBEqStepOp : BEq StepOp := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedStepOp : Inhabited StepOp := ⟨.assume⟩

/-- Wire `u16` opcode for `StepOp`. Append-only; never renumber existing entries. -/
def StepOp.toUInt16 (op : StepOp) : UInt16 :=
  StepOp.casesOn op
    -- Control & LEP
    0x0001 0x0002 0x0003 0x0004
    -- Equality & Core
    0x0010 0x0011 0x0012 0x0013 0x0014 0x0015 0x0016 0x0017 0x0018 0x0019
    0x001A
    -- Bool, Eliminations & CNF
    0x0020 0x0021 0x0022 0x0023 0x0024 0x0025 0x0026 0x0027 0x0028 0x0029
    0x002A 0x002B 0x002C 0x002D 0x002E 0x002F 0x0030 0x0031 0x0032 0x0033
    0x0034 0x0035 0x0036 0x0037 0x0038 0x0039 0x003A 0x003B 0x003C 0x0040
    0x0041 0x0042 0x0043 0x0044 0x0045 0x0046 0x0047 0x0048 0x0049 0x004A
    0x004B 0x004C 0x004D 0x004E 0x004F 0x0050 0x0051 0x0052 0x0053 0x0054
    -- Clauses & Resolution
    0x0060 0x0061 0x0062 0x0063 0x0064
    -- Constant Folding & Distinct
    0x0070 0x0071 0x0072 0x0073
    -- RARE VM & Engine Bridges
    0x0080 0x0081 0x0082 0x0083 0x0084 0x0085 0x0086 0x0087 0x0088
    -- Arithmetic Structural
    0x0090 0x0091 0x0092 0x0093 0x0094 0x0095 0x0096 0x0097 0x0098 0x0099
    -- BitVec Structural
    0x00A0 0x00A1 0x00A2 0x00A3 0x00A4 0x00A5 0x00A6 0x00A7 0x00A8 0x00A9
    0x00AA 0x00AB 0x00AC
    -- Arrays
    0x00B0 0x00B1 0x00B2 0x00B3
    -- Quantifiers & Binders
    0x00C0 0x00C1 0x00C2 0x00C3 0x00C4 0x00C5 0x00C6 0x00C7 0x00C8 0x00C9
    0x00CA 0x00CB 0x00CC 0x00CD 0x00CE
    -- Datatypes
    0x00D0 0x00D1 0x00D2 0x00D3 0x00D4 0x00D5 0x00D6 0x00D7 0x00D8 0x00D9
    -- Strings & Regex
    0x00E0 0x00E1 0x00E2 0x00E3 0x00E4 0x00E5 0x00E6 0x00E7 0x00E8 0x00E9

def StepOp.ofUInt16Rows : Array (Array (Option StepOp)) :=
  Array.mk
    [Array.mk [none, some .assume, some .lemma, some .push, some .pop],
     Array.mk [some .refl, some .symm, some .trans, some .cong, some .naryCong, some .eqResolve,
       some .trueIntro, some .trueElim, some .falseIntro, some .falseElim, some .eqRefl],
     Array.mk [some .andIntro, some .andElim, some .impliesElim, some .modusPonens, some .contra,
       some .split, some .notNotElim, some .notAnd, some .notOrElim, some .notImpliesElim1,
       some .notImpliesElim2, some .equivElim1, some .equivElim2, some .notEquivElim1,
       some .notEquivElim2, some .xorElim1],
     Array.mk [some .xorElim2, some .notXorElim1, some .notXorElim2, some .iteElim1,
       some .iteElim2, some .notIteElim1, some .notIteElim2, some .processScope, some .iteEq,
       some .boolDoubleNotElim, some .boolImplFalse1, some .boolImplTrue2, some .iteElseFalse],
     Array.mk [some .cnfAndPos, some .cnfAndNeg, some .cnfOrPos, some .cnfOrNeg,
       some .cnfImpliesPos, some .cnfImpliesNeg1, some .cnfImpliesNeg2, some .cnfEquivPos1,
       some .cnfEquivPos2, some .cnfEquivNeg1, some .cnfEquivNeg2, some .cnfXorPos1,
       some .cnfXorPos2, some .cnfXorNeg1, some .cnfXorNeg2, some .cnfItePos1],
     Array.mk [some .cnfItePos2, some .cnfItePos3, some .cnfIteNeg1, some .cnfIteNeg2,
       some .cnfIteNeg3],
     Array.mk [some .resolution, some .chainResolution, some .chainMResolution, some .factoring,
       some .reordering],
     Array.mk [some .eval1, some .distinctValues, some .distinctCardConflict, some .absorb],
     Array.mk [some .rare, some .subAc, some .subCc, some .subLrat, some .subLfk, some .subBvp,
       some .subCrp, some .subLia, some .subArt],
     Array.mk [some .arithSumUb, some .arithMultPos, some .arithMultNeg, some .intTightUb,
       some .intTightLb, some .arithTrichotomy, some .arithMultSign, some .arithMultTangent,
       some .arithMultAbsComparison, some .arithIntEqConflict],
     Array.mk [some .bvRepeatElim, some .bvBitwiseSlicing, some .bvUmuloElim, some .bvSmuloElim,
       some .bvConcatMergeConst, some .ubvToIntElim, some .intToBvElim, some .ufInt2BvBv2Nat,
       some .ufBv2NatGeqElim, some .ufSbvToIntElim, some .bvMultSltMult1, some .bvMultSltMult2,
       some .bvExtractMultLeadingBit],
     Array.mk [some .arraysReadOverWrite, some .arraysReadOverWriteContra,
       some .arraysReadOverWrite1, some .arraysExt],
     Array.mk [some .instantiate, some .skolemize, some .skolemIntro, some .alphaEquiv,
       some .betaReduce, some .existsElim, some .gen, some .quantVarReordering,
       some .quantUnusedVars, some .quantMergePrenex, some .quantMiniscopeAnd,
       some .quantMiniscopeOr, some .quantMiniscopeIte, some .quantVarElimEq, some .quantDtSplit],
     Array.mk [some .dtSplit, some .dtInjective, some .dtClash, some .dtCollapseSelector,
       some .dtCollapseTester, some .dtCollapseUpdater, some .dtCycle, some .dtTesterSplit,
       some .dtConsEq, some .dtUpdaterElim],
     Array.mk [some .stringLengthPos, some .stringLengthNonEmpty, some .stringCodeInj,
       some .stringSeqUnitInj, some .stringDecompose, some .stringExt, some .stringConcatEq,
       some .stringReduction, some .reUnfoldPos, some .reUnfoldNeg]]

/-- Decode a wire `u16` opcode into `StepOp`, failing closed on `0x0000` and unassigned codes. -/
def StepOp.ofUInt16? (u : UInt16) : Option StepOp :=
  (StepOp.ofUInt16Rows.getD (u.toNat >>> 4) (Array.mk [])).getD (u.toNat &&& 15) none

end

public section

/-- Exhaustive list of all `StepOp` constructors. -/
def StepOp.all : List StepOp :=
  (List.range 145).map StepOp.ofNat

end

@[expose] public section

/-! ## 3. RARE Pattern-Checker VM ISA (`RareOp`, Ruling 4) -/

/-- The 17 `cpc_rare_vm` opcodes (`0x00..0x10`, Ruling 4). -/
inductive RareOp where
  | endOp -- `0x00`: `END` (accept if cursor stack empty)
  | concl -- `0x01`: `CONCL` (cursor := conclusion node)
  | prem  -- `0x02`: `PREM k` (cursor := `k`-th premise formula)
  | var   -- `0x03`: `VAR r` (bind-or-compare term register)
  | app   -- `0x04`: `APP op n` (fixed arity descent)
  | appv  -- `0x05`: `APPV op m se` (variadic partition + optional singleton elim)
  | list  -- `0x06`: `LIST l` (consume `hint[l]` children inside `APPV`)
  | const -- `0x07`: `CONST c` (nullary constant)
  | num   -- `0x08`: `NUM r` (numeral literal bind-or-compare)
  | numx  -- `0x09`: `NUMX e` (numeral literal matching numeric expression `e`)
  | bvlit -- `0x0A`: `BVLIT rv rw` (bit-vector literal + width bind-or-compare)
  | bvx   -- `0x0B`: `BVX k e1 e2` (computed BV literal at width `e2`)
  | sort  -- `0x0C`: `SORT r k rw` (sort guard on term register)
  | numv  -- `0x0D`: `NUMV rn r` (numeric reg := value of literal `r`, `< 2^64`)
  | width -- `0x0E`: `WIDTH rn r` (numeric reg := bit-width of term `r`)
  | gnum  -- `0x0F`: `GNUM rel e1 e2` (numeric guard)
  | glit  -- `0x10`: `GLIT p r e` (wide-literal limb predicate)

protected def RareOp.ctorIdx (x : RareOp) : Nat :=
  RareOp.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5)
    (nat_lit 6) (nat_lit 7) (nat_lit 8) (nat_lit 9) (nat_lit 10) (nat_lit 11) (nat_lit 12)
    (nat_lit 13) (nat_lit 14) (nat_lit 15) (nat_lit 16)

def RareOp.ofNatArr : Array RareOp :=
  Array.mk [.endOp, .concl, .prem, .var, .app, .appv, .list, .const, .num, .numx, .bvlit, .bvx,
    .sort, .numv, .width, .gnum, .glit]

def RareOp.ofNat (n : Nat) : RareOp :=
  RareOp.ofNatArr.getD n .endOp

theorem RareOp.ofNat_ctorIdx (x : RareOp) : RareOp.ofNat x.ctorIdx = x := by
  cases x <;> rfl

instance instDecidableEqRareOp : DecidableEq RareOp := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((RareOp.ofNat_ctorIdx x).symm.trans
      ((congrArg RareOp.ofNat h).trans (RareOp.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg RareOp.ctorIdx heq)

instance instBEqRareOp : BEq RareOp := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedRareOp : Inhabited RareOp := ⟨.endOp⟩

/-- Wire `u8` opcode for `RareOp`. -/
def RareOp.toUInt8 (op : RareOp) : UInt8 := UInt8.ofNat op.ctorIdx

/-- Decode a wire `u8` opcode into `RareOp`. -/
def RareOp.ofUInt8? (u : UInt8) : Option RareOp :=
  if u.toNat < 17 then some (RareOp.ofNat u.toNat) else none

end

public section

/-- Exhaustive list of all 17 `RareOp` constructors. -/
def RareOp.all : List RareOp :=
  (List.range 17).map RareOp.ofNat

end

@[expose] public section

/-- RARE RPN numeric expression sub-opcodes (Ruling 4). -/
inductive RareExprOp where
  | pushr | pushi | add | sub | mul | pow2 | div | mod

protected def RareExprOp.ctorIdx (x : RareExprOp) : Nat :=
  RareExprOp.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5)
    (nat_lit 6) (nat_lit 7)

def RareExprOp.ofNatArr : Array RareExprOp :=
  Array.mk [.pushr, .pushi, .add, .sub, .mul, .pow2, .div, .mod]

def RareExprOp.ofNat (n : Nat) : RareExprOp :=
  RareExprOp.ofNatArr.getD n .pushr

theorem RareExprOp.ofNat_ctorIdx (x : RareExprOp) : RareExprOp.ofNat x.ctorIdx = x := by
  cases x <;> rfl

instance instDecidableEqRareExprOp : DecidableEq RareExprOp := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((RareExprOp.ofNat_ctorIdx x).symm.trans
      ((congrArg RareExprOp.ofNat h).trans (RareExprOp.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg RareExprOp.ctorIdx heq)

instance instBEqRareExprOp : BEq RareExprOp := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedRareExprOp : Inhabited RareExprOp := ⟨.pushr⟩

def RareExprOp.toUInt8 (op : RareExprOp) : UInt8 := UInt8.ofNat op.ctorIdx

def RareExprOp.ofUInt8? (u : UInt8) : Option RareExprOp :=
  if u.toNat < 8 then some (RareExprOp.ofNat u.toNat) else none

/-- RARE numeric guard relation codes (`GNUM`, Ruling 4). -/
inductive RareRel where
  | eq | ne | lt | le

protected def RareRel.ctorIdx (x : RareRel) : Nat :=
  RareRel.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3)

def RareRel.ofNatArr : Array RareRel :=
  Array.mk [.eq, .ne, .lt, .le]

def RareRel.ofNat (n : Nat) : RareRel :=
  RareRel.ofNatArr.getD n .eq

theorem RareRel.ofNat_ctorIdx (x : RareRel) : RareRel.ofNat x.ctorIdx = x := by
  cases x <;> rfl

instance instDecidableEqRareRel : DecidableEq RareRel := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((RareRel.ofNat_ctorIdx x).symm.trans
      ((congrArg RareRel.ofNat h).trans (RareRel.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg RareRel.ctorIdx heq)

instance instBEqRareRel : BEq RareRel := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedRareRel : Inhabited RareRel := ⟨.eq⟩

def RareRel.toUInt8 (op : RareRel) : UInt8 := UInt8.ofNat op.ctorIdx

def RareRel.ofUInt8? (u : UInt8) : Option RareRel :=
  if u.toNat < 4 then some (RareRel.ofNat u.toNat) else none

/-- RARE wide-literal predicate codes (`GLIT`, Ruling 4). -/
inductive RareLitPred where
  | zero | one | ones | pow2 | pos | neg | odd | eqNum

protected def RareLitPred.ctorIdx (x : RareLitPred) : Nat :=
  RareLitPred.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5)
    (nat_lit 6) (nat_lit 7)

def RareLitPred.ofNatArr : Array RareLitPred :=
  Array.mk [.zero, .one, .ones, .pow2, .pos, .neg, .odd, .eqNum]

def RareLitPred.ofNat (n : Nat) : RareLitPred :=
  RareLitPred.ofNatArr.getD n .zero

theorem RareLitPred.ofNat_ctorIdx (x : RareLitPred) : RareLitPred.ofNat x.ctorIdx = x := by
  cases x <;> rfl

instance instDecidableEqRareLitPred : DecidableEq RareLitPred := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((RareLitPred.ofNat_ctorIdx x).symm.trans
      ((congrArg RareLitPred.ofNat h).trans (RareLitPred.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg RareLitPred.ctorIdx heq)

instance instBEqRareLitPred : BEq RareLitPred := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedRareLitPred : Inhabited RareLitPred := ⟨.zero⟩

def RareLitPred.toUInt8 (op : RareLitPred) : UInt8 := UInt8.ofNat op.ctorIdx

def RareLitPred.ofUInt8? (u : UInt8) : Option RareLitPred :=
  if u.toNat < 8 then some (RareLitPred.ofNat u.toNat) else none

/-- RARE computed bit-vector literal kinds (`BVX`, Ruling 4). -/
inductive RareBvxKind where
  | val | zero | ones | pow2 | negPow2

protected def RareBvxKind.ctorIdx (x : RareBvxKind) : Nat :=
  RareBvxKind.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4)

def RareBvxKind.ofNatArr : Array RareBvxKind :=
  Array.mk [.val, .zero, .ones, .pow2, .negPow2]

def RareBvxKind.ofNat (n : Nat) : RareBvxKind :=
  RareBvxKind.ofNatArr.getD n .val

theorem RareBvxKind.ofNat_ctorIdx (x : RareBvxKind) : RareBvxKind.ofNat x.ctorIdx = x := by
  cases x <;> rfl

instance instDecidableEqRareBvxKind : DecidableEq RareBvxKind := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((RareBvxKind.ofNat_ctorIdx x).symm.trans
      ((congrArg RareBvxKind.ofNat h).trans (RareBvxKind.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg RareBvxKind.ctorIdx heq)

instance instBEqRareBvxKind : BEq RareBvxKind := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedRareBvxKind : Inhabited RareBvxKind := ⟨.val⟩

def RareBvxKind.toUInt8 (op : RareBvxKind) : UInt8 := UInt8.ofNat op.ctorIdx

def RareBvxKind.ofUInt8? (u : UInt8) : Option RareBvxKind :=
  if u.toNat < 5 then some (RareBvxKind.ofNat u.toNat) else none

/-- RARE sort guard kinds (`SORT`, Ruling 4). -/
inductive RareSortGuard where
  | bool | int | real | bv | same | seq

protected def RareSortGuard.ctorIdx (x : RareSortGuard) : Nat :=
  RareSortGuard.casesOn x (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4)
    (nat_lit 5)

def RareSortGuard.ofNatArr : Array RareSortGuard :=
  Array.mk [.bool, .int, .real, .bv, .same, .seq]

def RareSortGuard.ofNat (n : Nat) : RareSortGuard :=
  RareSortGuard.ofNatArr.getD n .bool

theorem RareSortGuard.ofNat_ctorIdx (x : RareSortGuard) : RareSortGuard.ofNat x.ctorIdx = x := by
  cases x <;> rfl

instance instDecidableEqRareSortGuard : DecidableEq RareSortGuard := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue ((RareSortGuard.ofNat_ctorIdx x).symm.trans
      ((congrArg RareSortGuard.ofNat h).trans (RareSortGuard.ofNat_ctorIdx y)))
  else
    isFalse fun heq => h (congrArg RareSortGuard.ctorIdx heq)

instance instBEqRareSortGuard : BEq RareSortGuard := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedRareSortGuard : Inhabited RareSortGuard := ⟨.bool⟩

def RareSortGuard.toUInt8 (op : RareSortGuard) : UInt8 := UInt8.ofNat op.ctorIdx

def RareSortGuard.ofUInt8? (u : UInt8) : Option RareSortGuard :=
  if u.toNat < 6 then some (RareSortGuard.ofNat u.toNat) else none

end

end LeanQbe.T.Examples.Cpc.Wire
