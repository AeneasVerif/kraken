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

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Wire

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
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wire `u16` code for `NodeOp`. Append-only; never renumber existing entries. -/
def NodeOp.toUInt16 : NodeOp → UInt16
  -- 0x0000..0x001F: Core
  | .symRef         => 0x0000
  | .symApp         => 0x0001
  | .boolTrue       => 0x0002
  | .boolFalse      => 0x0003
  | .intPos         => 0x0004
  | .intNeg         => 0x0005
  | .bvLit          => 0x0006
  | .strLit         => 0x0007
  | .not            => 0x0008
  | .and            => 0x0009
  | .or             => 0x000A
  | .xor            => 0x000B
  | .implies        => 0x000C
  | .eq             => 0x000D
  | .distinct       => 0x000E
  | .ite            => 0x000F
  -- 0x0020..0x003F: Int & Real
  | .intNegOp       => 0x0020
  | .intAbs         => 0x0021
  | .intAdd         => 0x0022
  | .intSub         => 0x0023
  | .intMul         => 0x0024
  | .intDiv         => 0x0025
  | .intMod         => 0x0026
  | .intDivTotal    => 0x0027
  | .intModTotal    => 0x0028
  | .intLe          => 0x0029
  | .intLt          => 0x002A
  | .intGe          => 0x002B
  | .intGt          => 0x002C
  | .intPow2        => 0x002D
  | .intLog2        => 0x002E
  | .intIsPow2      => 0x002F
  | .toReal         => 0x0030
  | .toInt          => 0x0031
  | .isInt          => 0x0032
  | .realNegOp      => 0x0033
  | .realAbs        => 0x0034
  | .realAdd        => 0x0035
  | .realSub        => 0x0036
  | .realMul        => 0x0037
  | .realDiv        => 0x0038
  | .realDivTotal   => 0x0039
  | .realLe         => 0x003A
  | .realLt         => 0x003B
  | .realGe         => 0x003C
  | .realGt         => 0x003D
  | .realLit        => 0x003E
  -- 0x0040..0x007F: BitVec
  | .bvnot          => 0x0040
  | .bvneg          => 0x0041
  | .bvnego         => 0x0042
  | .bvand          => 0x0043
  | .bvor           => 0x0044
  | .bvxor          => 0x0045
  | .bvnand         => 0x0046
  | .bvnor          => 0x0047
  | .bvxnor         => 0x0048
  | .bvadd          => 0x0049
  | .bvsub          => 0x004A
  | .bvmul          => 0x004B
  | .bvudiv         => 0x004C
  | .bvurem         => 0x004D
  | .bvsdiv         => 0x004E
  | .bvsrem         => 0x004F
  | .bvsmod         => 0x0050
  | .bvshl          => 0x0051
  | .bvlshr         => 0x0052
  | .bvashr         => 0x0053
  | .bvcomp         => 0x0054
  | .bvconcat       => 0x0055
  | .bvextract      => 0x0056
  | .bvZeroExtend   => 0x0057
  | .bvSignExtend   => 0x0058
  | .bvRepeat       => 0x0059
  | .bvRotateLeft   => 0x005A
  | .bvRotateRight  => 0x005B
  | .bvult          => 0x005C
  | .bvule          => 0x005D
  | .bvugt          => 0x005E
  | .bvuge          => 0x005F
  | .bvslt          => 0x0060
  | .bvsle          => 0x0061
  | .bvsgt          => 0x0062
  | .bvsge          => 0x0063
  | .bvuaddo        => 0x0064
  | .bvsaddo        => 0x0065
  | .bvumulo        => 0x0066
  | .bvsmulo        => 0x0067
  | .bvusubo        => 0x0068
  | .bvssubo        => 0x0069
  | .bvsdivo        => 0x006A
  | .intToBv        => 0x006B
  | .ubvToInt       => 0x006C
  | .sbvToInt       => 0x006D
  | .bvSize         => 0x006E
  -- 0x0080..0x008F: Arrays
  | .arraySelect    => 0x0080
  | .arrayStore     => 0x0081
  | .arrayConst     => 0x0082
  -- 0x0090..0x009F: Skolems / Choice
  | .purify         => 0x0090
  | .intDivByZero   => 0x0091
  | .modByZero      => 0x0092
  | .realDivByZero  => 0x0093
  | .arrayDeqDiff   => 0x0094
  | .quantSkolemize => 0x0095
  -- 0x00A0..0x00AF: Binders & Datatypes
  | .forallOp       => 0x00A0
  | .existsOp       => 0x00A1
  | .lambdaOp       => 0x00A2
  | .dtTester       => 0x00A3
  | .dtUpdater      => 0x00A4
  -- 0x00B0..0x00DF: Strings, Sequences & RegLan
  | .seqEmpty       => 0x00B0
  | .seqUnit        => 0x00B1
  | .seqConcat      => 0x00B2
  | .seqLen         => 0x00B3
  | .seqExtract     => 0x00B4
  | .seqIndexOf     => 0x00B5
  | .seqAt          => 0x00B6
  | .seqNth         => 0x00B7
  | .seqContains    => 0x00B8
  | .seqPrefixOf    => 0x00B9
  | .seqSuffixOf    => 0x00BA
  | .seqReplace     => 0x00BB
  | .seqReplaceAll  => 0x00BC
  | .seqUpdate      => 0x00BD
  | .seqRev         => 0x00BE
  | .strLt          => 0x00BF
  | .strLe          => 0x00C0
  | .strToCode      => 0x00C1
  | .strFromCode    => 0x00C2
  | .strToInt       => 0x00C3
  | .strFromInt     => 0x00C4
  | .strToUpper     => 0x00C5
  | .strToLower     => 0x00C6
  | .strIsDigit     => 0x00C7
  | .strInRe        => 0x00C8
  | .strToRe        => 0x00C9
  | .reNone         => 0x00CA
  | .reAll          => 0x00CB
  | .reAllChar      => 0x00CC
  | .reConcat       => 0x00CD
  | .reUnion        => 0x00CE
  | .reInter        => 0x00CF
  | .reStar         => 0x00D0
  | .rePlus         => 0x00D1
  | .reOpt          => 0x00D2
  | .reComp         => 0x00D3
  | .reRange        => 0x00D4
  | .reDiff         => 0x00D5

/-- Decode a wire `u16` code into `NodeOp`, failing closed on unassigned codes. -/
def NodeOp.ofUInt16? : UInt16 → Option NodeOp
  | 0x0000 => some .symRef
  | 0x0001 => some .symApp
  | 0x0002 => some .boolTrue
  | 0x0003 => some .boolFalse
  | 0x0004 => some .intPos
  | 0x0005 => some .intNeg
  | 0x0006 => some .bvLit
  | 0x0007 => some .strLit
  | 0x0008 => some .not
  | 0x0009 => some .and
  | 0x000A => some .or
  | 0x000B => some .xor
  | 0x000C => some .implies
  | 0x000D => some .eq
  | 0x000E => some .distinct
  | 0x000F => some .ite
  | 0x0020 => some .intNegOp
  | 0x0021 => some .intAbs
  | 0x0022 => some .intAdd
  | 0x0023 => some .intSub
  | 0x0024 => some .intMul
  | 0x0025 => some .intDiv
  | 0x0026 => some .intMod
  | 0x0027 => some .intDivTotal
  | 0x0028 => some .intModTotal
  | 0x0029 => some .intLe
  | 0x002A => some .intLt
  | 0x002B => some .intGe
  | 0x002C => some .intGt
  | 0x002D => some .intPow2
  | 0x002E => some .intLog2
  | 0x002F => some .intIsPow2
  | 0x0030 => some .toReal
  | 0x0031 => some .toInt
  | 0x0032 => some .isInt
  | 0x0033 => some .realNegOp
  | 0x0034 => some .realAbs
  | 0x0035 => some .realAdd
  | 0x0036 => some .realSub
  | 0x0037 => some .realMul
  | 0x0038 => some .realDiv
  | 0x0039 => some .realDivTotal
  | 0x003A => some .realLe
  | 0x003B => some .realLt
  | 0x003C => some .realGe
  | 0x003D => some .realGt
  | 0x003E => some .realLit
  | 0x0040 => some .bvnot
  | 0x0041 => some .bvneg
  | 0x0042 => some .bvnego
  | 0x0043 => some .bvand
  | 0x0044 => some .bvor
  | 0x0045 => some .bvxor
  | 0x0046 => some .bvnand
  | 0x0047 => some .bvnor
  | 0x0048 => some .bvxnor
  | 0x0049 => some .bvadd
  | 0x004A => some .bvsub
  | 0x004B => some .bvmul
  | 0x004C => some .bvudiv
  | 0x004D => some .bvurem
  | 0x004E => some .bvsdiv
  | 0x004F => some .bvsrem
  | 0x0050 => some .bvsmod
  | 0x0051 => some .bvshl
  | 0x0052 => some .bvlshr
  | 0x0053 => some .bvashr
  | 0x0054 => some .bvcomp
  | 0x0055 => some .bvconcat
  | 0x0056 => some .bvextract
  | 0x0057 => some .bvZeroExtend
  | 0x0058 => some .bvSignExtend
  | 0x0059 => some .bvRepeat
  | 0x005A => some .bvRotateLeft
  | 0x005B => some .bvRotateRight
  | 0x005C => some .bvult
  | 0x005D => some .bvule
  | 0x005E => some .bvugt
  | 0x005F => some .bvuge
  | 0x0060 => some .bvslt
  | 0x0061 => some .bvsle
  | 0x0062 => some .bvsgt
  | 0x0063 => some .bvsge
  | 0x0064 => some .bvuaddo
  | 0x0065 => some .bvsaddo
  | 0x0066 => some .bvumulo
  | 0x0067 => some .bvsmulo
  | 0x0068 => some .bvusubo
  | 0x0069 => some .bvssubo
  | 0x006A => some .bvsdivo
  | 0x006B => some .intToBv
  | 0x006C => some .ubvToInt
  | 0x006D => some .sbvToInt
  | 0x006E => some .bvSize
  | 0x0080 => some .arraySelect
  | 0x0081 => some .arrayStore
  | 0x0082 => some .arrayConst
  | 0x0090 => some .purify
  | 0x0091 => some .intDivByZero
  | 0x0092 => some .modByZero
  | 0x0093 => some .realDivByZero
  | 0x0094 => some .arrayDeqDiff
  | 0x0095 => some .quantSkolemize
  | 0x00A0 => some .forallOp
  | 0x00A1 => some .existsOp
  | 0x00A2 => some .lambdaOp
  | 0x00A3 => some .dtTester
  | 0x00A4 => some .dtUpdater
  | 0x00B0 => some .seqEmpty
  | 0x00B1 => some .seqUnit
  | 0x00B2 => some .seqConcat
  | 0x00B3 => some .seqLen
  | 0x00B4 => some .seqExtract
  | 0x00B5 => some .seqIndexOf
  | 0x00B6 => some .seqAt
  | 0x00B7 => some .seqNth
  | 0x00B8 => some .seqContains
  | 0x00B9 => some .seqPrefixOf
  | 0x00BA => some .seqSuffixOf
  | 0x00BB => some .seqReplace
  | 0x00BC => some .seqReplaceAll
  | 0x00BD => some .seqUpdate
  | 0x00BE => some .seqRev
  | 0x00BF => some .strLt
  | 0x00C0 => some .strLe
  | 0x00C1 => some .strToCode
  | 0x00C2 => some .strFromCode
  | 0x00C3 => some .strToInt
  | 0x00C4 => some .strFromInt
  | 0x00C5 => some .strToUpper
  | 0x00C6 => some .strToLower
  | 0x00C7 => some .strIsDigit
  | 0x00C8 => some .strInRe
  | 0x00C9 => some .strToRe
  | 0x00CA => some .reNone
  | 0x00CB => some .reAll
  | 0x00CC => some .reAllChar
  | 0x00CD => some .reConcat
  | 0x00CE => some .reUnion
  | 0x00CF => some .reInter
  | 0x00D0 => some .reStar
  | 0x00D1 => some .rePlus
  | 0x00D2 => some .reOpt
  | 0x00D3 => some .reComp
  | 0x00D4 => some .reRange
  | 0x00D5 => some .reDiff
  | _      => none

/-- Exhaustive list of all `NodeOp` constructors. -/
def NodeOp.all : List NodeOp :=
  [.symRef, .symApp, .boolTrue, .boolFalse, .intPos, .intNeg, .bvLit, .strLit,
   .not, .and, .or, .xor, .implies, .eq, .distinct, .ite,
   .intNegOp, .intAbs, .intAdd, .intSub, .intMul, .intDiv, .intMod, .intDivTotal, .intModTotal,
   .intLe, .intLt, .intGe, .intGt, .intPow2, .intLog2, .intIsPow2,
   .toReal, .toInt, .isInt, .realNegOp, .realAbs, .realAdd, .realSub, .realMul,
   .realDiv, .realDivTotal, .realLe, .realLt, .realGe, .realGt, .realLit,
   .bvnot, .bvneg, .bvnego, .bvand, .bvor, .bvxor, .bvnand, .bvnor, .bvxnor,
   .bvadd, .bvsub, .bvmul, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod,
   .bvshl, .bvlshr, .bvashr, .bvcomp, .bvconcat, .bvextract,
   .bvZeroExtend, .bvSignExtend, .bvRepeat, .bvRotateLeft, .bvRotateRight,
   .bvult, .bvule, .bvugt, .bvuge, .bvslt, .bvsle, .bvsgt, .bvsge,
   .bvuaddo, .bvsaddo, .bvumulo, .bvsmulo, .bvusubo, .bvssubo, .bvsdivo,
   .intToBv, .ubvToInt, .sbvToInt, .bvSize,
   .arraySelect, .arrayStore, .arrayConst,
   .purify, .intDivByZero, .modByZero, .realDivByZero, .arrayDeqDiff, .quantSkolemize,
   .forallOp, .existsOp, .lambdaOp, .dtTester, .dtUpdater,
   .seqEmpty, .seqUnit, .seqConcat, .seqLen, .seqExtract, .seqIndexOf, .seqAt, .seqNth,
   .seqContains, .seqPrefixOf, .seqSuffixOf, .seqReplace, .seqReplaceAll, .seqUpdate, .seqRev,
   .strLt, .strLe, .strToCode, .strFromCode, .strToInt, .strFromInt,
   .strToUpper, .strToLower, .strIsDigit, .strInRe, .strToRe,
   .reNone, .reAll, .reAllChar, .reConcat, .reUnion, .reInter,
   .reStar, .rePlus, .reOpt, .reComp, .reRange, .reDiff]

theorem NodeOp.ofUInt16?_toUInt16 (op : NodeOp) :
    NodeOp.ofUInt16? op.toUInt16 = some op := by
  cases op <;> rfl

theorem NodeOp.toUInt16_injective {a b : NodeOp}
    (h : a.toUInt16 = b.toUInt16) : a = b := by
  have h' := congrArg NodeOp.ofUInt16? h
  rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h'
  exact Option.some.inj h'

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
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wire `u16` opcode for `StepOp`. Append-only; never renumber existing entries. -/
def StepOp.toUInt16 : StepOp → UInt16
  -- Control & LEP
  | .assume                    => 0x0001
  | .lemma                     => 0x0002
  | .push                      => 0x0003
  | .pop                       => 0x0004
  -- Equality & Core
  | .refl                      => 0x0010
  | .symm                      => 0x0011
  | .trans                     => 0x0012
  | .cong                      => 0x0013
  | .naryCong                  => 0x0014
  | .eqResolve                 => 0x0015
  | .trueIntro                 => 0x0016
  | .trueElim                  => 0x0017
  | .falseIntro                => 0x0018
  | .falseElim                 => 0x0019
  | .eqRefl                    => 0x001A
  -- Bool, Eliminations & CNF
  | .andIntro                  => 0x0020
  | .andElim                   => 0x0021
  | .impliesElim               => 0x0022
  | .modusPonens               => 0x0023
  | .contra                    => 0x0024
  | .split                     => 0x0025
  | .notNotElim                => 0x0026
  | .notAnd                    => 0x0027
  | .notOrElim                 => 0x0028
  | .notImpliesElim1           => 0x0029
  | .notImpliesElim2           => 0x002A
  | .equivElim1                => 0x002B
  | .equivElim2                => 0x002C
  | .notEquivElim1             => 0x002D
  | .notEquivElim2             => 0x002E
  | .xorElim1                  => 0x002F
  | .xorElim2                  => 0x0030
  | .notXorElim1               => 0x0031
  | .notXorElim2               => 0x0032
  | .iteElim1                  => 0x0033
  | .iteElim2                  => 0x0034
  | .notIteElim1               => 0x0035
  | .notIteElim2               => 0x0036
  | .processScope              => 0x0037
  | .iteEq                     => 0x0038
  | .boolDoubleNotElim         => 0x0039
  | .boolImplFalse1            => 0x003A
  | .boolImplTrue2             => 0x003B
  | .iteElseFalse              => 0x003C
  | .cnfAndPos                 => 0x0040
  | .cnfAndNeg                 => 0x0041
  | .cnfOrPos                  => 0x0042
  | .cnfOrNeg                  => 0x0043
  | .cnfImpliesPos             => 0x0044
  | .cnfImpliesNeg1            => 0x0045
  | .cnfImpliesNeg2            => 0x0046
  | .cnfEquivPos1              => 0x0047
  | .cnfEquivPos2              => 0x0048
  | .cnfEquivNeg1              => 0x0049
  | .cnfEquivNeg2              => 0x004A
  | .cnfXorPos1                => 0x004B
  | .cnfXorPos2                => 0x004C
  | .cnfXorNeg1                => 0x004D
  | .cnfXorNeg2                => 0x004E
  | .cnfItePos1                => 0x004F
  | .cnfItePos2                => 0x0050
  | .cnfItePos3                => 0x0051
  | .cnfIteNeg1                => 0x0052
  | .cnfIteNeg2                => 0x0053
  | .cnfIteNeg3                => 0x0054
  -- Clauses & Resolution
  | .resolution                => 0x0060
  | .chainResolution           => 0x0061
  | .chainMResolution          => 0x0062
  | .factoring                 => 0x0063
  | .reordering                => 0x0064
  -- Constant Folding & Distinct
  | .eval1                     => 0x0070
  | .distinctValues            => 0x0071
  | .distinctCardConflict      => 0x0072
  | .absorb                    => 0x0073
  -- RARE VM & Engine Bridges
  | .rare                      => 0x0080
  | .subAc                     => 0x0081
  | .subCc                     => 0x0082
  | .subLrat                   => 0x0083
  | .subLfk                    => 0x0084
  | .subBvp                    => 0x0085
  | .subCrp                    => 0x0086
  | .subLia                    => 0x0087
  | .subArt                    => 0x0088
  -- Arithmetic Structural
  | .arithSumUb                => 0x0090
  | .arithMultPos              => 0x0091
  | .arithMultNeg              => 0x0092
  | .intTightUb                => 0x0093
  | .intTightLb                => 0x0094
  | .arithTrichotomy           => 0x0095
  | .arithMultSign             => 0x0096
  | .arithMultTangent          => 0x0097
  | .arithMultAbsComparison    => 0x0098
  | .arithIntEqConflict        => 0x0099
  -- BitVec Structural
  | .bvRepeatElim              => 0x00A0
  | .bvBitwiseSlicing          => 0x00A1
  | .bvUmuloElim               => 0x00A2
  | .bvSmuloElim               => 0x00A3
  | .bvConcatMergeConst        => 0x00A4
  | .ubvToIntElim              => 0x00A5
  | .intToBvElim               => 0x00A6
  | .ufInt2BvBv2Nat            => 0x00A7
  | .ufBv2NatGeqElim           => 0x00A8
  | .ufSbvToIntElim            => 0x00A9
  | .bvMultSltMult1            => 0x00AA
  | .bvMultSltMult2            => 0x00AB
  | .bvExtractMultLeadingBit   => 0x00AC
  -- Arrays
  | .arraysReadOverWrite       => 0x00B0
  | .arraysReadOverWriteContra => 0x00B1
  | .arraysReadOverWrite1      => 0x00B2
  | .arraysExt                 => 0x00B3
  -- Quantifiers & Binders
  | .instantiate               => 0x00C0
  | .skolemize                 => 0x00C1
  | .skolemIntro               => 0x00C2
  | .alphaEquiv                => 0x00C3
  | .betaReduce                => 0x00C4
  | .existsElim                => 0x00C5
  | .gen                       => 0x00C6
  | .quantVarReordering        => 0x00C7
  | .quantUnusedVars           => 0x00C8
  | .quantMergePrenex          => 0x00C9
  | .quantMiniscopeAnd         => 0x00CA
  | .quantMiniscopeOr          => 0x00CB
  | .quantMiniscopeIte         => 0x00CC
  | .quantVarElimEq            => 0x00CD
  | .quantDtSplit              => 0x00CE
  -- Datatypes
  | .dtSplit                   => 0x00D0
  | .dtInjective               => 0x00D1
  | .dtClash                   => 0x00D2
  | .dtCollapseSelector        => 0x00D3
  | .dtCollapseTester          => 0x00D4
  | .dtCollapseUpdater         => 0x00D5
  | .dtCycle                   => 0x00D6
  | .dtTesterSplit             => 0x00D7
  | .dtConsEq                  => 0x00D8
  | .dtUpdaterElim             => 0x00D9
  -- Strings & Regex
  | .stringLengthPos           => 0x00E0
  | .stringLengthNonEmpty      => 0x00E1
  | .stringCodeInj             => 0x00E2
  | .stringSeqUnitInj          => 0x00E3
  | .stringDecompose           => 0x00E4
  | .stringExt                 => 0x00E5
  | .stringConcatEq            => 0x00E6
  | .stringReduction           => 0x00E7
  | .reUnfoldPos               => 0x00E8
  | .reUnfoldNeg               => 0x00E9

/-- Decode a wire `u16` opcode into `StepOp`, failing closed on `0x0000` and unassigned codes. -/
def StepOp.ofUInt16? : UInt16 → Option StepOp
  | 0x0001 => some .assume
  | 0x0002 => some .lemma
  | 0x0003 => some .push
  | 0x0004 => some .pop
  | 0x0010 => some .refl
  | 0x0011 => some .symm
  | 0x0012 => some .trans
  | 0x0013 => some .cong
  | 0x0014 => some .naryCong
  | 0x0015 => some .eqResolve
  | 0x0016 => some .trueIntro
  | 0x0017 => some .trueElim
  | 0x0018 => some .falseIntro
  | 0x0019 => some .falseElim
  | 0x001A => some .eqRefl
  | 0x0020 => some .andIntro
  | 0x0021 => some .andElim
  | 0x0022 => some .impliesElim
  | 0x0023 => some .modusPonens
  | 0x0024 => some .contra
  | 0x0025 => some .split
  | 0x0026 => some .notNotElim
  | 0x0027 => some .notAnd
  | 0x0028 => some .notOrElim
  | 0x0029 => some .notImpliesElim1
  | 0x002A => some .notImpliesElim2
  | 0x002B => some .equivElim1
  | 0x002C => some .equivElim2
  | 0x002D => some .notEquivElim1
  | 0x002E => some .notEquivElim2
  | 0x002F => some .xorElim1
  | 0x0030 => some .xorElim2
  | 0x0031 => some .notXorElim1
  | 0x0032 => some .notXorElim2
  | 0x0033 => some .iteElim1
  | 0x0034 => some .iteElim2
  | 0x0035 => some .notIteElim1
  | 0x0036 => some .notIteElim2
  | 0x0037 => some .processScope
  | 0x0038 => some .iteEq
  | 0x0039 => some .boolDoubleNotElim
  | 0x003A => some .boolImplFalse1
  | 0x003B => some .boolImplTrue2
  | 0x003C => some .iteElseFalse
  | 0x0040 => some .cnfAndPos
  | 0x0041 => some .cnfAndNeg
  | 0x0042 => some .cnfOrPos
  | 0x0043 => some .cnfOrNeg
  | 0x0044 => some .cnfImpliesPos
  | 0x0045 => some .cnfImpliesNeg1
  | 0x0046 => some .cnfImpliesNeg2
  | 0x0047 => some .cnfEquivPos1
  | 0x0048 => some .cnfEquivPos2
  | 0x0049 => some .cnfEquivNeg1
  | 0x004A => some .cnfEquivNeg2
  | 0x004B => some .cnfXorPos1
  | 0x004C => some .cnfXorPos2
  | 0x004D => some .cnfXorNeg1
  | 0x004E => some .cnfXorNeg2
  | 0x004F => some .cnfItePos1
  | 0x0050 => some .cnfItePos2
  | 0x0051 => some .cnfItePos3
  | 0x0052 => some .cnfIteNeg1
  | 0x0053 => some .cnfIteNeg2
  | 0x0054 => some .cnfIteNeg3
  | 0x0060 => some .resolution
  | 0x0061 => some .chainResolution
  | 0x0062 => some .chainMResolution
  | 0x0063 => some .factoring
  | 0x0064 => some .reordering
  | 0x0070 => some .eval1
  | 0x0071 => some .distinctValues
  | 0x0072 => some .distinctCardConflict
  | 0x0073 => some .absorb
  | 0x0080 => some .rare
  | 0x0081 => some .subAc
  | 0x0082 => some .subCc
  | 0x0083 => some .subLrat
  | 0x0084 => some .subLfk
  | 0x0085 => some .subBvp
  | 0x0086 => some .subCrp
  | 0x0087 => some .subLia
  | 0x0088 => some .subArt
  | 0x0090 => some .arithSumUb
  | 0x0091 => some .arithMultPos
  | 0x0092 => some .arithMultNeg
  | 0x0093 => some .intTightUb
  | 0x0094 => some .intTightLb
  | 0x0095 => some .arithTrichotomy
  | 0x0096 => some .arithMultSign
  | 0x0097 => some .arithMultTangent
  | 0x0098 => some .arithMultAbsComparison
  | 0x0099 => some .arithIntEqConflict
  | 0x00A0 => some .bvRepeatElim
  | 0x00A1 => some .bvBitwiseSlicing
  | 0x00A2 => some .bvUmuloElim
  | 0x00A3 => some .bvSmuloElim
  | 0x00A4 => some .bvConcatMergeConst
  | 0x00A5 => some .ubvToIntElim
  | 0x00A6 => some .intToBvElim
  | 0x00A7 => some .ufInt2BvBv2Nat
  | 0x00A8 => some .ufBv2NatGeqElim
  | 0x00A9 => some .ufSbvToIntElim
  | 0x00AA => some .bvMultSltMult1
  | 0x00AB => some .bvMultSltMult2
  | 0x00AC => some .bvExtractMultLeadingBit
  | 0x00B0 => some .arraysReadOverWrite
  | 0x00B1 => some .arraysReadOverWriteContra
  | 0x00B2 => some .arraysReadOverWrite1
  | 0x00B3 => some .arraysExt
  | 0x00C0 => some .instantiate
  | 0x00C1 => some .skolemize
  | 0x00C2 => some .skolemIntro
  | 0x00C3 => some .alphaEquiv
  | 0x00C4 => some .betaReduce
  | 0x00C5 => some .existsElim
  | 0x00C6 => some .gen
  | 0x00C7 => some .quantVarReordering
  | 0x00C8 => some .quantUnusedVars
  | 0x00C9 => some .quantMergePrenex
  | 0x00CA => some .quantMiniscopeAnd
  | 0x00CB => some .quantMiniscopeOr
  | 0x00CC => some .quantMiniscopeIte
  | 0x00CD => some .quantVarElimEq
  | 0x00CE => some .quantDtSplit
  | 0x00D0 => some .dtSplit
  | 0x00D1 => some .dtInjective
  | 0x00D2 => some .dtClash
  | 0x00D3 => some .dtCollapseSelector
  | 0x00D4 => some .dtCollapseTester
  | 0x00D5 => some .dtCollapseUpdater
  | 0x00D6 => some .dtCycle
  | 0x00D7 => some .dtTesterSplit
  | 0x00D8 => some .dtConsEq
  | 0x00D9 => some .dtUpdaterElim
  | 0x00E0 => some .stringLengthPos
  | 0x00E1 => some .stringLengthNonEmpty
  | 0x00E2 => some .stringCodeInj
  | 0x00E3 => some .stringSeqUnitInj
  | 0x00E4 => some .stringDecompose
  | 0x00E5 => some .stringExt
  | 0x00E6 => some .stringConcatEq
  | 0x00E7 => some .stringReduction
  | 0x00E8 => some .reUnfoldPos
  | 0x00E9 => some .reUnfoldNeg
  | _      => none

/-- Exhaustive list of all `StepOp` constructors. -/
def StepOp.all : List StepOp :=
  [.assume, .lemma, .push, .pop,
   .refl, .symm, .trans, .cong, .naryCong, .eqResolve,
   .trueIntro, .trueElim, .falseIntro, .falseElim, .eqRefl,
   .andIntro, .andElim, .impliesElim, .modusPonens, .contra, .split,
   .notNotElim, .notAnd, .notOrElim, .notImpliesElim1, .notImpliesElim2,
   .equivElim1, .equivElim2, .notEquivElim1, .notEquivElim2,
   .xorElim1, .xorElim2, .notXorElim1, .notXorElim2,
   .iteElim1, .iteElim2, .notIteElim1, .notIteElim2,
   .processScope, .iteEq, .boolDoubleNotElim, .boolImplFalse1, .boolImplTrue2, .iteElseFalse,
   .cnfAndPos, .cnfAndNeg, .cnfOrPos, .cnfOrNeg,
   .cnfImpliesPos, .cnfImpliesNeg1, .cnfImpliesNeg2,
   .cnfEquivPos1, .cnfEquivPos2, .cnfEquivNeg1, .cnfEquivNeg2,
   .cnfXorPos1, .cnfXorPos2, .cnfXorNeg1, .cnfXorNeg2,
   .cnfItePos1, .cnfItePos2, .cnfItePos3, .cnfIteNeg1, .cnfIteNeg2, .cnfIteNeg3,
   .resolution, .chainResolution, .chainMResolution, .factoring, .reordering,
   .eval1, .distinctValues, .distinctCardConflict, .absorb,
   .rare, .subAc, .subCc, .subLrat, .subLfk, .subBvp, .subCrp, .subLia, .subArt,
   .arithSumUb, .arithMultPos, .arithMultNeg, .intTightUb, .intTightLb,
   .arithTrichotomy, .arithMultSign, .arithMultTangent, .arithMultAbsComparison,
   .arithIntEqConflict,
   .bvRepeatElim, .bvBitwiseSlicing, .bvUmuloElim, .bvSmuloElim, .bvConcatMergeConst,
   .ubvToIntElim, .intToBvElim, .ufInt2BvBv2Nat, .ufBv2NatGeqElim, .ufSbvToIntElim,
   .bvMultSltMult1, .bvMultSltMult2, .bvExtractMultLeadingBit,
   .arraysReadOverWrite, .arraysReadOverWriteContra, .arraysReadOverWrite1, .arraysExt,
   .instantiate, .skolemize, .skolemIntro, .alphaEquiv, .betaReduce, .existsElim, .gen,
   .quantVarReordering, .quantUnusedVars, .quantMergePrenex,
   .quantMiniscopeAnd, .quantMiniscopeOr, .quantMiniscopeIte, .quantVarElimEq, .quantDtSplit,
   .dtSplit, .dtInjective, .dtClash, .dtCollapseSelector, .dtCollapseTester,
   .dtCollapseUpdater, .dtCycle, .dtTesterSplit, .dtConsEq, .dtUpdaterElim,
   .stringLengthPos, .stringLengthNonEmpty, .stringCodeInj, .stringSeqUnitInj,
   .stringDecompose, .stringExt, .stringConcatEq, .stringReduction,
   .reUnfoldPos, .reUnfoldNeg]

theorem StepOp.ofUInt16?_toUInt16 (op : StepOp) :
    StepOp.ofUInt16? op.toUInt16 = some op := by
  cases op <;> rfl

theorem StepOp.toUInt16_injective {a b : StepOp}
    (h : a.toUInt16 = b.toUInt16) : a = b := by
  have h' := congrArg StepOp.ofUInt16? h
  rw [StepOp.ofUInt16?_toUInt16, StepOp.ofUInt16?_toUInt16] at h'
  exact Option.some.inj h'

theorem StepOp.ofUInt16?_zero : StepOp.ofUInt16? 0 = none := rfl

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
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wire `u8` opcode for `RareOp`. -/
def RareOp.toUInt8 : RareOp → UInt8
  | .endOp => 0x00
  | .concl => 0x01
  | .prem  => 0x02
  | .var   => 0x03
  | .app   => 0x04
  | .appv  => 0x05
  | .list  => 0x06
  | .const => 0x07
  | .num   => 0x08
  | .numx  => 0x09
  | .bvlit => 0x0A
  | .bvx   => 0x0B
  | .sort  => 0x0C
  | .numv  => 0x0D
  | .width => 0x0E
  | .gnum  => 0x0F
  | .glit  => 0x10

/-- Decode a wire `u8` opcode into `RareOp`. -/
def RareOp.ofUInt8? : UInt8 → Option RareOp
  | 0x00 => some .endOp
  | 0x01 => some .concl
  | 0x02 => some .prem
  | 0x03 => some .var
  | 0x04 => some .app
  | 0x05 => some .appv
  | 0x06 => some .list
  | 0x07 => some .const
  | 0x08 => some .num
  | 0x09 => some .numx
  | 0x0A => some .bvlit
  | 0x0B => some .bvx
  | 0x0C => some .sort
  | 0x0D => some .numv
  | 0x0E => some .width
  | 0x0F => some .gnum
  | 0x10 => some .glit
  | _    => none

/-- Exhaustive list of all 17 `RareOp` constructors. -/
def RareOp.all : List RareOp :=
  [.endOp, .concl, .prem, .var, .app, .appv, .list, .const, .num, .numx,
   .bvlit, .bvx, .sort, .numv, .width, .gnum, .glit]

theorem RareOp.ofUInt8?_toUInt8 (op : RareOp) :
    RareOp.ofUInt8? op.toUInt8 = some op := by
  cases op <;> rfl

theorem RareOp.toUInt8_injective {a b : RareOp}
    (h : a.toUInt8 = b.toUInt8) : a = b := by
  have h' := congrArg RareOp.ofUInt8? h
  rw [RareOp.ofUInt8?_toUInt8, RareOp.ofUInt8?_toUInt8] at h'
  exact Option.some.inj h'

/-- RARE RPN numeric expression sub-opcodes (Ruling 4). -/
inductive RareExprOp where
  | pushr | pushi | add | sub | mul | pow2 | div | mod
  deriving DecidableEq, Repr, BEq, Inhabited

def RareExprOp.toUInt8 : RareExprOp → UInt8
  | .pushr => 0
  | .pushi => 1
  | .add   => 2
  | .sub   => 3
  | .mul   => 4
  | .pow2  => 5
  | .div   => 6
  | .mod   => 7

def RareExprOp.ofUInt8? : UInt8 → Option RareExprOp
  | 0 => some .pushr
  | 1 => some .pushi
  | 2 => some .add
  | 3 => some .sub
  | 4 => some .mul
  | 5 => some .pow2
  | 6 => some .div
  | 7 => some .mod
  | _ => none

theorem RareExprOp.ofUInt8?_toUInt8 (op : RareExprOp) :
    RareExprOp.ofUInt8? op.toUInt8 = some op := by
  cases op <;> rfl

/-- RARE numeric guard relation codes (`GNUM`, Ruling 4). -/
inductive RareRel where
  | eq | ne | lt | le
  deriving DecidableEq, Repr, BEq, Inhabited

def RareRel.toUInt8 : RareRel → UInt8
  | .eq => 0
  | .ne => 1
  | .lt => 2
  | .le => 3

def RareRel.ofUInt8? : UInt8 → Option RareRel
  | 0 => some .eq
  | 1 => some .ne
  | 2 => some .lt
  | 3 => some .le
  | _ => none

theorem RareRel.ofUInt8?_toUInt8 (r : RareRel) :
    RareRel.ofUInt8? r.toUInt8 = some r := by
  cases r <;> rfl

/-- RARE wide-literal predicate codes (`GLIT`, Ruling 4). -/
inductive RareLitPred where
  | zero | one | ones | pow2 | pos | neg | odd | eqNum
  deriving DecidableEq, Repr, BEq, Inhabited

def RareLitPred.toUInt8 : RareLitPred → UInt8
  | .zero  => 0
  | .one   => 1
  | .ones  => 2
  | .pow2  => 3
  | .pos   => 4
  | .neg   => 5
  | .odd   => 6
  | .eqNum => 7

def RareLitPred.ofUInt8? : UInt8 → Option RareLitPred
  | 0 => some .zero
  | 1 => some .one
  | 2 => some .ones
  | 3 => some .pow2
  | 4 => some .pos
  | 5 => some .neg
  | 6 => some .odd
  | 7 => some .eqNum
  | _ => none

theorem RareLitPred.ofUInt8?_toUInt8 (p : RareLitPred) :
    RareLitPred.ofUInt8? p.toUInt8 = some p := by
  cases p <;> rfl

/-- RARE computed bit-vector literal kinds (`BVX`, Ruling 4). -/
inductive RareBvxKind where
  | val | zero | ones | pow2 | negPow2
  deriving DecidableEq, Repr, BEq, Inhabited

def RareBvxKind.toUInt8 : RareBvxKind → UInt8
  | .val     => 0
  | .zero    => 1
  | .ones    => 2
  | .pow2    => 3
  | .negPow2 => 4

def RareBvxKind.ofUInt8? : UInt8 → Option RareBvxKind
  | 0 => some .val
  | 1 => some .zero
  | 2 => some .ones
  | 3 => some .pow2
  | 4 => some .negPow2
  | _ => none

theorem RareBvxKind.ofUInt8?_toUInt8 (k : RareBvxKind) :
    RareBvxKind.ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

/-- RARE sort guard kinds (`SORT`, Ruling 4). -/
inductive RareSortGuard where
  | bool | int | real | bv | same | seq
  deriving DecidableEq, Repr, BEq, Inhabited

def RareSortGuard.toUInt8 : RareSortGuard → UInt8
  | .bool => 0
  | .int  => 1
  | .real => 2
  | .bv   => 3
  | .same => 4
  | .seq  => 5

def RareSortGuard.ofUInt8? : UInt8 → Option RareSortGuard
  | 0 => some .bool
  | 1 => some .int
  | 2 => some .real
  | 3 => some .bv
  | 4 => some .same
  | 5 => some .seq
  | _ => none

theorem RareSortGuard.ofUInt8?_toUInt8 (g : RareSortGuard) :
    RareSortGuard.ofUInt8? g.toUInt8 = some g := by
  cases g <;> rfl

end LeanQbe.T.Examples.Cpc.Wire
