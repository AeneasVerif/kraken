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
set_option genSizeOf false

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
  deriving DecidableEq, BEq, Inhabited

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

/-- Decode a wire `u16` code into `NodeOp`, failing closed on unassigned codes. -/
def NodeOp.ofUInt16? (u : UInt16) : Option NodeOp :=
  ((Array.mk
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
       some .reDiff]]).getD (u.toNat >>> 4) (Array.mk [])).getD (u.toNat &&& 15) none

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
  deriving DecidableEq, BEq, Inhabited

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

/-- Decode a wire `u16` opcode into `StepOp`, failing closed on `0x0000` and unassigned codes. -/
def StepOp.ofUInt16? (u : UInt16) : Option StepOp :=
  ((Array.mk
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
       some .stringReduction, some .reUnfoldPos, some .reUnfoldNeg]]).getD
    (u.toNat >>> 4) (Array.mk [])).getD (u.toNat &&& 15) none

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
  deriving DecidableEq, BEq, Inhabited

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
  deriving DecidableEq, BEq, Inhabited

def RareExprOp.toUInt8 (op : RareExprOp) : UInt8 := UInt8.ofNat op.ctorIdx

def RareExprOp.ofUInt8? (u : UInt8) : Option RareExprOp :=
  if u.toNat < 8 then some (RareExprOp.ofNat u.toNat) else none

/-- RARE numeric guard relation codes (`GNUM`, Ruling 4). -/
inductive RareRel where
  | eq | ne | lt | le
  deriving DecidableEq, BEq, Inhabited

def RareRel.toUInt8 (op : RareRel) : UInt8 := UInt8.ofNat op.ctorIdx

def RareRel.ofUInt8? (u : UInt8) : Option RareRel :=
  if u.toNat < 4 then some (RareRel.ofNat u.toNat) else none

/-- RARE wide-literal predicate codes (`GLIT`, Ruling 4). -/
inductive RareLitPred where
  | zero | one | ones | pow2 | pos | neg | odd | eqNum
  deriving DecidableEq, BEq, Inhabited

def RareLitPred.toUInt8 (op : RareLitPred) : UInt8 := UInt8.ofNat op.ctorIdx

def RareLitPred.ofUInt8? (u : UInt8) : Option RareLitPred :=
  if u.toNat < 8 then some (RareLitPred.ofNat u.toNat) else none

/-- RARE computed bit-vector literal kinds (`BVX`, Ruling 4). -/
inductive RareBvxKind where
  | val | zero | ones | pow2 | negPow2
  deriving DecidableEq, BEq, Inhabited

def RareBvxKind.toUInt8 (op : RareBvxKind) : UInt8 := UInt8.ofNat op.ctorIdx

def RareBvxKind.ofUInt8? (u : UInt8) : Option RareBvxKind :=
  if u.toNat < 5 then some (RareBvxKind.ofNat u.toNat) else none

/-- RARE sort guard kinds (`SORT`, Ruling 4). -/
inductive RareSortGuard where
  | bool | int | real | bv | same | seq
  deriving DecidableEq, BEq, Inhabited

def RareSortGuard.toUInt8 (op : RareSortGuard) : UInt8 := UInt8.ofNat op.ctorIdx

def RareSortGuard.ofUInt8? (u : UInt8) : Option RareSortGuard :=
  if u.toNat < 6 then some (RareSortGuard.ofNat u.toNat) else none

end

end LeanQbe.T.Examples.Cpc.Wire
