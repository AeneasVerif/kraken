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
