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
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 0. Shared Binary-Octal Tag Factor (`Op8`: `8`-Ctor Kernel Recursor) -/

/-- Shared 3-bit octal index (`0..7`) factoring all opcode enums from `O(N²)` down to `19` total
constructors across the module while preserving exact finite inhabitants, kernel recursors, and
exhaustive pattern matching. -/
inductive Op8 where
  | o0 | o1 | o2 | o3 | o4 | o5 | o6 | o7

def Op8.ofNat (n : Nat) : Op8 :=
  if n < 4 then
    if n < 2 then if n == 0 then .o0 else .o1
    else if n == 2 then .o2 else .o3
  else
    if n < 6 then if n == 4 then .o4 else .o5
    else if n == 6 then .o6 else if n == 7 then .o7 else .o0

private theorem Op8.ctorIdx_lt (x : Op8) : x.ctorIdx < 8 := by
  cases x <;> decide

private theorem Op8.ofNat_ctorIdx (x : Op8) : Op8.ofNat x.ctorIdx = x := by
  cases x <;> rfl

private theorem op8_lt64 {h l : Nat} (hh : h < 8) (hl : l < 8) : h * 8 + l < 64 := by
  have h1 : h ≤ 7 := Nat.le_of_lt_succ hh
  have h2 : h * 8 ≤ 56 := Nat.mul_le_mul_right 8 h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl (h * 8)) (Nat.add_le_add_right h2 8)

private theorem op8_shr3_and7 {q h l : Nat} (hh : h < 8) (hl : l < 8) :
    ((q * 64 + (h * 8 + l)) >>> 3) &&& 7 = h := by
  have h1 : (q * 64 + (h * 8 + l)) >>> 3 = q * 8 + h := by
    rw [Nat.shiftRight_eq_div_pow,
      show q * 64 + (h * 8 + l) = (q * 8 + h) * 8 + l by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc],
      Nat.mul_comm (q * 8 + h) 8, Nat.mul_add_div (by decide : 0 < 8),
      Nat.div_eq_of_lt hl, Nat.add_zero]
  rw [h1, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]

private theorem op8_and7_off {m l : Nat} (hl : l < 8) : (m * 8 + l) &&& 7 = l := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]

theorem opEqOfCtorIdx {α : Type} (idx : α → Nat) (ofN : Nat → α)
    (hinv : ∀ x, ofN (idx x) = x) {x y : α} (h : idx x = idx y) : x = y :=
  (hinv x).symm.trans ((congrArg ofN h).trans (hinv y))

/-! ## 1. DAG Term Node Operators (`NodeOp`, `u16`) -/

/-- Three-constructor backing inductive for `NodeOp` (`128 + 16 + 2 = 146` exact inhabitants). -/
inductive NodeOpTag where
  | lo (s : Bool) (h l : Op8)
  | mid (s : Bool) (l : Op8)
  | hi (l : Bool)

/-- Term node operator tag (`NodeRec.op`, `u16`). Append-only by hex block. -/
abbrev NodeOp := NodeOpTag

-- 0x0000..0x001F: Symbols, Literals, Core Bool, Equality, ITE
@[match_pattern, reducible] def NodeOp.symRef : NodeOp := .lo false .o0 .o0
@[match_pattern, reducible] def NodeOp.symApp : NodeOp := .lo false .o0 .o1
@[match_pattern, reducible] def NodeOp.boolTrue : NodeOp := .lo false .o0 .o2
@[match_pattern, reducible] def NodeOp.boolFalse : NodeOp := .lo false .o0 .o3
@[match_pattern, reducible] def NodeOp.intPos : NodeOp := .lo false .o0 .o4
@[match_pattern, reducible] def NodeOp.intNeg : NodeOp := .lo false .o0 .o5
@[match_pattern, reducible] def NodeOp.bvLit : NodeOp := .lo false .o0 .o6
@[match_pattern, reducible] def NodeOp.strLit : NodeOp := .lo false .o0 .o7
@[match_pattern, reducible] def NodeOp.not : NodeOp := .lo false .o1 .o0
@[match_pattern, reducible] def NodeOp.and : NodeOp := .lo false .o1 .o1
@[match_pattern, reducible] def NodeOp.or : NodeOp := .lo false .o1 .o2
@[match_pattern, reducible] def NodeOp.xor : NodeOp := .lo false .o1 .o3
@[match_pattern, reducible] def NodeOp.implies : NodeOp := .lo false .o1 .o4
@[match_pattern, reducible] def NodeOp.eq : NodeOp := .lo false .o1 .o5
@[match_pattern, reducible] def NodeOp.distinct : NodeOp := .lo false .o1 .o6
@[match_pattern, reducible] def NodeOp.ite : NodeOp := .lo false .o1 .o7
-- 0x0020..0x003F: Int & Real Arithmetic
@[match_pattern, reducible] def NodeOp.intNegOp : NodeOp := .lo false .o2 .o0
@[match_pattern, reducible] def NodeOp.intAbs : NodeOp := .lo false .o2 .o1
@[match_pattern, reducible] def NodeOp.intAdd : NodeOp := .lo false .o2 .o2
@[match_pattern, reducible] def NodeOp.intSub : NodeOp := .lo false .o2 .o3
@[match_pattern, reducible] def NodeOp.intMul : NodeOp := .lo false .o2 .o4
@[match_pattern, reducible] def NodeOp.intDiv : NodeOp := .lo false .o2 .o5
@[match_pattern, reducible] def NodeOp.intMod : NodeOp := .lo false .o2 .o6
@[match_pattern, reducible] def NodeOp.intDivTotal : NodeOp := .lo false .o2 .o7
@[match_pattern, reducible] def NodeOp.intModTotal : NodeOp := .lo false .o3 .o0
@[match_pattern, reducible] def NodeOp.intLe : NodeOp := .lo false .o3 .o1
@[match_pattern, reducible] def NodeOp.intLt : NodeOp := .lo false .o3 .o2
@[match_pattern, reducible] def NodeOp.intGe : NodeOp := .lo false .o3 .o3
@[match_pattern, reducible] def NodeOp.intGt : NodeOp := .lo false .o3 .o4
@[match_pattern, reducible] def NodeOp.intPow2 : NodeOp := .lo false .o3 .o5
@[match_pattern, reducible] def NodeOp.intLog2 : NodeOp := .lo false .o3 .o6
@[match_pattern, reducible] def NodeOp.intIsPow2 : NodeOp := .lo false .o3 .o7
@[match_pattern, reducible] def NodeOp.toReal : NodeOp := .lo false .o4 .o0
@[match_pattern, reducible] def NodeOp.toInt : NodeOp := .lo false .o4 .o1
@[match_pattern, reducible] def NodeOp.isInt : NodeOp := .lo false .o4 .o2
@[match_pattern, reducible] def NodeOp.realNegOp : NodeOp := .lo false .o4 .o3
@[match_pattern, reducible] def NodeOp.realAbs : NodeOp := .lo false .o4 .o4
@[match_pattern, reducible] def NodeOp.realAdd : NodeOp := .lo false .o4 .o5
@[match_pattern, reducible] def NodeOp.realSub : NodeOp := .lo false .o4 .o6
@[match_pattern, reducible] def NodeOp.realMul : NodeOp := .lo false .o4 .o7
@[match_pattern, reducible] def NodeOp.realDiv : NodeOp := .lo false .o5 .o0
@[match_pattern, reducible] def NodeOp.realDivTotal : NodeOp := .lo false .o5 .o1
@[match_pattern, reducible] def NodeOp.realLe : NodeOp := .lo false .o5 .o2
@[match_pattern, reducible] def NodeOp.realLt : NodeOp := .lo false .o5 .o3
@[match_pattern, reducible] def NodeOp.realGe : NodeOp := .lo false .o5 .o4
@[match_pattern, reducible] def NodeOp.realGt : NodeOp := .lo false .o5 .o5
@[match_pattern, reducible] def NodeOp.realLit : NodeOp := .lo false .o5 .o6
-- 0x0040..0x007F: BitVec (indexed ops carry numeral-literal children per Ruling 2)
@[match_pattern, reducible] def NodeOp.bvnot : NodeOp := .lo false .o5 .o7
@[match_pattern, reducible] def NodeOp.bvneg : NodeOp := .lo false .o6 .o0
@[match_pattern, reducible] def NodeOp.bvnego : NodeOp := .lo false .o6 .o1
@[match_pattern, reducible] def NodeOp.bvand : NodeOp := .lo false .o6 .o2
@[match_pattern, reducible] def NodeOp.bvor : NodeOp := .lo false .o6 .o3
@[match_pattern, reducible] def NodeOp.bvxor : NodeOp := .lo false .o6 .o4
@[match_pattern, reducible] def NodeOp.bvnand : NodeOp := .lo false .o6 .o5
@[match_pattern, reducible] def NodeOp.bvnor : NodeOp := .lo false .o6 .o6
@[match_pattern, reducible] def NodeOp.bvxnor : NodeOp := .lo false .o6 .o7
@[match_pattern, reducible] def NodeOp.bvadd : NodeOp := .lo false .o7 .o0
@[match_pattern, reducible] def NodeOp.bvsub : NodeOp := .lo false .o7 .o1
@[match_pattern, reducible] def NodeOp.bvmul : NodeOp := .lo false .o7 .o2
@[match_pattern, reducible] def NodeOp.bvudiv : NodeOp := .lo false .o7 .o3
@[match_pattern, reducible] def NodeOp.bvurem : NodeOp := .lo false .o7 .o4
@[match_pattern, reducible] def NodeOp.bvsdiv : NodeOp := .lo false .o7 .o5
@[match_pattern, reducible] def NodeOp.bvsrem : NodeOp := .lo false .o7 .o6
@[match_pattern, reducible] def NodeOp.bvsmod : NodeOp := .lo false .o7 .o7
@[match_pattern, reducible] def NodeOp.bvshl : NodeOp := .lo true .o0 .o0
@[match_pattern, reducible] def NodeOp.bvlshr : NodeOp := .lo true .o0 .o1
@[match_pattern, reducible] def NodeOp.bvashr : NodeOp := .lo true .o0 .o2
@[match_pattern, reducible] def NodeOp.bvcomp : NodeOp := .lo true .o0 .o3
@[match_pattern, reducible] def NodeOp.bvconcat : NodeOp := .lo true .o0 .o4
@[match_pattern, reducible] def NodeOp.bvextract : NodeOp := .lo true .o0 .o5
@[match_pattern, reducible] def NodeOp.bvZeroExtend : NodeOp := .lo true .o0 .o6
@[match_pattern, reducible] def NodeOp.bvSignExtend : NodeOp := .lo true .o0 .o7
@[match_pattern, reducible] def NodeOp.bvRepeat : NodeOp := .lo true .o1 .o0
@[match_pattern, reducible] def NodeOp.bvRotateLeft : NodeOp := .lo true .o1 .o1
@[match_pattern, reducible] def NodeOp.bvRotateRight : NodeOp := .lo true .o1 .o2
@[match_pattern, reducible] def NodeOp.bvult : NodeOp := .lo true .o1 .o3
@[match_pattern, reducible] def NodeOp.bvule : NodeOp := .lo true .o1 .o4
@[match_pattern, reducible] def NodeOp.bvugt : NodeOp := .lo true .o1 .o5
@[match_pattern, reducible] def NodeOp.bvuge : NodeOp := .lo true .o1 .o6
@[match_pattern, reducible] def NodeOp.bvslt : NodeOp := .lo true .o1 .o7
@[match_pattern, reducible] def NodeOp.bvsle : NodeOp := .lo true .o2 .o0
@[match_pattern, reducible] def NodeOp.bvsgt : NodeOp := .lo true .o2 .o1
@[match_pattern, reducible] def NodeOp.bvsge : NodeOp := .lo true .o2 .o2
@[match_pattern, reducible] def NodeOp.bvuaddo : NodeOp := .lo true .o2 .o3
@[match_pattern, reducible] def NodeOp.bvsaddo : NodeOp := .lo true .o2 .o4
@[match_pattern, reducible] def NodeOp.bvumulo : NodeOp := .lo true .o2 .o5
@[match_pattern, reducible] def NodeOp.bvsmulo : NodeOp := .lo true .o2 .o6
@[match_pattern, reducible] def NodeOp.bvusubo : NodeOp := .lo true .o2 .o7
@[match_pattern, reducible] def NodeOp.bvssubo : NodeOp := .lo true .o3 .o0
@[match_pattern, reducible] def NodeOp.bvsdivo : NodeOp := .lo true .o3 .o1
@[match_pattern, reducible] def NodeOp.intToBv : NodeOp := .lo true .o3 .o2
@[match_pattern, reducible] def NodeOp.ubvToInt : NodeOp := .lo true .o3 .o3
@[match_pattern, reducible] def NodeOp.sbvToInt : NodeOp := .lo true .o3 .o4
@[match_pattern, reducible] def NodeOp.bvSize : NodeOp := .lo true .o3 .o5
-- 0x0080..0x008F: Arrays
@[match_pattern, reducible] def NodeOp.arraySelect : NodeOp := .lo true .o3 .o6
@[match_pattern, reducible] def NodeOp.arrayStore : NodeOp := .lo true .o3 .o7
@[match_pattern, reducible] def NodeOp.arrayConst : NodeOp := .lo true .o4 .o0
-- 0x0090..0x009F: Interpreted Choice / Skolem Operators (Ruling 3 & 5)
@[match_pattern, reducible] def NodeOp.purify : NodeOp := .lo true .o4 .o1
@[match_pattern, reducible] def NodeOp.intDivByZero : NodeOp := .lo true .o4 .o2
@[match_pattern, reducible] def NodeOp.modByZero : NodeOp := .lo true .o4 .o3
@[match_pattern, reducible] def NodeOp.realDivByZero : NodeOp := .lo true .o4 .o4
@[match_pattern, reducible] def NodeOp.arrayDeqDiff : NodeOp := .lo true .o4 .o5
@[match_pattern, reducible] def NodeOp.quantSkolemize : NodeOp := .lo true .o4 .o6
-- 0x00A0..0x00AF: Binders & Datatypes (Phase 3)
@[match_pattern, reducible] def NodeOp.forallOp : NodeOp := .lo true .o4 .o7
@[match_pattern, reducible] def NodeOp.existsOp : NodeOp := .lo true .o5 .o0
@[match_pattern, reducible] def NodeOp.lambdaOp : NodeOp := .lo true .o5 .o1
@[match_pattern, reducible] def NodeOp.dtTester : NodeOp := .lo true .o5 .o2
@[match_pattern, reducible] def NodeOp.dtUpdater : NodeOp := .lo true .o5 .o3
-- 0x00B0..0x00DF: Sequences, Strings & Regular Languages (Phase 3)
@[match_pattern, reducible] def NodeOp.seqEmpty : NodeOp := .lo true .o5 .o4
@[match_pattern, reducible] def NodeOp.seqUnit : NodeOp := .lo true .o5 .o5
@[match_pattern, reducible] def NodeOp.seqConcat : NodeOp := .lo true .o5 .o6
@[match_pattern, reducible] def NodeOp.seqLen : NodeOp := .lo true .o5 .o7
@[match_pattern, reducible] def NodeOp.seqExtract : NodeOp := .lo true .o6 .o0
@[match_pattern, reducible] def NodeOp.seqIndexOf : NodeOp := .lo true .o6 .o1
@[match_pattern, reducible] def NodeOp.seqAt : NodeOp := .lo true .o6 .o2
@[match_pattern, reducible] def NodeOp.seqNth : NodeOp := .lo true .o6 .o3
@[match_pattern, reducible] def NodeOp.seqContains : NodeOp := .lo true .o6 .o4
@[match_pattern, reducible] def NodeOp.seqPrefixOf : NodeOp := .lo true .o6 .o5
@[match_pattern, reducible] def NodeOp.seqSuffixOf : NodeOp := .lo true .o6 .o6
@[match_pattern, reducible] def NodeOp.seqReplace : NodeOp := .lo true .o6 .o7
@[match_pattern, reducible] def NodeOp.seqReplaceAll : NodeOp := .lo true .o7 .o0
@[match_pattern, reducible] def NodeOp.seqUpdate : NodeOp := .lo true .o7 .o1
@[match_pattern, reducible] def NodeOp.seqRev : NodeOp := .lo true .o7 .o2
@[match_pattern, reducible] def NodeOp.strLt : NodeOp := .lo true .o7 .o3
@[match_pattern, reducible] def NodeOp.strLe : NodeOp := .lo true .o7 .o4
@[match_pattern, reducible] def NodeOp.strToCode : NodeOp := .lo true .o7 .o5
@[match_pattern, reducible] def NodeOp.strFromCode : NodeOp := .lo true .o7 .o6
@[match_pattern, reducible] def NodeOp.strToInt : NodeOp := .lo true .o7 .o7
@[match_pattern, reducible] def NodeOp.strFromInt : NodeOp := .mid false .o0
@[match_pattern, reducible] def NodeOp.strToUpper : NodeOp := .mid false .o1
@[match_pattern, reducible] def NodeOp.strToLower : NodeOp := .mid false .o2
@[match_pattern, reducible] def NodeOp.strIsDigit : NodeOp := .mid false .o3
@[match_pattern, reducible] def NodeOp.strInRe : NodeOp := .mid false .o4
@[match_pattern, reducible] def NodeOp.strToRe : NodeOp := .mid false .o5
@[match_pattern, reducible] def NodeOp.reNone : NodeOp := .mid false .o6
@[match_pattern, reducible] def NodeOp.reAll : NodeOp := .mid false .o7
@[match_pattern, reducible] def NodeOp.reAllChar : NodeOp := .mid true .o0
@[match_pattern, reducible] def NodeOp.reConcat : NodeOp := .mid true .o1
@[match_pattern, reducible] def NodeOp.reUnion : NodeOp := .mid true .o2
@[match_pattern, reducible] def NodeOp.reInter : NodeOp := .mid true .o3
@[match_pattern, reducible] def NodeOp.reStar : NodeOp := .mid true .o4
@[match_pattern, reducible] def NodeOp.rePlus : NodeOp := .mid true .o5
@[match_pattern, reducible] def NodeOp.reOpt : NodeOp := .mid true .o6
@[match_pattern, reducible] def NodeOp.reComp : NodeOp := .mid true .o7
@[match_pattern, reducible] def NodeOp.reRange : NodeOp := .hi false
@[match_pattern, reducible] def NodeOp.reDiff : NodeOp := .hi true

protected def NodeOp.ctorIdx (x : NodeOp) : Nat :=
  NodeOpTag.casesOn x
    (fun s h l => Bool.casesOn s (h.ctorIdx * 8 + l.ctorIdx) (64 + (h.ctorIdx * 8 + l.ctorIdx)))
    (fun s l => Bool.casesOn s (128 + l.ctorIdx) (136 + l.ctorIdx))
    (fun l => Bool.casesOn l 144 145)

@[reducible, elab_as_elim, cases_eliminator]
def NodeOp.casesOn.{u} {motive : NodeOp → Sort u} (t : NodeOp)
    (symRef : motive .symRef) (symApp : motive .symApp) (boolTrue : motive .boolTrue)
    (boolFalse : motive .boolFalse) (intPos : motive .intPos) (intNeg : motive .intNeg)
    (bvLit : motive .bvLit) (strLit : motive .strLit) (not : motive .not) (and : motive .and)
    (or : motive .or) (xor : motive .xor) (implies : motive .implies) (eq : motive .eq)
    (distinct : motive .distinct) (ite : motive .ite) (intNegOp : motive .intNegOp)
    (intAbs : motive .intAbs) (intAdd : motive .intAdd) (intSub : motive .intSub)
    (intMul : motive .intMul) (intDiv : motive .intDiv) (intMod : motive .intMod)
    (intDivTotal : motive .intDivTotal) (intModTotal : motive .intModTotal) (intLe : motive .intLe)
    (intLt : motive .intLt) (intGe : motive .intGe) (intGt : motive .intGt)
    (intPow2 : motive .intPow2) (intLog2 : motive .intLog2) (intIsPow2 : motive .intIsPow2)
    (toReal : motive .toReal) (toInt : motive .toInt) (isInt : motive .isInt)
    (realNegOp : motive .realNegOp) (realAbs : motive .realAbs) (realAdd : motive .realAdd)
    (realSub : motive .realSub) (realMul : motive .realMul) (realDiv : motive .realDiv)
    (realDivTotal : motive .realDivTotal) (realLe : motive .realLe) (realLt : motive .realLt)
    (realGe : motive .realGe) (realGt : motive .realGt) (realLit : motive .realLit)
    (bvnot : motive .bvnot) (bvneg : motive .bvneg) (bvnego : motive .bvnego)
    (bvand : motive .bvand) (bvor : motive .bvor) (bvxor : motive .bvxor) (bvnand : motive .bvnand)
    (bvnor : motive .bvnor) (bvxnor : motive .bvxnor) (bvadd : motive .bvadd)
    (bvsub : motive .bvsub) (bvmul : motive .bvmul) (bvudiv : motive .bvudiv)
    (bvurem : motive .bvurem) (bvsdiv : motive .bvsdiv) (bvsrem : motive .bvsrem)
    (bvsmod : motive .bvsmod) (bvshl : motive .bvshl) (bvlshr : motive .bvlshr)
    (bvashr : motive .bvashr) (bvcomp : motive .bvcomp) (bvconcat : motive .bvconcat)
    (bvextract : motive .bvextract) (bvZeroExtend : motive .bvZeroExtend)
    (bvSignExtend : motive .bvSignExtend) (bvRepeat : motive .bvRepeat)
    (bvRotateLeft : motive .bvRotateLeft) (bvRotateRight : motive .bvRotateRight)
    (bvult : motive .bvult) (bvule : motive .bvule) (bvugt : motive .bvugt) (bvuge : motive .bvuge)
    (bvslt : motive .bvslt) (bvsle : motive .bvsle) (bvsgt : motive .bvsgt) (bvsge : motive .bvsge)
    (bvuaddo : motive .bvuaddo) (bvsaddo : motive .bvsaddo) (bvumulo : motive .bvumulo)
    (bvsmulo : motive .bvsmulo) (bvusubo : motive .bvusubo) (bvssubo : motive .bvssubo)
    (bvsdivo : motive .bvsdivo) (intToBv : motive .intToBv) (ubvToInt : motive .ubvToInt)
    (sbvToInt : motive .sbvToInt) (bvSize : motive .bvSize) (arraySelect : motive .arraySelect)
    (arrayStore : motive .arrayStore) (arrayConst : motive .arrayConst) (purify : motive .purify)
    (intDivByZero : motive .intDivByZero) (modByZero : motive .modByZero)
    (realDivByZero : motive .realDivByZero) (arrayDeqDiff : motive .arrayDeqDiff)
    (quantSkolemize : motive .quantSkolemize) (forallOp : motive .forallOp)
    (existsOp : motive .existsOp) (lambdaOp : motive .lambdaOp) (dtTester : motive .dtTester)
    (dtUpdater : motive .dtUpdater) (seqEmpty : motive .seqEmpty) (seqUnit : motive .seqUnit)
    (seqConcat : motive .seqConcat) (seqLen : motive .seqLen) (seqExtract : motive .seqExtract)
    (seqIndexOf : motive .seqIndexOf) (seqAt : motive .seqAt) (seqNth : motive .seqNth)
    (seqContains : motive .seqContains) (seqPrefixOf : motive .seqPrefixOf)
    (seqSuffixOf : motive .seqSuffixOf) (seqReplace : motive .seqReplace)
    (seqReplaceAll : motive .seqReplaceAll) (seqUpdate : motive .seqUpdate)
    (seqRev : motive .seqRev) (strLt : motive .strLt) (strLe : motive .strLe)
    (strToCode : motive .strToCode) (strFromCode : motive .strFromCode)
    (strToInt : motive .strToInt) (strFromInt : motive .strFromInt)
    (strToUpper : motive .strToUpper) (strToLower : motive .strToLower)
    (strIsDigit : motive .strIsDigit) (strInRe : motive .strInRe) (strToRe : motive .strToRe)
    (reNone : motive .reNone) (reAll : motive .reAll) (reAllChar : motive .reAllChar)
    (reConcat : motive .reConcat) (reUnion : motive .reUnion) (reInter : motive .reInter)
    (reStar : motive .reStar) (rePlus : motive .rePlus) (reOpt : motive .reOpt)
    (reComp : motive .reComp) (reRange : motive .reRange) (reDiff : motive .reDiff) :
    motive t :=
  NodeOpTag.casesOn t
    (fun s h l =>
      Bool.casesOn s
        (Op8.casesOn h
          (Op8.casesOn l symRef symApp boolTrue boolFalse intPos intNeg bvLit strLit)
          (Op8.casesOn l not and or xor implies eq distinct ite)
          (Op8.casesOn l intNegOp intAbs intAdd intSub intMul intDiv intMod intDivTotal)
          (Op8.casesOn l intModTotal intLe intLt intGe intGt intPow2 intLog2 intIsPow2)
          (Op8.casesOn l toReal toInt isInt realNegOp realAbs realAdd realSub realMul)
          (Op8.casesOn l realDiv realDivTotal realLe realLt realGe realGt realLit bvnot)
          (Op8.casesOn l bvneg bvnego bvand bvor bvxor bvnand bvnor bvxnor)
          (Op8.casesOn l bvadd bvsub bvmul bvudiv bvurem bvsdiv bvsrem bvsmod))
        (Op8.casesOn h
          (Op8.casesOn l bvshl bvlshr bvashr bvcomp bvconcat bvextract bvZeroExtend bvSignExtend)
          (Op8.casesOn l bvRepeat bvRotateLeft bvRotateRight bvult bvule bvugt bvuge bvslt)
          (Op8.casesOn l bvsle bvsgt bvsge bvuaddo bvsaddo bvumulo bvsmulo bvusubo)
          (Op8.casesOn l bvssubo bvsdivo intToBv ubvToInt sbvToInt bvSize arraySelect arrayStore)
          (Op8.casesOn l arrayConst purify intDivByZero modByZero realDivByZero arrayDeqDiff
            quantSkolemize forallOp)
          (Op8.casesOn l existsOp lambdaOp dtTester dtUpdater seqEmpty seqUnit seqConcat seqLen)
          (Op8.casesOn l seqExtract seqIndexOf seqAt seqNth seqContains seqPrefixOf seqSuffixOf
            seqReplace)
          (Op8.casesOn l seqReplaceAll seqUpdate seqRev strLt strLe strToCode strFromCode
            strToInt)))
    (fun s l =>
      Bool.casesOn s
        (Op8.casesOn l strFromInt strToUpper strToLower strIsDigit strInRe strToRe reNone reAll)
        (Op8.casesOn l reAllChar reConcat reUnion reInter reStar rePlus reOpt reComp))
    (fun l => Bool.casesOn l reRange reDiff)

def NodeOp.ofNat (n : Nat) : NodeOp :=
  if n < 64 then .lo false (Op8.ofNat ((n >>> 3) &&& 7)) (Op8.ofNat (n &&& 7))
  else if n < 128 then .lo true (Op8.ofNat ((n >>> 3) &&& 7)) (Op8.ofNat (n &&& 7))
  else if n < 136 then .mid false (Op8.ofNat (n &&& 7))
  else if n < 144 then .mid true (Op8.ofNat (n &&& 7))
  else if n == 144 then .hi false
  else if n == 145 then .hi true
  else .symRef

theorem NodeOp.ofNat_ctorIdx (x : NodeOp) : NodeOp.ofNat x.ctorIdx = x := by
  refine NodeOpTag.casesOn x (fun s h l => ?_) (fun s l => ?_) (fun l => ?_)
  · have hh := Op8.ctorIdx_lt h
    have hl := Op8.ctorIdx_lt l
    have h64 := op8_lt64 hh hl
    cases s
    · dsimp only [NodeOp.ctorIdx, NodeOp.ofNat]
      have hshr := op8_shr3_and7 (q := 0) hh hl
      rw [Nat.zero_mul, Nat.zero_add] at hshr
      rw [ite_eq_left h64, hshr, op8_and7_off hl, Op8.ofNat_ctorIdx, Op8.ofNat_ctorIdx]
    · dsimp only [NodeOp.ctorIdx, NodeOp.ofNat]
      have hge : ¬ 64 + (h.ctorIdx * 8 + l.ctorIdx) < 64 :=
        Nat.not_lt.mpr (Nat.le_add_right 64 _)
      have hlt : 64 + (h.ctorIdx * 8 + l.ctorIdx) < 128 := Nat.add_lt_add_left h64 64
      have hshr := op8_shr3_and7 (q := 1) hh hl
      rw [Nat.one_mul] at hshr
      have hand : (64 + (h.ctorIdx * 8 + l.ctorIdx)) &&& 7 = l.ctorIdx := by
        rw [show 64 + (h.ctorIdx * 8 + l.ctorIdx) = (8 + h.ctorIdx) * 8 + l.ctorIdx by
          rw [Nat.add_mul, Nat.add_assoc]]
        exact op8_and7_off hl
      rw [ite_eq_right hge, ite_eq_left hlt, hshr, hand, Op8.ofNat_ctorIdx, Op8.ofNat_ctorIdx]
  · have hl := Op8.ctorIdx_lt l
    cases s
    · dsimp only [NodeOp.ctorIdx, NodeOp.ofNat]
      have h1 : ¬ 128 + l.ctorIdx < 64 :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 64 ≤ 128) (Nat.le_add_right 128 _))
      have h2 : ¬ 128 + l.ctorIdx < 128 := Nat.not_lt.mpr (Nat.le_add_right 128 _)
      have h3 : 128 + l.ctorIdx < 136 := Nat.add_lt_add_left hl 128
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
        op8_and7_off (m := 16) hl, Op8.ofNat_ctorIdx]
    · dsimp only [NodeOp.ctorIdx, NodeOp.ofNat]
      have h1 : ¬ 136 + l.ctorIdx < 64 :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 64 ≤ 136) (Nat.le_add_right 136 _))
      have h2 : ¬ 136 + l.ctorIdx < 128 :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 128 ≤ 136) (Nat.le_add_right 136 _))
      have h3 : ¬ 136 + l.ctorIdx < 136 := Nat.not_lt.mpr (Nat.le_add_right 136 _)
      have h4 : 136 + l.ctorIdx < 144 := Nat.add_lt_add_left hl 136
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
        op8_and7_off (m := 17) hl, Op8.ofNat_ctorIdx]
  · cases l <;> rfl

instance instDecidableEqNodeOp : DecidableEq NodeOp := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue (opEqOfCtorIdx NodeOp.ctorIdx NodeOp.ofNat NodeOp.ofNat_ctorIdx h)
  else
    isFalse fun heq => h (congrArg NodeOp.ctorIdx heq)

instance instBEqNodeOp : BEq NodeOp := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedNodeOp : Inhabited NodeOp := ⟨.symRef⟩

/-- Wire `u16` code for `NodeOp`. Append-only; never renumber existing entries. -/
def NodeOp.toUInt16 (op : NodeOp) : UInt16 :=
  NodeOpTag.casesOn op
    (fun s h l =>
      Bool.casesOn s
        (Op8.casesOn h
          (Op8.casesOn l 0x0000 0x0001 0x0002 0x0003 0x0004 0x0005 0x0006 0x0007)
          (Op8.casesOn l 0x0008 0x0009 0x000A 0x000B 0x000C 0x000D 0x000E 0x000F)
          (Op8.casesOn l 0x0020 0x0021 0x0022 0x0023 0x0024 0x0025 0x0026 0x0027)
          (Op8.casesOn l 0x0028 0x0029 0x002A 0x002B 0x002C 0x002D 0x002E 0x002F)
          (Op8.casesOn l 0x0030 0x0031 0x0032 0x0033 0x0034 0x0035 0x0036 0x0037)
          (Op8.casesOn l 0x0038 0x0039 0x003A 0x003B 0x003C 0x003D 0x003E 0x0040)
          (Op8.casesOn l 0x0041 0x0042 0x0043 0x0044 0x0045 0x0046 0x0047 0x0048)
          (Op8.casesOn l 0x0049 0x004A 0x004B 0x004C 0x004D 0x004E 0x004F 0x0050))
        (Op8.casesOn h
          (Op8.casesOn l 0x0051 0x0052 0x0053 0x0054 0x0055 0x0056 0x0057 0x0058)
          (Op8.casesOn l 0x0059 0x005A 0x005B 0x005C 0x005D 0x005E 0x005F 0x0060)
          (Op8.casesOn l 0x0061 0x0062 0x0063 0x0064 0x0065 0x0066 0x0067 0x0068)
          (Op8.casesOn l 0x0069 0x006A 0x006B 0x006C 0x006D 0x006E 0x0080 0x0081)
          (Op8.casesOn l 0x0082 0x0090 0x0091 0x0092 0x0093 0x0094 0x0095 0x00A0)
          (Op8.casesOn l 0x00A1 0x00A2 0x00A3 0x00A4 0x00B0 0x00B1 0x00B2 0x00B3)
          (Op8.casesOn l 0x00B4 0x00B5 0x00B6 0x00B7 0x00B8 0x00B9 0x00BA 0x00BB)
          (Op8.casesOn l 0x00BC 0x00BD 0x00BE 0x00BF 0x00C0 0x00C1 0x00C2 0x00C3)))
    (fun s l =>
      Bool.casesOn s
        (Op8.casesOn l 0x00C4 0x00C5 0x00C6 0x00C7 0x00C8 0x00C9 0x00CA 0x00CB)
        (Op8.casesOn l 0x00CC 0x00CD 0x00CE 0x00CF 0x00D0 0x00D1 0x00D2 0x00D3))
    (fun l => Bool.casesOn l 0x00D4 0x00D5)

/-- Decode a wire `u16` code into `NodeOp`, failing closed on unassigned codes. -/
def NodeOp.ofUInt16? (u : UInt16) : Option NodeOp :=
  let n := u.toNat
  if 0x00D6 ≤ n then none
  else if n < 0x0080 then
    if n < 0x0040 then
      if n < 0x0010 then some (NodeOp.ofNat n)
      else if 0x0020 ≤ n && n < 0x003F then some (NodeOp.ofNat (u - 16).toNat)
      else none
    else if n < 0x006F then some (NodeOp.ofNat (u - 17).toNat)
    else none
  else if n < 0x00A0 then
    if n < 0x0083 then some (NodeOp.ofNat (u - 34).toNat)
    else if 0x0090 ≤ n && n < 0x0096 then some (NodeOp.ofNat (u - 47).toNat)
    else none
  else if n < 0x00A5 then some (NodeOp.ofNat (u - 57).toNat)
  else if 0x00B0 ≤ n then some (NodeOp.ofNat (u - 68).toNat)
  else none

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

instance instHashableNodeOp : Hashable NodeOp := ⟨fun x => hash x.ctorIdx⟩

end

@[expose] public section

/-! ## 2. Proof Step Opcodes (`StepOp`, `u16`) -/

/-- Three-constructor backing inductive for `StepOp` (`128 + 16 + 1 = 145` exact inhabitants). -/
inductive StepOpTag where
  | lo (s : Bool) (h l : Op8)
  | mid (s : Bool) (l : Op8)
  | hi

/-- Proof step opcode (`StepHeader.opc`, `u16`). Append-only; `0x0000` is invalid and there is
intentionally NO `trust` opcode. -/
abbrev StepOp := StepOpTag

-- 0x0001..0x000F: Control & LEP (Phase 0.7 / 1.2)
@[match_pattern, reducible] def StepOp.assume : StepOp := .lo false .o0 .o0
@[match_pattern, reducible] def StepOp.lemma : StepOp := .lo false .o0 .o1
@[match_pattern, reducible] def StepOp.push : StepOp := .lo false .o0 .o2
@[match_pattern, reducible] def StepOp.pop : StepOp := .lo false .o0 .o3
-- 0x0010..0x001F: Equality & Core (Phase 1.3)
@[match_pattern, reducible] def StepOp.refl : StepOp := .lo false .o0 .o4
@[match_pattern, reducible] def StepOp.symm : StepOp := .lo false .o0 .o5
@[match_pattern, reducible] def StepOp.trans : StepOp := .lo false .o0 .o6
@[match_pattern, reducible] def StepOp.cong : StepOp := .lo false .o0 .o7
@[match_pattern, reducible] def StepOp.naryCong : StepOp := .lo false .o1 .o0
@[match_pattern, reducible] def StepOp.eqResolve : StepOp := .lo false .o1 .o1
@[match_pattern, reducible] def StepOp.trueIntro : StepOp := .lo false .o1 .o2
@[match_pattern, reducible] def StepOp.trueElim : StepOp := .lo false .o1 .o3
@[match_pattern, reducible] def StepOp.falseIntro : StepOp := .lo false .o1 .o4
@[match_pattern, reducible] def StepOp.falseElim : StepOp := .lo false .o1 .o5
@[match_pattern, reducible] def StepOp.eqRefl : StepOp := .lo false .o1 .o6
-- 0x0020..0x005F: Bool, Eliminations & 22 CNF Rules (Phase 1.4)
@[match_pattern, reducible] def StepOp.andIntro : StepOp := .lo false .o1 .o7
@[match_pattern, reducible] def StepOp.andElim : StepOp := .lo false .o2 .o0
@[match_pattern, reducible] def StepOp.impliesElim : StepOp := .lo false .o2 .o1
@[match_pattern, reducible] def StepOp.modusPonens : StepOp := .lo false .o2 .o2
@[match_pattern, reducible] def StepOp.contra : StepOp := .lo false .o2 .o3
@[match_pattern, reducible] def StepOp.split : StepOp := .lo false .o2 .o4
@[match_pattern, reducible] def StepOp.notNotElim : StepOp := .lo false .o2 .o5
@[match_pattern, reducible] def StepOp.notAnd : StepOp := .lo false .o2 .o6
@[match_pattern, reducible] def StepOp.notOrElim : StepOp := .lo false .o2 .o7
@[match_pattern, reducible] def StepOp.notImpliesElim1 : StepOp := .lo false .o3 .o0
@[match_pattern, reducible] def StepOp.notImpliesElim2 : StepOp := .lo false .o3 .o1
@[match_pattern, reducible] def StepOp.equivElim1 : StepOp := .lo false .o3 .o2
@[match_pattern, reducible] def StepOp.equivElim2 : StepOp := .lo false .o3 .o3
@[match_pattern, reducible] def StepOp.notEquivElim1 : StepOp := .lo false .o3 .o4
@[match_pattern, reducible] def StepOp.notEquivElim2 : StepOp := .lo false .o3 .o5
@[match_pattern, reducible] def StepOp.xorElim1 : StepOp := .lo false .o3 .o6
@[match_pattern, reducible] def StepOp.xorElim2 : StepOp := .lo false .o3 .o7
@[match_pattern, reducible] def StepOp.notXorElim1 : StepOp := .lo false .o4 .o0
@[match_pattern, reducible] def StepOp.notXorElim2 : StepOp := .lo false .o4 .o1
@[match_pattern, reducible] def StepOp.iteElim1 : StepOp := .lo false .o4 .o2
@[match_pattern, reducible] def StepOp.iteElim2 : StepOp := .lo false .o4 .o3
@[match_pattern, reducible] def StepOp.notIteElim1 : StepOp := .lo false .o4 .o4
@[match_pattern, reducible] def StepOp.notIteElim2 : StepOp := .lo false .o4 .o5
@[match_pattern, reducible] def StepOp.processScope : StepOp := .lo false .o4 .o6
@[match_pattern, reducible] def StepOp.iteEq : StepOp := .lo false .o4 .o7
@[match_pattern, reducible] def StepOp.boolDoubleNotElim : StepOp := .lo false .o5 .o0
@[match_pattern, reducible] def StepOp.boolImplFalse1 : StepOp := .lo false .o5 .o1
@[match_pattern, reducible] def StepOp.boolImplTrue2 : StepOp := .lo false .o5 .o2
@[match_pattern, reducible] def StepOp.iteElseFalse : StepOp := .lo false .o5 .o3
@[match_pattern, reducible] def StepOp.cnfAndPos : StepOp := .lo false .o5 .o4
@[match_pattern, reducible] def StepOp.cnfAndNeg : StepOp := .lo false .o5 .o5
@[match_pattern, reducible] def StepOp.cnfOrPos : StepOp := .lo false .o5 .o6
@[match_pattern, reducible] def StepOp.cnfOrNeg : StepOp := .lo false .o5 .o7
@[match_pattern, reducible] def StepOp.cnfImpliesPos : StepOp := .lo false .o6 .o0
@[match_pattern, reducible] def StepOp.cnfImpliesNeg1 : StepOp := .lo false .o6 .o1
@[match_pattern, reducible] def StepOp.cnfImpliesNeg2 : StepOp := .lo false .o6 .o2
@[match_pattern, reducible] def StepOp.cnfEquivPos1 : StepOp := .lo false .o6 .o3
@[match_pattern, reducible] def StepOp.cnfEquivPos2 : StepOp := .lo false .o6 .o4
@[match_pattern, reducible] def StepOp.cnfEquivNeg1 : StepOp := .lo false .o6 .o5
@[match_pattern, reducible] def StepOp.cnfEquivNeg2 : StepOp := .lo false .o6 .o6
@[match_pattern, reducible] def StepOp.cnfXorPos1 : StepOp := .lo false .o6 .o7
@[match_pattern, reducible] def StepOp.cnfXorPos2 : StepOp := .lo false .o7 .o0
@[match_pattern, reducible] def StepOp.cnfXorNeg1 : StepOp := .lo false .o7 .o1
@[match_pattern, reducible] def StepOp.cnfXorNeg2 : StepOp := .lo false .o7 .o2
@[match_pattern, reducible] def StepOp.cnfItePos1 : StepOp := .lo false .o7 .o3
@[match_pattern, reducible] def StepOp.cnfItePos2 : StepOp := .lo false .o7 .o4
@[match_pattern, reducible] def StepOp.cnfItePos3 : StepOp := .lo false .o7 .o5
@[match_pattern, reducible] def StepOp.cnfIteNeg1 : StepOp := .lo false .o7 .o6
@[match_pattern, reducible] def StepOp.cnfIteNeg2 : StepOp := .lo false .o7 .o7
@[match_pattern, reducible] def StepOp.cnfIteNeg3 : StepOp := .lo true .o0 .o0
-- 0x0060..0x006F: Clauses & Resolution (Phase 1.5)
@[match_pattern, reducible] def StepOp.resolution : StepOp := .lo true .o0 .o1
@[match_pattern, reducible] def StepOp.chainResolution : StepOp := .lo true .o0 .o2
@[match_pattern, reducible] def StepOp.chainMResolution : StepOp := .lo true .o0 .o3
@[match_pattern, reducible] def StepOp.factoring : StepOp := .lo true .o0 .o4
@[match_pattern, reducible] def StepOp.reordering : StepOp := .lo true .o0 .o5
-- 0x0070..0x007F: Constant Folding, Distinct & Absorb (Phase 1.6)
@[match_pattern, reducible] def StepOp.eval1 : StepOp := .lo true .o0 .o6
@[match_pattern, reducible] def StepOp.distinctValues : StepOp := .lo true .o0 .o7
@[match_pattern, reducible] def StepOp.distinctCardConflict : StepOp := .lo true .o1 .o0
@[match_pattern, reducible] def StepOp.absorb : StepOp := .lo true .o1 .o1
-- 0x0080..0x008F: RARE VM & Linked Engine Bridges (`SUB_*`, Phases 1, 2, 4)
@[match_pattern, reducible] def StepOp.rare : StepOp := .lo true .o1 .o2
@[match_pattern, reducible] def StepOp.subAc : StepOp := .lo true .o1 .o3
@[match_pattern, reducible] def StepOp.subCc : StepOp := .lo true .o1 .o4
@[match_pattern, reducible] def StepOp.subLrat : StepOp := .lo true .o1 .o5
@[match_pattern, reducible] def StepOp.subLfk : StepOp := .lo true .o1 .o6
@[match_pattern, reducible] def StepOp.subBvp : StepOp := .lo true .o1 .o7
@[match_pattern, reducible] def StepOp.subCrp : StepOp := .lo true .o2 .o0
@[match_pattern, reducible] def StepOp.subLia : StepOp := .lo true .o2 .o1
@[match_pattern, reducible] def StepOp.subArt : StepOp := .lo true .o2 .o2
-- 0x0090..0x009F: Arithmetic Structural Rules (Phase 2.8 / 3.8)
@[match_pattern, reducible] def StepOp.arithSumUb : StepOp := .lo true .o2 .o3
@[match_pattern, reducible] def StepOp.arithMultPos : StepOp := .lo true .o2 .o4
@[match_pattern, reducible] def StepOp.arithMultNeg : StepOp := .lo true .o2 .o5
@[match_pattern, reducible] def StepOp.intTightUb : StepOp := .lo true .o2 .o6
@[match_pattern, reducible] def StepOp.intTightLb : StepOp := .lo true .o2 .o7
@[match_pattern, reducible] def StepOp.arithTrichotomy : StepOp := .lo true .o3 .o0
@[match_pattern, reducible] def StepOp.arithMultSign : StepOp := .lo true .o3 .o1
@[match_pattern, reducible] def StepOp.arithMultTangent : StepOp := .lo true .o3 .o2
@[match_pattern, reducible] def StepOp.arithMultAbsComparison : StepOp := .lo true .o3 .o3
@[match_pattern, reducible] def StepOp.arithIntEqConflict : StepOp := .lo true .o3 .o4
-- 0x00A0..0x00AF: BitVec Structural Rules (Phase 2.9 / 3.8)
@[match_pattern, reducible] def StepOp.bvRepeatElim : StepOp := .lo true .o3 .o5
@[match_pattern, reducible] def StepOp.bvBitwiseSlicing : StepOp := .lo true .o3 .o6
@[match_pattern, reducible] def StepOp.bvUmuloElim : StepOp := .lo true .o3 .o7
@[match_pattern, reducible] def StepOp.bvSmuloElim : StepOp := .lo true .o4 .o0
@[match_pattern, reducible] def StepOp.bvConcatMergeConst : StepOp := .lo true .o4 .o1
@[match_pattern, reducible] def StepOp.ubvToIntElim : StepOp := .lo true .o4 .o2
@[match_pattern, reducible] def StepOp.intToBvElim : StepOp := .lo true .o4 .o3
@[match_pattern, reducible] def StepOp.ufInt2BvBv2Nat : StepOp := .lo true .o4 .o4
@[match_pattern, reducible] def StepOp.ufBv2NatGeqElim : StepOp := .lo true .o4 .o5
@[match_pattern, reducible] def StepOp.ufSbvToIntElim : StepOp := .lo true .o4 .o6
@[match_pattern, reducible] def StepOp.bvMultSltMult1 : StepOp := .lo true .o4 .o7
@[match_pattern, reducible] def StepOp.bvMultSltMult2 : StepOp := .lo true .o5 .o0
@[match_pattern, reducible] def StepOp.bvExtractMultLeadingBit : StepOp := .lo true .o5 .o1
-- 0x00B0..0x00BF: Arrays (Phase 3.1)
@[match_pattern, reducible] def StepOp.arraysReadOverWrite : StepOp := .lo true .o5 .o2
@[match_pattern, reducible] def StepOp.arraysReadOverWriteContra : StepOp := .lo true .o5 .o3
@[match_pattern, reducible] def StepOp.arraysReadOverWrite1 : StepOp := .lo true .o5 .o4
@[match_pattern, reducible] def StepOp.arraysExt : StepOp := .lo true .o5 .o5
-- 0x00C0..0x00CF: Quantifiers & Binders (Phase 3.3-3.4)
@[match_pattern, reducible] def StepOp.instantiate : StepOp := .lo true .o5 .o6
@[match_pattern, reducible] def StepOp.skolemize : StepOp := .lo true .o5 .o7
@[match_pattern, reducible] def StepOp.skolemIntro : StepOp := .lo true .o6 .o0
@[match_pattern, reducible] def StepOp.alphaEquiv : StepOp := .lo true .o6 .o1
@[match_pattern, reducible] def StepOp.betaReduce : StepOp := .lo true .o6 .o2
@[match_pattern, reducible] def StepOp.existsElim : StepOp := .lo true .o6 .o3
@[match_pattern, reducible] def StepOp.gen : StepOp := .lo true .o6 .o4
@[match_pattern, reducible] def StepOp.quantVarReordering : StepOp := .lo true .o6 .o5
@[match_pattern, reducible] def StepOp.quantUnusedVars : StepOp := .lo true .o6 .o6
@[match_pattern, reducible] def StepOp.quantMergePrenex : StepOp := .lo true .o6 .o7
@[match_pattern, reducible] def StepOp.quantMiniscopeAnd : StepOp := .lo true .o7 .o0
@[match_pattern, reducible] def StepOp.quantMiniscopeOr : StepOp := .lo true .o7 .o1
@[match_pattern, reducible] def StepOp.quantMiniscopeIte : StepOp := .lo true .o7 .o2
@[match_pattern, reducible] def StepOp.quantVarElimEq : StepOp := .lo true .o7 .o3
@[match_pattern, reducible] def StepOp.quantDtSplit : StepOp := .lo true .o7 .o4
-- 0x00D0..0x00DF: Datatypes (Phase 3.5)
@[match_pattern, reducible] def StepOp.dtSplit : StepOp := .lo true .o7 .o5
@[match_pattern, reducible] def StepOp.dtInjective : StepOp := .lo true .o7 .o6
@[match_pattern, reducible] def StepOp.dtClash : StepOp := .lo true .o7 .o7
@[match_pattern, reducible] def StepOp.dtCollapseSelector : StepOp := .mid false .o0
@[match_pattern, reducible] def StepOp.dtCollapseTester : StepOp := .mid false .o1
@[match_pattern, reducible] def StepOp.dtCollapseUpdater : StepOp := .mid false .o2
@[match_pattern, reducible] def StepOp.dtCycle : StepOp := .mid false .o3
@[match_pattern, reducible] def StepOp.dtTesterSplit : StepOp := .mid false .o4
@[match_pattern, reducible] def StepOp.dtConsEq : StepOp := .mid false .o5
@[match_pattern, reducible] def StepOp.dtUpdaterElim : StepOp := .mid false .o6
-- 0x00E0..0x00EF: Strings & Regex Structural Rules (Phase 3.7)
@[match_pattern, reducible] def StepOp.stringLengthPos : StepOp := .mid false .o7
@[match_pattern, reducible] def StepOp.stringLengthNonEmpty : StepOp := .mid true .o0
@[match_pattern, reducible] def StepOp.stringCodeInj : StepOp := .mid true .o1
@[match_pattern, reducible] def StepOp.stringSeqUnitInj : StepOp := .mid true .o2
@[match_pattern, reducible] def StepOp.stringDecompose : StepOp := .mid true .o3
@[match_pattern, reducible] def StepOp.stringExt : StepOp := .mid true .o4
@[match_pattern, reducible] def StepOp.stringConcatEq : StepOp := .mid true .o5
@[match_pattern, reducible] def StepOp.stringReduction : StepOp := .mid true .o6
@[match_pattern, reducible] def StepOp.reUnfoldPos : StepOp := .mid true .o7
@[match_pattern, reducible] def StepOp.reUnfoldNeg : StepOp := .hi

protected def StepOp.ctorIdx (x : StepOp) : Nat :=
  StepOpTag.casesOn x
    (fun s h l => Bool.casesOn s (h.ctorIdx * 8 + l.ctorIdx) (64 + (h.ctorIdx * 8 + l.ctorIdx)))
    (fun s l => Bool.casesOn s (128 + l.ctorIdx) (136 + l.ctorIdx))
    144

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def StepOp.casesOn.{u} {motive : StepOp → Sort u} (t : StepOp)
    (assume : motive .assume) (lemma : motive .lemma) (push : motive .push) (pop : motive .pop)
    (refl : motive .refl) (symm : motive .symm) (trans : motive .trans) (cong : motive .cong)
    (naryCong : motive .naryCong) (eqResolve : motive .eqResolve) (trueIntro : motive .trueIntro)
    (trueElim : motive .trueElim) (falseIntro : motive .falseIntro) (falseElim : motive .falseElim)
    (eqRefl : motive .eqRefl) (andIntro : motive .andIntro) (andElim : motive .andElim)
    (impliesElim : motive .impliesElim) (modusPonens : motive .modusPonens)
    (contra : motive .contra) (split : motive .split) (notNotElim : motive .notNotElim)
    (notAnd : motive .notAnd) (notOrElim : motive .notOrElim)
    (notImpliesElim1 : motive .notImpliesElim1) (notImpliesElim2 : motive .notImpliesElim2)
    (equivElim1 : motive .equivElim1) (equivElim2 : motive .equivElim2)
    (notEquivElim1 : motive .notEquivElim1) (notEquivElim2 : motive .notEquivElim2)
    (xorElim1 : motive .xorElim1) (xorElim2 : motive .xorElim2) (notXorElim1 : motive .notXorElim1)
    (notXorElim2 : motive .notXorElim2) (iteElim1 : motive .iteElim1) (iteElim2 : motive .iteElim2)
    (notIteElim1 : motive .notIteElim1) (notIteElim2 : motive .notIteElim2)
    (processScope : motive .processScope) (iteEq : motive .iteEq)
    (boolDoubleNotElim : motive .boolDoubleNotElim) (boolImplFalse1 : motive .boolImplFalse1)
    (boolImplTrue2 : motive .boolImplTrue2) (iteElseFalse : motive .iteElseFalse)
    (cnfAndPos : motive .cnfAndPos) (cnfAndNeg : motive .cnfAndNeg) (cnfOrPos : motive .cnfOrPos)
    (cnfOrNeg : motive .cnfOrNeg) (cnfImpliesPos : motive .cnfImpliesPos)
    (cnfImpliesNeg1 : motive .cnfImpliesNeg1) (cnfImpliesNeg2 : motive .cnfImpliesNeg2)
    (cnfEquivPos1 : motive .cnfEquivPos1) (cnfEquivPos2 : motive .cnfEquivPos2)
    (cnfEquivNeg1 : motive .cnfEquivNeg1) (cnfEquivNeg2 : motive .cnfEquivNeg2)
    (cnfXorPos1 : motive .cnfXorPos1) (cnfXorPos2 : motive .cnfXorPos2)
    (cnfXorNeg1 : motive .cnfXorNeg1) (cnfXorNeg2 : motive .cnfXorNeg2)
    (cnfItePos1 : motive .cnfItePos1) (cnfItePos2 : motive .cnfItePos2)
    (cnfItePos3 : motive .cnfItePos3) (cnfIteNeg1 : motive .cnfIteNeg1)
    (cnfIteNeg2 : motive .cnfIteNeg2) (cnfIteNeg3 : motive .cnfIteNeg3)
    (resolution : motive .resolution) (chainResolution : motive .chainResolution)
    (chainMResolution : motive .chainMResolution) (factoring : motive .factoring)
    (reordering : motive .reordering) (eval1 : motive .eval1)
    (distinctValues : motive .distinctValues) (distinctCardConflict : motive .distinctCardConflict)
    (absorb : motive .absorb) (rare : motive .rare) (subAc : motive .subAc) (subCc : motive .subCc)
    (subLrat : motive .subLrat) (subLfk : motive .subLfk) (subBvp : motive .subBvp)
    (subCrp : motive .subCrp) (subLia : motive .subLia) (subArt : motive .subArt)
    (arithSumUb : motive .arithSumUb) (arithMultPos : motive .arithMultPos)
    (arithMultNeg : motive .arithMultNeg) (intTightUb : motive .intTightUb)
    (intTightLb : motive .intTightLb) (arithTrichotomy : motive .arithTrichotomy)
    (arithMultSign : motive .arithMultSign) (arithMultTangent : motive .arithMultTangent)
    (arithMultAbsComparison : motive .arithMultAbsComparison)
    (arithIntEqConflict : motive .arithIntEqConflict) (bvRepeatElim : motive .bvRepeatElim)
    (bvBitwiseSlicing : motive .bvBitwiseSlicing) (bvUmuloElim : motive .bvUmuloElim)
    (bvSmuloElim : motive .bvSmuloElim) (bvConcatMergeConst : motive .bvConcatMergeConst)
    (ubvToIntElim : motive .ubvToIntElim) (intToBvElim : motive .intToBvElim)
    (ufInt2BvBv2Nat : motive .ufInt2BvBv2Nat) (ufBv2NatGeqElim : motive .ufBv2NatGeqElim)
    (ufSbvToIntElim : motive .ufSbvToIntElim) (bvMultSltMult1 : motive .bvMultSltMult1)
    (bvMultSltMult2 : motive .bvMultSltMult2)
    (bvExtractMultLeadingBit : motive .bvExtractMultLeadingBit)
    (arraysReadOverWrite : motive .arraysReadOverWrite)
    (arraysReadOverWriteContra : motive .arraysReadOverWriteContra)
    (arraysReadOverWrite1 : motive .arraysReadOverWrite1) (arraysExt : motive .arraysExt)
    (instantiate : motive .instantiate) (skolemize : motive .skolemize)
    (skolemIntro : motive .skolemIntro) (alphaEquiv : motive .alphaEquiv)
    (betaReduce : motive .betaReduce) (existsElim : motive .existsElim) (gen : motive .gen)
    (quantVarReordering : motive .quantVarReordering) (quantUnusedVars : motive .quantUnusedVars)
    (quantMergePrenex : motive .quantMergePrenex) (quantMiniscopeAnd : motive .quantMiniscopeAnd)
    (quantMiniscopeOr : motive .quantMiniscopeOr) (quantMiniscopeIte : motive .quantMiniscopeIte)
    (quantVarElimEq : motive .quantVarElimEq) (quantDtSplit : motive .quantDtSplit)
    (dtSplit : motive .dtSplit) (dtInjective : motive .dtInjective) (dtClash : motive .dtClash)
    (dtCollapseSelector : motive .dtCollapseSelector) (dtCollapseTester : motive .dtCollapseTester)
    (dtCollapseUpdater : motive .dtCollapseUpdater) (dtCycle : motive .dtCycle)
    (dtTesterSplit : motive .dtTesterSplit) (dtConsEq : motive .dtConsEq)
    (dtUpdaterElim : motive .dtUpdaterElim) (stringLengthPos : motive .stringLengthPos)
    (stringLengthNonEmpty : motive .stringLengthNonEmpty) (stringCodeInj : motive .stringCodeInj)
    (stringSeqUnitInj : motive .stringSeqUnitInj) (stringDecompose : motive .stringDecompose)
    (stringExt : motive .stringExt) (stringConcatEq : motive .stringConcatEq)
    (stringReduction : motive .stringReduction) (reUnfoldPos : motive .reUnfoldPos)
    (reUnfoldNeg : motive .reUnfoldNeg) :
    motive t :=
  StepOpTag.casesOn t
    (fun s h l =>
      Bool.casesOn s
        (Op8.casesOn h
          (Op8.casesOn l assume lemma push pop refl symm trans cong)
          (Op8.casesOn l naryCong eqResolve trueIntro trueElim falseIntro falseElim eqRefl
            andIntro)
          (Op8.casesOn l andElim impliesElim modusPonens contra split notNotElim notAnd
            notOrElim)
          (Op8.casesOn l notImpliesElim1 notImpliesElim2 equivElim1 equivElim2 notEquivElim1
            notEquivElim2 xorElim1 xorElim2)
          (Op8.casesOn l notXorElim1 notXorElim2 iteElim1 iteElim2 notIteElim1 notIteElim2
            processScope iteEq)
          (Op8.casesOn l boolDoubleNotElim boolImplFalse1 boolImplTrue2 iteElseFalse cnfAndPos
            cnfAndNeg cnfOrPos cnfOrNeg)
          (Op8.casesOn l cnfImpliesPos cnfImpliesNeg1 cnfImpliesNeg2 cnfEquivPos1 cnfEquivPos2
            cnfEquivNeg1 cnfEquivNeg2 cnfXorPos1)
          (Op8.casesOn l cnfXorPos2 cnfXorNeg1 cnfXorNeg2 cnfItePos1 cnfItePos2 cnfItePos3
            cnfIteNeg1 cnfIteNeg2))
        (Op8.casesOn h
          (Op8.casesOn l cnfIteNeg3 resolution chainResolution chainMResolution factoring
            reordering eval1 distinctValues)
          (Op8.casesOn l distinctCardConflict absorb rare subAc subCc subLrat subLfk subBvp)
          (Op8.casesOn l subCrp subLia subArt arithSumUb arithMultPos arithMultNeg intTightUb
            intTightLb)
          (Op8.casesOn l arithTrichotomy arithMultSign arithMultTangent arithMultAbsComparison
            arithIntEqConflict bvRepeatElim bvBitwiseSlicing bvUmuloElim)
          (Op8.casesOn l bvSmuloElim bvConcatMergeConst ubvToIntElim intToBvElim ufInt2BvBv2Nat
            ufBv2NatGeqElim ufSbvToIntElim bvMultSltMult1)
          (Op8.casesOn l bvMultSltMult2 bvExtractMultLeadingBit arraysReadOverWrite
            arraysReadOverWriteContra arraysReadOverWrite1 arraysExt instantiate skolemize)
          (Op8.casesOn l skolemIntro alphaEquiv betaReduce existsElim gen quantVarReordering
            quantUnusedVars quantMergePrenex)
          (Op8.casesOn l quantMiniscopeAnd quantMiniscopeOr quantMiniscopeIte quantVarElimEq
            quantDtSplit dtSplit dtInjective dtClash)))
    (fun s l =>
      Bool.casesOn s
        (Op8.casesOn l dtCollapseSelector dtCollapseTester dtCollapseUpdater dtCycle
          dtTesterSplit dtConsEq dtUpdaterElim stringLengthPos)
        (Op8.casesOn l stringLengthNonEmpty stringCodeInj stringSeqUnitInj stringDecompose
          stringExt stringConcatEq stringReduction reUnfoldPos))
    reUnfoldNeg

def StepOp.ofNat (n : Nat) : StepOp :=
  if n < 64 then .lo false (Op8.ofNat ((n >>> 3) &&& 7)) (Op8.ofNat (n &&& 7))
  else if n < 128 then .lo true (Op8.ofNat ((n >>> 3) &&& 7)) (Op8.ofNat (n &&& 7))
  else if n < 136 then .mid false (Op8.ofNat (n &&& 7))
  else if n < 144 then .mid true (Op8.ofNat (n &&& 7))
  else if n == 144 then .hi
  else .assume

theorem StepOp.ofNat_ctorIdx (x : StepOp) : StepOp.ofNat x.ctorIdx = x := by
  refine StepOpTag.casesOn x (fun s h l => ?_) (fun s l => ?_) ?_
  · have hh := Op8.ctorIdx_lt h
    have hl := Op8.ctorIdx_lt l
    have h64 := op8_lt64 hh hl
    cases s
    · dsimp only [StepOp.ctorIdx, StepOp.ofNat]
      have hshr := op8_shr3_and7 (q := 0) hh hl
      rw [Nat.zero_mul, Nat.zero_add] at hshr
      rw [ite_eq_left h64, hshr, op8_and7_off hl, Op8.ofNat_ctorIdx, Op8.ofNat_ctorIdx]
    · dsimp only [StepOp.ctorIdx, StepOp.ofNat]
      have hge : ¬ 64 + (h.ctorIdx * 8 + l.ctorIdx) < 64 :=
        Nat.not_lt.mpr (Nat.le_add_right 64 _)
      have hlt : 64 + (h.ctorIdx * 8 + l.ctorIdx) < 128 := Nat.add_lt_add_left h64 64
      have hshr := op8_shr3_and7 (q := 1) hh hl
      rw [Nat.one_mul] at hshr
      have hand : (64 + (h.ctorIdx * 8 + l.ctorIdx)) &&& 7 = l.ctorIdx := by
        rw [show 64 + (h.ctorIdx * 8 + l.ctorIdx) = (8 + h.ctorIdx) * 8 + l.ctorIdx by
          rw [Nat.add_mul, Nat.add_assoc]]
        exact op8_and7_off hl
      rw [ite_eq_right hge, ite_eq_left hlt, hshr, hand, Op8.ofNat_ctorIdx, Op8.ofNat_ctorIdx]
  · have hl := Op8.ctorIdx_lt l
    cases s
    · dsimp only [StepOp.ctorIdx, StepOp.ofNat]
      have h1 : ¬ 128 + l.ctorIdx < 64 :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 64 ≤ 128) (Nat.le_add_right 128 _))
      have h2 : ¬ 128 + l.ctorIdx < 128 := Nat.not_lt.mpr (Nat.le_add_right 128 _)
      have h3 : 128 + l.ctorIdx < 136 := Nat.add_lt_add_left hl 128
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
        op8_and7_off (m := 16) hl, Op8.ofNat_ctorIdx]
    · dsimp only [StepOp.ctorIdx, StepOp.ofNat]
      have h1 : ¬ 136 + l.ctorIdx < 64 :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 64 ≤ 136) (Nat.le_add_right 136 _))
      have h2 : ¬ 136 + l.ctorIdx < 128 :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : 128 ≤ 136) (Nat.le_add_right 136 _))
      have h3 : ¬ 136 + l.ctorIdx < 136 := Nat.not_lt.mpr (Nat.le_add_right 136 _)
      have h4 : 136 + l.ctorIdx < 144 := Nat.add_lt_add_left hl 136
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
        op8_and7_off (m := 17) hl, Op8.ofNat_ctorIdx]
  · rfl

instance instDecidableEqStepOp : DecidableEq StepOp := fun x y =>
  if h : x.ctorIdx = y.ctorIdx then
    isTrue (opEqOfCtorIdx StepOp.ctorIdx StepOp.ofNat StepOp.ofNat_ctorIdx h)
  else
    isFalse fun heq => h (congrArg StepOp.ctorIdx heq)

instance instBEqStepOp : BEq StepOp := ⟨fun x y => x.ctorIdx == y.ctorIdx⟩

instance instInhabitedStepOp : Inhabited StepOp := ⟨.assume⟩

/-- Wire `u16` opcode for `StepOp`. Append-only; never renumber existing entries. -/
def StepOp.toUInt16 (op : StepOp) : UInt16 :=
  StepOpTag.casesOn op
    (fun s h l =>
      Bool.casesOn s
        (Op8.casesOn h
          (Op8.casesOn l 0x0001 0x0002 0x0003 0x0004 0x0010 0x0011 0x0012 0x0013)
          (Op8.casesOn l 0x0014 0x0015 0x0016 0x0017 0x0018 0x0019 0x001A 0x0020)
          (Op8.casesOn l 0x0021 0x0022 0x0023 0x0024 0x0025 0x0026 0x0027 0x0028)
          (Op8.casesOn l 0x0029 0x002A 0x002B 0x002C 0x002D 0x002E 0x002F 0x0030)
          (Op8.casesOn l 0x0031 0x0032 0x0033 0x0034 0x0035 0x0036 0x0037 0x0038)
          (Op8.casesOn l 0x0039 0x003A 0x003B 0x003C 0x0040 0x0041 0x0042 0x0043)
          (Op8.casesOn l 0x0044 0x0045 0x0046 0x0047 0x0048 0x0049 0x004A 0x004B)
          (Op8.casesOn l 0x004C 0x004D 0x004E 0x004F 0x0050 0x0051 0x0052 0x0053))
        (Op8.casesOn h
          (Op8.casesOn l 0x0054 0x0060 0x0061 0x0062 0x0063 0x0064 0x0070 0x0071)
          (Op8.casesOn l 0x0072 0x0073 0x0080 0x0081 0x0082 0x0083 0x0084 0x0085)
          (Op8.casesOn l 0x0086 0x0087 0x0088 0x0090 0x0091 0x0092 0x0093 0x0094)
          (Op8.casesOn l 0x0095 0x0096 0x0097 0x0098 0x0099 0x00A0 0x00A1 0x00A2)
          (Op8.casesOn l 0x00A3 0x00A4 0x00A5 0x00A6 0x00A7 0x00A8 0x00A9 0x00AA)
          (Op8.casesOn l 0x00AB 0x00AC 0x00B0 0x00B1 0x00B2 0x00B3 0x00C0 0x00C1)
          (Op8.casesOn l 0x00C2 0x00C3 0x00C4 0x00C5 0x00C6 0x00C7 0x00C8 0x00C9)
          (Op8.casesOn l 0x00CA 0x00CB 0x00CC 0x00CD 0x00CE 0x00D0 0x00D1 0x00D2)))
    (fun s l =>
      Bool.casesOn s
        (Op8.casesOn l 0x00D3 0x00D4 0x00D5 0x00D6 0x00D7 0x00D8 0x00D9 0x00E0)
        (Op8.casesOn l 0x00E1 0x00E2 0x00E3 0x00E4 0x00E5 0x00E6 0x00E7 0x00E8))
    0x00E9

/-- Decode a wire `u16` opcode into `StepOp`, failing closed on `0x0000` and unassigned codes. -/
def StepOp.ofUInt16? (u : UInt16) : Option StepOp :=
  let n := u.toNat
  if 0x00EA ≤ n then none
  else if n < 0x0080 then
    if n < 0x0040 then
      if n < 0x0020 then
        if n == 1 then some .assume
        else if n == 2 then some .lemma
        else if n == 3 then some .push
        else if n == 4 then some .pop
        else if 0x0010 ≤ n && n < 0x001B then some (StepOp.ofNat (u - 12).toNat)
        else none
      else if n < 0x003D then some (StepOp.ofNat (u - 17).toNat)
      else none
    else if n < 0x0060 then
      if n < 0x0055 then some (StepOp.ofNat (u - 20).toNat)
      else none
    else if n < 0x0065 then some (StepOp.ofNat (u - 31).toNat)
    else if 0x0070 ≤ n && n < 0x0074 then some (StepOp.ofNat (u - 42).toNat)
    else none
  else if n < 0x00C0 then
    if n < 0x00A0 then
      if n < 0x0089 then some (StepOp.ofNat (u - 54).toNat)
      else if 0x0090 ≤ n && n < 0x009A then some (StepOp.ofNat (u - 61).toNat)
      else none
    else if n < 0x00AD then some (StepOp.ofNat (u - 67).toNat)
    else if 0x00B0 ≤ n && n < 0x00B4 then some (StepOp.ofNat (u - 70).toNat)
    else none
  else if n < 0x00D0 then
    if n < 0x00CF then some (StepOp.ofNat (u - 82).toNat)
    else none
  else if n < 0x00DA then some (StepOp.ofNat (u - 83).toNat)
  else if 0x00E0 ≤ n then some (StepOp.ofNat (u - 89).toNat)
  else none

end

public section

/-- Exhaustive list of all `StepOp` constructors. -/
def StepOp.all : List StepOp :=
  (List.range 145).map StepOp.ofNat

instance instHashableStepOp : Hashable StepOp := ⟨fun x => hash x.ctorIdx⟩

end

@[expose] public section

/-! ## 3. RARE Pattern-Checker VM ISA (`RareOp`, Ruling 4) -/

/-- Two-constructor backing inductive for `RareOp` (`16 + 1 = 17` exact inhabitants). -/
inductive RareOpTag where
  | lo (s : Bool) (l : Op8)
  | hi

/-- The 17 `cpc_rare_vm` opcodes (`0x00..0x10`, Ruling 4). -/
abbrev RareOp := RareOpTag

@[match_pattern, reducible] def RareOp.endOp : RareOp := .lo false .o0
@[match_pattern, reducible] def RareOp.concl : RareOp := .lo false .o1
@[match_pattern, reducible] def RareOp.prem : RareOp := .lo false .o2
@[match_pattern, reducible] def RareOp.var : RareOp := .lo false .o3
@[match_pattern, reducible] def RareOp.app : RareOp := .lo false .o4
@[match_pattern, reducible] def RareOp.appv : RareOp := .lo false .o5
@[match_pattern, reducible] def RareOp.list : RareOp := .lo false .o6
@[match_pattern, reducible] def RareOp.const : RareOp := .lo false .o7
@[match_pattern, reducible] def RareOp.num : RareOp := .lo true .o0
@[match_pattern, reducible] def RareOp.numx : RareOp := .lo true .o1
@[match_pattern, reducible] def RareOp.bvlit : RareOp := .lo true .o2
@[match_pattern, reducible] def RareOp.bvx : RareOp := .lo true .o3
@[match_pattern, reducible] def RareOp.sort : RareOp := .lo true .o4
@[match_pattern, reducible] def RareOp.numv : RareOp := .lo true .o5
@[match_pattern, reducible] def RareOp.width : RareOp := .lo true .o6
@[match_pattern, reducible] def RareOp.gnum : RareOp := .lo true .o7
@[match_pattern, reducible] def RareOp.glit : RareOp := .hi

protected def RareOp.ctorIdx (x : RareOp) : Nat :=
  RareOpTag.casesOn x (fun s l => (if s then 8 else 0) + l.ctorIdx) 16

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def RareOp.casesOn.{u} {motive : RareOp → Sort u} (t : RareOp)
    (endOp : motive .endOp) (concl : motive .concl) (prem : motive .prem) (var : motive .var)
    (app : motive .app) (appv : motive .appv) (list : motive .list) (const : motive .const)
    (num : motive .num) (numx : motive .numx) (bvlit : motive .bvlit) (bvx : motive .bvx)
    (sort : motive .sort) (numv : motive .numv) (width : motive .width) (gnum : motive .gnum)
    (glit : motive .glit) :
    motive t :=
  RareOpTag.casesOn t
    (fun s l =>
      Bool.casesOn s
        (Op8.casesOn l endOp concl prem var app appv list const)
        (Op8.casesOn l num numx bvlit bvx sort numv width gnum))
    glit

def RareOp.ofNat (n : Nat) : RareOp :=
  if n < 16 then .lo (decide (8 ≤ n)) (Op8.ofNat (n &&& 7))
  else if n == 16 then .hi
  else .endOp

theorem RareOp.ofNat_ctorIdx (x : RareOp) : RareOp.ofNat x.ctorIdx = x := by
  refine RareOpTag.casesOn x (fun s l => ?_) ?_
  · cases s <;> cases l <;> rfl
  · rfl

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

instance instHashableRareOp : Hashable RareOp := ⟨fun x => hash x.ctorIdx⟩

end

@[expose] public section

/-- Factored backing structure for `RareExprOp` (`8` exact inhabitants via `Op8`). -/
structure RareExprOpTag where
  v : Op8

/-- RARE RPN numeric expression sub-opcodes (Ruling 4). -/
abbrev RareExprOp := RareExprOpTag

@[match_pattern, reducible] def RareExprOp.pushr : RareExprOp := ⟨.o0⟩
@[match_pattern, reducible] def RareExprOp.pushi : RareExprOp := ⟨.o1⟩
@[match_pattern, reducible] def RareExprOp.add : RareExprOp := ⟨.o2⟩
@[match_pattern, reducible] def RareExprOp.sub : RareExprOp := ⟨.o3⟩
@[match_pattern, reducible] def RareExprOp.mul : RareExprOp := ⟨.o4⟩
@[match_pattern, reducible] def RareExprOp.pow2 : RareExprOp := ⟨.o5⟩
@[match_pattern, reducible] def RareExprOp.div : RareExprOp := ⟨.o6⟩
@[match_pattern, reducible] def RareExprOp.mod : RareExprOp := ⟨.o7⟩

protected def RareExprOp.ctorIdx (x : RareExprOp) : Nat := x.v.ctorIdx

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def RareExprOp.casesOn.{u} {motive : RareExprOp → Sort u} (t : RareExprOp)
    (pushr : motive .pushr) (pushi : motive .pushi) (add : motive .add) (sub : motive .sub)
    (mul : motive .mul) (pow2 : motive .pow2) (div : motive .div) (mod : motive .mod) :
    motive t :=
  RareExprOpTag.casesOn t fun v => Op8.casesOn v pushr pushi add sub mul pow2 div mod

def RareExprOp.ofNat (n : Nat) : RareExprOp := ⟨Op8.ofNat n⟩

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

/-- Factored backing structure for `RareRel` (`4` exact inhabitants via `Bool × Bool`). -/
structure RareRelTag where
  h : Bool
  l : Bool

/-- RARE numeric guard relation codes (`GNUM`, Ruling 4). -/
abbrev RareRel := RareRelTag

@[match_pattern, reducible] def RareRel.eq : RareRel := ⟨false, false⟩
@[match_pattern, reducible] def RareRel.ne : RareRel := ⟨false, true⟩
@[match_pattern, reducible] def RareRel.lt : RareRel := ⟨true, false⟩
@[match_pattern, reducible] def RareRel.le : RareRel := ⟨true, true⟩

protected def RareRel.ctorIdx (x : RareRel) : Nat :=
  (if x.h then 2 else 0) + (if x.l then 1 else 0)

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def RareRel.casesOn.{u} {motive : RareRel → Sort u} (t : RareRel)
    (eq : motive .eq) (ne : motive .ne) (lt : motive .lt) (le : motive .le) :
    motive t :=
  RareRelTag.casesOn t fun h l => Bool.casesOn h (Bool.casesOn l eq ne) (Bool.casesOn l lt le)

def RareRel.ofNat (n : Nat) : RareRel :=
  if n < 4 then ⟨decide (2 ≤ n), decide (n &&& 1 == 1)⟩ else .eq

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

/-- Factored backing structure for `RareLitPred` (`8` exact inhabitants via `Op8`). -/
structure RareLitPredTag where
  v : Op8

/-- RARE wide-literal predicate codes (`GLIT`, Ruling 4). -/
abbrev RareLitPred := RareLitPredTag

@[match_pattern, reducible] def RareLitPred.zero : RareLitPred := ⟨.o0⟩
@[match_pattern, reducible] def RareLitPred.one : RareLitPred := ⟨.o1⟩
@[match_pattern, reducible] def RareLitPred.ones : RareLitPred := ⟨.o2⟩
@[match_pattern, reducible] def RareLitPred.pow2 : RareLitPred := ⟨.o3⟩
@[match_pattern, reducible] def RareLitPred.pos : RareLitPred := ⟨.o4⟩
@[match_pattern, reducible] def RareLitPred.neg : RareLitPred := ⟨.o5⟩
@[match_pattern, reducible] def RareLitPred.odd : RareLitPred := ⟨.o6⟩
@[match_pattern, reducible] def RareLitPred.eqNum : RareLitPred := ⟨.o7⟩

protected def RareLitPred.ctorIdx (x : RareLitPred) : Nat := x.v.ctorIdx

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def RareLitPred.casesOn.{u} {motive : RareLitPred → Sort u} (t : RareLitPred)
    (zero : motive .zero) (one : motive .one) (ones : motive .ones) (pow2 : motive .pow2)
    (pos : motive .pos) (neg : motive .neg) (odd : motive .odd) (eqNum : motive .eqNum) :
    motive t :=
  RareLitPredTag.casesOn t fun v => Op8.casesOn v zero one ones pow2 pos neg odd eqNum

def RareLitPred.ofNat (n : Nat) : RareLitPred := ⟨Op8.ofNat n⟩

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

/-- Factored backing inductive for `RareBvxKind` (`4 + 1 = 5` exact inhabitants). -/
inductive RareBvxKindTag where
  | lo (h l : Bool)
  | hi

/-- RARE computed bit-vector literal kinds (`BVX`, Ruling 4). -/
abbrev RareBvxKind := RareBvxKindTag

@[match_pattern, reducible] def RareBvxKind.val : RareBvxKind := .lo false false
@[match_pattern, reducible] def RareBvxKind.zero : RareBvxKind := .lo false true
@[match_pattern, reducible] def RareBvxKind.ones : RareBvxKind := .lo true false
@[match_pattern, reducible] def RareBvxKind.pow2 : RareBvxKind := .lo true true
@[match_pattern, reducible] def RareBvxKind.negPow2 : RareBvxKind := .hi

protected def RareBvxKind.ctorIdx (x : RareBvxKind) : Nat :=
  RareBvxKindTag.casesOn x (fun h l => (if h then 2 else 0) + (if l then 1 else 0)) 4

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def RareBvxKind.casesOn.{u} {motive : RareBvxKind → Sort u} (t : RareBvxKind)
    (val : motive .val) (zero : motive .zero) (ones : motive .ones) (pow2 : motive .pow2)
    (negPow2 : motive .negPow2) :
    motive t :=
  RareBvxKindTag.casesOn t
    (fun h l => Bool.casesOn h (Bool.casesOn l val zero) (Bool.casesOn l ones pow2))
    negPow2

def RareBvxKind.ofNat (n : Nat) : RareBvxKind :=
  if n < 4 then .lo (decide (2 ≤ n)) (decide (n &&& 1 == 1))
  else if n == 4 then .hi
  else .val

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

/-- Factored backing inductive for `RareSortGuard` (`4 + 2 = 6` exact inhabitants). -/
inductive RareSortGuardTag where
  | lo (h l : Bool)
  | hi (l : Bool)

/-- RARE sort guard kinds (`SORT`, Ruling 4). -/
abbrev RareSortGuard := RareSortGuardTag

@[match_pattern, reducible] def RareSortGuard.bool : RareSortGuard := .lo false false
@[match_pattern, reducible] def RareSortGuard.int : RareSortGuard := .lo false true
@[match_pattern, reducible] def RareSortGuard.real : RareSortGuard := .lo true false
@[match_pattern, reducible] def RareSortGuard.bv : RareSortGuard := .lo true true
@[match_pattern, reducible] def RareSortGuard.same : RareSortGuard := .hi false
@[match_pattern, reducible] def RareSortGuard.seq : RareSortGuard := .hi true

protected def RareSortGuard.ctorIdx (x : RareSortGuard) : Nat :=
  RareSortGuardTag.casesOn x
    (fun h l => (if h then 2 else 0) + (if l then 1 else 0))
    (fun l => if l then 5 else 4)

@[reducible, elab_as_elim, cases_eliminator]
noncomputable def RareSortGuard.casesOn.{u} {motive : RareSortGuard → Sort u} (t : RareSortGuard)
    (bool : motive .bool) (int : motive .int) (real : motive .real) (bv : motive .bv)
    (same : motive .same) (seq : motive .seq) :
    motive t :=
  RareSortGuardTag.casesOn t
    (fun h l => Bool.casesOn h (Bool.casesOn l bool int) (Bool.casesOn l real bv))
    (fun l => Bool.casesOn l same seq)

def RareSortGuard.ofNat (n : Nat) : RareSortGuard :=
  if n < 4 then .lo (decide (2 ≤ n)) (decide (n &&& 1 == 1))
  else if n == 4 then .hi false
  else if n == 5 then .hi true
  else .bool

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
