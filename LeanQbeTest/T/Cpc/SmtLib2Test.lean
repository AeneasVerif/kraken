/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
import LeanQbe.T.Examples.Cpc.SmtLib2.Value
import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
meta import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Value
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Model
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Ops

/-!
# `SmtLib2` Semantics Layer Unit, Axiom & Hygiene Tests (`Cpc/SmtLib2Test.lean`)

Verifies all five `SmtLib2` L0 specification modules (`Sort`, `RealField`,
`Value`, `Model`, `Ops`):
1. Unit tests (`#guard`) covering sort wire codes, well-formedness, `SmtChar`
   surrogates and `Char` round-trips, `RealField Rat` arithmetic and floor,
   Boute Euclidean integer division/modulo (including negative divisors and
   uninterpreted division by zero), and SMT-LIB 2.6 bit-vector total operators.
2. SMT-LIB 2.6 axiom theorem checks across Core, Ints, Reals/Reals_Ints,
   FixedSizeBitVectors, ArraysEx, and UF, plus zero-diamond `RealField Rat`
   instance checks.
3. `#print axioms` and programmatic `MetaM` audits verifying:
   - every public theorem/definition is `<= {propext, Classical.choice, Quot.sound}`
     and `!isUnsafe`,
   - zero global `Classical.choice` pollution in computable L0 definitions,
   - zero `LeanQbe` compiler imports inside `SmtLib2/*`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.SmtLib2Test

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops

/-! ## 1. `Sort` & `Sig` Unit Tests -/

#guard SmtSort.bool.kindCode == 0
#guard SmtSort.int.kindCode == 1
#guard SmtSort.real.kindCode == 2
#guard (SmtSort.bv 32).kindCode == 3
#guard (SmtSort.array .int .bool).kindCode == 4
#guard (SmtSort.usort 0).kindCode == 5
#guard (SmtSort.seq .int).kindCode == 6
#guard SmtSort.char.kindCode == 7
#guard SmtSort.regLan.kindCode == 8
#guard (SmtSort.dt 0).kindCode == 9

#guard SmtSort.string == SmtSort.seq .char
#guard SmtSort.string.toString == "String"
#guard SmtSort.string.tag == "Seq(Char)"
#guard (SmtSort.bv 8).toString == "(_ BitVec 8)"
#guard (SmtSort.array .int (.bv 64)).toString == "(Array Int (_ BitVec 64))"

#guard (SmtSort.bv 0).wfB == false
#guard (SmtSort.bv 1).wfB == true
#guard (SmtSort.bv 64).wireWfB == true
#guard (SmtSort.bv (2 ^ 28)).wireWfB == false
#guard (SmtSort.array (.bv 0) .int).wfB == false
#guard (SmtSort.array (.bv 8) .int).wfB == true

private def sampleSig : Sig :=
  { usorts := 2
    dts := 0
    funs :=
      [ FunSig.const (.usort 0)
      , FunSig.unary (.usort 0) (.usort 1)
      , FunSig.binary (.bv 8) .int .bool ] }

#guard sampleSig.wfB == true
#guard sampleSig.funCount == 3
#guard ({ usorts := 1, dts := 0, funs := [FunSig.const (.usort 1)] } : Sig).wfB == false

/-! ## 2. `SmtChar` Surrogates & `Char` Embedding Unit Tests -/

#guard (SmtChar.ofNat? 0xD800).map SmtChar.isSurrogate == some true
#guard (SmtChar.ofNat? 0xDFFF).map SmtChar.isSurrogate == some true
#guard (SmtChar.ofNat? 0x2FFFF).isSome == true
#guard (SmtChar.ofNat? 0x30000).isNone == true
#guard (SmtChar.ofInt? (-1)).isNone == true
#guard (SmtChar.ofInt? 65).bind SmtChar.toChar? == some 'A'
#guard (SmtChar.ofNat? 0xD800).bind SmtChar.toChar? == none
#guard (SmtChar.ofChar? 'z').bind SmtChar.toChar? == some 'z'
#guard (SmtChar.ofString? "smt2").map List.length == some 4

/-! ## 3. `RealField Rat` Unit Tests & Zero-Diamond Checks -/

-- Zero typeclass diamonds between `RealField Rat` and Lean core `Lean.Grind` instances.
example : (inferInstance : RealField Rat).toField = (inferInstance : Lean.Grind.Field Rat) := rfl
example :
    (inferInstance : RealField Rat).toOrderedRing =
      (inferInstance : Lean.Grind.OrderedRing Rat) := rfl
example :
    (inferInstance : RealField Rat).toIsLinearOrder =
      (inferInstance : Std.IsLinearOrder Rat) := rfl
example :
    (inferInstance : RealField Rat).toLawfulOrderLT =
      (inferInstance : Std.LawfulOrderLT Rat) := rfl

#guard RealField.floor ((7 : Rat) / 2) == 3
#guard RealField.floor ((-7 : Rat) / 2) == -4
#guard RealField.floor ((-6 : Rat) / 2) == -3
#guard RealField.floor (0 : Rat) == 0
#guard ((6 : Rat) / 2).isInt == true
#guard ((7 : Rat) / 2).isInt == false
#guard RealField.ofRat (R := Rat) ((5 : Rat) / 3) == (5 : Rat) / 3

/-! ## 4. `Model` & Boute Euclidean `Ints` Unit Tests -/

private def mZero : Model sampleSig := Model.ratDefault sampleSig (divZ := fun _ => 42)
  (modZ := fun _ => 99) (divR := fun _ => 7)
private def mOne : Model sampleSig := Model.ratDefault sampleSig (divZ := fun _ => -1)
  (modZ := fun _ => 0) (divR := fun _ => -3)

-- Underspecified division/modulo by zero varies across models.
#guard Ints.intDiv mZero 5 0 == 42
#guard Ints.intDiv mOne 5 0 == -1
#guard Ints.intMod mZero 5 0 == 99
#guard Ints.intMod mOne 5 0 == 0

-- cvc5 total operators pin 0 divisor to 0 / a.
#guard Ints.intDivTotal 5 0 == 0
#guard Ints.intModTotal 5 0 == 5

-- Boute Euclidean div/mod across all 4 sign quadrants (`0 ≤ r < |b|`).
#guard Ints.intDiv mZero 7 3 == 2 && Ints.intMod mZero 7 3 == 1
#guard Ints.intDiv mZero (-7) 3 == -3 && Ints.intMod mZero (-7) 3 == 2
#guard Ints.intDiv mZero 7 (-3) == -2 && Ints.intMod mZero 7 (-3) == 1
#guard Ints.intDiv mZero (-7) (-3) == 3 && Ints.intMod mZero (-7) (-3) == 2

-- cvc5 `Ints.eo` helpers.
#guard Ints.intPow2 0 == 1
#guard Ints.intPow2 10 == 1024
#guard Ints.intPow2 (-3) == 0
#guard Ints.intIsPow2B 1 == true
#guard Ints.intIsPow2B 16 == true
#guard Ints.intIsPow2B 12 == false
#guard Ints.intIsPow2B 0 == false
#guard Ints.intLog2 1 == 0
#guard Ints.intLog2 8 == 3
#guard Ints.intLog2 15 == 3
#guard Ints.intLog2 0 == 0

/-! ## 5. SMT-LIB 2.6 `BitVec` Total Operators Unit Tests -/

-- Critical divergence from Lean's `/` (`5#8 / 0#8 = 0#8 ≠ 0xff#8`):
#guard Bv.bvudiv 5#8 0#8 == 0xff#8
#guard Bv.bvudiv 0#8 0#8 == 0xff#8
#guard Bv.bvurem 5#8 0#8 == 5#8
#guard Bv.bvudiv 13#8 5#8 == 2#8
#guard Bv.bvurem 13#8 5#8 == 3#8

-- Signed division/remainder by zero per SMT-LIB 2.6:
#guard Bv.bvsdiv 5#8 0#8 == 0xff#8
#guard Bv.bvsdiv (-5#8) 0#8 == 1#8
#guard Bv.bvsrem 5#8 0#8 == 5#8
#guard Bv.bvsrem (-5#8) 0#8 == (-5#8)
#guard Bv.bvsmod 5#8 0#8 == 5#8
#guard Bv.bvsmod (-5#8) 0#8 == (-5#8)

-- Bitwise, structural, conversions:
#guard Bv.bvcomp 7#4 7#4 == 1#1
#guard Bv.bvcomp 7#4 6#4 == 0#1
#guard Bv.bvxnor 0b1010#4 0b1100#4 == 0b1001#4
#guard Bv.bvconcat 0xA#4 0x5#4 == 0xA5#8
#guard Bv.bvextract 7 4 0xA5#8 == 0xA#4
#guard Bv.bvzeroExtend 4 0xF#4 == 0x0F#8
#guard Bv.bvsignExtend 4 0xF#4 == 0xFF#8
#guard Bv.bvrepeat 3 0b10#2 == 0b101010#6
#guard Bv.bvrotateLeft 1 0b1001#4 == 0b0011#4
#guard Bv.bvrotateRight 1 0b1001#4 == 0b1100#4
#guard Bv.ubvToInt 0xFF#8 == 255
#guard Bv.sbvToInt 0xFF#8 == -1
#guard Bv.intToBv 8 (-1) == 0xFF#8
#guard Bv.bvsize 0xFF#8 == 8

/-! ## 6. SMT-LIB 2.6 Axiom Verification Theorems -/

private theorem check_bvudiv_zero {w : Nat} (x : BitVec w) :
    Bv.bvudiv x (0#w) = BitVec.allOnes w :=
  Bv.bvudiv_zero x

private theorem check_bvurem_zero {w : Nat} (x : BitVec w) :
    Bv.bvurem x (0#w) = x :=
  Bv.bvurem_zero x

private theorem check_bvudiv_mul_add_bvurem {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    Bv.bvudiv x y * y + Bv.bvurem x y = x :=
  Bv.bvudiv_mul_add_bvurem x hy

private theorem check_bvsdiv_zero {w : Nat} (x : BitVec w) :
    Bv.bvsdiv x (0#w) = if x.slt 0#w = true then 1#w else BitVec.allOnes w :=
  Bv.bvsdiv_zero x

private theorem check_boute_div_mod {sig : Sig} (M : Model sig) (a b : Int) (hb : b ≠ 0) :
    b * Ints.intDiv M a b + Ints.intMod M a b = a ∧
    0 ≤ Ints.intMod M a b ∧ Ints.intMod M a b < Ints.intAbs b :=
  Ints.boute_div_mod_spec M a hb

private theorem check_select_store {α β : Type} (a : α → β) (i : α) (v : β) :
    Arrays.select (Arrays.store a i v) i = v :=
  Arrays.select_store a i v

private theorem check_select_store_ne {α β : Type} (a : α → β) {i j : α}
    (hij : i ≠ j) (v : β) :
    Arrays.select (Arrays.store a i v) j = Arrays.select a j :=
  Arrays.select_store_ne a hij v

private theorem check_arrays_ext_deqDiff {α β : Type} (hα : Nonempty α) {a b : α → β}
    (h : Arrays.select a (Arrays.deqDiff hα a b) = Arrays.select b (Arrays.deqDiff hα a b)) :
    a = b :=
  Arrays.eq_of_select_deqDiff hα h

private theorem check_rat_realField_axioms (p q : Rat) (hq : q ≠ 0) :
    (q * q⁻¹ = 1) ∧ ((0 : Rat) < 1) ∧ (p ≤ q ∨ q ≤ p) ∧
    ((RealField.floor q : Rat) ≤ q ∧ q < ((RealField.floor q + 1 : Int) : Rat)) :=
  ⟨RealField.rat_mul_inv_cancel hq,
   RealField.rat_zero_lt_one,
   RealField.rat_le_total p q,
   RealField.rat_floor_spec q⟩

private theorem check_real_toInt_spec {R : Type} [RealField R] (x : R) :
    Reals.realLe (Reals.toReal (Reals.toInt x)) x ∧
    Reals.realLt x (Reals.toReal (Reals.toInt x + 1)) :=
  Reals.toInt_spec x

private theorem check_uf_sym_cong {sig : Sig} (M : Model sig) (i : Fin sig.funs.length)
    {a b : M.Args (sig.funs.get i).args} (hab : a = b) :
    Uf.symApply M i a = Uf.symApply M i b :=
  Uf.sym_cong M i hab

private theorem check_core_bool_card (p q r : Prop) : ¬ Core.smtDistinct [p, q, r] :=
  Core.distinct_bool_three_false p q r

private theorem check_smtChar_surrogate : ∃ c : SmtChar, c.isSurrogate = true :=
  SmtChar.surrogate_witness

/-! ## 7. `#print axioms` Checks (`<= [propext, Classical.choice, Quot.sound]`) -/

#assert_std3 check_bvudiv_zero
#assert_std3 check_bvurem_zero
#assert_std3 check_bvudiv_mul_add_bvurem
#assert_std3 check_bvsdiv_zero
#assert_std3 check_boute_div_mod
#assert_std3 check_select_store
#assert_std3 check_select_store_ne
#assert_std3 check_arrays_ext_deqDiff
#assert_std3 check_rat_realField_axioms
#assert_std3 check_real_toInt_spec
#assert_std3 check_uf_sym_cong
#assert_std3 check_core_bool_card
#assert_std3 check_smtChar_surrogate

/-! ## 8. Programmatic `MetaM` Audits (`<= std3`, Zero Choice Pollution, Zero Compiler Imports) -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

private meta def checkNoChoice (targets : List Name) : MetaM Unit := do
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    if axs.contains ``Classical.choice then
      throwError "Computable definition {nm} is polluted with Classical.choice: {axs.toList}"

private meta def checkSmtLib2PureImports (smtMods : List Name) : MetaM Unit := do
  let env ← getEnv
  let isAllowed (m : Name) : Bool :=
    let s := m.toString
    !s.startsWith "LeanQbe" || s.startsWith "LeanQbe.T.Examples.Cpc.SmtLib2."
  for modName in smtMods do
    let some idx := env.getModuleIdx? modName
      | throwError "Missing module {modName} in environment"
    let modData := env.header.moduleData[idx.toNat]!
    for imp in modData.imports do
      if !isAllowed imp.module then
        throwError "SmtLib2 module {modName} has forbidden LeanQbe import {imp.module}"

#eval show MetaM Unit from do
  -- 1. Verify ALL key theorems and definitions across all 5 SmtLib2 modules are `<= std3`
  --    and `!isUnsafe`.
  checkAllowedAxioms
    [ ``SmtSort.wfB_iff_wf
    , ``SmtSort.wf_of_wireWfB
    , ``SmtSort.size_pos
    , ``FunSig.wfB_iff_wf
    , ``Sig.sortInScopeB_iff
    , ``Sig.wfB_iff_wf
    , ``RealField.isCharZero
    , ``RealField.ofInt_le_iff
    , ``RealField.ofInt_lt_iff
    , ``RealField.ofInt_inj
    , ``RealField.le_floor_iff
    , ``RealField.floor_lt_iff
    , ``RealField.floor_ofInt
    , ``RealField.floor_add_ofInt
    , ``RealField.isInt_iff_exists
    , ``RealField.ofRat_add
    , ``RealField.ofRat_mul
    , ``RealField.ofRat_inv
    , ``RealField.ofRat_div
    , ``RealField.ofRat_le_iff
    , ``RealField.ofRat_lt_iff
    , ``RealField.floor_ofRat
    , ``RealField.isInt_ofRat_iff
    , ``RealField.rat_ofRat_eq
    , ``RealField.rat_isInt_iff
    , ``RealField.rat_mul_inv_cancel
    , ``RealField.rat_zero_lt_one
    , ``RealField.rat_le_total
    , ``RealField.rat_floor_spec
    , ``SmtChar.ofNat?_eq_some_iff
    , ``SmtChar.ofChar_inj
    , ``SmtChar.toChar?_ofChar
    , ``SmtChar.ofChar?_toChar?
    , ``SmtChar.ofChar_not_surrogate
    , ``SmtChar.toChar?_none_of_surrogate
    , ``SmtChar.surrogate_witness
    , ``FunVal.apply_curry
    , ``FunVal.curry_uncurry
    , ``FunVal.apply_const
    , ``FunVal.ext
    , ``Value.nonempty
    , ``Value.bool_eq_true_or_false
    , ``Value.bool_eq_iff
    , ``Value.bool_card_two
    , ``Model.nonempty
    , ``Model.intDiv_mod_spec
    , ``Model.intMod_nonneg
    , ``Model.intMod_lt_natAbs
    , ``Model.intDiv_mod_unique
    , ``Model.realDiv_mul_cancel
    , ``Model.intDiv_zero_underspecified
    , ``Model.intMod_zero_underspecified
    , ``Model.realDiv_zero_underspecified
    , ``Core.not_not_eq
    , ``Core.xor_iff_ne
    , ``Core.xor_assoc
    , ``Core.ite_true
    , ``Core.ite_false
    , ``Core.ite_same
    , ``Core.ite_not
    , ``Core.ite_eq_iteProp
    , ``Core.andN_iff
    , ``Core.orN_iff
    , ``Core.eqChain_iff
    , ``Core.distinct_bool_three_false
    , ``Ints.boute_div_mod_spec
    , ``Ints.boute_div_mod_unique
    , ``Ints.intDiv_neg_right
    , ``Ints.intMod_neg_right
    , ``Ints.intDiv_zero
    , ``Ints.intMod_zero
    , ``Ints.intDivTotal_eq_ediv
    , ``Ints.intModTotal_eq_emod
    , ``Ints.intDivisible_iff_mod_zero
    , ``Ints.intLe_tight_of_lt
    , ``Ints.intPow2_add
    , ``Ints.intIsPow2_pow2
    , ``Reals.toInt_spec
    , ``Reals.toInt_toReal
    , ``Reals.toReal_inj
    , ``Reals.isInt_iff_exists
    , ``Reals.realDiv_mul_cancel
    , ``Reals.realAbs_nonneg
    , ``Reals.realAbs_neg
    , ``Reals.isInt_rat_iff
    , ``Bv.bvudiv_zero
    , ``Bv.bvurem_zero
    , ``Bv.bvudiv_of_ne_zero
    , ``Bv.bvudiv_mul_add_bvurem
    , ``Bv.bvurem_lt
    , ``Bv.bvudiv_one
    , ``Bv.bvurem_one
    , ``Bv.bvsdiv_zero
    , ``Bv.bvsrem_zero
    , ``Bv.bvsmod_zero
    , ``Bv.bvxnor_eq_smt_def
    , ``Bv.bvcomp_eq_one_iff
    , ``Bv.bvextract_whole
    , ``Bv.bvzeroExtend_zero
    , ``Bv.bvsignExtend_zero
    , ``Bv.bvult_zero_false
    , ``Bv.intToBv_ubvToInt
    , ``Bv.intToBv_sbvToInt
    , ``Arrays.select_store
    , ``Arrays.select_store_ne
    , ``Arrays.select_const
    , ``Arrays.array_ext
    , ``Arrays.store_same
    , ``Arrays.store_overwrite
    , ``Arrays.store_comm
    , ``Arrays.deqDiff_spec
    , ``Arrays.eq_of_select_deqDiff
    , ``Uf.cong
    , ``Uf.sym_cong
    , ``Uf.cong1
    , ``Uf.cong2
    , ``Uf.cong3
    , ``Uf.ext
    ]
  -- 2. Verify ZERO global `Classical.choice` pollution in computable definitions.
  checkNoChoice
    [ ``SmtSort.kindCode
    , ``SmtSort.wfB
    , ``SmtSort.wireWfB
    , ``SmtSort.depth
    , ``SmtSort.size
    , ``SmtSort.toString
    , ``SmtSort.tag
    , ``FunSig.wfB
    , ``Sig.sortInScopeB
    , ``Sig.wfB
    , ``RealField.fromNat
    , ``RealField.ofInt
    , ``RealField.ofRat
    , ``RealField.isInt
    , ``SmtChar.zero
    , ``SmtChar.isSurrogate
    , ``SmtChar.ofNat?
    , ``SmtChar.ofInt?
    , ``SmtChar.ofChar
    , ``SmtChar.ofChar?
    , ``SmtChar.toChar?
    , ``SmtChar.ofCharList?
    , ``Value
    , ``FunVal
    , ``FunVal.apply
    , ``FunVal.curry
    , ``FunVal.const
    , ``Value.nonempty
    , ``Value.defaultOf
    , ``Model.intDiv
    , ``Model.intMod
    , ``Model.symApply
    , ``Core.smtNot
    , ``Core.smtAnd
    , ``Core.smtOr
    , ``Core.smtXor
    , ``Core.smtImp
    , ``Core.smtEq
    , ``Core.smtIteProp
    , ``Core.smtAndN
    , ``Core.smtOrN
    , ``Core.smtEqChain
    , ``Core.smtDistinct
    , ``Core.smtPurify
    , ``Ints.intNeg
    , ``Ints.intAbs
    , ``Ints.intAdd
    , ``Ints.intSub
    , ``Ints.intMul
    , ``Ints.intDiv
    , ``Ints.intMod
    , ``Ints.intDivTotal
    , ``Ints.intModTotal
    , ``Ints.intPow2
    , ``Ints.intLog2
    , ``Reals.realNeg
    , ``Reals.realAdd
    , ``Reals.realSub
    , ``Reals.realMul
    , ``Reals.realDivTotal
    , ``Reals.toReal
    , ``Reals.toInt
    , ``Reals.isInt
    , ``Arrays.select
    , ``Arrays.constArray
    , ``Uf.apply
    , ``Uf.symApply
    ]
  -- 3. Verify ZERO LeanQbe compiler imports in all 5 SmtLib2 L0 modules.
  checkSmtLib2PureImports
    [ `LeanQbe.T.Examples.Cpc.SmtLib2.Sort
    , `LeanQbe.T.Examples.Cpc.SmtLib2.RealField
    , `LeanQbe.T.Examples.Cpc.SmtLib2.Value
    , `LeanQbe.T.Examples.Cpc.SmtLib2.Model
    , `LeanQbe.T.Examples.Cpc.SmtLib2.Ops
    ]

end

end LeanQbeTest.T.Cpc.SmtLib2Test
