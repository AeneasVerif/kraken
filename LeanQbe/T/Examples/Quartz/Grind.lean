/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist

/-!
# Scoped `grind` Automation Pack for Quartz (`Quartz.Grind`)

Provides `[scoped grind =]` / `[scoped grind hom]` packs for `QType.size`, `QType.sizeStruct`,
`QPath.plug`, `QPath.indices`, `WordOp.outWidth`, `QType.pack`, `QResetTree.toResetBits_length`,
`ResetSpec.toLatchResets_size`, `Bits.cast_apply`, `packBits`/`unpackBits`, `Array.ofFn` /
`Array.getD`, and `BitVec.getLsbD` distribution, plus the lightweight `quartz_bv_grind` tactic
macro (`<= std3`, `0` sorry, zero meta imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Grind

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Cec.Seq

public section

/-! ## 1. `QType.size` / `QType.sizeStruct` Equation Pack -/

@[scoped simp, scoped grind =] theorem qsize_bool : QType.bool.size = 1 := rfl
@[scoped simp, scoped grind =] theorem qsize_unit : QType.unit.size = 0 := rfl
@[scoped simp, scoped grind =] theorem qsize_bits (n : Nat) : (QType.bits n).size = n := rfl
@[scoped simp, scoped grind =] theorem qsize_pair (a b : QType) :
    (QType.pair a b).size = a.size + b.size := rfl
@[scoped simp, scoped grind =] theorem qsize_either (a b : QType) :
    (QType.either a b).size = 1 + max a.size b.size := rfl
@[scoped simp, scoped grind =] theorem qsize_struct (nm : String) (fs : QStruct) :
    (QType.struct nm fs).size = QType.sizeStruct fs := rfl
@[scoped simp, scoped grind =] theorem qsize_array (t : QType) (n : Nat) :
    (QType.array t n).size = t.size * n := rfl
@[scoped simp, scoped grind =] theorem qsizeStruct_nil : QType.sizeStruct [] = 0 := rfl
@[scoped simp, scoped grind =] theorem qsizeStruct_cons (nm : String) (t : QType) (rest : QStruct) :
    QType.sizeStruct ((nm, t) :: rest) = t.size + QType.sizeStruct rest := rfl

/-! ## 2. `QPath.plug` / `QPath.indices` Equation Pack -/

@[scoped simp, scoped grind =] theorem qplug_hole (t : QType) : QPath.hole.plug t = t := rfl
@[scoped simp, scoped grind =] theorem qplug_pairL (p : QPath) (r t : QType) :
    (QPath.pairL p r).plug t = .pair (p.plug t) r := rfl
@[scoped simp, scoped grind =] theorem qplug_pairR (l : QType) (p : QPath) (t : QType) :
    (QPath.pairR l p).plug t = .pair l (p.plug t) := rfl
@[scoped simp, scoped grind =] theorem qplug_struct (sn : String) (l : QStruct) (fn : String)
    (p : QPath) (r : QStruct) (t : QType) :
    (QPath.struct sn l fn p r).plug t = .struct sn (l ++ (fn, p.plug t) :: r) := rfl
@[scoped simp, scoped grind =] theorem qplug_array (n : Nat) (p : QPath) (iw : Nat) (t : QType) :
    (QPath.array n p iw).plug t = .array (p.plug t) n := rfl

@[scoped simp, scoped grind =] theorem qind_hole : QPath.hole.indices = .unit := rfl
@[scoped simp, scoped grind =] theorem qind_pairL (p : QPath) (r : QType) :
    (QPath.pairL p r).indices = p.indices := rfl
@[scoped simp, scoped grind =] theorem qind_pairR (l : QType) (p : QPath) :
    (QPath.pairR l p).indices = p.indices := rfl
@[scoped simp, scoped grind =] theorem qind_struct (sn : String) (l : QStruct) (fn : String)
    (p : QPath) (r : QStruct) : (QPath.struct sn l fn p r).indices = p.indices := rfl
@[scoped simp, scoped grind =] theorem qind_array (n : Nat) (p : QPath) (iw : Nat) :
    (QPath.array n p iw).indices = .pair (.bits iw) p.indices := rfl

/-! ## 3. `WordOp.outWidth` Equation Pack -/

@[scoped simp, scoped grind =] theorem outW_const (w : Nat) (v : BitVec w) :
    (WordOp.const w v).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_not (w a : Nat) : (WordOp.not w a).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_and (w a b : Nat) :
    (WordOp.and w a b).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_or (w a b : Nat) :
    (WordOp.or w a b).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_xor (w a b : Nat) :
    (WordOp.xor w a b).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_add (w a b : Nat) :
    (WordOp.add w a b).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_sub (w a b : Nat) :
    (WordOp.sub w a b).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_mul (w a b : Nat) :
    (WordOp.mul w a b).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_shl (w nw a s : Nat) :
    (WordOp.shl w nw a s).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_lshr (w nw a s : Nat) :
    (WordOp.lshr w nw a s).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_ashr (w nw a s : Nat) :
    (WordOp.ashr w nw a s).outWidth = w := rfl
@[scoped simp, scoped grind =] theorem outW_eq (w a b : Nat) :
    (WordOp.eq w a b).outWidth = 1 := rfl
@[scoped simp, scoped grind =] theorem outW_ult (w a b : Nat) :
    (WordOp.ult w a b).outWidth = 1 := rfl
@[scoped simp, scoped grind =] theorem outW_slt (w a b : Nat) :
    (WordOp.slt w a b).outWidth = 1 := rfl
@[scoped simp, scoped grind =] theorem outW_extract (aw lo len a : Nat) :
    (WordOp.extract aw lo len a).outWidth = len := rfl
@[scoped simp, scoped grind =] theorem outW_concat (w1 w2 hi lo : Nat) :
    (WordOp.concat w1 w2 hi lo).outWidth = w1 + w2 := rfl
@[scoped simp, scoped grind =] theorem outW_zext (aw w' a : Nat) :
    (WordOp.zext aw w' a).outWidth = w' := rfl
@[scoped simp, scoped grind =] theorem outW_sext (aw w' a : Nat) :
    (WordOp.sext aw w' a).outWidth = w' := rfl
@[scoped simp, scoped grind =] theorem outW_rep (ew n a : Nat) :
    (WordOp.rep ew n a).outWidth = ew * n := rfl
@[scoped simp, scoped grind =] theorem outW_ite (w c t f : Nat) :
    (WordOp.ite w c t f).outWidth = w := rfl

/-! ## 4. `QType.pack` / `QType.packStruct` Equation Pack -/

@[scoped simp, scoped grind =] theorem qpack_bool (v : BitVec 1) : QType.bool.pack v = v := rfl
@[scoped simp, scoped grind =] theorem qpack_unit (v : BitVec 0) : QType.unit.pack v = v := rfl
@[scoped simp, scoped grind =] theorem qpack_bits (n : Nat) (v : BitVec n) :
    (QType.bits n).pack v = v := rfl
@[scoped simp, scoped grind =] theorem qpack_pair (a b : QType) (x : a.interp) (y : b.interp) :
    (QType.pair a b).pack (x, y) = a.pack x ++ b.pack y := rfl
@[scoped simp, scoped grind =] theorem qpack_either_inl (a b : QType) (v : a.interp) :
    (QType.either a b).pack (Sum.inl v) = 0#1 ++ (a.pack v).setWidth (max a.size b.size) := rfl
@[scoped simp, scoped grind =] theorem qpack_either_inr (a b : QType) (v : b.interp) :
    (QType.either a b).pack (Sum.inr v) = 1#1 ++ (b.pack v).setWidth (max a.size b.size) := rfl
@[scoped simp, scoped grind =]
theorem qpack_struct (nm : String) (fs : QStruct) (v : QType.interpStruct fs) :
    (QType.struct nm fs).pack v = QType.packStruct fs v := rfl
@[scoped simp, scoped grind =]
theorem qpack_array (t : QType) (n : Nat) (v : QVec t.interp n) :
    (QType.array t n).pack v = QType.packArrayWith t.pack n v := rfl
@[scoped simp, scoped grind =]
theorem qpackStruct_cons (nm : String) (t : QType) (rest : QStruct)
    (v : t.interp) (vs : QType.interpStruct rest) :
    QType.packStruct ((nm, t) :: rest) (v, vs) = t.pack v ++ QType.packStruct rest vs := rfl

/-! ## 5. Scoped `grind` Rules for Resets, `Bits`, `packBits`, `Array`, and `BitVec.getLsbD` -/

attribute [scoped grind =]
  QResetTree.toResetBits_length
  QResetFields.toResetBits_length
  QResetArray.toResetBits_length
  bitsToResetBits_length
  ResetSpec.toLatchResets_size
  Bits.cast_apply
  Bits.cast_rfl
  Bits.cast_cast
  unpackBits_packBits
  packBits_unpackBits
  getLsbD_bitsToBitVec
  bv_extract_append_lo
  bv_extract_append_hi
  bv_append_extract_hi_lo
  bv_getLsbD_append_zero1
  bv_getLsbD_append_one1
  bv_extract_append_setWidth
  bv_tag_append_extract
  BitVec.getLsbD_append
  BitVec.getLsbD_extractLsb'
  BitVec.getLsbD_setWidth
  BitVec.getLsbD_signExtend
  BitVec.getLsbD_cast
  BitVec.getLsbD_zero
  BitVec.getLsbD_one
  BitVec.getLsbD_xor
  BitVec.getLsbD_shiftLeft
  BitVec.getLsbD_ofNat
  BitVec.msb_eq_getLsbD_last
  Fin.val_cast
  BitVec.setWidth_eq

attribute [scoped simp]
  array_getD_eq_getElem
  array_ofFn_getD_lt
  array_append_getD
  Bits.cast_apply
  Bits.cast_rfl
  Bits.cast_cast
  unpackBits_packBits
  packBits_unpackBits

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  rcases x with ⟨⟨v, hv⟩⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

@[scoped simp]
theorem bv1_beq_one_eq_getLsbD0 (x : BitVec 1) : (x == 1#1) = x.getLsbD 0 := by
  rcases bv1_cases x with rfl | rfl <;> rfl

@[scoped simp]
theorem bv1_beq_zero_eq_not_getLsbD0 (x : BitVec 1) : (x == 0#1) = !x.getLsbD 0 := by
  rcases bv1_cases x with rfl | rfl <;> rfl

/-! ## 6. Lightweight `quartz_bv_grind` Macro -/

/-- Closes `BitVec` / `Bits` bit-level extensionality goals using `BitVec.eq_of_getLsbD_eq`,
`BitVec.getLsbD` distribution, and `grind` (`<= std3`, zero meta imports). -/
macro "quartz_bv_grind" : tactic =>
  `(tactic| (
    try (apply BitVec.eq_of_getLsbD_eq; intro _i _hi)
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_cast,
      BitVec.getLsbD_zero, BitVec.getLsbD_one, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.msb_eq_getLsbD_last,
      getLsbD_bitsToBitVec]
    grind))

end

end LeanQbe.T.Examples.Quartz.Grind
