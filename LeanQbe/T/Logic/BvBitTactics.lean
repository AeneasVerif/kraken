/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.BitVec
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Elab.Tactic

/-!
# Lightweight Arch-Neutral Bit-Level `BitVec` Extensionality Tactic (`BvBitTactics`)

Pure `BitVec` `*Tactics` leaf (zero `Mem`, `C0`, or ISA imports; `<= std3`, zero `bv_decide`)
providing:
* `@[bv_bit_simp]`: extensible simp attribute so downstream ISA modules can register target
  bit-slicing helpers (such as `BitVec.take`, `BitVec.drop`, `BitVec.replaceLow`).
* `bv_bit_grind` / `bv_bit_grind [extra, ...]`: reduces `BitVec` equalities via
  `BitVec.eq_of_getLsbD_eq`, normalizes `getLsbD` across `setWidth`, `zeroExtend`, `truncate`,
  `signExtend`, `extractLsb'`, `extractLsb`, `append`, `cast`, `shiftLeft`, `ushiftRight`,
  `sshiftRight`, `&&&`, `|||`, `^^^`, `~~~`, `0#w`, `allOnes`, `ofBool`, `msb`, power-of-2
  literals, and `@[bv_bit_simp]` rules, then closes boolean/index arithmetic via `grind`
  (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

register_simp_attr bv_bit_simp

theorem bv_getLsbD_ofNat_two_pow {w k i : Nat} :
    (BitVec.ofNat w (2 ^ k)).getLsbD i = (decide (i < w) && decide (i = k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst h; simp
  · have hne : i ≠ k := fun e => h e.symm
    simp [h, hne]

theorem bv_getLsbD_ofNat_two_pow_sub_one {w k i : Nat} :
    (BitVec.ofNat w (2 ^ k - 1)).getLsbD i = (decide (i < w) && decide (i < k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

macro "bv_bit_norm" : tactic =>
  `(tactic| simp only [
    bv_bit_simp,
    BitVec.zeroExtend_eq_setWidth,
    BitVec.truncate_eq_setWidth,
    LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth,
    BitVec.getLsbD_zero,
    BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ofBool,
    BitVec.getLsbD_and,
    BitVec.getLsbD_or,
    BitVec.getLsbD_xor,
    BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth,
    BitVec.getLsbD_signExtend,
    BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_extractLsb,
    BitVec.getLsbD_append,
    BitVec.getLsbD_cast,
    BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight,
    BitVec.msb_eq_getLsbD_last,
    bv_getLsbD_ofNat_two_pow,
    bv_getLsbD_ofNat_two_pow_sub_one])

macro "bv_bit_grind" : tactic =>
  `(tactic| (
    (try (apply BitVec.eq_of_getLsbD_eq; intro _ _))
    (try bv_bit_norm)
    grind))

macro "bv_bit_grind" "[" extra: Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try (apply BitVec.eq_of_getLsbD_eq; intro _ _))
    (try simp only [
      bv_bit_simp,
      BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth,
      LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth,
      BitVec.getLsbD_zero,
      BitVec.getLsbD_allOnes,
      BitVec.getLsbD_ofBool,
      BitVec.getLsbD_and,
      BitVec.getLsbD_or,
      BitVec.getLsbD_xor,
      BitVec.getLsbD_not,
      BitVec.getLsbD_setWidth,
      BitVec.getLsbD_signExtend,
      BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_extractLsb,
      BitVec.getLsbD_append,
      BitVec.getLsbD_cast,
      BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight,
      BitVec.msb_eq_getLsbD_last,
      bv_getLsbD_ofNat_two_pow,
      bv_getLsbD_ofNat_two_pow_sub_one,
      $extra,*])
    grind))

end

end LeanQbe.T
