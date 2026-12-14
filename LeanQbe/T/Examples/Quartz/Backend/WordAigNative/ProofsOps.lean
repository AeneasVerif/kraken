/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsCore
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
import LeanQbe.T.Logic.Rules

/-!
# Shared WP Tactic & Bit-Packing Helpers (`Quartz.Backend.WordAigNative.ProofsOps`)

Shared `wa_step_straight` tactic, branch-splitting lemmas (`wp_jnz_split`, `wp_jnz_eq_split`),
and bit-packing lemmas (`bv64_or_2mul_bit`, `bv64_pack_shift`) used by `ModProofsOps`,
`ModProofsGates`, and `ModProofs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-- Unfold straight-line `wp` (`let_`, `load`, `jump`, `ret`) and STOP at `jnz`/`group`/`call`. -/
syntax (name := tacticWa_step_straight) "wa_step_straight" : tactic

fc_recipe! waStepStraightR :=
  "simp (config := { maxSteps := 600000 }) only [\
    LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq, LeanQbe.T.wp_let_mul_eq, \
    LeanQbe.T.wp_let_and_eq, LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_xor_eq, \
    LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.wp_let_cmp_eq, \
    LeanQbe.T.wp_let_select_eq, LeanQbe.T.wp_let_zext_eq, LeanQbe.T.wp_let_trunc_eq, \
    LeanQbe.T.wp_load, LeanQbe.T.wp_jump, LeanQbe.T.wp_ret, LeanQbe.T.vals_nil, \
    LeanQbe.T.vals_cons, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, \
    LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there, LeanQbe.T.Ty.hasFloat, \
    LeanQbe.T.Ty.isFloatTree, LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ult_eq, \
    LeanQbe.T.evalBits_ule_eq, LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.liftCmp, \
    LeanQbe.T.shl_three, cast_eq, Bool.false_or, Bool.or_false, Bool.true_and, \
    Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, \
    true_and, and_true, false_implies, true_implies, Option.some.injEq, \
    exists_eq_left', BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff]"

end

meta section
open Lean Elab Tactic
@[tactic tacticWa_step_straight] public def evalWaStepStraight : Tactic := fun _ =>
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl
    (mkIdent `LeanQbe.T.Examples.Quartz.Backend.WordAigNative.waStepStraightR) #[]
end

public theorem bv32_ule_lit (a : UInt32) (n : Nat) (hn : n < 2 ^ 32) :
    a.toBitVec.ule (OfNat.ofNat n) = decide (a.toNat ≤ n) := by
  simp only [BitVec.ule, UInt32.toNat_toBitVec, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn]

public theorem rdU32At_congr {bs : List UInt8} {a b : Nat} (h : a = b) :
    rdU32At bs a = rdU32At bs b :=
  congrArg (rdU32At bs) h

public theorem wp_jnz_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs}
    (ht : c = true → wp Γ Q X t m) (he : c = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var c) t e) m := by
  rw [wp_jnz]; exact ⟨ht, he⟩

public theorem wp_jnz_eq_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X t m) (he : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var (a == b)) t e) m := by
  rw [wp_jnz]; exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

/-! ## 1. Bit-Packing Helpers -/

private theorem bv64_or_mul_pow2 {lo hi k : Nat} (hlo : lo < 2 ^ k)
    (hsum : lo + hi * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 lo ||| BitVec.ofNat 64 (hi * 2 ^ k)) =
      BitVec.ofNat 64 (lo + hi * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsum),
    Nat.mod_eq_of_lt hsum, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, Nat.add_comm]

public theorem bv64_or_2mul_bit {w b : Nat} (hw : 2 * w + b < 2 ^ 64) (hb : b < 2) :
    (BitVec.ofNat 64 (2 * w) ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (2 * w + b) := by
  have h1 : 2 * w = w * 2 ^ 1 := by rw [Nat.pow_one, Nat.mul_comm]
  rw [BitVec.or_comm, h1, Nat.add_comm]
  exact bv64_or_mul_pow2 hb (by rw [← h1, Nat.add_comm]; exact hw)

public theorem bv64_pack_shift {w nw kind : Nat}
    (hw : w < 2 ^ 24) (hnw : nw < 2 ^ 24) (hk : kind < 3) :
    ((BitVec.ofNat 64 w ||| BitVec.ofNat 64 (nw * 2 ^ 24)) |||
      BitVec.ofNat 64 (kind * 2 ^ 48)) =
      BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) := by
  have h1 : w + nw * 2 ^ 24 < 2 ^ 48 :=
    Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left hw _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hnw)
  have h2 : w + nw * 2 ^ 24 + kind * 2 ^ 48 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)))
      (by decide)
  rw [bv64_or_mul_pow2 hw (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2)]
  exact bv64_or_mul_pow2 h1 h2

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
