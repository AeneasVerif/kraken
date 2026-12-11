/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsCore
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
syntax "wa_step_straight" : tactic

macro_rules
  | `(tactic| wa_step_straight) => do
    let mkSimp (nm : Lean.Name) : Lean.TSyntax `Lean.Parser.Tactic.simpLemma :=
      let id : Lean.Ident := ⟨Lean.Syntax.ident .none default nm [.decl nm []]⟩
      ⟨Lean.Syntax.node .none ``Lean.Parser.Tactic.simpLemma #[.missing, .missing, id]⟩
    let tStr :=
      "wp_let_add_eq wp_let_sub_eq wp_let_mul_eq wp_let_and_eq wp_let_or_eq wp_let_xor_eq " ++
      "wp_let_shl_eq wp_let_lshr_eq wp_let_cmp_eq wp_let_select_eq wp_let_zext_eq " ++
      "wp_let_trunc_eq wp_load wp_jump wp_ret vals_nil vals_cons Arg.val_var Arg.val_imm " ++
      "Blocks.get_here Blocks.get_there Ty.hasFloat Ty.isFloatTree " ++
      "evalBits_eq_beq evalBits_ult_eq evalBits_ule_eq lift1 lift2 liftCmp shl_three"
    let rStr :=
      "cast_eq Bool.false_or Bool.or_false Bool.true_and Bool.and_true " ++
      "Bool.false_eq_true Bool.true_eq_false ite_true ite_false " ++
      "true_and and_true false_implies true_implies Option.some.injEq exists_eq_left' " ++
      "BitVec.reduceToNat Nat.reduceMod Nat.reduceLeDiff"
    let a1 := (tStr.splitOn " ").toArray.map fun s => mkSimp (`LeanQbe.T ++ s.toName)
    let a2 := (rStr.splitOn " ").toArray.map fun s => mkSimp s.toName
    let args := a1 ++ a2
    `(tactic| simp (config := { maxSteps := 600000 }) only [$args,*])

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
  rw [wp_jnz]; simp only [Arg.val_var, beq_iff_eq, beq_eq_false_iff_ne]; exact ⟨ht, he⟩

/-! ## 1. Bit-Packing Helpers -/

public theorem bv64_or_2mul_bit {w b : Nat} (hw : 2 * w + b < 2 ^ 64) (hb : b < 2) :
    (BitVec.ofNat 64 (2 * w) ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (2 * w + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hw),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)),
    Nat.mod_eq_of_lt hw]
  have hsh : 2 * w = w <<< 1 := by rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  rw [hsh, Nat.shiftLeft_add_eq_or_of_lt hb]

public theorem bv64_pack_shift {w nw kind : Nat}
    (hw : w < 2 ^ 24) (hnw : nw < 2 ^ 24) (hk : kind < 3) :
    ((BitVec.ofNat 64 w ||| BitVec.ofNat 64 (nw * 2 ^ 24)) |||
      BitVec.ofNat 64 (kind * 2 ^ 48)) =
      BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) := by
  have h24 : w + nw * 2 ^ 24 < (nw + 1) * 2 ^ 24 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (nw * 2 ^ 24)]; exact Nat.add_lt_add_right hw _
  have h1 : w + nw * 2 ^ 24 < 2 ^ 48 :=
    Nat.lt_of_lt_of_le h24 (Nat.mul_le_mul_right _ hnw)
  have hk2 : kind * 2 ^ 48 ≤ 2 * 2 ^ 48 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)
  have h2 : w + nw * 2 ^ 24 + kind * 2 ^ 48 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_of_lt_of_le h1 hk2) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h1) (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h2),
    Nat.mod_eq_of_lt h2]
  have hor1 : w ||| nw * 2 ^ 24 = w + nw * 2 ^ 24 := by
    rw [Nat.or_comm, show nw * 2 ^ 24 = nw <<< 24 by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hw, Nat.shiftLeft_eq, Nat.add_comm]
  rw [hor1, Nat.or_comm, show kind * 2 ^ 48 = kind <<< 48 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq, Nat.add_comm]

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
