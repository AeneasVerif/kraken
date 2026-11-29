/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Minimize.Spec
import LeanQbe.T.Examples.Kissat.Proof.Minimize.Helpers
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Logic.C0Step

/-!
# Shared Minimization Tactics, `FullMinMarkInv` Lemmas & `ShrinkBaseInv` Helpers

Purely structural minimization helpers over `Proof.Spec` (`FullMinTactics`, `fullMinMarkInv_*`,
`fullMinMark_entails`, `trailCount8`, `RsnCov`, `ShrinkResolved`, `ShrinkBaseInv`, and `bv8`
lemmas) consumed across `Proof.Minimize`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Minimize

open Std Std.Sat
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open Kraken.Bedrock2.Test

public section

/-! ## 1. BitVector Helper Lemmas & Scoped `FullMinTactics` -/

namespace FullMinTactics

@[scoped bv_c0] theorem bv_c0_lshr1_32 (x : BitVec 32) :
    (x >>> 1).toNat = x.toNat / 2 :=
  bv32_lshr_1 x

@[scoped bv_c0] theorem bv_c0_lshr1_64_ofNat (x : BitVec 64) :
    (x >>> (BitVec.toNat (1 : BitVec 64) % 64)).toNat = x.toNat / 2 :=
  bv64_lshr_1 x

@[scoped bv_c0] theorem bv_c0_zext8_32_zero (a : BitVec 8) :
    (a.setWidth 32 = 0#32) = (a = 0#8) :=
  propext (bv8_zext32_zero_iff a)

@[scoped bv_c0] theorem bv_c0_and8_zext32_zero (a b : BitVec 8) :
    (a.setWidth 32 &&& b.setWidth 32 = 0#32) = (a &&& b = 0#8) :=
  propext (bv8_and_zext32_zero_iff a b)

theorem ml_add32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.add i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val + b.val, ())) m := by simp [wp_let_add_eq, lift2]
theorem ml_add64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m =
      wp Γ Q X (k (a.val + b.val, ())) m := by simp [wp_let_add_eq, lift2]
theorem ml_sub32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.sub i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val - b.val, ())) m := by simp [wp_let_sub_eq, lift2]
theorem ml_sub64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m =
      wp Γ Q X (k (a.val - b.val, ())) m := by simp [wp_let_sub_eq, lift2]
theorem ml_mul64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m =
      wp Γ Q X (k (a.val * b.val, ())) m := by simp [wp_let_mul_eq, lift2]
theorem ml_shl64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m =
      wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m := by simp [wp_let_shl_eq, lift2]
theorem ml_lshr32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val >>> (b.val.toNat % 32), ())) m := by simp [wp_let_lshr_eq, lift2]
theorem ml_lshr64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m =
      wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m := by simp [wp_let_lshr_eq, lift2]
theorem ml_and32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.and i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val &&& b.val, ())) m := by simp [wp_let_and_eq, lift2]
theorem ml_or32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.or i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val ||| b.val, ())) m := by simp [wp_let_or_eq, lift2]
theorem ml_xor32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.xor i32) (a, b, ())) k) m =
      wp Γ Q X (k (a.val ^^^ b.val, ())) m := by simp [wp_let_xor_eq, lift2]
theorem ml_zext8_32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i8} {k m} :
    wp Γ Q X (.let_ (Op.mk (.zext 8 32) (a, ())) k) m =
      wp Γ Q X (k (a.val.setWidth 32, ())) m := by simp [wp_let_zext_eq]
theorem ml_zext8_64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i8} {k m} :
    wp Γ Q X (.let_ (Op.mk (.zext 8 64) (a, ())) k) m =
      wp Γ Q X (k (a.val.setWidth 64, ())) m := by simp [wp_let_zext_eq]
theorem ml_zext32_64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m =
      wp Γ Q X (k (a.val.setWidth 64, ())) m := by simp [wp_let_zext_eq]
theorem ml_sext32_64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m =
      wp Γ Q X (k (a.val.signExtend 64, ())) m := by simp [wp_let_sext_eq]
theorem ml_trunc32_8 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (a, ())) k) m =
      wp Γ Q X (k (a.val.setWidth 8, ())) m := by simp [wp_let_trunc_eq]
theorem ml_trunc64_32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m =
      wp Γ Q X (k (a.val.setWidth 32, ())) m := by simp [wp_let_trunc_eq]
theorem ml_ult32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val.ult b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ult_eq]
theorem ml_ule32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i32 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val.ule b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ule_eq]
theorem ml_ugt32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (b.val.ult a.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ugt_eq]
theorem ml_uge32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i32 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (b.val.ule a.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_uge_eq]
theorem ml_eq32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val == b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_eq_beq]
theorem ml_ne32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i32} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val != b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ne_bne]
theorem ml_ult64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val.ult b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ult_eq]
theorem ml_ule64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val.ule b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ule_eq]
theorem ml_ugt64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (b.val.ult a.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ugt_eq]
theorem ml_uge64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (b.val.ule a.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_uge_eq]
theorem ml_eq64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val == b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_eq_beq]
theorem ml_ne64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a b : Arg Val i64} {h} {k m} :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool h) (a, b, ())) k) m =
      wp Γ Q X (k (a.val != b.val, ())) m := by simp [wp_let_cmp_eq, liftCmp, evalBits_ne_bne]
theorem ml_copy_bool {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val .bool} {k m} :
    wp Γ Q X (.let_ (Op.mk (.copy .bool) (a, ())) k) m =
      wp Γ Q X (k (a.val, ())) m := by simp [wp_let_copy_eq]
theorem ml_copy8 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i8} {k m} :
    wp Γ Q X (.let_ (Op.mk (.copy i8) (a, ())) k) m =
      wp Γ Q X (k (a.val, ())) m := by simp [wp_let_copy_eq]
theorem ml_copy32 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.copy i32) (a, ())) k) m =
      wp Γ Q X (k (a.val, ())) m := by simp [wp_let_copy_eq]
theorem ml_copy64 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i64} {k m} :
    wp Γ Q X (.let_ (Op.mk (.copy i64) (a, ())) k) m =
      wp Γ Q X (k (a.val, ())) m := by simp [wp_let_copy_eq]
theorem ml_fst {α β : Type _} (a : α) (b : β) : (a, b).fst = a := rfl
theorem ml_snd {α β : Type _} (a : α) (b : β) : (a, b).snd = b := rfl
theorem ml_lshr32_imm1 {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (a, .imm 1, ())) k) m =
      wp Γ Q X (k (a.val >>> 1, ())) m := by simp [wp_let_lshr_eq, lift2]
theorem ml_lshr32_imm1' {Γ} {rs : List Ty} {Q : Post rs} {X} {a : Arg Val i32} {k m} :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (a, .imm 1#32, ())) k) m =
      wp Γ Q X (k (a.val >>> 1, ())) m := by simp [wp_let_lshr_eq, lift2]
theorem ml_jnz {Γ} {rs : List Ty} {Q : Post rs} {X} {c : Val .bool} {t e m} :
    wp Γ Q X (.jnz (.var c) t e) m =
      ((c = true → wp Γ Q X t m) ∧ (c = false → wp Γ Q X e m)) := rfl

scoped syntax "ml_jnz" : tactic
scoped macro_rules
  | `(tactic| ml_jnz) => `(tactic| rw [FullMinTactics.ml_jnz])

scoped syntax "ml_lets" : tactic
scoped macro_rules
  | `(tactic| ml_lets) => `(tactic| repeat (first
    | rw [ml_fst] | rw [ml_snd] | rw [ml_lshr32_imm1] | rw [ml_lshr32_imm1']
    | rw [ml_add32] | rw [ml_add64] | rw [ml_sub32] | rw [ml_sub64] | rw [ml_mul64]
    | rw [ml_shl64] | rw [ml_lshr32] | rw [ml_lshr64] | rw [ml_and32] | rw [ml_or32]
    | rw [ml_xor32] | rw [ml_zext8_32] | rw [ml_zext8_64] | rw [ml_zext32_64]
    | rw [ml_sext32_64] | rw [ml_trunc32_8] | rw [ml_trunc64_32]
    | rw [ml_ult32] | rw [ml_ule32] | rw [ml_ugt32] | rw [ml_uge32] | rw [ml_eq32] | rw [ml_ne32]
    | rw [ml_ult64] | rw [ml_ule64] | rw [ml_ugt64] | rw [ml_uge64] | rw [ml_eq64] | rw [ml_ne64]
    | rw [ml_copy_bool] | rw [ml_copy8] | rw [ml_copy32] | rw [ml_copy64]
    | rw [Arg.val_var] | rw [Arg.val_imm]))

@[scoped bv_c0] theorem bv_c0_lshr1_32_ofNat (x : BitVec 32) :
    (x >>> (BitVec.toNat (1 : BitVec 32) % 32)).toNat = x.toNat / 2 :=
  bv32_lshr_1 x

@[scoped bv_c0] theorem bv_c0_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)).toNat = 2 * x.toNat := by
  have h1 : BitVec.signExtend 64 (1 : BitVec 32) = (1 : BitVec 64) := rfl
  rw [h1]
  have hm : (1 : BitVec 64).toNat % 64 = 1 := rfl
  rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]; omega

@[scoped bv_c0] theorem bv_c0_shl1_add1_toNat {x : BitVec 64} (hx : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) + 1).toNat = 2 * x.toNat + 1 := by
  have hsh := bv_c0_shl1_toNat (x := x) (by omega)
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, hsh, h1, Nat.mod_eq_of_lt hx]

@[scoped bv_c0] theorem bv_c0_tw0 : BitVec.setWidth 8 (0 : BitVec 32) = 0#8 := rfl
@[scoped bv_c0] theorem bv_c0_tw2 : BitVec.setWidth 8 (2 : BitVec 32) = 2#8 := rfl
@[scoped bv_c0] theorem bv_c0_tw4 : BitVec.setWidth 8 (4 : BitVec 32) = 4#8 := rfl
@[scoped bv_c0] theorem bv_c0_tw8 : BitVec.setWidth 8 (8 : BitVec 32) = 8#8 := rfl
@[scoped bv_c0] theorem bv_c0_zext8_32_0 : BitVec.setWidth 32 0#8 = 0#32 := rfl
@[scoped bv_c0] theorem bv_c0_div2_mod64 (x : BitVec 32) : x.toNat / 2 % 2 ^ 64 = x.toNat / 2 :=
  Nat.mod_eq_of_lt (by have := x.isLt; omega)
@[scoped bv_c0] theorem bv_c0_lt_mod64 (x : BitVec 32) : x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (by have := x.isLt; omega)

scoped macro "ml_ld " lem:term : tactic =>
  `(tactic| (ml_lets; rw [LeanQbe.T.wp]; refine ⟨_, $lem, ?_⟩))

scoped macro "ml_st " m:ident ", " h:ident " := " lem:term : tactic =>
  `(tactic| ((ml_lets; apply LeanQbe.T.wp_store_sep; · exact $lem); intro $m:ident $h:ident))

end FullMinTactics

open FullArenaTactics
open scoped FullMinTactics

theorem bv8_c0_bit_ne0 {a : BitVec 8} {n : BitVec 32}
    (h : (a.setWidth 32 &&& (n.setWidth 8).setWidth 32 !=
      ((0 : BitVec 32).setWidth 8).setWidth 32) = true) :
    (a &&& n.setWidth 8) ≠ 0#8 := by
  have h0 : ((0 : BitVec 32).setWidth 8).setWidth 32 = (0#32 : BitVec 32) := rfl
  rw [h0] at h; c0_cond h; exact h

theorem bv8_c0_bit_eq0 {a : BitVec 8} {n : BitVec 32}
    (h : (a.setWidth 32 &&& (n.setWidth 8).setWidth 32 !=
      ((0 : BitVec 32).setWidth 8).setWidth 32) = false) :
    (a &&& n.setWidth 8) = 0#8 := by
  have h0 : ((0 : BitVec 32).setWidth 8).setWidth 32 = (0#32 : BitVec 32) := rfl
  rw [h0] at h; c0_cond h; exact h

theorem bv8_c0_and8_eq0 {a : BitVec 8}
    (h : (a.setWidth 32 &&& ((8 : BitVec 32).setWidth 8).setWidth 32 ==
      ((0 : BitVec 32).setWidth 8).setWidth 32) = true) : (a &&& 8#8) = 0#8 := by
  have h0 : ((0 : BitVec 32).setWidth 8).setWidth 32 = (0#32 : BitVec 32) := rfl
  have h8 : ((8 : BitVec 32).setWidth 8).setWidth 32 = (8#8).setWidth 32 := rfl
  rw [h0, h8] at h; c0_cond h; exact h

theorem bv8_c0_and8_ne0 {a : BitVec 8}
    (h : (a.setWidth 32 &&& ((8 : BitVec 32).setWidth 8).setWidth 32 ==
      ((0 : BitVec 32).setWidth 8).setWidth 32) = false) : (a &&& 8#8) ≠ 0#8 := by
  have h0 : ((0 : BitVec 32).setWidth 8).setWidth 32 = (0#32 : BitVec 32) := rfl
  have h8 : ((8 : BitVec 32).setWidth 8).setWidth 32 = (8#8).setWidth 32 := rfl
  rw [h0, h8] at h; c0_cond h; exact h


end

end LeanQbe.T.Examples.Kissat.Proof.Minimize
