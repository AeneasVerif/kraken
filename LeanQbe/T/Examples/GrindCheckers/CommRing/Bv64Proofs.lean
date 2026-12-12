/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Prog
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.Bv64Proofs`: Profile A Polynomial Arithmetic WP Proofs

Proves (`<= std3`, `0` sorry):
* Workspace pointer & `Bv64Extends` preservation lemmas.
* `crp_bv64_copy_terms_wp`, `crp_bv64_scan_group_wp`, `crp_bv64_combine_wp`.
* `crp_bv64_op_neg_wp`, `crp_bv64_op_addsub_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Opaque Head-Only WP Steppers & Address Helpers -/

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [wp_let_sub_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

private theorem wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  wp_step_add_i64 (wp_mul_add hk)

private theorem wp_add2_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d e : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (e.val + (a.val + b.val + c.val) * d.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p1.1, c, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, d, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (e, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_step_add_i64 (wp_mul_add hk))

private theorem wp_add_sub_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b s c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val - s.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, s, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, c, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (d, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_step_sub_i64 (wp_mul_add hk))

private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

private theorem wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ugt_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X)
    (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

private theorem addr_mul8_var (p x : BitVec 64) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  Common.addr_mul8 p x x.toNat rfl

private theorem addr_add_mul8 (p a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    p + (a + b) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat)) :=
  Common.addr_mul8 p (a + b) _ (Common.bv64_add_toNat a b h)

private theorem addr_add2_mul8 (p a b c : BitVec 64)
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    p + (a + b + c) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat + c.toNat)) :=
  Common.addr_mul8 p (a + b + c) _ (bv64_add3_toNat a b c h)

private theorem addr_slot_sub (p : BitVec 64) (c k : Nat) (sp : BitVec 64)
    (hc : k ≤ c) (hcHi : c ≤ 256) (hspLo : k ≤ sp.toNat) (hspHi : sp.toNat ≤ 64) :
    p + (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8 =
      p + BitVec.ofNat 64 (8 * (c + (sp.toNat - k))) := by
  have h1 : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcHi (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hcHi hspHi) (by decide))]
  have h2 : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hc hcHi) (by decide))]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, hkNat]; omega)), h1, hkNat]
    omega
  exact Common.addr_mul8 p _ _ h2

private theorem sep2_1 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep2_1_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep2_2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep2_2_back {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep3_1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep3_2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep3_2_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep3_3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep3_3_back {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_1_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_1 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_1_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep5_2 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_4 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem bv64_sep_sort_split {P M1 M2 I1 I2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (M1 ⋆ M2) ⋆ I1 ⋆ I2 ⋆ R) m) : (P ⋆ M2 ⋆ I1 ⋆ I2 ⋆ (M1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_sep_sort_unsplit {P M1 M2 I1 I2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ M2 ⋆ I1 ⋆ I2 ⋆ (M1 ⋆ R)) m) : (P ⋆ (M1 ⋆ M2) ⋆ I1 ⋆ I2 ⋆ R) m :=
  sep_cast h (by ac_rfl)

/-! ## 1. Workspace Pointer & Array Helpers -/

export Common (bv64_mul8_div8 bv64_add_toNat bv64_add1_toNat
  bv64_add_mul8_div8 bv64_add3_mul8_div8)

public theorem bv64_slot_idx (c k : Nat) (sp : BitVec 64) (hc : c < 2000)
    (hk : k ≤ sp.toNat) (hsp : sp.toNat ≤ 64) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8#64).toNat / 8 = c + (sp.toNat - k) :=
  bv64_slot_idx_fast c k sp hc hk hsp

public theorem bv64_getElem_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 :=
  Common.getElem_eq_getD l 0#64 hi hij

public theorem bv64_take_set_ge (l : List (BitVec 64)) (n i : Nat) (v : BitVec 64) (h : n ≤ i) :
    (l.set i v).take n = l.take n :=
  Common.take_set_ge l n i v h

public theorem bv64_getD_set_self (l : List (BitVec 64)) (i : Nat) (v : BitVec 64)
    (hi : i < l.length) : (l.set i v).getD i 0#64 = v :=
  Common.getD_set_self l i v 0#64 hi

public theorem bv64_getD_set_ne (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64)
    (hne : i ≠ j) : (l.set i v).getD j 0#64 = l.getD j 0#64 :=
  Common.getD_set_ne l i j v 0#64 hne.symm

private theorem bv64_idx_lt {x n u len i : Nat}
    (hx : x + n ≤ u) (hi : i < n) (hl : len = u) : x + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi x) hx

private theorem bv64_add2_idx_lt {x y n u len i : Nat}
    (hx : x + y + n ≤ u) (hi : i < n) (hl : len = u) : x + y + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (x + y)) hx

private theorem bv64_le_of_add_le {a b u : Nat} (h : a + b ≤ u) : a ≤ u :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem bv64_eq_len_lt {a b u : Nat} (h : a < u) (he : b = u) : a < b := he ▸ h

private theorem bv64_eq_len_le {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

private theorem bv64_lt_pow58 {u k : Nat}
    (hu : 2048 + 8 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 59 := by
  omega

private theorem bv64_lt_2p64 {u k : Nat}
    (hu : 2048 + 8 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 64 :=
  Nat.lt_trans (bv64_lt_pow58 hu hk) (by decide)

private theorem bv64_eq_of_lt_succ_not_lt {u i : Nat}
    (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

private theorem bv64_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem bv64_set_lt {l : List (BitVec 64)} {i k : Nat} {v : BitVec 64}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem bv64_ptr_mul_step (k u : Nat) :
    8 * (2048 + k * u + u) = 8 * (2048 + (k + 1) * u) := by
  rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]

private theorem bv64_ptr_mul_kstep (k d u : Nat) :
    8 * (2048 + k * u + d * u) = 8 * (2048 + (k + d) * u) := by
  rw [Nat.add_assoc, Nat.add_mul]

/-- Canonical C0 pointer expressions for Profile A's 8 workspace arrays. -/
public abbrev bv64PtrPool (work : BitVec 64) : BitVec 64 := work + 2048 * 8
public abbrev bv64PtrTmon (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrPool work + 2 * unit * 8
public abbrev bv64PtrTcoef (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmon work unit + unit * 8
public abbrev bv64PtrTmpMon (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTcoef work unit + unit * 8
public abbrev bv64PtrTmpCoef (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmpMon work unit + unit * 8
public abbrev bv64PtrIx (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmpCoef work unit + unit * 8
public abbrev bv64PtrIx2 (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrIx work unit + unit * 8

private theorem bv64PtrPool_eq (work : BitVec 64) :
    bv64PtrPool work = work + BitVec.ofNat 64 (8 * 2048) := rfl

private theorem bv64PtrTmon_eq (work unit : BitVec 64) :
    bv64PtrTmon work unit = work + BitVec.ofNat 64 (8 * (2048 + 2 * unit.toNat)) := by
  dsimp only [bv64PtrTmon]; rw [bv64PtrPool_eq]
  exact bv64_ptr_add_k_unit work unit 2048 2

private theorem bv64PtrTcoef_eq (work unit : BitVec 64) :
    bv64PtrTcoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 3 * unit.toNat)) := by
  dsimp only [bv64PtrTcoef]; rw [bv64PtrTmon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 2 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 2 unit.toNat))

private theorem bv64PtrTmpMon_eq (work unit : BitVec 64) :
    bv64PtrTmpMon work unit = work + BitVec.ofNat 64 (8 * (2048 + 4 * unit.toNat)) := by
  dsimp only [bv64PtrTmpMon]; rw [bv64PtrTcoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 3 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 3 unit.toNat))

private theorem bv64PtrTmpCoef_eq (work unit : BitVec 64) :
    bv64PtrTmpCoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 5 * unit.toNat)) := by
  dsimp only [bv64PtrTmpCoef]; rw [bv64PtrTmpMon_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 4 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 4 unit.toNat))

private theorem bv64PtrIx_eq (work unit : BitVec 64) :
    bv64PtrIx work unit = work + BitVec.ofNat 64 (8 * (2048 + 6 * unit.toNat)) := by
  dsimp only [bv64PtrIx]; rw [bv64PtrTmpCoef_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 5 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 5 unit.toNat))

private theorem bv64PtrIx_from_tcoef (work unit : BitVec 64) :
    bv64PtrTcoef work unit + 3 * unit * 8 = bv64PtrIx work unit := by
  rw [bv64PtrTcoef_eq, bv64PtrIx_eq]
  exact (bv64_ptr_add_k_unit work unit (2048 + 3 * unit.toNat) 3).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_kstep 3 3 unit.toNat))

private theorem bv64PtrIx2_eq (work unit : BitVec 64) :
    bv64PtrIx2 work unit = work + BitVec.ofNat 64 (8 * (2048 + 7 * unit.toNat)) := by
  dsimp only [bv64PtrIx2]; rw [bv64PtrIx_eq]
  exact (bv64_ptr_add_unit work unit (2048 + 6 * unit.toNat)).trans
    (congrArg (work + BitVec.ofNat 64 ·) (bv64_ptr_mul_step 6 unit.toNat))

public theorem bv64WorkMem_to_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2 ⋆ R) m := by
  rcases (sep_iff.mp hm) with ⟨m1, m2, hdisj, hunion, hwm, hR⟩
  rcases hwm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩
  rw [← bv64PtrPool_eq work, ← bv64PtrTmon_eq work unit,
    ← bv64PtrTcoef_eq work unit, ← bv64PtrTmpMon_eq work unit,
    ← bv64PtrTmpCoef_eq work unit, ← bv64PtrIx_eq work unit,
    ← bv64PtrIx2_eq work unit] at hsep
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  have hcomb : ((array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hdisj, hunion, hsep, hR⟩
  exact sep_cast hcomb (by ac_rfl)

public theorem bv64WorkMem_of_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : hdr.length = 2048) (h2 : pool.length = 2 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : 64 ≤ unit.toNat) (h10 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  have hre : ((array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2) ⋆ R) m := sep_cast hsep (by ac_rfl)
  rcases (sep_iff.mp hre) with ⟨m1, m2, hdisj, hunion, hwm, hR⟩
  rw [bv64PtrPool_eq work, bv64PtrTmon_eq work unit,
    bv64PtrTcoef_eq work unit, bv64PtrTmpMon_eq work unit,
    bv64PtrTmpCoef_eq work unit, bv64PtrIx_eq work unit,
    bv64PtrIx2_eq work unit] at hwm
  exact sep_iff.mpr
    ⟨m1, m2, hdisj, hunion, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hwm⟩, hR⟩

/-! ### Targeted `Bv64WorkMem` Splitters (Folds Unused Regions into Opaque `Rrest`) -/

private theorem bv64WorkMem_split_hdr {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    2048 + 8 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let Rrest : Mem 64 → Prop :=
    array64 (bv64PtrPool work) pool ⋆ array64 (bv64PtrTmon work unit) tmon ⋆
    array64 (bv64PtrTcoef work unit) tcoef ⋆ array64 (bv64PtrTmpMon work unit) tmpMon ⋆
    array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆ array64 (bv64PtrIx work unit) ix ⋆
    array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h2, h3, h4, h10, Rrest, sep_cast hsep (by dsimp only [Rrest]; ac_rfl),
    fun _ _ hh' hm' => bv64WorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 h9 h10
      (sep_cast hm' (by dsimp only [Rrest]; ac_rfl))⟩

private theorem bv64WorkMem_split_tmc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
        (array64 (bv64PtrTmon work unit) tm' ⋆ array64 (bv64PtrTcoef work unit) tc' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr pool tm' tc' tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let Rrest : Mem 64 → Prop :=
    array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h3, h4, Rrest, sep_cast hsep (by dsimp only [Rrest]; ac_rfl),
    fun _ _ _ htm' htc' hm' => bv64WorkMem_of_sep h1 h2 htm' htc' h5 h6 h7 h8 h9 h10
      (sep_cast hm' (by dsimp only [Rrest]; ac_rfl))⟩

private theorem bv64WorkMem_split_scan {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ ix.length = unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
       array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆
       array64 (bv64PtrIx work unit) ix ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 →
        (array64 work hdr' ⋆ array64 (bv64PtrPool work) pool ⋆
         array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆
         array64 (bv64PtrIx work unit) ix ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let Rrest : Mem 64 → Prop :=
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h2, h3, h4, h7, h10, Rrest, sep_cast hsep (by dsimp only [Rrest]; ac_rfl),
    fun _ _ hh' hm' => bv64WorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 h9 h10
      (sep_cast hm' (by dsimp only [Rrest]; ac_rfl))⟩

private theorem bv64WorkMem_split_sort {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    pool.length = 2 * unit.toNat ∧ tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (bv64PtrPool work) pool ⋆ array64 (bv64PtrTmon work unit) tmon ⋆
       array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆ Rrest) m ∧
      ∀ ix' ix2' m', ix'.length = unit.toNat → ix2'.length = unit.toNat →
        (array64 (bv64PtrPool work) pool ⋆ array64 (bv64PtrTmon work unit) tmon ⋆
         array64 (bv64PtrIx work unit) ix' ⋆ array64 (bv64PtrIx2 work unit) ix2' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix' ix2' ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let Rrest : Mem 64 → Prop :=
    array64 work hdr ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆ R
  refine ⟨h2, h3, h4, h7, h8, h10, Rrest, sep_cast hsep (by dsimp only [Rrest]; ac_rfl),
    fun _ _ _ hi' hi2' hm' => bv64WorkMem_of_sep h1 h2 h3 h4 h5 h6 hi' hi2' h9 h10
      (sep_cast hm' (by dsimp only [Rrest]; ac_rfl))⟩

private theorem bv64WorkMem_split_hdr_tmp {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrTmpMon work unit) tmpMon ⋆
       array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆ Rrest) m ∧
      ∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
        (array64 work hdr ⋆ array64 (bv64PtrTmpMon work unit) tm' ⋆
         array64 (bv64PtrTmpCoef work unit) tc' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tm' tc' ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let Rrest : Mem 64 → Prop :=
    array64 (bv64PtrPool work) pool ⋆ array64 (bv64PtrTmon work unit) tmon ⋆
    array64 (bv64PtrTcoef work unit) tcoef ⋆ array64 (bv64PtrIx work unit) ix ⋆
    array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h5, h6, Rrest, sep_cast hsep (by dsimp only [Rrest]; ac_rfl),
    fun _ _ _ htm' htc' hm' => bv64WorkMem_of_sep h1 h2 h3 h4 htm' htc' h7 h8 h9 h10
      (sep_cast hm' (by dsimp only [Rrest]; ac_rfl))⟩

private theorem bv64WorkMem_split_copy {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆
       array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
       Rrest) m ∧
      ∀ tmon' tcoef' m', tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 (bv64PtrTmon work unit) tmon' ⋆ array64 (bv64PtrTcoef work unit) tcoef' ⋆
         array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
         Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr pool tmon' tcoef' tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let Rrest : Mem 64 → Prop :=
    array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
    array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h3, h4, h5, h6, Rrest, sep_cast hsep (by dsimp only [Rrest]; ac_rfl),
    fun _ _ _ htm' htc' hm' => bv64WorkMem_of_sep h1 h2 htm' htc' h5 h6 h7 h8 h9 h10
      (sep_cast hm' (by dsimp only [Rrest]; ac_rfl))⟩

/-! ## 2. `Bv64Extends` Preservation Lemmas -/

public theorem bv64Extends_refl (hdr pool tmon tcoef : List (BitVec 64)) :
    Bv64Extends hdr pool tmon tcoef hdr pool tmon tcoef :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, Nat.le_refl _,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem bv64Extends_trans {h1 p1 m1 c1 h2 p2 m2 c2 h3 p3 m3 c3 : List (BitVec 64)}
    (e12 : Bv64Extends h1 p1 m1 c1 h2 p2 m2 c2)
    (e23 : Bv64Extends h2 p2 m2 c2 h3 p3 m3 c3) :
    Bv64Extends h1 p1 m1 c1 h3 p3 m3 c3 := by
  rcases e12 with ⟨hm1, ht1, hp1, htm1, htc1, hnh1, hns1, hhy1, hst1⟩
  rcases e23 with ⟨hm2, ht2, hp2, htm2, htc2, hnh2, hns2, hhy2, hst2⟩
  refine ⟨Nat.le_trans hm1 hm2, Nat.le_trans ht1 ht2,
    take_prefix_trans hm1 hp1 hp2, take_prefix_trans ht1 htm1 htm2, take_prefix_trans ht1 htc1 htc2,
    hnh2.trans hnh1, Nat.le_trans hns1 hns2, ?_, ?_⟩
  · intro h hh
    have ⟨a1, b1⟩ := hhy1 h hh
    have ⟨a2, b2⟩ := hhy2 h (by rw [hnh1]; exact hh)
    exact ⟨a2.trans a1, b2.trans b1⟩
  · intro t ht
    have ⟨a1, b1⟩ := hst1 t ht
    have ⟨a2, b2⟩ := hst2 t (Nat.lt_of_lt_of_le ht hns1)
    exact ⟨a2.trans a1, b2.trans b1⟩

public theorem bv64Extends_polyDenA {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (_hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {base len : Nat} (hb : base + len ≤ (hdr.getD 1 0#64).toNat)
    (ctx : Context (BitVec 64)) :
    polyDenA ctx pool' (polySlice tmon' tcoef' base len) =
      polyDenA ctx pool (polySlice tmon tcoef base len) := by
  rcases hwf with ⟨_, _, _, htle, _, _, _, hmV, _, _, _⟩
  rcases hwf' with ⟨_, hmle', _, _, _, _, _, _, _, _, _⟩
  rcases hext with ⟨hm_le, _, hp_pref, htm_pref, htc_pref, _, _, _, _⟩
  have hbu : base + len ≤ unit := Nat.le_trans hb htle
  have hbtm : base + len ≤ tmon.length := bv64_eq_len_le hbu htmLen
  have hbtc : base + len ≤ tcoef.length := bv64_eq_len_le hbu htcLen
  rw [polySlice_prefix htm_pref htc_pref hb (bv64_eq_len_le htle htmLen)
    (bv64_eq_len_le htle htmLen') (bv64_eq_len_le htle htcLen) (bv64_eq_len_le htle htcLen')]
  have htv : TermsMonValid pool (hdr.getD 0 0#64).toNat (polySlice tmon tcoef base len) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tmon tcoef base len).length = len :=
      polySlice_length _ _ _ _ hbtm hbtc
    have hil : i < len := hlen ▸ hi
    have hbi_u : base + i < unit := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hil base) hbu
    have hbi_tm : base + i < tmon.length := bv64_eq_len_lt hbi_u htmLen
    rw [polySlice_getElem _ _ _ _ i hil hbtm hbtc, bv64_getElem_getD0 tmon hbi_tm rfl]
    exact hmV (base + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hil base) hb)
  exact (polyDenA_prefix ctx hp_pref hm_le (bv64_eq_len_le hmle' hpLen') htv).2

public theorem bv64Extends_hypDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {h : Nat} (hh : h < (hdr.getD 3 0#64).toNat) (ctx : Context (BitVec 64)) :
    bv64HypDen ctx hdr' pool' tmon' tcoef' h = bv64HypDen ctx hdr pool tmon tcoef h := by
  have ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.1 h hh
  have hbd := hwf.2.2.2.2.2.2.2.2.2.1 h hh
  unfold bv64HypDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

public theorem bv64Extends_stepDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {t : Nat} (ht : t < (hdr.getD 4 0#64).toNat) (ctx : Context (BitVec 64)) :
    bv64StepDen ctx hdr' pool' tmon' tcoef' t = bv64StepDen ctx hdr pool tmon tcoef t := by
  have ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2 t ht
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2 t ht
  unfold bv64StepDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

public theorem bv64Extends_stkDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {s : Nat} (hs : s < (hdr.getD 2 0#64).toNat)
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    (ctx : Context (BitVec 64)) :
    bv64StkDen ctx hdr' pool' tmon' tcoef' s = bv64StkDen ctx hdr pool tmon tcoef s := by
  have hbd := (hwf.2.2.2.2.2.2.2.2.1 s hs).1
  unfold bv64StkDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

/-! ## 3. `crp_bv64_copy_terms_wp`, `crp_bv64_scan_group_wp`, `crp_bv64_combine_wp` -/

private def CombineOutInvA (pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64))
    (base n i k : Nat) : Prop :=
  ∀ ctx : Context (BitVec 64),
    polyDenA ctx pool (polySlice tmpMon tmpCoef 0 k) +
      polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop i)) =
    polyDenA ctx pool (polySlice tmon tcoef base n)

private def CombineGrpInvA (pool tmon tcoef ixs : List (BitVec 64))
    (base n i j : Nat) (m0 sum : BitVec 64) : Prop :=
  ∀ ctx : Context (BitVec 64),
    sum * monWordsDen ctx (monSlice pool m0.toNat) +
      polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop j)) =
    polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop i))

private theorem bv64_combine_inner_step {pool tmon tcoef ixs : List (BitVec 64)}
    {base n i j : Nat} {m0 sum : BitVec 64}
    (hj : j < n) (hn : n ≤ ixs.length)
    (heq : monSlice pool (tmon.getD (base + (ixs[j]'(Nat.lt_of_lt_of_le hj hn)).toNat) 0#64).toNat =
      monSlice pool m0.toNat)
    (hinv : CombineGrpInvA pool tmon tcoef ixs base n i j m0 sum) :
    CombineGrpInvA pool tmon tcoef ixs base n i (j + 1) m0
      (sum + tcoef.getD (base + (ixs[j]'(Nat.lt_of_lt_of_le hj hn)).toNat) 0#64) := by
  intro ctx
  have h0 := hinv ctx
  rw [gatherTerms_drop_cons tmon tcoef ixs base n j hj hn] at h0
  simp only [polyDenA, heq] at h0
  rw [Semiring.right_distrib, BitVec.add_assoc, h0]

private theorem bv64_combine_outer_skip {pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64)}
    {base n i j k : Nat} {m0 : BitVec 64}
    (hout : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n i k)
    (hgrp : CombineGrpInvA pool tmon tcoef ixs base n i j m0 0#64) :
    CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n j k := by
  intro ctx
  have h1 := hout ctx
  have h2 := hgrp ctx
  simp only [BitVec.zero_mul, BitVec.zero_add] at h2
  rw [h2, h1]

private theorem bv64_combine_outer_emit {pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64)}
    {base n i j k : Nat} {m0 sum : BitVec 64}
    (hk : k < tmpMon.length) (hkc : k < tmpCoef.length)
    (hout : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n i k)
    (hgrp : CombineGrpInvA pool tmon tcoef ixs base n i j m0 sum) :
    CombineOutInvA pool tmon tcoef (tmpMon.set k m0) (tmpCoef.set k sum) ixs base n j (k + 1) := by
  intro ctx
  have h1 := hout ctx
  have h2 := hgrp ctx
  have hkm : k + 1 ≤ (tmpMon.set k m0).length := by rw [List.length_set]; exact hk
  have hkcm : k + 1 ≤ (tmpCoef.set k sum).length := by rw [List.length_set]; exact hkc
  have hps : polySlice (tmpMon.set k m0) (tmpCoef.set k sum) 0 (k + 1) =
      polySlice tmpMon tmpCoef 0 k ++ [(m0, sum)] := by
    have hs := polySlice_succ (tmpMon.set k m0) (tmpCoef.set k sum) 0 k
      (by rw [Nat.zero_add]; exact hkm) (by rw [Nat.zero_add]; exact hkcm)
    simp only [Nat.zero_add, List.getElem_set_self (bv64_len_set rfl ▸ hk),
      List.getElem_set_self (bv64_len_set rfl ▸ hkc)] at hs
    rw [hs, polySlice_prefix (bv64_take_set_ge tmpMon k k m0 (Nat.le_refl _))
      (bv64_take_set_ge tmpCoef k k sum (Nat.le_refl _)) (by rw [Nat.zero_add]; exact Nat.le_refl k)
      (Nat.le_of_lt hk) (Nat.le_of_lt hkm) (Nat.le_of_lt hkc) (Nat.le_of_lt hkcm)]
  rw [hps, polyDenA_append]
  simp only [polyDenA]
  rw [BitVec.add_zero, BitVec.add_assoc, h2, h1]

private theorem bv64_copy_terms_step
    {tms tmps tcs tmpcs tms' tcs' : List (BitVec 64)}
    {base k t : BitVec 64}
    (htm'L : tms'.length = tms.length) (htc'L : tcs'.length = tcs.length)
    (htm59 : tms.length < 2 ^ 59)
    (hbktm : base.toNat + k.toNat ≤ tms.length)
    (hbktc : base.toNat + k.toNat ≤ tcs.length)
    (htlt : t.toNat < k.toNat)
    (htmpref : tms'.take base.toNat = tms.take base.toNat)
    (htcpref : tcs'.take base.toNat = tcs.take base.toNat)
    (htmcopy : (tms'.drop base.toNat).take t.toNat = tmps.take t.toNat)
    (htccopy : (tcs'.drop base.toNat).take t.toNat = tmpcs.take t.toNat)
    (hv1 : t.toNat < tmps.length) (hv2 : t.toNat < tmpcs.length) :
    (tms'.set (base.toNat + t.toNat) (tmps[t.toNat]'hv1)).length = tms.length ∧
    (tcs'.set (base.toNat + t.toNat) (tmpcs[t.toNat]'hv2)).length = tcs.length ∧
    (t + 1).toNat ≤ k.toNat ∧
    (tms'.set (base.toNat + t.toNat) (tmps[t.toNat]'hv1)).take base.toNat = tms.take base.toNat ∧
    (tcs'.set (base.toNat + t.toNat) (tmpcs[t.toNat]'hv2)).take base.toNat = tcs.take base.toNat ∧
    ((tms'.set (base.toNat + t.toNat) (tmps[t.toNat]'hv1)).drop base.toNat).take (t + 1).toNat =
      tmps.take (t + 1).toNat ∧
    ((tcs'.set (base.toNat + t.toNat) (tmpcs[t.toNat]'hv2)).drop base.toNat).take (t + 1).toNat =
      tmpcs.take (t + 1).toNat := by
  have ht1 : (t + 1).toNat = t.toNat + 1 :=
    bv64_add1_toNat t (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt htlt)
      (Nat.le_trans (Nat.le_add_left k.toNat base.toNat) hbktm)) (Nat.lt_trans htm59 (by decide)))
  refine ⟨by rw [List.length_set, htm'L], by rw [List.length_set, htc'L],
    ht1 ▸ Nat.succ_le_of_lt htlt,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref, ?_, ?_⟩
  · rw [ht1]
    exact copy_step_slice tms' tmps base.toNat t.toNat (bv64_idx_lt hbktm htlt htm'L) hv1 htmcopy
  · rw [ht1]
    exact copy_step_slice tcs' tmpcs base.toNat t.toNat (bv64_idx_lt hbktc htlt htc'L) hv2 htccopy

/-- `crp_bv64_copy_terms` satisfies `bv64CopyTermsSpec`. -/
public theorem crp_bv64_copy_terms_wp (Γ : Env) :
    ∀ xs m Q X, bv64CopyTermsSpec xs m Q X → Func.wp Γ crp_bv64_copy_terms_body xs m Q X := by
  rintro ⟨(tmon : BitVec 64), (tcoef : BitVec 64), (tmpMon : BitVec 64), (tmpCoef : BitVec 64),
    (base : BitVec 64), (k : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨tms, tcs, tmps, tmpcs, R, hsep, htm59, _htc59, _htmp59, _htmpc59,
     hbktm, hbktc, hktmp, hktmpc, hQ⟩
  unfold Func.wp crp_bv64_copy_terms_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) ml =>
      ∃ (tms' tcs' : List (BitVec 64)),
        tms'.length = tms.length ∧ tcs'.length = tcs.length ∧
        (array64 tmon tms' ⋆ array64 tcoef tcs' ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
          ml ∧
        t.toNat ≤ k.toNat ∧
        tms'.take base.toNat = tms.take base.toNat ∧
        tcs'.take base.toNat = tcs.take base.toNat ∧
        (tms'.drop base.toNat).take t.toNat = tmps.take t.toNat ∧
        (tcs'.drop base.toNat).take t.toNat = tmpcs.take t.toNat)
    (fun (t, ()) _ => k.toNat - t.toNat)
    (fun J hJ => ?_) (fun J ((t : BitVec 64), ()) ml ht_inv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨tms, tcs, rfl, rfl, hsep, Nat.zero_le _, rfl, rfl,
      by rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero],
      by rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero]⟩
  · rcases ht_inv with ⟨tms', tcs', htm'L, htc'L, hml, htle, htmpref, htcpref, htmcopy, htccopy⟩
    clear hsep; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun htlt => ?_) fun htge => ?_
    · dsimp only [Arg.val] at htlt
      have htTmp : t.toNat < tmps.length := Nat.lt_of_lt_of_le htlt hktmp
      have htTmpc : t.toNat < tmpcs.length := Nat.lt_of_lt_of_le htlt hktmpc
      have hbtTm : base.toNat + t.toNat < tms'.length := bv64_idx_lt hbktm htlt htm'L
      have hbtTc : base.toNat + t.toNat < tcs'.length := bv64_idx_lt hbktc htlt htc'L
      have hbt64 : base.toNat + t.toNat < 2 ^ 64 := by omega
      refine wp_add_mul_add (wp_mul_add
        (wp_load_array64 (addr_mul8_var tmpMon t) htTmp (sep4_3 hml) ?_))
      refine wp_store_array64 (addr_add_mul8 tmon base t hbt64) hbtTm (sep4_1 hml)
        fun m1 hm1 => ?_
      refine wp_add_mul_add (wp_mul_add
        (wp_load_array64 (addr_mul8_var tmpCoef t) htTmpc (sep4_4 (sep4_1_back hm1)) ?_))
      refine wp_store_array64 (addr_add_mul8 tcoef base t hbt64) hbtTc (sep4_2 (sep4_1_back hm1))
        fun m2 hm2 => ?_
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hst := bv64_copy_terms_step htm'L htc'L htm59 hbktm hbktc htlt
        htmpref htcpref htmcopy htccopy htTmp htTmpc
      exact ih (t + 1, ()) m2 (bv64_dec_measure htlt)
        ⟨_, _, hst.1, hst.2.1, sep4_2_back hm2,
         hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
    · dsimp only [Arg.val] at htge
      rw [wp_ret]
      have hteq : t.toNat = k.toNat := Nat.le_antisymm htle htge
      rw [hteq] at htmcopy htccopy
      exact hQ tms' tcs' ml htm'L htc'L hml htmpref htcpref htmcopy htccopy

/-- `crp_bv64_scan_group` satisfies `bv64ScanGroupSpec`. -/
public theorem crp_bv64_scan_group_wp (Γ : Env) (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, bv64ScanGroupSpec xs m Q X → Func.wp Γ crp_bv64_scan_group_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64),
    (i : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, mtop, R, hm, _hmtop, hbn, hilt,
      hixBnd, hmonV, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, hixL, hu58, Rrest, hsep, hre⟩ := bv64WorkMem_split_scan hm
  clear hm
  have hnu : n.toNat ≤ unit.toNat := Nat.le_trans (Nat.le_add_left n.toNat base.toNat) hbn
  have hiu_ix : i.toNat < ix.length := hixL ▸ Nat.lt_of_lt_of_le hilt hnu
  have hn_ix : n.toNat ≤ ix.length := hixL ▸ hnu
  have huLt64 : unit.toNat < 2 ^ 64 := bv64_lt_2p64 hu58 (Nat.le_refl _)
  have hin58 : n.toNat < 2 ^ 64 := bv64_lt_2p64 hu58 hnu
  have hidx0 : (ix[i.toNat]'hiu_ix).toNat < n.toNat := by
    rw [bv64_getElem_getD0 ix hiu_ix rfl]; exact hixBnd i.toNat hilt
  have hbi0U : base.toNat + (ix[i.toNat]'hiu_ix).toNat < unit.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx0 _) hbn
  have hbi064 : base.toNat + (ix[i.toNat]'hiu_ix).toNat < 2 ^ 64 := Nat.lt_trans hbi0U huLt64
  have hbi0_tm : base.toNat + (ix[i.toNat]'hiu_ix).toNat < tmon.length := htmL ▸ hbi0U
  have hbi0_tc : base.toNat + (ix[i.toNat]'hiu_ix).toNat < tcoef.length := htcL ▸ hbi0U
  unfold Func.wp crp_bv64_scan_group_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64 (wp_mul_add ?_)))))
  refine wp_mul_add (wp_load_array64
    (by dsimp only [Arg.val]; rw [bv64PtrIx_from_tcoef]; exact addr_mul8_var _ i)
    hiu_ix (sep5_5 hsep) ?_)
  refine wp_add_mul_add (wp_load_array64
    (addr_add_mul8 (bv64PtrTmon work unit) base (ix[i.toNat]'hiu_ix) hbi064)
    hbi0_tm (sep5_3 hsep) ?_)
  refine wp_add_mul_add (wp_load_array64
    (addr_add_mul8 (bv64PtrTcoef work unit) base (ix[i.toNat]'hiu_ix) hbi064)
    hbi0_tc (sep5_4 hsep) ?_)
  refine wp_step_add_i64 ?_
  have hm0V : MonValid pool mtop (tmon[base.toNat + (ix[i.toNat]'hiu_ix).toNat]'hbi0_tm).toNat := by
    rw [bv64_getElem_getD0 tmon hbi0_tm rfl]; exact hmonV _ hidx0
  have hgrp0 : CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat (i.toNat + 1)
      (tmon[base.toNat + (ix[i.toNat]'hiu_ix).toNat]'hbi0_tm)
      (tcoef[base.toNat + (ix[i.toNat]'hiu_ix).toNat]'hbi0_tc) := by
    intro ctx
    rw [gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat i.toNat hilt hn_ix]
    simp only [polyDenA]
    rw [bv64_getElem_getD0 tmon hbi0_tm rfl, bv64_getElem_getD0 tcoef hbi0_tc rfl]
  generalize hm0G : tmon[base.toNat + (ix[i.toNat]'hiu_ix).toNat]'hbi0_tm = m0 at hm0V hgrp0 ⊢
  generalize hs0G : tcoef[base.toNat + (ix[i.toNat]'hiu_ix).toNat]'hbi0_tc = sum0 at hgrp0 ⊢
  clear hm0G hs0G
  refine wp_join_group (ts := [i64, i64])
    (fun (sum, j, ()) mlj =>
      mlj = mem ∧ i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
      CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
    (fun _ ((sum : BitVec 64), (j : BitVec 64), ()) mlj hj_exit => ?_)
    (fun Jexit hJexit => ?_)
  · rcases hj_exit with ⟨hmlj, hij, hjn, hgrp⟩; subst mlj
    dsimp only [Blocks.get_here]
    have hh14 : 14 < hdr.length := hhL ▸ by decide
    have hh15 : 15 < hdr.length := hhL ▸ by decide
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 14) hh14
      (sep5_1 hsep) fun m1 hm1 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 15) (bv64_set_lt hh15)
      hm1 fun m2 hm2 => ?_)
    rw [wp_ret]; dsimp only [Arg.val] at hm2
    have hwm' := hre _ m2 (bv64_len_set (bv64_len_set hhL)) (sep5_1_back hm2)
    refine hQ j ((hdr.set 14 m0).set 15 sum) m2 hwm'
      (fun u hu14 hu15 => by
        rw [bv64_getD_set_ne _ _ _ _ hu15.symm, bv64_getD_set_ne _ _ _ _ hu14.symm])
      hij hjn
      (by rw [bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ hh14]; exact hm0V)
      (fun ctx => by
        rw [bv64_getD_set_self _ _ _ (bv64_set_lt hh15),
          bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ hh14]
        exact hgrp ctx)
  · refine wp_loop_inv (ts := [i64, i64])
      (fun (sum, j, ()) mlj =>
        mlj = mem ∧ i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
        CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
      (fun (_, j, ()) _ => n.toNat - j.toNat)
      (fun J2 hJ2 => ?_) (fun J2 ((sum : BitVec 64), (j : BitVec 64), ()) mlj hj_inv ih2 => ?_)
    · rw [wp_jump]; dsimp only [vals, Arg.val]
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hilt) hin58)
      exact hJ2 _ mem ⟨rfl, hi1 ▸ Nat.lt_succ_self _, hi1 ▸ Nat.succ_le_of_lt hilt, hi1 ▸ hgrp0⟩
    · rcases hj_inv with ⟨hmlj, hij, hjn, hgrp⟩; subst mlj
      dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hjlt => ?_) fun _ => ?_
      · dsimp only [Arg.val] at hjlt
        have hj_ix : j.toNat < ix.length := hixL ▸ Nat.lt_of_lt_of_le hjlt hnu
        have hidxj : (ix[j.toNat]'hj_ix).toNat < n.toNat := by
          rw [bv64_getElem_getD0 ix hj_ix rfl]; exact hixBnd j.toNat hjlt
        have hbjU : base.toNat + (ix[j.toNat]'hj_ix).toNat < unit.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidxj _) hbn
        have hbj64 : base.toNat + (ix[j.toNat]'hj_ix).toNat < 2 ^ 64 := Nat.lt_trans hbjU huLt64
        have hbj_tm : base.toNat + (ix[j.toNat]'hj_ix).toNat < tmon.length := htmL ▸ hbjU
        have hbj_tc : base.toNat + (ix[j.toNat]'hj_ix).toNat < tcoef.length := htcL ▸ hbjU
        refine wp_mul_add (wp_load_array64
          (by dsimp only [Arg.val]; rw [bv64PtrIx_from_tcoef]; exact addr_mul8_var _ j)
          hj_ix (sep5_5 hsep) ?_)
        refine wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (bv64PtrTmon work unit) base (ix[j.toNat]'hj_ix) hbj64)
          hbj_tm (sep5_3 hsep) ?_)
        have hmjV : MonValid pool mtop
            (tmon[base.toNat + (ix[j.toNat]'hj_ix).toNat]'hbj_tm).toNat := by
          rw [bv64_getElem_getD0 tmon hbj_tm rfl]; exact hmonV _ hidxj
        refine call_step hCmp
          (bv64PtrPool work, tmon[base.toNat + (ix[j.toNat]'hj_ix).toNat]'hbj_tm, m0, ())
          ⟨pool, mtop, _, sep5_2 hsep, by rw [hpL]; omega, hmjV, hm0V, fun cmp hcmp => ?_⟩
        dsimp only
        refine wp_step_sext32_64 (wp_jnz_ne
          (fun _ => by rw [wp_jump]; exact hJexit (sum, j, ()) mem ⟨rfl, hij, hjn, hgrp⟩)
          fun hcmp0 => ?_)
        dsimp only [Arg.val] at hcmp0
        refine wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (bv64PtrTcoef work unit) base (ix[j.toNat]'hj_ix) hbj64)
          hbj_tc (sep5_4 hsep) ?_)
        refine wp_step_add_i64 (wp_step_add_i64 ?_)
        rw [wp_jump]; dsimp only [vals, Arg.val]
        have heqSlice : monSlice pool
            (tmon.getD (base.toNat + (ix[j.toNat]'hj_ix).toNat) 0#64).toNat =
            monSlice pool m0.toNat := by
          have h0 := hcmp hcmp0; rwa [bv64_getElem_getD0 tmon hbj_tm rfl] at h0
        have htcEq : tcoef[base.toNat + (ix[j.toNat]'hj_ix).toNat]'hbj_tc =
            tcoef.getD (base.toNat + (ix[j.toNat]'hj_ix).toNat) 0#64 :=
          bv64_getElem_getD0 tcoef hbj_tc rfl
        have hj1 : (j + 1).toNat = j.toNat + 1 :=
          bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) hin58)
        refine ih2 (sum + tcoef[base.toNat + (ix[j.toNat]'hj_ix).toNat]'hbj_tc, j + 1, ()) mem
          (bv64_dec_measure hjlt)
          ⟨rfl, hj1 ▸ Nat.lt_succ_of_lt hij, hj1 ▸ Nat.succ_le_of_lt hjlt, ?_⟩
        rw [hj1, htcEq]
        exact bv64_combine_inner_step hjlt hn_ix heqSlice hgrp
      · rw [wp_jump]; exact hJexit (sum, j, ()) mem ⟨rfl, hij, hjn, hgrp⟩

/-- `crp_bv64_combine` satisfies `bv64CombineSpec`. -/
public theorem crp_bv64_combine_wp (Γ : Env)
    (hSort : Γ.Has "crp_sort_ix" sortIxSpec)
    (hScan : Γ.Has "crp_bv64_scan_group" bv64ScanGroupSpec)
    (hCopy : Γ.Has "crp_bv64_copy_terms" bv64CopyTermsSpec) :
    ∀ xs m Q X, bv64CombineSpec xs m Q X → Func.wp Γ crp_bv64_combine_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, mtop, R, hm, hmtop, hbn, hmonV, hQ⟩
  unfold Func.wp crp_bv64_combine_body; dsimp only [op1, op2]
  refine wp_jnz_eq (fun hn0B => ?_) fun _ => ?_
  · rw [wp_ret]; dsimp only [Arg.val] at hn0B
    have hn0 : n.toNat = 0 := by rw [hn0B]; rfl
    exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun _ _ _ => rfl)
      (Nat.zero_le _) rfl rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun ctx => by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, hn0, polySlice_zero, polyDenA])
  · obtain ⟨hpL, htmL, htcL, hixL, hix2L, hu58, Rsort, hsepS, hreS⟩ := bv64WorkMem_split_sort hm
    clear hm
    have hnu : n.toNat ≤ unit.toNat := Nat.le_trans (Nat.le_add_left n.toNat base.toNat) hbn
    have huLt64 : unit.toNat < 2 ^ 64 := bv64_lt_2p64 hu58 (Nat.le_refl _)
    refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_mul_add
      (wp_mul_add (wp_mul_add (wp_mul_add (wp_mul_add ?_))))))))
    have hspT := array64_split (bv64PtrTmon work unit) tmon base.toNat
      (htmL ▸ bv64_le_of_add_le hbn) (by rw [htmL]; omega)
    have hptrT : bv64PtrTmon work unit + base * 8 =
        bv64PtrTmon work unit + BitVec.ofNat 64 (8 * base.toNat) := addr_mul8_var _ base
    have hsortM : (array64 (bv64PtrPool work) pool ⋆
        array64 (bv64PtrTmon work unit + base * 8) (tmon.drop base.toNat) ⋆
        array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆
        (array64 (bv64PtrTmon work unit) (tmon.take base.toNat) ⋆ Rsort)) mem := by
      rw [hptrT]; rw [hspT] at hsepS; exact bv64_sep_sort_split hsepS
    clear hsepS
    refine call_step hSort
      (bv64PtrPool work, bv64PtrTmon work unit + base * 8,
       bv64PtrIx work unit, bv64PtrIx2 work unit, n, ())
      ⟨pool, tmon.drop base.toNat, ix, ix2, mtop, _, hsortM,
       by rw [hpL]; omega, by rw [List.length_drop, htmL]; omega,
       by rw [hixL]; omega, by rw [hix2L]; omega,
       by rw [List.length_drop, htmL]; omega, hixL ▸ hnu, hix2L ▸ hnu,
       fun k hk => by
         have hklt : k < (tmon.drop base.toNat).length := by rw [List.length_drop, htmL]; omega
         rw [← bv64_getElem_getD0 _ hklt rfl, List.getElem_drop,
           bv64_getElem_getD0 tmon (bv64_idx_lt hbn hk htmL) rfl]
         exact hmonV k hk,
       fun ix' ix2' mem1 hix'L hix2'L hmS hperm => ?_⟩
    dsimp only
    have hix'u : ix'.length = unit.toNat := hix'L.trans hixL
    have hix2'u : ix2'.length = unit.toNat := hix2'L.trans hix2L
    have hwm1 : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix' ix2' ⋆
        R) mem1 := by
      refine hreS ix' ix2' mem1 hix'u hix2'u ?_
      rw [hspT]; rw [hptrT] at hmS; exact bv64_sep_sort_unsplit hmS
    have hixBnd : ∀ u < n.toNat, (ix'.getD u 0#64).toNat < n.toNat :=
      perm_range_getD_lt (bv64_eq_len_le hnu hix'u) (bv64_lt_2p64 hu58 hnu) hperm
    have hinitDen : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ix' base.toNat n.toNat 0 0 := by
      intro ctx
      simp only [polySlice_zero, polyDenA, BitVec.zero_add, List.drop_zero]
      rw [polyDenA_perm ctx pool (gatherTerms_perm tmon tcoef base.toNat hperm),
        gatherTerms_range tmon tcoef base.toNat n.toNat
          (bv64_eq_len_le hbn htmL) (bv64_eq_len_le hbn htcL) (bv64_lt_2p64 hu58 hnu)]
    clear hsortM hmS hreS hspT hperm
    refine wp_loop_inv (ts := [i64, i64])
      (fun (k, i, ()) ml =>
        ∃ (hdr' tm' tc' : List (BitVec 64)),
          (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tm' tc' ix' ix2' ⋆ R) ml ∧
          (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          i.toNat ≤ n.toNat ∧ k.toNat ≤ i.toNat ∧
          (∀ u < k.toNat, MonValid pool mtop (tm'.getD u 0#64).toNat) ∧
          CombineOutInvA pool tmon tcoef tm' tc' ix' base.toNat n.toNat i.toNat k.toNat)
      (fun (_, i, ()) _ => n.toNat - i.toNat)
      (fun J hJ => ?_) (fun J ((k : BitVec 64), (i : BitVec 64), ()) ml hi_inv ih => ?_)
    · rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJ _ mem1 ⟨hdr, tmpMon, tmpCoef, hwm1, fun _ _ _ => rfl, Nat.zero_le _, Nat.le_refl _,
        fun _ hu => absurd hu (Nat.not_lt_zero _), hinitDen⟩
    · rcases hi_inv with ⟨hdr', tm', tc', hml, hhdrEq, hile, hki, htmV, houtDen⟩
      clear hwm1 hinitDen; dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
      · dsimp only [Arg.val] at hilt
        refine call_step hScan (work, unit, base, n, i, ())
          ⟨hdr', pool, tmon, tcoef, tm', tc', ix', ix2', mtop, R, hml, hmtop, hbn, hilt,
           hixBnd, hmonV, fun j hdr'' mem2 hm2 hhdr2Eq hij hjn hm0V hgrp => ?_⟩
        dsimp only
        have hhdrAll : ∀ u, u ≠ 14 → u ≠ 15 → hdr''.getD u 0#64 = hdr.getD u 0#64 :=
          fun u h14 h15 => (hhdr2Eq u h14 h15).trans (hhdrEq u h14 h15)
        have hgrpInv : CombineGrpInvA pool tmon tcoef ix' base.toNat n.toNat i.toNat j.toNat
            (hdr''.getD 14 0#64) (hdr''.getD 15 0#64) := hgrp
        obtain ⟨hh2L, htm'L, htc'L, Rht, hsepHT, hreHT⟩ := bv64WorkMem_split_hdr_tmp hm2
        clear hgrp hml hm2
        have hh14 : 14 < hdr''.length := hh2L ▸ by decide
        have hh15 : 15 < hdr''.length := hh2L ▸ by decide
        refine wp_mul_add (wp_load_array64 (i := 15) (addr_mul8_imm work 15) hh15
          (sep3_1 hsepHT) ?_)
        refine wp_jnz_eq (fun hsum0 => ?_) fun _ => ?_
        · dsimp only [Arg.val] at hsum0
          rw [wp_jump]; dsimp only [vals, Arg.val]
          have hs0 : hdr''.getD 15 0#64 = 0#64 := by
            rw [← bv64_getElem_getD0 hdr'' hh15 rfl]; exact hsum0
          rw [hs0] at hgrpInv
          exact ih (k, j, ()) mem2 (by dsimp only; exact Nat.sub_lt_sub_left hilt hij)
            ⟨hdr'', tm', tc', hreHT tm' tc' mem2 htm'L htc'L hsepHT, hhdrAll, hjn,
             Nat.le_trans hki (Nat.le_of_lt hij), htmV, bv64_combine_outer_skip houtDen hgrpInv⟩
        · have hk_ij : k.toNat < j.toNat := Nat.lt_of_le_of_lt hki hij
          have hk_u : k.toNat < unit.toNat := Nat.lt_of_lt_of_le hk_ij (Nat.le_trans hjn hnu)
          have hk_tm : k.toNat < tm'.length := htm'L ▸ hk_u
          have hk_tc : k.toNat < tc'.length := htc'L ▸ hk_u
          refine wp_mul_add (wp_mul_add
            (wp_load_array64 (i := 14) (addr_mul8_imm work 14) hh14 (sep3_1 hsepHT) ?_))
          refine wp_store_array64 (addr_mul8_var (bv64PtrTmpMon work unit) k) hk_tm
            (sep3_2 hsepHT) fun m2 hm2 => ?_
          refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTmpCoef work unit) k) hk_tc
            (sep3_3 (sep3_2_back hm2)) fun m3 hm3 => ?_)
          refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm3 ⊢
          have hk1 : (k + 1).toNat = k.toNat + 1 :=
            bv64_add1_toNat k (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_u) huLt64)
          have h14Eq : hdr''[14]'hh14 = hdr''.getD 14 0#64 := bv64_getElem_getD0 hdr'' hh14 rfl
          have h15Eq : hdr''[15]'hh15 = hdr''.getD 15 0#64 := bv64_getElem_getD0 hdr'' hh15 rfl
          have hwm3 := hreHT _ _ m3 (bv64_len_set htm'L) (bv64_len_set htc'L) (sep3_3_back hm3)
          refine ih (k + 1, j, ()) m3 (by dsimp only; exact Nat.sub_lt_sub_left hilt hij)
            ⟨hdr'', _, _, hwm3, hhdrAll, hjn, hk1 ▸ Nat.succ_le_of_lt hk_ij, ?_, ?_⟩
          · intro u hu; rw [hk1] at hu
            by_cases huk : u < k.toNat
            · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt huk)]; exact htmV u huk
            · have hue : u = k.toNat := bv64_eq_of_lt_succ_not_lt hu huk
              subst hue; rw [bv64_getD_set_self _ _ _ hk_tm, h14Eq]; exact hm0V
          · rw [hk1, h14Eq, h15Eq]
            exact bv64_combine_outer_emit hk_tm hk_tc houtDen hgrpInv
      · dsimp only [Arg.val] at hige
        have hieq : i.toNat = n.toNat := Nat.le_antisymm hile hige
        obtain ⟨_, _, htm'L, htc'L, Rcp, hsepCp, hreCp⟩ := bv64WorkMem_split_copy hml
        clear hml
        have hkn : k.toNat ≤ n.toNat := hieq ▸ hki
        have hbkLeU : base.toNat + k.toNat ≤ unit.toNat :=
          Nat.le_trans (Nat.add_le_add_left hkn _) hbn
        refine call_step hCopy
          (bv64PtrTmon work unit, bv64PtrTcoef work unit,
           bv64PtrTmpMon work unit, bv64PtrTmpCoef work unit, base, k, ())
          ⟨tmon, tcoef, tm', tc', Rcp, hsepCp,
           by rw [htmL]; omega, by rw [htcL]; omega,
           by rw [htm'L]; omega, by rw [htc'L]; omega,
           htmL ▸ hbkLeU, htcL ▸ hbkLeU,
           htm'L ▸ Nat.le_trans (Nat.le_add_left _ _) hbkLeU,
           htc'L ▸ Nat.le_trans (Nat.le_add_left _ _) hbkLeU,
           fun tmon' tcoef' mem3 htm1L htc1L hmF htmpref htcpref htmcopy htccopy => ?_⟩
        dsimp only; rw [wp_ret]
        have htm1U : tmon'.length = unit.toNat := htm1L.trans htmL
        have htc1U : tcoef'.length = unit.toNat := htc1L.trans htcL
        have hwmEnd := hreCp tmon' tcoef' mem3 htm1U htc1U hmF
        refine hQ k hdr' tmon' tcoef' tm' tc' ix' ix2' mem3 hwmEnd hhdrEq hkn htmpref htcpref
          (fun u hu => by
            rw [getD_of_drop_take_eq htmcopy hu
              (bv64_idx_lt hbkLeU hu htm1U)
              (Nat.lt_of_lt_of_le hu (htm'L ▸ Nat.le_trans (Nat.le_add_left _ _) hbkLeU))]
            exact htmV u hu)
          (fun ctx => ?_)
        have hpsEq' : polySlice tmon' tcoef' base.toNat k.toNat = polySlice tm' tc' 0 k.toNat := by
          unfold polySlice; rw [htmcopy, htccopy]; simp only [List.drop_zero]
        rw [hpsEq']
        have h := houtDen ctx
        rw [hieq, List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
          at h
        simpa only [gatherTerms, List.map_nil, polyDenA, BitVec.add_zero] using h

/-! ## 4. `crp_bv64_op_neg_wp` & `crp_bv64_op_addsub_wp` -/

/-- Pure postcondition assembly for `crp_bv64_op_neg`. -/
private theorem bv64_op_neg_post {unit : Nat} {hdr pool tmon tcoef tm' tc' : List (BitVec 64)}
    {abase alen ttop : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat)
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat ≤ unit) (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (htmpref : tm'.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref : tc'.take ttop.toNat = tcoef.take ttop.toNat)
    (hneg : ∀ u < alen.toNat,
      tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64) :
    let pk3 := ((hdr.set 1 (ttop + alen)).set (64 + ((hdr.getD 2 0#64).toNat - 1)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 1)) alen
    Bv64StateWf unit pk3 pool tm' tc' ∧
    Bv64IdealSound pk3 pool tm' tc' ∧
    Bv64Extends hdr pool tmon tcoef pk3 pool tm' tc' ∧
    pk3.getD 2 0#64 = hdr.getD 2 0#64 ∧
    pk3.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 1,
      pk3.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk3.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk3.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk3 pool tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
        - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) := by
  intro pk3
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hsp1_lt64 : (hdr.getD 2 0#64).toNat - 1 < 64 := by omega
  have hsp1_lt_sp : (hdr.getD 2 0#64).toNat - 1 < (hdr.getD 2 0#64).toNat :=
    Nat.sub_lt hsp1 Nat.zero_lt_one
  have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) hsp1_lt_sp).1
  have htt_u : ttop.toNat ≤ unit := bv64_le_of_add_le hfit
  have hab_u : abase.toNat + alen.toNat ≤ unit := Nat.le_trans habnd htt_u
  have htt1 : (ttop + alen).toNat = ttop.toNat + alen.toNat :=
    bv64_add_toNat ttop alen (bv64_lt_2p64 hu58 hfit)
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, _, hg1, hg2, hgTopB, hgTopL, hgIdAll, hgStkLt⟩ :=
    hdr_set3_neg_slots (hdr := hdr) (sp1 := (hdr.getD 2 0#64).toNat - 1)
      (v1 := ttop + alen) (v2 := ttop) (v3 := alen) hhL hsp1_lt64 (fun _ _ => rfl)
  have hext : Bv64Extends hdr pool tmon tcoef pk3 pool tm' tc' :=
    ⟨by rw [hg0]; exact Nat.le_refl _,
      by rw [hg1, htt1, httEq]; exact Nat.le_add_right _ _, rfl,
      by rw [← httEq]; exact htmpref, by rw [← httEq]; exact htcpref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hwf' : Bv64StateWf unit pk3 pool tm' tc' := by
    rcases hwf with ⟨hm1, hmle, hp0, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1, htt1]; exact hfit, by rw [hg2]; exact hsp, by rw [hg3]; exact hnh,
      by rw [hg4]; exact hns, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hg0]; rw [hg1, htt1] at hk
      by_cases hkt : k < ttop.toNat
      · rw [← bv64_getElem_getD0 tm' (bv64_eq_len_lt (Nat.lt_of_lt_of_le hkt htt_u) htm'L) rfl,
          getElem_of_take_eq htmpref rfl hkt (bv64_eq_len_lt (Nat.lt_of_lt_of_le hkt htt_u) htm'L)
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hkt htt_u) htmL)]
        exact hmV k (httEq ▸ hkt)
      · have hku : k - ttop.toNat < alen.toNat := Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hkt) hk
        have hkeq : ttop.toNat + (k - ttop.toNat) = k := Nat.add_sub_of_le (Nat.not_lt.mp hkt)
        rw [← hkeq, (hneg (k - ttop.toNat) hku).1]
        exact hmV (abase.toNat + (k - ttop.toNat))
          (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hku abase.toNat) habnd)
    · intro s hs
      rw [hg2] at hs; rw [hg1, htt1, hgIdAll s (Nat.lt_of_lt_of_le hs hsp)]
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 1
      · obtain ⟨hs1, hs2, _⟩ := hgStkLt s hlt
        rw [hs1, hs2]
        have ⟨hb, hi⟩ := hstk s hs
        exact ⟨Nat.le_trans (httEq ▸ hb) (Nat.le_add_right _ _), hi⟩
      · have hse : s = (hdr.getD 2 0#64).toNat - 1 := by omega
        subst hse; rw [hgTopB, hgTopL]
        exact ⟨Nat.le_refl _, (hstk _ hs).2⟩
    · intro h hh
      rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [hg1, htt1, h1, h2]; exact Nat.le_trans (httEq ▸ hhyp h hh) (Nat.le_add_right _ _)
    · intro t ht
      rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [hg1, htt1, t1, t2]; exact Nat.le_trans (httEq ▸ hstp t ht) (Nat.le_add_right _ _)
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk3 pool tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
        - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    intro ctx
    unfold bv64StkDen
    rw [hgTopB, hgTopL, ← habEq, ← halEq]
    have hps := polySlice_neg_of_getD (bv64_eq_len_le hfit htm'L) (bv64_eq_len_le hfit htc'L)
      (bv64_eq_len_le hab_u htmL) (bv64_eq_len_le hab_u htcL)
      (fun u hu => (hneg u hu).1) (fun u hu => (hneg u hu).2)
    rw [hps, polyDenA_neg]
  have hideal' : Bv64IdealSound pk3 pool tm' tc' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat,
        bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := fun h hh => by
      have h1 := hhyps h (hg3 ▸ hh)
      rwa [bv64Extends_hypDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hh ctx] at h1
    have ⟨hstk0, hstp0⟩ := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs; rw [hgIdAll s (Nat.lt_of_lt_of_le hs hwf.2.2.2.2.1)] at hid
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 1
      · obtain ⟨hs1, hs2, _⟩ := hgStkLt s hlt
        rw [bv64Extends_stkDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hs hs1 hs2 ctx]
        exact hstk0 s hs hid
      · have hse : s = (hdr.getD 2 0#64).toNat - 1 := by omega
        subst hse; rw [htopDen ctx, hstk0 _ hs hid]; decide
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' ht ctx]
      exact hstp0 t ht
  exact ⟨hwf', hideal', hext, hg2, hg4, hgStkLt, htopDen⟩

private theorem bv64_op_neg_step
    {tmon tcoef tm' tc' : List (BitVec 64)}
    {unit abase alen ttop i : BitVec 64}
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm'L : tm'.length = unit.toNat) (htc'L : tc'.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat ≤ unit.toNat) (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hilt : i.toNat < alen.toNat)
    (htmpref : tm'.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref : tc'.take ttop.toNat = tcoef.take ttop.toNat)
    (hneg : ∀ u < i.toNat,
      tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64)
    (hva : abase.toNat + i.toNat < tm'.length) (hvc : abase.toNat + i.toNat < tc'.length) :
    (tm'.set (ttop.toNat + i.toNat) (tm'[abase.toNat + i.toNat]'hva)).length = unit.toNat ∧
    (tc'.set (ttop.toNat + i.toNat) (0 - tc'[abase.toNat + i.toNat]'hvc)).length = unit.toNat ∧
    (i + 1).toNat ≤ alen.toNat ∧
    (tm'.set (ttop.toNat + i.toNat) (tm'[abase.toNat + i.toNat]'hva)).take ttop.toNat =
      tmon.take ttop.toNat ∧
    (tc'.set (ttop.toNat + i.toNat) (0 - tc'[abase.toNat + i.toNat]'hvc)).take ttop.toNat =
      tcoef.take ttop.toNat ∧
    (∀ u < (i + 1).toNat,
      (tm'.set (ttop.toNat + i.toNat) (tm'[abase.toNat + i.toNat]'hva)).getD
          (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      (tc'.set (ttop.toNat + i.toNat) (0 - tc'[abase.toNat + i.toNat]'hvc)).getD
          (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64) := by
  have hab_tt : abase.toNat + i.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
  have hab_tm : abase.toNat + i.toNat < tmon.length :=
    bv64_idx_lt (Nat.le_trans habnd (bv64_le_of_add_le hfit0)) hilt htmL
  have hab_tc : abase.toNat + i.toNat < tcoef.length :=
    bv64_idx_lt (Nat.le_trans habnd (bv64_le_of_add_le hfit0)) hilt htcL
  have htti_tm : ttop.toNat + i.toNat < tm'.length := bv64_idx_lt hfit0 hilt htm'L
  have htti_tc : ttop.toNat + i.toNat < tc'.length := bv64_idx_lt hfit0 hilt htc'L
  have hsrcM : tm'[abase.toNat + i.toNat]'hva = tmon.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htmpref rfl hab_tt hva hab_tm
  have hsrcC : tc'[abase.toNat + i.toNat]'hvc = tcoef.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htcpref rfl hab_tt hvc hab_tc
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (bv64_lt_2p64 hu58 (Nat.le_trans (Nat.succ_le_of_lt hilt)
      (Nat.le_trans (Nat.le_add_left _ _) hfit0)))
  refine ⟨by rw [List.length_set, htm'L], by rw [List.length_set, htc'L],
    hi1 ▸ Nat.succ_le_of_lt hilt,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref, ?_⟩
  intro u hu; rw [hi1] at hu
  by_cases hlt : u < i.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm)]
    exact hneg u hlt
  · have hue : u = i.toNat := bv64_eq_of_lt_succ_not_lt hu hlt
    subst hue
    rw [bv64_getD_set_self _ _ _ htti_tm, bv64_getD_set_self _ _ _ htti_tc, hsrcM, hsrcC]
    exact ⟨rfl, rfl⟩

/-- `crp_bv64_op_neg` satisfies `bv64OpNegSpec`. -/
public theorem crp_bv64_op_neg_wp (Γ : Env) :
    ∀ xs m Q X, bv64OpNegSpec xs m Q X → Func.wp Γ crp_bv64_op_neg_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem := hQ 0#64 hdr tmon tcoef mem hm (fun h => absurd rfl h)
  obtain ⟨hhL, hpL, htmL, htcL, hu58, Rhdr, hsepH, _⟩ := bv64WorkMem_split_hdr hm
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh2 : 2 < hdr.length := hhL ▸ by decide
  have hspEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
  have httEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hspLe : (hdr[2]'hh2).toNat ≤ 64 := hspEq.symm ▸ hwf.2.2.2.2.1
  have huLt64 : unit.toNat < 2 ^ 64 := bv64_lt_2p64 hu58 (Nat.le_refl _)
  unfold Func.wp crp_bv64_op_neg_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 hsepH ?_)
  refine wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail) fun hsp1' => ?_
  dsimp only [Arg.val] at hsp1'
  have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := hspEq ▸ hsp1'
  have hhB : 64 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  have hhLv : 128 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 64 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe) hhB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 128 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe) hhLv hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail) fun hcFit => ?_)
  dsimp only [Arg.val] at hcFit
  clear hsepH hfail
  have habEq : hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB =
      hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr hhB (by rw [hspEq])
  have halEq : hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv =
      hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr hhLv (by rw [hspEq])
  have hfit0 : (hdr[1]'hh1).toNat + (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv).toNat ≤
      unit.toNat := by
    have httLe : (hdr[1]'hh1).toNat ≤ unit.toNat := httEq.symm ▸ hwf.2.2.2.1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr httLe)] at hcFit; omega
  have habnd : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat +
      (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv).toNat ≤ (hdr[1]'hh1).toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf.2.2.2.2.2.2.2.2.1 _ (Nat.sub_lt hsp1 Nat.zero_lt_one)).1
  obtain ⟨_, _, Rtc, hsepTC, hreTC⟩ := bv64WorkMem_split_tmc hm
  clear hm hcFit
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml =>
      ∃ (tm' tc' : List (BitVec 64)),
        tm'.length = unit.toNat ∧ tc'.length = unit.toNat ∧
        (array64 (bv64PtrTmon work unit) tm' ⋆ array64 (bv64PtrTcoef work unit) tc' ⋆ Rtc) ml ∧
        i.toNat ≤ (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv).toNat ∧
        tm'.take (hdr[1]'hh1).toNat = tmon.take (hdr[1]'hh1).toNat ∧
        tc'.take (hdr[1]'hh1).toNat = tcoef.take (hdr[1]'hh1).toNat ∧
        (∀ u < i.toNat,
          tm'.getD ((hdr[1]'hh1).toNat + u) 0#64 =
            tmon.getD ((hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat + u) 0#64 ∧
          tc'.getD ((hdr[1]'hh1).toNat + u) 0#64 =
            0#64 - tcoef.getD ((hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat + u) 0#64))
    (fun (i, ()) _ => (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv).toNat - i.toNat)
    (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hi_inv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨tmon, tcoef, htmL, htcL, hsepTC, Nat.zero_le _, rfl, rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  · rcases hi_inv with ⟨tm', tc', htm'L, htc'L, hml, hile, htmpref, htcpref, hneg⟩
    clear hsepTC; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
    · dsimp only [Arg.val] at hilt
      have habiU : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _)
          (Nat.le_trans habnd (bv64_le_of_add_le hfit0))
      have httiU : (hdr[1]'hh1).toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfit0
      have habi64 : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < 2 ^ 64 :=
        Nat.lt_trans habiU huLt64
      have htti64 : (hdr[1]'hh1).toNat + i.toNat < 2 ^ 64 := Nat.lt_trans httiU huLt64
      have hva : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < tm'.length :=
        htm'L ▸ habiU
      have hvc : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB).toNat + i.toNat < tc'.length :=
        htc'L ▸ habiU
      refine wp_add_mul_add (wp_add_mul_add (wp_load_array64
        (addr_add_mul8 (bv64PtrTmon work unit) _ i habi64) hva (sep2_1 hml) ?_))
      refine wp_store_array64
        (addr_add_mul8 (bv64PtrTmon work unit) _ i htti64) (htm'L ▸ httiU) (sep2_1 hml)
        fun m1 hm1 => ?_
      refine wp_add_mul_add (wp_add_mul_add (wp_load_array64
        (addr_add_mul8 (bv64PtrTcoef work unit) _ i habi64) hvc
        (sep2_2 (sep2_1_back hm1)) ?_))
      refine wp_step_sub_i64 (wp_store_array64
        (addr_add_mul8 (bv64PtrTcoef work unit) _ i htti64) (htc'L ▸ httiU)
        (sep2_2 (sep2_1_back hm1)) fun m2 hm2 => ?_)
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hst := bv64_op_neg_step htmL htcL htm'L htc'L hu58 hfit0 habnd hilt
        htmpref htcpref hneg hva hvc
      exact ih (i + 1, ()) m2 (bv64_dec_measure hilt)
        ⟨_, _, hst.1, hst.2.1, sep2_2_back hm2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
         hst.2.2.2.2.2⟩
    · dsimp only [Arg.val] at hige
      have hieq : i.toNat = (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv).toNat :=
        Nat.le_antisymm hile hige
      rw [hieq] at hneg
      have hwmL := hreTC tm' tc' ml htm'L htc'L hml
      obtain ⟨_, _, _, _, _, RhdrF, hsepHF, hreHF⟩ := bv64WorkMem_split_hdr hwmL
      clear hml hwmL hreTC
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1) hh1
        hsepHF fun m1 hm1 => ?_))
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_slot_sub work 64 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
        (bv64_set_lt hhB) hm1 fun m2 hm2 => ?_)
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_slot_sub work 128 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
        (bv64_set_lt (bv64_set_lt hhLv)) hm2 fun mF hmF => ?_)
      rw [wp_ret]; dsimp only [Arg.val] at hmF
      have hwmF := hreHF _ mF (bv64_len_set (bv64_len_set (bv64_len_set hhL))) hmF
      have hpost := bv64_op_neg_post hhL hpL htmL htm'L htcL htc'L hwf hideal hsp1
        habEq halEq httEq hfit0 hu58 htmpref htcpref hneg
      dsimp only at hpost
      have h3Eq : (((hdr.set 1 (hdr[1]'hh1 + hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv)).set
          (64 + ((hdr[2]'hh2).toNat - 1)) (hdr[1]'hh1)).set
          (128 + ((hdr[2]'hh2).toNat - 1)) (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv)) =
          (((hdr.set 1 (hdr[1]'hh1 + hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv)).set
            (64 + ((hdr.getD 2 0#64).toNat - 1)) (hdr[1]'hh1)).set
            (128 + ((hdr.getD 2 0#64).toNat - 1))
            (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv)) := by
        rw [← hspEq]
      rw [← h3Eq] at hpost
      exact hQ 1#64 _ tm' tc' mF hwmF fun _ => ⟨hsp1, hpost⟩

/-- Pure postcondition assembly for `crp_bv64_op_addsub`. -/
private theorem bv64_op_addsub_post {unit : Nat}
    {hdr hdr' pool tmon tcoef tm1 tc1 tm2 tc2 tmon' tcoef' : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k neg_b : BitVec 64}
    (hh'L : hdr'.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htm1L : tm1.length = unit) (htm2L : tm2.length = unit)
    (htm'L : tmon'.length = unit) (htcL : tcoef.length = unit) (htc1L : tc1.length = unit)
    (htc2L : tc2.length = unit) (htc'L : tcoef'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (haiEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbbEq : bbase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hblEq : blen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hbiEq : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat + blen.toNat ≤ unit) (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hhdr'Eq : ∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64)
    (hkLe : k.toNat ≤ (alen + blen).toNat)
    (htmPrefAll : tmon'.take ttop.toNat = tmon.take ttop.toNat)
    (htcPrefAll : tcoef'.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    (hmonV3 : ∀ j < k.toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (tmon'.getD (ttop.toNat + j) 0#64).toNat)
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool (polySlice tmon' tcoef' ttop.toNat k.toNat) =
        polyDenA ctx pool (polySlice tm2 tc2 ttop.toNat (alen + blen).toNat)) :
    let pk5 := ((((hdr'.set 1 (ttop + k)).set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) k).set
      (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid &&& bid)
    Bv64StateWf unit pk5 pool tmon' tcoef' ∧
    Bv64IdealSound pk5 pool tmon' tcoef' ∧
    Bv64Extends hdr pool tmon tcoef pk5 pool tmon' tcoef' ∧
    (pk5.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
    pk5.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 2,
      pk5.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk5.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk5.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk5 pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) := by
  intro pk5
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hsp2_lt64 : (hdr.getD 2 0#64).toNat - 2 < 64 := by omega
  have hsp2_lt_sp : (hdr.getD 2 0#64).toNat - 2 < (hdr.getD 2 0#64).toNat :=
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)
  have hsp1_lt_sp : (hdr.getD 2 0#64).toNat - 1 < (hdr.getD 2 0#64).toNat :=
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)
  have haInfo := hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 2) hsp2_lt_sp
  have hbInfo := hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) hsp1_lt_sp
  have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by rw [habEq, halEq, httEq]; exact haInfo.1
  have hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by rw [hbbEq, hblEq, httEq]; exact hbInfo.1
  have htt_alen : ttop.toNat + alen.toNat ≤ unit := bv64_le_of_add_le hfit
  have htt_u : ttop.toNat ≤ unit := bv64_le_of_add_le htt_alen
  have hab_u : abase.toNat + alen.toNat ≤ unit := Nat.le_trans habnd htt_u
  have hbb_u : bbase.toNat + blen.toNat ≤ unit := Nat.le_trans hbbnd htt_u
  have hal_bl_lt : alen.toNat + blen.toNat < 2 ^ 64 :=
    bv64_lt_2p64 hu58 (Nat.le_trans (Nat.le_add_left _ ttop.toNat) (Nat.add_assoc _ _ _ ▸ hfit))
  have habLen : (alen + blen).toNat = alen.toNat + blen.toNat := bv64_add_toNat alen blen hal_bl_lt
  have hk_fit : ttop.toNat + k.toNat ≤ unit :=
    Nat.le_trans (Nat.add_le_add_left (habLen ▸ hkLe) _) (Nat.add_assoc _ _ _ ▸ hfit)
  have httNew : (ttop + k).toNat = ttop.toNat + k.toNat :=
    bv64_add_toNat ttop k (bv64_lt_2p64 hu58 hk_fit)
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, _, hg1, hg2, hgTopB, hgTopL, hgTopI, hgStkLt⟩ :=
    hdr_set5_addsub_slots (hdr := hdr) (sp2 := (hdr.getD 2 0#64).toNat - 2)
      (v1 := ttop + k) (v2 := hdr.getD 2 0#64 - 1#64)
      (v3 := ttop) (v4 := k) (v5 := aid &&& bid) hh'L hsp2_lt64
      (fun u _ _ _ h14 h15 => hhdr'Eq u h14 h15)
  have hspNew : (pk5.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 := by
    rw [hg2]; exact bv64_sub_ofNat_toNat _ 1 (Nat.le_trans (by decide) hsp2)
  have hext : Bv64Extends hdr pool tmon tcoef pk5 pool tmon' tcoef' :=
    ⟨by rw [hg0]; exact Nat.le_refl _,
      by rw [hg1, httNew, httEq]; exact Nat.le_add_right _ _, rfl,
      by rw [← httEq]; exact htmPrefAll, by rw [← httEq]; exact htcPrefAll,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have haid01 : aid = 0#64 ∨ aid = 1#64 := by rw [haiEq]; exact haInfo.2
  have hbid01 : bid = 0#64 ∨ bid = 1#64 := by rw [hbiEq]; exact hbInfo.2
  have hband := bv64_band_ideal_eq1 haid01 hbid01
  have hwf' : Bv64StateWf unit pk5 pool tmon' tcoef' := by
    rcases hwf with ⟨hm1, hmle, hp0, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1, httNew]; exact hk_fit, by rw [hspNew]; exact Nat.le_trans (Nat.sub_le _ _) hsp,
      by rw [hg3]; exact hnh, by rw [hg4]; exact hns, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hg0]; rw [hg1, httNew] at hu
      by_cases hut : u < ttop.toNat
      · rw [← bv64_getElem_getD0 tmon'
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hut htt_u) htm'L) rfl,
          getElem_of_take_eq htmPrefAll rfl hut
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hut htt_u) htm'L)
            (bv64_eq_len_lt (Nat.lt_of_lt_of_le hut htt_u) htmL)]
        exact hmV u (httEq ▸ hut)
      · have h1 := hmonV3 (u - ttop.toNat) (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hut) hu)
        have hue : ttop.toNat + (u - ttop.toNat) = u := Nat.add_sub_of_le (Nat.not_lt.mp hut)
        rwa [hue] at h1
    · intro s hs
      rw [hspNew] at hs; rw [hg1, httNew]
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 2
      · obtain ⟨hs1, hs2, hs3⟩ := hgStkLt s hlt
        rw [hs1, hs2, hs3]
        have ⟨hb, hi⟩ := hstk s (Nat.lt_of_lt_of_le hs (Nat.sub_le _ _))
        exact ⟨Nat.le_trans (httEq ▸ hb) (Nat.le_add_right _ _), hi⟩
      · have hse : s = (hdr.getD 2 0#64).toNat - 2 := by omega
        subst hse; rw [hgTopB, hgTopL, hgTopI]
        exact ⟨Nat.le_refl _, hband.1⟩
    · intro h hh
      rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [hg1, httNew, h1, h2]; exact Nat.le_trans (httEq ▸ hhyp h hh) (Nat.le_add_right _ _)
    · intro t ht
      rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [hg1, httNew, t1, t2]; exact Nat.le_trans (httEq ▸ hstp t ht) (Nat.le_add_right _ _)
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk5 pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    intro ctx
    unfold bv64StkDen
    have htt_ab_tm2 : ttop.toNat + alen.toNat + blen.toNat ≤ tm2.length :=
      bv64_eq_len_le hfit htm2L
    have htt_ab_tc2 : ttop.toNat + alen.toNat + blen.toNat ≤ tc2.length :=
      bv64_eq_len_le hfit htc2L
    rw [hgTopB, hgTopL, ← habEq, ← halEq, ← hbbEq, ← hblEq, hcombDen ctx,
      habLen, polySlice_split tm2 tc2 ttop.toNat alen.toNat blen.toNat htt_ab_tm2 htt_ab_tc2,
      polyDenA_append]
    have hpsA : polySlice tm2 tc2 ttop.toNat alen.toNat =
        polySlice tmon tcoef abase.toNat alen.toNat := by
      apply polySlice_eq_of_getD (bv64_eq_len_le htt_alen htm2L) (bv64_eq_len_le htt_alen htc2L)
        (bv64_eq_len_le hab_u htmL) (bv64_eq_len_le hab_u htcL)
      · intro u hu
        rw [← bv64_getElem_getD0 tm2 (bv64_idx_lt htt_alen hu htm2L) rfl,
          getElem_of_take_eq htmpref2 rfl (Nat.add_lt_add_left hu _) (bv64_idx_lt htt_alen hu htm2L)
            (bv64_idx_lt htt_alen hu htm1L),
          (hcopyA u hu).1]
      · intro u hu
        rw [← bv64_getElem_getD0 tc2 (bv64_idx_lt htt_alen hu htc2L) rfl,
          getElem_of_take_eq htcpref2 rfl (Nat.add_lt_add_left hu _) (bv64_idx_lt htt_alen hu htc2L)
            (bv64_idx_lt htt_alen hu htc1L),
          (hcopyA u hu).2]
    rw [hpsA]
    split
    · rename_i hneg
      have hpsB : polySlice tm2 tc2 (ttop.toNat + alen.toNat) blen.toNat =
          (polySlice tmon tcoef bbase.toNat blen.toNat).map (fun t => (t.1, -t.2)) :=
        polySlice_neg_of_getD (bv64_eq_len_le hfit htm2L) (bv64_eq_len_le hfit htc2L)
          (bv64_eq_len_le hbb_u htmL) (bv64_eq_len_le hbb_u htcL)
          (fun u hu => (hcopyB u hu).1)
          (fun u hu => by
            have h := (hcopyB u hu).2
            split at h <;> first | exact h | exact absurd hneg ‹_›)
      rw [hpsB, polyDenA_neg, BitVec.sub_eq_add_neg]
    · rename_i hneg
      have hpsB : polySlice tm2 tc2 (ttop.toNat + alen.toNat) blen.toNat =
          polySlice tmon tcoef bbase.toNat blen.toNat :=
        polySlice_eq_of_getD (bv64_eq_len_le hfit htm2L) (bv64_eq_len_le hfit htc2L)
          (bv64_eq_len_le hbb_u htmL) (bv64_eq_len_le hbb_u htcL)
          (fun u hu => (hcopyB u hu).1)
          (fun u hu => by
            have h := (hcopyB u hu).2
            split at h <;> first | exact absurd ‹_› hneg | exact h)
      rw [hpsB]
  have hideal' : Bv64IdealSound pk5 pool tmon' tcoef' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat,
        bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := fun h hh => by
      have h1 := hhyps h (hg3 ▸ hh)
      rwa [bv64Extends_hypDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hh ctx] at h1
    have ⟨hstk0, hstp0⟩ := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hspNew] at hs
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 2
      · obtain ⟨hs1, hs2, hs3⟩ := hgStkLt s hlt
        rw [hs3] at hid
        rw [bv64Extends_stkDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf'
          (Nat.lt_of_lt_of_le hs (Nat.sub_le _ _)) hs1 hs2 ctx]
        exact hstk0 s (Nat.lt_of_lt_of_le hs (Nat.sub_le _ _)) hid
      · have hse : s = (hdr.getD 2 0#64).toNat - 2 := by omega
        subst hse; rw [hgTopI] at hid
        have ⟨ha1, hb1⟩ := hband.2.mp hid
        rw [haiEq] at ha1; rw [hbiEq] at hb1
        have hda := hstk0 ((hdr.getD 2 0#64).toNat - 2) hsp2_lt_sp ha1
        have hdb := hstk0 ((hdr.getD 2 0#64).toNat - 1) hsp1_lt_sp hb1
        rw [htopDen ctx, hda, hdb]; split <;> decide
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' ht ctx]
      exact hstp0 t ht
  exact ⟨hwf', hideal', hext, hspNew, hg4, hgStkLt, htopDen⟩

private theorem bv64_addsub_loop2_step
    {tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {unit ttop alen bbase blen j neg_b : BitVec 64}
    (htmL : tmon.length = unit.toNat) (_htcL : tcoef.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat)
    (hjlt : j.toNat < blen.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyB : ∀ u < j.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    {cv : BitVec 64} (hvm : bbase.toNat + j.toNat < tm2.length)
    (hcv : cv = if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
      else tcoef.getD (bbase.toNat + j.toNat) 0#64) :
    (tm2.set (ttop.toNat + alen.toNat + j.toNat) (tm2[bbase.toNat + j.toNat]'hvm)).length =
      unit.toNat ∧
    (tc2.set (ttop.toNat + alen.toNat + j.toNat) cv).length = unit.toNat ∧
    (j + 1).toNat ≤ blen.toNat ∧
    (tm2.set (ttop.toNat + alen.toNat + j.toNat) (tm2[bbase.toNat + j.toNat]'hvm)).take
      (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
    (tc2.set (ttop.toNat + alen.toNat + j.toNat) cv).take
      (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
    (∀ u < (j + 1).toNat,
      (tm2.set (ttop.toNat + alen.toNat + j.toNat) (tm2[bbase.toNat + j.toNat]'hvm)).getD
        (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      (tc2.set (ttop.toNat + alen.toNat + j.toNat) cv).getD
        (ttop.toNat + alen.toNat + u) 0#64 =
          if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
          else tcoef.getD (bbase.toNat + u) 0#64) := by
  have htt_alen_u : ttop.toNat + alen.toNat ≤ unit.toNat := bv64_le_of_add_le hfit0
  have htt_u : ttop.toNat ≤ unit.toNat := bv64_le_of_add_le htt_alen_u
  have hbb_tt : bbase.toNat + j.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd
  have hbb_tm : bbase.toNat + j.toNat < tmon.length :=
    bv64_idx_lt (Nat.le_trans hbbnd htt_u) hjlt htmL
  have htab_tm2 : ttop.toNat + alen.toNat + j.toNat < tm2.length :=
    bv64_add2_idx_lt hfit0 hjlt htm2L
  have htab_tc2 : ttop.toNat + alen.toNat + j.toNat < tc2.length :=
    bv64_add2_idx_lt hfit0 hjlt htc2L
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat :=
    take_prefix_trans (Nat.le_add_right _ _) htmpref1 htmpref2
  have hsrcM : tm2[bbase.toNat + j.toNat]'hvm = tmon.getD (bbase.toNat + j.toNat) 0#64 :=
    getElem_of_take_eq htm2p rfl hbb_tt hvm hbb_tm
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_toNat j (bv64_lt_2p64 hu58 (Nat.le_trans (Nat.succ_le_of_lt hjlt)
      (Nat.le_trans (Nat.le_add_left _ _) hfit0)))
  refine ⟨by rw [List.length_set, htm2L], by rw [List.length_set, htc2L],
    hj1 ▸ Nat.succ_le_of_lt hjlt,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref2,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref2, ?_⟩
  intro u hu; rw [hj1] at hu
  by_cases hlt : u < j.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm)]
    exact hcopyB u hlt
  · have hue : u = j.toNat := bv64_eq_of_lt_succ_not_lt hu hlt
    subst hue
    rw [bv64_getD_set_self _ _ _ htab_tm2, bv64_getD_set_self _ _ _ htab_tc2, hsrcM]
    exact ⟨rfl, hcv⟩

private theorem bv64_addsub_srcC
    {tcoef tc1 tc2 : List (BitVec 64)} {unit ttop alen bbase blen j : BitVec 64}
    (htcL : tcoef.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat) (hjlt : j.toNat < blen.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hvc : bbase.toNat + j.toNat < tc2.length) :
    tc2[bbase.toNat + j.toNat]'hvc = tcoef.getD (bbase.toNat + j.toNat) 0#64 :=
  let _ := htc2L
  let htt_u := bv64_le_of_add_le (bv64_le_of_add_le hfit0)
  getElem_of_take_eq (take_prefix_trans (Nat.le_add_right _ _) htcpref1 htcpref2) rfl
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd) hvc
    (bv64_idx_lt (Nat.le_trans hbbnd htt_u) hjlt htcL)

private theorem bv64_addsub_loop1_step
    {tmon tcoef tm1 tc1 : List (BitVec 64)}
    {unit ttop abase alen blen i : BitVec 64}
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm1L : tm1.length = unit.toNat) (htc1L : tc1.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hilt : i.toNat < alen.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (hcopyA : ∀ u < i.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hvm : abase.toNat + i.toNat < tm1.length) (hvc : abase.toNat + i.toNat < tc1.length) :
    (tm1.set (ttop.toNat + i.toNat) (tm1[abase.toNat + i.toNat]'hvm)).length = unit.toNat ∧
    (tc1.set (ttop.toNat + i.toNat) (tc1[abase.toNat + i.toNat]'hvc)).length = unit.toNat ∧
    (i + 1).toNat ≤ alen.toNat ∧
    (tm1.set (ttop.toNat + i.toNat) (tm1[abase.toNat + i.toNat]'hvm)).take ttop.toNat =
      tmon.take ttop.toNat ∧
    (tc1.set (ttop.toNat + i.toNat) (tc1[abase.toNat + i.toNat]'hvc)).take ttop.toNat =
      tcoef.take ttop.toNat ∧
    (∀ u < (i + 1).toNat,
      (tm1.set (ttop.toNat + i.toNat) (tm1[abase.toNat + i.toNat]'hvm)).getD
        (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      (tc1.set (ttop.toNat + i.toNat) (tc1[abase.toNat + i.toNat]'hvc)).getD
        (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64) := by
  have htt_alen_u := bv64_le_of_add_le hfit0
  have htt_u := bv64_le_of_add_le htt_alen_u
  have hab_tt : abase.toNat + i.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
  have hab_tm : abase.toNat + i.toNat < tmon.length :=
    bv64_idx_lt (Nat.le_trans habnd htt_u) hilt htmL
  have hab_tc : abase.toNat + i.toNat < tcoef.length :=
    bv64_idx_lt (Nat.le_trans habnd htt_u) hilt htcL
  have htti_tm : ttop.toNat + i.toNat < tm1.length := bv64_idx_lt htt_alen_u hilt htm1L
  have htti_tc : ttop.toNat + i.toNat < tc1.length := bv64_idx_lt htt_alen_u hilt htc1L
  have hsrcM : tm1[abase.toNat + i.toNat]'hvm = tmon.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htmpref1 rfl hab_tt hvm hab_tm
  have hsrcC : tc1[abase.toNat + i.toNat]'hvc = tcoef.getD (abase.toNat + i.toNat) 0#64 :=
    getElem_of_take_eq htcpref1 rfl hab_tt hvc hab_tc
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (bv64_lt_2p64 hu58 (Nat.le_trans (Nat.succ_le_of_lt hilt)
      (Nat.le_trans (Nat.le_add_left _ _) htt_alen_u)))
  refine ⟨by rw [List.length_set, htm1L], by rw [List.length_set, htc1L],
    hi1 ▸ Nat.succ_le_of_lt hilt,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmpref1,
    by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcpref1, ?_⟩
  intro u hu; rw [hi1] at hu
  by_cases hlt : u < i.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hlt _) h.symm)]
    exact hcopyA u hlt
  · have hue : u = i.toNat := bv64_eq_of_lt_succ_not_lt hu hlt
    subst hue
    rw [bv64_getD_set_self _ _ _ htti_tm, bv64_getD_set_self _ _ _ htti_tc, hsrcM, hsrcC]
    exact ⟨rfl, rfl⟩

private theorem bv64_addsub_pre_combine
    {hdr pool tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {unit ttop abase alen bbase blen neg_b : BitVec 64}
    (htm1L : tm1.length = unit.toNat) (htm2L : tm2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64) :
    tm2.take ttop.toNat = tmon.take ttop.toNat ∧
    tc2.take ttop.toNat = tcoef.take ttop.toNat ∧
    (∀ u < (alen + blen).toNat,
      MonValid pool (hdr.getD 0 0#64).toNat (tm2.getD (ttop.toNat + u) 0#64).toNat) := by
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat :=
    take_prefix_trans (Nat.le_add_right _ _) htmpref1 htmpref2
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat :=
    take_prefix_trans (Nat.le_add_right _ _) htcpref1 htcpref2
  have habLen : (alen + blen).toNat = alen.toNat + blen.toNat :=
    bv64_add_toNat alen blen
      (bv64_lt_2p64 hu58
        (Nat.le_trans (Nat.le_add_left _ ttop.toNat) (Nat.add_assoc _ _ _ ▸ hfit0)))
  refine ⟨htm2p, htc2p, ?_⟩
  intro u hu; rw [habLen] at hu
  by_cases hua : u < alen.toNat
  · have htt_alen := bv64_le_of_add_le hfit0
    rw [← bv64_getElem_getD0 tm2 (bv64_idx_lt htt_alen hua htm2L) rfl,
      getElem_of_take_eq htmpref2 rfl (Nat.add_lt_add_left hua _)
        (bv64_idx_lt htt_alen hua htm2L) (bv64_idx_lt htt_alen hua htm1L),
      (hcopyA u hua).1]
    exact hwf.2.2.2.2.2.2.2.1 (abase.toNat + u)
      (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hua _) habnd)
  · have hub : u - alen.toNat < blen.toNat :=
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hua) hu
    have hue : ttop.toNat + alen.toNat + (u - alen.toNat) = ttop.toNat + u := by
      rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.not_lt.mp hua)]
    rw [← hue, (hcopyB (u - alen.toNat) hub).1]
    exact hwf.2.2.2.2.2.2.2.1 (bbase.toNat + (u - alen.toNat))
      (httEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hub _) hbbnd)

/-- `crp_bv64_op_addsub` satisfies `bv64OpAddSubSpec`. -/
public theorem crp_bv64_op_addsub_wp (Γ : Env)
    (hComb : Γ.Has "crp_bv64_combine" bv64CombineSpec) :
    ∀ xs m Q X, bv64OpAddSubSpec xs m Q X → Func.wp Γ crp_bv64_op_addsub_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (neg_b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  obtain ⟨hhL, hpL, htmL, htcL, hu58, Rhdr, hsepH, _⟩ := bv64WorkMem_split_hdr hm
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh2 : 2 < hdr.length := hhL ▸ by decide
  have hspEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
  have httEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hspLe : (hdr[2]'hh2).toNat ≤ 64 := hspEq.symm ▸ hwf.2.2.2.2.1
  have huLt64 : unit.toNat < 2 ^ 64 := bv64_lt_2p64 hu58 (Nat.le_refl _)
  unfold Func.wp crp_bv64_op_addsub_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 hsepH ?_)
  refine wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail) fun hsp2' => ?_
  dsimp only [Arg.val] at hsp2'
  have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := hspEq ▸ hsp2'
  have hsp1' : 1 ≤ (hdr[2]'hh2).toNat := Nat.le_trans (by decide) hsp2'
  have hhAB : 64 + ((hdr[2]'hh2).toNat - 2) < hdr.length := by rw [hhL]; omega
  have hhAL : 128 + ((hdr[2]'hh2).toNat - 2) < hdr.length := by rw [hhL]; omega
  have hhAI : 192 + ((hdr[2]'hh2).toNat - 2) < hdr.length := by rw [hhL]; omega
  have hhBB : 64 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  have hhBL : 128 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  have hhBI : 192 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 64 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe) hhAB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 128 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe) hhAL hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 192 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe) hhAI hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 64 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe) hhBB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 128 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe) hhBL hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 192 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe) hhBI hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail) fun hcFitA => ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64
    (wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail) fun hcFitB => ?_))
  dsimp only [Arg.val] at hcFitA hcFitB
  clear hsepH hfail
  have habEq : hdr[64 + ((hdr[2]'hh2).toNat - 2)]'hhAB =
      hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
    bv64_getElem_getD0 hdr hhAB (by rw [hspEq])
  have halEq : hdr[128 + ((hdr[2]'hh2).toNat - 2)]'hhAL =
      hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
    bv64_getElem_getD0 hdr hhAL (by rw [hspEq])
  have haiEq : hdr[192 + ((hdr[2]'hh2).toNat - 2)]'hhAI =
      hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
    bv64_getElem_getD0 hdr hhAI (by rw [hspEq])
  have hbbEq : hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhBB =
      hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr hhBB (by rw [hspEq])
  have hblEq : hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhBL =
      hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr hhBL (by rw [hspEq])
  have hbiEq : hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hhBI =
      hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
    bv64_getElem_getD0 hdr hhBI (by rw [hspEq])
  have hfitA : (hdr[1]'hh1).toNat + (hdr[128 + ((hdr[2]'hh2).toNat - 2)]'hhAL).toNat ≤
      unit.toNat := by
    have httLe : (hdr[1]'hh1).toNat ≤ unit.toNat := httEq.symm ▸ hwf.2.2.2.1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr httLe)] at hcFitA; omega
  have hfit0 : (hdr[1]'hh1).toNat + (hdr[128 + ((hdr[2]'hh2).toNat - 2)]'hhAL).toNat +
      (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhBL).toNat ≤ unit.toNat := by
    have h1 : (unit - hdr[1]'hh1).toNat = unit.toNat - (hdr[1]'hh1).toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_right _ _) hfitA))
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; omega)), h1] at hcFitB; omega
  have habnd : (hdr[64 + ((hdr[2]'hh2).toNat - 2)]'hhAB).toNat +
      (hdr[128 + ((hdr[2]'hh2).toNat - 2)]'hhAL).toNat ≤ (hdr[1]'hh1).toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf.2.2.2.2.2.2.2.2.1 _
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))).1
  have hbbnd : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhBB).toNat +
      (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhBL).toNat ≤ (hdr[1]'hh1).toNat := by
    rw [hbbEq, hblEq, httEq]
    exact (hwf.2.2.2.2.2.2.2.2.1 _
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))).1
  obtain ⟨_, _, Rtc, hsepTC, hreTC⟩ := bv64WorkMem_split_tmc hm
  clear hm hcFitA hcFitB
  generalize habV : hdr[64 + ((hdr[2]'hh2).toNat - 2)]'hhAB = abase at habEq habnd ⊢
  generalize halV : hdr[128 + ((hdr[2]'hh2).toNat - 2)]'hhAL = alen at halEq hfitA hfit0 habnd ⊢
  generalize haiV : hdr[192 + ((hdr[2]'hh2).toNat - 2)]'hhAI = aid at haiEq ⊢
  generalize hbbV : hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhBB = bbase at hbbEq hbbnd ⊢
  generalize hblV : hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhBL = blen at hblEq hfit0 hbbnd ⊢
  generalize hbiV : hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hhBI = bid at hbiEq ⊢
  generalize httV : hdr[1]'hh1 = ttop at httEq hfitA hfit0 habnd hbbnd ⊢
  clear habV halV haiV hbbV hblV hbiV httV
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  -- Loop 1: copy `A` into `[ttop .. ttop + alen)`
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml =>
      ∃ (tm1 tc1 : List (BitVec 64)),
        tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
        (array64 (bv64PtrTmon work unit) tm1 ⋆ array64 (bv64PtrTcoef work unit) tc1 ⋆ Rtc) ml ∧
        i.toNat ≤ alen.toNat ∧
        tm1.take ttop.toNat = tmon.take ttop.toNat ∧
        tc1.take ttop.toNat = tcoef.take ttop.toNat ∧
        (∀ u < i.toNat,
          tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
          tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64))
    (fun (i, ()) _ => alen.toNat - i.toNat)
    (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hi_inv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨tmon, tcoef, htmL, htcL, hsepTC, Nat.zero_le _, rfl, rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  · rcases hi_inv with ⟨tm1, tc1, htm1L, htc1L, hml, hile, htmpref1, htcpref1, hcopyA⟩
    clear hsepTC; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
    · dsimp only [Arg.val] at hilt
      have habiU : abase.toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _)
          (Nat.le_trans habnd (bv64_le_of_add_le hfitA))
      have httiU : ttop.toNat + i.toNat < unit.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitA
      have habi64 : abase.toNat + i.toNat < 2 ^ 64 := Nat.lt_trans habiU huLt64
      have htti64 : ttop.toNat + i.toNat < 2 ^ 64 := Nat.lt_trans httiU huLt64
      have hvm : abase.toNat + i.toNat < tm1.length := htm1L ▸ habiU
      have hvc : abase.toNat + i.toNat < tc1.length := htc1L ▸ habiU
      refine wp_add_mul_add (wp_add_mul_add (wp_load_array64
        (addr_add_mul8 (bv64PtrTmon work unit) abase i habi64) hvm (sep2_1 hml) ?_))
      refine wp_store_array64
        (addr_add_mul8 (bv64PtrTmon work unit) ttop i htti64) (htm1L ▸ httiU) (sep2_1 hml)
        fun m1 hm1 => ?_
      refine wp_add_mul_add (wp_add_mul_add (wp_load_array64
        (addr_add_mul8 (bv64PtrTcoef work unit) abase i habi64) hvc
        (sep2_2 (sep2_1_back hm1)) ?_))
      refine wp_store_array64
        (addr_add_mul8 (bv64PtrTcoef work unit) ttop i htti64) (htc1L ▸ httiU)
        (sep2_2 (sep2_1_back hm1)) fun m2 hm2 => ?_
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hst := bv64_addsub_loop1_step htmL htcL htm1L htc1L hu58 hfit0 habnd hilt
        htmpref1 htcpref1 hcopyA hvm hvc
      exact ih (i + 1, ()) m2 (bv64_dec_measure hilt)
        ⟨_, _, hst.1, hst.2.1, sep2_2_back hm2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
         hst.2.2.2.2.2⟩
    · -- Loop 1 done -> Loop 2: copy `±B` into `[ttop + alen .. ttop + alen + blen)`
      dsimp only [Arg.val] at hige
      have hieq : i.toNat = alen.toNat := Nat.le_antisymm hile hige
      rw [hieq] at hcopyA
      clear ih hile hige hieq
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml2 =>
          ∃ (tm2 tc2 : List (BitVec 64)),
            tm2.length = unit.toNat ∧ tc2.length = unit.toNat ∧
            (array64 (bv64PtrTmon work unit) tm2 ⋆ array64 (bv64PtrTcoef work unit) tc2 ⋆ Rtc)
              ml2 ∧
            j.toNat ≤ blen.toNat ∧
            tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
            tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
            (∀ u < j.toNat,
              tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
              tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
                if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
                else tcoef.getD (bbase.toNat + u) 0#64))
        (fun (j, ()) _ => blen.toNat - j.toNat)
        (fun J2 hJ2 => ?_) (fun J2 ((j : BitVec 64), ()) ml2 hj_inv ih2 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJ2 _ ml ⟨tm1, tc1, htm1L, htc1L, hml, Nat.zero_le _, rfl, rfl,
          fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
      · rcases hj_inv with ⟨tm2, tc2, htm2L, htc2L, hml2, hjle, htmpref2, htcpref2, hcopyB⟩
        clear hml; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
        · dsimp only [Arg.val] at hjlt
          have hbbjU : bbase.toNat + j.toNat < unit.toNat :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _)
              (Nat.le_trans hbbnd (bv64_le_of_add_le hfitA))
          have hdstU : ttop.toNat + alen.toNat + j.toNat < unit.toNat :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hfit0
          have hbbj64 : bbase.toNat + j.toNat < 2 ^ 64 := Nat.lt_trans hbbjU huLt64
          have hdst64 : ttop.toNat + alen.toNat + j.toNat < 2 ^ 64 := Nat.lt_trans hdstU huLt64
          have hvm : bbase.toNat + j.toNat < tm2.length := htm2L ▸ hbbjU
          have hvc : bbase.toNat + j.toNat < tc2.length := htc2L ▸ hbbjU
          refine wp_add2_mul_add (wp_add_mul_add (wp_load_array64
            (addr_add_mul8 (bv64PtrTmon work unit) bbase j hbbj64) hvm (sep2_1 hml2) ?_))
          refine wp_store_array64
            (addr_add2_mul8 (bv64PtrTmon work unit) ttop alen j hdst64) (htm2L ▸ hdstU)
            (sep2_1 hml2) fun mS1 hmS1 => ?_
          refine wp_add_mul_add (wp_load_array64
            (addr_add_mul8 (bv64PtrTcoef work unit) bbase j hbbj64) hvc
            (sep2_2 (sep2_1_back hmS1)) ?_)
          have hsrcC := bv64_addsub_srcC htcL htc2L hfit0 hbbnd hjlt htcpref1 htcpref2 hvc
          refine wp_jnz_ne (fun hnegNe => ?_) fun hnegEq => ?_
          · -- `neg_b != 0`
            dsimp only [Arg.val] at hnegNe
            refine wp_add2_mul_add (wp_step_sub_i64 (wp_store_array64
              (addr_add2_mul8 (bv64PtrTcoef work unit) ttop alen j hdst64) (htc2L ▸ hdstU)
              (sep2_2 (sep2_1_back hmS1)) fun m2 hm2 => ?_))
            refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            have hcv : 0 - tc2[bbase.toNat + j.toNat]'hvc =
                if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
                else tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
              rw [hsrcC]; split <;> first | rfl | contradiction
            have hst := bv64_addsub_loop2_step htmL htcL htm2L htc2L hu58 hfit0 hbbnd hjlt
              htmpref1 htmpref2 htcpref2 hcopyB hvm hcv
            exact ih2 (j + 1, ()) m2 (bv64_dec_measure hjlt)
              ⟨_, _, hst.1, hst.2.1, sep2_2_back hm2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
               hst.2.2.2.2.2⟩
          · -- `neg_b == 0`
            dsimp only [Arg.val] at hnegEq
            refine wp_add2_mul_add (wp_store_array64
              (addr_add2_mul8 (bv64PtrTcoef work unit) ttop alen j hdst64) (htc2L ▸ hdstU)
              (sep2_2 (sep2_1_back hmS1)) fun m2 hm2 => ?_)
            refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            have hcv : tc2[bbase.toNat + j.toNat]'hvc =
                if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
                else tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
              rw [hsrcC]; split <;> first | contradiction | rfl
            have hst := bv64_addsub_loop2_step htmL htcL htm2L htc2L hu58 hfit0 hbbnd hjlt
              htmpref1 htmpref2 htcpref2 hcopyB hvm hcv
            exact ih2 (j + 1, ()) m2 (bv64_dec_measure hjlt)
              ⟨_, _, hst.1, hst.2.1, sep2_2_back hm2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
               hst.2.2.2.2.2⟩
        · -- `j == blen`: call `crp_bv64_combine` and store result slot
          dsimp only [Arg.val] at hjge
          have hjeq : j.toNat = blen.toNat := Nat.le_antisymm hjle hjge
          rw [hjeq] at hcopyB
          have hwm2 := hreTC tm2 tc2 ml2 htm2L htc2L hml2
          clear hml2 hreTC ih2 hjle hjge hjeq
          obtain ⟨htm2p, htc2p, hmonV2⟩ := bv64_addsub_pre_combine htm1L htm2L hu58 hwf httEq
            hfit0 habnd hbbnd htmpref1 htcpref1 htmpref2 htcpref2 hcopyA hcopyB
          have hal_bl_lt : alen.toNat + blen.toNat < 2 ^ 64 :=
            bv64_lt_2p64 hu58
              (Nat.le_trans (Nat.le_add_left _ ttop.toNat) (Nat.add_assoc _ _ _ ▸ hfit0))
          have habFit : ttop.toNat + (alen + blen).toNat ≤ unit.toNat := by
            rw [bv64_add_toNat alen blen hal_bl_lt]; exact Nat.add_assoc _ _ _ ▸ hfit0
          refine wp_step_add_i64 (call_step hComb (work, unit, ttop, alen + blen, ())
            ⟨hdr, pool, tm2, tc2, tmpMon, tmpCoef, ix, ix2, (hdr.getD 0 0#64).toNat, R, hwm2,
             hpL ▸ hwf.2.1, habFit, hmonV2,
             fun k hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' mem3 hmC hhdr'Eq hkLe
               htmpref3 htcpref3 hmonV3 hcombDen => ?_⟩)
          dsimp only
          obtain ⟨hh'L, _, htm'L, htc'L, _, RhdrC, hsepHC, hreHC⟩ := bv64WorkMem_split_hdr hmC
          clear hmC hwm2
          refine wp_mul_add (wp_step_add_i64
            (wp_store_array64 (addr_mul8_imm work 1) (hh'L ▸ by decide) hsepHC fun m1 hm1 => ?_))
          refine wp_mul_add (wp_step_sub_i64
            (wp_store_array64 (addr_mul8_imm work 2) (bv64_set_lt (hh'L ▸ by decide))
              hm1 fun m2 hm2 => ?_))
          refine wp_add_sub_mul_add (wp_store_array64
            (addr_slot_sub work 64 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe)
            (bv64_set_lt (bv64_set_lt (hh'L ▸ hhL ▸ hhAB))) hm2 fun m3 hm3 => ?_)
          refine wp_add_sub_mul_add (wp_store_array64
            (addr_slot_sub work 128 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe)
            (bv64_set_lt (bv64_set_lt (bv64_set_lt (hh'L ▸ hhL ▸ hhAL)))) hm3 fun m4 hm4 => ?_)
          refine wp_add_sub_mul_add (wp_step_and_i64 (wp_store_array64
            (addr_slot_sub work 192 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe)
            (bv64_set_lt (bv64_set_lt (bv64_set_lt (bv64_set_lt (hh'L ▸ hhL ▸ hhAI)))))
            hm4 fun mF hmF => ?_))
          rw [wp_ret]; dsimp only [Arg.val] at hmF
          have hwmF := hreHC _ mF
            (bv64_len_set (bv64_len_set (bv64_len_set (bv64_len_set (bv64_len_set hh'L))))) hmF
          have hpost := bv64_op_addsub_post hh'L hpL htmL htm1L htm2L htm'L htcL htc1L htc2L
            htc'L hwf hideal hsp2 habEq halEq haiEq hbbEq hblEq hbiEq httEq hfit0 hu58
            hhdr'Eq hkLe (htmpref3.trans htm2p) (htcpref3.trans htc2p) htmpref2 htcpref2
            hcopyA hcopyB hmonV3 hcombDen
          dsimp only at hpost
          have h5Eq : (((((hdr'.set 1 (ttop + k)).set 2 (hdr[2]'hh2 - 1)).set
              (64 + ((hdr[2]'hh2).toNat - 2)) ttop).set
              (128 + ((hdr[2]'hh2).toNat - 2)) k).set
              (192 + ((hdr[2]'hh2).toNat - 2)) (aid &&& bid)) =
              ((((hdr'.set 1 (ttop + k)).set 2 (hdr.getD 2 0#64 - 1#64)).set
                (64 + ((hdr.getD 2 0#64).toNat - 2)) ttop).set
                (128 + ((hdr.getD 2 0#64).toNat - 2)) k).set
                (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid &&& bid) := by
            rw [← hspEq]; rfl
          rw [← h5Eq] at hpost
          exact hQ 1#64 _ tmon' tcoef' tmpMon' tmpCoef' ix' ix2' mF hwmF fun _ => ⟨hsp2, hpost⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
