/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntArithProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.IntCombineProofs`: Profile B Copy / Scan / Combine WP Proofs

Proves (`<= std3`, `0` sorry):
* Targeted workspace splitters for Profile B polynomial operations.
* `crp_int_copy_terms_wp`, `crp_int_scan_group_wp`, `crp_int_combine_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext

/-! ## 1. Opaque Step Helpers, Workspace Splitters, & Algebraic Helpers -/

private theorem zsmul_add_distrib {α : Type} [CommRing α] (a b : Int) (x : α) :
    (a + b) • x = a • x + b • x := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul,
    Ring.intCast_add, Semiring.right_distrib]

public theorem zsmul_neg_eq {α : Type} [CommRing α] (a : Int) (x : α) :
    (-a) • x = -(a • x) := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.intCast_neg, Ring.neg_mul]

public theorem zsmul_zero_eq {α : Type} [CommRing α] (x : α) : (0 : Int) • x = 0 := by
  rw [Ring.zsmul_eq_intCast_mul, Ring.intCast_zero, Semiring.zero_mul]

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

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

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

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

private theorem call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {hint : InlineHint} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ hS, fun _ _ h => h, fun _ _ _ _ h => h⟩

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

private theorem sep13_to_scan {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A7 ⋆ (A5 ⋆ A6 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_scan {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A7 ⋆ (A5 ⋆ A6 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_sort {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A2 ⋆ A3 ⋆ A7 ⋆ A8 ⋆ (A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_sort {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A2 ⋆ A3 ⋆ A7 ⋆ A8 ⋆ (A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_hdr_tmp {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A1 ⋆ A5 ⋆ A6 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_hdr_tmp {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A5 ⋆ A6 ⋆ (A2 ⋆ A3 ⋆ A4 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_copy {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ (A1 ⋆ A2 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_copy {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ (A1 ⋆ A2 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_to_tmc {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m) :
    (A3 ⋆ A4 ⋆ (A1 ⋆ A2 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep13_of_tmc {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A3 ⋆ A4 ⋆ (A1 ⋆ A2 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R)) m) :
    (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep5_2 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_4 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep5_5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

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

private theorem ic_sep_combine_split {B C1 C2 G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C1 ⋆ C2) ⋆ G ⋆ H ⋆ R) m) : (B ⋆ C2 ⋆ G ⋆ H ⋆ (C1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem ic_sep_combine_unsplit {B C1 C2 G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C2 ⋆ G ⋆ H ⋆ (C1 ⋆ R)) m) : (B ⋆ (C1 ⋆ C2) ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem intWorkMem_split_scan {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ ix.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
       array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
       array64 (intPtrIx work unit) ix ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 →
        (array64 work hdr' ⋆ array64 (intPtrPool work) pool ⋆
         array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
         array64 (intPtrIx work unit) ix ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_scan hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ hh' hm' =>
      intWorkMem_of_sep hh' hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_scan hm')⟩

private theorem intWorkMem_split_sort {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
       array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆ Rrest) m ∧
      ∀ ix' ix2' m', ix'.length = unit.toNat → ix2'.length = unit.toNat →
        (array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
         array64 (intPtrIx work unit) ix' ⋆ array64 (intPtrIx2 work unit) ix2' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix' ix2'
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_sort hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ _ hi' hi2' hm' =>
      intWorkMem_of_sep hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hi' hi2' hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_sort hm')⟩

private theorem intWorkMem_split_hdr_tmp {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
       array64 (intPtrTmpCoef work unit) tmpCoef ⋆ Rrest) m ∧
      ∀ tmpMon' tmpCoef' m', tmpMon'.length = unit.toNat → tmpCoef'.length = unit.toNat →
        (array64 work hdr ⋆ array64 (intPtrTmpMon work unit) tmpMon' ⋆
         array64 (intPtrTmpCoef work unit) tmpCoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon' tmpCoef' ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_hdr_tmp hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ _ hm' hc' hsep' =>
      intWorkMem_of_sep hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hm' hc'
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_hdr_tmp hsep')⟩

private theorem intWorkMem_split_copy {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆
       array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
       Rrest) m ∧
      ∀ tmon' tcoef' m', tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆
         array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
         Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_copy hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ _ htm' htc' hsep' =>
      intWorkMem_of_sep hs.1 hs.2.1 htm' htc' hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_copy hsep')⟩

public theorem intWorkMem_split_tmc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ tmon' tcoef' m', tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr pool tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  have hs := intWorkMem_to_sep hm
  exact ⟨hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _,
    sep13_to_tmc hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ _ _ htm' htc' hsep' =>
      intWorkMem_of_sep hs.1 hs.2.1 htm' htc' hs.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (sep13_of_tmc hsep')⟩

/-! ## 2. `crp_int_copy_terms_wp`, `crp_int_scan_group_wp`, `crp_int_combine_wp` -/

/-- `crp_int_copy_terms` satisfies `intCopyTermsSpec` (identical C0 body to
    `crp_bv64_copy_terms`). -/
public theorem crp_int_copy_terms_wp (Γ : Env) :
    ∀ xs m Q X, intCopyTermsSpec xs m Q X → Func.wp Γ crp_int_copy_terms_body xs m Q X :=
  crp_bv64_copy_terms_wp Γ

private theorem int_scan_grp_prefix {pool bnPool bnPool' tmon tcoef ixs : List (BitVec 64)}
    {mtop btop btop' base n j : Nat}
    (hbPref : bnPool'.take btop = bnPool.take btop) (hbLe : btop ≤ btop')
    (hbLen : btop' ≤ bnPool'.length) (hn : n ≤ ixs.length)
    (hixBnd : ∀ u < n, (ixs.getD u 0#64).toNat < n)
    (hv : ∀ u < n, MonValid pool mtop (tmon.getD (base + u) 0#64).toNat ∧
      CoefValid bnPool btop (tcoef.getD (base + u) 0#64))
    (hmLen : mtop ≤ pool.length) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool' (gatherTerms tmon tcoef base ((ixs.take n).drop j)) =
        polyDenB ctx pool bnPool (gatherTerms tmon tcoef base ((ixs.take n).drop j)) := by
  intro α _ ctx
  have htv : TermsValidB pool mtop bnPool btop
      (gatherTerms tmon tcoef base ((ixs.take n).drop j)) := by
    intro t ht; unfold gatherTerms at ht; rw [List.mem_map] at ht
    rcases ht with ⟨idx, hidx, rfl⟩
    have hmemT : idx ∈ ixs.take n := List.mem_of_mem_drop hidx
    rw [List.mem_iff_getElem] at hmemT; rcases hmemT with ⟨u, hu, rfl⟩
    have huN : u < n := by simp [List.length_take] at hu; omega
    simp only [List.getElem_take]; rw [bv64_getElem_getD0 ixs (by omega) rfl]
    exact hv (ixs.getD u 0#64).toNat (hixBnd u huN)
  exact (polyDenB_prefix ctx rfl (Nat.le_refl mtop) hmLen hbPref hbLe hbLen htv).2

/-- `crp_int_scan_group` satisfies `intScanGroupSpec`. -/
public theorem crp_int_scan_group_wp (Γ : Env)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec)
    (hIntAdd : Γ.Has "crp_int_add" intAddSpec) :
    ∀ xs m Q X, intScanGroupSpec xs m Q X → Func.wp Γ crp_int_scan_group_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64),
      (i : BitVec 64), ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool0, bnA0, bnB0,
    bnOut0, mtop, R, hs⟩
  rcases hs with ⟨hm, hmtop, hbtop1, hbtopLe, hbn, hilt, hixBnd, hvAll, hQ⟩
  have hsp0 := intWorkMem_split_scan hm
  have hh0L := hsp0.1; have hpL := hsp0.2.1; have htmL := hsp0.2.2.1
  have htcL := hsp0.2.2.2.1; have hixL := hsp0.2.2.2.2.1; have hbp0L := hsp0.2.2.2.2.2.1
  have hu58 := hsp0.2.2.2.2.2.2.2.1
  rcases hsp0.2.2.2.2.2.2.2.2 with ⟨Rrest, hsep0, _⟩
  clear hsp0
  have huLt64 : unit.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
        (Nat.le_add_left _ 2048)) hu58) (by decide)
  have hiIx : i.toNat < ix.length :=
    hixL ▸ Nat.lt_of_lt_of_le hilt (Nat.le_trans (Nat.le_add_left _ _) hbn)
  have hidx0Lt : (ix[i.toNat]'hiIx).toNat < n.toNat := by
    rw [bv64_getElem_getD0 ix hiIx rfl]; exact hixBnd i.toNat hilt
  have hb0U : base.toNat + (ix[i.toNat]'hiIx).toNat < unit.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx0Lt _) hbn
  have hb064 := Nat.lt_trans hb0U huLt64
  have hm0Eq : tmon[base.toNat + (ix[i.toNat]'hiIx).toNat]'(htmL ▸ hb0U) =
      tmon.getD (base.toNat + (ix[i.toNat]'hiIx).toNat) 0#64 :=
    bv64_getElem_getD0 tmon (htmL ▸ hb0U) rfl
  have hsum0Eq : tcoef[base.toNat + (ix[i.toNat]'hiIx).toNat]'(htcL ▸ hb0U) =
      tcoef.getD (base.toNat + (ix[i.toNat]'hiIx).toNat) 0#64 :=
    bv64_getElem_getD0 tcoef (htcL ▸ hb0U) rfl
  have hm0V : MonValid pool mtop
      (tmon[base.toNat + (ix[i.toNat]'hiIx).toNat]'(htmL ▸ hb0U)).toNat := by
    rw [hm0Eq]; exact (hvAll _ hidx0Lt).1
  have hsum0V : CoefValid bnPool0 (hdr0.getD 7 0#64).toNat
      (tcoef[base.toNat + (ix[i.toNat]'hiIx).toNat]'(htcL ▸ hb0U)) := by
    rw [hsum0Eq]; exact (hvAll _ hidx0Lt).2
  unfold Func.wp crp_int_scan_group_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64 (wp_mul_add ?_)))))
  dsimp only [Arg.val]
  refine wp_mul_add (wp_load_array64
    (by dsimp only [Arg.val]; rw [intPtrIx_from_tcoef]; exact addr_mul8_var _ i)
    hiIx (sep5_5 hsep0) ?_)
  refine wp_add_mul_add ?_; dsimp only [Arg.val]
  refine wp_load_array64
    (addr_add_mul8 (intPtrTmon work unit) base _ hb064) (htmL ▸ hb0U) (sep5_3 hsep0) ?_
  refine wp_add_mul_add ?_; dsimp only [Arg.val]
  refine wp_load_array64
    (addr_add_mul8 (intPtrTcoef work unit) base _ hb064) (htcL ▸ hb0U) (sep5_4 hsep0) ?_
  refine wp_step_add_i64 ?_
  clear hsep0
  generalize hm0G : tmon[base.toNat + (ix[i.toNat]'hiIx).toNat]'(htmL ▸ hb0U) = m0 at hm0Eq hm0V ⊢
  generalize hsum0G : tcoef[base.toNat + (ix[i.toNat]'hiIx).toNat]'(htcL ▸ hb0U) = sum0
    at hsum0Eq hsum0V ⊢
  clear hm0G hsum0G
  refine wp_join_group (ts := [i64, i64])
    (fun (sum, j, ()) mJ =>
      ∃ (hdrJ bnPoolJ bnAJ bnBJ bnOutJ : List (BitVec 64)),
        (IntWorkMem work unit.toNat hdrJ pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPoolJ bnAJ bnBJ bnOutJ ⋆ R) mJ ∧
        (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdrJ.getD u 0#64 = hdr0.getD u 0#64) ∧
        (hdr0.getD 7 0#64).toNat ≤ (hdrJ.getD 7 0#64).toNat ∧
        (hdrJ.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
        bnPoolJ.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
        i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
        CoefValid bnPoolJ (hdrJ.getD 7 0#64).toNat sum ∧
        (∀ {α : Type} [CommRing α] (ctx : Context α),
          coefVal bnPoolJ sum • monWordsDen ctx (monSlice pool m0.toNat) +
            polyDenB ctx pool bnPoolJ
              (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop j.toNat)) =
          polyDenB ctx pool bnPool0
            (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop i.toNat))))
    ?_ ?_
  · -- After loop exit: store `work[14] = m0`, `work[15] = sum`, return `j`
    intro _ ⟨(sum : BitVec 64), (j : BitVec 64), ⟨⟩⟩ mJ ⟨hdrJ, bnPoolJ, bnAJ, bnBJ, bnOutJ,
      hwmJ, hhdrOth, hb1, hb2, hbPref, hij, hjn, hsumV, hdenJ⟩
    dsimp only [Blocks.get_here]
    obtain ⟨hhJL, _, _, _, _, _, _, Rj, hsepJ, hreJ⟩ := intWorkMem_split_hdr hwmJ
    clear hwmJ
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 14) (hhJL ▸ by decide)
      hsepJ fun m1 hm1 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_imm work 15)
      (by rw [List.length_set, hhJL]; decide) hm1 fun m2 hm2 => ?_)
    dsimp only [Arg.val] at hm2
    have hh2L : ((hdrJ.set 14 m0).set 15 sum).length = 2048 := by
      rw [List.length_set, List.length_set, hhJL]
    have hwm2 := hreJ _ m2 hh2L hm2
    have hh214 : ((hdrJ.set 14 m0).set 15 sum).getD 14 0#64 = m0 := by
      rw [bv64_getD_set_ne _ 15 14 _ (by decide), bv64_getD_set_self _ 14 _ (hhJL ▸ by decide)]
    have hh215 : ((hdrJ.set 14 m0).set 15 sum).getD 15 0#64 = sum :=
      bv64_getD_set_self _ 15 _ (by rw [List.length_set, hhJL]; decide)
    have hh27 : ((hdrJ.set 14 m0).set 15 sum).getD 7 0#64 = hdrJ.getD 7 0#64 := by
      rw [bv64_getD_set_ne _ 15 7 _ (by decide), bv64_getD_set_ne _ 14 7 _ (by decide)]
    refine hQ j _ bnPoolJ bnAJ bnBJ bnOutJ m2 hwm2
      (fun u h7 h8 h9 h14 h15 => by
        rw [bv64_getD_set_ne _ 15 u _ h15.symm, bv64_getD_set_ne _ 14 u _ h14.symm]
        exact hhdrOth u h7 h8 h9 h14 h15)
      (by rw [hh27]; exact hb1) (by rw [hh27]; exact hb2) hbPref
      fun _ => ⟨hij, hjn, by rw [hh214]; exact hm0V, by rw [hh27, hh215]; exact hsumV,
        fun ctx => by rw [hh214, hh215]; exact hdenJ ctx⟩
  · -- Loop invariant
    intro J hJ
    refine wp_loop_inv (ts := [i64, i64])
      (fun (sum, j, ()) ml =>
        ∃ (hdrL bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
          (IntWorkMem work unit.toNat hdrL pool tmon tcoef tmpMon tmpCoef ix ix2
            bnPoolL bnAL bnBL bnOutL ⋆ R) ml ∧
          (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
          (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
          (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
          bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
          i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
          CoefValid bnPoolL (hdrL.getD 7 0#64).toNat sum ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            coefVal bnPoolL sum • monWordsDen ctx (monSlice pool m0.toNat) +
              polyDenB ctx pool bnPoolL
                (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop j.toNat)) =
            polyDenB ctx pool bnPool0
              (gatherTerms tmon tcoef base.toNat ((ix.take n.toNat).drop i.toNat))))
      (fun (_, j, ()) _ => n.toNat - j.toNat)
      (fun Jlp hJlp => ?_)
      (fun Jlp ((sum : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
    · rw [wp_jump]; dsimp only [vals, Arg.val]
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
          (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hilt (Nat.le_add_left _ _)))
          (Nat.lt_of_le_of_lt hbn huLt64))
      refine hJlp _ mem ⟨hdr0, bnPool0, bnA0, bnB0, bnOut0, hm, fun _ _ _ _ _ _ => rfl,
        Nat.le_refl _, hbtopLe, rfl,
        by rw [hi1]; exact Nat.lt_succ_self _,
        by rw [hi1]; exact hilt, hsum0V, fun ctx => ?_⟩
      rw [hi1, gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat i.toNat hilt
        (hixL ▸ Nat.le_trans (Nat.le_add_left _ _) hbn)]
      simp only [polyDenB, hm0Eq, hsum0Eq, bv64_getElem_getD0 ix hiIx rfl]
    · rcases hinv with ⟨hdrL, bnPoolL, bnAL, bnBL, bnOutL, hwmL, hhdrOth,
        hb1, hb2, hbPref, hij, hjn, hsumV, hdenL⟩
      clear hm
      dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hjlt => ?_) fun _ => ?_
      · -- `j < n`
        dsimp only [Arg.val] at hjlt
        have hspL := intWorkMem_split_scan hwmL
        have hbpLL := hspL.2.2.2.2.2.1
        rcases hspL.2.2.2.2.2.2.2.2 with ⟨Rl, hsepL, _⟩
        clear hspL
        have hjIx : j.toNat < ix.length :=
          hixL ▸ Nat.lt_of_lt_of_le hjlt (Nat.le_trans (Nat.le_add_left _ _) hbn)
        have hidxjLt : (ix[j.toNat]'hjIx).toNat < n.toNat := by
          rw [bv64_getElem_getD0 ix hjIx rfl]; exact hixBnd j.toNat hjlt
        have hbjU : base.toNat + (ix[j.toNat]'hjIx).toNat < unit.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidxjLt _) hbn
        have hbj64 := Nat.lt_trans hbjU huLt64
        refine wp_mul_add (wp_load_array64
          (by dsimp only [Arg.val]; rw [intPtrIx_from_tcoef]; exact addr_mul8_var _ j)
          hjIx (sep5_5 hsepL) ?_)
        refine wp_add_mul_add ?_; dsimp only [Arg.val]
        refine wp_load_array64
          (addr_add_mul8 (intPtrTmon work unit) base _ hbj64) (htmL ▸ hbjU) (sep5_3 hsepL) ?_
        have hmjEq : tmon[base.toNat + (ix[j.toNat]'hjIx).toNat]'(htmL ▸ hbjU) =
            tmon.getD (base.toNat + (ix[j.toNat]'hjIx).toNat) 0#64 :=
          bv64_getElem_getD0 tmon (htmL ▸ hbjU) rfl
        have hmjV : MonValid pool mtop
            (tmon[base.toNat + (ix[j.toNat]'hjIx).toNat]'(htmL ▸ hbjU)).toNat := by
          rw [hmjEq]; exact (hvAll _ hidxjLt).1
        refine call_step hCmp ⟨pool, mtop, _, sep5_2 hsepL,
          by rw [hpL]; omega, hmjV, hm0V, ?_⟩
        intro cmp hcmpRes
        dsimp only [vals, Tup.map, Arg.val] at hcmpRes ⊢
        refine wp_step_sext32_64 (wp_jnz_ne
          (fun _ => by
            rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hJ (sum, j, ()) ml
              ⟨hdrL, bnPoolL, bnAL, bnBL, bnOutL, hwmL, hhdrOth, hb1, hb2, hbPref,
                hij, hjn, hsumV, hdenL⟩)
          fun hcmp0 => ?_)
        dsimp only [Arg.val] at hcmp0
        have hsliceEq := hcmpRes hcmp0
        refine wp_add_mul_add ?_; dsimp only [Arg.val]
        refine wp_load_array64
          (addr_add_mul8 (intPtrTcoef work unit) base _ hbj64) (htcL ▸ hbjU) (sep5_4 hsepL) ?_
        clear hsepL
        have hcjEq : tcoef[base.toNat + (ix[j.toNat]'hjIx).toNat]'(htcL ▸ hbjU) =
            tcoef.getD (base.toNat + (ix[j.toNat]'hjIx).toNat) 0#64 :=
          bv64_getElem_getD0 tcoef (htcL ▸ hbjU) rfl
        have hcjV : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
            (tcoef[base.toNat + (ix[j.toNat]'hjIx).toNat]'(htcL ▸ hbjU)) := by
          rw [hcjEq]
          exact (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) (hvAll _ hidxjLt).2).1
        refine call_step hIntAdd ⟨hdrL, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2,
          bnPoolL, bnAL, bnBL, bnOutL, R, hwmL,
          Nat.le_trans hbtop1 hb1, hb2, hsumV, hcjV, ?_⟩
        intro sum' hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref haddP
        dsimp only [vals, Tup.map, Arg.val] at hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref haddP ⊢
        have htake0 := take_prefix_trans hb1 hbPref hb1Pref
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm1
            (fun u h7 h8 h9 h14 h15 =>
              (hhdr1Oth u h7 h8 h9 h14 h15).trans (hhdrOth u h7 h8 h9 h14 h15))
            (Nat.le_trans hb1 hb1_1) hb1_2 htake0 (fun h => absurd rfl h))
          fun hsumNz => ?_
        dsimp only [Arg.val] at hsumNz
        obtain ⟨hsum'V, hsum'Val⟩ := haddP hsumNz
        have hj1 : (j + 1).toNat = j.toNat + 1 :=
          Common.bv64_add1_toNat j (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_trans hjlt (Nat.lt_succ_self _)))
            (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left _ _) hbn))
              (by omega)))
        refine wp_step_add_i64 ?_
        rw [wp_jump]; dsimp only [vals, Arg.val]
        refine ih (sum', j + 1, ()) m1 (by dsimp only; rw [hj1]; omega)
          ⟨hdr1, bnPool1, bnA1, bnB1, bnOut1, hm1,
            fun u h7 h8 h9 h14 h15 =>
              (hhdr1Oth u h7 h8 h9 h14 h15).trans (hhdrOth u h7 h8 h9 h14 h15),
            Nat.le_trans hb1 hb1_1, hb1_2, htake0,
            by rw [hj1]; exact Nat.lt_succ_of_lt hij,
            by rw [hj1]; exact hjlt, hsum'V, fun ctx => ?_⟩
        have hprev := hdenL ctx
        rw [gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat j.toNat hjlt
          (hixL ▸ Nat.le_trans (Nat.le_add_left _ _) hbn)] at hprev
        simp only [polyDenB] at hprev
        rw [← hmjEq, ← hcjEq, hsliceEq] at hprev
        have hbp1L : bnPool1.length = 4 * unit.toNat :=
          (intWorkMem_to_sep hm1).2.2.2.2.2.2.2.2.1
        have htailEq := (int_scan_grp_prefix (j := j.toNat + 1) htake0
            (Nat.le_trans hb1 hb1_1) (hbp1L ▸ hb1_2)
            (hixL ▸ Nat.le_trans (Nat.le_add_left _ _) hbn) hixBnd hvAll hmtop ctx).trans
          (int_scan_grp_prefix (j := j.toNat + 1) hbPref hb1 (hbpLL ▸ hb2)
            (hixL ▸ Nat.le_trans (Nat.le_add_left _ _) hbn) hixBnd hvAll hmtop ctx).symm
        rw [hj1, hsum'Val, htailEq, zsmul_add_distrib, AddCommMonoid.add_assoc, hprev]
      · -- `j >= n`: exit loop to join `J`
        rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJ (sum, j, ()) ml
          ⟨hdrL, bnPoolL, bnAL, bnBL, bnOutL, hwmL, hhdrOth, hb1, hb2, hbPref,
            hij, hjn, hsumV, hdenL⟩

/-- `crp_int_combine` satisfies `intCombineSpec`. -/
public theorem crp_int_combine_wp (Γ : Env)
    (hSort : Γ.Has "crp_sort_ix" sortIxSpec)
    (hScan : Γ.Has "crp_int_scan_group" intScanGroupSpec)
    (hCopy : Γ.Has "crp_int_copy_terms" intCopyTermsSpec) :
    ∀ xs m Q X, intCombineSpec xs m Q X → Func.wp Γ crp_int_combine_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (base : BitVec 64), (n : BitVec 64), ⟨⟩⟩
    mem Q X hspec
  rcases hspec with ⟨hdr0, pool, tmon, tcoef, tmpMon0, tmpCoef0, ix0, ix20, bnPool0, bnA0, bnB0,
    bnOut0, mtop, R, hs⟩
  rcases hs with ⟨hm, hmtop, hbtop1, hbtopLe, hbn, hvAll, hQ⟩
  unfold Func.wp crp_int_combine_body
  dsimp only [op1, op2]
  refine wp_jnz_eq (fun hn0B => ?_) fun _ => ?_
  · -- `n == 0`: return `1`
    dsimp only [Arg.val] at hn0B
    have hn0 : n.toNat = 0 := by rw [hn0B]; rfl
    refine hQ 1#64 hdr0 tmon tcoef tmpMon0 tmpCoef0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem hm
      (fun _ _ _ _ _ _ => rfl) (Nat.le_refl _) hbtopLe rfl rfl rfl fun _ =>
      ⟨by decide, Nat.zero_le _,
       fun _ hj => absurd hj (Nat.not_lt_zero _),
       fun _ => by rw [show (1#64 : BitVec 64).toNat - 1 = 0 from rfl, hn0]⟩
  · -- `n != 0`: sort indices, scan groups, copy back
    have hspS := intWorkMem_split_sort hm
    have hpL := hspS.1; have htmL := hspS.2.1
    have hix0L := hspS.2.2.1; have hix20L := hspS.2.2.2.1; have hu58 := hspS.2.2.2.2.2.1
    rcases hspS.2.2.2.2.2.2 with ⟨Rsort, hsepS, hreS⟩
    clear hspS
    have huLt64 : unit.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
          (Nat.le_add_left _ 2048)) hu58) (by decide)
    refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_mul_add
      (wp_mul_add (wp_mul_add (wp_mul_add (wp_mul_add ?_))))))))
    have hspT := array64_split (intPtrTmon work unit) tmon base.toNat
      (htmL ▸ Nat.le_trans (Nat.le_add_right _ _) hbn)
      (by rw [htmL]; omega)
    have hptrT : intPtrTmon work unit + base * 8 =
        intPtrTmon work unit + BitVec.ofNat 64 (8 * base.toNat) :=
      addr_mul8_var _ base
    have hsortM : (array64 (intPtrPool work) pool ⋆
        array64 (intPtrTmon work unit + base * 8) (tmon.drop base.toNat) ⋆
        array64 (intPtrIx work unit) ix0 ⋆ array64 (intPtrIx2 work unit) ix20 ⋆
        (array64 (intPtrTmon work unit) (tmon.take base.toNat) ⋆ Rsort)) mem := by
      rw [hptrT]; rw [hspT] at hsepS; exact ic_sep_combine_split hsepS
    clear hm hsepS
    refine call_step hSort ⟨pool, tmon.drop base.toNat, ix0, ix20, mtop, _,
      hsortM,
      by rw [hpL]; omega,
      by rw [List.length_drop, htmL]; omega,
      by rw [hix0L]; omega,
      by rw [hix20L]; omega,
      by dsimp only [vals, Tup.map, Arg.val]; rw [List.length_drop, htmL]; omega,
      by dsimp only [vals, Tup.map, Arg.val]; rw [hix0L]
         exact Nat.le_trans (Nat.le_add_left _ _) hbn,
      by dsimp only [vals, Tup.map, Arg.val]; rw [hix20L]
         exact Nat.le_trans (Nat.le_add_left _ _) hbn,
      fun j hj => by
        dsimp only [vals, Tup.map, Arg.val] at hj
        have hjlt : j < (tmon.drop base.toNat).length := by
          rw [List.length_drop, htmL]; omega
        rw [← bv64_getElem_getD0 _ hjlt rfl, List.getElem_drop,
          bv64_getElem_getD0 tmon (by rw [htmL]; omega) rfl]
        exact (hvAll j hj).1, ?_⟩
    intro ixS ix2S mS hixSL hix2SL hmS hperm
    dsimp only [vals, Tup.map, Arg.val] at hixSL hix2SL hmS hperm ⊢
    have hwmS : (IntWorkMem work unit.toNat hdr0 pool tmon tcoef tmpMon0 tmpCoef0 ixS ix2S
        bnPool0 bnA0 bnB0 bnOut0 ⋆ R) mS := by
      refine hreS ixS ix2S mS (hixSL.trans hix0L) (hix2SL.trans hix20L) ?_
      rw [hspT]; rw [hptrT] at hmS; exact ic_sep_combine_unsplit hmS
    have hixBnd : ∀ u < n.toNat, (ixS.getD u 0#64).toNat < n.toNat :=
      perm_range_getD_lt
        (by rw [hixSL, hix0L]; exact Nat.le_trans (Nat.le_add_left _ _) hbn)
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hbn) huLt64) hperm
    have htcL : tcoef.length = unit.toNat := (intWorkMem_to_sep hwmS).2.2.2.1
    clear hsortM hmS hreS
    refine wp_loop_inv (ts := [i64, i64])
      (fun (k, i, ()) ml =>
        ∃ (hdrL tmpML tmpCL bnPoolL bnAL bnBL bnOutL : List (BitVec 64)),
          (IntWorkMem work unit.toNat hdrL pool tmon tcoef tmpML tmpCL ixS ix2S
            bnPoolL bnAL bnBL bnOutL ⋆ R) ml ∧
          (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
          (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
          (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
          bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
          k.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
          (∀ u < k.toNat, MonValid pool mtop (tmpML.getD u 0#64).toNat ∧
            CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tmpCL.getD u 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool bnPoolL (polySlice tmpML tmpCL 0 k.toNat) +
              polyDenB ctx pool bnPoolL
                (gatherTerms tmon tcoef base.toNat ((ixS.take n.toNat).drop i.toNat)) =
            polyDenB ctx pool bnPool0 (polySlice tmon tcoef base.toNat n.toNat)))
      (fun (_, i, ()) _ => n.toNat - i.toNat)
      (fun Jlp hJlp => ?_)
      (fun Jlp ((k : BitVec 64), (i : BitVec 64), ()) ml hinv ih => ?_)
    · rw [wp_jump]; dsimp only [vals, Arg.val]
      refine hJlp _ mS ⟨hdr0, tmpMon0, tmpCoef0, bnPool0, bnA0, bnB0, bnOut0, hwmS,
        fun _ _ _ _ _ _ => rfl, Nat.le_refl _, hbtopLe, rfl, Nat.le_refl _, Nat.zero_le _,
        fun _ hu => absurd hu (Nat.not_lt_zero _), fun ctx => ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB,
        List.drop_zero, AddCommMonoid.zero_add]
      rw [polyDenB_perm ctx pool bnPool0 (gatherTerms_perm tmon tcoef base.toNat hperm),
        gatherTerms_range tmon tcoef base.toNat n.toNat
          (htmL ▸ hbn) (htcL ▸ hbn)
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hbn) huLt64)]
    · rcases hinv with ⟨hdrL, tmpML, tmpCL, bnPoolL, bnAL, bnBL, bnOutL, hwmL, hhdrOth,
        hb1, hb2, hbPref, hki, hin, htmpV, hdenL⟩
      clear hwmS
      dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
      · -- `i < n`: call `crp_int_scan_group`
        dsimp only [Arg.val] at hilt
        have hbpLL : bnPoolL.length = 4 * unit.toNat :=
          (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
        refine call_step hScan ⟨hdrL, pool, tmon, tcoef, tmpML, tmpCL, ixS, ix2S,
          bnPoolL, bnAL, bnBL, bnOutL, mtop, R, hwmL, hmtop,
          Nat.le_trans hbtop1 hb1, hb2, hbn, hilt, hixBnd,
          fun u hu => ⟨(hvAll u hu).1,
            (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) (hvAll u hu).2).1⟩, ?_⟩
        intro j hdr1 bnPool1 bnA1 bnB1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hscanP
        dsimp only [vals, Tup.map, Arg.val] at hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hscanP ⊢
        have htake0 := take_prefix_trans hb1 hbPref hb1Pref
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr1 tmon tcoef tmpML tmpCL ixS ix2S bnPool1 bnA1 bnB1 bnOut1 m1 hm1
            (fun u h7 h8 h9 h14 h15 =>
              (hhdr1Oth u h7 h8 h9 h14 h15).trans (hhdrOth u h7 h8 h9 h14 h15))
            (Nat.le_trans hb1 hb1_1) hb1_2 htake0 rfl rfl (fun h => absurd rfl h))
          fun hjNz => ?_
        dsimp only [Arg.val] at hjNz
        obtain ⟨hij, hjn, hm0V, hsumV, hscanDen⟩ := hscanP hjNz
        have hbp1L : bnPool1.length = 4 * unit.toNat :=
          (intWorkMem_to_sep hm1).2.2.2.2.2.2.2.2.1
        obtain ⟨hh1L, htmpML, htmpCL, _, _, Rht, hsepHT, hreHT⟩ := intWorkMem_split_hdr_tmp hm1
        clear hm1 hwmL
        have hkLtU : k.toNat < unit.toNat :=
          Nat.lt_of_le_of_lt hki (Nat.lt_of_lt_of_le hilt (Nat.le_trans (Nat.le_add_left _ _) hbn))
        have htmpV1 : ∀ u < k.toNat, MonValid pool mtop (tmpML.getD u 0#64).toNat ∧
            CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tmpCL.getD u 0#64) :=
          fun u hu => ⟨(htmpV u hu).1,
            (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) (htmpV u hu).2).1⟩
        have htmpDenEq : ∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool bnPool1 (polySlice tmpML tmpCL 0 k.toNat) =
              polyDenB ctx pool bnPoolL (polySlice tmpML tmpCL 0 k.toNat) := by
          intro α _ ctx
          have hkLeM : 0 + k.toNat ≤ tmpML.length := by
            rw [Nat.zero_add, htmpML]; exact Nat.le_of_lt hkLtU
          have hkLeC : 0 + k.toNat ≤ tmpCL.length := by
            rw [Nat.zero_add, htmpCL]; exact Nat.le_of_lt hkLtU
          have htv : TermsValidB pool mtop bnPoolL (hdrL.getD 7 0#64).toNat
              (polySlice tmpML tmpCL 0 k.toNat) := by
            intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
            have huK : u < k.toNat := (polySlice_length tmpML tmpCL 0 k.toNat hkLeM hkLeC) ▸ hu
            rw [polySlice_getElem tmpML tmpCL 0 k.toNat u huK hkLeM hkLeC,
              bv64_getElem_getD0 tmpML (by rw [htmpML]; omega) rfl,
              bv64_getElem_getD0 tmpCL (by rw [htmpCL]; omega) rfl]
            simpa only [Nat.zero_add] using htmpV u huK
          exact (polyDenB_prefix ctx rfl (Nat.le_refl mtop) hmtop hb1Pref hb1_1
            (hbp1L ▸ hb1_2) htv).2
        have hh14 : 14 < hdr1.length := hh1L ▸ by decide
        have hh15 : 15 < hdr1.length := hh1L ▸ by decide
        have h14Eq : hdr1[14]'hh14 = hdr1.getD 14 0#64 := bv64_getElem_getD0 hdr1 hh14 rfl
        have h15Eq : hdr1[15]'hh15 = hdr1.getD 15 0#64 := bv64_getElem_getD0 hdr1 hh15 rfl
        refine wp_mul_add (wp_load_array64 (i := 15) (addr_mul8_imm work 15) hh15
          (sep3_1 hsepHT) ?_)
        refine wp_jnz_eq (fun hsum1B => ?_) fun _ => ?_
        · -- `sum == 1` (zero): skip
          dsimp only [Arg.val] at hsum1B
          rw [wp_jump]; dsimp only [vals, Arg.val]
          refine ih (k, j, ()) m1 (by dsimp only; omega)
            ⟨hdr1, tmpML, tmpCL, bnPool1, bnA1, bnB1, bnOut1,
              hreHT tmpML tmpCL m1 htmpML htmpCL hsepHT,
              fun u h7 h8 h9 h14 h15 =>
                (hhdr1Oth u h7 h8 h9 h14 h15).trans (hhdrOth u h7 h8 h9 h14 h15),
              Nat.le_trans hb1 hb1_1, hb1_2, htake0,
              Nat.le_of_lt (Nat.lt_of_le_of_lt hki hij), hjn, htmpV1, fun ctx => ?_⟩
          have hs := hscanDen ctx
          have hsum1Eq : hdr1.getD 15 0#64 = 1#64 := h15Eq.symm.trans hsum1B
          rw [hsum1Eq, coefVal_one, zsmul_zero_eq, AddCommMonoid.zero_add] at hs
          rw [htmpDenEq ctx]; unfold gatherTerms; rw [hs]; exact hdenL ctx
        · -- `sum != 1`: emit `(work[14], sum)` to `tmp_mon[k], tmp_coef[k]`
          refine wp_mul_add (wp_mul_add (wp_load_array64 (i := 14) (addr_mul8_imm work 14) hh14
            (sep3_1 hsepHT) ?_))
          refine wp_store_array64 (addr_mul8_var (intPtrTmpMon work unit) k)
            (htmpML ▸ hkLtU) (sep3_2 hsepHT) fun m2 hm2 => ?_
          refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTmpCoef work unit) k)
            (htmpCL ▸ hkLtU) (sep3_3 (sep3_2_back hm2)) fun m3 hm3 => ?_)
          refine wp_step_add_i64 ?_
          rw [wp_jump]; dsimp only [vals, Arg.val] at hm3 ⊢
          have hk1 : (k + 1).toNat = k.toNat + 1 :=
            Common.bv64_add1_toNat k (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hkLtU) huLt64)
          have hwm3 := hreHT _ _ m3
            (by rw [List.length_set]; exact htmpML)
            (by rw [List.length_set]; exact htmpCL) (sep3_3_back hm3)
          refine ih (k + 1, j, ()) m3 (by dsimp only; omega)
            ⟨hdr1, _, _, bnPool1, bnA1, bnB1, bnOut1, hwm3,
              fun u h7 h8 h9 h14 h15 =>
                (hhdr1Oth u h7 h8 h9 h14 h15).trans (hhdrOth u h7 h8 h9 h14 h15),
              Nat.le_trans hb1 hb1_1, hb1_2, htake0,
              by rw [hk1]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hki hij), hjn,
              fun u hu => ?_, fun ctx => ?_⟩
          · rw [hk1] at hu
            by_cases huk : u = k.toNat
            · subst huk
              rw [bv64_getD_set_self _ _ _ (htmpML ▸ hkLtU),
                  bv64_getD_set_self _ _ _ (htmpCL ▸ hkLtU), h14Eq, h15Eq]
              exact ⟨hm0V, hsumV⟩
            · rw [bv64_getD_set_ne _ _ _ _ (Ne.symm huk),
                  bv64_getD_set_ne _ _ _ _ (Ne.symm huk)]
              exact htmpV1 u (by omega)
          · have hps : polySlice (tmpML.set k.toNat (hdr1[14]'hh14))
                (tmpCL.set k.toNat (hdr1[15]'hh15)) 0 (k.toNat + 1) =
                polySlice tmpML tmpCL 0 k.toNat ++
                  [(hdr1.getD 14 0#64, hdr1.getD 15 0#64)] := by
              rw [h14Eq, h15Eq]
              have hs := polySlice_succ (tmpML.set k.toNat (hdr1.getD 14 0#64))
                (tmpCL.set k.toNat (hdr1.getD 15 0#64)) 0 k.toNat
                (by rw [List.length_set, htmpML]; omega)
                (by rw [List.length_set, htmpCL]; omega)
              simp only [Nat.zero_add] at hs
              rw [List.getElem_set_self (by rw [List.length_set, htmpML]; exact hkLtU),
                List.getElem_set_self (by rw [List.length_set, htmpCL]; exact hkLtU)] at hs
              rw [hs, polySlice_prefix
                (bv64_take_set_ge tmpML k.toNat k.toNat _ (Nat.le_refl _))
                (bv64_take_set_ge tmpCL k.toNat k.toNat _ (Nat.le_refl _)) (by omega)
                (by rw [htmpML]; omega)
                (by rw [List.length_set, htmpML]; omega)
                (by rw [htmpCL]; omega)
                (by rw [List.length_set, htmpCL]; omega)]
            rw [hk1, hps, polyDenB_append, htmpDenEq ctx]
            simp only [polyDenB, AddCommMonoid.add_zero]
            rw [AddCommMonoid.add_assoc]; unfold gatherTerms
            rw [hscanDen ctx]; exact hdenL ctx
      · -- `i >= n`: copy `k` terms back and return `k + 1`
        dsimp only [Arg.val] at hige
        have hinEq : i.toNat = n.toNat := Nat.le_antisymm hin hige
        obtain ⟨_, _, htmpML, htmpCL, _, _, Rcp, hsepCp, hreCp⟩ := intWorkMem_split_copy hwmL
        clear hwmL
        have hkLeN : k.toNat ≤ n.toNat := Nat.le_trans hki hin
        have hbkLeU : base.toNat + k.toNat ≤ unit.toNat :=
          Nat.le_trans (Nat.add_le_add_left hkLeN _) hbn
        refine call_step hCopy ⟨tmon, tcoef, tmpML, tmpCL, Rcp, hsepCp,
          by rw [htmL]; omega,
          by rw [htcL]; omega,
          by rw [htmpML]; omega,
          by rw [htmpCL]; omega,
          by dsimp only [vals, Tup.map, Arg.val]; rw [htmL]; exact hbkLeU,
          by dsimp only [vals, Tup.map, Arg.val]; rw [htcL]; exact hbkLeU,
          by dsimp only [vals, Tup.map, Arg.val]; rw [htmpML]
             exact Nat.le_trans (Nat.le_add_left _ _) hbkLeU,
          by dsimp only [vals, Tup.map, Arg.val]; rw [htmpCL]
             exact Nat.le_trans (Nat.le_add_left _ _) hbkLeU, ?_⟩
        intro tmon' tcoef' mF htm'L htc'L hmF htmPref htcPref htmCp htcCp
        dsimp only [vals, Tup.map, Arg.val] at htm'L htc'L hmF htmPref htcPref htmCp htcCp ⊢
        refine wp_step_add_i64 ?_
        dsimp only [vals, Arg.val]
        have hwmF := hreCp tmon' tcoef' mF (htm'L.trans htmL) (htc'L.trans htcL) hmF
        have hk1 : (k + 1).toNat = k.toNat + 1 :=
          Common.bv64_add1_toNat k (Nat.lt_of_le_of_lt
            (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left _ _) hbkLeU))
            (by omega))
        refine hQ (k + 1) hdrL tmon' tcoef' tmpML tmpCL ixS ix2S bnPoolL bnAL bnBL bnOutL mF
          hwmF hhdrOth hb1 hb2 hbPref htmPref htcPref fun _ =>
          ⟨by rw [hk1]; exact Nat.le_add_left 1 _,
           by rw [hk1, Nat.add_sub_cancel]; exact hkLeN,
           fun u hu => ?_, fun ctx => ?_⟩
        · rw [hk1, Nat.add_sub_cancel] at hu
          have hmu := getD_of_drop_take_eq (u := u) htmCp hu
            (by rw [htm'L, htmL]; omega) (by rw [htmpML]; omega)
          have hcu := getD_of_drop_take_eq (u := u) htcCp hu
            (by rw [htc'L, htcL]; omega) (by rw [htmpCL]; omega)
          rw [hmu, hcu]; exact htmpV u hu
        · rw [hk1, Nat.add_sub_cancel]
          have hps : polySlice tmon' tcoef' base.toNat k.toNat =
              polySlice tmpML tmpCL 0 k.toNat := by
            unfold polySlice; rw [htmCp, htcCp, List.drop_zero, List.drop_zero]
          rw [hps]
          have hd := hdenL ctx
          rw [hinEq, List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
            at hd
          simpa only [gatherTerms, List.map_nil, polyDenB, AddCommMonoid.add_zero] using hd

/-! ## 3. Profile B (`[Lean.Grind.CommRing α]`) `CrpRpnKit` Instance `intRpnKit` -/

@[expose] public section

/-- Workspace non-header array bundle for Profile B (`IntWorkMem`). -/
structure IntRpnSt where
  pool : List (BitVec 64)
  tmon : List (BitVec 64)
  tcoef : List (BitVec 64)
  tmpMon : List (BitVec 64)
  tmpCoef : List (BitVec 64)
  ix : List (BitVec 64)
  ix2 : List (BitVec 64)
  bnPool : List (BitVec 64)
  bnA : List (BitVec 64)
  bnB : List (BitVec 64)
  bnOut : List (BitVec 64)

/-- Pure array-length and capacity invariant of `IntRpnSt`. -/
def IntRpnMemWf (unit : Nat) (st : IntRpnSt) : Prop :=
  st.pool.length = 3 * unit ∧ st.tmon.length = unit ∧ st.tcoef.length = unit ∧
  st.tmpMon.length = unit ∧ st.tmpCoef.length = unit ∧
  st.ix.length = unit ∧ st.ix2.length = unit ∧
  st.bnPool.length = 4 * unit ∧
  st.bnA.length = unit ∧ st.bnB.length = unit ∧ st.bnOut.length = unit ∧
  64 ≤ unit ∧ 2048 + 16 * unit < 2 ^ 58

/-- Separating-conjunction tail of `IntWorkMem` after `array64 work hdr`. -/
def IntRpnWorkTail (work : BitVec 64) (unit : Nat) (st : IntRpnSt) : Mem 64 → Prop :=
  array64 (work + BitVec.ofNat 64 (8 * 2048)) st.pool ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) st.tmon ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) st.tcoef ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) st.tmpMon ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) st.tmpCoef ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) st.ix ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) st.ix2 ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 9 * unit))) st.bnPool ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 13 * unit))) st.bnA ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 14 * unit))) st.bnB ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 15 * unit))) st.bnOut

/-- `CrpRpnKit` specialization for Profile B (all `[Lean.Grind.CommRing α]`). -/
noncomputable abbrev intRpnKit : CrpRpnKit.{1} where
  Idx := Σ' (α : Type), CommRing α
  RingOf := fun p => p.1
  instRing := fun p => p.2
  St := IntRpnSt
  WorkMem := fun work unit hdr st =>
    IntWorkMem work unit hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
      st.bnPool st.bnA st.bnB st.bnOut
  WorkTail := IntRpnWorkTail
  MemWf := IntRpnMemWf
  StateWf := fun unit hdr st => IntStateWf unit hdr st.pool st.tmon st.tcoef st.bnPool
  Extends := fun hdr st hdr' st' =>
    IntExtends hdr st.pool st.tmon st.tcoef st.bnPool hdr' st'.pool st'.tmon st'.tcoef st'.bnPool
  sliceDen := fun p ctx st base len =>
    @polyDenB p.1 p.2 ctx st.pool st.bnPool (polySlice st.tmon st.tcoef base len)
  workMem_iff := fun _ _ _ _ _ => by
    simp only [IntWorkMem, IntRpnMemWf, IntRpnWorkTail, sep_assoc, and_assoc]
  stateWf_stacks := fun hwf =>
    ⟨hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1,
     hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2⟩
  stateWf_of_hdr_core := fun hwf h0 h1 h7 hst =>
    ⟨by rw [h0]; exact hwf.1, by rw [h0]; exact hwf.2.1, hwf.2.2.1,
     by rw [h7]; exact hwf.2.2.2.1, by rw [h7]; exact hwf.2.2.2.2.1,
     by rw [h1]; exact hwf.2.2.2.2.2.1, hst.1, hst.2.1, hst.2.2.1,
     fun k hk => by rw [h0, h7]; rw [h1] at hk; exact hwf.2.2.2.2.2.2.2.2.2.1 k hk,
     hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  extends_refl := fun hdr st => intExtends_refl hdr st.pool st.tmon st.tcoef st.bnPool
  extends_trans := fun e1 e2 => intExtends_trans e1 e2
  extends_hdr_eq := fun e1 hg =>
    ⟨by rw [hg 0 (by decide)]; exact e1.1, by rw [hg 1 (by decide)]; exact e1.2.1,
     by rw [hg 7 (by decide)]; exact e1.2.2.1,
     e1.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.2.2.1,
     by rw [hg 3 (by decide)]; exact e1.2.2.2.2.2.2.2.1,
     by rw [hg 4 (by decide)]; exact e1.2.2.2.2.2.2.2.2.1,
     fun h hh => by
       rw [hg (256 + h) (by omega), hg (512 + h) (by omega)]
       exact e1.2.2.2.2.2.2.2.2.2.1 h hh,
     fun t ht => by
       rw [hg (768 + t) (by omega), hg (1280 + t) (by omega)]
       exact e1.2.2.2.2.2.2.2.2.2.2 t ht⟩
  extends_step_grow := fun h0 h1 h3 h7 h4 hhyp hstep =>
    ⟨by rw [h0]; exact Nat.le_refl _, by rw [h1]; exact Nat.le_refl _,
     by rw [h7]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, h3, h4, hhyp, hstep⟩
  extends_ttop_nh := fun e1 => ⟨e1.2.1, e1.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.1⟩
  sliceDen_zero := fun p _ _ _ => by
    let _ : CommRing p.1 := p.2
    simp [polySlice_zero, polyDenB]
  extends_sliceDen := fun hwf hm0 hm1 hext hwf' hb p ctx =>
    let _ : CommRing p.1 := p.2
    intExtends_polyDenB hwf hm0.1 hm1.1 hm0.2.1 hm1.2.1
      hm0.2.2.1 hm1.2.2.1 hm0.2.2.2.2.2.2.2.1 hm1.2.2.2.2.2.2.2.1 hext hwf' hb ctx

end

public section

theorem intRpnKit_ideal_iff (hdr : List (BitVec 64)) (st : IntRpnSt) :
    intRpnKit.IdealSound hdr st ↔ IntIdealSound hdr st.pool st.tmon st.tcoef st.bnPool :=
  ⟨fun h {α : Type} [inst : CommRing α] ctx hhyps => h ⟨α, inst⟩ ctx hhyps,
   fun h ⟨α, inst⟩ ctx hhyps => @h α inst ctx hhyps⟩

theorem intRpnKit_stkList_eq (p : Σ' (α : Type), CommRing α) (ctx : Context p.1)
    (hdr : List (BitVec 64)) (st : IntRpnSt) :
    ∀ s, intRpnKit.stkList p ctx hdr st s =
      @intStkList p.1 p.2 ctx hdr st.pool st.tmon st.tcoef st.bnPool s
  | 0 => rfl
  | s + 1 => congrArg (@intStkDen p.1 p.2 ctx hdr st.pool st.tmon st.tcoef st.bnPool s :: ·)
      (intRpnKit_stkList_eq p ctx hdr st s)

theorem int_has_mulSlices {Γ : Env} (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_mul_slices" intRpnKit.mulSlicesSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hab, hbb, hQ⟩
  refine hMul xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    hab, hbb,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, h10, h56, hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk, h10, h56,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_opAddSub {Γ : Env} (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_addsub" intRpnKit.opAddSubSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  refine hAdd xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨st.pool, tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr => ?_⟩
  obtain ⟨hsp2, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp2, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_opNeg {Γ : Env} (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_neg" intRpnKit.opNegSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  refine hNeg xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' tm' tc' bp' bo' m' hm' hpost =>
      hQ r hdr'
        ⟨st.pool, tm', tc', st.tmpMon, st.tmpCoef, st.ix, st.ix2, bp', st.bnA, st.bnB, bo'⟩
        m' hm' fun hr => ?_⟩
  obtain ⟨hsp1, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp1, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_opPow {Γ : Env} (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_op_pow" intRpnKit.opPowSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  refine hPow xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hsp1, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp1, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_powStep {Γ : Env} (hStep : Γ.Has "crp_int_pow_step" intPowStepSpec) :
    Γ.Has "crp_int_pow_step" intRpnKit.powStepSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    hePos, hrBnd, hcBnd,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk, hr', hc',
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

theorem int_has_evalStep {Γ : Env} (hStep : Γ.Has "crp_int_eval_step" intEvalStepSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_eval_step" intRpnKit.evalStepSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  refine hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, R, hm, hwf, (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun p (ctx : Context p.1) =>
      let _ : CommRing p.1 := p.2
      (intRpnKit_stkList_eq p ctx hdr' _ _).trans
        ((@(hrpn h0).2 p.1 p.2 ctx).trans
          (congrArg (rpnStepK ctx xs.2.2.1.toNat)
            (intRpnKit_stkList_eq p ctx hdr st _)).symm)⟩⟩

theorem int_has_evalRpn {Γ : Env} (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    Env.Has (fun s => Γ (bv64ToIntSym s)) "crp_bv64_eval_rpn" intRpnKit.evalRpnSpec := by
  intro xs m Q X hs; rcases hs with ⟨hdr, st, cs, R, hs⟩
  rcases hs with ⟨hm, hlen, hcs, hwf, hideal, hQ⟩
  refine hEval xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, hlen, hcs, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun p (ctx : Context p.1) =>
      let _ : CommRing p.1 := p.2
      (intRpnKit_stkList_eq p ctx hdr' _ _).trans
        ((@(hrpn h0).2 p.1 p.2 ctx).trans
          (congrArg (rpnLoopK ctx xs.2.2.2.1.toNat (wordStream cs))
            (intRpnKit_stkList_eq p ctx hdr st _)).symm)⟩⟩

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
