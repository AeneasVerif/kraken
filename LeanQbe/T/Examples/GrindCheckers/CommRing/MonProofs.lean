/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.MonProofs`: WP Proofs for Shared Monomial & Sort Kernels

Proves (`<= std3`, `0` sorry):
* `crp_min_wp`
* `crp_mon_cmp_wp`
* `crp_mon_mul_wp`
* `crp_merge_pass_wp`
* `crp_sort_ix_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Opaque Head-Only WP Steppers & Separation Helpers -/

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

private theorem wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_neg_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [.bits 32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (-a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.neg (.bits 32)) (a, ())) k) m := by
  rw [wp_let_neg_eq]; dsimp only [lift1]; exact hk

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

private theorem wp_add2_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d e : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (e.val + (a.val + b.val + c.val) * d.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p1.1, c, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, d, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (e, .var p3.1, ())) k) m :=
  wp_step_add_i64 (wp_step_add_i64 (wp_mul_add hk))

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

private theorem wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_uge_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_sle_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : wp Γ Q X t m) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .sle i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; exact ⟨fun _ => ht, fun _ => he⟩

private theorem call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X)
    (hv : vals args = vs) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem addr_mul8_var (p x : BitVec 64) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  Common.addr_mul8 p x x.toNat rfl

private theorem addr_add1_add_mul8 (p a i : BitVec 64) (h : a.toNat + 1 + i.toNat < 2 ^ 64) :
    p + (a + 1 + i) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + 1 + i.toNat)) :=
  Common.addr_mul8 p (a + 1 + i) _
    (bv64_add3_toNat a 1#64 i (by simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using h))

private theorem getElem_eq_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 :=
  Common.getElem_eq_getD l 0#64 hi hij

private theorem mon_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

/-! ## 1. `crp_min_wp` -/

private theorem crp_min_wp_priv (Γ : Env) :
    ∀ xs m Q X, minSpec xs m Q X → Func.wp Γ crp_min_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [minSpec] at hQ
  unfold Func.wp crp_min_body; dsimp only [op1, op2]
  refine wp_jnz_ult (fun hlt => ?_) (fun hge => ?_)
  · rw [wp_ret]; dsimp only [vals, Arg.val] at hlt ⊢
    simp only [hlt, ↓reduceIte] at hQ; exact hQ
  · rw [wp_ret]; dsimp only [vals, Arg.val] at hge ⊢
    simp only [Nat.not_lt.mpr hge, ↓reduceIte] at hQ; exact hQ

/-- `crp_min` satisfies `minSpec`. -/
public theorem crp_min_wp (Γ : Env) :
    ∀ xs m Q X, minSpec xs m Q X → Func.wp Γ crp_min_body xs m Q X :=
  crp_min_wp_priv Γ

/-! ## 2. `crp_mon_cmp_wp` -/

private theorem crp_mon_cmp_wp_priv (Γ : Env) :
    ∀ xs m Q X, monCmpSpec xs m Q X → Func.wp Γ crp_mon_cmp_body xs m Q X := by
  rintro ⟨(pool : BitVec 64), (a : BitVec 64), (b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, top, R, hm, hfit, hva, hvb, hQ⟩
  rcases hva with ⟨haTop, htopLen, haEnd⟩
  rcases hvb with ⟨hbTop, _, hbEnd⟩
  have haLen : a.toNat < ps.length := Nat.lt_of_lt_of_le haTop htopLen
  have hbLen : b.toNat < ps.length := Nat.lt_of_lt_of_le hbTop htopLen
  have hretNeg1 : Q ((-(1 : BitVec 32)).signExtend 64, ()) mem :=
    hQ _ fun h => absurd h (by decide)
  have hretPos1 : Q ((1 : BitVec 32).signExtend 64, ()) mem :=
    hQ _ fun h => absurd h (by decide)
  unfold Func.wp crp_mon_cmp_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (addr_mul8_var pool a) haLen hm ?_)
  refine wp_mul_add (wp_load_array64 (addr_mul8_var pool b) hbLen hm ?_)
  refine wp_jnz_ult (fun _ => wp_step_neg_i32 (wp_step_sext32_64 (by rw [wp_ret]; exact hretNeg1)))
    fun hlaGe => ?_
  refine wp_jnz_ugt (fun _ => wp_step_sext32_64 (by rw [wp_ret]; exact hretPos1))
    fun hlaLe => ?_
  dsimp only [Arg.val] at hlaGe hlaLe
  have h1 : ps[a.toNat]'haLen = ps.getD a.toNat 0#64 := getElem_eq_getD0 ps haLen rfl
  have h2 : ps[b.toNat]'hbLen = ps.getD b.toNat 0#64 := getElem_eq_getD0 ps hbLen rfl
  have hla_eq_lb : ps.getD a.toNat 0#64 = ps.getD b.toNat 0#64 := by
    rw [← h1, ← h2]; exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hlaLe hlaGe)
  refine wp_loop_inv (ts := [i64])
    (fun x ml =>
      ml = mem ∧ x.1.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
      ∀ k < x.1.toNat, ps.getD (a.toNat + 1 + k) 0#64 = ps.getD (b.toNat + 1 + k) 0#64)
    (fun x _ => (ps.getD a.toNat 0#64).toNat - x.1.toNat)
    (fun J hJ => ?_) (fun J x ml hi ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · rcases x with ⟨i, ⟨⟩⟩; dsimp only at hi ih; rcases hi with ⟨hml, hile, heq⟩; subst ml
    dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt' => ?_) fun hige' => ?_
    · dsimp only [Arg.val] at hilt'
      have hilta : i.toNat < (ps.getD a.toNat 0#64).toNat := h1 ▸ hilt'
      have hiltb : i.toNat < (ps.getD b.toNat 0#64).toNat := hla_eq_lb ▸ hilta
      have hxaLt : a.toNat + 1 + i.toNat < ps.length := by omega
      have hxbLt : b.toNat + 1 + i.toNat < ps.length := by omega
      refine wp_add2_mul_add (wp_load_array64
        (addr_add1_add_mul8 pool a i (by omega)) hxaLt hm ?_)
      refine wp_add2_mul_add (wp_load_array64
        (addr_add1_add_mul8 pool b i (by omega)) hxbLt hm ?_)
      refine wp_jnz_ult
        (fun _ => wp_step_neg_i32 (wp_step_sext32_64 (by rw [wp_ret]; exact hretNeg1)))
        fun hxaGe => ?_
      refine wp_jnz_ugt
        (fun _ => wp_step_sext32_64 (by rw [wp_ret]; exact hretPos1))
        fun hxaLe => ?_
      dsimp only [Arg.val] at hxaGe hxaLe
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
      have hcur : ps.getD (a.toNat + 1 + i.toNat) 0#64 =
          ps.getD (b.toNat + 1 + i.toNat) 0#64 := by
        rw [← getElem_eq_getD0 ps hxaLt rfl, ← getElem_eq_getD0 ps hxbLt rfl]
        exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hxaLe hxaGe)
      refine ih (i + 1, ()) mem (by dsimp only; rw [hi1]; omega) ?_
      dsimp only; refine ⟨rfl, by omega, fun k hk => ?_⟩
      rw [hi1] at hk
      by_cases hki : k < i.toNat
      · exact heq k hki
      · have hke : k = i.toNat := by omega
        subst hke; exact hcur
    · dsimp only [Arg.val] at hige'
      have hieq : i.toNat = (ps.getD a.toNat 0#64).toNat :=
        Nat.le_antisymm hile (h1 ▸ hige')
      refine wp_step_sext32_64 ?_; rw [wp_ret]
      refine hQ _ fun _ => ?_
      unfold monSlice
      rw [← hla_eq_lb] at hbEnd ⊢
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      · intro k hk1 _
        simp only [List.length_take, List.length_drop] at hk1
        simp only [List.getElem_take, List.getElem_drop]
        rw [getElem_eq_getD0 ps (by omega) rfl, getElem_eq_getD0 ps (by omega) rfl]
        exact heq k (by omega)

/-- `crp_mon_cmp` satisfies `monCmpSpec`. -/
public theorem crp_mon_cmp_wp (Γ : Env) :
    ∀ xs m Q X, monCmpSpec xs m Q X → Func.wp Γ crp_mon_cmp_body xs m Q X :=
  crp_mon_cmp_wp_priv Γ

/-! ## 3. `crp_mon_mul_wp` -/

private def MonMulDenEq (ps ps' : List (BitVec 64)) (a b dst i j k : Nat) : Prop :=
  ∀ {α : Type} [CommSemiring α] (ctx : Context α),
    monWordsDen ctx ((ps'.drop (dst + 1)).take k) *
      (monWordsDen ctx ((monSlice ps a).drop i) *
        monWordsDen ctx ((monSlice ps b).drop j)) =
    monWordsDen ctx (monSlice ps a) * monWordsDen ctx (monSlice ps b)

private def monMulInv (pool a b dst : BitVec 64) (ps : List (BitVec 64)) (R : Mem 64 → Prop)
    (i j k : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ps' : List (BitVec 64),
    ps'.length = ps.length ∧
    (array64 pool ps' ⋆ R) ml ∧
    ps'.take dst.toNat = ps.take dst.toNat ∧
    i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
    j.toNat ≤ (ps.getD b.toNat 0#64).toNat ∧
    k.toNat ≤ i.toNat + j.toNat ∧
    MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat

private theorem monMul_step_left {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {hva : a.toNat + 1 + i.toNat < ps'.length}
    (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat)
      (ps'[a.toNat + 1 + i.toNat]'hva)) ⋆ R) ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) j (k + 1) ml := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
  have hwa_eq : ps'[a.toNat + 1 + i.toNat]'hva = ps[a.toNat + 1 + i.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref rfl (by omega) hva (by omega)
  refine ⟨_, mon_len_set hplen, hml, ?_, by omega, hjle, by omega, ?_⟩
  · rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
    exact hpref
  · intro α _ ctx
    rw [hk1, hi1, hwa_eq, drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (by omega)]
    have hsplitA := drop_take_succ_cons ps (a.toNat + 1)
      (ps.getD a.toNat 0#64).toNat i.toNat hi_lt (by omega)
    have hden' := hden ctx
    unfold monSlice at hden' ⊢
    rw [hsplitA] at hden'
    rw [monWordsDen_merge_left, hden']

private theorem monMul_step_right {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {hvb : b.toNat + 1 + j.toNat < ps'.length}
    (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat)
      (ps'[b.toNat + 1 + j.toNat]'hvb)) ⋆ R) ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R i (j + 1) (k + 1) ml := by
  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
  have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
  have hwb_eq : ps'[b.toNat + 1 + j.toNat]'hvb = ps[b.toNat + 1 + j.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref rfl (by omega) hvb (by omega)
  refine ⟨_, mon_len_set hplen, hml, ?_, hile, by omega, by omega, ?_⟩
  · rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
    exact hpref
  · intro α _ ctx
    rw [hk1, hj1, hwb_eq, drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (by omega)]
    have hsplitB := drop_take_succ_cons ps (b.toNat + 1)
      (ps.getD b.toNat 0#64).toNat j.toNat hj_lt (by omega)
    have hden' := hden ctx
    unfold monSlice at hden' ⊢
    rw [hsplitB] at hden'
    rw [monWordsDen_merge_right, hden']

private theorem monMul_step_both_cmp {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {hva : a.toNat + 1 + i.toNat < ps'.length} {hvb : b.toNat + 1 + j.toNat < ps'.length}
    (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat)
      ((((ps'[a.toNat + 1 + i.toNat]'hva) >>> 32) <<< 32) |||
        ((ps'[a.toNat + 1 + i.toNat]'hva &&& 0xFFFFFFFF#64) +
         (ps'[b.toNat + 1 + j.toNat]'hvb &&& 0xFFFFFFFF#64)))) ⋆ R) ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hva_ge : (ps'[b.toNat + 1 + j.toNat]'hvb >>> 32).toNat ≤
      (ps'[a.toNat + 1 + i.toNat]'hva >>> 32).toNat)
    (hva_le : (ps'[a.toNat + 1 + i.toNat]'hva >>> 32).toNat ≤
      (ps'[b.toNat + 1 + j.toNat]'hvb >>> 32).toNat)
    (hpsLt : ((ps'[a.toNat + 1 + i.toNat]'hva &&& 0xFFFFFFFF#64) +
      (ps'[b.toNat + 1 + j.toNat]'hvb &&& 0xFFFFFFFF#64)).toNat < 2 ^ 32)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) (j + 1) (k + 1) ml := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
  have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
  have hwa_eq : ps'[a.toNat + 1 + i.toNat]'hva = ps[a.toNat + 1 + i.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref rfl (by omega) hva (by omega)
  have hwb_eq : ps'[b.toNat + 1 + j.toNat]'hvb = ps[b.toNat + 1 + j.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref rfl (by omega) hvb (by omega)
  rw [hwa_eq, hwb_eq] at hva_ge hva_le hpsLt
  let wa := ps[a.toNat + 1 + i.toNat]'(by omega)
  let wb := ps[b.toNat + 1 + j.toNat]'(by omega)
  have hvar : wa >>> 32 = wb >>> 32 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hva_le hva_ge)
  have hpfit : monWordPow wa + monWordPow wb < 2 ^ 32 := by
    unfold monWordPow
    change ((wa &&& 0xFFFFFFFF#64) + (wb &&& 0xFFFFFFFF#64)).toNat < 2 ^ 32 at hpsLt
    have hpa : (wa &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hpb : (wb &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hpsLt
    exact hpsLt
  have hpsEq : (wa &&& 0xFFFFFFFF#64) + (wb &&& 0xFFFFFFFF#64) =
      BitVec.ofNat 64 (monWordPow wa + monWordPow wb) := by
    unfold monWordPow; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpkeq' : ps'.set (dst.toNat + 1 + k.toNat)
      ((((ps'[a.toNat + 1 + i.toNat]'hva) >>> 32) <<< 32) |||
        ((ps'[a.toNat + 1 + i.toNat]'hva &&& 0xFFFFFFFF#64) +
         (ps'[b.toNat + 1 + j.toNat]'hvb &&& 0xFFFFFFFF#64))) =
      ps'.set (dst.toNat + 1 + k.toNat)
        (packMonWord (wa >>> 32) (BitVec.ofNat 64 (monWordPow wa + monWordPow wb))) := by
    rw [hwa_eq, hwb_eq, hpsEq]
  refine ⟨_, mon_len_set hplen, hml, ?_, by omega, by omega, by omega, ?_⟩
  · rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
    exact hpref
  · intro α _ ctx
    rw [hk1, hi1, hj1, hpkeq', drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (by omega)]
    have hsplitA := drop_take_succ_cons ps (a.toNat + 1)
      (ps.getD a.toNat 0#64).toNat i.toNat hi_lt (by omega)
    have hsplitB := drop_take_succ_cons ps (b.toNat + 1)
      (ps.getD b.toNat 0#64).toNat j.toNat hj_lt (by omega)
    have hden' := hden ctx
    unfold monSlice at hden' ⊢
    rw [hsplitA, hsplitB] at hden'
    exact (monWordsDen_merge_both ctx _ _ _ wa wb hvar hpfit).trans hden'

private theorem monMul_exit_post {pool a b dst cap : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set dst.toNat k) ⋆ R) ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hfitDstCap : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ cap.toNat)
    (hcapLen : cap.toNat ≤ ps.length) (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat)
    (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hge : (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤ i.toNat + j.toNat)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat)
    (hQ : ∀ (r : BitVec 64) (ps' : List (BitVec 64)) (mem' : Mem 64),
      ps'.length = ps.length → (array64 pool ps' ⋆ R) mem' →
        ps'.take dst.toNat = ps.take dst.toNat →
        (r ≠ 0#64 → dst.toNat < r.toNat ∧ r.toNat ≤ cap.toNat ∧ MonValid ps' r.toNat dst.toNat ∧
          ∀ {α : Type} [CommSemiring α] (ctx : Context α),
            monWordsDen ctx (monSlice ps' dst.toNat) =
              monWordsDen ctx (monSlice ps a.toNat) * monWordsDen ctx (monSlice ps b.toNat)) →
        Q (r, ()) mem') :
    Q (dst + 1 + k, ()) ml := by
  have hi_eq : i.toNat = (ps.getD a.toNat 0#64).toNat := by omega
  have hj_eq : j.toNat = (ps.getD b.toNat 0#64).toNat := by omega
  have hr_toNat : (dst + 1 + k).toNat = dst.toNat + 1 + k.toNat :=
    bv64_add3_toNat dst 1#64 k (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)
  refine hQ (dst + 1 + k) (ps'.set dst.toNat k) _ (mon_len_set hplen) hml ?_ (fun _ => ?_)
  · rw [take_set_ge _ _ _ _ (Nat.le_refl _)]; exact hpref
  · have hpkDst : (ps'.set dst.toNat k).getD dst.toNat 0#64 = k :=
      getD_set_self _ _ _ _ (by omega)
    refine ⟨by omega, by omega,
      ⟨by omega, by rw [List.length_set]; omega, by rw [hpkDst]; omega⟩, fun ctx => ?_⟩
    have hms : monSlice (ps'.set dst.toNat k) dst.toNat =
        (ps'.drop (dst.toNat + 1)).take k.toNat := by
      unfold monSlice
      rw [hpkDst, drop_take_set_lt ps' (dst.toNat + 1) k.toNat dst.toNat k (by omega)]
    rw [hms]
    have hden' := hden ctx
    have hdropA : (monSlice ps a.toNat).drop i.toNat = [] := by
      apply List.drop_eq_nil_of_le
      unfold monSlice; rw [hi_eq]; simp only [List.length_take, List.length_drop]
      exact Nat.min_le_left _ _
    have hdropB : (monSlice ps b.toNat).drop j.toNat = [] := by
      apply List.drop_eq_nil_of_le
      unfold monSlice; rw [hj_eq]; simp only [List.length_take, List.length_drop]
      exact Nat.min_le_left _ _
    rw [hdropA, hdropB] at hden'
    simpa only [monWordsDen, Semiring.mul_one] using hden'

private theorem crp_mon_mul_wp_priv (Γ : Env) :
    ∀ xs m Q X, monMulSpec xs m Q X → Func.wp Γ crp_mon_mul_body xs m Q X := by
  rintro ⟨pool, a, b, dst, cap, ⟨⟩⟩ mem Q X
    ⟨ps, R, hm, hfit, hdstCap, hcapLen, hva, hvb, hQ⟩
  rcases hva with ⟨haDst, _, haEnd⟩
  rcases hvb with ⟨hbDst, _, hbEnd⟩
  have herr0 : ∀ ps' ml, ps'.length = ps.length → (array64 pool ps' ⋆ R) ml →
      ps'.take dst.toNat = ps.take dst.toNat → Q (0#64, ()) ml :=
    fun ps' ml hl hml hp => hQ 0#64 ps' ml hl hml hp (fun h => absurd rfl h)
  have haLen : a.toNat < ps.length := Nat.lt_of_lt_of_le haDst (Nat.le_trans hdstCap hcapLen)
  have hbLen : b.toNat < ps.length := Nat.lt_of_lt_of_le hbDst (Nat.le_trans hdstCap hcapLen)
  unfold Func.wp crp_mon_mul_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (addr_mul8_var pool a) haLen hm ?_)
  refine wp_mul_add (wp_load_array64 (addr_mul8_var pool b) hbLen hm ?_)
  refine wp_jnz_ugt (fun _ => by rw [wp_ret]; exact herr0 ps mem rfl hm rfl) fun hlaCap => ?_
  refine wp_jnz_ugt (fun _ => by rw [wp_ret]; exact herr0 ps mem rfl hm rfl) fun hlbCap => ?_
  refine wp_step_add_i64 (wp_jnz_uge
    (fun _ => by rw [wp_ret]; exact herr0 ps mem rfl hm rfl) fun hmaxkCap => ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt
    (fun _ => by rw [wp_ret]; exact herr0 ps mem rfl hm rfl) fun hdstRem => ?_))
  dsimp only [Arg.val] at hlaCap hlbCap hmaxkCap hdstRem
  have h1 : ps[a.toNat]'haLen = ps.getD a.toNat 0#64 := getElem_eq_getD0 ps haLen rfl
  have h2 : ps[b.toNat]'hbLen = ps.getD b.toNat 0#64 := getElem_eq_getD0 ps hbLen rfl
  have hmaxkEq : (ps[a.toNat]'haLen + ps[b.toNat]'hbLen).toNat =
      (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat := by
    rw [h1] at hlaCap; rw [h2] at hlbCap; rw [h1, h2]
    exact bv64_add_toNat _ _ (by omega)
  have hfitDstCap : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ cap.toNat := by
    have hc1 : (cap - 1).toNat = cap.toNat - 1 :=
      bv64_sub_ofNat_toNat cap 1 (by omega)
    have hc2 : (cap - 1 - (ps[a.toNat]'haLen + ps[b.toNat]'hbLen)).toNat =
        cap.toNat - 1 - ((ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hc1]; omega)), hc1, hmaxkEq]
    rw [hc2] at hdstRem; omega
  have hfitDst_ps : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length := Nat.le_trans hfitDstCap hcapLen
  clear hlaCap hlbCap hdstRem
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun x ml => monMulInv pool a b dst ps R x.1 x.2.1 x.2.2.1 ml)
    (fun x _ =>
      ((ps.getD a.toNat 0#64).toNat - x.1.toNat) + ((ps.getD b.toNat 0#64).toNat - x.2.1.toNat))
    (fun J hJ => ?_) (fun J x ml hi ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨ps, rfl, hm, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      fun ctx => by
        dsimp only
        rw [show (0 : BitVec 64).toNat = 0 from rfl]
        simp only [List.take_zero, List.drop_zero, monWordsDen, Semiring.one_mul]⟩
  · rcases x with ⟨i, j, k, ⟨⟩⟩; dsimp only at hi ih
    rcases hi with ⟨ps', hplen, hml, hpref, hile, hjle, hkle, hden⟩
    clear hm; dsimp only [Blocks.get_here]
    have hijEq : (i + j).toNat = i.toNat + j.toNat := bv64_add_toNat i j (by omega)
    refine wp_step_add_i64 (wp_jnz_ult (fun hijLt => ?_) fun hijGe => ?_)
    · dsimp only [Arg.val] at hijLt
      rw [hijEq, hmaxkEq] at hijLt
      have hdstLt : dst.toNat + 1 + k.toNat < ps'.length := by omega
      have hdst64 : dst.toNat + 1 + k.toNat < 2 ^ 64 := by omega
      refine wp_jnz_uge (fun hjGe => ?_) fun hjLt => ?_
      · -- `j >= lb`: take left
        dsimp only [Arg.val] at hjGe; rw [h2] at hjGe
        have hiLt : i.toNat < (ps.getD a.toNat 0#64).toNat := by omega
        have haIdxLt : a.toNat + 1 + i.toNat < ps'.length := by omega
        refine wp_add2_mul_add (wp_add2_mul_add
          (wp_load_array64 (addr_add1_add_mul8 pool a i (by omega)) haIdxLt hml ?_))
        refine wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml
          fun m1 hm1 => ?_
        refine wp_step_add_i64 (wp_step_add_i64 ?_)
        rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
        exact ih (i + 1, j, k + 1, ()) m1 (bv64_dec_measure_left hiLt)
          (monMul_step_left hplen hm1 hpref haEnd hfitDst_ps hfit hiLt hjle hkle hden)
      · -- `j < lb`
        dsimp only [Arg.val] at hjLt; rw [h2] at hjLt
        have hbIdxLt : b.toNat + 1 + j.toNat < ps'.length := by omega
        refine wp_jnz_uge (fun hiGe => ?_) fun hiLt => ?_
        · -- `i >= la`: take right
          dsimp only [Arg.val] at hiGe
          refine wp_add2_mul_add (wp_add2_mul_add
            (wp_load_array64 (addr_add1_add_mul8 pool b j (by omega)) hbIdxLt hml ?_))
          refine wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml
            fun m1 hm1 => ?_
          refine wp_step_add_i64 (wp_step_add_i64 ?_)
          rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
          exact ih (i, j + 1, k + 1, ()) m1 (bv64_dec_measure_right hjLt)
            (monMul_step_right hplen hm1 hpref hbEnd hfitDst_ps hfit hile hjLt hkle hden)
        · -- `i < la` and `j < lb`
          dsimp only [Arg.val] at hiLt; rw [h1] at hiLt
          have haIdxLt : a.toNat + 1 + i.toNat < ps'.length := by omega
          refine wp_add2_mul_add (wp_load_array64
            (addr_add1_add_mul8 pool a i (by omega)) haIdxLt hml ?_)
          refine wp_add2_mul_add (wp_load_array64
            (addr_add1_add_mul8 pool b j (by omega)) hbIdxLt hml ?_)
          refine wp_step_lshr_i64 (wp_step_lshr_i64 ?_)
          refine wp_jnz_ult (fun _ => ?_) fun hvaGe => ?_
          · -- `va < vb`: take left
            refine wp_add2_mul_add (wp_store_array64
              (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml fun m1 hm1 => ?_)
            refine wp_step_add_i64 (wp_step_add_i64 ?_)
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
            exact ih (i + 1, j, k + 1, ()) m1 (bv64_dec_measure_left hiLt)
              (monMul_step_left hplen hm1 hpref haEnd hfitDst_ps hfit hiLt hjle hkle hden)
          · refine wp_jnz_ugt (fun _ => ?_) fun hvaLe => ?_
            · -- `va > vb`: take right
              refine wp_add2_mul_add (wp_store_array64
                (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml fun m1 hm1 => ?_)
              refine wp_step_add_i64 (wp_step_add_i64 ?_)
              rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
              exact ih (i, j + 1, k + 1, ()) m1 (bv64_dec_measure_right hjLt)
                (monMul_step_right hplen hm1 hpref hbEnd hfitDst_ps hfit hile hjLt hkle hden)
            · -- `va == vb`: combine exponents
              refine wp_step_and_i64 (wp_step_and_i64 (wp_step_add_i64
                (wp_jnz_uge (fun _ => by rw [wp_ret]; exact herr0 ps' ml hplen hml hpref)
                  fun hpsLt => ?_)))
              refine wp_add2_mul_add (wp_step_shl_i64 (wp_step_or_i64
                (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml
                  fun m1 hm1 => ?_)))
              refine wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64 ?_))
              rw [wp_jump]; dsimp only [vals, Arg.val] at hvaGe hvaLe hpsLt hm1 ⊢
              exact ih (i + 1, j + 1, k + 1, ()) m1 (bv64_dec_measure_both hiLt hjLt)
                (monMul_step_both_cmp hplen hm1 hpref haEnd hbEnd hfitDst_ps hfit
                  hiLt hjLt hkle hvaGe hvaLe hpsLt hden)
    · -- Exit loop: `pool[dst] = k; return dst + 1 + k;`
      dsimp only [Arg.val] at hijGe
      rw [hijEq, hmaxkEq] at hijGe
      have hdstLen : dst.toNat < ps'.length := by omega
      refine wp_mul_add (wp_store_array64 (addr_mul8_var pool dst) hdstLen hml
        fun mF hmF => ?_)
      refine wp_step_add_i64 (wp_step_add_i64 ?_)
      rw [wp_ret]; dsimp only [vals, Arg.val] at hmF ⊢
      exact monMul_exit_post hplen hmF hpref hfitDstCap hcapLen hfit hile hjle hkle hijGe hden hQ

/-- `crp_mon_mul` satisfies `monMulSpec`. -/
public theorem crp_mon_mul_wp (Γ : Env) :
    ∀ xs m Q X, monMulSpec xs m Q X → Func.wp Γ crp_mon_mul_body xs m Q X :=
  crp_mon_mul_wp_priv Γ

/-! ## 4. `crp_merge_pass_wp` & `crp_sort_ix_wp` -/

private def mergeInnerInv (pool tmon ix ix2 : BitVec 64)
    (ps tms ixs ix2s_lo : List (BitVec 64)) (R : Mem 64 → Prop)
    (lo mid hi p q o : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ix2s' : List (BitVec 64),
    ix2s'.length = ix2s_lo.length ∧
    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s' ⋆ R) ml ∧
    ix2s'.take lo.toNat = ix2s_lo.take lo.toNat ∧
    lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
    mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
    o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
    (((ix2s'.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))

private theorem mergeInner_step_p {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {hvp : p.toNat < ixs.length}
    (hlen1 : ix2s1.length = ix2s_lo.length)
    (hmem : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆
      array64 ix2 (ix2s1.set o.toNat (ixs[p.toNat]'hvp)) ⋆ R) ml)
    (hpref1 : ix2s1.take lo.toNat = ix2s_lo.take lo.toNat)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (hfit : ix2s_lo.length < 2 ^ 59)
    (hlo_p : lo.toNat ≤ p.toNat) (hp_lt : p.toNat < mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_hi : q.toNat ≤ hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (hperm1 : (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi (p + 1) q (o + 1) ml := by
  have _ := hfit
  have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat p (by omega)
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_toNat o (by omega)
  obtain ⟨htk, hperm'⟩ := listMerge_step_p hlo_p hp_lt hmid_q hq_hi hhi_i (hlen1 ▸ hhi_i2)
    ho_eq hpref1 rfl hperm1
  exact ⟨_, mon_len_set hlen1, hmem, htk, by omega, by omega, hmid_q, hq_hi,
    by omega, ho1 ▸ hp1 ▸ hperm'⟩

private theorem mergeInner_step_q {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {hvq : q.toNat < ixs.length}
    (hlen1 : ix2s1.length = ix2s_lo.length)
    (hmem : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆
      array64 ix2 (ix2s1.set o.toNat (ixs[q.toNat]'hvq)) ⋆ R) ml)
    (hpref1 : ix2s1.take lo.toNat = ix2s_lo.take lo.toNat)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (hfit : ix2s_lo.length < 2 ^ 59)
    (hlo_p : lo.toNat ≤ p.toNat) (hp_mid : p.toNat ≤ mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_lt : q.toNat < hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (hperm1 : (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p (q + 1) (o + 1) ml := by
  have _ := hfit
  have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_toNat q (by omega)
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_toNat o (by omega)
  obtain ⟨htk, hperm'⟩ := listMerge_step_q hlo_p hp_mid hmid_q hq_lt hhi_i (hlen1 ▸ hhi_i2)
    ho_eq hpref1 rfl hperm1
  exact ⟨_, mon_len_set hlen1, hmem, htk, hlo_p, hp_mid, by omega, by omega,
    by omega, ho1 ▸ hq1 ▸ hperm'⟩

private theorem crp_merge_pass_wp_priv (Γ : Env) (hMin : Γ.Has "crp_min" minSpec)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ crp_merge_pass_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, w, ⟨⟩⟩ mem Q X
    ⟨ps, tms, ixs, ix2s, top, R, hm, hpf, _htf, _hif, hi2f, hnt, hni, hni2, hwpos, hwlt,
      hixBnd, hmonV, hQ⟩
  unfold Func.wp crp_merge_pass_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun x ml =>
      ∃ ix2s_lo : List (BitVec 64),
        ix2s_lo.length = ix2s.length ∧
        (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s_lo ⋆ R) ml ∧
        x.1.toNat ≤ n.toNat ∧
        (ix2s_lo.take x.1.toNat).Perm (ixs.take x.1.toNat))
    (fun x _ => n.toNat - x.1.toNat)
    (fun J hJ => ?_) (fun J x ml hi_inv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨ix2s, rfl, hm, Nat.zero_le _, by
      dsimp only; rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero]
      exact List.Perm.refl _⟩
  · rcases x with ⟨lo, ⟨⟩⟩; dsimp only at hi_inv ih
    rcases hi_inv with ⟨ix2s_lo, hlen_lo, hml_lo, hlo_le, hperm_lo⟩
    clear hm; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hlo_lt => ?_) fun hlo_ge => ?_
    · dsimp only [Arg.val] at hlo_lt
      refine wp_step_add_i64 (call_step hMin (lo + w, n, ()) ?_ rfl)
      dsimp only [minSpec]
      refine wp_step_add_i64 (wp_step_add_i64 (call_step hMin (lo + w + w, n, ()) ?_ rfl))
      dsimp only [minSpec]
      have hlow : (lo + w).toNat = lo.toNat + w.toNat := bv64_add_toNat lo w (by omega)
      have hlow2 : (lo + w + w).toNat = lo.toNat + w.toNat + w.toNat :=
        bv64_add3_toNat lo w w (by omega)
      rcases mergePass_mid_hi_bounds hlo_lt hwpos hlow hlow2 with
        ⟨hmid_lo, hmid_hi, hhi_n, hlo_lt_hi⟩
      generalize (if (lo + w).toNat < n.toNat then lo + w else n) = mid at hmid_lo hmid_hi ⊢
      generalize (if (lo + w + w).toNat < n.toNat then lo + w + w else n) = hi
        at hmid_hi hhi_n hlo_lt_hi ⊢
      have hhi_i : hi.toNat ≤ ixs.length := Nat.le_trans hhi_n hni
      have hhi_i2 : hi.toNat ≤ ix2s_lo.length := hlen_lo ▸ Nat.le_trans hhi_n hni2
      have hfit_lo : ix2s_lo.length < 2 ^ 59 := hlen_lo ▸ hi2f
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun x ml1 =>
          mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi x.1 x.2.1 x.2.2.1 ml1)
        (fun x _ => hi.toNat - x.2.2.1.toNat)
        (fun J1 hJ1 => ?_) (fun J1 x ml1 h1 ih1 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJ1 _ ml ⟨ix2s_lo, rfl, hml_lo, rfl, Nat.le_refl _, hmid_lo, Nat.le_refl _,
          hmid_hi, by dsimp only; rw [Nat.sub_self, Nat.sub_self, Nat.add_zero],
          listMerge_init_perm ixs ix2s_lo hmid_lo hmid_hi hhi_i⟩
      · rcases x with ⟨p, q, o, ⟨⟩⟩; dsimp only at h1 ih1
        rcases h1 with ⟨ix2s1, hlen1, hml1, hpref1, hlo_p, hp_mid, hmid_q, hq_hi, ho_eq, hperm1⟩
        clear hml_lo; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun ho_lt => ?_) fun ho_ge => ?_
        · dsimp only [Arg.val] at ho_lt
          have hoLt2 : o.toNat < ix2s1.length := by omega
          refine wp_jnz_uge (fun hq_ge => ?_) fun hq_lt => ?_
          · -- `q >= hi`: take `p`
            dsimp only [Arg.val] at hq_ge
            have hp_lt : p.toNat < mid.toNat := by omega
            have hpLtI : p.toNat < ixs.length := by omega
            refine wp_mul_add (wp_mul_add
              (wp_load_array64 (addr_mul8_var ix p) hpLtI (sep4_3 hml1) ?_))
            refine wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hml1) fun m2 hm2 => ?_
            refine wp_step_add_i64 (wp_step_add_i64 ?_)
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            exact ih1 (p + 1, q, o + 1, ()) m2 (bv64_dec_measure ho_lt)
              (mergeInner_step_p hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                hlo_p hp_lt hmid_q hq_hi ho_eq hperm1)
          · -- `q < hi`
            dsimp only [Arg.val] at hq_lt
            have hqLtI : q.toNat < ixs.length := by omega
            refine wp_jnz_uge (fun hp_ge => ?_) fun hp_lt => ?_
            · -- `p >= mid`: take `q`
              dsimp only [Arg.val] at hp_ge
              refine wp_mul_add (wp_mul_add
                (wp_load_array64 (addr_mul8_var ix q) hqLtI (sep4_3 hml1) ?_))
              refine wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hml1) fun m2 hm2 => ?_
              refine wp_step_add_i64 (wp_step_add_i64 ?_)
              rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
              exact ih1 (p, q + 1, o + 1, ()) m2 (bv64_dec_measure ho_lt)
                (mergeInner_step_q hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                  hlo_p hp_mid hmid_q hq_lt ho_eq hperm1)
            · -- `p < mid` and `q < hi`: compare `tmon[ix[p]]` vs `tmon[ix[q]]`
              dsimp only [Arg.val] at hp_lt
              have hpLtI : p.toNat < ixs.length := by omega
              have hip_bnd : (ixs[p.toNat]'hpLtI).toNat < n.toNat := by
                rw [getElem_eq_getD0 ixs hpLtI rfl]; exact hixBnd p.toNat (by omega)
              have hiq_bnd : (ixs[q.toNat]'hqLtI).toNat < n.toNat := by
                rw [getElem_eq_getD0 ixs hqLtI rfl]; exact hixBnd q.toNat (by omega)
              have hipLtT : (ixs[p.toNat]'hpLtI).toNat < tms.length :=
                Nat.lt_of_lt_of_le hip_bnd hnt
              have hiqLtT : (ixs[q.toNat]'hqLtI).toNat < tms.length :=
                Nat.lt_of_lt_of_le hiq_bnd hnt
              refine wp_mul_add (wp_load_array64 (addr_mul8_var ix p) hpLtI (sep4_3 hml1) ?_)
              refine wp_mul_add (wp_load_array64 (addr_mul8_var ix q) hqLtI (sep4_3 hml1) ?_)
              refine wp_mul_add
                (wp_load_array64 (addr_mul8_var tmon (ixs[p.toNat]'hpLtI)) hipLtT (sep4_2 hml1) ?_)
              refine wp_mul_add
                (wp_load_array64 (addr_mul8_var tmon (ixs[q.toNat]'hqLtI)) hiqLtT (sep4_2 hml1) ?_)
              have ht_ip : MonValid ps top (tms[(ixs[p.toNat]'hpLtI).toNat]'hipLtT).toNat := by
                rw [getElem_eq_getD0 tms hipLtT rfl]; exact hmonV _ hip_bnd
              have ht_iq : MonValid ps top (tms[(ixs[q.toNat]'hqLtI).toNat]'hiqLtT).toNat := by
                rw [getElem_eq_getD0 tms hiqLtT rfl]; exact hmonV _ hiq_bnd
              refine call_step hCmp
                (pool, tms[(ixs[p.toNat]'hpLtI).toNat]'hipLtT,
                 tms[(ixs[q.toNat]'hqLtI).toNat]'hiqLtT, ())
                ⟨ps, top, _, sep4_1 hml1, hpf, ht_ip, ht_iq, fun _ _ => ?_⟩ rfl
              dsimp only
              refine wp_step_sext32_64 (wp_jnz_sle_any ?_ ?_)
              · -- `cmp <= 0`: take `p`
                refine wp_mul_add (wp_store_array64 (addr_mul8_var ix2 o) hoLt2
                  (sep4_4 hml1) fun m2 hm2 => ?_)
                refine wp_step_add_i64 (wp_step_add_i64 ?_)
                rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
                exact ih1 (p + 1, q, o + 1, ()) m2 (bv64_dec_measure ho_lt)
                  (mergeInner_step_p hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                    hlo_p hp_lt hmid_q hq_hi ho_eq hperm1)
              · -- `cmp > 0`: take `q`
                refine wp_mul_add (wp_store_array64 (addr_mul8_var ix2 o) hoLt2
                  (sep4_4 hml1) fun m2 hm2 => ?_)
                refine wp_step_add_i64 (wp_step_add_i64 ?_)
                rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
                exact ih1 (p, q + 1, o + 1, ()) m2 (bv64_dec_measure ho_lt)
                  (mergeInner_step_q hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                    hlo_p hp_mid hmid_q hq_lt ho_eq hperm1)
        · -- Exit inner loop (`o == hi`): jump to outer `J (hi, ())`
          dsimp only [Arg.val] at ho_ge
          have ho_hi : o.toNat = hi.toNat := Nat.le_antisymm (by omega) ho_ge
          have hp_eq : p.toNat = mid.toNat := by omega
          have hq_eq : q.toNat = hi.toNat := by omega
          rw [hp_eq, hq_eq, ho_hi] at hperm1
          simp only [Nat.sub_self, List.take_zero, List.append_nil] at hperm1
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact ih (hi, ()) ml1 (by dsimp only; exact Nat.sub_lt_sub_left hlo_lt hlo_lt_hi)
            ⟨ix2s1, hlen1.trans hlen_lo, hml1, hhi_n,
             listMerge_pass_combine (Nat.le_trans hmid_lo hmid_hi) hperm_lo hpref1 hperm1⟩
    · -- Exit outer loop (`lo == n`)
      dsimp only [Arg.val] at hlo_ge
      rw [wp_ret]
      have hlo_eq : lo.toNat = n.toNat := Nat.le_antisymm hlo_le hlo_ge
      rw [hlo_eq] at hperm_lo
      exact hQ ix2s_lo ml hlen_lo hml_lo hperm_lo

/-- `crp_merge_pass` satisfies `mergePassSpec`. -/
public theorem crp_merge_pass_wp (Γ : Env) (hMin : Γ.Has "crp_min" minSpec)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ crp_merge_pass_body xs m Q X :=
  crp_merge_pass_wp_priv Γ hMin hCmp

private theorem crp_sort_ix_wp_priv (Γ : Env) (hPass : Γ.Has "crp_merge_pass" mergePassSpec) :
    ∀ xs m Q X, sortIxSpec xs m Q X → Func.wp Γ crp_sort_ix_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, ⟨⟩⟩ mem Q X
    ⟨ps, tms, ixs, ix2s, top, R, hm, hpf, htf, hif, hi2f, hnt, hni, hni2, hmonV, hQ⟩
  unfold Func.wp crp_sort_ix_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun x ml =>
      ∃ ixs1 : List (BitVec 64),
        ixs1.length = ixs.length ∧
        (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs1 ⋆ array64 ix2 ix2s ⋆ R) ml ∧
        x.1.toNat ≤ n.toNat ∧
        ixs1.take x.1.toNat = (List.range x.1.toNat).map (BitVec.ofNat 64))
    (fun x _ => n.toNat - x.1.toNat)
    (fun J hJ => ?_) (fun J x ml hi ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨ixs, rfl, hm, Nat.zero_le _, by
      dsimp only
      rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.range_zero,
        List.map_nil]⟩
  · rcases x with ⟨i, ⟨⟩⟩; dsimp only at hi ih
    rcases hi with ⟨ixs1, hlen1, hml1, hile, htake1⟩
    clear hm; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hi_lt => ?_) fun hi_ge => ?_
    · dsimp only [Arg.val] at hi_lt
      have hiLtI : i.toNat < ixs1.length := by omega
      refine wp_mul_add (wp_store_array64 (addr_mul8_var ix i) hiLtI (sep4_3 hml1)
        fun m2 hm2 => ?_)
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
      refine ih (i + 1, ()) m2 (bv64_dec_measure hi_lt)
        ⟨_, mon_len_set hlen1, sep4_3_back hm2, by dsimp only; omega, ?_⟩
      dsimp only
      rw [hi1, take_set_succ ixs1 i.toNat i (by omega), htake1,
        range_map_succ (BitVec.ofNat 64), BitVec.ofNat_toNat]
      rfl
    · dsimp only [Arg.val] at hi_ge
      have hieq : i.toNat = n.toNat := Nat.le_antisymm hile hi_ge
      rw [hieq] at htake1
      clear ih hile hi_ge hieq
      refine wp_loop_inv (ts := [i64])
        (fun x ml2 =>
          ∃ (ixs2 ix2s2 : List (BitVec 64)),
            ixs2.length = ixs.length ∧ ix2s2.length = ix2s.length ∧
            (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs2 ⋆ array64 ix2 ix2s2 ⋆ R) ml2 ∧
            0 < x.1.toNat ∧ x.1.toNat < 2 ^ 60 ∧
            (ixs2.take n.toNat).Perm ((List.range n.toNat).map (BitVec.ofNat 64)))
        (fun x _ => 2 ^ 60 - x.1.toNat)
        (fun J2 hJ2 => ?_) (fun J2 x ml2 hw ih2 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJ2 _ ml ⟨ixs1, ix2s, hlen1, rfl, hml1, by decide, by decide, by rw [htake1]⟩
      · rcases x with ⟨w, ⟨⟩⟩; dsimp only at hw ih2
        rcases hw with ⟨ixs2, ix2s2, hlen2, hlen2b, hml2, hwpos, hwlt, hperm2⟩
        clear hml1 htake1; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun hw_n => ?_) fun _ => ?_
        · dsimp only [Arg.val] at hw_n
          have hixBnd := perm_range_getD_lt (by omega) (by omega) hperm2
          refine call_step hPass (pool, tmon, ix, ix2, n, w, ())
            ⟨ps, tms, ixs2, ix2s2, top, R, hml2, hpf, htf, hlen2 ▸ hif, hlen2b ▸ hi2f,
             hnt, hlen2 ▸ hni, hlen2b ▸ hni2, hwpos, hwlt, hixBnd, hmonV,
             fun ix2s3 mem3 hlen3 hm3 hperm3 => ?_⟩ rfl
          dsimp only; clear hml2
          refine wp_loop_inv (ts := [i64])
            (fun x mlc =>
              ∃ ixs3 : List (BitVec 64),
                ixs3.length = ixs.length ∧
                (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs3 ⋆
                 array64 ix2 ix2s3 ⋆ R) mlc ∧
                x.1.toNat ≤ n.toNat ∧
                ixs3.take x.1.toNat = ix2s3.take x.1.toNat)
            (fun x _ => n.toNat - x.1.toNat)
            (fun Jc hJc => ?_) (fun Jc x mlc hj ihc => ?_)
          · rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hJc _ mem3 ⟨ixs2, hlen2, hm3, Nat.zero_le _, by
              dsimp only; rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero]; rfl⟩
          · rcases x with ⟨j, ⟨⟩⟩; dsimp only at hj ihc
            rcases hj with ⟨ixs3, hlen3a, hmlc, hjle, htakec⟩
            clear hm3; dsimp only [Blocks.get_here]
            refine wp_jnz_ult (fun hj_lt => ?_) fun hj_ge => ?_
            · dsimp only [Arg.val] at hj_lt
              have hjLtI : j.toNat < ixs3.length := by omega
              have hjLtI2 : j.toNat < ix2s3.length := by omega
              refine wp_mul_add (wp_mul_add
                (wp_load_array64 (addr_mul8_var ix2 j) hjLtI2 (sep4_4 hmlc) ?_))
              refine wp_store_array64 (addr_mul8_var ix j) hjLtI (sep4_3 hmlc) fun mc2 hmc2 => ?_
              refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hmc2 ⊢
              have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
              refine ihc (j + 1, ()) mc2 (bv64_dec_measure hj_lt)
                ⟨_, mon_len_set hlen3a, sep4_3_back hmc2, by dsimp only; omega, ?_⟩
              dsimp only
              rw [hj1, take_set_succ ixs3 j.toNat _ (by omega), htakec]
              exact (List.take_succ_eq_append_getElem hjLtI2).symm
            · dsimp only [Arg.val] at hj_ge
              have hjeq : j.toNat = n.toNat := Nat.le_antisymm hjle hj_ge
              rw [hjeq] at htakec
              refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
              have hww := bv64_add_self_toNat w (by omega)
              exact ih2 (w + w, ()) mlc
                (by dsimp only; exact Nat.sub_lt_sub_left hwlt (by omega))
                ⟨ixs3, ix2s3, hlen3a, hlen3.trans hlen2b, hmlc,
                 by dsimp only; omega, by dsimp only; omega,
                 by rw [htakec]; exact hperm3.trans hperm2⟩
        · rw [wp_ret]
          exact hQ ixs2 ix2s2 ml2 hlen2 hlen2b hml2 hperm2

/-- `crp_sort_ix` satisfies `sortIxSpec`. -/
public theorem crp_sort_ix_wp (Γ : Env) (hPass : Γ.Has "crp_merge_pass" mergePassSpec) :
    ∀ xs m Q X, sortIxSpec xs m Q X → Func.wp Γ crp_sort_ix_body xs m Q X :=
  crp_sort_ix_wp_priv Γ hPass

end LeanQbe.T.Examples.GrindCheckers.CommRing
