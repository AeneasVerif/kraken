/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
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

/-! ## 0. Opaque Head-Only WP Steppers & Lightweight Nat/BitVec Helpers -/

private theorem wp_step_neg_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [.bits 32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (-a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.neg (.bits 32)) (a, ())) k) m := by
  rw [wp_let_neg_eq]; dsimp only [lift1]; exact hk

private theorem wp_jnz_sle_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : wp Γ Q X t m) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .sle i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; exact ⟨fun _ => ht, fun _ => he⟩

private theorem lt64_of_lt59 {n : Nat} (h : n < 2 ^ 59) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem bv64_add1_lt59 (x : BitVec 64) {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 59) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hx hn)) (by decide))

private theorem addr_add1_add_mul8 (p a i : BitVec 64) (h : a.toNat + 1 + i.toNat < 2 ^ 64) :
    p + (a + 1 + i) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + 1 + i.toNat)) :=
  Common.addr_mul8 p (a + 1 + i) _ (bv64_add3_toNat a 1#64 i h)

private theorem getElem_eq_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 :=
  Common.getElem_eq_getD l 0#64 hi hij

private theorem nat_lt_add1_le {a l i n : Nat} (hi : i < l) (h : a + 1 + l ≤ n) :
    a + 1 + i < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (a + 1)) h

private theorem nat_dst_k_lt {dst la lb i j k n : Nat}
    (hfit : dst + 1 + la + lb ≤ n) (hk : k ≤ i + j) (hij : i + j < la + lb) :
    dst + 1 + k < n := by
  have h1 : dst + 1 + k < dst + 1 + (la + lb) :=
    Nat.add_lt_add_left (Nat.lt_of_le_of_lt hk hij) (dst + 1)
  rw [← Nat.add_assoc] at h1; exact Nat.lt_of_lt_of_le h1 hfit

private theorem nat_sub_eq_of_le {lo p mid q : Nat} (hlp : lo ≤ p) (hmq : mid ≤ q) :
    lo + (p - lo) + (q - mid) + 1 = lo + (p + 1 - lo) + (q - mid) ∧
    lo + (p - lo) + (q - mid) + 1 = lo + (p - lo) + (q + 1 - mid) := by
  rw [Nat.sub_add_comm hlp, Nat.sub_add_comm hmq]
  exact ⟨by rw [Nat.add_assoc, Nat.add_comm (q - mid) 1, ← Nat.add_assoc, Nat.add_assoc lo],
    Nat.add_assoc _ _ _⟩

private theorem nat_merge_le {lo p mid q hi : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi) :
    lo + (p - lo) + (q - mid) ≤ hi := by
  rw [Nat.add_sub_of_le hlp]
  have h1 := Nat.add_le_add_right hpm (q - mid); rw [Nat.add_sub_of_le hmq] at h1
  exact Nat.le_trans h1 hqh

private theorem nat_merge_plt {lo p mid q hi : Nat}
    (hlp : lo ≤ p) (hmq : mid ≤ q) (ho : lo + (p - lo) + (q - mid) < hi) (hq : hi ≤ q) :
    p < mid := by
  rw [Nat.add_sub_of_le hlp] at ho
  have h1 : p + (q - mid) < mid + (q - mid) := by
    rw [Nat.add_sub_of_le hmq]; exact Nat.lt_of_lt_of_le ho hq
  exact Nat.lt_of_add_lt_add_right h1

private theorem nat_merge_exit {lo p mid q hi : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (ho : hi ≤ lo + (p - lo) + (q - mid)) : p = mid ∧ q = hi := by
  rw [Nat.add_sub_of_le hlp] at ho
  have h1 := Nat.add_le_add_right hpm (q - mid); rw [Nat.add_sub_of_le hmq] at h1
  have hqe := Nat.le_antisymm hqh (Nat.le_trans ho h1); subst hqe
  have h2 : mid + (q - mid) ≤ p + (q - mid) := by rw [Nat.add_sub_of_le hmq]; exact ho
  exact ⟨Nat.le_antisymm hpm (Nat.le_of_add_le_add_right h2), rfl⟩

private theorem nat_fit_dst_cap {dst la lb cap : Nat}
    (hsum : la + lb < cap) (hrem : dst ≤ cap - 1 - (la + lb)) :
    dst + 1 + la + lb ≤ cap := by
  have h1 := Nat.le_trans (Nat.add_le_add_right hrem (la + lb))
    (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_sub_one_of_lt hsum)))
  have h2 : dst + 1 + la + lb = dst + (la + lb) + 1 := by
    rw [Nat.add_right_comm dst 1 la, Nat.add_right_comm (dst + la) 1 lb, Nat.add_assoc dst la lb]
  rw [h2]; exact Nat.le_trans (Nat.add_le_add_right h1 1)
    (Nat.le_of_eq (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hsum)))

private theorem nat_sum_eq_parts {a b la lb : Nat} (ha : a ≤ la) (hb : b ≤ lb)
    (hge : la + lb ≤ a + b) : a = la ∧ b = lb :=
  ⟨Nat.le_antisymm ha (Nat.le_of_add_le_add_right (Nat.le_trans hge (Nat.add_le_add_left hb a))),
   Nat.le_antisymm hb (Nat.le_of_add_le_add_left (Nat.le_trans hge (Nat.add_le_add_right ha b)))⟩

/-! ## 1. `crp_min_wp` -/

/-- `crp_min` satisfies `minSpec`. -/
public theorem crp_min_wp (Γ : Env) :
    ∀ xs m Q X, minSpec xs m Q X → Func.wp Γ crp_min_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [minSpec] at hQ
  unfold Func.wp crp_min_body; dsimp only [op1, op2]
  refine wp_jnz_ult (fun hlt => ?_) (fun hge => ?_)
  · rw [wp_ret]; dsimp only [vals, Arg.val] at hlt ⊢
    simp only [hlt, ↓reduceIte] at hQ; exact hQ
  · rw [wp_ret]; dsimp only [vals, Arg.val] at hge ⊢
    simp only [Nat.not_lt.mpr hge, ↓reduceIte] at hQ; exact hQ

/-! ## 2. `crp_mon_cmp_wp` -/

private def monCmpInv (a b : BitVec 64) (ps : List (BitVec 64)) (mem : Mem 64)
    (i : BitVec 64) (ml : Mem 64) : Prop :=
  ml = mem ∧ i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
    ∀ k < i.toNat, ps.getD (a.toNat + 1 + k) 0#64 = ps.getD (b.toNat + 1 + k) 0#64

/-- `crp_mon_cmp` satisfies `monCmpSpec`. -/
public theorem crp_mon_cmp_wp (Γ : Env) :
    ∀ xs m Q X, monCmpSpec xs m Q X → Func.wp Γ crp_mon_cmp_body xs m Q X := by
  rintro ⟨(pool : BitVec 64), (a : BitVec 64), (b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, top, R, hm, hfit, ⟨haTop, htopLen, haEnd⟩, ⟨hbTop, _, hbEnd⟩, hQ⟩
  have haLen : a.toNat < ps.length := Nat.lt_of_lt_of_le haTop htopLen
  have hbLen : b.toNat < ps.length := Nat.lt_of_lt_of_le hbTop htopLen
  have haPs : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ ps.length := Nat.le_trans haEnd htopLen
  have hbPs : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ ps.length := Nat.le_trans hbEnd htopLen
  have hretNeg1 : Q ((-(1 : BitVec 32)).signExtend 64, ()) mem := hQ _ fun h => absurd h (by decide)
  have hretPos1 : Q ((1 : BitVec 32).signExtend 64, ()) mem := hQ _ fun h => absurd h (by decide)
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
  refine wp_loop_inv (ts := [i64]) (fun x ml => monCmpInv a b ps mem x.1 ml)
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
      have hxaLt : a.toNat + 1 + i.toNat < ps.length := nat_lt_add1_le hilta haPs
      have hxbLt : b.toNat + 1 + i.toNat < ps.length := nat_lt_add1_le hiltb hbPs
      refine wp_add2_mul_add (wp_load_array64
        (addr_add1_add_mul8 pool a i (lt64_of_lt59 (Nat.lt_trans hxaLt hfit))) hxaLt hm ?_)
      refine wp_add2_mul_add (wp_load_array64
        (addr_add1_add_mul8 pool b i (lt64_of_lt59 (Nat.lt_trans hxbLt hfit))) hxbLt hm ?_)
      refine wp_jnz_ult
        (fun _ => wp_step_neg_i32 (wp_step_sext32_64 (by rw [wp_ret]; exact hretNeg1)))
        fun hxaGe => ?_
      refine wp_jnz_ugt
        (fun _ => wp_step_sext32_64 (by rw [wp_ret]; exact hretPos1)) fun hxaLe => ?_
      dsimp only [Arg.val] at hxaGe hxaLe
      refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      have hi1 := bv64_add1_lt59 i (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hxaLt) hfit
      have hcur : ps.getD (a.toNat + 1 + i.toNat) 0#64 = ps.getD (b.toNat + 1 + i.toNat) 0#64 := by
        rw [← getElem_eq_getD0 ps hxaLt rfl, ← getElem_eq_getD0 ps hxbLt rfl]
        exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hxaLe hxaGe)
      refine ih (i + 1, ()) mem
        (Nat.sub_lt_sub_left hilta (hi1 ▸ Nat.lt_succ_self _)) ⟨rfl, hi1 ▸ hilta, fun k hk => ?_⟩
      rw [hi1] at hk
      by_cases hki : k < i.toNat
      · exact heq k hki
      · exact eq_of_lt_succ_not_lt hk hki ▸ hcur
    · dsimp only [Arg.val] at hige'
      have hieq : i.toNat = (ps.getD a.toNat 0#64).toNat := Nat.le_antisymm hile (h1 ▸ hige')
      refine wp_step_sext32_64 ?_; rw [wp_ret]
      refine hQ _ fun _ => ?_
      unfold monSlice; rw [← hla_eq_lb] at hbPs ⊢
      have hlaSub := Nat.le_sub_of_add_le' haPs; have hlbSub := Nat.le_sub_of_add_le' hbPs
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop,
          Nat.min_eq_left hlaSub, Nat.min_eq_left hlbSub]
      · intro k hk1 _
        simp only [List.length_take, List.length_drop, Nat.min_eq_left hlaSub] at hk1
        simp only [List.getElem_take, List.getElem_drop]
        rw [getElem_eq_getD0 ps (nat_lt_add1_le hk1 haPs) rfl,
            getElem_eq_getD0 ps (nat_lt_add1_le hk1 hbPs) rfl]
        exact heq k (hieq.symm ▸ hk1)

/-! ## 3. `crp_mon_mul_wp` -/

private def MonMulDenEq (ps ps' : List (BitVec 64)) (a b dst i j k : Nat) : Prop :=
  ∀ {α : Type} [CommSemiring α] (ctx : Context α),
    monWordsDen ctx ((ps'.drop (dst + 1)).take k) *
      (monWordsDen ctx ((monSlice ps a).drop i) * monWordsDen ctx ((monSlice ps b).drop j)) =
    monWordsDen ctx (monSlice ps a) * monWordsDen ctx (monSlice ps b)

private def monMulInv (pool a b dst : BitVec 64) (ps : List (BitVec 64)) (R : Mem 64 → Prop)
    (i j k : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ps' : List (BitVec 64), ps'.length = ps.length ∧ (array64 pool ps' ⋆ R) ml ∧
    ps'.take dst.toNat = ps.take dst.toNat ∧ i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
    j.toNat ≤ (ps.getD b.toNat 0#64).toNat ∧ k.toNat ≤ i.toNat + j.toNat ∧
    MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat

private theorem monMul_step_left {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64} {hva : a.toNat + 1 + i.toNat < ps'.length}
    (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat) (ps'[a.toNat + 1 + i.toNat]'hva)) ⋆ R)
      ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤
      ps.length) (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat) (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) j (k + 1) ml := by
  have haDst := nat_lt_add1_le hi_lt haEnd
  have hdstPs := le_of_add_le_left (le_of_add_le_left (le_of_add_le_left hfitDst))
  have haPs := Nat.lt_of_lt_of_le haDst hdstPs
  have hdstK := nat_dst_k_lt hfitDst hkle (Nat.add_lt_add_of_lt_of_le hi_lt hjle)
  have hi1 := bv64_add1_lt59 i (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) haPs) hfit
  have hk1 := bv64_add1_lt59 k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstK) hfit
  refine ⟨_, len_set hplen, hml,
    by rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]; exact hpref,
    hi1 ▸ hi_lt, hjle, hk1 ▸ hi1 ▸ (Nat.add_right_comm i.toNat 1 j.toNat ▸ Nat.succ_le_succ hkle),
    fun ctx => ?_⟩
  rw [hk1, hi1, getElem_of_take_eq_getElem hpref rfl haDst hva haPs,
    drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (hplen ▸ hdstK)]
  have hden' := hden ctx; unfold monSlice at hden' ⊢
  rw [drop_take_succ_cons ps _ _ i.toNat hi_lt (Nat.le_trans haEnd hdstPs)] at hden'
  rw [monWordsDen_merge_left, hden']

private theorem monMul_step_right {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64} {hvb : b.toNat + 1 + j.toNat < ps'.length}
    (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat) (ps'[b.toNat + 1 + j.toNat]'hvb)) ⋆ R)
      ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤
      ps.length) (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat) (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R i (j + 1) (k + 1) ml := by
  have hbDst := nat_lt_add1_le hj_lt hbEnd
  have hdstPs := le_of_add_le_left (le_of_add_le_left (le_of_add_le_left hfitDst))
  have hbPs := Nat.lt_of_lt_of_le hbDst hdstPs
  have hdstK := nat_dst_k_lt hfitDst hkle (Nat.add_lt_add_of_le_of_lt hile hj_lt)
  have hj1 := bv64_add1_lt59 j (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbPs) hfit
  have hk1 := bv64_add1_lt59 k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstK) hfit
  refine ⟨_, len_set hplen, hml,
    by rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]; exact hpref,
    hile, hj1 ▸ hj_lt, hk1 ▸ hj1 ▸ Nat.succ_le_succ hkle, fun ctx => ?_⟩
  rw [hk1, hj1, getElem_of_take_eq_getElem hpref rfl hbDst hvb hbPs,
    drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (hplen ▸ hdstK)]
  have hden' := hden ctx; unfold monSlice at hden' ⊢
  rw [drop_take_succ_cons ps _ _ j.toNat hj_lt (Nat.le_trans hbEnd hdstPs)] at hden'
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
      (ps.getD b.toNat 0#64).toNat ≤ ps.length) (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat) (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hva_ge : (ps'[b.toNat + 1 + j.toNat]'hvb >>> 32).toNat ≤
      (ps'[a.toNat + 1 + i.toNat]'hva >>> 32).toNat)
    (hva_le : (ps'[a.toNat + 1 + i.toNat]'hva >>> 32).toNat ≤
      (ps'[b.toNat + 1 + j.toNat]'hvb >>> 32).toNat)
    (hpsLt : ((ps'[a.toNat + 1 + i.toNat]'hva &&& 0xFFFFFFFF#64) +
      (ps'[b.toNat + 1 + j.toNat]'hvb &&& 0xFFFFFFFF#64)).toNat < 2 ^ 32)
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) (j + 1) (k + 1) ml := by
  have haDst := nat_lt_add1_le hi_lt haEnd; have hbDst := nat_lt_add1_le hj_lt hbEnd
  have hdstPs := le_of_add_le_left (le_of_add_le_left (le_of_add_le_left hfitDst))
  have haPs := Nat.lt_of_lt_of_le haDst hdstPs; have hbPs := Nat.lt_of_lt_of_le hbDst hdstPs
  have hdstK := nat_dst_k_lt hfitDst hkle (Nat.add_lt_add hi_lt hj_lt)
  have hi1 := bv64_add1_lt59 i (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) haPs) hfit
  have hj1 := bv64_add1_lt59 j (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbPs) hfit
  have hk1 := bv64_add1_lt59 k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstK) hfit
  have hwa_eq := getElem_of_take_eq_getElem hpref rfl haDst hva haPs
  have hwb_eq := getElem_of_take_eq_getElem hpref rfl hbDst hvb hbPs
  rw [hwa_eq, hwb_eq] at hva_ge hva_le hpsLt
  let wa := ps[a.toNat + 1 + i.toNat]'haPs; let wb := ps[b.toNat + 1 + j.toNat]'hbPs
  have hvar : wa >>> 32 = wb >>> 32 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hva_le hva_ge)
  have hpa := Nat.lt_of_le_of_lt (bv64_and_le wa 0xFFFFFFFF#64) (by decide : 0xFFFFFFFF < 2 ^ 32)
  have hpb := Nat.lt_of_le_of_lt (bv64_and_le wb 0xFFFFFFFF#64) (by decide : 0xFFFFFFFF < 2 ^ 32)
  have hpfit : monWordPow wa + monWordPow wb < 2 ^ 32 := by
    unfold monWordPow
    change ((wa &&& 0xFFFFFFFF#64) + (wb &&& 0xFFFFFFFF#64)).toNat < 2 ^ 32 at hpsLt
    rwa [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hpa hpb) (by decide))]
      at hpsLt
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
  refine ⟨_, len_set hplen, hml,
    by rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]; exact hpref,
    hi1 ▸ hi_lt, hj1 ▸ hj_lt,
    by rw [hk1, hi1, hj1, Nat.add_right_comm]; exact Nat.le_succ_of_le (Nat.succ_le_succ hkle),
    fun ctx => ?_⟩
  rw [hk1, hi1, hj1, hpkeq', drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (hplen ▸ hdstK)]
  have hsplitA := drop_take_succ_cons ps (a.toNat + 1)
    (ps.getD a.toNat 0#64).toNat i.toNat hi_lt (Nat.le_trans haEnd hdstPs)
  have hsplitB := drop_take_succ_cons ps (b.toNat + 1)
    (ps.getD b.toNat 0#64).toNat j.toNat hj_lt (Nat.le_trans hbEnd hdstPs)
  have hden' := hden ctx; unfold monSlice at hden' ⊢
  rw [hsplitA, hsplitB] at hden'
  exact (monWordsDen_merge_both ctx _ _ _ wa wb hvar hpfit).trans hden'

private theorem monMul_exit_post {pool a b dst cap : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} (hplen : ps'.length = ps.length)
    (hml : (array64 pool (ps'.set dst.toNat k) ⋆ R) ml)
    (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hfitDstCap : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ cap.toNat)
    (hcapLen : cap.toNat ≤ ps.length) (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat) (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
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
  obtain ⟨hi_eq, hj_eq⟩ := nat_sum_eq_parts hile hjle hge
  have hdstLtR : dst.toNat < dst.toNat + 1 + k.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hrCap : dst.toNat + 1 + k.toNat ≤ cap.toNat := by
    have h1 : dst.toNat + 1 + k.toNat ≤ dst.toNat + 1 +
        ((ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat) :=
      Nat.add_le_add_left (Nat.le_trans hkle (Nat.add_le_add hile hjle)) _
    rw [← Nat.add_assoc] at h1; exact Nat.le_trans h1 hfitDstCap
  have hrPs := Nat.le_trans hrCap hcapLen
  have hr_toNat : (dst + 1 + k).toNat = dst.toNat + 1 + k.toNat :=
    bv64_add3_toNat dst 1#64 k (lt64_of_lt59 (Nat.lt_of_le_of_lt hrPs hfit))
  refine hQ (dst + 1 + k) (ps'.set dst.toNat k) _ (len_set hplen) hml ?_ (fun _ => ?_)
  · rw [take_set_ge _ _ _ _ (Nat.le_refl _)]; exact hpref
  · have hpkDst : (ps'.set dst.toNat k).getD dst.toNat 0#64 = k :=
      getD_set_self _ _ _ _ (hplen ▸ Nat.lt_of_lt_of_le hdstLtR hrPs)
    refine ⟨hr_toNat ▸ hdstLtR, hr_toNat ▸ hrCap,
      ⟨hr_toNat ▸ hdstLtR, by rw [List.length_set, hplen, hr_toNat]; exact hrPs,
        by rw [hpkDst, hr_toNat]; exact Nat.le_refl _⟩, fun ctx => ?_⟩
    have hms : monSlice (ps'.set dst.toNat k) dst.toNat =
        (ps'.drop (dst.toNat + 1)).take k.toNat := by
      unfold monSlice; rw [hpkDst, drop_take_set_lt ps' _ k.toNat dst.toNat k (Nat.lt_succ_self _)]
    rw [hms]
    have hden' := hden ctx
    have hdropA : (monSlice ps a.toNat).drop i.toNat = [] :=
      List.drop_eq_nil_of_le (by unfold monSlice; rw [hi_eq]; simp [Nat.min_le_left])
    have hdropB : (monSlice ps b.toNat).drop j.toNat = [] :=
      List.drop_eq_nil_of_le (by unfold monSlice; rw [hj_eq]; simp [Nat.min_le_left])
    rw [hdropA, hdropB] at hden'
    simpa only [monWordsDen, Semiring.mul_one] using hden'

/-- `crp_mon_mul` satisfies `monMulSpec`. -/
public theorem crp_mon_mul_wp (Γ : Env) :
    ∀ xs m Q X, monMulSpec xs m Q X → Func.wp Γ crp_mon_mul_body xs m Q X := by
  rintro ⟨pool, a, b, dst, cap, ⟨⟩⟩ mem Q X
    ⟨ps, R, hm, hfit, hdstCap, hcapLen, ⟨haDst, _, haEnd⟩, ⟨hbDst, _, hbEnd⟩, hQ⟩
  have herr0 : ∀ ps' ml, ps'.length = ps.length → (array64 pool ps' ⋆ R) ml →
      ps'.take dst.toNat = ps.take dst.toNat → Q (0#64, ()) ml :=
    fun ps' ml hl hml hp => hQ 0#64 ps' ml hl hml hp (fun h => absurd rfl h)
  have hdstPs := Nat.le_trans hdstCap hcapLen
  have haLen := Nat.lt_of_lt_of_le haDst hdstPs; have hbLen := Nat.lt_of_lt_of_le hbDst hdstPs
  unfold Func.wp crp_mon_mul_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (addr_mul8_var pool a) haLen hm ?_)
  refine wp_mul_add (wp_load_array64 (addr_mul8_var pool b) hbLen hm ?_)
  have hret0 : wp Γ Q X (Expr.ret (.imm (t := i64) 0#64, ())) mem := by
    rw [wp_ret]; exact herr0 ps mem rfl hm rfl
  refine wp_jnz_ugt (fun _ => hret0) fun hlaCap => wp_jnz_ugt (fun _ => hret0) fun hlbCap => ?_
  refine wp_step_add_i64 (wp_jnz_uge (fun _ => hret0) fun hmaxkCap => ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hret0) fun hdstRem => ?_))
  dsimp only [Arg.val] at hlaCap hlbCap hmaxkCap hdstRem
  have h1 : ps[a.toNat]'haLen = ps.getD a.toNat 0#64 := getElem_eq_getD0 ps haLen rfl
  have h2 : ps[b.toNat]'hbLen = ps.getD b.toNat 0#64 := getElem_eq_getD0 ps hbLen rfl
  rw [h1] at hlaCap; rw [h2] at hlbCap
  have hmaxkEq : (ps[a.toNat]'haLen + ps[b.toNat]'hbLen).toNat =
      (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat := by
    rw [h1, h2]
    exact bv64_add_toNat _ _ (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans hlaCap hcapLen)
        (Nat.le_trans hlbCap hcapLen)) (Nat.add_lt_add hfit hfit)) (by decide))
  have hmaxkLt : (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat < cap.toNat :=
    hmaxkEq ▸ hmaxkCap
  have hfitDstCap : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ cap.toNat := by
    have hc1 : (cap - 1).toNat = cap.toNat - 1 :=
      bv64_sub_ofNat_toNat cap 1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hmaxkLt)
    have hc2 : (cap - 1 - (ps[a.toNat]'haLen + ps[b.toNat]'hbLen)).toNat =
        cap.toNat - 1 - ((ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [hc1, hmaxkEq]; exact Nat.le_sub_one_of_lt hmaxkLt)), hc1, hmaxkEq]
    rw [hc2] at hdstRem; exact nat_fit_dst_cap hmaxkLt hdstRem
  have hfitDst_ps := Nat.le_trans hfitDstCap hcapLen
  clear hlaCap hlbCap hdstRem
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun x ml => monMulInv pool a b dst ps R x.1 x.2.1 x.2.2.1 ml)
    (fun x _ =>
      ((ps.getD a.toNat 0#64).toNat - x.1.toNat) + ((ps.getD b.toNat 0#64).toNat - x.2.1.toNat))
    (fun J hJ => ?_) (fun J x ml hi ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨ps, rfl, hm, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun ctx => by
      dsimp only; rw [show (0 : BitVec 64).toNat = 0 from rfl]
      simp only [List.take_zero, List.drop_zero, monWordsDen, Semiring.one_mul]⟩
  · rcases x with ⟨i, j, k, ⟨⟩⟩; dsimp only at hi ih
    rcases hi with ⟨ps', hplen, hml, hpref, hile, hjle, hkle, hden⟩
    clear hm; dsimp only [Blocks.get_here]
    have hps'Fit : ps'.length < 2 ^ 59 := hplen ▸ hfit
    have hijEq := bv64_add_toNat i j (lt64_of_lt59 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add hile hjle) (Nat.le_trans (Nat.le_of_lt hmaxkLt) hcapLen)) hfit))
    refine wp_step_add_i64 (wp_jnz_ult (fun hijLt => ?_) fun hijGe => ?_)
    · dsimp only [Arg.val] at hijLt; rw [hijEq, hmaxkEq] at hijLt
      have hdstLt : dst.toNat + 1 + k.toNat < ps'.length :=
        hplen ▸ nat_dst_k_lt hfitDst_ps hkle hijLt
      have hdst64 := lt64_of_lt59 (Nat.lt_trans hdstLt hps'Fit)
      refine wp_jnz_uge (fun hjGe => ?_) fun hjLt => ?_
      · dsimp only [Arg.val] at hjGe; rw [h2] at hjGe
        have hiLt := Nat.lt_of_add_lt_add_right
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hjGe _) hijLt)
        have haIdxLt : a.toNat + 1 + i.toNat < ps'.length :=
          hplen ▸ nat_lt_add1_le hiLt (Nat.le_trans haEnd hdstPs)
        have ha64 := lt64_of_lt59 (Nat.lt_trans haIdxLt hps'Fit)
        refine wp_add2_mul_add (wp_add2_mul_add
          (wp_load_array64 (addr_add1_add_mul8 pool a i ha64) haIdxLt hml
            (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml fun m1 hm1 =>
              wp_step_add_i64 (wp_step_add_i64 ?_))))
        rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
        exact ih (i + 1, j, k + 1, ()) m1 (bv64_dec_measure_left hiLt)
          (monMul_step_left hplen hm1 hpref haEnd hfitDst_ps hfit hiLt hjle hkle hden)
      · dsimp only [Arg.val] at hjLt; rw [h2] at hjLt
        have hbIdxLt : b.toNat + 1 + j.toNat < ps'.length :=
          hplen ▸ nat_lt_add1_le hjLt (Nat.le_trans hbEnd hdstPs)
        have hb64 := lt64_of_lt59 (Nat.lt_trans hbIdxLt hps'Fit)
        refine wp_jnz_uge (fun hiGe => ?_) fun hiLt => ?_
        · dsimp only [Arg.val] at hiGe
          refine wp_add2_mul_add (wp_add2_mul_add
            (wp_load_array64 (addr_add1_add_mul8 pool b j hb64) hbIdxLt hml
              (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt hml fun m1 hm1 =>
                wp_step_add_i64 (wp_step_add_i64 ?_))))
          rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
          exact ih (i, j + 1, k + 1, ()) m1 (bv64_dec_measure_right hjLt)
            (monMul_step_right hplen hm1 hpref hbEnd hfitDst_ps hfit hile hjLt hkle hden)
        · dsimp only [Arg.val] at hiLt; rw [h1] at hiLt
          have haIdxLt : a.toNat + 1 + i.toNat < ps'.length :=
            hplen ▸ nat_lt_add1_le hiLt (Nat.le_trans haEnd hdstPs)
          have ha64 := lt64_of_lt59 (Nat.lt_trans haIdxLt hps'Fit)
          refine wp_add2_mul_add (wp_load_array64 (addr_add1_add_mul8 pool a i ha64) haIdxLt hml ?_)
          refine wp_add2_mul_add (wp_load_array64 (addr_add1_add_mul8 pool b j hb64) hbIdxLt hml ?_)
          refine wp_step_lshr_i64 (wp_step_lshr_i64 (wp_jnz_ult (fun _ => ?_) fun hvaGe => ?_))
          · refine wp_add2_mul_add (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt
              hml fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64 ?_))
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
            exact ih (i + 1, j, k + 1, ()) m1 (bv64_dec_measure_left hiLt)
              (monMul_step_left hplen hm1 hpref haEnd hfitDst_ps hfit hiLt hjle hkle hden)
          · refine wp_jnz_ugt (fun _ => ?_) fun hvaLe => ?_
            · refine wp_add2_mul_add (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64)
                hdstLt hml fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64 ?_))
              rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
              exact ih (i, j + 1, k + 1, ()) m1 (bv64_dec_measure_right hjLt)
                (monMul_step_right hplen hm1 hpref hbEnd hfitDst_ps hfit hile hjLt hkle hden)
            · refine wp_step_and_i64 (wp_step_and_i64 (wp_step_add_i64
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
    · dsimp only [Arg.val] at hijGe; rw [hijEq, hmaxkEq] at hijGe
      have hdstLen : dst.toNat < ps'.length :=
        hplen ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_of_add_le_left (le_of_add_le_left hfitDst_ps))
      refine wp_mul_add (wp_store_array64 (addr_mul8_var pool dst) hdstLen hml fun mF hmF =>
        wp_step_add_i64 (wp_step_add_i64 ?_))
      rw [wp_ret]; dsimp only [vals, Arg.val] at hmF ⊢
      exact monMul_exit_post hplen hmF hpref hfitDstCap hcapLen hfit hile hjle hkle hijGe hden hQ

/-! ## 4. `crp_merge_pass_wp` & `crp_sort_ix_wp` -/

private def mergeOuterInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s : List (BitVec 64))
    (R : Mem 64 → Prop) (lo : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ix2s_lo : List (BitVec 64), ix2s_lo.length = ix2s.length ∧
    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s_lo ⋆ R) ml ∧
    lo.toNat ≤ n.toNat ∧ (ix2s_lo.take lo.toNat).Perm (ixs.take lo.toNat)

private def mergeInnerInv (pool tmon ix ix2 : BitVec 64) (ps tms ixs ix2s_lo : List (BitVec 64))
    (R : Mem 64 → Prop) (lo mid hi p q o : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ix2s' : List (BitVec 64), ix2s'.length = ix2s_lo.length ∧
    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s' ⋆ R) ml ∧
    ix2s'.take lo.toNat = ix2s_lo.take lo.toNat ∧ lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
    mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
    o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
    (((ix2s'.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))

private theorem mergeInner_step_p {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {hvp : p.toNat < ixs.length} (hlen1 : ix2s1.length = ix2s_lo.length)
    (hmem : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆
      array64 ix2 (ix2s1.set o.toNat (ixs[p.toNat]'hvp)) ⋆ R) ml)
    (hpref1 : ix2s1.take lo.toNat = ix2s_lo.take lo.toNat)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (hfit : ix2s_lo.length < 2 ^ 59)
    (hlo_p : lo.toNat ≤ p.toNat) (hp_lt : p.toNat < mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_hi : q.toNat ≤ hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (ho_lt : o.toNat < hi.toNat)
    (hperm1 : (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi (p + 1) q (o + 1) ml := by
  have hp1 := bv64_add1_lt59 p
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hmid_q hq_hi)) hhi_i2) hfit
  have ho1 := bv64_add1_lt59 o (Nat.lt_of_lt_of_le ho_lt hhi_i2) hfit
  obtain ⟨htk, hperm'⟩ := listMerge_step_p hlo_p hp_lt hmid_q hq_hi hhi_i (hlen1 ▸ hhi_i2)
    ho_eq hpref1 rfl hperm1
  exact ⟨_, len_set hlen1, hmem, htk, hp1 ▸ Nat.le_succ_of_le hlo_p, hp1 ▸ hp_lt, hmid_q, hq_hi,
    ho1 ▸ hp1 ▸ (congrArg (· + 1) ho_eq).trans (nat_sub_eq_of_le hlo_p hmid_q).1,
    ho1 ▸ hp1 ▸ hperm'⟩

private theorem mergeInner_step_q {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {hvq : q.toNat < ixs.length} (hlen1 : ix2s1.length = ix2s_lo.length)
    (hmem : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆
      array64 ix2 (ix2s1.set o.toNat (ixs[q.toNat]'hvq)) ⋆ R) ml)
    (hpref1 : ix2s1.take lo.toNat = ix2s_lo.take lo.toNat)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (hfit : ix2s_lo.length < 2 ^ 59)
    (hlo_p : lo.toNat ≤ p.toNat) (hp_mid : p.toNat ≤ mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_lt : q.toNat < hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (ho_lt : o.toNat < hi.toNat)
    (hperm1 : (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p (q + 1) (o + 1) ml := by
  have hq1 := bv64_add1_lt59 q (Nat.lt_of_lt_of_le hq_lt hhi_i2) hfit
  have ho1 := bv64_add1_lt59 o (Nat.lt_of_lt_of_le ho_lt hhi_i2) hfit
  obtain ⟨htk, hperm'⟩ := listMerge_step_q hlo_p hp_mid hmid_q hq_lt hhi_i (hlen1 ▸ hhi_i2)
    ho_eq hpref1 rfl hperm1
  exact ⟨_, len_set hlen1, hmem, htk, hlo_p, hp_mid, hq1 ▸ Nat.le_succ_of_le hmid_q, hq1 ▸ hq_lt,
    ho1 ▸ hq1 ▸ (congrArg (· + 1) ho_eq).trans (nat_sub_eq_of_le hlo_p hmid_q).2,
    ho1 ▸ hq1 ▸ hperm'⟩

/-- `crp_merge_pass` satisfies `mergePassSpec`. -/
public theorem crp_merge_pass_wp (Γ : Env) (hMin : Γ.Has "crp_min" minSpec)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ crp_merge_pass_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, w, ⟨⟩⟩ mem Q X
    ⟨ps, tms, ixs, ix2s, top, R, hm, hpf, _htf, _hif, hi2f, hnt, hni, hni2, hwpos, hwlt,
      hixBnd, hmonV, hQ⟩
  unfold Func.wp crp_merge_pass_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun x ml => mergeOuterInv pool tmon ix ix2 n ps tms ixs ix2s R x.1 ml)
    (fun x _ => n.toNat - x.1.toNat) (fun J hJ => ?_) (fun J x ml hi_inv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨ix2s, rfl, hm, Nat.zero_le _, by
      dsimp only; rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero]
      exact List.Perm.refl _⟩
  · rcases x with ⟨lo, ⟨⟩⟩; dsimp only at hi_inv ih
    rcases hi_inv with ⟨ix2s_lo, hlen_lo, hml_lo, hlo_le, hperm_lo⟩
    clear hm; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hlo_lt => ?_) fun hlo_ge => ?_
    · dsimp only [Arg.val] at hlo_lt
      refine wp_step_add_i64 (call_step_vs hMin (lo + w, n, ()) ?_ rfl)
      dsimp only [minSpec]
      refine wp_step_add_i64 (wp_step_add_i64 (call_step_vs hMin (lo + w + w, n, ()) ?_ rfl))
      dsimp only [minSpec]
      have hlo59 : lo.toNat < 2 ^ 59 := Nat.lt_trans (Nat.lt_of_lt_of_le hlo_lt hni2) hi2f
      have hlow := bv64_add_toNat lo w (Nat.lt_trans (Nat.add_lt_add hlo59 hwlt) (by decide))
      have hlow2 := bv64_add3_toNat lo w w
        (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add hlo59 hwlt) hwlt) (by decide))
      rcases mergePass_mid_hi_bounds hlo_lt hwpos hlow hlow2 with
        ⟨hmid_lo, hmid_hi, hhi_n, hlo_lt_hi⟩
      generalize (if (lo + w).toNat < n.toNat then lo + w else n) = mid at hmid_lo hmid_hi ⊢
      generalize (if (lo + w + w).toNat < n.toNat then lo + w + w else n) = hi
        at hmid_hi hhi_n hlo_lt_hi ⊢
      have hhi_i := Nat.le_trans hhi_n hni
      have hhi_i2 : hi.toNat ≤ ix2s_lo.length := hlen_lo ▸ Nat.le_trans hhi_n hni2
      have hfit_lo : ix2s_lo.length < 2 ^ 59 := hlen_lo ▸ hi2f
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun x ml1 =>
          mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi x.1 x.2.1 x.2.2.1 ml1)
        (fun x _ => hi.toNat - x.2.2.1.toNat) (fun J1 hJ1 => ?_) (fun J1 x ml1 h1 ih1 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJ1 _ ml ⟨ix2s_lo, rfl, hml_lo, rfl, Nat.le_refl _, hmid_lo, Nat.le_refl _,
          hmid_hi, by dsimp only; rw [Nat.sub_self, Nat.sub_self, Nat.add_zero],
          listMerge_init_perm ixs ix2s_lo hmid_lo hmid_hi hhi_i⟩
      · rcases x with ⟨p, q, o, ⟨⟩⟩; dsimp only at h1 ih1
        rcases h1 with ⟨ix2s1, hlen1, hml1, hpref1, hlo_p, hp_mid, hmid_q, hq_hi, ho_eq, hperm1⟩
        clear hml_lo; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun ho_lt => ?_) fun ho_ge => ?_
        · dsimp only [Arg.val] at ho_lt
          have hoLt2 : o.toNat < ix2s1.length := hlen1 ▸ Nat.lt_of_lt_of_le ho_lt hhi_i2
          refine wp_jnz_uge (fun hq_ge => ?_) fun hq_lt => ?_
          · dsimp only [Arg.val] at hq_ge
            have hp_lt := nat_merge_plt hlo_p hmid_q (ho_eq ▸ ho_lt) hq_ge
            have hpLtI : p.toNat < ixs.length :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hmid_q hq_hi)) hhi_i
            refine wp_mul_add (wp_mul_add (wp_load_array64 (addr_mul8_var ix p) hpLtI (sep4_3 hml1)
              (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hml1) fun m2 hm2 =>
                wp_step_add_i64 (wp_step_add_i64 ?_))))
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            exact ih1 (p + 1, q, o + 1, ()) m2 (bv64_dec_measure ho_lt)
              (mergeInner_step_p hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                hlo_p hp_lt hmid_q hq_hi ho_eq ho_lt hperm1)
          · dsimp only [Arg.val] at hq_lt
            have hqLtI : q.toNat < ixs.length := Nat.lt_of_lt_of_le hq_lt hhi_i
            refine wp_jnz_uge (fun hp_ge => ?_) fun hp_lt => ?_
            · dsimp only [Arg.val] at hp_ge
              refine wp_mul_add (wp_mul_add (wp_load_array64 (addr_mul8_var ix q) hqLtI
                (sep4_3 hml1) (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hml1)
                  fun m2 hm2 => wp_step_add_i64 (wp_step_add_i64 ?_))))
              rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
              exact ih1 (p, q + 1, o + 1, ()) m2 (bv64_dec_measure ho_lt)
                (mergeInner_step_q hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                  hlo_p hp_mid hmid_q hq_lt ho_eq ho_lt hperm1)
            · dsimp only [Arg.val] at hp_lt
              have hpLtN := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp_lt
                (Nat.le_trans hmid_q hq_hi)) hhi_n
              have hqLtN := Nat.lt_of_lt_of_le hq_lt hhi_n
              have hpLtI : p.toNat < ixs.length := Nat.lt_of_lt_of_le hpLtN hni
              have hip_bnd : (ixs[p.toNat]'hpLtI).toNat < n.toNat := by
                rw [getElem_eq_getD0 ixs hpLtI rfl]; exact hixBnd p.toNat hpLtN
              have hiq_bnd : (ixs[q.toNat]'hqLtI).toNat < n.toNat := by
                rw [getElem_eq_getD0 ixs hqLtI rfl]; exact hixBnd q.toNat hqLtN
              have hipLtT := Nat.lt_of_lt_of_le hip_bnd hnt
              have hiqLtT := Nat.lt_of_lt_of_le hiq_bnd hnt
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
              refine call_step_vs hCmp
                (pool, tms[(ixs[p.toNat]'hpLtI).toNat]'hipLtT,
                 tms[(ixs[q.toNat]'hqLtI).toNat]'hiqLtT, ())
                ⟨ps, top, _, sep4_1 hml1, hpf, ht_ip, ht_iq, fun _ _ => ?_⟩ rfl
              dsimp only; refine wp_step_sext32_64 (wp_jnz_sle_any ?_ ?_)
              · refine wp_mul_add (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hml1)
                  fun m2 hm2 => wp_step_add_i64 (wp_step_add_i64 ?_))
                rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
                exact ih1 (p + 1, q, o + 1, ()) m2 (bv64_dec_measure ho_lt)
                  (mergeInner_step_p hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                    hlo_p hp_lt hmid_q hq_hi ho_eq ho_lt hperm1)
              · refine wp_mul_add (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hml1)
                  fun m2 hm2 => wp_step_add_i64 (wp_step_add_i64 ?_))
                rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
                exact ih1 (p, q + 1, o + 1, ()) m2 (bv64_dec_measure ho_lt)
                  (mergeInner_step_q hlen1 (sep4_4_back hm2) hpref1 hhi_i hhi_i2 hfit_lo
                    hlo_p hp_mid hmid_q hq_lt ho_eq ho_lt hperm1)
        · dsimp only [Arg.val] at ho_ge
          have ho_hi := Nat.le_antisymm (ho_eq ▸ nat_merge_le hlo_p hp_mid hmid_q hq_hi) ho_ge
          obtain ⟨hp_eq, hq_eq⟩ := nat_merge_exit hlo_p hp_mid hmid_q hq_hi (ho_eq ▸ ho_ge)
          rw [hp_eq, hq_eq, ho_hi] at hperm1
          simp only [Nat.sub_self, List.take_zero, List.append_nil] at hperm1
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact ih (hi, ()) ml1 (Nat.sub_lt_sub_left hlo_lt hlo_lt_hi)
            ⟨ix2s1, hlen1.trans hlen_lo, hml1, hhi_n,
             listMerge_pass_combine (Nat.le_trans hmid_lo hmid_hi) hperm_lo hpref1 hperm1⟩
    · dsimp only [Arg.val] at hlo_ge; rw [wp_ret]
      rw [Nat.le_antisymm hlo_le hlo_ge] at hperm_lo
      exact hQ ix2s_lo ml hlen_lo hml_lo hperm_lo

private def sortInitInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s : List (BitVec 64))
    (R : Mem 64 → Prop) (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ixs1 : List (BitVec 64), ixs1.length = ixs.length ∧
    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs1 ⋆ array64 ix2 ix2s ⋆ R) ml ∧
    i.toNat ≤ n.toNat ∧ ixs1.take i.toNat = (List.range i.toNat).map (BitVec.ofNat 64)

private def sortOuterInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s : List (BitVec 64))
    (R : Mem 64 → Prop) (w : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ixs2 ix2s2 : List (BitVec 64), ixs2.length = ixs.length ∧ ix2s2.length = ix2s.length ∧
    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs2 ⋆ array64 ix2 ix2s2 ⋆ R) ml ∧
    0 < w.toNat ∧ w.toNat < 2 ^ 60 ∧
    (ixs2.take n.toNat).Perm ((List.range n.toNat).map (BitVec.ofNat 64))

private def sortCopyInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s3 : List (BitVec 64))
    (R : Mem 64 → Prop) (j : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ixs3 : List (BitVec 64), ixs3.length = ixs.length ∧
    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs3 ⋆ array64 ix2 ix2s3 ⋆ R) ml ∧
    j.toNat ≤ n.toNat ∧ ixs3.take j.toNat = ix2s3.take j.toNat

/-- `crp_sort_ix` satisfies `sortIxSpec`. -/
public theorem crp_sort_ix_wp (Γ : Env) (hPass : Γ.Has "crp_merge_pass" mergePassSpec) :
    ∀ xs m Q X, sortIxSpec xs m Q X → Func.wp Γ crp_sort_ix_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, ⟨⟩⟩ mem Q X
    ⟨ps, tms, ixs, ix2s, top, R, hm, hpf, htf, hif, hi2f, hnt, hni, hni2, hmonV, hQ⟩
  unfold Func.wp crp_sort_ix_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun x ml => sortInitInv pool tmon ix ix2 n ps tms ixs ix2s R x.1 ml)
    (fun x _ => n.toNat - x.1.toNat) (fun J hJ => ?_) (fun J x ml hi ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ _ mem ⟨ixs, rfl, hm, Nat.zero_le _, by
      dsimp only
      rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.range_zero, List.map_nil]⟩
  · rcases x with ⟨i, ⟨⟩⟩; dsimp only at hi ih
    rcases hi with ⟨ixs1, hlen1, hml1, hile, htake1⟩
    clear hm; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hi_lt => ?_) fun hi_ge => ?_
    · dsimp only [Arg.val] at hi_lt
      have hiLtI : i.toNat < ixs1.length := hlen1 ▸ Nat.lt_of_lt_of_le hi_lt hni
      refine wp_mul_add (wp_store_array64 (addr_mul8_var ix i) hiLtI (sep4_3 hml1) fun m2 hm2 =>
        wp_step_add_i64 ?_)
      rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hi1 := bv64_add1_lt59 i (hlen1 ▸ hiLtI) hif
      refine ih (i + 1, ()) m2 (bv64_dec_measure hi_lt)
        ⟨_, len_set hlen1, sep4_3_back hm2, hi1 ▸ hi_lt, by
          dsimp only; rw [hi1, take_set_succ ixs1 i.toNat i hiLtI, htake1,
            range_map_succ (BitVec.ofNat 64), BitVec.ofNat_toNat]; rfl⟩
    · dsimp only [Arg.val] at hi_ge
      rw [Nat.le_antisymm hile hi_ge] at htake1; clear ih hile hi_ge
      refine wp_loop_inv (ts := [i64])
        (fun x ml2 => sortOuterInv pool tmon ix ix2 n ps tms ixs ix2s R x.1 ml2)
        (fun x _ => 2 ^ 60 - x.1.toNat) (fun J2 hJ2 => ?_) (fun J2 x ml2 hw ih2 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJ2 _ ml ⟨ixs1, ix2s, hlen1, rfl, hml1, by decide, by decide, by rw [htake1]⟩
      · rcases x with ⟨w, ⟨⟩⟩; dsimp only at hw ih2
        rcases hw with ⟨ixs2, ix2s2, hlen2, hlen2b, hml2, hwpos, hwlt, hperm2⟩
        clear hml1 htake1; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun hw_n => ?_) fun _ => ?_
        · dsimp only [Arg.val] at hw_n
          have hixBnd := perm_range_getD_lt (hlen2 ▸ hni)
            (lt64_of_lt59 (Nat.lt_of_le_of_lt hni hif)) hperm2
          refine call_step_vs hPass (pool, tmon, ix, ix2, n, w, ())
            ⟨ps, tms, ixs2, ix2s2, top, R, hml2, hpf, htf, hlen2 ▸ hif, hlen2b ▸ hi2f,
             hnt, hlen2 ▸ hni, hlen2b ▸ hni2, hwpos, hwlt, hixBnd, hmonV,
             fun ix2s3 mem3 hlen3 hm3 hperm3 => ?_⟩ rfl
          dsimp only; clear hml2
          refine wp_loop_inv (ts := [i64])
            (fun x mlc => sortCopyInv pool tmon ix ix2 n ps tms ixs ix2s3 R x.1 mlc)
            (fun x _ => n.toNat - x.1.toNat) (fun Jc hJc => ?_) (fun Jc x mlc hj ihc => ?_)
          · rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hJc _ mem3 ⟨ixs2, hlen2, hm3, Nat.zero_le _, by
              dsimp only; rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero]; rfl⟩
          · rcases x with ⟨j, ⟨⟩⟩; dsimp only at hj ihc
            rcases hj with ⟨ixs3, hlen3a, hmlc, hjle, htakec⟩
            clear hm3; dsimp only [Blocks.get_here]
            refine wp_jnz_ult (fun hj_lt => ?_) fun hj_ge => ?_
            · dsimp only [Arg.val] at hj_lt
              have hjLtI : j.toNat < ixs3.length := hlen3a ▸ Nat.lt_of_lt_of_le hj_lt hni
              have hjLtI2 : j.toNat < ix2s3.length :=
                (hlen3.trans hlen2b) ▸ Nat.lt_of_lt_of_le hj_lt hni2
              refine wp_mul_add (wp_mul_add (wp_load_array64 (addr_mul8_var ix2 j) hjLtI2
                (sep4_4 hmlc) (wp_store_array64 (addr_mul8_var ix j) hjLtI (sep4_3 hmlc)
                  fun mc2 hmc2 => wp_step_add_i64 ?_)))
              rw [wp_jump]; dsimp only [vals, Arg.val] at hmc2 ⊢
              have hj1 := bv64_add1_lt59 j (hlen3a ▸ hjLtI) hif
              refine ihc (j + 1, ()) mc2 (bv64_dec_measure hj_lt)
                ⟨_, len_set hlen3a, sep4_3_back hmc2, hj1 ▸ hj_lt, by
                  dsimp only; rw [hj1, take_set_succ ixs3 j.toNat _ hjLtI, htakec]
                  exact (List.take_succ_eq_append_getElem hjLtI2).symm⟩
            · dsimp only [Arg.val] at hj_ge
              rw [Nat.le_antisymm hjle hj_ge] at htakec
              refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
              have hw59 : w.toNat < 2 ^ 59 := Nat.lt_trans (Nat.lt_of_lt_of_le hw_n hni) hif
              have hww := bv64_add_self_toNat w (Nat.lt_trans hw59 (by decide))
              exact ih2 (w + w, ()) mlc
                (Nat.sub_lt_sub_left hwlt (hww ▸ Nat.lt_add_of_pos_right hwpos))
                ⟨ixs3, ix2s3, hlen3a, hlen3.trans hlen2b, hmlc,
                 hww ▸ Nat.add_pos_left hwpos _, hww ▸ Nat.add_lt_add hw59 hw59,
                 by rw [htakec]; exact hperm3.trans hperm2⟩
        · rw [wp_ret]
          exact hQ ixs2 ix2s2 ml2 hlen2 hlen2b hml2 hperm2

end LeanQbe.T.Examples.GrindCheckers.CommRing
