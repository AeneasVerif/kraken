/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.MonProofs`: WP Proofs for Shared Monomial & Sort Kernels

Proves (`<= std3`):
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

/-! ## 0. Opaque Combo WP Steppers & Lightweight Nat/BitVec Helpers -/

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

private theorem getD_take_eq_getElem {l1 l2 : List (BitVec 64)} {n i : Nat} {v : BitVec 64}
    (hpref : l1.take n = l2.take n) (hplen : l1.length = l2.length) (hn : i < n)
    (hl2 : i < l2.length) (hv : v = l1.getD i 0#64) : v = l2[i]'hl2 := by
  rw [hv, ← getElem_eq_getD0 l1 (hplen ▸ hl2) rfl]
  exact getElem_of_take_eq_getElem hpref rfl hn (hplen ▸ hl2) hl2

private theorem take_set_add1_ge {l1 l2 : List (BitVec 64)} {dst k : Nat} {v : BitVec 64}
    (h : l1.take dst = l2.take dst) : (l1.set (dst + 1 + k) v).take dst = l2.take dst := by
  rw [take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]; exact h

private theorem wp_jnz_sle_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : wp Γ Q X t m) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .sle i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m :=
  wp_let_cmp .sle i64 rfl a b _ rfl ⟨fun _ => ht, fun _ => he⟩

private theorem wp_add_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ v : BitVec 64, v = a.val + b.val → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m :=
  wp_step_add_i64 (hk _ rfl)

private theorem wp_lshr_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ v : BitVec 64, v = a >>> 32 → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (.var a, .imm 32#64, ())) k) m :=
  wp_step_lshr_i64 (hk _ rfl)

private theorem wp_while_ult1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {init lim : Val i64} {t e : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (μ : BitVec 64 → Nat) (Inv : BitVec 64 → Mem 64 → Prop) (hinit : Inv init m)
    (ht : ∀ (J : Cont [i64]) (i : BitVec 64) (ml : Mem 64),
      (∀ i' ml', μ i' < μ i → Inv i' ml' → J (i', ()) ml') →
      Inv i ml → i.toNat < lim.toNat → wp Γ Q X (t (J, ()) (i, ())) ml)
    (he : ∀ (J : Cont [i64]) (i : BitVec 64) (ml : Mem 64),
      Inv i ml → lim.toNat ≤ i.toNat → wp Γ Q X (e (J, ()) (i, ())) ml) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun Js => Blocks.cons (fun x =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var x.1, .var lim, ())) fun p =>
        .jnz (.var p.1) (t Js x) (e Js x)) Blocks.nil)
      (fun Js => .jump Js.1 (.imm init, ()))) m :=
  wp_loop_vars1 μ Inv
    (fun J i ml ih hi => wp_jnz_ult (ht J i ml ih hi) (he J i ml hi))
    (fun _ hJ => hJ init m hinit)

private theorem wp_ld_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p x : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hx : x.toNat < xs.length) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs.getD x.toNat 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var x, .imm 8#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun p2 =>
      .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array64 (addr_mul8_var p x) hx hm (hk _ (getElem_eq_getD0 xs hx rfl)))

private theorem wp_ld_add1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p a i : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (h64 : a.toNat + 1 + i.toNat < 2 ^ 64) (hi : a.toNat + 1 + i.toNat < xs.length)
    (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs.getD (a.toNat + 1 + i.toNat) 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm 1#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p1.1, .var i, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var p, .var p3.1, ())) fun p4 =>
      .load i64 (.var p4.1) k) m :=
  wp_add2_mul_add (wp_load_array64 (addr_add1_add_mul8 p a i h64) hi hm
    (hk _ (getElem_eq_getD0 xs hi rfl)))

private theorem wp_cmp_ret_pm1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x y : Val i64} {k : Expr Val Cont [i64]}
    (hneg : Q ((-(1 : BitVec 32)).signExtend 64, ()) m)
    (hpos : Q ((1 : BitVec 32).signExtend 64, ()) m)
    (hk : x = y → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var x, .var y, ())) fun c1 =>
      .jnz (.var c1.1)
        (.let_ (Op.mk (.neg (.bits 32)) (.imm 1#32, ())) fun n1 =>
          .let_ (Op.mk (.sext 32 64) (.var n1.1, ())) fun s1 => .ret (.var s1.1, ()))
        (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var x, .var y, ())) fun c2 =>
          .jnz (.var c2.1)
            (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s2 => .ret (.var s2.1, ())) k)) m :=
  wp_jnz_ult (fun _ => by rw [wp_let_neg_eq]; dsimp only [lift1]; exact wp_step_sext32_64 hneg)
    fun hge => wp_jnz_ugt (fun _ => wp_step_sext32_64 hpos) fun hle =>
      hk (BitVec.eq_of_toNat_eq (Nat.le_antisymm hle hge))

private theorem call_min_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hMin : Γ.Has "crp_min" minSpec) {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {hint : InlineHint}
    (hk : ∀ r : BitVec 64, r = (if a.val.toNat < b.val.toNat then a.val else b.val) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "crp_min" (a, b, ()) k hint) m :=
  call_step_vs hMin (a.val, b.val, ()) (hk _ rfl)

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
  dsimp only [Func.wp, crp_min_body]
  refine wp_jnz_ult (fun hlt => ?_) (fun hge => ?_)
  · dsimp only [Arg.val] at hlt; rw [ite_eq_left hlt] at hQ; exact hQ
  · dsimp only [Arg.val] at hge; rw [ite_eq_right (Nat.not_lt.mpr hge)] at hQ; exact hQ

/-! ## 2. `crp_mon_cmp_wp` -/

private def monCmpInv (a b : BitVec 64) (ps : List (BitVec 64)) (mem : Mem 64)
    (i : BitVec 64) (ml : Mem 64) : Prop :=
  ml = mem ∧ i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
    ∀ k < i.toNat, ps.getD (a.toNat + 1 + k) 0#64 = ps.getD (b.toNat + 1 + k) 0#64

/-- `crp_mon_cmp` satisfies `monCmpSpec`. -/
public theorem crp_mon_cmp_wp (Γ : Env) :
    ∀ xs m Q X, monCmpSpec xs m Q X → Func.wp Γ crp_mon_cmp_body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ mem Q X ⟨ps, top, R, hpre⟩
  refine (fun hm hfit haV hbV hQ => ?_)
    hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2
  have haLen : a.toNat < ps.length := Nat.lt_of_lt_of_le haV.1 haV.2.1
  have hbLen : b.toNat < ps.length := Nat.lt_of_lt_of_le hbV.1 haV.2.1
  have haPs : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ ps.length := Nat.le_trans haV.2.2 haV.2.1
  have hbPs : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ ps.length := Nat.le_trans hbV.2.2 haV.2.1
  have hretNeg1 : Q ((-(1 : BitVec 32)).signExtend 64, ()) mem := hQ _ fun h => absurd h (by decide)
  have hretPos1 : Q ((1 : BitVec 32).signExtend 64, ()) mem := hQ _ fun h => absurd h (by decide)
  dsimp only [Func.wp, crp_mon_cmp_body]
  refine wp_ld_var haLen hm fun la hla => wp_ld_var hbLen hm fun _ hlb =>
    wp_cmp_ret_pm1 hretNeg1 hretPos1 fun heq => ?_
  have hla_eq_lb : ps.getD a.toNat 0#64 = ps.getD b.toNat 0#64 := hla.symm.trans (heq.trans hlb)
  refine wp_while_ult1 (init := 0#64) (lim := la)
    (fun i => (ps.getD a.toNat 0#64).toNat - i.toNat) (monCmpInv a b ps mem)
    ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    (fun _ i ml ih hi hilt' => ?_) (fun _ i ml hi hige' => ?_)
  · have hilta : i.toNat < (ps.getD a.toNat 0#64).toNat := hla ▸ hilt'
    have hxaLt : a.toNat + 1 + i.toNat < ps.length := nat_lt_add1_le hilta haPs
    have hxbLt : b.toNat + 1 + i.toNat < ps.length := nat_lt_add1_le (hla_eq_lb ▸ hilta) hbPs
    refine wp_ld_add1 (lt64_of_lt59 (Nat.lt_trans hxaLt hfit)) hxaLt (hi.1 ▸ hm) fun _ hxa =>
      wp_ld_add1 (lt64_of_lt59 (Nat.lt_trans hxbLt hfit)) hxbLt (hi.1 ▸ hm) fun _ hxb =>
      wp_cmp_ret_pm1 (hi.1 ▸ hretNeg1) (hi.1 ▸ hretPos1) fun hx => wp_step_add_i64 ?_
    have hi1 := bv64_add1_lt59 i (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hxaLt) hfit
    refine ih (i + 1) ml (Nat.sub_lt_sub_left hilta (hi1 ▸ Nat.lt_succ_self _))
      ⟨hi.1, hi1 ▸ hilta, fun k hk => ?_⟩
    rw [hi1] at hk
    exact if hki : k < i.toNat then hi.2.2 k hki
      else eq_of_lt_succ_not_lt hk hki ▸ (hxa.symm.trans (hx.trans hxb))
  · refine wp_step_sext32_64 (hi.1 ▸ hQ _ fun _ => ?_)
    have hieq : i.toNat = (ps.getD a.toNat 0#64).toNat := Nat.le_antisymm hi.2.1 (hla ▸ hige')
    unfold monSlice; rw [← hla_eq_lb] at hbPs ⊢
    have hlaSub := Nat.le_sub_of_add_le' haPs; have hlbSub := Nat.le_sub_of_add_le' hbPs
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_take, List.length_drop,
        Nat.min_eq_left hlaSub, Nat.min_eq_left hlbSub]
    · intro k hk1 _
      rw [List.length_take, List.length_drop, Nat.min_eq_left hlaSub] at hk1
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
        getElem_eq_getD0 ps (nat_lt_add1_le hk1 haPs) rfl,
        getElem_eq_getD0 ps (nat_lt_add1_le hk1 hbPs) rfl]
      exact hi.2.2 k (hieq.symm ▸ hk1)

/-! ## 3. `crp_mon_mul_wp` -/

private def MonMulDenEq (ps ps' : List (BitVec 64)) (a b dst i j k : Nat) : Prop :=
  ∀ {α : Type} [CommSemiring α] (ctx : Context α),
    monWordsDen ctx ((ps'.drop (dst + 1)).take k) *
      (monWordsDen ctx ((monSlice ps a).drop i) * monWordsDen ctx ((monSlice ps b).drop j)) =
    monWordsDen ctx (monSlice ps a) * monWordsDen ctx (monSlice ps b)

private def monMulSt (pool a b dst : BitVec 64) (ps : List (BitVec 64)) (R : Mem 64 → Prop)
    (i j k : BitVec 64) (ps' : List (BitVec 64)) (ml : Mem 64) : Prop :=
  ((array64 pool ps' ⋆ R) ml ∧ ps'.length = ps.length) ∧
  (i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧ j.toNat ≤ (ps.getD b.toNat 0#64).toNat ∧
    k.toNat ≤ i.toNat + j.toNat) ∧
  (ps'.take dst.toNat = ps.take dst.toNat ∧
    MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat)

private def monMulInv (pool a b dst : BitVec 64) (ps : List (BitVec 64)) (R : Mem 64 → Prop)
    (i j k : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ps', monMulSt pool a b dst ps R i j k ps' ml

private theorem monMul_bounds_ok {la lb maxk dst cap : BitVec 64} {n : Nat}
    (hcap : cap.toNat ≤ n) (hfit : n < 2 ^ 59)
    (hla : la.toNat ≤ cap.toNat) (hlb : lb.toNat ≤ cap.toNat)
    (hmk : maxk = la + lb) (hmkCap : maxk.toNat < cap.toNat)
    (hrem : dst.toNat ≤ (cap - 1 - maxk).toNat) :
    maxk.toNat = la.toNat + lb.toNat ∧ la.toNat + lb.toNat < cap.toNat ∧
    dst.toNat + 1 + la.toNat + lb.toNat ≤ cap.toNat := by
  have hmkEq : maxk.toNat = la.toNat + lb.toNat := hmk ▸ bv64_add_toNat _ _ (Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans hla hcap) (Nat.le_trans hlb hcap))
      (Nat.add_lt_add hfit hfit)) (by decide))
  have hmkLt : la.toNat + lb.toNat < cap.toNat := hmkEq ▸ hmkCap
  have hc1 : (cap - 1).toNat = cap.toNat - 1 :=
    bv64_sub_ofNat_toNat cap 1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hmkLt)
  have hc2 : (cap - 1 - maxk).toNat = cap.toNat - 1 - (la.toNat + lb.toNat) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hc1, hmkEq]; exact Nat.le_sub_one_of_lt hmkLt)), hc1, hmkEq]
  exact ⟨hmkEq, hmkLt, nat_fit_dst_cap hmkLt (hc2 ▸ hrem)⟩

private theorem monMul_step_left {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k wa : BitVec 64} {ml ml1 : Mem 64}
    (hs : monMulSt pool a b dst ps R i j k ps' ml)
    (hwa : wa = ps'.getD (a.toNat + 1 + i.toNat) 0#64)
    (hm1 : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat) wa) ⋆ R) ml1)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤
      ps.length) (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat) :
    monMulInv pool a b dst ps R (i + 1) j (k + 1) ml1 := by
  have hplen := hs.1.2; have hb := hs.2.1; have ht := hs.2.2
  have haDst := nat_lt_add1_le hi_lt haEnd
  have hdstPs := le_of_add_le_left (le_of_add_le_left (le_of_add_le_left hfitDst))
  have haPs := Nat.lt_of_lt_of_le haDst hdstPs
  have hdstK := nat_dst_k_lt hfitDst hb.2.2 (Nat.add_lt_add_of_lt_of_le hi_lt hb.2.1)
  have hi1 := bv64_add1_lt59 i (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) haPs) hfit
  have hk1 := bv64_add1_lt59 k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstK) hfit
  refine ⟨_, ⟨hm1, len_set hplen⟩,
    ⟨hi1 ▸ hi_lt, hb.2.1,
     hk1 ▸ hi1 ▸ (Nat.add_right_comm i.toNat 1 j.toNat ▸ Nat.succ_le_succ hb.2.2)⟩,
    ⟨take_set_add1_ge ht.1, fun ctx => ?_⟩⟩
  rw [hk1, hi1, getD_take_eq_getElem ht.1 hplen haDst haPs hwa,
    drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (hplen ▸ hdstK)]
  have hden' := ht.2 ctx; unfold monSlice at hden' ⊢
  rw [drop_take_succ_cons ps _ _ i.toNat hi_lt (Nat.le_trans haEnd hdstPs)] at hden'
  rw [monWordsDen_merge_left, hden']

private theorem monMul_step_right {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k wb : BitVec 64} {ml ml1 : Mem 64}
    (hs : monMulSt pool a b dst ps R i j k ps' ml)
    (hwb : wb = ps'.getD (b.toNat + 1 + j.toNat) 0#64)
    (hm1 : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat) wb) ⋆ R) ml1)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤
      ps.length) (hfit : ps.length < 2 ^ 59)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat) :
    monMulInv pool a b dst ps R i (j + 1) (k + 1) ml1 := by
  have hplen := hs.1.2; have hb := hs.2.1; have ht := hs.2.2
  have hbDst := nat_lt_add1_le hj_lt hbEnd
  have hdstPs := le_of_add_le_left (le_of_add_le_left (le_of_add_le_left hfitDst))
  have hbPs := Nat.lt_of_lt_of_le hbDst hdstPs
  have hdstK := nat_dst_k_lt hfitDst hb.2.2 (Nat.add_lt_add_of_le_of_lt hb.1 hj_lt)
  have hj1 := bv64_add1_lt59 j (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbPs) hfit
  have hk1 := bv64_add1_lt59 k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstK) hfit
  refine ⟨_, ⟨hm1, len_set hplen⟩, ⟨hb.1, hj1 ▸ hj_lt, hk1 ▸ hj1 ▸ Nat.succ_le_succ hb.2.2⟩,
    ⟨take_set_add1_ge ht.1, fun ctx => ?_⟩⟩
  rw [hk1, hj1, getD_take_eq_getElem ht.1 hplen hbDst hbPs hwb,
    drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (hplen ▸ hdstK)]
  have hden' := ht.2 ctx; unfold monSlice at hden' ⊢
  rw [drop_take_succ_cons ps _ _ j.toNat hj_lt (Nat.le_trans hbEnd hdstPs)] at hden'
  rw [monWordsDen_merge_right, hden']

private theorem monMul_step_both {pool a b dst : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k wa wb va psum : BitVec 64} {ml ml1 : Mem 64}
    (hs : monMulSt pool a b dst ps R i j k ps' ml)
    (hwa : wa = ps'.getD (a.toNat + 1 + i.toNat) 0#64)
    (hwb : wb = ps'.getD (b.toNat + 1 + j.toNat) 0#64)
    (hva : va = wa >>> 32) (hvar : wa >>> 32 = wb >>> 32)
    (hpsum : psum = (wa &&& 0xFFFFFFFF#64) + (wb &&& 0xFFFFFFFF#64)) (hpsLt : psum.toNat < 2 ^ 32)
    (hm1 : (array64 pool (ps'.set (dst.toNat + 1 + k.toNat) ((va <<< 32) ||| psum)) ⋆ R) ml1)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤
      ps.length) (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat) :
    monMulInv pool a b dst ps R (i + 1) (j + 1) (k + 1) ml1 := by
  have hplen := hs.1.2; have hkle := hs.2.1.2.2; have ht := hs.2.2
  have haDst := nat_lt_add1_le hi_lt haEnd; have hbDst := nat_lt_add1_le hj_lt hbEnd
  have hdstPs := le_of_add_le_left (le_of_add_le_left (le_of_add_le_left hfitDst))
  have haPs := Nat.lt_of_lt_of_le haDst hdstPs; have hbPs := Nat.lt_of_lt_of_le hbDst hdstPs
  have hdstK := nat_dst_k_lt hfitDst hkle (Nat.add_lt_add hi_lt hj_lt)
  have hi1 := bv64_add1_lt59 i (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) haPs) hfit
  have hj1 := bv64_add1_lt59 j (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbPs) hfit
  have hk1 := bv64_add1_lt59 k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstK) hfit
  have hwaPs := getD_take_eq_getElem ht.1 hplen haDst haPs hwa
  have hwbPs := getD_take_eq_getElem ht.1 hplen hbDst hbPs hwb
  have hpa := Nat.lt_of_le_of_lt (bv64_and_le wa 0xFFFFFFFF#64) (by decide : 0xFFFFFFFF < 2 ^ 32)
  have hpb := Nat.lt_of_le_of_lt (bv64_and_le wb 0xFFFFFFFF#64) (by decide : 0xFFFFFFFF < 2 ^ 32)
  have hpfit : monWordPow wa + monWordPow wb < 2 ^ 32 := by
    unfold monWordPow; rw [hpsum, BitVec.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hpa hpb) (by decide))] at hpsLt
    exact hpsLt
  have hpack : (va <<< 32) ||| psum =
      packMonWord (wa >>> 32) (BitVec.ofNat 64 (monWordPow wa + monWordPow wb)) := by
    have hpsEq : psum = BitVec.ofNat 64 (monWordPow wa + monWordPow wb) := by
      unfold monWordPow; apply BitVec.eq_of_toNat_eq
      rw [hpsum, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hva, hpsEq]
  refine ⟨_, ⟨hm1, len_set hplen⟩,
    ⟨hi1 ▸ hi_lt, hj1 ▸ hj_lt,
     by rw [hk1, hi1, hj1, Nat.add_right_comm]; exact Nat.le_succ_of_le (Nat.succ_le_succ hkle)⟩,
    ⟨take_set_add1_ge ht.1, fun ctx => ?_⟩⟩
  rw [hk1, hi1, hj1, hpack, drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (hplen ▸ hdstK)]
  have hden' := ht.2 ctx; unfold monSlice at hden' ⊢
  rw [drop_take_succ_cons ps _ _ i.toNat hi_lt (Nat.le_trans haEnd hdstPs),
    drop_take_succ_cons ps _ _ j.toNat hj_lt (Nat.le_trans hbEnd hdstPs), ← hwaPs, ← hwbPs] at hden'
  exact (monWordsDen_merge_both ctx _ _ _ wa wb hvar hpfit).trans hden'

private theorem monMul_exit_post {pool a b dst cap : BitVec 64} {ps ps' : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml ml1 : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} (hs : monMulSt pool a b dst ps R i j k ps' ml)
    (hm1 : (array64 pool (ps'.set dst.toNat k) ⋆ R) ml1)
    (hfitDstCap : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ cap.toNat)
    (hcapLen : cap.toNat ≤ ps.length) (hfit : ps.length < 2 ^ 59)
    (hge : (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat ≤ i.toNat + j.toNat)
    (hQ : ∀ (r : BitVec 64) (ps' : List (BitVec 64)) (mem' : Mem 64),
      ps'.length = ps.length → (array64 pool ps' ⋆ R) mem' →
        ps'.take dst.toNat = ps.take dst.toNat →
        (r ≠ 0#64 → dst.toNat < r.toNat ∧ r.toNat ≤ cap.toNat ∧ MonValid ps' r.toNat dst.toNat ∧
          ∀ {α : Type} [CommSemiring α] (ctx : Context α),
            monWordsDen ctx (monSlice ps' dst.toNat) =
              monWordsDen ctx (monSlice ps a.toNat) * monWordsDen ctx (monSlice ps b.toNat)) →
        Q (r, ()) mem') :
    Q (dst + 1 + k, ()) ml1 := by
  have hplen := hs.1.2; have hb := hs.2.1; have ht := hs.2.2
  obtain ⟨hi_eq, hj_eq⟩ := nat_sum_eq_parts hb.1 hb.2.1 hge
  have hdstLtR : dst.toNat < dst.toNat + 1 + k.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hrCap : dst.toNat + 1 + k.toNat ≤ cap.toNat := by
    have h1 : dst.toNat + 1 + k.toNat ≤ dst.toNat + 1 +
        ((ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat) :=
      Nat.add_le_add_left (Nat.le_trans hb.2.2 (Nat.add_le_add hb.1 hb.2.1)) _
    rw [← Nat.add_assoc] at h1; exact Nat.le_trans h1 hfitDstCap
  have hrPs := Nat.le_trans hrCap hcapLen
  have hr_toNat : (dst + 1 + k).toNat = dst.toNat + 1 + k.toNat :=
    bv64_add3_toNat dst 1#64 k (lt64_of_lt59 (Nat.lt_of_le_of_lt hrPs hfit))
  refine hQ (dst + 1 + k) (ps'.set dst.toNat k) _ (len_set hplen) hm1 ?_ (fun _ => ?_)
  · rw [take_set_ge _ _ _ _ (Nat.le_refl _)]; exact ht.1
  · have hpkDst : (ps'.set dst.toNat k).getD dst.toNat 0#64 = k :=
      getD_set_self _ _ _ _ (hplen ▸ Nat.lt_of_lt_of_le hdstLtR hrPs)
    refine ⟨hr_toNat ▸ hdstLtR, hr_toNat ▸ hrCap,
      ⟨hr_toNat ▸ hdstLtR, by rw [List.length_set, hplen, hr_toNat]; exact hrPs,
        by rw [hpkDst, hr_toNat]; exact Nat.le_refl _⟩, fun ctx => ?_⟩
    have hms : monSlice (ps'.set dst.toNat k) dst.toNat =
        (ps'.drop (dst.toNat + 1)).take k.toNat := by
      unfold monSlice; rw [hpkDst, drop_take_set_lt ps' _ k.toNat dst.toNat k (Nat.lt_succ_self _)]
    rw [hms]
    have hden' := ht.2 ctx
    have hdropA : (monSlice ps a.toNat).drop i.toNat = [] :=
      List.drop_eq_nil_of_le (by
        unfold monSlice; rw [hi_eq, List.length_take]; exact Nat.min_le_left _ _)
    have hdropB : (monSlice ps b.toNat).drop j.toNat = [] :=
      List.drop_eq_nil_of_le (by
        unfold monSlice; rw [hj_eq, List.length_take]; exact Nat.min_le_left _ _)
    rw [hdropA, hdropB, show monWordsDen ctx [] = 1 from rfl,
      Semiring.mul_one, Semiring.mul_one] at hden'
    exact hden'

/-- `crp_mon_mul` satisfies `monMulSpec`. -/
public theorem crp_mon_mul_wp (Γ : Env) :
    ∀ xs m Q X, monMulSpec xs m Q X → Func.wp Γ crp_mon_mul_body xs m Q X := by
  rintro ⟨pool, a, b, dst, cap, ⟨⟩⟩ mem Q X ⟨ps, R, hpre⟩
  refine (fun hm hfit hdstCap hcapLen haV hbV hQ => ?_)
    hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2
  have herr0 : ∀ ps' ml, ps'.length = ps.length → (array64 pool ps' ⋆ R) ml →
      ps'.take dst.toNat = ps.take dst.toNat → Q (0#64, ()) ml :=
    fun ps' ml hl hml hp => hQ 0#64 ps' ml hl hml hp (fun h => absurd rfl h)
  have hdstPs := Nat.le_trans hdstCap hcapLen
  have hret0 : wp Γ Q X (Expr.ret (.imm (t := i64) 0#64, ())) mem := herr0 ps mem rfl hm rfl
  dsimp only [Func.wp, crp_mon_mul_body]
  refine wp_ld_var (Nat.lt_of_lt_of_le haV.1 hdstPs) hm fun la hla =>
    wp_ld_var (Nat.lt_of_lt_of_le hbV.1 hdstPs) hm fun lb hlb =>
    wp_jnz_ugt (fun _ => hret0) fun hlaCap => wp_jnz_ugt (fun _ => hret0) fun hlbCap =>
    wp_add_var fun maxk hmaxk => wp_jnz_uge (fun _ => hret0) fun hmaxkCap =>
    wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hret0) fun hdstRem => ?_))
  have hbd := monMul_bounds_ok hcapLen hfit hlaCap hlbCap hmaxk hmaxkCap hdstRem
  refine wp_loop_vars3 (fun i j _ => (la.toNat - i.toNat) + (lb.toNat - j.toNat))
    (monMulInv pool a b dst ps R) (fun _ i j k ml ih hi => ?_) (fun _ hJ => ?_)
  · rcases hi with ⟨ps', hs⟩
    refine wp_step_add_i64 (wp_jnz_ult (fun hijLt => ?_) fun hijGe => ?_)
    · refine wp_jnz_uge (fun hjGe => ?_) fun hjLt => ?_
      · have hijEq := bv64_add_toNat i j (lt64_of_lt59 (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.add_le_add (hla ▸ hs.2.1.1) (hlb ▸ hs.2.1.2.1))
            (Nat.le_trans (Nat.le_of_lt hbd.2.1) hcapLen)) hfit))
        dsimp only [Arg.val] at hijLt hjGe; rw [hijEq, hbd.1] at hijLt
        have hiLt := Nat.lt_of_add_lt_add_right
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hjGe _) hijLt)
        have hfitDst_ps : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
            (ps.getD b.toNat 0#64).toNat ≤ ps.length := hla ▸ hlb ▸ Nat.le_trans hbd.2.2 hcapLen
        have hdstLt : dst.toNat + 1 + k.toNat < ps'.length :=
          hs.1.2 ▸ nat_dst_k_lt hfitDst_ps hs.2.1.2.2 (hla ▸ hlb ▸ hijLt)
        have haIdxLt : a.toNat + 1 + i.toNat < ps'.length :=
          hs.1.2 ▸ nat_lt_add1_le (hla ▸ hiLt) (Nat.le_trans haV.2.2 hdstPs)
        exact wp_add2_mul_add (wp_add2_mul_add
          (wp_load_array64 (addr_add1_add_mul8 pool a i (lt64_of_lt59 (Nat.lt_trans haIdxLt
            (hs.1.2 ▸ hfit)))) haIdxLt hs.1.1
            (wp_store_array64 (addr_add1_add_mul8 pool dst k (lt64_of_lt59 (Nat.lt_trans hdstLt
              (hs.1.2 ▸ hfit)))) hdstLt hs.1.1 fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64
                (ih (i + 1) j (k + 1) m1 (bv64_dec_measure_left hiLt)
                  (monMul_step_left hs (getElem_eq_getD0 ps' haIdxLt rfl) hm1 haV.2.2
                    hfitDst_ps hfit (hla ▸ hiLt)))))))
      · refine wp_jnz_uge (fun _ => ?_) fun hiLt => ?_
        · have hijEq := bv64_add_toNat i j (lt64_of_lt59 (Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.add_le_add (hla ▸ hs.2.1.1) (hlb ▸ hs.2.1.2.1))
              (Nat.le_trans (Nat.le_of_lt hbd.2.1) hcapLen)) hfit))
          dsimp only [Arg.val] at hijLt hjLt; rw [hijEq, hbd.1] at hijLt
          have hfitDst_ps : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
              (ps.getD b.toNat 0#64).toNat ≤ ps.length := hla ▸ hlb ▸ Nat.le_trans hbd.2.2 hcapLen
          have hdstLt : dst.toNat + 1 + k.toNat < ps'.length :=
            hs.1.2 ▸ nat_dst_k_lt hfitDst_ps hs.2.1.2.2 (hla ▸ hlb ▸ hijLt)
          have hbIdxLt : b.toNat + 1 + j.toNat < ps'.length :=
            hs.1.2 ▸ nat_lt_add1_le (hlb ▸ hjLt) (Nat.le_trans hbV.2.2 hdstPs)
          exact wp_add2_mul_add (wp_add2_mul_add
            (wp_load_array64 (addr_add1_add_mul8 pool b j (lt64_of_lt59 (Nat.lt_trans hbIdxLt
              (hs.1.2 ▸ hfit)))) hbIdxLt hs.1.1
              (wp_store_array64 (addr_add1_add_mul8 pool dst k (lt64_of_lt59 (Nat.lt_trans hdstLt
                (hs.1.2 ▸ hfit)))) hdstLt hs.1.1 fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64
                  (ih i (j + 1) (k + 1) m1 (bv64_dec_measure_right hjLt)
                    (monMul_step_right hs (getElem_eq_getD0 ps' hbIdxLt rfl) hm1 hbV.2.2
                      hfitDst_ps hfit (hlb ▸ hjLt)))))))
        · dsimp only [Arg.val] at hjLt hiLt
          have hfitDst_ps : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
              (ps.getD b.toNat 0#64).toNat ≤ ps.length := hla ▸ hlb ▸ Nat.le_trans hbd.2.2 hcapLen
          have hdstLt : dst.toNat + 1 + k.toNat < ps'.length :=
            hs.1.2 ▸ nat_dst_k_lt hfitDst_ps hs.2.1.2.2 (Nat.add_lt_add (hla ▸ hiLt) (hlb ▸ hjLt))
          have hdst64 := lt64_of_lt59 (Nat.lt_trans hdstLt (hs.1.2 ▸ hfit))
          have haIdxLt : a.toNat + 1 + i.toNat < ps'.length :=
            hs.1.2 ▸ nat_lt_add1_le (hla ▸ hiLt) (Nat.le_trans haV.2.2 hdstPs)
          have hbIdxLt : b.toNat + 1 + j.toNat < ps'.length :=
            hs.1.2 ▸ nat_lt_add1_le (hlb ▸ hjLt) (Nat.le_trans hbV.2.2 hdstPs)
          refine wp_ld_add1 (lt64_of_lt59 (Nat.lt_trans haIdxLt (hs.1.2 ▸ hfit))) haIdxLt hs.1.1
            fun wa hwa => wp_ld_add1 (lt64_of_lt59 (Nat.lt_trans hbIdxLt (hs.1.2 ▸ hfit)))
            hbIdxLt hs.1.1 fun wb hwb => wp_lshr_var fun va hva => wp_lshr_var fun vb hvb =>
            wp_jnz_ult (fun _ => ?_) fun hvaGe => ?_
          · exact wp_add2_mul_add (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt
              hs.1.1 fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64
                (ih (i + 1) j (k + 1) m1 (bv64_dec_measure_left hiLt)
                  (monMul_step_left hs hwa hm1 haV.2.2 hfitDst_ps hfit (hla ▸ hiLt)))))
          · refine wp_jnz_ugt (fun _ => ?_) fun hvaLe => ?_
            · exact wp_add2_mul_add (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt
                hs.1.1 fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64
                  (ih i (j + 1) (k + 1) m1 (bv64_dec_measure_right hjLt)
                    (monMul_step_right hs hwb hm1 hbV.2.2 hfitDst_ps hfit (hlb ▸ hjLt)))))
            · refine wp_step_and_i64 (wp_step_and_i64 (wp_add_var fun psum hpsum =>
                wp_jnz_uge (fun _ => herr0 ps' ml hs.1.2 hs.1.1 hs.2.2.1) fun hpsLt => ?_))
              dsimp only [Arg.val] at hvaGe hvaLe hpsLt
              exact wp_add2_mul_add (wp_step_shl_i64 (wp_step_or_i64
                (wp_store_array64 (addr_add1_add_mul8 pool dst k hdst64) hdstLt hs.1.1
                  fun m1 hm1 => wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64
                    (ih (i + 1) (j + 1) (k + 1) m1 (bv64_dec_measure_both hiLt hjLt)
                      (monMul_step_both hs hwa hwb hva
                        (hva ▸ hvb ▸ BitVec.eq_of_toNat_eq (Nat.le_antisymm hvaLe hvaGe))
                        hpsum hpsLt hm1 haV.2.2 hbV.2.2 hfitDst_ps hfit
                        (hla ▸ hiLt) (hlb ▸ hjLt))))))))
    · have hplen := hs.1.2
      have hijEq := bv64_add_toNat i j (lt64_of_lt59 (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add (hla ▸ hs.2.1.1) (hlb ▸ hs.2.1.2.1))
          (Nat.le_trans (Nat.le_of_lt hbd.2.1) hcapLen)) hfit))
      dsimp only [Arg.val] at hijGe; rw [hijEq, hbd.1] at hijGe
      have hdstLen : dst.toNat < ps'.length :=
        hplen ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_of_add_le_left (le_of_add_le_left (Nat.le_trans hbd.2.2 hcapLen)))
      exact wp_mul_add (wp_store_array64 (addr_mul8_var pool dst) hdstLen hs.1.1 fun _ hmF =>
        wp_step_add_i64 (wp_step_add_i64 (monMul_exit_post hs hmF (hla ▸ hlb ▸ hbd.2.2) hcapLen
          hfit (hla ▸ hlb ▸ hijGe) hQ)))
  · exact hJ 0#64 0#64 0#64 mem ⟨ps, ⟨hm, rfl⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      ⟨rfl, fun ctx => by
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.drop_zero,
          List.drop_zero, show monWordsDen ctx [] = 1 from rfl, Semiring.one_mul]⟩⟩

/-! ## 4. `crp_merge_pass_wp` & `crp_sort_ix_wp` -/

private def sortMem (pool tmon ix ix2 : BitVec 64)
    (ps tms ixs ix2s : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s ⋆ R) m

private def mergeOuterInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s : List (BitVec 64))
    (R : Mem 64 → Prop) (lo : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ix2s_lo, (sortMem pool tmon ix ix2 ps tms ixs ix2s_lo R ml ∧ ix2s_lo.length = ix2s.length) ∧
    lo.toNat ≤ n.toNat ∧ (ix2s_lo.take lo.toNat).Perm (ixs.take lo.toNat)

private def mergeInnerSt (pool tmon ix ix2 : BitVec 64) (ps tms ixs ix2s_lo : List (BitVec 64))
    (R : Mem 64 → Prop) (lo mid hi p q o : BitVec 64) (ix2s' : List (BitVec 64))
    (ml : Mem 64) : Prop :=
  (sortMem pool tmon ix ix2 ps tms ixs ix2s' R ml ∧ ix2s'.length = ix2s_lo.length) ∧
  ((lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat) ∧ (mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat)) ∧
  (o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
    ix2s'.take lo.toNat = ix2s_lo.take lo.toNat ∧
    (((ix2s'.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat)))

private def mergeInnerInv (pool tmon ix ix2 : BitVec 64) (ps tms ixs ix2s_lo : List (BitVec 64))
    (R : Mem 64 → Prop) (lo mid hi p q o : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ix2s', mergeInnerSt pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p q o ix2s' ml

private theorem mergePass_mid_hi_ok {lo w n mid hi : BitVec 64} {len : Nat}
    (hlo : lo.toNat < n.toNat) (hn : n.toNat ≤ len) (hfit : len < 2 ^ 59)
    (hwpos : 0 < w.toNat) (hwlt : w.toNat < 2 ^ 60)
    (hmid : mid = if (lo + w).toNat < n.toNat then lo + w else n)
    (hhi : hi = if (lo + w + w).toNat < n.toNat then lo + w + w else n) :
    lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ hi.toNat ∧ hi.toNat ≤ n.toNat ∧ lo.toNat < hi.toNat := by
  have hlo59 : lo.toNat < 2 ^ 59 := Nat.lt_trans (Nat.lt_of_lt_of_le hlo hn) hfit
  have hlow := bv64_add_toNat lo w (Nat.lt_trans (Nat.add_lt_add hlo59 hwlt) (by decide))
  have hlow2 := bv64_add3_toNat lo w w
    (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add hlo59 hwlt) hwlt) (by decide))
  exact hmid ▸ hhi ▸ mergePass_mid_hi_bounds hlo hwpos hlow hlow2

private theorem mergeInner_step_p {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 : List (BitVec 64)} {R : Mem 64 → Prop} {ml ml1 : Mem 64}
    {hvp : p.toNat < ixs.length}
    (hs : mergeInnerSt pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p q o ix2s1 ml)
    (hmem : sortMem pool tmon ix ix2 ps tms ixs (ix2s1.set o.toNat (ixs[p.toNat]'hvp)) R ml1)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (hfit : ix2s_lo.length < 2 ^ 59) (hp_lt : p.toNat < mid.toNat) (ho_lt : o.toNat < hi.toNat) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi (p + 1) q (o + 1) ml1 := by
  have hlen1 := hs.1.2; have hb := hs.2.1; have ht := hs.2.2
  have hp1 := bv64_add1_lt59 p
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hb.2.1 hb.2.2)) hhi_i2) hfit
  have ho1 := bv64_add1_lt59 o (Nat.lt_of_lt_of_le ho_lt hhi_i2) hfit
  obtain ⟨htk, hperm'⟩ := listMerge_step_p hb.1.1 hp_lt hb.2.1 hb.2.2 hhi_i (hlen1 ▸ hhi_i2)
    ht.1 ht.2.1 rfl ht.2.2
  exact ⟨_, ⟨hmem, len_set hlen1⟩, ⟨⟨hp1 ▸ Nat.le_succ_of_le hb.1.1, hp1 ▸ hp_lt⟩, hb.2⟩,
    ⟨ho1 ▸ hp1 ▸ (congrArg (· + 1) ht.1).trans (nat_sub_eq_of_le hb.1.1 hb.2.1).1, htk,
     ho1 ▸ hp1 ▸ hperm'⟩⟩

private theorem mergeInner_step_q {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 : List (BitVec 64)} {R : Mem 64 → Prop} {ml ml1 : Mem 64}
    {hvq : q.toNat < ixs.length}
    (hs : mergeInnerSt pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p q o ix2s1 ml)
    (hmem : sortMem pool tmon ix ix2 ps tms ixs (ix2s1.set o.toNat (ixs[q.toNat]'hvq)) R ml1)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (hfit : ix2s_lo.length < 2 ^ 59) (hq_lt : q.toNat < hi.toNat) (ho_lt : o.toNat < hi.toNat) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p (q + 1) (o + 1) ml1 := by
  have hlen1 := hs.1.2; have hb := hs.2.1; have ht := hs.2.2
  have hq1 := bv64_add1_lt59 q (Nat.lt_of_lt_of_le hq_lt hhi_i2) hfit
  have ho1 := bv64_add1_lt59 o (Nat.lt_of_lt_of_le ho_lt hhi_i2) hfit
  obtain ⟨htk, hperm'⟩ := listMerge_step_q hb.1.1 hb.1.2 hb.2.1 hq_lt hhi_i (hlen1 ▸ hhi_i2)
    ht.1 ht.2.1 rfl ht.2.2
  exact ⟨_, ⟨hmem, len_set hlen1⟩, ⟨hb.1, ⟨hq1 ▸ Nat.le_succ_of_le hb.2.1, hq1 ▸ hq_lt⟩⟩,
    ⟨ho1 ▸ hq1 ▸ (congrArg (· + 1) ht.1).trans (nat_sub_eq_of_le hb.1.1 hb.2.1).2, htk,
     ho1 ▸ hq1 ▸ hperm'⟩⟩

/-- `crp_merge_pass` satisfies `mergePassSpec`. -/
public theorem crp_merge_pass_wp (Γ : Env) (hMin : Γ.Has "crp_min" minSpec)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ crp_merge_pass_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, w, ⟨⟩⟩ mem Q X ⟨ps, tms, ixs, ix2s, top, R, hpre⟩
  refine (fun (hm : sortMem pool tmon ix ix2 ps tms ixs ix2s R mem)
      hpf hi2f hnt hni hni2 hwpos hwlt hixBnd hmonV hQ => ?_)
    hpre.1 hpre.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1
    hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1
    hpre.2.2.2.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [Func.wp, crp_merge_pass_body]
  refine wp_while_ult1 (init := 0#64) (lim := n) (fun lo => n.toNat - lo.toNat)
    (mergeOuterInv pool tmon ix ix2 n ps tms ixs ix2s R)
    ⟨ix2s, ⟨hm, rfl⟩, Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero]⟩
    (fun _ lo ml ih hlo hlo_lt => ?_) (fun _ lo ml hlo hlo_ge => ?_)
  · rcases hlo with ⟨ix2s_lo, hlo⟩
    refine wp_step_add_i64 (call_min_var hMin fun mid hmid =>
      wp_step_add_i64 (wp_step_add_i64 (call_min_var hMin fun hi hhi => ?_)))
    have hmb := mergePass_mid_hi_ok hlo_lt hni2 hi2f hwpos hwlt hmid hhi
    refine wp_loop_vars3 (fun _ _ o => hi.toNat - o.toNat)
      (mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi)
      (fun _ p q o ml1 ih1 h1 => ?_) (fun _ hJ1 => ?_)
    · rcases h1 with ⟨ix2s1, hs⟩
      refine wp_jnz_ult (fun ho_lt => ?_) fun ho_ge => ?_
      · refine wp_jnz_uge (fun hq_ge => ?_) fun hq_lt => ?_
        · dsimp only [Arg.val] at ho_lt hq_ge
          have hhi_i := Nat.le_trans hmb.2.2.1 hni
          have hhi_i2 : hi.toNat ≤ ix2s_lo.length := hlo.1.2 ▸ Nat.le_trans hmb.2.2.1 hni2
          have hp_lt := nat_merge_plt hs.2.1.1.1 hs.2.1.2.1 (hs.2.2.1 ▸ ho_lt) hq_ge
          have hpLtI : p.toNat < ixs.length :=
            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hs.2.1.2.1 hs.2.1.2.2)) hhi_i
          have hoLt2 : o.toNat < ix2s1.length := hs.1.2 ▸ Nat.lt_of_lt_of_le ho_lt hhi_i2
          exact wp_mul_add (wp_mul_add (wp_load_array64 (addr_mul8_var ix p) hpLtI (sep4_3 hs.1.1)
            (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hs.1.1) fun m2 hm2 =>
              wp_step_add_i64 (wp_step_add_i64 (ih1 (p + 1) q (o + 1) m2 (bv64_dec_measure ho_lt)
                (mergeInner_step_p hs (sep4_4_back hm2) hhi_i hhi_i2 (hlo.1.2 ▸ hi2f)
                  hp_lt ho_lt))))))
        · refine wp_jnz_uge (fun _ => ?_) fun hp_lt => ?_
          · dsimp only [Arg.val] at ho_lt hq_lt
            have hhi_i := Nat.le_trans hmb.2.2.1 hni
            have hhi_i2 : hi.toNat ≤ ix2s_lo.length := hlo.1.2 ▸ Nat.le_trans hmb.2.2.1 hni2
            have hqLtI : q.toNat < ixs.length := Nat.lt_of_lt_of_le hq_lt hhi_i
            have hoLt2 : o.toNat < ix2s1.length := hs.1.2 ▸ Nat.lt_of_lt_of_le ho_lt hhi_i2
            exact wp_mul_add (wp_mul_add (wp_load_array64 (addr_mul8_var ix q) hqLtI
              (sep4_3 hs.1.1) (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hs.1.1)
                fun m2 hm2 => wp_step_add_i64 (wp_step_add_i64 (ih1 p (q + 1) (o + 1) m2
                  (bv64_dec_measure ho_lt) (mergeInner_step_q hs (sep4_4_back hm2)
                    hhi_i hhi_i2 (hlo.1.2 ▸ hi2f) hq_lt ho_lt))))))
          · dsimp only [Arg.val] at ho_lt hq_lt hp_lt
            have hhi_i := Nat.le_trans hmb.2.2.1 hni
            have hhi_i2 : hi.toNat ≤ ix2s_lo.length := hlo.1.2 ▸ Nat.le_trans hmb.2.2.1 hni2
            have hoLt2 : o.toNat < ix2s1.length := hs.1.2 ▸ Nat.lt_of_lt_of_le ho_lt hhi_i2
            have hpLtN := Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hs.2.1.2.1 hs.2.1.2.2)) hmb.2.2.1
            have hqLtN := Nat.lt_of_lt_of_le hq_lt hmb.2.2.1
            have hpLtI : p.toNat < ixs.length := Nat.lt_of_lt_of_le hpLtN hni
            have hqLtI : q.toNat < ixs.length := Nat.lt_of_lt_of_le hq_lt hhi_i
            refine wp_ld_var hpLtI (sep4_3 hs.1.1) fun ip hip =>
              wp_ld_var hqLtI (sep4_3 hs.1.1) fun iq hiq =>
              wp_ld_var (Nat.lt_of_lt_of_le (hip ▸ hixBnd p.toNat hpLtN) hnt) (sep4_2 hs.1.1)
                fun mp hmp =>
              wp_ld_var (Nat.lt_of_lt_of_le (hiq ▸ hixBnd q.toNat hqLtN) hnt) (sep4_2 hs.1.1)
                fun mq hmq =>
              call_step_vs hCmp (pool, mp, mq, ())
                ⟨ps, top, _, sep4_1 hs.1.1, hpf, hmp ▸ hmonV _ (hip ▸ hixBnd p.toNat hpLtN),
                 hmq ▸ hmonV _ (hiq ▸ hixBnd q.toNat hqLtN), fun _ _ =>
                  wp_step_sext32_64 (wp_jnz_sle_any ?_ ?_)⟩ rfl
            · exact wp_mul_add (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hs.1.1)
                fun m2 hm2 => wp_step_add_i64 (wp_step_add_i64
                  (ih1 (p + 1) q (o + 1) m2 (bv64_dec_measure ho_lt)
                    (mergeInner_step_p hs
                      (sep4_4_back ((getElem_eq_getD0 ixs hpLtI rfl ▸ hip) ▸ hm2))
                      hhi_i hhi_i2 (hlo.1.2 ▸ hi2f) hp_lt ho_lt))))
            · exact wp_mul_add (wp_store_array64 (addr_mul8_var ix2 o) hoLt2 (sep4_4 hs.1.1)
                fun m2 hm2 => wp_step_add_i64 (wp_step_add_i64
                  (ih1 p (q + 1) (o + 1) m2 (bv64_dec_measure ho_lt)
                    (mergeInner_step_q hs
                      (sep4_4_back ((getElem_eq_getD0 ixs hqLtI rfl ▸ hiq) ▸ hm2))
                      hhi_i hhi_i2 (hlo.1.2 ▸ hi2f) hq_lt ho_lt))))
      · have hb := hs.2.1; have ht := hs.2.2
        dsimp only [Arg.val] at ho_ge
        have ho_hi := Nat.le_antisymm (ht.1 ▸ nat_merge_le hb.1.1 hb.1.2 hb.2.1 hb.2.2) ho_ge
        obtain ⟨hp_eq, hq_eq⟩ := nat_merge_exit hb.1.1 hb.1.2 hb.2.1 hb.2.2 (ht.1 ▸ ho_ge)
        have hperm1 := ht.2.2
        rw [hp_eq, hq_eq, ho_hi, Nat.sub_self, Nat.sub_self, List.take_zero, List.take_zero,
          List.append_nil, List.append_nil] at hperm1
        exact ih hi ml1 (Nat.sub_lt_sub_left hlo_lt hmb.2.2.2)
          ⟨ix2s1, ⟨hs.1.1, hs.1.2.trans hlo.1.2⟩, hmb.2.2.1,
           listMerge_pass_combine (Nat.le_trans hmb.1 hmb.2.1) hlo.2.2 ht.2.1 hperm1⟩
    · exact hJ1 lo mid lo ml ⟨ix2s_lo, ⟨hlo.1.1, rfl⟩,
        ⟨⟨Nat.le_refl _, hmb.1⟩, ⟨Nat.le_refl _, hmb.2.1⟩⟩,
        ⟨by rw [Nat.sub_self, Nat.sub_self, Nat.add_zero], rfl,
         listMerge_init_perm ixs ix2s_lo hmb.1 hmb.2.1 (Nat.le_trans hmb.2.2.1 hni)⟩⟩
  · rcases hlo with ⟨ix2s_lo, hlo⟩
    exact hQ ix2s_lo ml hlo.1.2 hlo.1.1 (Nat.le_antisymm hlo.2.1 hlo_ge ▸ hlo.2.2)

private def sortInitInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s : List (BitVec 64))
    (R : Mem 64 → Prop) (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ixs1, (sortMem pool tmon ix ix2 ps tms ixs1 ix2s R ml ∧ ixs1.length = ixs.length) ∧
    i.toNat ≤ n.toNat ∧ ixs1.take i.toNat = (List.range i.toNat).map (BitVec.ofNat 64)

private def sortOuterInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s : List (BitVec 64))
    (R : Mem 64 → Prop) (w : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ixs2 ix2s2,
    (sortMem pool tmon ix ix2 ps tms ixs2 ix2s2 R ml ∧
      ixs2.length = ixs.length ∧ ix2s2.length = ix2s.length) ∧
    (0 < w.toNat ∧ w.toNat < 2 ^ 60) ∧
    (ixs2.take n.toNat).Perm ((List.range n.toNat).map (BitVec.ofNat 64))

private def sortCopyInv (pool tmon ix ix2 n : BitVec 64) (ps tms ixs ix2s3 : List (BitVec 64))
    (R : Mem 64 → Prop) (j : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ ixs3, (sortMem pool tmon ix ix2 ps tms ixs3 ix2s3 R ml ∧ ixs3.length = ixs.length) ∧
    j.toNat ≤ n.toNat ∧ ixs3.take j.toNat = ix2s3.take j.toNat

/-- `crp_sort_ix` satisfies `sortIxSpec`. -/
public theorem crp_sort_ix_wp (Γ : Env) (hPass : Γ.Has "crp_merge_pass" mergePassSpec) :
    ∀ xs m Q X, sortIxSpec xs m Q X → Func.wp Γ crp_sort_ix_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, ⟨⟩⟩ mem Q X ⟨ps, tms, ixs, ix2s, top, R, hpre⟩
  refine (fun (hm : sortMem pool tmon ix ix2 ps tms ixs ix2s R mem)
      hpf htf hif hi2f hnt hni hni2 hmonV hQ => ?_)
    hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1
    hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2
  dsimp only [Func.wp, crp_sort_ix_body]
  refine wp_while_ult1 (init := 0#64) (lim := n) (fun i => n.toNat - i.toNat)
    (sortInitInv pool tmon ix ix2 n ps tms ixs ix2s R)
    ⟨ixs, ⟨hm, rfl⟩, Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.range_zero,
        List.map_nil]⟩
    (fun _ i ml ih hi hi_lt => ?_) (fun _ i ml hi hi_ge => ?_)
  · rcases hi with ⟨ixs1, hi⟩
    have hiLtI : i.toNat < ixs1.length := hi.1.2 ▸ Nat.lt_of_lt_of_le hi_lt hni
    exact wp_mul_add (wp_store_array64 (addr_mul8_var ix i) hiLtI (sep4_3 hi.1.1) fun m2 hm2 =>
      wp_step_add_i64 (ih (i + 1) m2 (bv64_dec_measure hi_lt)
        ⟨_, ⟨sep4_3_back hm2, len_set hi.1.2⟩,
         bv64_add1_lt59 i (hi.1.2 ▸ hiLtI) hif ▸ hi_lt, by
          dsimp only [Arg.val]
          rw [bv64_add1_lt59 i (hi.1.2 ▸ hiLtI) hif, take_set_succ ixs1 i.toNat i hiLtI, hi.2.2,
            range_map_succ (BitVec.ofNat 64), BitVec.ofNat_toNat]; rfl⟩))
  · rcases hi with ⟨ixs1, hi⟩
    refine wp_while_ult1 (init := 1#64) (lim := n) (fun w => 2 ^ 60 - w.toNat)
      (sortOuterInv pool tmon ix ix2 n ps tms ixs ix2s R)
      ⟨ixs1, ix2s, ⟨hi.1.1, hi.1.2, rfl⟩, ⟨by decide, by decide⟩,
        (show ixs1.take n.toNat = _ from Nat.le_antisymm hi.2.1 hi_ge ▸ hi.2.2) ▸ List.Perm.refl _⟩
      (fun _ w ml2 ih2 hw hw_n => ?_) (fun _ _ ml2 hw _ => ?_)
    · rcases hw with ⟨ixs2, ix2s2, hw⟩
      refine call_step_vs hPass (pool, tmon, ix, ix2, n, w, ())
        ⟨ps, tms, ixs2, ix2s2, top, R, hw.1.1, hpf, htf, hw.1.2.1 ▸ hif, hw.1.2.2 ▸ hi2f,
         hnt, hw.1.2.1 ▸ hni, hw.1.2.2 ▸ hni2, hw.2.1.1, hw.2.1.2,
         perm_range_getD_lt (hw.1.2.1 ▸ hni) (lt64_of_lt59 (Nat.lt_of_le_of_lt hni hif)) hw.2.2,
         hmonV, fun ix2s3 mem3 hlen3 hm3 hperm3 => ?_⟩ rfl
      dsimp only
      refine wp_while_ult1 (init := 0#64) (lim := n) (fun j => n.toNat - j.toNat)
        (sortCopyInv pool tmon ix ix2 n ps tms ixs ix2s3 R)
        ⟨ixs2, ⟨hm3, hw.1.2.1⟩, Nat.zero_le _, by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.take_zero]⟩
        (fun _ j mlc ihc hj hj_lt => ?_) (fun _ j mlc hj hj_ge => ?_)
      · rcases hj with ⟨ixs3, hj⟩
        have hjLtI : j.toNat < ixs3.length := hj.1.2 ▸ Nat.lt_of_lt_of_le hj_lt hni
        have hjLtI2 : j.toNat < ix2s3.length :=
          (hlen3.trans hw.1.2.2) ▸ Nat.lt_of_lt_of_le hj_lt hni2
        exact wp_mul_add (wp_mul_add (wp_load_array64 (addr_mul8_var ix2 j) hjLtI2 (sep4_4 hj.1.1)
          (wp_store_array64 (addr_mul8_var ix j) hjLtI (sep4_3 hj.1.1) fun mc2 hmc2 =>
            wp_step_add_i64 (ihc (j + 1) mc2 (bv64_dec_measure hj_lt)
              ⟨_, ⟨sep4_3_back hmc2, len_set hj.1.2⟩,
               bv64_add1_lt59 j (hj.1.2 ▸ hjLtI) hif ▸ hj_lt, by
                dsimp only [Arg.val]
                rw [bv64_add1_lt59 j (hj.1.2 ▸ hjLtI) hif, take_set_succ ixs3 j.toNat _ hjLtI,
                  hj.2.2]
                exact (List.take_succ_eq_append_getElem hjLtI2).symm⟩))))
      · rcases hj with ⟨ixs3, hj⟩
        exact wp_step_add_i64 (by
          have hw59 : w.toNat < 2 ^ 59 := Nat.lt_trans (Nat.lt_of_lt_of_le hw_n hni) hif
          have hww := bv64_add_self_toNat w (Nat.lt_trans hw59 (by decide))
          exact ih2 (w + w) mlc
            (Nat.sub_lt_sub_left hw.2.1.2 (hww ▸ Nat.lt_add_of_pos_right hw.2.1.1))
            ⟨ixs3, ix2s3, ⟨hj.1.1, hj.1.2, hlen3.trans hw.1.2.2⟩,
             ⟨hww ▸ Nat.add_pos_left hw.2.1.1 _, hww ▸ Nat.add_lt_add hw59 hw59⟩,
             (Nat.le_antisymm hj.2.1 hj_ge ▸ hj.2.2) ▸ hperm3.trans hw.2.2⟩)
    · rcases hw with ⟨ixs2, ix2s2, hw⟩
      exact hQ ixs2 ix2s2 ml2 hw.1.2.1 hw.1.2.2 hw.1.1 hw.2.2

end LeanQbe.T.Examples.GrindCheckers.CommRing
