/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.MonProofs`: FrameCalc WP Proofs for Shared Monomial & Sort Kernels

Proves (`<= std3`, `0` sorry):
* `crp_min_wp`
* `crp_mon_cmp_wp`
* `crp_mon_mul_wp`
* `crp_merge_pass_wp`
* `crp_sort_ix_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## Shared List & Array Index Lemmas -/

private theorem bv64_mul8_div8 (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    (x * 8#64).toNat / 8 = x.toNat := by
  bv_omega

private theorem nat_mul8_div8 (x : Nat) (hx : x < 2 ^ 60) :
    x * (8 % 2 ^ 64) % 2 ^ 64 / 8 = x := by
  omega

private theorem getElem_eq_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 := by
  subst hij; simp [List.getD_eq_getElem?_getD, hi]

private theorem take_set_ge {α : Type} (l : List α) (n i : Nat) (v : α) (h : n ≤ i) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem
  · simp [List.length_take]
  · intro k hk1 hk2
    have hkn : k < n ∧ k < l.length := by
      have : k < min n l.length := by simpa [List.length_take] using hk2
      omega
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega)]

private theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro k hk1 hk2
    have hki : k < i + 1 := by
      have : k < min (i + 1) l.length := by simpa [List.length_take, List.length_set] using hk1
      omega
    have hlen : (l.take i).length = i := by simp [List.length_take]; omega
    simp only [List.getElem_take]
    by_cases hlt : k < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by rw [hlen]; exact hlt)]
      simp
    · have hkeq : k = i := by omega
      subst hkeq
      rw [List.getElem_set_self (by simp; omega), List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

private theorem drop_take_set_succ {α : Type} (l : List α) (base k : Nat) (v : α)
    (hk : base + k < l.length) :
    ((l.set (base + k) v).drop base).take (k + 1) = ((l.drop base).take k) ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    have hjk : j < k + 1 := by
      have : j < min (k + 1) (l.length - base) := by
        simpa [List.length_take, List.length_drop, List.length_set] using hj1
      omega
    have hlen : ((l.drop base).take k).length = k := by
      simp [List.length_take, List.length_drop]; omega
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hlt : j < k
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by rw [hlen]; exact hlt)]
      simp
    · have hjeq : j = k := by omega
      subst hjeq
      rw [List.getElem_set_self (by simp; omega), List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

private theorem drop_take_set_succ' {α : Type} (l : List α) (base o : Nat) (v : α)
    (hbo : base ≤ o) (ho : o < l.length) :
    ((l.set o v).drop base).take (o + 1 - base) = ((l.drop base).take (o - base)) ++ [v] := by
  have h := drop_take_set_succ l base (o - base) v (by omega)
  rwa [show base + (o - base) = o by omega, show o - base + 1 = o + 1 - base by omega] at h

private theorem drop_take_set_lt {α : Type} (l : List α) (base k idx : Nat) (v : α)
    (h : idx < base) :
    ((l.set idx v).drop base).take k = (l.drop base).take k := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]
  · intro j hj1 hj2
    have hjl : base + j < l.length := by
      have : j < min k (l.length - base) := by
        simpa [List.length_take, List.length_drop] using hj2
      omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

private theorem drop_take_succ_cons {α : Type} (l : List α) (a len i : Nat)
    (hi : i < len) (hlen : a + len ≤ l.length) :
    ((l.drop a).take len).drop i =
      l[a + i]'(by omega) :: ((l.drop a).take len).drop (i + 1) := by
  apply List.ext_getElem
  · simp [List.length_drop, List.length_take]; omega
  · intro j hj1 hj2
    simp only [List.length_drop, List.length_take] at hj1
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_drop, List.getElem_take, List.getElem_cons_succ]; congr 1; omega

private theorem drop_take_split {α : Type} (l : List α) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ l.length) :
    (l.drop a).take (b - a) ++ (l.drop b).take (c - b) = (l.drop a).take (c - a) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    simp only [List.length_take, List.length_drop] at hj2
    by_cases hlt : j < b - a
    · rw [List.getElem_append_left (by simp [List.length_take, List.length_drop]; omega)]
      simp
    · rw [List.getElem_append_right (by simp [List.length_take, List.length_drop]; omega)]
      have hlen : ((l.drop a).take (b - a)).length = b - a := by
        simp [List.length_take, List.length_drop]; omega
      simp only [hlen, List.getElem_take, List.getElem_drop]
      congr 1; omega

private theorem drop_take_cons_left {α : Type} (l : List α) (p mid : Nat)
    (hp : p < mid) (hm : mid ≤ l.length) :
    (l.drop p).take (mid - p) = l[p]'(by omega) :: (l.drop (p + 1)).take (mid - (p + 1)) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]; congr 1; omega

/-! ## 1. `crp_min_wp` -/

/-- `crp_min` satisfies `minSpec`. -/
public theorem crp_min_wp (Γ : Env) :
    ∀ xs m Q X, minSpec xs m Q X → Func.wp Γ crp_min_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [minSpec] at hQ
  unfold Func.wp crp_min_body
  sym =>
    fsteps
    · tactic => simp only [show a.toNat < b.toNat by bv_omega, ↓reduceIte] at hQ; exact hQ
    · tactic => simp only [show ¬ a.toNat < b.toNat by bv_omega, ↓reduceIte] at hQ; exact hQ

/-! ## 2. `crp_mon_cmp_wp` -/

/-- `crp_mon_cmp` satisfies `monCmpSpec`. -/
public theorem crp_mon_cmp_wp (Γ : Env) :
    ∀ xs m Q X, monCmpSpec xs m Q X → Func.wp Γ crp_mon_cmp_body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ mem Q X ⟨ps, top, R, hm, hfit, hva, hvb, hQ⟩
  rcases hva with ⟨haTop, htopLen, haEnd⟩
  rcases hvb with ⟨hbTop, _, hbEnd⟩
  have ha_idx : (a * 8#64).toNat / 8 = a.toNat := bv64_mul8_div8 a (by omega)
  have hb_idx : (b * 8#64).toNat / 8 = b.toNat := bv64_mul8_div8 b (by omega)
  have ha_nidx : a.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = a.toNat := nat_mul8_div8 a.toNat (by omega)
  have hb_nidx : b.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = b.toNat := nat_mul8_div8 b.toNat (by omega)
  unfold Func.wp crp_mon_cmp_body
  sym =>
    fsteps_nogrp
    · tactic => intro h; exact absurd h (by decide)
    · tactic => intro h; exact absurd h (by decide)
    · ftactic =>
        rename_i hlt_f
        have h1 : ps[a.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) = ps.getD a.toNat 0#64 :=
          getElem_eq_getD0 ps (by omega) ha_nidx
        have h2 : ps[b.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) = ps.getD b.toNat 0#64 :=
          getElem_eq_getD0 ps (by omega) hb_nidx
        rw [h1, h2] at hlt_f hc
        have hla_eq_lb : ps.getD a.toNat 0#64 = ps.getD b.toNat 0#64 := by bv_omega
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ml = mem ∧ i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
            ∀ k < i.toNat, ps.getD (a.toNat + 1 + k) 0#64 = ps.getD (b.toNat + 1 + k) 0#64)
          (fun (i, ()) _ => (ps.getD a.toNat 0#64).toNat - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
        · rcases hi with ⟨rfl, hile, heq⟩
          sym =>
            fsteps
            · tactic => intro h; exact absurd h (by decide)
            · tactic => intro h; exact absurd h (by decide)
            · tactic =>
                rename_i hlt_i _
                rw [h1] at hlt_i; bv_omega
            · tactic =>
                rename_i hlt_i hxa_lt
                rw [h1] at hlt_i
                have hilta : i.toNat < (ps.getD a.toNat 0#64).toNat := by bv_omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                have hxa_idx : (a.toNat + 1 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8 = a.toNat + 1 + i.toNat := by omega
                have hxb_idx : (b.toNat + 1 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8 = b.toNat + 1 + i.toNat := by omega
                have hxa_eq : ps[(a.toNat + 1 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8]'(by omega) = ps.getD (a.toNat + 1 + i.toNat) 0#64 :=
                  getElem_eq_getD0 ps (by omega) hxa_idx
                have hxb_eq : ps[(b.toNat + 1 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8]'(by omega) = ps.getD (b.toNat + 1 + i.toNat) 0#64 :=
                  getElem_eq_getD0 ps (by omega) hxb_idx
                rw [hxa_eq, hxb_eq] at hxa_lt hc
                have hcur : ps.getD (a.toNat + 1 + i.toNat) 0#64 =
                    ps.getD (b.toNat + 1 + i.toNat) 0#64 := by bv_omega
                refine ⟨rfl, by omega, fun k hk => ?_⟩
                by_cases hki : k < i.toNat
                · exact heq k hki
                · have hke : k = i.toNat := by omega
                  subst hke; exact hcur
            · tactic =>
                rw [h1] at hc
                have hieq : i.toNat = (ps.getD a.toNat 0#64).toNat := by bv_omega
                intro _
                unfold monSlice
                rw [← hla_eq_lb] at hbEnd ⊢
                apply List.ext_getElem
                · simp only [List.length_take, List.length_drop]
                  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
                · intro k hk1 hk2
                  simp only [List.length_take, List.length_drop] at hk1
                  simp only [List.getElem_take, List.getElem_drop]
                  rw [getElem_eq_getD0 ps (by omega) rfl, getElem_eq_getD0 ps (by omega) rfl]
                  exact heq k (by omega)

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

private theorem monMul_step_left {pool a b dst : BitVec 64} {ps ps' pk : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    (hplen : ps'.length = ps.length) (hpklen : pk.length = ps'.length)
    (hml : (array64 pool pk ⋆ R) ml) (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hpkeq : pk = ps'.set (((dst + 1 + k) * 8).toNat / 8)
      (ps'[((a + 1 + i) * 8).toNat / 8]'(by bv_omega)))
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) j (k + 1) ml := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
  have hwa_idx : ((a + 1 + i) * 8).toNat / 8 = a.toNat + 1 + i.toNat := by bv_omega
  have hdst_idx : ((dst + 1 + k) * 8).toNat / 8 = dst.toNat + 1 + k.toNat := by bv_omega
  have hwa_eq : ps'[((a + 1 + i) * 8).toNat / 8]'(by omega) =
      ps[a.toNat + 1 + i.toNat]'(by omega) := by
    rw [getElem_eq_getD0 ps' (by omega) hwa_idx, getElem_eq_getD0 ps (by omega) rfl]
    exact list_getD_prefix 0#64 hpref (by omega) (by omega) (by omega)
  have hpkeq' : pk = ps'.set (dst.toNat + 1 + k.toNat) (ps[a.toNat + 1 + i.toNat]'(by omega)) :=
    hpkeq.trans (by rw [hwa_eq, hdst_idx])
  refine ⟨pk, by omega, hml, ?_, by omega, hjle, by omega, ?_⟩
  · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref
  · intro α _ ctx
    rw [hk1, hi1, hpkeq', drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (by omega)]
    have hsplitA := drop_take_succ_cons ps (a.toNat + 1)
      (ps.getD a.toNat 0#64).toNat i.toNat hi_lt (by omega)
    have hden' := hden ctx
    unfold monSlice at hden' ⊢
    rw [hsplitA] at hden'
    rw [monWordsDen_merge_left, hden']

private theorem monMul_step_right {pool a b dst : BitVec 64} {ps ps' pk : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    (hplen : ps'.length = ps.length) (hpklen : pk.length = ps'.length)
    (hml : (array64 pool pk ⋆ R) ml) (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hpkeq : pk = ps'.set (((dst + 1 + k) * 8).toNat / 8)
      (ps'[((b + 1 + j) * 8).toNat / 8]'(by bv_omega)))
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R i (j + 1) (k + 1) ml := by
  have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
  have hwb_idx : ((b + 1 + j) * 8).toNat / 8 = b.toNat + 1 + j.toNat := by bv_omega
  have hdst_idx : ((dst + 1 + k) * 8).toNat / 8 = dst.toNat + 1 + k.toNat := by bv_omega
  have hwb_eq : ps'[((b + 1 + j) * 8).toNat / 8]'(by omega) =
      ps[b.toNat + 1 + j.toNat]'(by omega) := by
    rw [getElem_eq_getD0 ps' (by omega) hwb_idx, getElem_eq_getD0 ps (by omega) rfl]
    exact list_getD_prefix 0#64 hpref (by omega) (by omega) (by omega)
  have hpkeq' : pk = ps'.set (dst.toNat + 1 + k.toNat) (ps[b.toNat + 1 + j.toNat]'(by omega)) :=
    hpkeq.trans (by rw [hwb_eq, hdst_idx])
  refine ⟨pk, by omega, hml, ?_, hile, by omega, by omega, ?_⟩
  · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref
  · intro α _ ctx
    rw [hk1, hj1, hpkeq', drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (by omega)]
    have hsplitB := drop_take_succ_cons ps (b.toNat + 1)
      (ps.getD b.toNat 0#64).toNat j.toNat hj_lt (by omega)
    have hden' := hden ctx
    unfold monSlice at hden' ⊢
    rw [hsplitB] at hden'
    rw [monWordsDen_merge_right, hden']

private theorem monMul_step_both {pool a b dst : BitVec 64} {ps ps' pk : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    (hplen : ps'.length = ps.length) (hpklen : pk.length = ps'.length)
    (hml : (array64 pool pk ⋆ R) ml) (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hvar : (ps[a.toNat + 1 + i.toNat]'(by omega)) >>> 32 =
      (ps[b.toNat + 1 + j.toNat]'(by omega)) >>> 32)
    (hpfit : monWordPow (ps[a.toNat + 1 + i.toNat]'(by omega)) +
      monWordPow (ps[b.toNat + 1 + j.toNat]'(by omega)) < 2 ^ 32)
    (hpkeq : pk = ps'.set (((dst + 1 + k) * 8).toNat / 8)
      ((((ps'[((a + 1 + i) * 8).toNat / 8]'(by bv_omega)) >>> 32) <<< 32) |||
        ((ps'[((a + 1 + i) * 8).toNat / 8]'(by bv_omega) &&& 0xFFFFFFFF#64) +
         (ps'[((b + 1 + j) * 8).toNat / 8]'(by bv_omega) &&& 0xFFFFFFFF#64))))
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) (j + 1) (k + 1) ml := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
  have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
  have hwa_idx : ((a + 1 + i) * 8).toNat / 8 = a.toNat + 1 + i.toNat := by bv_omega
  have hwb_idx : ((b + 1 + j) * 8).toNat / 8 = b.toNat + 1 + j.toNat := by bv_omega
  have hdst_idx : ((dst + 1 + k) * 8).toNat / 8 = dst.toNat + 1 + k.toNat := by bv_omega
  have hwa_eq : ps'[((a + 1 + i) * 8).toNat / 8]'(by omega) =
      ps[a.toNat + 1 + i.toNat]'(by omega) := by
    rw [getElem_eq_getD0 ps' (by omega) hwa_idx, getElem_eq_getD0 ps (by omega) rfl]
    exact list_getD_prefix 0#64 hpref (by omega) (by omega) (by omega)
  have hwb_eq : ps'[((b + 1 + j) * 8).toNat / 8]'(by omega) =
      ps[b.toNat + 1 + j.toNat]'(by omega) := by
    rw [getElem_eq_getD0 ps' (by omega) hwb_idx, getElem_eq_getD0 ps (by omega) rfl]
    exact list_getD_prefix 0#64 hpref (by omega) (by omega) (by omega)
  let wa := ps[a.toNat + 1 + i.toNat]'(by omega)
  let wb := ps[b.toNat + 1 + j.toNat]'(by omega)
  have hpsEq : (wa &&& 0xFFFFFFFF#64) + (wb &&& 0xFFFFFFFF#64) =
      BitVec.ofNat 64 (monWordPow wa + monWordPow wb) := by
    unfold monWordPow; apply BitVec.eq_of_toNat_eq; bv_omega
  have hpkeq' : pk = ps'.set (dst.toNat + 1 + k.toNat)
      (packMonWord (wa >>> 32) (BitVec.ofNat 64 (monWordPow wa + monWordPow wb))) :=
    hpkeq.trans (by rw [hwa_eq, hwb_eq, hdst_idx, hpsEq])
  refine ⟨pk, by omega, hml, ?_, by omega, by omega, by omega, ?_⟩
  · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref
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

/-- `crp_mon_mul` satisfies `monMulSpec`. -/
public theorem crp_mon_mul_wp (Γ : Env) :
    ∀ xs m Q X, monMulSpec xs m Q X → Func.wp Γ crp_mon_mul_body xs m Q X := by
  rintro ⟨pool, a, b, dst, cap, ⟨⟩⟩ mem Q X
    ⟨ps, R, hm, hfit, hdstCap, hcapLen, hva, hvb, hQ⟩
  rcases hva with ⟨haDst, _, haEnd⟩
  rcases hvb with ⟨hbDst, _, hbEnd⟩
  have ha_nidx : a.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = a.toNat := nat_mul8_div8 a.toNat (by omega)
  have hb_nidx : b.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = b.toNat := nat_mul8_div8 b.toNat (by omega)
  have herr0 : ∀ ps' ml, ps'.length = ps.length → (array64 pool ps' ⋆ R) ml →
      ps'.take dst.toNat = ps.take dst.toNat → Q (0#64, ()) ml :=
    fun ps' ml hl hml hp => hQ 0#64 ps' ml hl hml hp (fun h => absurd rfl h)
  unfold Func.wp crp_mon_mul_body
  sym =>
    fsteps_nogrp
    · tactic => exact herr0 ps mem rfl hm rfl
    · tactic => exact herr0 ps mem rfl hm rfl
    · tactic => exact herr0 ps mem rfl hm rfl
    · tactic => exact herr0 ps mem rfl hm rfl
    · ftactic =>
        rename_i h_la h_lb h_maxk
        have h1 : ps[a.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) = ps.getD a.toNat 0#64 :=
          getElem_eq_getD0 ps (by omega) ha_nidx
        have h2 : ps[b.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) = ps.getD b.toNat 0#64 :=
          getElem_eq_getD0 ps (by omega) hb_nidx
        rw [h1] at h_la h_maxk hc
        rw [h2] at h_lb h_maxk hc
        have hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
            (ps.getD b.toNat 0#64).toNat ≤ cap.toNat := by bv_omega
        have hla_eq_d : ps[(a * 8#64).toNat / 8]'(by bv_omega) = ps.getD a.toNat 0#64 :=
          getElem_eq_getD0 ps (by bv_omega) (bv64_mul8_div8 a (by omega))
        have hlb_eq_d : ps[(b * 8#64).toNat / 8]'(by bv_omega) = ps.getD b.toNat 0#64 :=
          getElem_eq_getD0 ps (by bv_omega) (bv64_mul8_div8 b (by omega))
        clear h_la h_lb h_maxk hc h1 h2
        generalize hla : ps[(a * 8#64).toNat / 8]'(by bv_omega) = la at hla_eq_d ⊢
        generalize hlb : ps[(b * 8#64).toNat / 8]'(by bv_omega) = lb at hlb_eq_d ⊢
        clear hla hlb
        have hla_le : a.toNat + 1 + la.toNat ≤ dst.toNat := by rw [hla_eq_d]; exact haEnd
        have hlb_le : b.toNat + 1 + lb.toNat ≤ dst.toNat := by rw [hlb_eq_d]; exact hbEnd
        have hfitDst' : dst.toNat + 1 + la.toNat + lb.toNat ≤ ps.length := by
          rw [hla_eq_d, hlb_eq_d]; omega
        refine wp_loop_inv (ts := [i64, i64, i64])
          (fun (i, j, k, ()) ml => monMulInv pool a b dst ps R i j k ml)
          (fun (i, j, _, ()) _ =>
            (la.toNat - i.toNat) + (lb.toNat - j.toNat))
          (fun J hJ => ?_) (fun J (i, j, k, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨ps, rfl, hm, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                fun ctx => by simp [monWordsDen, Semiring.one_mul]⟩
        · rcases hi with ⟨ps', hplen, hml, hpref, hile, hjle, hkle, hden⟩
          have hile' : i.toNat ≤ la.toNat := by rw [hla_eq_d]; exact hile
          have hjle' : j.toNat ≤ lb.toNat := by rw [hlb_eq_d]; exact hjle
          sym =>
            fsteps
            · -- j >= lb: take left
              tactic => bv_omega
            · tactic =>
                rename_i _ _ pk hpkeq hpklen hmem'
                exact monMul_step_left hplen hpklen hmem' hpref haEnd (by omega) hfit
                  (by rw [← hla_eq_d]; bv_omega) hjle hkle hpkeq hden
            · -- i >= la: take right
              tactic => bv_omega
            · tactic =>
                rename_i _ _ _ pk hpkeq hpklen hmem'
                exact monMul_step_right hplen hpklen hmem' hpref hbEnd (by omega) hfit
                  hile (by rw [← hlb_eq_d]; bv_omega) hkle hpkeq hden
            · -- va < vb: take left
              tactic => bv_omega
            · tactic =>
                rename_i _ _ _ _ pk hpkeq hpklen hmem'
                exact monMul_step_left hplen hpklen hmem' hpref haEnd (by omega) hfit
                  (by rw [← hla_eq_d]; bv_omega) hjle hkle hpkeq hden
            · -- va > vb: take right
              tactic => bv_omega
            · tactic =>
                rename_i _ _ _ _ _ pk hpkeq hpklen hmem'
                exact monMul_step_right hplen hpklen hmem' hpref hbEnd (by omega) hfit
                  hile (by rw [← hlb_eq_d]; bv_omega) hkle hpkeq hden
            · -- va == vb, overflow -> return 0
              tactic => exact herr0 ps' ml hplen hml hpref
            · -- va == vb, combine
              tactic => bv_omega
            · tactic =>
                rename_i hva_nlt hva_ngt _ pk hpkeq hpklen hmem'
                have hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat := by
                  rw [← hla_eq_d]; bv_omega
                have hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat := by
                  rw [← hlb_eq_d]; bv_omega
                have hwa_nidx : (a.toNat + 1 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8 = a.toNat + 1 + i.toNat := by omega
                have hwb_nidx : (b.toNat + 1 + j.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8 = b.toNat + 1 + j.toNat := by omega
                have hwa_neq : ps'[(a.toNat + 1 + i.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8]'(by omega) = ps[a.toNat + 1 + i.toNat]'(by omega) := by
                  rw [getElem_eq_getD0 ps' (by omega) hwa_nidx, getElem_eq_getD0 ps (by omega) rfl]
                  exact list_getD_prefix 0#64 hpref (by omega) (by omega) (by omega)
                have hwb_neq : ps'[(b.toNat + 1 + j.toNat) % 2 ^ 64 * (8 % 2 ^ 64) %
                    2 ^ 64 / 8]'(by omega) = ps[b.toNat + 1 + j.toNat]'(by omega) := by
                  rw [getElem_eq_getD0 ps' (by omega) hwb_nidx, getElem_eq_getD0 ps (by omega) rfl]
                  exact list_getD_prefix 0#64 hpref (by omega) (by omega) (by omega)
                simp only [hwa_neq, hwb_neq] at hva_nlt hva_ngt hc
                have hvar : (ps[a.toNat + 1 + i.toNat]'(by omega)) >>> 32 =
                    (ps[b.toNat + 1 + j.toNat]'(by omega)) >>> 32 :=
                  BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.not_lt.mp hva_ngt)
                    (Nat.not_lt.mp hva_nlt))
                have hpfit : monWordPow (ps[a.toNat + 1 + i.toNat]'(by omega)) +
                    monWordPow (ps[b.toNat + 1 + j.toNat]'(by omega)) < 2 ^ 32 := by
                  unfold monWordPow
                  have hpa : (ps[a.toNat + 1 + i.toNat]'(by omega) &&& 0xFFFFFFFF#64).toNat <
                      2 ^ 32 := by
                    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                  have hpb : (ps[b.toNat + 1 + j.toNat]'(by omega) &&& 0xFFFFFFFF#64).toNat <
                      2 ^ 32 := by
                    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                  have h42 : (4294967296#64 : BitVec 64).toNat = 2 ^ 32 := rfl
                  change ¬ (4294967296#64 : BitVec 64).toNat ≤
                    ((ps[a.toNat + 1 + i.toNat]'(by omega) &&& 0xFFFFFFFF#64).toNat +
                     (ps[b.toNat + 1 + j.toNat]'(by omega) &&& 0xFFFFFFFF#64).toNat) % 2 ^ 64 at hc
                  rw [h42] at hc; omega
                exact monMul_step_both hplen hpklen hmem' hpref haEnd hbEnd (by omega) hfit
                  hi_lt hj_lt hkle hvar hpfit hpkeq hden
            · -- Exit loop: store pool[dst] = k; return dst + 1 + k
              tactic =>
                rename_i _ pk hpkeq hpklen hmem'
                have hi_eq : i.toNat = (ps.getD a.toNat 0#64).toNat := by
                  rw [← hla_eq_d]; bv_omega
                have hj_eq : j.toNat = (ps.getD b.toNat 0#64).toNat := by
                  rw [← hlb_eq_d]; bv_omega
                have hdst0 : (dst * 8#64).toNat / 8 = dst.toNat := bv64_mul8_div8 dst (by omega)
                have hpkeq' : pk = ps'.set dst.toNat k := hpkeq.trans (by rw [hdst0])
                have hr_toNat : (dst + 1 + k).toNat = dst.toNat + 1 + k.toNat := by bv_omega
                refine hQ (dst + 1 + k) pk _ (by omega)
                  hmem' (by rw [hpkeq', take_set_ge _ _ _ _ (Nat.le_refl _)]; exact hpref)
                  (fun _ => ?_)
                have hpkDst : pk.getD dst.toNat 0#64 = k := by
                  rw [hpkeq', List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hplen]; omega),
                    Option.getD_some, List.getElem_set_self (by simp [hplen]; omega)]
                refine ⟨by omega, by omega,
                  ⟨by omega, by omega, by rw [hpkDst]; omega⟩, fun ctx => ?_⟩
                have hms : monSlice pk dst.toNat = (ps'.drop (dst.toNat + 1)).take k.toNat := by
                  unfold monSlice
                  rw [hpkDst, hpkeq',
                    drop_take_set_lt ps' (dst.toNat + 1) k.toNat dst.toNat k (by omega)]
                rw [hms]
                have hden' := hden ctx
                have hdropA : (monSlice ps a.toNat).drop i.toNat = [] := by
                  apply List.drop_eq_nil_of_le
                  unfold monSlice; rw [hi_eq]; simp [List.length_take, List.length_drop]
                  exact Nat.min_le_left _ _
                have hdropB : (monSlice ps b.toNat).drop j.toNat = [] := by
                  apply List.drop_eq_nil_of_le
                  unfold monSlice; rw [hj_eq]; simp [List.length_take, List.length_drop]
                  exact Nat.min_le_left _ _
                rw [hdropA, hdropB] at hden'
                simpa [monWordsDen, Semiring.mul_one] using hden'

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

/-- `crp_merge_pass` satisfies `mergePassSpec`. -/
public theorem crp_merge_pass_wp (Γ : Env) (hMin : Γ.Has "crp_min" minSpec)
    (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ crp_merge_pass_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, w, ⟨⟩⟩ mem Q X
    ⟨ps, tms, ixs, ix2s, top, R, hm, hpf, htf, hif, hi2f, hnt, hni, hni2, hwpos, hwlt,
      hixBnd, hmonV, hQ⟩
  unfold Func.wp crp_merge_pass_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (lo, ()) ml =>
          ∃ ix2s_lo : List (BitVec 64),
            ix2s_lo.length = ix2s.length ∧
            (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s_lo ⋆ R) ml ∧
            lo.toNat ≤ n.toNat ∧
            (ix2s_lo.take lo.toNat).Perm (ixs.take lo.toNat))
        (fun (lo, ()) _ => n.toNat - lo.toNat)
        (fun J hJ => ?_) (fun J (lo, ()) ml hi_inv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ix2s, rfl, hm, Nat.zero_le _, by simp⟩
      · rcases hi_inv with ⟨ix2s_lo, hlen_lo, hml_lo, hlo_le, hperm_lo⟩
        sym =>
          fsteps
          · -- lo < n: call crp_min twice, then single inner merge loop
            fcall hMin
            fsteps
            fcall hMin
            ftactic =>
              have hn59 : n.toNat < 2 ^ 59 := by omega
              have hlo_n : lo.toNat < n.toNat := by bv_omega
              have hlo59 : lo.toNat < 2 ^ 59 := by omega
              have hlow : (lo + w).toNat = lo.toNat + w.toNat := by bv_omega
              have hlow2 : (lo + w + w).toNat = lo.toNat + w.toNat + w.toNat := by bv_omega
              let midBv := if (lo + w).toNat < n.toNat then lo + w else n
              let hiBv := if (lo + w + w).toNat < n.toNat then lo + w + w else n
              have hmid_mod : (if (lo.toNat + w.toNat) % 2 ^ 64 < n.toNat then lo + w else n) =
                  midBv := by
                dsimp only [midBv]; rw [← BitVec.toNat_add]
              have hhi_mod : (if (lo.toNat + w.toNat + w.toNat) % 2 ^ 64 < n.toNat then
                  lo + w + w else n) = hiBv := by
                dsimp only [hiBv]
                have h : (lo.toNat + w.toNat + w.toNat) % 2 ^ 64 = (lo + w + w).toNat := by
                  rw [hlow2, Nat.mod_eq_of_lt (by omega)]
                rw [h]
              have hmid_lo : lo.toNat ≤ midBv.toNat := by
                dsimp only [midBv]; split <;> omega
              have hmid_hi : midBv.toNat ≤ hiBv.toNat := by
                dsimp only [midBv, hiBv]; split <;> split <;> omega
              have hhi_n : hiBv.toNat ≤ n.toNat := by
                dsimp only [hiBv]; split <;> omega
              have hlo_lt_hi : lo.toNat < hiBv.toNat := by
                dsimp only [hiBv]; split <;> omega
              refine wp_loop_inv (ts := [i64, i64, i64])
                (fun (p, q, o, ()) ml1 =>
                  mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo midBv hiBv p q o ml1)
                (fun (_, _, o, ()) _ => hiBv.toNat - o.toNat)
                (fun J1 hJ1 => ?_) (fun J1 (p, q, o, ()) ml1 h1 ih1 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    refine ⟨ix2s_lo, rfl, hml_lo, rfl, Nat.le_refl _, hmid_lo, Nat.le_refl _,
                      hmid_hi, by rw [Nat.sub_self, Nat.sub_self, Nat.add_zero], ?_⟩
                    simp only [Nat.sub_self, List.take_zero, List.nil_append]
                    rw [drop_take_split ixs lo.toNat midBv.toNat hiBv.toNat hmid_lo hmid_hi
                      (by omega)]
              · rcases h1 with ⟨ix2s1, hlen1, hml1, hpref1, hlo_p, hp_mid, hmid_q, hq_hi,
                  ho_eq, hperm1⟩
                sym =>
                  fsteps
                  · -- q >= hi: take p
                    tactic =>
                      rename_i ho_lt _ _ _ _ _
                      rw [hhi_mod] at ho_lt; bv_omega
                  · tactic =>
                      rename_i ho_lt _ pk hpkeq hpklen hmem'
                      rw [hhi_mod] at ho_lt hc
                      have hp_lt : p.toNat < midBv.toNat := by omega
                      have hp_idx : (p * 8#64).toNat / 8 = p.toNat := bv64_mul8_div8 p (by omega)
                      have ho_idx : (o * 8#64).toNat / 8 = o.toNat := bv64_mul8_div8 o (by omega)
                      have hp_get : ixs[(p * 8#64).toNat / 8]'(by omega) =
                          ixs[p.toNat]'(by omega) := by congr 1
                      have hpkeq' : pk = ix2s1.set o.toNat (ixs[p.toNat]'(by omega)) := by
                        rw [hpkeq]; congr 1
                      have hp1 : (p + 1).toNat = p.toNat + 1 := by bv_omega
                      have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
                      refine ⟨pk, by omega, by framecalc, ?_,
                        by omega, by omega, hmid_q, hq_hi, by omega, ?_⟩
                      · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref1
                      · rw [ho1, hp1, hpkeq',
                          drop_take_set_succ' ix2s1 lo.toNat o.toNat _ (by omega) (by omega)]
                        have hcons := drop_take_cons_left ixs p.toNat midBv.toNat hp_lt (by omega)
                        rw [hcons] at hperm1
                        simpa [List.append_assoc] using hperm1
                  · -- p >= mid: take q
                    tactic =>
                      rename_i ho_lt _ _ _ _ _ _
                      rw [hhi_mod] at ho_lt; bv_omega
                  · tactic =>
                      rename_i ho_lt hq_lt _ pk hpkeq hpklen hmem'
                      rw [hhi_mod] at ho_lt hq_lt
                      rw [hmid_mod] at hc
                      have hq_lt' : q.toNat < hiBv.toNat := by omega
                      have hp_eq : p.toNat = midBv.toNat := by omega
                      have hq_idx : (q * 8#64).toNat / 8 = q.toNat := bv64_mul8_div8 q (by omega)
                      have ho_idx : (o * 8#64).toNat / 8 = o.toNat := bv64_mul8_div8 o (by omega)
                      have hq_get : ixs[(q * 8#64).toNat / 8]'(by omega) =
                          ixs[q.toNat]'(by omega) := by congr 1
                      have hpkeq' : pk = ix2s1.set o.toNat (ixs[q.toNat]'(by omega)) := by
                        rw [hpkeq]; congr 1
                      have hq1 : (q + 1).toNat = q.toNat + 1 := by bv_omega
                      have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
                      refine ⟨pk, by omega, by framecalc, ?_,
                        hlo_p, hp_mid, by omega, by omega, by omega, ?_⟩
                      · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref1
                      · rw [ho1, hq1, hpkeq',
                          drop_take_set_succ' ix2s1 lo.toNat o.toNat _ (by omega) (by omega)]
                        have hcons := drop_take_cons_left ixs q.toNat hiBv.toNat hq_lt' (by omega)
                        rw [hcons, hp_eq, Nat.sub_self, List.take_zero, List.append_nil] at hperm1
                        rw [hp_eq, Nat.sub_self, List.take_zero, List.append_nil]
                        simpa [List.append_assoc] using hperm1
                  · -- Both p < mid and q < hi: bounds for tmon[ip], tmon[iq], then fcall hCmp
                    ftactic =>
                      rename_i ho_lt hq_lt
                      rw [hhi_mod] at ho_lt hq_lt
                      rw [hmid_mod] at hc
                      have hq_lt' : q.toNat < hiBv.toNat := by omega
                      have hp_lt' : p.toNat < midBv.toNat := by omega
                      have hp_idx : (p * 8#64).toNat / 8 = p.toNat := bv64_mul8_div8 p (by omega)
                      have hq_idx : (q * 8#64).toNat / 8 = q.toNat := bv64_mul8_div8 q (by omega)
                      have hip_bnd : (ixs[(p * 8#64).toNat / 8]'(by omega)).toNat < n.toNat := by
                        rw [getElem_eq_getD0 ixs (by omega) hp_idx]; exact hixBnd p.toNat (by omega)
                      have hiq_bnd : (ixs[(q * 8#64).toNat / 8]'(by omega)).toNat < n.toNat := by
                        rw [getElem_eq_getD0 ixs (by omega) hq_idx]; exact hixBnd q.toNat (by omega)
                    fsteps
                    ftactic =>
                      have ht_ip : MonValid ps top
                          (tms[(ixs[(p * 8#64).toNat / 8]'(by omega) *
                              8#64).toNat / 8]'(by bv_omega)).toNat := by
                        rw [getElem_eq_getD0 tms (by bv_omega) (bv64_mul8_div8 _ (by omega))]
                        exact hmonV _ hip_bnd
                      have ht_iq : MonValid ps top
                          (tms[(ixs[(q * 8#64).toNat / 8]'(by omega) *
                              8#64).toNat / 8]'(by bv_omega)).toNat := by
                        rw [getElem_eq_getD0 tms (by bv_omega) (bv64_mul8_div8 _ (by omega))]
                        exact hmonV _ hiq_bnd
                    fcall hCmp
                    fsteps
                    · -- cmp <= 0: take ip
                      tactic => bv_omega
                    · tactic =>
                        rename_i _ pk hpkeq hpklen hmem'
                        have ho_idx : (o * 8#64).toNat / 8 = o.toNat := bv64_mul8_div8 o (by omega)
                        have hp_get : ixs[(p * 8#64).toNat / 8]'(by omega) =
                            ixs[p.toNat]'(by omega) := by congr 1
                        have hpkeq' : pk = ix2s1.set o.toNat (ixs[p.toNat]'(by omega)) := by
                          rw [hpkeq]; congr 1
                        have hp1 : (p + 1).toNat = p.toNat + 1 := by bv_omega
                        have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
                        refine ⟨pk, by omega, by framecalc, ?_,
                          by omega, by omega, hmid_q, hq_hi, by omega, ?_⟩
                        · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref1
                        · rw [ho1, hp1, hpkeq',
                            drop_take_set_succ' ix2s1 lo.toNat o.toNat _ (by omega) (by omega)]
                          have hcons := drop_take_cons_left ixs p.toNat midBv.toNat hp_lt'
                              (by omega)
                          rw [hcons] at hperm1
                          simpa [List.append_assoc] using hperm1
                    · -- cmp > 0: take iq
                      tactic => bv_omega
                    · tactic =>
                        rename_i _ pk hpkeq hpklen hmem'
                        have ho_idx : (o * 8#64).toNat / 8 = o.toNat := bv64_mul8_div8 o (by omega)
                        have hq_get : ixs[(q * 8#64).toNat / 8]'(by omega) =
                            ixs[q.toNat]'(by omega) := by congr 1
                        have hpkeq' : pk = ix2s1.set o.toNat (ixs[q.toNat]'(by omega)) := by
                          rw [hpkeq]; congr 1
                        have hq1 : (q + 1).toNat = q.toNat + 1 := by bv_omega
                        have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
                        refine ⟨pk, by omega, by framecalc, ?_,
                          hlo_p, hp_mid, by omega, by omega, by omega, ?_⟩
                        · rw [hpkeq', take_set_ge _ _ _ _ (by omega)]; exact hpref1
                        · rw [ho1, hq1, hpkeq',
                            drop_take_set_succ' ix2s1 lo.toNat o.toNat _ (by omega) (by omega)]
                          have hcons := drop_take_cons_left ixs q.toNat hiBv.toNat hq_lt' (by omega)
                          rw [hcons] at hperm1
                          have hmidPerm :
                              (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat) ++
                                  [ixs[q.toNat]'(by omega)]) ++
                                (ixs.drop p.toNat).take (midBv.toNat - p.toNat) ++
                                (ixs.drop (q.toNat + 1)).take (hiBv.toNat - (q.toNat + 1))).Perm
                              (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat) ++
                                (ixs.drop p.toNat).take (midBv.toNat - p.toNat)) ++
                                (ixs[q.toNat]'(by omega) ::
                                  (ixs.drop (q.toNat + 1)).take (hiBv.toNat - (q.toNat + 1)))) := by
                            simp only [List.append_assoc, List.singleton_append]
                            apply List.Perm.append_left
                            exact List.perm_middle.symm
                          exact hmidPerm.trans hperm1
                  · -- Exit inner loop (o == hi): measure decrease for outer loop lo := hi
                    tactic => change n.toNat - hiBv.toNat < n.toNat - lo.toNat; omega
                  · -- Exit inner loop (o == hi): outer loop invariant at lo := hi
                    tactic =>
                      rw [hhi_mod] at hc
                      have ho_hi : o.toNat = hiBv.toNat := by omega
                      have hp_eq : p.toNat = midBv.toNat := by omega
                      have hq_eq : q.toNat = hiBv.toNat := by omega
                      rw [hp_eq, hq_eq, ho_hi] at hperm1
                      simp only [Nat.sub_self, List.take_zero, List.append_nil] at hperm1
                      refine ⟨ix2s1, by omega, hml1, hhi_n, ?_⟩
                      have hsplit1 : ix2s1.take hiBv.toNat =
                          ix2s1.take lo.toNat ++
                          (ix2s1.drop lo.toNat).take (hiBv.toNat - lo.toNat) := by
                        simpa using (drop_take_split ix2s1 0 lo.toNat hiBv.toNat
                          (Nat.zero_le _) (by omega) (by omega)).symm
                      have hsplit2 : ixs.take hiBv.toNat =
                          ixs.take lo.toNat ++
                          (ixs.drop lo.toNat).take (hiBv.toNat - lo.toNat) := by
                        simpa using (drop_take_split ixs 0 lo.toNat hiBv.toNat
                          (Nat.zero_le _) (by omega) (by omega)).symm
                      rw [hsplit1, hsplit2, hpref1]
                      exact hperm_lo.append hperm1
          · -- Exit outer loop (lo == n)
            tactic =>
              rename_i hlo_ge
              have hlo_eq : lo.toNat = n.toNat := by bv_omega
              rw [hlo_eq] at hperm_lo
              exact hQ ix2s_lo ml hlen_lo hml_lo hperm_lo

private theorem range_map_succ (k : Nat) :
    (List.range (k + 1)).map (BitVec.ofNat 64) =
      (List.range k).map (BitVec.ofNat 64) ++ [BitVec.ofNat 64 k] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private theorem perm_range_getD_lt {ixs : List (BitVec 64)} {n : Nat}
    (hn : n ≤ ixs.length) (hfit : n < 2 ^ 64)
    (hp : (ixs.take n).Perm ((List.range n).map (BitVec.ofNat 64)))
    (k : Nat) (hk : k < n) : (ixs.getD k 0#64).toNat < n := by
  have hmem : ixs[k]'(by omega) ∈ ixs.take n := by
    have h1 : (ixs.take n)[k]'(by simp [List.length_take]; omega) = ixs[k]'(by omega) := by simp
    rw [← h1]
    exact List.getElem_mem _
  have hmemR := hp.subset hmem
  rw [List.mem_map] at hmemR
  rcases hmemR with ⟨r, hr, hrEq⟩
  rw [List.mem_range] at hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hrEq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hr

/-- `crp_sort_ix` satisfies `sortIxSpec`. -/
public theorem crp_sort_ix_wp (Γ : Env) (hPass : Γ.Has "crp_merge_pass" mergePassSpec) :
    ∀ xs m Q X, sortIxSpec xs m Q X → Func.wp Γ crp_sort_ix_body xs m Q X := by
  rintro ⟨pool, tmon, ix, ix2, n, ⟨⟩⟩ mem Q X
    ⟨ps, tms, ixs, ix2s, top, R, hm, hpf, htf, hif, hi2f, hnt, hni, hni2, hmonV, hQ⟩
  unfold Func.wp crp_sort_ix_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ∃ ixs1 : List (BitVec 64),
            ixs1.length = ixs.length ∧
            (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs1 ⋆ array64 ix2 ix2s ⋆ R) ml ∧
            i.toNat ≤ n.toNat ∧
            ixs1.take i.toNat = (List.range i.toNat).map (BitVec.ofNat 64))
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ixs, rfl, hm, Nat.zero_le _, by simp⟩
      · rcases hi with ⟨ixs1, hlen1, hml1, hile, htake1⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hilt _ pk hpkeq _ hmem'
              have hi_lt : i.toNat < n.toNat := by bv_omega
              have hi_idx : (i * 8#64).toNat / 8 = i.toNat := bv64_mul8_div8 i (by omega)
              rw [hi_idx] at hpkeq
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              refine ⟨pk, by rw [hpkeq]; simp [hlen1], by framecalc, by omega, ?_⟩
              rw [hi1, hpkeq, take_set_succ ixs1 i.toNat i (by omega), htake1, range_map_succ]
              simp [BitVec.ofNat_toNat]
          · ftactic =>
              rename_i hige
              have hieq : i.toNat = n.toNat := by bv_omega
              rw [hieq] at htake1
              refine wp_loop_inv (ts := [i64])
                (fun (w, ()) ml2 =>
                  ∃ (ixs2 ix2s2 : List (BitVec 64)),
                    ixs2.length = ixs.length ∧ ix2s2.length = ix2s.length ∧
                    (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs2 ⋆ array64 ix2 ix2s2 ⋆ R)
                      ml2 ∧
                    0 < w.toNat ∧ w.toNat < 2 ^ 60 ∧
                    (ixs2.take n.toNat).Perm ((List.range n.toNat).map (BitVec.ofNat 64)))
                (fun (w, ()) _ => 2 ^ 60 - w.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (w, ()) ml2 hw ih2 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    exact ⟨ixs1, ix2s, hlen1, rfl, hml1, by decide, by decide, by rw [htake1]⟩
              · rcases hw with ⟨ixs2, ix2s2, hlen2, hlen2b, hml2, hwpos, hwlt, hperm2⟩
                sym =>
                  fsteps
                  · ftactic =>
                      rename_i hw_lt
                      have hw_n : w.toNat < n.toNat := by bv_omega
                      have hixBnd := perm_range_getD_lt (by omega) (by omega) hperm2
                    fcall hPass
                    rename_i ix2s3 mem3 hlen3 hperm3
                    ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (j, ()) mlc =>
                          ∃ ixs3 : List (BitVec 64),
                            ixs3.length = ixs.length ∧
                            (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs3 ⋆
                              array64 ix2 ix2s3 ⋆ R) mlc ∧
                            j.toNat ≤ n.toNat ∧
                            ixs3.take j.toNat = ix2s3.take j.toNat)
                        (fun (j, ()) _ => n.toNat - j.toNat)
                        (fun Jc hJc => ?_) (fun Jc (j, ()) mlc hj ihc => ?_)
                      · sym =>
                          fsteps
                          tactic => exact ⟨ixs2, hlen2, by framecalc, Nat.zero_le _, by simp⟩
                      · rcases hj with ⟨ixs3, hlen3a, hmlc, hjle, htakec⟩
                        sym =>
                          fsteps
                          · tactic => bv_omega
                          · tactic =>
                              rename_i hjlt _ pk hpkeq _ hmem'
                              have hj_lt : j.toNat < n.toNat := by bv_omega
                              have hj_idx : (j * 8#64).toNat / 8 = j.toNat :=
                                bv64_mul8_div8 j (by omega)
                              have hget2 : ix2s3[(j * 8#64).toNat / 8]'(by omega) =
                                  ix2s3[j.toNat]'(by omega) := by congr 1
                              have hpkeq' : pk = ixs3.set j.toNat (ix2s3[j.toNat]'(by omega)) := by
                                rw [hpkeq, hget2, hj_idx]
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                              refine ⟨pk, by rw [hpkeq']; simp [hlen3a], by framecalc, by omega, ?_⟩
                              rw [hj1, hpkeq', take_set_succ ixs3 j.toNat _ (by omega), htakec]
                              exact (List.take_succ_eq_append_getElem (by omega)).symm
                          · tactic => bv_omega
                          · tactic =>
                              rename_i hjge
                              have hjeq : j.toNat = n.toNat := by bv_omega
                              rw [hjeq] at htakec
                              exact ⟨ixs3, ix2s3, hlen3a, hlen3.trans hlen2b, hmlc,
                                by bv_omega, by bv_omega,
                                by rw [htakec]; exact hperm3.trans hperm2⟩
                  · tactic => exact hQ ixs2 ix2s2 ml2 hlen2 hlen2b hml2 hperm2

end LeanQbe.T.Examples.GrindCheckers.CommRing
