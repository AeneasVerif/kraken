/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## Shared List & Array Index Lemmas -/

private theorem getElem_eq_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 :=
  Common.getElem_eq_getD l 0#64 hi hij

private theorem bv64_add1_add_mul8_div8 (a i : BitVec 64) (h : a.toNat + 1 + i.toNat < 2 ^ 60) :
    ((a + 1#64 + i) * 8#64).toNat / 8 = a.toNat + 1 + i.toNat := by
  simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using
    bv64_add3_mul8_div8 a 1#64 i (by simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using h)

private theorem bv64_add1_add_toNat (a i : BitVec 64) (h : a.toNat + 1 + i.toNat < 2 ^ 64) :
    (a + 1#64 + i).toNat = a.toNat + 1 + i.toNat := by
  simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using
    bv64_add3_toNat a 1#64 i (by simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using h)

/-! ## 1. `crp_min_wp` -/

/-- `crp_min` satisfies `minSpec`. -/
public theorem crp_min_wp (Γ : Env) :
    ∀ xs m Q X, minSpec xs m Q X → Func.wp Γ crp_min_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [minSpec] at hQ
  unfold Func.wp crp_min_body
  sym =>
    fsteps
    · tactic => simp only [hc, ↓reduceIte] at hQ; exact hQ
    · tactic => simp only [hc, ↓reduceIte] at hQ; exact hQ

/-! ## 2. `crp_mon_cmp_wp` -/

/-- `crp_mon_cmp` satisfies `monCmpSpec`. -/
public theorem crp_mon_cmp_wp (Γ : Env) :
    ∀ xs m Q X, monCmpSpec xs m Q X → Func.wp Γ crp_mon_cmp_body xs m Q X := by
  rintro ⟨(pool : BitVec 64), (a : BitVec 64), (b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, top, R, hm, hfit, hva, hvb, hQ⟩
  rcases hva with ⟨haTop, htopLen, haEnd⟩
  rcases hvb with ⟨hbTop, _, hbEnd⟩
  unfold Func.wp crp_mon_cmp_body
  sym =>
    fsteps_nogrp
    · tactic => intro h; exact absurd h (by decide)
    · tactic => intro h; exact absurd h (by decide)
    · ftactic =>
        rename_i hlt_f
        have h1 : ps[a.toNat]'(by wnf_omega) = ps.getD a.toNat 0#64 :=
          getElem_eq_getD0 ps (by wnf_omega) rfl
        have h2 : ps[b.toNat]'(by wnf_omega) = ps.getD b.toNat 0#64 :=
          getElem_eq_getD0 ps (by wnf_omega) rfl
        rw [h1, h2] at hlt_f hc
        have hla_eq_lb : ps.getD a.toNat 0#64 = ps.getD b.toNat 0#64 :=
          bv64_eq_of_not_lt_not_gt hlt_f hc
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ml = mem ∧ i.toNat ≤ (ps.getD a.toNat 0#64).toNat ∧
            ∀ k < i.toNat, ps.getD (a.toNat + 1 + k) 0#64 = ps.getD (b.toNat + 1 + k) 0#64)
          (fun (i, ()) _ => (ps.getD a.toNat 0#64).toNat - i.toNat)
          (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
        · rcases hi with ⟨rfl, hile, heq⟩
          have haEnd' : a.toNat + 1 + (ps[a.toNat]'(by wnf_omega)).toNat ≤ ps.length := by
            rw [h1]; wnf_omega
          have hbEnd' : b.toNat + 1 + (ps[b.toNat]'(by wnf_omega)).toNat ≤ ps.length := by
            rw [h2]; wnf_omega
          sym =>
            fsteps
            · tactic => intro h; exact absurd h (by decide)
            · tactic => intro h; exact absurd h (by decide)
            · tactic =>
                rename_i hlt_i _
                rw [h1] at hlt_i
                exact bv64_dec_measure (bv64_lt_of_lt hlt_i)
            · tactic =>
                rename_i hlt_i hxa_lt
                rw [h1] at hlt_i
                have hilta : i.toNat < (ps.getD a.toNat 0#64).toNat := bv64_lt_of_lt hlt_i
                have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by wnf_omega)
                have hxa_eq : ps[a.toNat + i.toNat + 1]'(by wnf_omega) =
                    ps.getD (a.toNat + 1 + i.toNat) 0#64 :=
                  getElem_eq_getD0 ps (by wnf_omega) (by wnf_omega)
                have hxb_eq : ps[b.toNat + i.toNat + 1]'(by wnf_omega) =
                    ps.getD (b.toNat + 1 + i.toNat) 0#64 :=
                  getElem_eq_getD0 ps (by wnf_omega) (by wnf_omega)
                rw [hxa_eq, hxb_eq] at hxa_lt hc
                have hcur : ps.getD (a.toNat + 1 + i.toNat) 0#64 =
                    ps.getD (b.toNat + 1 + i.toNat) 0#64 :=
                  bv64_eq_of_not_lt_not_gt hxa_lt hc
                refine ⟨rfl, by wnf_omega, fun k hk => ?_⟩
                by_cases hki : k < i.toNat
                · exact heq k hki
                · have hke : k = i.toNat := by wnf_omega
                  subst hke; exact hcur
            · tactic =>
                rw [h1] at hc
                have hieq : i.toNat = (ps.getD a.toNat 0#64).toNat :=
                  bv64_eq_toNat_of_not_lt hile hc
                intro _
                unfold monSlice
                rw [← hla_eq_lb] at hbEnd ⊢
                apply List.ext_getElem
                · simp only [List.length_take, List.length_drop]
                  rw [Nat.min_eq_left (by wnf_omega), Nat.min_eq_left (by wnf_omega)]
                · intro k hk1 hk2
                  simp only [List.length_take, List.length_drop] at hk1
                  simp only [List.getElem_take, List.getElem_drop]
                  rw [getElem_eq_getD0 ps (by wnf_omega) rfl,
                    getElem_eq_getD0 ps (by wnf_omega) rfl]
                  exact heq k (by wnf_omega)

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

private theorem monMul_lt_of_j_ge {i j la lb : Nat}
    (hi : i ≤ la) (hj : j ≤ lb) (hge : lb ≤ j) (hsum : la + lb < 2 ^ 64)
    (hij : (i + j) % 2 ^ 64 < (la + lb) % 2 ^ 64) : i < la := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hsum] at hij
  omega

private theorem monMul_step_left {pool a b dst : BitVec 64} {ps ps' pk : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {hva : a.toNat + i.toNat + 1 < ps'.length}
    (hplen : ps'.length = ps.length) (hpklen : pk.length = ps'.length)
    (hml : (array64 pool pk ⋆ R) ml) (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (haEnd : a.toNat + 1 + (ps.getD a.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hi_lt : i.toNat < (ps.getD a.toNat 0#64).toNat)
    (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hpkeq : pk = ps'.set (dst.toNat + k.toNat + 1) (ps'[a.toNat + i.toNat + 1]'hva))
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) j (k + 1) ml := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
  have hia : a.toNat + i.toNat + 1 = a.toNat + 1 + i.toNat := Nat.add_right_comm _ _ _
  have hidst : dst.toNat + k.toNat + 1 = dst.toNat + 1 + k.toNat := Nat.add_right_comm _ _ _
  have hwa_eq : ps'[a.toNat + i.toNat + 1]'hva = ps[a.toNat + 1 + i.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref hia (by omega) hva (by omega)
  have hpkeq' : pk = ps'.set (dst.toNat + 1 + k.toNat) (ps[a.toNat + 1 + i.toNat]'(by omega)) :=
    hpkeq.trans (by rw [hwa_eq, hidst])
  refine ⟨pk, hpklen.trans hplen, hml, ?_, by omega, hjle, by omega, ?_⟩
  · rw [hpkeq', take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
    exact hpref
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
    {hvb : b.toNat + j.toNat + 1 < ps'.length}
    (hplen : ps'.length = ps.length) (hpklen : pk.length = ps'.length)
    (hml : (array64 pool pk ⋆ R) ml) (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hbEnd : b.toNat + 1 + (ps.getD b.toNat 0#64).toNat ≤ dst.toNat)
    (hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ ps.length)
    (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat)
    (hj_lt : j.toNat < (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hpkeq : pk = ps'.set (dst.toNat + k.toNat + 1) (ps'[b.toNat + j.toNat + 1]'hvb))
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R i (j + 1) (k + 1) ml := by
  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
  have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
  have hib : b.toNat + j.toNat + 1 = b.toNat + 1 + j.toNat := Nat.add_right_comm _ _ _
  have hidst : dst.toNat + k.toNat + 1 = dst.toNat + 1 + k.toNat := Nat.add_right_comm _ _ _
  have hwb_eq : ps'[b.toNat + j.toNat + 1]'hvb = ps[b.toNat + 1 + j.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref hib (by omega) hvb (by omega)
  have hpkeq' : pk = ps'.set (dst.toNat + 1 + k.toNat) (ps[b.toNat + 1 + j.toNat]'(by omega)) :=
    hpkeq.trans (by rw [hwb_eq, hidst])
  refine ⟨pk, hpklen.trans hplen, hml, ?_, hile, by omega, by omega, ?_⟩
  · rw [hpkeq', take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
    exact hpref
  · intro α _ ctx
    rw [hk1, hj1, hpkeq', drop_take_set_succ ps' (dst.toNat + 1) k.toNat _ (by omega)]
    have hsplitB := drop_take_succ_cons ps (b.toNat + 1)
      (ps.getD b.toNat 0#64).toNat j.toNat hj_lt (by omega)
    have hden' := hden ctx
    unfold monSlice at hden' ⊢
    rw [hsplitB] at hden'
    rw [monWordsDen_merge_right, hden']

private theorem monMul_step_both_cmp {pool a b dst : BitVec 64} {ps ps' pk : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {hva1 hva2 : a.toNat + i.toNat + 1 < ps'.length} {hvb : b.toNat + j.toNat + 1 < ps'.length}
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
    (hva_nlt : ¬(ps'[a.toNat + i.toNat + 1]'hva1 >>> 32).toNat <
      (ps'[b.toNat + j.toNat + 1]'hvb >>> 32).toNat)
    (hva_ngt : ¬(ps'[b.toNat + j.toNat + 1]'hvb >>> 32).toNat <
      (ps'[a.toNat + i.toNat + 1]'hva1 >>> 32).toNat)
    (hc : ¬(4294967296#64 : BitVec 64).toNat ≤
      ((ps'[a.toNat + i.toNat + 1]'hva1 &&& (4294967295#64 : BitVec 64)).toNat +
        (ps'[b.toNat + j.toNat + 1]'hvb &&& (4294967295#64 : BitVec 64)).toNat) % 2 ^ 64)
    (hpkeq : pk = ps'.set (dst.toNat + k.toNat + 1)
      ((((ps'[a.toNat + i.toNat + 1]'hva1) >>> 32) <<< 32) |||
        ((ps'[a.toNat + i.toNat + 1]'hva2 &&& 0xFFFFFFFF#64) +
         (ps'[b.toNat + j.toNat + 1]'hvb &&& 0xFFFFFFFF#64))))
    (hden : MonMulDenEq ps ps' a.toNat b.toNat dst.toNat i.toNat j.toNat k.toNat) :
    monMulInv pool a b dst ps R (i + 1) (j + 1) (k + 1) ml := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
  have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat k (by omega)
  have hia : a.toNat + i.toNat + 1 = a.toNat + 1 + i.toNat := Nat.add_right_comm _ _ _
  have hib : b.toNat + j.toNat + 1 = b.toNat + 1 + j.toNat := Nat.add_right_comm _ _ _
  have hidst : dst.toNat + k.toNat + 1 = dst.toNat + 1 + k.toNat := Nat.add_right_comm _ _ _
  have hwa_eq : ps'[a.toNat + i.toNat + 1]'hva1 = ps[a.toNat + 1 + i.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref hia (by omega) hva1 (by omega)
  have hwb_eq : ps'[b.toNat + j.toNat + 1]'hvb = ps[b.toNat + 1 + j.toNat]'(by omega) :=
    getElem_of_take_eq_getElem hpref hib (by omega) hvb (by omega)
  rw [hwa_eq, hwb_eq] at hva_nlt hva_ngt hc
  have hvar : (ps[a.toNat + 1 + i.toNat]'(by omega)) >>> 32 =
      (ps[b.toNat + 1 + j.toNat]'(by omega)) >>> 32 :=
    BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.not_lt.mp hva_ngt) (Nat.not_lt.mp hva_nlt))
  have hpfit : monWordPow (ps[a.toNat + 1 + i.toNat]'(by omega)) +
      monWordPow (ps[b.toNat + 1 + j.toNat]'(by omega)) < 2 ^ 32 := by
    unfold monWordPow
    have hpa : (ps[a.toNat + 1 + i.toNat]'(by omega) &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hpb : (ps[b.toNat + 1 + j.toNat]'(by omega) &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have h42 : (4294967296#64 : BitVec 64).toNat = 2 ^ 32 := rfl
    rw [h42] at hc; omega
  let wa := ps[a.toNat + 1 + i.toNat]'(by omega)
  let wb := ps[b.toNat + 1 + j.toNat]'(by omega)
  have hpsEq : (wa &&& 0xFFFFFFFF#64) + (wb &&& 0xFFFFFFFF#64) =
      BitVec.ofNat 64 (monWordPow wa + monWordPow wb) := by
    unfold monWordPow
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpkeq' : pk = ps'.set (dst.toNat + 1 + k.toNat)
      (packMonWord (wa >>> 32) (BitVec.ofNat 64 (monWordPow wa + monWordPow wb))) :=
    hpkeq.trans (by rw [hwa_eq, hwb_eq, hidst, hpsEq])
  refine ⟨pk, hpklen.trans hplen, hml, ?_, by omega, by omega, by omega, ?_⟩
  · rw [hpkeq', take_set_ge _ _ _ _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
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

private theorem monMul_exit_post {pool a b dst cap : BitVec 64} {ps ps' pk : List (BitVec 64)}
    {R : Mem 64 → Prop} {i j k : BitVec 64} {ml : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hplen : ps'.length = ps.length) (hpklen : pk.length = ps'.length)
    (hml : (array64 pool pk ⋆ R) ml) (hpref : ps'.take dst.toNat = ps.take dst.toNat)
    (hfitDstCap : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
      (ps.getD b.toNat 0#64).toNat ≤ cap.toNat)
    (hcapLen : cap.toNat ≤ ps.length) (hfit : ps.length < 2 ^ 59)
    (hile : i.toNat ≤ (ps.getD a.toNat 0#64).toNat)
    (hjle : j.toNat ≤ (ps.getD b.toNat 0#64).toNat)
    (hkle : k.toNat ≤ i.toNat + j.toNat)
    (hc : ¬(i.toNat + j.toNat) % 2 ^ 64 <
      ((ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat) % 2 ^ 64)
    (hpkeq : pk = ps'.set dst.toNat k)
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
  have hsum : (ps.getD a.toNat 0#64).toNat + (ps.getD b.toNat 0#64).toNat < 2 ^ 64 := by omega
  have hij : (i.toNat + j.toNat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hij, Nat.mod_eq_of_lt hsum] at hc
  have hi_eq : i.toNat = (ps.getD a.toNat 0#64).toNat := by omega
  have hj_eq : j.toNat = (ps.getD b.toNat 0#64).toNat := by omega
  have hr_toNat : (dst + 1 + k).toNat = dst.toNat + 1 + k.toNat :=
    bv64_add1_add_toNat dst k (by omega)
  refine hQ (dst + 1 + k) pk _ (hpklen.trans hplen) hml ?_ (fun _ => ?_)
  · rw [hpkeq, take_set_ge _ _ _ _ (Nat.le_refl _)]; exact hpref
  · have hpkDst : pk.getD dst.toNat 0#64 = k := by
      rw [hpkeq, getD_set_self _ _ _ _ (by omega)]
    refine ⟨by omega, by omega, ⟨by omega, by omega, by rw [hpkDst]; omega⟩, fun ctx => ?_⟩
    have hms : monSlice pk dst.toNat = (ps'.drop (dst.toNat + 1)).take k.toNat := by
      unfold monSlice
      rw [hpkDst, hpkeq, drop_take_set_lt ps' (dst.toNat + 1) k.toNat dst.toNat k (by omega)]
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

/-- `crp_mon_mul` satisfies `monMulSpec`. -/
public theorem crp_mon_mul_wp (Γ : Env) :
    ∀ xs m Q X, monMulSpec xs m Q X → Func.wp Γ crp_mon_mul_body xs m Q X := by
  rintro ⟨pool, a, b, dst, cap, ⟨⟩⟩ mem Q X
    ⟨ps, R, hm, hfit, hdstCap, hcapLen, hva, hvb, hQ⟩
  rcases hva with ⟨haDst, _, haEnd⟩
  rcases hvb with ⟨hbDst, _, hbEnd⟩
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
        have h1 : ps[a.toNat]'(by wnf_omega) = ps.getD a.toNat 0#64 :=
          getElem_eq_getD0 ps (by wnf_omega) rfl
        have h2 : ps[b.toNat]'(by wnf_omega) = ps.getD b.toNat 0#64 :=
          getElem_eq_getD0 ps (by wnf_omega) rfl
        rw [h1] at h_la h_maxk hc
        rw [h2] at h_lb h_maxk hc
        have hfitDst : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
            (ps.getD b.toNat 0#64).toNat ≤ cap.toNat := by
          have h1eq : BitVec.toNat (1 : BitVec 64) = 1 := rfl
          rw [h1eq] at hc; wnf_omega
        have hla_eq_d := h1
        have hlb_eq_d := h2
        clear h_la h_lb h_maxk hc h1 h2
        generalize hla : ps[a.toNat]'(by wnf_omega) = la at hla_eq_d ⊢
        generalize hlb : ps[b.toNat]'(by wnf_omega) = lb at hlb_eq_d ⊢
        clear hla hlb
        have hla_le : a.toNat + 1 + la.toNat ≤ dst.toNat := by rw [hla_eq_d]; exact haEnd
        have hlb_le : b.toNat + 1 + lb.toNat ≤ dst.toNat := by rw [hlb_eq_d]; exact hbEnd
        have hfitDst_ps : dst.toNat + 1 + (ps.getD a.toNat 0#64).toNat +
            (ps.getD b.toNat 0#64).toNat ≤ ps.length := Nat.le_trans hfitDst hcapLen
        have hfitDst' : dst.toNat + 1 + la.toNat + lb.toNat ≤ ps.length := by
          rw [hla_eq_d, hlb_eq_d]; exact hfitDst_ps
        have hsum64 : la.toNat + lb.toNat < 2 ^ 64 := by omega
        refine wp_loop_inv (ts := [i64, i64, i64])
          (fun (i, j, k, ()) ml => monMulInv pool a b dst ps R i j k ml)
          (fun (i, j, _, ()) _ =>
            (la.toNat - i.toNat) + (lb.toNat - j.toNat))
          (fun J hJ => ?_) (fun J (i, j, k, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨ps, rfl, hm, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                fun ctx => by
                  rw [show (0 : BitVec 64).toNat = 0 from rfl]
                  simp only [List.take_zero, List.drop_zero, monWordsDen, Semiring.one_mul]⟩
        · rcases hi with ⟨ps', hplen, hml, hpref, hile, hjle, hkle, hden⟩
          have hile' : i.toNat ≤ la.toNat := by rw [hla_eq_d]; exact hile
          have hjle' : j.toNat ≤ lb.toNat := by rw [hlb_eq_d]; exact hjle
          sym =>
            fsteps
            · -- j >= lb: take left
              tactic =>
                rename_i hij _ _ _ _ _
                exact bv64_dec_measure_left (monMul_lt_of_j_ge hile' hjle' hc hsum64 hij)
            · tactic =>
                rename_i hij _ pk hpkeq hpklen hmem'
                exact monMul_step_left hplen hpklen hmem' hpref haEnd hfitDst_ps hfit
                  (hla_eq_d ▸ monMul_lt_of_j_ge hile' hjle' hc hsum64 hij) hjle hkle hpkeq hden
            · -- i >= la: take right
              tactic =>
                rename_i _ hjlt _ _ _ _ _
                exact bv64_dec_measure_right (Nat.lt_of_not_le hjlt)
            · tactic =>
                rename_i _ hjlt _ pk hpkeq hpklen hmem'
                exact monMul_step_right hplen hpklen hmem' hpref hbEnd hfitDst_ps hfit
                  hile (hlb_eq_d ▸ Nat.lt_of_not_le hjlt) hkle hpkeq hden
            · -- va < vb: take left
              tactic =>
                rename_i _ _ hilt _ _ _ _ _
                exact bv64_dec_measure_left (Nat.lt_of_not_le hilt)
            · tactic =>
                rename_i _ _ hilt _ pk hpkeq hpklen hmem'
                exact monMul_step_left hplen hpklen hmem' hpref haEnd hfitDst_ps hfit
                  (hla_eq_d ▸ Nat.lt_of_not_le hilt) hjle hkle hpkeq hden
            · -- va > vb: take right
              tactic =>
                rename_i _ hjlt _ _ _ _ _ _ _
                exact bv64_dec_measure_right (Nat.lt_of_not_le hjlt)
            · tactic =>
                rename_i _ hjlt _ _ _ pk hpkeq hpklen hmem'
                exact monMul_step_right hplen hpklen hmem' hpref hbEnd hfitDst_ps hfit
                  hile (hlb_eq_d ▸ Nat.lt_of_not_le hjlt) hkle hpkeq hden
            · -- va == vb, overflow -> return 0
              tactic => exact herr0 ps' ml hplen hml hpref
            · -- va == vb, combine
              tactic =>
                rename_i _ hjlt hilt _ _ _ _ _ _ _
                exact bv64_dec_measure_both (Nat.lt_of_not_le hilt) (Nat.lt_of_not_le hjlt)
            · tactic =>
                rename_i _ hjlt hilt hva_nlt hva_ngt _ pk hpkeq hpklen hmem'
                exact monMul_step_both_cmp hplen hpklen hmem' hpref haEnd hbEnd hfitDst_ps hfit
                  (hla_eq_d ▸ Nat.lt_of_not_le hilt) (hlb_eq_d ▸ Nat.lt_of_not_le hjlt)
                  hkle hva_nlt hva_ngt hc hpkeq hden
            · -- Exit loop: store pool[dst] = k; return dst + 1 + k
              tactic =>
                rename_i _ pk hpkeq hpklen hmem'
                rw [hla_eq_d, hlb_eq_d] at hc
                exact monMul_exit_post hplen hpklen hmem' hpref hfitDst hcapLen hfit
                  hile hjle hkle hc hpkeq hden hQ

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
    {ps tms ixs ix2s_lo ix2s1 pk : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {hvp : p.toNat < ixs.length}
    (hlen1 : ix2s1.length = ix2s_lo.length) (hpklen : pk.length = ix2s1.length)
    (hmem : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 pk ⋆ R) ml)
    (hpref1 : ix2s1.take lo.toNat = ix2s_lo.take lo.toNat)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (_hfit : ix2s_lo.length < 2 ^ 59)
    (hlo_p : lo.toNat ≤ p.toNat) (hp_lt : p.toNat < mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_hi : q.toNat ≤ hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (hpkeq : pk = ix2s1.set o.toNat (ixs[p.toNat]'hvp))
    (hperm1 : (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi (p + 1) q (o + 1) ml := by
  have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat p (by wnf_omega)
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_toNat o (by wnf_omega)
  refine ⟨pk, hpklen.trans hlen1, hmem, ?_, by wnf_omega, by wnf_omega, hmid_q, hq_hi,
    by wnf_omega, ?_⟩
  · rw [hpkeq, take_set_ge _ _ _ _ (by wnf_omega)]; exact hpref1
  · rw [ho1, hp1, hpkeq, drop_take_set_succ' ix2s1 lo.toNat o.toNat _ (by wnf_omega) (by wnf_omega)]
    have hcons := drop_take_cons_left ixs p.toNat mid.toNat hp_lt (by wnf_omega)
    rw [hcons] at hperm1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hperm1

private theorem mergeInner_step_q {pool tmon ix ix2 lo mid hi p q o : BitVec 64}
    {ps tms ixs ix2s_lo ix2s1 pk : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {hvq : q.toNat < ixs.length}
    (hlen1 : ix2s1.length = ix2s_lo.length) (hpklen : pk.length = ix2s1.length)
    (hmem : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 pk ⋆ R) ml)
    (hpref1 : ix2s1.take lo.toNat = ix2s_lo.take lo.toNat)
    (hhi_i : hi.toNat ≤ ixs.length) (hhi_i2 : hi.toNat ≤ ix2s_lo.length)
    (_hfit : ix2s_lo.length < 2 ^ 59)
    (hlo_p : lo.toNat ≤ p.toNat) (hp_mid : p.toNat ≤ mid.toNat)
    (hmid_q : mid.toNat ≤ q.toNat) (hq_lt : q.toNat < hi.toNat)
    (ho_eq : o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat))
    (hpkeq : pk = ix2s1.set o.toNat (ixs[q.toNat]'hvq))
    (hperm1 : (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat)) ++
      ((ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
      ((ixs.drop q.toNat).take (hi.toNat - q.toNat))).Perm
      ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat))) :
    mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p (q + 1) (o + 1) ml := by
  have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_toNat q (by wnf_omega)
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_toNat o (by wnf_omega)
  refine ⟨pk, hpklen.trans hlen1, hmem, ?_, hlo_p, hp_mid, by wnf_omega, by wnf_omega,
    by wnf_omega, ?_⟩
  · rw [hpkeq, take_set_ge _ _ _ _ (by wnf_omega)]; exact hpref1
  · rw [ho1, hq1, hpkeq, drop_take_set_succ' ix2s1 lo.toNat o.toNat _ (by wnf_omega) (by wnf_omega)]
    have hcons := drop_take_cons_left ixs q.toNat hi.toNat hq_lt (by wnf_omega)
    rw [hcons] at hperm1
    have hmidPerm :
        (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat) ++ [ixs[q.toNat]'(by omega)]) ++
          (ixs.drop p.toNat).take (mid.toNat - p.toNat) ++
          (ixs.drop (q.toNat + 1)).take (hi.toNat - (q.toNat + 1))).Perm
        (((ix2s1.drop lo.toNat).take (o.toNat - lo.toNat) ++
          (ixs.drop p.toNat).take (mid.toNat - p.toNat)) ++
          (ixs[q.toNat]'(by omega) ::
            (ixs.drop (q.toNat + 1)).take (hi.toNat - (q.toNat + 1)))) := by
      simp only [List.append_assoc, List.singleton_append]
      exact List.Perm.append_left _ List.perm_middle.symm
    exact hmidPerm.trans hperm1

private theorem mergePass_mid_hi_bounds {lo w n : BitVec 64}
    (hlo : lo.toNat < n.toNat) (hwpos : 0 < w.toNat)
    (hlow : (lo + w).toNat = lo.toNat + w.toNat)
    (hlow2 : (lo + w + w).toNat = lo.toNat + w.toNat + w.toNat) :
    let mid := if (lo + w).toNat < n.toNat then lo + w else n
    let hi := if (lo + w + w).toNat < n.toNat then lo + w + w else n
    lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ hi.toNat ∧ hi.toNat ≤ n.toNat ∧ lo.toNat < hi.toNat := by
  dsimp only; split <;> split <;> omega

private theorem mergeInner_loop_wp (Γ : Env) (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec)
    {pool tmon ix ix2 n lo mid hi : BitVec 64}
    {ps tms ixs ix2s ix2s_lo : List (BitVec 64)} {top : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {J : Cont [i64]}
    (_hpf : ps.length < 2 ^ 59) (_htf : tms.length < 2 ^ 59)
    (_hif : ixs.length < 2 ^ 59) (hi2f : ix2s.length < 2 ^ 59)
    (hnt : n.toNat ≤ tms.length) (hni : n.toNat ≤ ixs.length) (hni2 : n.toNat ≤ ix2s.length)
    (hixBnd : ∀ k < n.toNat, (ixs.getD k 0#64).toNat < n.toNat)
    (hmonV : ∀ k < n.toNat, MonValid ps top (tms.getD k 0#64).toNat)
    (hlen_lo : ix2s_lo.length = ix2s.length)
    (hml_lo : (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s_lo ⋆ R) ml)
    (hmid_lo : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat) (hhi_n : hi.toNat ≤ n.toNat)
    (hExit : ∀ ix2s1 ml1,
      ix2s1.length = ix2s_lo.length →
      (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs ⋆ array64 ix2 ix2s1 ⋆ R) ml1 →
      ix2s1.take lo.toNat = ix2s_lo.take lo.toNat →
      ((ix2s1.drop lo.toNat).take (hi.toNat - lo.toNat)).Perm
        ((ixs.drop lo.toNat).take (hi.toNat - lo.toNat)) →
      J (hi, ()) ml1) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × PUnit) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                  args := (Arg.var p.snd.snd.fst, Arg.var hi, PUnit.unit) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                      args := (Arg.var p.snd.fst, Arg.var hi, PUnit.unit) }
                    fun p_2 =>
                    Expr.jnz (Arg.var p_2.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.snd.snd.fst, Arg.imm 8, PUnit.unit) }
                        fun p_3 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var ix2, Arg.var p_3.fst, PUnit.unit) }
                          fun p_4 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) }
                            fun p_5 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ix, Arg.var p_5.fst, PUnit.unit) }
                              fun p_6 =>
                              Expr.load i64 (Arg.var p_6.fst) fun ld =>
                                Expr.store (Arg.var ld) (Arg.var p_4.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                                    fun p_7 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p.snd.snd.fst, Arg.imm 1, PUnit.unit) }
                                      fun p_8 =>
                                      Expr.jump Js.fst (Arg.var p_7.fst, Arg.var p.snd.fst,
                                        Arg.var p_8.fst, PUnit.unit)))
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                          args := (Arg.var p.fst, Arg.var mid, PUnit.unit) }
                        fun p_3 =>
                        Expr.jnz (Arg.var p_3.fst)
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.snd.snd.fst, Arg.imm 8, PUnit.unit) }
                            fun p_4 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ix2, Arg.var p_4.fst, PUnit.unit) }
                              fun p_5 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.snd.fst, Arg.imm 8, PUnit.unit) }
                                fun p_6 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var ix, Arg.var p_6.fst, PUnit.unit) }
                                  fun p_7 =>
                                  Expr.load i64 (Arg.var p_7.fst) fun ld =>
                                    Expr.store (Arg.var ld) (Arg.var p_5.fst)
                                      (Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) }
                                        fun p_8 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var p.snd.snd.fst, Arg.imm 1, PUnit.unit) }
                                          fun p_9 =>
                                          Expr.jump Js.fst (Arg.var p.fst, Arg.var p_8.fst,
                                            Arg.var p_9.fst, PUnit.unit)))
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) }
                            fun p_4 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ix, Arg.var p_4.fst, PUnit.unit) }
                              fun p_5 =>
                              Expr.load i64 (Arg.var p_5.fst) fun ld =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p.snd.fst, Arg.imm 8, PUnit.unit) }
                                  fun p_6 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var ix, Arg.var p_6.fst, PUnit.unit) }
                                    fun p_7 =>
                                    Expr.load i64 (Arg.var p_7.fst) fun ld_1 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var ld, Arg.imm 8, PUnit.unit) }
                                        fun p_8 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var tmon, Arg.var p_8.fst, PUnit.unit) }
                                          fun p_9 =>
                                          Expr.load i64 (Arg.var p_9.fst) fun ld_2 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var ld_1, Arg.imm 8, PUnit.unit) }
                                              fun p_10 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var tmon, Arg.var p_10.fst,
                                                      PUnit.unit) }
                                                fun p_11 =>
                                                Expr.load i64 (Arg.var p_11.fst) fun ld_3 =>
                                                  Expr.call "crp_mon_cmp"
                                                    (as := [i64, i64, i64]) (bs := [i64])
                                                    (Arg.var pool, Arg.var ld_2, Arg.var ld_3,
                                                      PUnit.unit)
                                                    fun (p_12 : BitVec 64 × PUnit) =>
                                                    Expr.let_
                                                      { sig := [Ty.bits 32],
                                                        code := OpCode.sext 32 64,
                                                        args := (Arg.imm 0, PUnit.unit) }
                                                      fun p_13 =>
                                                      Expr.let_
                                                        { sig := [i64, i64],
                                                          code := OpCode.cmp CmpOp.sle i64 Ty.bool,
                                                          args := (Arg.var p_12.fst,
                                                            Arg.var p_13.fst, PUnit.unit) }
                                                        fun p_14 =>
                                                        Expr.jnz (Arg.var p_14.fst)
                                                          (Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.mul i64,
                                                              args := (Arg.var p.snd.snd.fst,
                                                                Arg.imm 8, PUnit.unit) }
                                                            fun p_15 =>
                                                            Expr.let_
                                                              { sig := [i64, i64],
                                                                code := OpCode.add i64,
                                                                args := (Arg.var ix2,
                                                                  Arg.var p_15.fst, PUnit.unit) }
                                                              fun p_16 =>
                                                              Expr.store (Arg.var ld)
                                                                (Arg.var p_16.fst)
                                                                (Expr.let_
                                                                  { sig := [i64, i64],
                                                                    code := OpCode.add i64,
                                                                    args := (Arg.var p.fst,
                                                                      Arg.imm 1, PUnit.unit) }
                                                                  fun p_17 =>
                                                                  Expr.let_
                                                                    { sig := [i64, i64],
                                                                      code := OpCode.add i64,
                                                                      args :=
                                                                        (Arg.var p.snd.snd.fst,
                                                                          Arg.imm 1, PUnit.unit) }
                                                                    fun p_18 =>
                                                                    Expr.jump Js.fst
                                                                      (Arg.var p_17.fst,
                                                                        Arg.var p.snd.fst,
                                                                        Arg.var p_18.fst,
                                                                        PUnit.unit)))
                                                          (Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.mul i64,
                                                              args := (Arg.var p.snd.snd.fst,
                                                                Arg.imm 8, PUnit.unit) }
                                                            fun p_15 =>
                                                            Expr.let_
                                                              { sig := [i64, i64],
                                                                code := OpCode.add i64,
                                                                args := (Arg.var ix2,
                                                                  Arg.var p_15.fst, PUnit.unit) }
                                                              fun p_16 =>
                                                              Expr.store (Arg.var ld_1)
                                                                (Arg.var p_16.fst)
                                                                (Expr.let_
                                                                  { sig := [i64, i64],
                                                                    code := OpCode.add i64,
                                                                    args := (Arg.var p.snd.fst,
                                                                      Arg.imm 1, PUnit.unit) }
                                                                  fun p_17 =>
                                                                  Expr.let_
                                                                    { sig := [i64, i64],
                                                                      code := OpCode.add i64,
                                                                      args :=
                                                                        (Arg.var p.snd.snd.fst,
                                                                          Arg.imm 1, PUnit.unit) }
                                                                    fun p_18 =>
                                                                    Expr.jump Js.fst
                                                                      (Arg.var p.fst,
                                                                        Arg.var p_17.fst,
                                                                        Arg.var p_18.fst,
                                                                        PUnit.unit))))))
                  (Expr.jump J (Arg.var hi, PUnit.unit)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var lo, Arg.var mid, Arg.var lo, PUnit.unit))
      ml := by
  have hhi_i : hi.toNat ≤ ixs.length := Nat.le_trans hhi_n hni
  have hhi_i2 : hi.toNat ≤ ix2s_lo.length := by rw [hlen_lo]; exact Nat.le_trans hhi_n hni2
  have hfit_lo : ix2s_lo.length < 2 ^ 59 := by rw [hlen_lo]; exact hi2f
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, q, o, ()) ml1 =>
      mergeInnerInv pool tmon ix ix2 ps tms ixs ix2s_lo R lo mid hi p q o ml1)
    (fun (_, _, o, ()) _ => hi.toNat - o.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (p, q, o, ()) ml1 h1 ih1 => ?_)
  · sym =>
      fsteps
      tactic =>
        refine ⟨ix2s_lo, rfl, hml_lo, rfl, Nat.le_refl _, hmid_lo, Nat.le_refl _,
          hmid_hi, by rw [Nat.sub_self, Nat.sub_self, Nat.add_zero], ?_⟩
        simp only [Nat.sub_self, List.take_zero, List.nil_append]
        rw [drop_take_split ixs lo.toNat mid.toNat hi.toNat hmid_lo hmid_hi hhi_i]
  · rcases h1 with ⟨ix2s1, hlen1, hml1, hpref1, hlo_p, hp_mid, hmid_q, hq_hi, ho_eq, hperm1⟩
    sym =>
      fsteps
      · -- q >= hi: take p
        tactic =>
          rename_i ho_lt _ _ _ _ _
          exact bv64_dec_measure ho_lt
      · tactic =>
          rename_i ho_lt _ pk hpkeq hpklen hmem'
          exact mergeInner_step_p hlen1 hpklen (by framecalc) hpref1 hhi_i hhi_i2 hfit_lo
            hlo_p (by omega) hmid_q hq_hi ho_eq hpkeq hperm1
      · -- p >= mid: take q
        tactic =>
          rename_i ho_lt _ _ _ _ _ _
          exact bv64_dec_measure ho_lt
      · tactic =>
          rename_i ho_lt hq_lt _ pk hpkeq hpklen hmem'
          exact mergeInner_step_q hlen1 hpklen (by framecalc) hpref1 hhi_i hhi_i2 hfit_lo
            hlo_p hp_mid hmid_q (Nat.lt_of_not_le hq_lt) ho_eq hpkeq hperm1
      · -- Both p < mid and q < hi: bounds for tmon[ip], tmon[iq], then fcall hCmp
        ftactic =>
          rename_i ho_lt hq_lt
          have hq_lt' : q.toNat < hi.toNat := Nat.lt_of_not_le hq_lt
          have hp_lt' : p.toNat < mid.toNat := Nat.lt_of_not_le hc
          have hip_bnd : (ixs[p.toNat]'(by omega)).toNat < n.toNat := by
            rw [getElem_eq_getD0 ixs (by omega) rfl]
            exact hixBnd p.toNat (by omega)
          have hiq_bnd : (ixs[q.toNat]'(by omega)).toNat < n.toNat := by
            rw [getElem_eq_getD0 ixs (by omega) rfl]
            exact hixBnd q.toNat (by omega)
        fsteps
        ftactic =>
          have ht_ip : MonValid ps top (tms[(ixs[p.toNat]'(by omega)).toNat]'(by omega)).toNat := by
            rw [getElem_eq_getD0 tms (by omega) rfl]; exact hmonV _ hip_bnd
          have ht_iq : MonValid ps top (tms[(ixs[q.toNat]'(by omega)).toNat]'(by omega)).toNat := by
            rw [getElem_eq_getD0 tms (by omega) rfl]; exact hmonV _ hiq_bnd
        fcall hCmp
        fsteps
        · -- cmp <= 0: take ip
          tactic => exact bv64_dec_measure ho_lt
        · tactic =>
            rename_i _ pk hpkeq hpklen hmem'
            exact mergeInner_step_p hlen1 hpklen (by framecalc) hpref1 hhi_i hhi_i2 hfit_lo
              hlo_p hp_lt' hmid_q hq_hi ho_eq hpkeq hperm1
        · -- cmp > 0: take iq
          tactic => exact bv64_dec_measure ho_lt
        · tactic =>
            rename_i _ pk hpkeq hpklen hmem'
            exact mergeInner_step_q hlen1 hpklen (by framecalc) hpref1 hhi_i hhi_i2 hfit_lo
              hlo_p hp_mid hmid_q hq_lt' ho_eq hpkeq hperm1
      · -- Exit inner loop (o == hi)
        tactic =>
          have ho_hi : o.toNat = hi.toNat := Nat.le_antisymm (by omega) (Nat.not_lt.mp hc)
          have hp_eq : p.toNat = mid.toNat := by omega
          have hq_eq : q.toNat = hi.toNat := by omega
          rw [hp_eq, hq_eq, ho_hi] at hperm1
          simp only [Nat.sub_self, List.take_zero, List.append_nil] at hperm1
          exact hExit ix2s1 ml1 hlen1 hml1 hpref1 hperm1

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
          tactic => exact ⟨ix2s, rfl, hm, Nat.zero_le _, by
            rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero]
            exact List.Perm.refl _⟩
      · rcases hi_inv with ⟨ix2s_lo, hlen_lo, hml_lo, hlo_le, hperm_lo⟩
        sym =>
          fsteps
          · -- lo < n: call crp_min twice, then extracted inner merge loop
            fcall hMin
            fsteps
            fcall hMin
            ftactic =>
              have hlow : (lo + w).toNat = lo.toNat + w.toNat := bv64_add_toNat lo w (by omega)
              have hlow2 : (lo + w + w).toNat = lo.toNat + w.toNat + w.toNat :=
                bv64_add3_toNat lo w w (by omega)
              rcases mergePass_mid_hi_bounds hc hwpos hlow hlow2 with
                ⟨hmid_lo, hmid_hi, hhi_n, hlo_lt_hi⟩
              generalize (if (lo + w).toNat < n.toNat then lo + w else n) = midBv
                at hmid_lo hmid_hi ⊢
              generalize (if (lo + w + w).toNat < n.toNat then lo + w + w else n) = hiBv
                at hmid_hi hhi_n hlo_lt_hi ⊢
              exact mergeInner_loop_wp Γ hCmp hpf htf hif hi2f hnt hni hni2 hixBnd hmonV
                hlen_lo hml_lo hmid_lo hmid_hi hhi_n fun ix2s1 ml1 hlen1 hml1 hpref1 hperm1 =>
                  ih (hiBv, ()) ml1 (show n.toNat - hiBv.toNat < n.toNat - lo.toNat from
                    Nat.sub_lt_sub_left hc hlo_lt_hi) ⟨ix2s1, hlen1.trans hlen_lo, hml1, hhi_n, by
                    have hsplit1 : ix2s1.take hiBv.toNat =
                        ix2s1.take lo.toNat ++
                          (ix2s1.drop lo.toNat).take (hiBv.toNat - lo.toNat) := by
                      simpa only [Nat.sub_zero, List.drop_zero] using
                        (drop_take_split ix2s1 0 lo.toNat hiBv.toNat
                          (Nat.zero_le _) (Nat.le_trans hmid_lo hmid_hi)
                          (by rw [hlen1, hlen_lo]; exact Nat.le_trans hhi_n hni2)).symm
                    have hsplit2 : ixs.take hiBv.toNat =
                        ixs.take lo.toNat ++ (ixs.drop lo.toNat).take (hiBv.toNat - lo.toNat) := by
                      simpa only [Nat.sub_zero, List.drop_zero] using
                        (drop_take_split ixs 0 lo.toNat hiBv.toNat
                          (Nat.zero_le _) (Nat.le_trans hmid_lo hmid_hi)
                          (Nat.le_trans hhi_n hni)).symm
                    rw [hsplit1, hsplit2, hpref1]
                    exact hperm_lo.append hperm1⟩
          · -- Exit outer loop (lo == n)
            tactic =>
              have hlo_eq : lo.toNat = n.toNat := Nat.le_antisymm hlo_le (Nat.not_lt.mp hc)
              rw [hlo_eq] at hperm_lo
              exact hQ ix2s_lo ml hlen_lo hml_lo hperm_lo

private theorem range_map_succ (k : Nat) :
    (List.range (k + 1)).map (BitVec.ofNat 64) =
      (List.range k).map (BitVec.ofNat 64) ++ [BitVec.ofNat 64 k] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private theorem sortIx_copy_loop_wp {Γ : Env} {pool tmon ix ix2 n w : BitVec 64}
    {ps tms ixs ixs2 ix2s ix2s2 ix2s3 : List (BitVec 64)} {R : Mem 64 → Prop} {mem3 : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {J2 : Cont [i64]}
    (_hif : ixs.length < 2 ^ 59) (_hi2f : ix2s.length < 2 ^ 59)
    (hni : n.toNat ≤ ixs.length) (_hni2 : n.toNat ≤ ix2s.length)
    (hlen2 : ixs2.length = ixs.length) (hlen2b : ix2s2.length = ix2s.length)
    (hlen3 : ix2s3.length = ix2s2.length)
    (hm : (array64 pool ps ⋆ (array64 tmon tms ⋆ (array64 ix ixs2 ⋆ (array64 ix2 ix2s3 ⋆ R)))) mem3)
    (hExit : ∀ ixs3 mlc,
      ixs3.length = ixs.length →
      (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs3 ⋆ array64 ix2 ix2s3 ⋆ R) mlc →
      ixs3.take n.toNat = ix2s3.take n.toNat →
      J2 (w + w, ()) mlc) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : BitVec 64 × PUnit) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                  args := (Arg.var p.fst, Arg.var n, PUnit.unit) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ix, Arg.var p_2.fst, PUnit.unit) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) }
                        fun p_4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var ix2, Arg.var p_4.fst, PUnit.unit) }
                          fun p_5 =>
                          Expr.load i64 (Arg.var p_5.fst) fun ld =>
                            Expr.store (Arg.var ld) (Arg.var p_3.fst)
                              (Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                                fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var w, Arg.var w, PUnit.unit) }
                    fun p => Expr.jump J2 (Arg.var p.fst, PUnit.unit)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
      mem3 := by
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mlc =>
      ∃ ixs3 : List (BitVec 64),
        ixs3.length = ixs.length ∧
        (array64 pool ps ⋆ array64 tmon tms ⋆ array64 ix ixs3 ⋆ array64 ix2 ix2s3 ⋆ R) mlc ∧
        j.toNat ≤ n.toNat ∧
        ixs3.take j.toNat = ix2s3.take j.toNat)
    (fun (j, ()) _ => n.toNat - j.toNat)
    (fun Jc hJc => ?_) (fun Jc (j, ()) mlc hj ihc => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨ixs2, hlen2, by framecalc, Nat.zero_le _, by
        rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero]; rfl⟩
  · rcases hj with ⟨ixs3, hlen3a, hmlc, hjle, htakec⟩
    sym =>
      fsteps
      · tactic => exact bv64_dec_measure hc
      · tactic =>
          rename_i _ pk hpkeq hpklen hmem'
          have hj_lt : j.toNat < n.toNat := hc
          have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
          refine ⟨pk, hpklen.trans hlen3a, by framecalc, by omega, ?_⟩
          rw [hj1, hpkeq, take_set_succ ixs3 j.toNat _ (by omega), htakec]
          exact (List.take_succ_eq_append_getElem (by omega)).symm
      · tactic =>
          have hjeq : j.toNat = n.toNat := Nat.le_antisymm hjle (Nat.not_lt.mp hc)
          rw [hjeq] at htakec
          exact hExit ixs3 mlc hlen3a hmlc htakec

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
          tactic => exact ⟨ixs, rfl, hm, Nat.zero_le _, by
            rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.range_zero,
              List.map_nil]⟩
      · rcases hi with ⟨ixs1, hlen1, hml1, hile, htake1⟩
        sym =>
          fsteps
          · tactic => exact bv64_dec_measure hc
          · tactic =>
              rename_i _ pk hpkeq hpklen hmem'
              have hi_lt : i.toNat < n.toNat := hc
              have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
              refine ⟨pk, hpklen.trans hlen1, by framecalc, by omega, ?_⟩
              rw [hi1, hpkeq, take_set_succ ixs1 i.toNat i (by omega), htake1, range_map_succ,
                BitVec.ofNat_toNat]
              rfl
          · ftactic =>
              have hieq : i.toNat = n.toNat := Nat.le_antisymm hile (Nat.not_lt.mp hc)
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
                      have hw_n : w.toNat < n.toNat := hc
                      have hixBnd := perm_range_getD_lt (by omega) (by omega) hperm2
                    fcall hPass
                    rename_i ix2s3 mem3 hlen3 hperm3
                    ftactic =>
                      exact sortIx_copy_loop_wp hif hi2f hni hni2 hlen2 hlen2b hlen3 hm
                        fun ixs3 mlc hlen3a hmlc htakec => by
                          have hww := bv64_add_self_toNat w (by omega)
                          have hw_lt_sum : w.toNat < (w + w).toNat := by omega
                          exact ih2 (w + w, ()) mlc
                            (show 2 ^ 60 - (w + w).toNat < 2 ^ 60 - w.toNat from
                              Nat.sub_lt_sub_left hwlt hw_lt_sum)
                            ⟨ixs3, ix2s3, hlen3a, hlen3.trans hlen2b, hmlc, by omega, by omega,
                              by rw [htakec]; exact hperm3.trans hperm2⟩
                  · tactic => exact hQ ixs2 ix2s2 ml2 hlen2 hlen2b hml2 hperm2

end LeanQbe.T.Examples.GrindCheckers.CommRing
