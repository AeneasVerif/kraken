/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter2
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.BuilderFilter`: Memory-Safety WP Proofs (`6` Filter & Cholesky Fns)

Proves pure memory-safety + termination WP theorems (`<= std3`, zero `sorry`) for `6` Part-B
builder functions of `bwen_spectral_cond.h`:
1. `bwen_sc_build_edge_extrap_wp`
2. `bwen_sc_compose_filter_wp`
3. `bwen_sc_colored_var_banded_wp`
4. `bwen_sc_ar_levinson_durbin_wp`
5. `bwen_sc_cap_sigma_and_spikes_wp`
6. `bwen_sc_form_normal_and_chol_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Shared BitVec & Array Framing Helpers -/
private theorem bv64_toNat_0 : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_1 : ((1 : BitVec 64)).toNat = 1 := rfl
private theorem bv64_toNat_2 : ((2 : BitVec 64)).toNat = 2 := rfl
private theorem bv64_toNat_8 : ((8 : BitVec 64)).toNat = 8 := rfl
private theorem bv64_toNat_32 : ((32 : BitVec 64)).toNat = 32 := rfl
private theorem bv64_toNat_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv64_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bv64_sub_small {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem bv64_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
private theorem bv64_and_lo32 (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
private theorem bv64_ushr_nat (x : BitVec 64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bv64_ushr32 (x : BitVec 64) :
    (x >>> 32#64).toNat = x.toNat / 2 ^ 32 := bv64_ushr_nat x 32
private theorem bv64_mul8_eq (k : BitVec 64) {n : Nat} (hk : k.toNat = n) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hk, BitVec.toNat_ofNat, bv64_toNat_8, Nat.mul_comm]
private theorem bv64_add_mul8_eq (base a b : BitVec 64) {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    base + a * (8 : BitVec 64) + b * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * (na + nb)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, ha, hb, BitVec.toNat_ofNat,
    bv64_toNat_8, show na * 8 % 2 ^ 64 = (8 * na) % 2 ^ 64 by rw [Nat.mul_comm],
    show nb * 8 % 2 ^ 64 = (8 * nb) % 2 ^ 64 by rw [Nat.mul_comm], ← Nat.add_mod, ← Nat.mul_add]
private theorem mul_succ_le_of_lt {a b k : Nat} (h : a < b) : a * k + k ≤ b * k := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k h
private theorem bv_inc_n {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 1048576) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt hn (by decide)))
private theorem bv_inc_65 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 65) :
    (x + 1).toNat = x.toNat + 1 := bv_inc_n hx (Nat.le_trans hn (by decide))
private theorem dec_sub {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : n - (t + 1).toNat < n - t.toNat :=
  h1 ▸ Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)
private theorem inc_le {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : (t + 1).toNat ≤ n := h1 ▸ ht
private theorem dec_sub_65 {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_65 ht hn) ht
private theorem inc_le_65 {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_65 ht hn) ht
private theorem inc_ge {t : BitVec 64} {a : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ha : a ≤ t.toNat) : a ≤ (t + 1).toNat :=
  h1 ▸ Nat.le_succ_of_le ha
private theorem inc_ge1 {t : BitVec 64} (h1 : (t + 1).toNat = t.toNat + 1) : 1 ≤ (t + 1).toNat :=
  h1 ▸ Nat.succ_pos _
private theorem inc_ge1_65 {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65) :
    1 ≤ (t + 1).toNat := inc_ge1 (bv_inc_65 ht hn)
private theorem mul2_add1_toNat {m : BitVec 64} (hm : m.toNat ≤ 32) :
    (2 * m + 1 : BitVec 64).toNat = 2 * m.toNat + 1 := by
  have h1 : 2 * m.toNat ≤ 64 := Nat.mul_le_mul_left 2 hm
  rw [BitVec.toNat_add, BitVec.toNat_mul, bv64_toNat_2, bv64_toNat_1,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 1) (by decide))]
private theorem bv_mul_w_eq {i wBV : BitVec 64} {w : Nat}
    (hi : i.toNat ≤ 1048576) (hw : wBV.toNat = w) (hwLe : w ≤ 65) :
    (i * wBV).toNat = i.toNat * w :=
  hw ▸ bv64_mul_small (hw.symm ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul hi hwLe) (by decide))
private theorem bv_add_add1 {a b : BitVec 64} (ha : a.toNat ≤ 1048576) (hb : b.toNat ≤ 64) :
    (a + b + 1).toNat = a.toNat + b.toNat + 1 := by
  have hab : a.toNat + b.toNat ≤ 1048576 + 64 := Nat.add_le_add ha hb
  have h1a := bv64_add_small (a := a) (b := b) (Nat.lt_of_le_of_lt hab (by decide))
  rw [bv64_add_small (h1a.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hab 1) (by decide)),
    h1a, bv64_toNat_1]
private theorem ite_sub_add_ge {j0 i m : Nat} (h : j0 = if m < i then i - m else 0) :
    i ≤ j0 + m := by
  by_cases hlt : m < i
  · rw [ite_eq_left hlt] at h; rw [h, Nat.sub_add_cancel (Nat.le_of_lt hlt)]; exact Nat.le_refl _
  · rw [ite_eq_right hlt] at h; rw [h, Nat.zero_add]; exact Nat.le_of_not_lt hlt
private theorem ite_sub_le_min {j0 j1 i m n : Nat}
    (h0 : j0 = if m < i then i - m else 0) (h1 : j1 = min n (i + m + 1)) (hi : i < n) :
    j0 ≤ j1 := by
  rw [h1]; refine Nat.le_min.mpr ⟨?_, ?_⟩
  · by_cases hlt : m < i
    · rw [ite_eq_left hlt] at h0; exact h0 ▸ Nat.le_trans (Nat.sub_le i m) (Nat.le_of_lt hi)
    · rw [ite_eq_right hlt] at h0; exact h0 ▸ Nat.zero_le _
  · by_cases hlt : m < i
    · rw [ite_eq_left hlt] at h0
      exact h0 ▸ Nat.le_trans (Nat.sub_le i m) (Nat.le_trans (Nat.le_add_right i m) (Nat.le_succ _))
    · rw [ite_eq_right hlt] at h0; exact h0 ▸ Nat.zero_le _
private theorem sub_le_two_mul_add1 {j0 j1 i m : Nat}
    (hlo : i ≤ j0 + m) (hhi : j1 ≤ i + m + 1) : j1 - j0 ≤ 2 * m + 1 := by
  refine Nat.sub_le_of_le_add ?_
  calc j1 ≤ i + m + 1 := hhi
    _ ≤ j0 + m + m + 1 := Nat.add_le_add_right (Nat.add_le_add_right hlo m) 1
    _ = 2 * m + 1 + j0 := by
      rw [Nat.add_assoc j0 m m, ← Nat.two_mul m, Nat.add_assoc j0 (2 * m) 1, Nat.add_comm j0]
private theorem me_bounds {n mv me : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hmLe : mv.toNat ≤ 32)
    (hme : me.toNat = min n.toNat (max (mv.toNat + 1) 2)) :
    1 ≤ me.toNat ∧ me.toNat ≤ n.toNat ∧ me.toNat ≤ 33 ∧
    mv.toNat * me.toNat ≤ 32 * 33 ∧ (mv * me).toNat = mv.toNat * me.toNat := by
  have hme1 : 1 ≤ me.toNat :=
    hme ▸ Nat.le_min.mpr ⟨hn1, Nat.le_trans (by decide) (Nat.le_max_right _ _)⟩
  have hmeN : me.toNat ≤ n.toNat := hme ▸ Nat.min_le_left _ _
  have hme33 : me.toNat ≤ 33 :=
    hme ▸ Nat.le_trans (Nat.min_le_right _ _)
      (Nat.max_le.mpr ⟨Nat.add_le_add_right hmLe 1, by decide⟩)
  have hmmeLe : mv.toNat * me.toNat ≤ 32 * 33 := Nat.mul_le_mul hmLe hme33
  exact ⟨hme1, hmeN, hme33, hmmeLe, bv64_mul_small (Nat.lt_of_le_of_lt hmmeLe (by decide))⟩
private theorem max_m1_2_left {mv : BitVec 64} (hmLe : mv.toNat ≤ 32)
    (h : 2 < mv.toNat + 1) : (mv + 1).toNat = max (mv.toNat + 1) 2 :=
  (bv_inc_65 (Nat.lt_of_le_of_lt hmLe (by decide)) (Nat.le_refl 65)).trans
    (Nat.max_eq_left (Nat.le_of_lt h)).symm
private theorem max_m1_2_right {mv : BitVec 64} (h : mv.toNat + 1 ≤ 2) :
    ((2 : BitVec 64)).toNat = max (mv.toNat + 1) 2 :=
  bv64_toNat_2.trans (Nat.max_eq_right h).symm
private theorem len_drop_take {α : Type} {xs : List α} {a b : Nat} (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem len_splice {α : Type} {xs mid : List α} {a b : Nat}
    (h : a + b ≤ xs.length) (hm : mid.length = b) :
    (xs.take a ++ mid ++ xs.drop (a + b)).length = xs.length := by
  rw [List.length_append, List.length_append,
    List.length_take_of_le (le_of_add_le_left h), hm, List.length_drop, Nat.add_sub_of_le h]
private theorem array64_slice_split (base : BitVec 64) (xs : List (BitVec 64))
    (off len : Nat) (h : off + len ≤ xs.length) :
    array64 base xs =
      (array64 base (xs.take off) ⋆
        array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))) := by
  rw [array64_split_at base xs off (le_of_add_le_left h),
    array64_split_add base (xs.drop off) off len
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h),
    List.drop_drop, sep_assoc]
private theorem array64_slice_join (base : BitVec 64) {off len : Nat}
    (l0 l1 l2 : List (BitVec 64)) (h0 : l0.length = off) (h1 : l1.length = len) :
    (array64 base l0 ⋆ array64 (base + BitVec.ofNat 64 (8 * off)) l1 ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) l2) = array64 base (l0 ++ l1 ++ l2) := by
  rw [array64_append, array64_append]; simp only [List.length_append, h0, h1, sep_assoc]
private theorem array64_focus_ro {base subPtr : BitVec 64} {off len : Nat}
    {xs : List (BitVec 64)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hBd : off + len ≤ xs.length) (hPtr : base + BitVec.ofNat 64 (8 * off) = subPtr)
    (hm : (array64 base xs ⋆ P ⋆ R) m) :
    ∃ (subWs : List (BitVec 64)) (Rsub : Mem 64 → Prop),
      subWs.length = len ∧ (array64 subPtr subWs ⋆ P ⋆ Rsub) m ∧
      (∀ (P' : Mem 64 → Prop) (m' : Mem 64), (array64 subPtr subWs ⋆ P' ⋆ Rsub) m' →
        (array64 base xs ⋆ P' ⋆ R) m') := by
  let Rsub : Mem 64 → Prop :=
    array64 base (xs.take off) ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆ R
  have hsp := array64_slice_split base xs off len hBd
  refine ⟨(xs.drop off).take len, Rsub, len_drop_take hBd, ?_, ?_⟩
  · rw [hsp, hPtr] at hm; exact fperm% [Rsub] hm
  · intro P' m' hm'; rw [hsp, hPtr]; exact fperm% [Rsub] hm'
private theorem array64_focus_slice {base subPtr : BitVec 64} {off len : Nat}
    {xs : List (BitVec 64)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hBd : off + len ≤ xs.length) (hPtr : base + BitVec.ofNat 64 (8 * off) = subPtr)
    (hm : (array64 base xs ⋆ P ⋆ R) m) :
    ∃ (subWs : List (BitVec 64)) (Rsub : Mem 64 → Prop),
      subWs.length = len ∧ (array64 subPtr subWs ⋆ P ⋆ Rsub) m ∧
      (∀ (P' : Mem 64 → Prop) (subWs' : List (BitVec 64)) (m' : Mem 64),
        subWs'.length = len → (array64 subPtr subWs' ⋆ P' ⋆ Rsub) m' →
        ∃ xs' : List (BitVec 64), xs'.length = xs.length ∧ (array64 base xs' ⋆ P' ⋆ R) m') := by
  let pre := xs.take off; let sub := (xs.drop off).take len; let post := xs.drop (off + len)
  let Rsub : Mem 64 → Prop :=
    array64 base pre ⋆ array64 (base + BitVec.ofNat 64 (8 * (off + len))) post ⋆ R
  have hpreL : pre.length = off := List.length_take_of_le (le_of_add_le_left hBd)
  refine ⟨sub, Rsub, len_drop_take hBd, ?_, ?_⟩
  · rw [array64_slice_split base xs off len hBd, hPtr] at hm; exact fperm% [Rsub] hm
  · intro P' sub' m' hsub' hm'
    refine ⟨pre ++ sub' ++ post, len_splice hBd hsub', ?_⟩
    rw [← array64_slice_join base pre sub' post hpreL hsub', hPtr]; exact fperm% [Rsub] hm'

/-! ## 2. `bwen_sc_ar_levinson_durbin_wp` -/
private def ArLdState (aPtr ivPtr rnPtr : BitVec 64) (aLen ivLen : Nat)
    (rws : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ aws ivws : List (BitVec 64),
    aws.length = aLen ∧ ivws.length = ivLen ∧
    (array64 aPtr aws ⋆ array64 ivPtr ivws ⋆ array64 rnPtr rws ⋆ R) m

public theorem bwen_sc_ar_levinson_durbin_wp (Γ : Env) :
    ∀ xs m Q X, bwenScArLevinsonDurbinSpec xs m Q X →
      Func.wp Γ bwen_sc_ar_levinson_durbin_body xs m Q X := by
  rintro ⟨rnPtr, q, aPtr, ivPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  dsimp only [Func.wp, bwen_sc_ar_levinson_durbin_body]; have h8 := bv64_toNat_8
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))
    · ftactic =>
        have hqLe : q.toNat ≤ 8 := Nat.le_of_not_lt (by assumption)
        obtain ⟨rws, aws0, ivws0, R, hm0, hrLen, haLen, hivLen, hQ⟩ :=
          hGood (by assumption) (by assumption) (by assumption) hqLe
        have h0r : 0 < rws.length := Nat.lt_of_lt_of_le (Nat.succ_pos _) hrLen
        have hq65 : q.toNat + 1 ≤ 65 := Nat.le_trans (Nat.succ_le_succ hqLe) (by decide)
        sym =>
          fsteps_nogrp
          · ftactic =>
              fjoin_same
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    floop_inv
                      (inv := fun (_, k, ()) ml =>
                        1 ≤ k.toNat ∧ k.toNat ≤ q.toNat + 1 ∧
                        ArLdState aPtr ivPtr rnPtr aws0.length ivws0.length rws R ml)
                      (μ := fun (_, k, ()) => q.toNat + 1 - k.toNat)
                    · fjump
                      exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _), aws0, _, rfl,
                        by assumption, by fperm⟩
                    · rename_i ml ihk hk1 hkLe hSt; rcases hSt with ⟨aws, ivws, haL, hivL, hml⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hkLeQ : k.toNat ≤ q.toNat := by assumption
                            have hkLtQ1 : k.toNat < q.toNat + 1 := Nat.lt_succ_of_le hkLeQ
                            have hkInc := bv_inc_65 hkLtQ1 hq65
                            have hk65 : k.toNat ≤ 65 := Nat.le_trans hkLe hq65
                            floop_inv
                              (inv := fun (_, j, ()) mj =>
                                mj = ml ∧ 1 ≤ j.toNat ∧ j.toNat ≤ k.toNat)
                              (μ := fun (_, j, ()) => k.toNat - j.toNat)
                            · fjump; exact ⟨rfl, Nat.le_refl 1, hk1⟩
                            · rename_i ihj1 hj1 hjLe
                              sym =>
                                fsteps_nogrp
                                · tactic => exact dec_sub_65 (by assumption) hk65
                                · tactic =>
                                    exact ⟨rfl, inc_ge1_65 (by assumption) hk65,
                                      inc_le_65 (by assumption) hk65⟩
                                · fjoin_same
                                  · fsteps_nogrp
                                    fjoin_same
                                    · fjoin_same
                                      · floop_inv
                                          (inv := fun (j, ()) mj2 =>
                                            j.toNat < k.toNat ∧
                                            ArLdState aPtr ivPtr rnPtr aws0.length ivws0.length
                                              rws R mj2)
                                          (μ := fun (j, ()) => k.toNat - j.toNat)
                                        · fjump; tactic => exact ⟨hk1, aws, ivws, haL, hivL, hml⟩
                                        · ftactic =>
                                            rename_i mj2 ihj2 hjLt hSt2
                                            rcases hSt2 with ⟨aws2, ivws2, haL2, hivL2, hmj2⟩
                                            sym =>
                                              fsteps_nogrp
                                              · tactic => exact dec_sub_65 hjLt hk65
                                              · tactic =>
                                                  refine ⟨(bv_inc_65 hjLt hk65).symm ▸
                                                    by assumption, _, ivws2, ?_, hivL2, by fperm⟩
                                                  exact Eq.trans (by assumption) haL2
                                              · fsteps_nogrp
                                                fjoin_same
                                                · fsteps_nogrp
                                                  · tactic => exact dec_sub hkInc hkLtQ1
                                                  · tactic =>
                                                      refine ⟨inc_ge1 hkInc, inc_le hkInc hkLtQ1,
                                                        _, _, ?_, ?_, by fperm⟩
                                                      · exact Eq.trans (by assumption) haL2
                                                      · exact Eq.trans (by assumption) hivL2
                                                · fsteps_nogrp
                                      · fsteps_nogrp
                                    · fsteps_nogrp
                                  · fsteps_nogrp
                        · tactic => exact hQ true aws ivws ml haL hivL hml
              · sym => fsteps_nogrp
          · tactic => exact hQ false aws0 ivws0 mem rfl rfl hm0

/-! ## 3. `bwen_sc_colored_var_banded_wp` -/

private def ColoredVarState (vPtr tmpPtr fPtr sigPtr rnPtr : BitVec 64)
    (vLen tLen : Nat) (fws sws rws : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ vws tws : List (BitVec 64),
    vws.length = vLen ∧ tws.length = tLen ∧
    (array64 vPtr vws ⋆ array64 tmpPtr tws ⋆ array64 fPtr fws ⋆
      array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ R) m

public theorem bwen_sc_colored_var_banded_wp (Γ : Env) :
    ∀ xs m Q X, bwenScColoredVarBandedSpec xs m Q X →
      Func.wp Γ bwen_sc_colored_var_banded_body xs m Q X := by
  rintro ⟨fPtr, sigPtr, rnPtr, nAndM, vPtr, tmpPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  dsimp only [Func.wp, bwen_sc_colored_var_banded_body]
  have h0 := bv64_toNat_0; have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2; have h32 := bv64_toNat_32
  have hnDef := bv64_and_lo32 nAndM; have hmDef := bv64_ushr32 nAndM
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
    · tactic =>
        have hEq : (nAndM &&& 0xFFFFFFFF#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq]; rfl))))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmDef.symm ▸ by assumption))))))
    · ftactic =>
        have hn1 : 1 ≤ (nAndM &&& 0xFFFFFFFF#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : (nAndM >>> 32#64).toNat ≤ 32 := hmDef.symm ▸ by assumption
        obtain ⟨hnMax, fws, sws, rws, vws0, tws0, R, hm0, hfLen, hsLen, hrLen, hvLen, htLen, hQ⟩ :=
          hGood (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            hn1 hmLe
        dsimp only [bwenMaxDim] at hnMax
        rw [hnDef] at hn1 hnMax hfLen hsLen hrLen hvLen
        rw [hmDef] at hmLe hfLen htLen
        let n : Nat := nAndM.toNat % 2 ^ 32
        let mv : Nat := nAndM.toNat / 2 ^ 32
        let w : Nat := 2 * mv + 1
        have hmShr : (nAndM >>> (32 : Nat)).toNat = mv := bv64_ushr_nat nAndM 32
        have hmLe' : (nAndM >>> (32 : Nat)).toNat ≤ 32 := hmShr.symm ▸ hmLe
        have hwBV : ((2 : BitVec 64) * (nAndM >>> (32 : Nat)) + 1).toNat = w :=
          (mul2_add1_toNat hmLe').trans (by rw [hmShr])
        have hw65 : w ≤ 65 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1
        sym =>
          fsteps_nogrp
          floop_inv
            (inv := fun (i, ()) ml =>
              i.toNat ≤ n ∧
              ColoredVarState vPtr tmpPtr fPtr sigPtr rnPtr vws0.length tws0.length fws sws rws R
                ml)
            (μ := fun (i, ()) => n - i.toNat)
          · fjump; tactic => exact ⟨Nat.zero_le _, vws0, tws0, rfl, rfl, hm0⟩
          · ftactic =>
              rename_i ml ihi hiLe hSt; rcases hSt with ⟨vws, tws, hvL, htL, hml⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < n := by assumption
                    have hiInc := bv_inc_n hiLt hnMax
                    have hrowBd : i.toNat * w + w ≤ fws.length :=
                      Nat.le_trans (mul_succ_le_of_lt hiLt) hfLen
                    have hrowOff : (i * (2 * (nAndM >>> (32 : Nat)) + 1)).toNat = i.toNat * w :=
                      bv_mul_w_eq (Nat.le_trans (Nat.le_of_lt hiLt) hnMax) hwBV hw65
                    let rowPtr : BitVec 64 := fPtr + i * (2 * (nAndM >>> (32 : Nat)) + 1) * 8
                    have hrowPtr : fPtr + BitVec.ofNat 64 (8 * (i.toNat * w)) = rowPtr := by
                      dsimp only [rowPtr]; rw [bv64_mul8_eq _ hrowOff]
                    obtain ⟨rowWs, Rrow, hrowLen, hmlRow, hRowBack⟩ :=
                      array64_focus_ro (P := array64 vPtr vws ⋆ array64 tmpPtr tws ⋆
                        array64 sigPtr sws ⋆ array64 rnPtr rws) hrowBd hrowPtr (fperm% hml)
                    sym =>
                      fjoin_same (fun (j0 : BitVec 64) =>
                        j0.toNat = if mv < i.toNat then i.toNat - mv else 0)
                      · ftactic =>
                          rename_i j0 hj0
                          sym =>
                            fsteps_nogrp
                            fjoin_same (fun (j1 : BitVec 64) =>
                              j1.toNat = min n (i.toNat + mv + 1))
                            · ftactic =>
                                rename_i j1 hj1
                                have hj0Lo : i.toNat ≤ j0.toNat + mv := ite_sub_add_ge hj0
                                have hj0Le1 : j0.toNat ≤ j1.toNat := ite_sub_le_min hj0 hj1 hiLt
                                have hlenEq : (j1 - j0).toNat = j1.toNat - j0.toNat :=
                                  bv64_sub_small hj0Le1
                                have hj1LeN : j1.toNat ≤ n := hj1 ▸ Nat.min_le_left _ _
                                have hj1LeIM : j1.toNat ≤ i.toNat + mv + 1 :=
                                  hj1 ▸ Nat.min_le_right _ _
                                have hlenW : (j1 - j0).toNat ≤ w :=
                                  hlenEq.symm ▸ sub_le_two_mul_add1 hj0Lo hj1LeIM
                                have hlen65 : (j1 - j0).toNat ≤ 65 := Nat.le_trans hlenW hw65
                                have hlenN : (j1 - j0).toNat ≤ n :=
                                  hlenEq.symm ▸ Nat.le_trans (Nat.sub_le _ _) hj1LeN
                                sym =>
                                  fsteps_nogrp
                                  floop_inv
                                    (inv := fun (a, ()) ma =>
                                      a.toNat ≤ (j1 - j0).toNat ∧
                                      ∃ tws1 : List (BitVec 64), tws1.length = tws0.length ∧
                                        (array64 vPtr vws ⋆ array64 tmpPtr tws1 ⋆
                                          array64 rowPtr rowWs ⋆
                                          array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ Rrow) ma)
                                    (μ := fun (a, ()) => (j1 - j0).toNat - a.toNat)
                                  · fjump; tactic => exact ⟨Nat.zero_le _, tws, htL, fperm% hmlRow⟩
                                  · ftactic =>
                                      rename_i ma iha haLe tws1 htL1 hma
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            exact dec_sub_65 (hlenEq.symm ▸ by assumption) hlen65
                                        · tactic =>
                                            refine ⟨inc_le_65 (hlenEq.symm ▸ by assumption) hlen65,
                                              _, ?_, by fperm⟩
                                            exact Eq.trans (by assumption) htL1
                                        · ftactic =>
                                            have hmaFull :
                                                (array64 vPtr vws ⋆ array64 tmpPtr tws1 ⋆
                                                  array64 fPtr fws ⋆ array64 sigPtr sws ⋆
                                                  array64 rnPtr rws ⋆ R) ma :=
                                              fperm% (hRowBack (array64 vPtr vws ⋆
                                                array64 tmpPtr tws1 ⋆ array64 sigPtr sws ⋆
                                                array64 rnPtr rws) ma (fperm% hma))
                                            clear hma
                                            sym =>
                                              floop_inv
                                                (inv := fun (a, _, ()) mb =>
                                                  mb = ma ∧ a.toNat ≤ (j1 - j0).toNat)
                                                (μ := fun (a, _, ()) => (j1 - j0).toNat - a.toNat)
                                              · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                                              · ftactic =>
                                                  rename_i ihb haLe2
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have haLt2 : a.toNat < (j1 - j0).toNat :=
                                                          hlenEq.symm ▸ by assumption
                                                        have haInc := bv_inc_65 haLt2 hlen65
                                                        sym =>
                                                          floop_inv
                                                            (inv := fun (_, bb, ()) mc =>
                                                              mc = ma ∧ a.toNat + 1 ≤ bb.toNat ∧
                                                              bb.toNat ≤ (j1 - j0).toNat)
                                                            (μ := fun (_, bb, ()) =>
                                                              (j1 - j0).toNat - bb.toNat)
                                                          · fjump
                                                            tactic =>
                                                              exact ⟨rfl, haInc ▸ Nat.le_refl _,
                                                                inc_le haInc haLt2⟩
                                                          · ftactic =>
                                                              rename_i ihc hbbLo hbbHi
                                                              sym =>
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    exact dec_sub_65
                                                                      (hlenEq.symm ▸ by assumption)
                                                                      hlen65
                                                                · tactic =>
                                                                    have hbbLt :
                                                                        bb.toNat <
                                                                          (j1 - j0).toNat :=
                                                                      hlenEq.symm ▸ by assumption
                                                                    have hbbInc :=
                                                                      bv_inc_65 hbbLt hlen65
                                                                    exact ⟨rfl,
                                                                      inc_ge hbbInc hbbLo,
                                                                      inc_le hbbInc hbbLt⟩
                                                                · tactic =>
                                                                    exact dec_sub haInc haLt2
                                                                · tactic =>
                                                                    exact ⟨rfl, inc_le haInc haLt2⟩
                                                    · fsteps_nogrp
                                                      fjoin_same
                                                      · fsteps_nogrp
                                                        · tactic => exact dec_sub hiInc hiLt
                                                        · tactic =>
                                                            refine ⟨inc_le hiInc hiLt, _, tws1,
                                                              ?_, htL1, by fperm⟩
                                                            exact Eq.trans (by assumption) hvL
                                                      · fsteps_nogrp
                            · fsteps_nogrp
                              · tactic =>
                                  exact hnDef.trans
                                    (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
                              · tactic =>
                                  have him : (i + (nAndM >>> (32 : Nat)) + 1).toNat =
                                      i.toNat + mv + 1 :=
                                    hmShr ▸ bv_add_add1 (Nat.le_trans (Nat.le_of_lt hiLt) hnMax)
                                      (Nat.le_trans hmLe' (by decide))
                                  exact him.trans (Nat.min_eq_right (by assumption)).symm
                      · fsteps_nogrp
                        · tactic =>
                            rw [bv64_sub_small (hmShr.symm ▸ Nat.le_of_lt (by assumption)),
                              hmShr, ite_eq_left (by assumption)]
                        · tactic =>
                            rw [ite_eq_right (Nat.not_lt_of_ge (by assumption))]; exact h0
                · tactic => exact hQ true vws tws ml hvL htL hml

/-! ## 4. `bwen_sc_compose_filter_wp` -/

private def ComposeState (outPtr kerPtr extPtr : BitVec 64) (oLen : Nat)
    (kws ews : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ ows : List (BitVec 64), ows.length = oLen ∧
    (array64 outPtr ows ⋆ array64 kerPtr kws ⋆
      (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ R) m

private def ComposeExtState (rowPtr kerPtr erowPtr : BitVec 64) (w : Nat)
    (kws erowWs : List (BitVec 64)) (Rext : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ rowWs : List (BitVec 64), rowWs.length = w ∧
    (array64 rowPtr rowWs ⋆ array64 kerPtr kws ⋆ array64 erowPtr erowWs ⋆ Rext) m

private theorem compose_ext_split {rowPtr kerPtr extPtr erowPtr : BitVec 64}
    {w off me : Nat} {rws kws ews : List (BitVec 64)} {Rrow : Mem 64 → Prop} {m : Mem 64}
    (hExtNe : extPtr ≠ 0#64) (hBd : off + me ≤ ews.length)
    (hPtr : extPtr + BitVec.ofNat 64 (8 * off) = erowPtr)
    (hm : (array64 rowPtr rws ⋆ array64 kerPtr kws ⋆
      (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ Rrow) m) :
    ∃ (erowWs : List (BitVec 64)) (Rext : Mem 64 → Prop),
      erowWs.length = me ∧
      (array64 rowPtr rws ⋆ array64 kerPtr kws ⋆ array64 erowPtr erowWs ⋆ Rext) m ∧
      (∀ (rws' : List (BitVec 64)) (m' : Mem 64), rws'.length = w →
        (array64 rowPtr rws' ⋆ array64 kerPtr kws ⋆ array64 erowPtr erowWs ⋆ Rext) m' →
        ComposeState rowPtr kerPtr extPtr w kws ews Rrow m') := by
  rw [ite_eq_right hExtNe] at hm
  obtain ⟨erowWs, Rext, herowL, hmE, hBack⟩ :=
    array64_focus_ro (P := array64 rowPtr rws ⋆ array64 kerPtr kws) hBd hPtr (fperm% hm)
  refine ⟨erowWs, Rext, herowL, fperm% hmE, fun rws' m' hrL' hm' => ⟨rws', hrL', ?_⟩⟩
  rw [ite_eq_right hExtNe]
  exact fperm% (hBack (array64 rowPtr rws' ⋆ array64 kerPtr kws) m' (fperm% hm'))

private theorem compose_ext_left_bd {i t mv me : BitVec 64} {eLen : Nat}
    (hi : i.toNat ≤ 1048576) (ht : t.toNat ≤ 65) (hm : mv.toNat ≤ 32) (hme : me.toNat ≤ 33)
    (hlt : i.toNat + t.toNat < mv.toNat) (heLen : 2 * mv.toNat * me.toNat ≤ eLen) :
    ((i + t) * me).toNat = (i.toNat + t.toNat) * me.toNat ∧
    (i.toNat + t.toNat) * me.toNat + me.toNat ≤ eLen := by
  have heidx : (i + t).toNat = i.toNat + t.toNat :=
    bv64_add_small (Nat.lt_of_le_of_lt (Nat.add_le_add hi ht) (by decide))
  have hmul := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hlt) hm) hme
  have h1 : (i.toNat + t.toNat) * me.toNat + me.toNat ≤ mv.toNat * me.toNat :=
    mul_succ_le_of_lt hlt
  have h2 : mv.toNat * me.toNat ≤ 2 * mv.toNat * me.toNat := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  exact ⟨by rw [bv64_mul_small (heidx.symm ▸ Nat.lt_of_le_of_lt hmul (by decide)), heidx],
    Nat.le_trans h1 (Nat.le_trans h2 heLen)⟩
private theorem compose_ext_right_bd {i t n mv me : BitVec 64} {eLen : Nat}
    (hiLt : i.toNat < n.toNat) (hnMax : n.toNat ≤ 1048576)
    (htLt : t.toNat < 2 * mv.toNat + 1) (hm : mv.toNat ≤ 32) (hme : me.toNat ≤ 33)
    (hge : n.toNat + mv.toNat ≤ i.toNat + t.toNat) (heLen : 2 * mv.toNat * me.toNat ≤ eLen) :
    let rIdx := i.toNat + t.toNat - (n.toNat + mv.toNat)
    ((i + t - (n + mv)) * me).toNat = rIdx * me.toNat ∧
    mv.toNat * me.toNat + rIdx * me.toNat + me.toNat ≤ eLen := by
  intro rIdx
  have htLe : t.toNat ≤ 2 * mv.toNat := Nat.le_of_lt_succ htLt
  have heidx : (i + t).toNat = i.toNat + t.toNat :=
    bv64_add_small (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.le_trans (Nat.le_of_lt hiLt) hnMax)
        (Nat.le_trans htLe (Nat.mul_le_mul_left 2 hm))) (by decide))
  have hnm : (n + mv).toNat = n.toNat + mv.toNat :=
    bv64_add_small (Nat.lt_of_le_of_lt (Nat.add_le_add hnMax hm) (by decide))
  have hltSum : i.toNat + t.toNat < n.toNat + mv.toNat + mv.toNat := by
    have h1 : i.toNat + 1 + t.toNat ≤ n.toNat + 2 * mv.toNat := Nat.add_le_add hiLt htLe
    rw [Nat.two_mul, ← Nat.add_assoc, Nat.add_right_comm] at h1; exact h1
  have hrLt : rIdx < mv.toNat := Nat.sub_lt_left_of_lt_add hge hltSum
  have hrSub : (i + t - (n + mv)).toNat = rIdx := by
    rw [bv64_sub_small (heidx.symm ▸ hnm.symm ▸ hge), heidx, hnm]
  have hmul := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hrLt) hm) hme
  have h1 : rIdx * me.toNat + me.toNat ≤ mv.toNat * me.toNat := mul_succ_le_of_lt hrLt
  have h2 : mv.toNat * me.toNat + mv.toNat * me.toNat = 2 * mv.toNat * me.toNat := by
    rw [Nat.two_mul, Nat.add_mul]
  refine ⟨by rw [bv64_mul_small (hrSub.symm ▸ Nat.lt_of_le_of_lt hmul (by decide)), hrSub], ?_⟩
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left h1 _) (h2.symm ▸ heLen)

private c0_subexpr! composeElseSub from bwen_sc_compose_filter_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzT, to_group 1, entry, body 0]

private theorem compose_else_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {kerPtr extPtr n mv wBV me extR i rowPtr : BitVec 64}
    {J : Tup Cont [[i64]]} {kws ews : List (BitVec 64)} {Rrow : Mem 64 → Prop} {m0 : Mem 64}
    (hnMax : n.toNat ≤ 1048576) (hmLe : mv.toNat ≤ 32)
    (hwBV : wBV.toNat = 2 * mv.toNat + 1)
    (hme : me.toNat = min n.toNat (max (mv.toNat + 1) 2))
    (hmme : (mv * me).toNat = mv.toNat * me.toNat)
    (hextR : extR = extPtr + mv * me * 8)
    (hiLt : i.toNat < n.toNat)
    (hkLen : 2 * mv.toNat + 1 ≤ kws.length)
    (heLen : extPtr ≠ 0#64 → 2 * mv.toNat * min n.toNat (max (mv.toNat + 1) 2) ≤ ews.length)
    (hSt0 : ComposeState rowPtr kerPtr extPtr (2 * mv.toNat + 1) kws ews Rrow m0)
    (hJ : ∀ (t : BitVec 64) (m' : Mem 64),
      ComposeState rowPtr kerPtr extPtr (2 * mv.toNat + 1) kws ews Rrow m' → J.1 (t, ()) m') :
    wp Γ Q X (composeElseSub kerPtr extPtr n mv wBV me extR i rowPtr J) m0 := by
  dsimp only [composeElseSub]
  let w : Nat := 2 * mv.toNat + 1
  have h0 := bv64_toNat_0; have hwBV' : wBV.toNat = w := hwBV
  have hw65 : w ≤ 65 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1
  obtain ⟨_, hmeN, hme33, _, _⟩ :=
    me_bounds (Nat.lt_of_le_of_lt (Nat.zero_le _) hiLt) hmLe hme
  have hme65 : me.toNat ≤ 65 := Nat.le_trans hme33 (by decide)
  sym =>
    floop_inv
      (inv := fun (t, ()) mt =>
        t.toNat ≤ w ∧ ComposeState rowPtr kerPtr extPtr w kws ews Rrow mt)
      (μ := fun (t, ()) => w - t.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
    · ftactic =>
        rename_i mt iht htLe hStt; rcases hStt with ⟨rws, hrL, hmt⟩
        sym =>
          fsteps_nogrp
          · tactic => exact dec_sub_65 (hwBV' ▸ (by assumption : t.toNat < wBV.toNat)) hw65
          · tactic =>
              refine ⟨inc_le_65 (hwBV' ▸ (by assumption : t.toNat < wBV.toNat)) hw65, _, ?_,
                by fperm⟩
              exact Eq.trans (by assumption) hrL
          · floop_inv
              (inv := fun (t, ()) mt2 =>
                t.toNat ≤ w ∧ ComposeState rowPtr kerPtr extPtr w kws ews Rrow mt2)
              (μ := fun (t, ()) => w - t.toNat)
            · fjump; tactic => exact ⟨Nat.zero_le _, rws, hrL, hmt⟩
            · ftactic =>
                rename_i mt2 iht2 htLe2 hStt2; rcases hStt2 with ⟨rws2, hrL2, hmt2⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have htLt : t.toNat < w := hwBV' ▸ (by assumption : t.toNat < wBV.toNat)
                      have htInc := bv_inc_65 htLt hw65
                      have hCur : ComposeState rowPtr kerPtr extPtr w kws ews Rrow mt2 :=
                        ⟨rws2, hrL2, hmt2⟩
                      sym =>
                        fjoin0 (ComposeState rowPtr kerPtr extPtr w kws ews Rrow)
                        · ftactic =>
                            rename_i mT hStT
                            sym =>
                              fsteps_nogrp
                              · tactic => exact dec_sub htInc htLt
                              · tactic => exact ⟨inc_le htInc htLt, hStT⟩
                        · fsteps_nogrp
                          · -- `eidx < m`
                            fjoin0 (ComposeState rowPtr kerPtr extPtr w kws ews Rrow)
                            · ftactic =>
                                rename_i mT hStT
                                sym => fsteps_nogrp; tactic => exact hStT
                            · fsteps_nogrp
                              · ftactic =>
                                  have hExtNe : extPtr ≠ 0#64 := by assumption
                                  obtain ⟨heOff, heBd⟩ := compose_ext_left_bd
                                    (Nat.le_trans (Nat.le_of_lt hiLt) hnMax)
                                    (Nat.le_trans (Nat.le_of_lt htLt) hw65) hmLe hme33
                                    (by assumption) (hme.symm ▸ heLen hExtNe)
                                  let erowPtr := extPtr + (i + t) * me * 8
                                  have herowPtr :
                                      extPtr + BitVec.ofNat 64
                                        (8 * ((i.toNat + t.toNat) * me.toNat)) = erowPtr := by
                                    dsimp only [erowPtr]; rw [bv64_mul8_eq _ heOff]
                                  obtain ⟨erowWs, Rext, herowL, hmtE, hExtBack⟩ :=
                                    compose_ext_split (w := w) hExtNe heBd herowPtr hmt2
                                  sym =>
                                    fsteps_nogrp
                                    floop_inv
                                      (inv := fun (c, ()) mc =>
                                        c.toNat ≤ me.toNat ∧
                                        ComposeExtState rowPtr kerPtr erowPtr w kws erowWs Rext mc)
                                      (μ := fun (c, ()) => me.toNat - c.toNat)
                                    · fjump
                                      tactic => exact ⟨Nat.zero_le _, rws2, hrL2, hmtE⟩
                                    · ftactic =>
                                        rename_i mc ihc hcLe hStc
                                        rcases hStc with ⟨rwsC, hrLC, hmc⟩
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hcLt : c.toNat < me.toNat := by assumption
                                              have hcInc := bv_inc_65 hcLt hme65
                                              sym =>
                                                fjoin0 (ComposeExtState rowPtr kerPtr erowPtr w kws
                                                  erowWs Rext)
                                                · ftactic =>
                                                    rename_i m' hS
                                                    sym =>
                                                      fsteps_nogrp
                                                      · tactic => exact dec_sub hcInc hcLt
                                                      · tactic => exact ⟨inc_le hcInc hcLt, hS⟩
                                                · fsteps_nogrp
                                                  tactic =>
                                                    refine ⟨_, ?_, by fperm⟩
                                                    exact Eq.trans (by assumption) hrLC
                                          · tactic => exact hExtBack rwsC mc hrLC hmc
                              · tactic => exact hCur
                          · -- `¬(eidx < m)`
                            fjoin0 (ComposeState rowPtr kerPtr extPtr w kws ews Rrow)
                            · ftactic =>
                                rename_i mT hStT
                                sym => fsteps_nogrp; tactic => exact hStT
                            · fsteps_nogrp
                              · -- `eidx >= n + m`
                                fjoin0 (ComposeState rowPtr kerPtr extPtr w kws ews Rrow)
                                · ftactic =>
                                    rename_i mT hStT
                                    sym => fsteps_nogrp; tactic => exact hStT
                                · fsteps_nogrp
                                  · ftactic =>
                                      have hExtNe : extPtr ≠ 0#64 := by assumption
                                      let rIdx := i.toNat + t.toNat - (n.toNat + mv.toNat)
                                      obtain ⟨hrOff, heBd⟩ := compose_ext_right_bd
                                        hiLt hnMax htLt hmLe hme33 (by assumption)
                                        (hme.symm ▸ heLen hExtNe)
                                      let totOff := mv.toNat * me.toNat + rIdx * me.toNat
                                      let erowPtr := extR + (i + t - (n + mv)) * me * 8
                                      have herowPtr :
                                          extPtr + BitVec.ofNat 64 (8 * totOff) = erowPtr := by
                                        dsimp only [erowPtr, totOff]; rw [hextR]
                                        exact (bv64_add_mul8_eq extPtr (mv * me)
                                          ((i + t - (n + mv)) * me) hmme hrOff).symm
                                      obtain ⟨erowWs, Rext, herowL, hmtE, hExtBack⟩ :=
                                        compose_ext_split (w := w) hExtNe heBd herowPtr hmt2
                                      sym =>
                                        fsteps_nogrp
                                        floop_inv
                                          (inv := fun (c, ()) mc =>
                                            c.toNat ≤ me.toNat ∧
                                            ComposeExtState rowPtr kerPtr erowPtr w kws erowWs
                                              Rext mc)
                                          (μ := fun (c, ()) => me.toNat - c.toNat)
                                        · fjump
                                          tactic => exact ⟨Nat.zero_le _, rws2, hrL2, hmtE⟩
                                        · ftactic =>
                                            rename_i mc ihc hcLe hStc
                                            rcases hStc with ⟨rwsC, hrLC, hmc⟩
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hcLt : c.toNat < me.toNat := by assumption
                                                  have hcInc := bv_inc_65 hcLt hme65
                                                  sym =>
                                                    fjoin0 (ComposeExtState rowPtr kerPtr erowPtr w
                                                      kws erowWs Rext)
                                                    · ftactic =>
                                                        rename_i m' hS
                                                        sym =>
                                                          fsteps_nogrp
                                                          · tactic => exact dec_sub hcInc hcLt
                                                          · tactic => exact ⟨inc_le hcInc hcLt, hS⟩
                                                    · fsteps_nogrp
                                                      tactic =>
                                                        refine ⟨_, ?_, by fperm⟩
                                                        exact Eq.trans (by assumption) hrLC
                                              · tactic => exact hExtBack rwsC mc hrLC hmc
                                  · tactic => exact hCur
                              · -- interior `eidx`
                                fsteps_nogrp
                                fjoin0 (ComposeState rowPtr kerPtr extPtr w kws ews Rrow)
                                · ftactic =>
                                    rename_i mT hStT
                                    sym => fsteps_nogrp; tactic => exact hStT
                                · fsteps_nogrp
                                  tactic =>
                                    refine ⟨_, ?_, by fperm⟩; exact Eq.trans (by assumption) hrL2
                  · tactic => exact hJ t mt2 ⟨rws2, hrL2, hmt2⟩

public theorem bwen_sc_compose_filter_wp (Γ : Env) :
    ∀ xs m Q X, bwenScComposeFilterSpec xs m Q X →
      Func.wp Γ bwen_sc_compose_filter_body xs m Q X := by
  rintro ⟨kerPtr, extPtr, n, mv, outPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  dsimp only [Func.wp, bwen_sc_compose_filter_body]
  have h0 := bv64_toNat_0; have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2; have h32 := bv64_toNat_32
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))
    · ftactic =>
        have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : mv.toNat ≤ 32 := Nat.le_of_not_lt (by assumption)
        obtain ⟨hnMax, kws, ews, ows0, R, hm0, hkLen, heLen, hoLen, hQ⟩ :=
          hGood (by assumption) (by assumption) hn1 hmLe
        dsimp only [bwenMaxDim] at hnMax
        let w : Nat := 2 * mv.toNat + 1
        have hwBV : ((2 : BitVec 64) * mv + 1).toNat = w := mul2_add1_toNat hmLe
        have hw65 : w ≤ 65 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1
        sym =>
          fsteps_nogrp
          fjoin_same (fun (mx : BitVec 64) => mx.toNat = max (mv.toNat + 1) 2)
          · ftactic =>
              rename_i mx hmx
              sym =>
                fjoin_same (fun (me : BitVec 64) =>
                  me.toNat = min n.toNat (max (mv.toNat + 1) 2))
                · ftactic =>
                    rename_i me hme
                    obtain ⟨hme1, hmeN, hme33, hmmeLe, hmme⟩ := me_bounds hn1 hmLe hme
                    sym =>
                      fsteps_nogrp
                      floop_inv
                        (inv := fun (i, ()) ml =>
                          i.toNat ≤ n.toNat ∧
                          ComposeState outPtr kerPtr extPtr ows0.length kws ews R ml)
                        (μ := fun (i, ()) => n.toNat - i.toNat)
                      · fjump; tactic => exact ⟨Nat.zero_le _, ows0, rfl, hm0⟩
                      · ftactic =>
                          rename_i ml ihi hiLe hSt; rcases hSt with ⟨ows, hoL, hml⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hiLt : i.toNat < n.toNat := by assumption
                                have hiInc := bv_inc_n hiLt hnMax
                                have hrowBd : i.toNat * w + w ≤ ows.length :=
                                  Nat.le_trans (mul_succ_le_of_lt hiLt) (hoL.symm ▸ hoLen)
                                have hrowOff : (i * (2 * mv + 1)).toNat = i.toNat * w :=
                                  bv_mul_w_eq (Nat.le_trans (Nat.le_of_lt hiLt) hnMax) hwBV hw65
                                let rowPtr : BitVec 64 := outPtr + i * (2 * mv + 1) * 8
                                have hrowPtr : outPtr + BitVec.ofNat 64 (8 * (i.toNat * w)) =
                                    rowPtr := by
                                  dsimp only [rowPtr]; rw [bv64_mul8_eq _ hrowOff]
                                let Pker : Mem 64 → Prop :=
                                  array64 kerPtr kws ⋆
                                    (if extPtr = 0#64 then emp else array64 extPtr ews)
                                obtain ⟨row0, Rrow, hrow0L, hmlRow, hRowBack⟩ :=
                                  array64_focus_slice (P := Pker) hrowBd hrowPtr (fperm% [Pker] hml)
                                have hRowInit :
                                    ComposeState rowPtr kerPtr extPtr w kws ews Rrow ml :=
                                  ⟨row0, hrow0L, fperm% [Pker] hmlRow⟩
                                have hRowExit : ∀ m',
                                    ComposeState rowPtr kerPtr extPtr w kws ews Rrow m' →
                                    ComposeState outPtr kerPtr extPtr ows0.length kws ews R m' := by
                                  rintro m' ⟨rws, hrL, hm'⟩
                                  obtain ⟨ows', hoL', hmO⟩ :=
                                    hRowBack Pker rws m' hrL (fperm% [Pker] hm')
                                  exact ⟨ows', hoL'.trans hoL, fperm% [Pker] hmO⟩
                                clear hml
                                sym =>
                                  fjoin (fun (_, ()) m' =>
                                    ComposeState rowPtr kerPtr extPtr w kws ews Rrow m')
                                  · ftactic =>
                                      rename_i m1 hSt1
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact dec_sub hiInc hiLt
                                        · tactic => exact ⟨inc_le hiInc hiLt, hRowExit m1 hSt1⟩
                                  · fjoin0 (ComposeState rowPtr kerPtr extPtr w kws ews Rrow)
                                    · ftactic =>
                                        rename_i hJ1 _ mE hStE
                                        exact compose_else_wp hnMax hmLe hwBV hme hmme rfl hiLt
                                          hkLen heLen hStE fun t m' h => hJ1 (t, ()) m' h
                                    · fsteps_nogrp
                                      · floop_inv
                                          (inv := fun (t, ()) mt =>
                                            t.toNat ≤ w ∧
                                            ComposeState rowPtr kerPtr extPtr w kws ews Rrow mt)
                                          (μ := fun (t, ()) => w - t.toNat)
                                        · fjump; tactic => exact ⟨Nat.zero_le _, hRowInit⟩
                                        · ftactic =>
                                            rename_i mt iht htLe hStt
                                            rcases hStt with ⟨rws, hrL, hmt⟩
                                            sym =>
                                              fsteps_nogrp
                                              · tactic => exact dec_sub_65 (by assumption) hw65
                                              · tactic =>
                                                  refine ⟨inc_le_65 (by assumption) hw65,
                                                    _, ?_, by fperm⟩
                                                  exact Eq.trans (by assumption) hrL
                                              · tactic => exact ⟨rws, hrL, hmt⟩
                                      · tactic => exact hRowInit
                                      · tactic => exact hRowInit
                            · tactic => exact hQ true ows ml hoL hml
                · fsteps_nogrp
                  · tactic =>
                      exact (Nat.min_eq_left (Nat.le_of_lt (hmx ▸ by assumption))).symm
                  · tactic =>
                      exact hmx.trans
                        (Nat.min_eq_right (hmx ▸ Nat.le_of_not_lt (by assumption))).symm
          · fsteps_nogrp
            · tactic => exact max_m1_2_left hmLe (by assumption)
            · tactic => exact max_m1_2_right (by assumption)

/-! ## 5. `bwen_sc_build_edge_extrap_wp` -/

private theorem array64_split4_64 (p : BitVec 64) (xs : List (BitVec 64)) (h : 256 ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take 64) ⋆
        array64 (p + 512#64) ((xs.drop 64).take 64) ⋆
        array64 (p + 1024#64) ((xs.drop 128).take 64) ⋆
        array64 (p + 1536#64) ((xs.drop 192).take 64) ⋆
        array64 (p + 2048#64) (xs.drop 256)) := by
  rw [array64_split_at p xs 64 (Nat.le_trans (by decide) h),
    array64_split_add p (xs.drop 64) 64 64
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide) h)),
    List.drop_drop,
    array64_split_add p (xs.drop 128) 128 64
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (Nat.le_trans (by decide) h)),
    List.drop_drop,
    array64_split_add p (xs.drop 192) 192 64
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h),
    List.drop_drop]
  change (array64 p (xs.take 64) ⋆
      (array64 (p + 512#64) ((xs.drop 64).take 64) ⋆
        (array64 (p + 1024#64) ((xs.drop 128).take 64) ⋆
          (array64 (p + 1536#64) ((xs.drop 192).take 64) ⋆
            array64 (p + 2048#64) (xs.drop 256))))) = _
  sep_perm

private theorem array64_join4_64 (p : BitVec 64) (s0 s1 s2 s3 s4 : List (BitVec 64))
    (h0 : s0.length = 64) (h1 : s1.length = 64) (h2 : s2.length = 64) (h3 : s3.length = 64) :
    (array64 p s0 ⋆ array64 (p + 512#64) s1 ⋆ array64 (p + 1024#64) s2 ⋆
      array64 (p + 1536#64) s3 ⋆ array64 (p + 2048#64) s4) =
      array64 p (s0 ++ s1 ++ s2 ++ s3 ++ s4) := by
  rw [array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, h3, sep_assoc]

private theorem len_join4_64 {xs s0 s1 s2 s3 : List (BitVec 64)} (h : 256 ≤ xs.length)
    (h0 : s0.length = 64) (h1 : s1.length = 64) (h2 : s2.length = 64) (h3 : s3.length = 64) :
    (s0 ++ s1 ++ s2 ++ s3 ++ xs.drop 256).length = xs.length := by
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    h0, h1, h2, h3, List.length_drop]
  exact Nat.add_sub_of_le h

private def EdgeState (outPtr scrPtr gridPtr : BitVec 64) (oLen : Nat)
    (gws : List (BitVec 64)) (Rscr : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ ows ge gt ew uu : List (BitVec 64),
    ows.length = oLen ∧ ge.length = 64 ∧ gt.length = 64 ∧ ew.length = 64 ∧ uu.length = 64 ∧
    (array64 outPtr ows ⋆ array64 scrPtr ge ⋆ array64 (scrPtr + 512#64) gt ⋆
      array64 (scrPtr + 1024#64) ew ⋆ array64 (scrPtr + 1536#64) uu ⋆
      (if gridPtr = 0#64 then emp else array64 gridPtr gws) ⋆ Rscr) m

private c0_subexpr! edgeLoopSub from bwen_sc_build_edge_extrap_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1]

private theorem edge_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    {gridPtr n mv outPtr scrPtr me g0l dl gn1 dr : BitVec 64}
    {oLen : Nat} {gws : List (BitVec 64)} {Rscr : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ n.toNat) (_hnMax : n.toNat ≤ 1048576)
    (_hm1 : 1 ≤ mv.toNat) (hmLe : mv.toNat ≤ 32)
    (hme : me.toNat = min n.toNat (max (mv.toNat + 1) 2))
    (hgLen : gridPtr ≠ 0#64 → gws.length = n.toNat)
    (hoLen : 2 * mv.toNat * min n.toNat (max (mv.toNat + 1) 2) ≤ oLen)
    (hSt0 : EdgeState outPtr scrPtr gridPtr oLen gws Rscr m0)
    (hQ : ∀ m', EdgeState outPtr scrPtr gridPtr oLen gws Rscr m' → Q (true, ()) m') :
    wp Γ Q X (edgeLoopSub gridPtr n mv outPtr scrPtr me
      (scrPtr + 512#64) (scrPtr + 1024#64) (scrPtr + 1536#64) g0l dl gn1 dr) m0 := by
  dsimp only [edgeLoopSub]
  have h0 := bv64_toNat_0; have h2 := bv64_toNat_2
  obtain ⟨hme1, hmeN, hme33, hmmeLe, hmme⟩ := me_bounds hn1 hmLe hme
  have hme65 : me.toNat ≤ 65 := Nat.le_trans hme33 (by decide)
  have hm65 : mv.toNat ≤ 65 := Nat.le_trans hmLe (by decide)
  let sLen : Nat := mv.toNat * me.toNat
  have h2sLen : 2 * sLen ≤ oLen := by dsimp only [sLen]; rw [hme, ← Nat.mul_assoc]; exact hoLen
  sym =>
    floop_inv
      (inv := fun (side, ()) ml =>
        side.toNat ≤ 2 ∧ EdgeState outPtr scrPtr gridPtr oLen gws Rscr ml)
      (μ := fun (side, ()) => 2 - side.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, hSt0⟩
    · ftactic =>
        rename_i ml ihs hsideLe hSt
        rcases hSt with ⟨ows, ge0, gt0, ew0, uu0, hoL, hgeL, hgtL, hewL, huuL, hml⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsideLt : side.toNat < 2 := by assumption
              have hsideInc := bv_inc_65 hsideLt (by decide)
              have hsOff : (side * (mv * me)).toNat = side.toNat * sLen :=
                (bv64_mul_small (hmme.symm ▸ Nat.lt_of_le_of_lt
                  (Nat.mul_le_mul (Nat.le_of_lt hsideLt) hmmeLe) (by decide))).trans
                  (by rw [hmme])
              have hsBd : side.toNat * sLen + sLen ≤ ows.length :=
                Nat.le_trans (mul_succ_le_of_lt hsideLt) (hoL.symm ▸ h2sLen)
              let outPtrS : BitVec 64 := outPtr + side * (mv * me) * 8
              have houtPtrS : outPtr + BitVec.ofNat 64 (8 * (side.toNat * sLen)) = outPtrS := by
                dsimp only [outPtrS]; rw [bv64_mul8_eq _ hsOff]
              let Pscr (ge gt ew uu : List (BitVec 64)) : Mem 64 → Prop :=
                array64 scrPtr ge ⋆ array64 (scrPtr + 512#64) gt ⋆ array64 (scrPtr + 1024#64) ew ⋆
                  array64 (scrPtr + 1536#64) uu ⋆
                  (if gridPtr = 0#64 then emp else array64 gridPtr gws)
              obtain ⟨curO, Rside, hcurOL, hmlSide, hSideBack⟩ :=
                array64_focus_slice (P := Pscr ge0 gt0 ew0 uu0) hsBd houtPtrS (fperm% [Pscr] hml)
              have hSideInit : EdgeState outPtrS scrPtr gridPtr sLen gws Rside ml :=
                ⟨curO, ge0, gt0, ew0, uu0, hcurOL, hgeL, hgtL, hewL, huuL, fperm% [Pscr] hmlSide⟩
              have hSideExit : ∀ m', EdgeState outPtrS scrPtr gridPtr sLen gws Rside m' →
                  EdgeState outPtr scrPtr gridPtr oLen gws Rscr m' := by
                rintro m' ⟨owsS, ge', gt', ew', uu', hsL, h1, h2, h3, h4, hm'⟩
                obtain ⟨ows', hoL', hmO⟩ :=
                  hSideBack (Pscr ge' gt' ew' uu') owsS m' hsL (fperm% [Pscr] hm')
                exact ⟨ows', ge', gt', ew', uu', hoL'.trans hoL, h1, h2, h3, h4, fperm% [Pscr] hmO⟩
              clear hml
              sym =>
                fsteps_nogrp
                floop_inv
                  (inv := fun (j, ()) mj =>
                    j.toNat ≤ me.toNat ∧ EdgeState outPtrS scrPtr gridPtr sLen gws Rside mj)
                  (μ := fun (j, ()) => me.toNat - j.toNat)
                · fjump
                  tactic => exact ⟨Nat.zero_le _, hSideInit⟩
                · ftactic =>
                    rename_i mj ihj hjLe hStj
                    rcases hStj with ⟨owsS, ge, gt, ew, uu, hsL, hge, hgt, hew, huu, hmj⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hjLt : j.toNat < me.toNat := by assumption
                          have hjInc := bv_inc_65 hjLt hme65
                          sym =>
                            fcall hSinCos; rename_i sc _
                            fsteps_nogrp
                            fjoin_same
                            · fjoin0 (EdgeState outPtrS scrPtr gridPtr sLen gws Rside)
                              · ftactic =>
                                  rename_i m1 hSt1
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => exact dec_sub hjInc hjLt
                                    · tactic => exact ⟨inc_le hjInc hjLt, hSt1⟩
                              · fsteps_nogrp
                                · fjoin_same
                                  · fsteps_nogrp
                                    tactic =>
                                      refine ⟨owsS, _, gt, _, uu, hsL, ?_, hgt, ?_, huu, by fperm⟩
                                      · exact Eq.trans (by assumption) hge
                                      · exact Eq.trans (by assumption) hew
                                  · fsteps_nogrp
                                    ftactic =>
                                      have hGL := hgLen (by assumption)
                                      rw [ite_eq_right (by assumption)] at hmj; sym => fsteps_nogrp
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps_nogrp
                                    tactic =>
                                      refine ⟨owsS, _, gt, _, uu, hsL, ?_, hgt, ?_, huu, by fperm⟩
                                      · exact Eq.trans (by assumption) hge
                                      · exact Eq.trans (by assumption) hew
                                  · fsteps_nogrp
                                    ftactic =>
                                      have hGL := hgLen (by assumption)
                                      rw [ite_eq_right (by assumption)] at hmj; sym => fsteps_nogrp
                            · fsteps_nogrp
                      · -- Loop 2: `while (r < m)` fill `gt[r]`
                        floop_inv
                          (inv := fun (r, ()) mr =>
                            r.toNat ≤ mv.toNat ∧
                            EdgeState outPtrS scrPtr gridPtr sLen gws Rside mr)
                          (μ := fun (r, ()) => mv.toNat - r.toNat)
                        · fjump
                          tactic => exact ⟨Nat.zero_le _, owsS, ge, gt, ew, uu, hsL, hge, hgt, hew,
                            huu, hmj⟩
                        · ftactic =>
                            rename_i mr ihr hrLe hStr
                            rcases hStr with ⟨owsS2, ge2, gt2, ew2, uu2, hsL2, hge2, hgt2, hew2,
                              huu2, hmr⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hrLt : r.toNat < mv.toNat := by assumption
                                  have hrInc := bv_inc_65 hrLt hm65
                                  sym =>
                                    fjoin_same
                                    · fsteps_nogrp
                                      · tactic => exact dec_sub hrInc hrLt
                                      · tactic =>
                                          refine ⟨inc_le hrInc hrLt, owsS2, ge2, _, ew2, uu2,
                                            hsL2, hge2, ?_, hew2, huu2, by fperm⟩
                                          exact Eq.trans (by assumption) hgt2
                                    · fsteps_nogrp
                              · -- Loop 3 (`scale`), Loop 4 (`sw/su/suu`), Loop 5/6 (`out`)
                                fsteps_nogrp
                                floop_inv
                                  (inv := fun (j, _, ()) ms => ms = mr ∧ j.toNat ≤ me.toNat)
                                  (μ := fun (j, _, ()) => me.toNat - j.toNat)
                                · fjump
                                  tactic => exact ⟨rfl, Nat.zero_le _⟩
                                · ftactic =>
                                    rename_i ihsc hjLe3
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hjLt3 : j.toNat < me.toNat := by assumption
                                          have hjInc := bv_inc_65 hjLt3 hme65
                                          sym =>
                                            fjoin_same
                                            · fsteps_nogrp
                                              · tactic => exact dec_sub hjInc hjLt3
                                              · tactic => exact ⟨rfl, inc_le hjInc hjLt3⟩
                                            · fsteps_nogrp
                                      · -- Loop 4: `uu[j]`, `sw`, `su`, `suu`
                                        floop_inv
                                          (inv := fun (j, _, _, _, ()) mu =>
                                            j.toNat ≤ me.toNat ∧
                                            EdgeState outPtrS scrPtr gridPtr sLen gws Rside mu)
                                          (μ := fun (j, _, _, _, ()) => me.toNat - j.toNat)
                                        · fjump
                                          tactic =>
                                            exact ⟨Nat.zero_le _, owsS2, ge2, gt2, ew2, uu2, hsL2,
                                              hge2, hgt2, hew2, huu2, hmr⟩
                                        · ftactic =>
                                            rename_i mu ihu hjLe4 hStu
                                            rcases hStu with ⟨owsS3, ge3, gt3, ew3, uu3, hsL3, hge3,
                                              hgt3, hew3, huu3, hmu⟩
                                            sym =>
                                              fsteps_nogrp
                                              · tactic => exact dec_sub_65 (by assumption) hme65
                                              · tactic =>
                                                  refine ⟨inc_le_65 (by assumption) hme65, owsS3,
                                                    ge3, gt3, ew3, _, hsL3, hge3, hgt3, hew3, ?_,
                                                    by fperm⟩
                                                  exact Eq.trans (by assumption) huu3
                                              · -- Loop 5: `while (r < m)`
                                                fsteps_nogrp
                                                floop_inv
                                                  (inv := fun (_, r5, ()) mo =>
                                                    r5.toNat ≤ mv.toNat ∧
                                                    EdgeState outPtrS scrPtr gridPtr sLen gws
                                                      Rside mo)
                                                  (μ := fun (_, r5, ()) => mv.toNat - r5.toNat)
                                                · fjump
                                                  tactic =>
                                                    exact ⟨Nat.zero_le _, owsS3, ge3, gt3, ew3, uu3,
                                                      hsL3, hge3, hgt3, hew3, huu3, hmu⟩
                                                · ftactic =>
                                                    rename_i mo iho hrLe5 hSto
                                                    rcases hSto with ⟨owsS4, ge4, gt4, ew4, uu4,
                                                      hsL4, hge4, hgt4, hew4, huu4, hmo⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hrLt5 : r5.toNat < mv.toNat :=
                                                            by assumption
                                                          have hrInc := bv_inc_65 hrLt5 hm65
                                                          have hrMeBd : r5.toNat * me.toNat +
                                                              me.toNat ≤ sLen :=
                                                            mul_succ_le_of_lt hrLt5
                                                          sym =>
                                                            floop_inv
                                                              (inv := fun (j, ()) mj5 =>
                                                                j.toNat ≤ me.toNat ∧
                                                                EdgeState outPtrS scrPtr gridPtr
                                                                  sLen gws Rside mj5)
                                                              (μ := fun (j, ()) =>
                                                                me.toNat - j.toNat)
                                                            · fjump
                                                              tactic =>
                                                                exact ⟨Nat.zero_le _, owsS4, ge4,
                                                                  gt4, ew4, uu4, hsL4, hge4, hgt4,
                                                                  hew4, huu4, hmo⟩
                                                            · ftactic =>
                                                                rename_i mj5 ihj5 hjLe5 hStj5
                                                                rcases hStj5 with ⟨owsS5, ge5, gt5,
                                                                  ew5, uu5, hsL5, hge5, hgt5, hew5,
                                                                  huu5, hmj5⟩
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      have hjLt5 : j.toNat <
                                                                          me.toNat := by assumption
                                                                      have hjInc :=
                                                                        bv_inc_65 hjLt5 hme65
                                                                      sym =>
                                                                        fjoin0 (EdgeState outPtrS
                                                                          scrPtr gridPtr sLen gws
                                                                          Rside)
                                                                        · ftactic =>
                                                                            rename_i m' hS
                                                                            sym =>
                                                                              fsteps_nogrp
                                                                              · tactic =>
                                                                                  exact dec_sub
                                                                                    hjInc hjLt5
                                                                              · tactic =>
                                                                                  exact ⟨inc_le
                                                                                    hjInc hjLt5, hS⟩
                                                                        · fsteps_nogrp
                                                                          · fjoin_same
                                                                            · fsteps_nogrp
                                                                              tactic =>
                                                                                refine ⟨_, ge5, gt5,
                                                                                  ew5, uu5, ?_,
                                                                                  hge5, hgt5, hew5,
                                                                                  huu5, by fperm⟩
                                                                                exact Eq.trans
                                                                                  (by assumption)
                                                                                  hsL5
                                                                            · fsteps_nogrp
                                                                          · tactic =>
                                                                              refine ⟨_, ge5, gt5,
                                                                                ew5, uu5, ?_, hge5,
                                                                                hgt5, hew5, huu5,
                                                                                by fperm⟩
                                                                              exact Eq.trans
                                                                                (by assumption) hsL5
                                                                  · tactic =>
                                                                      exact dec_sub hrInc hrLt5
                                                                  · tactic =>
                                                                      exact ⟨inc_le hrInc hrLt5,
                                                                        owsS5, ge5, gt5, ew5, uu5,
                                                                        hsL5, hge5, hgt5, hew5,
                                                                        huu5, hmj5⟩
                                                      · tactic => exact dec_sub hsideInc hsideLt
                                                      · tactic =>
                                                          exact ⟨inc_le hsideInc hsideLt,
                                                            hSideExit mo ⟨owsS4, ge4, gt4, ew4, uu4,
                                                              hsL4, hge4, hgt4, hew4, huu4, hmo⟩⟩
          · tactic =>
              exact ⟨ows, ge0, gt0, ew0, uu0, hoL, hgeL, hgtL, hewL, huuL, hml⟩

public theorem bwen_sc_build_edge_extrap_wp (Γ : Env)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec) :
    ∀ xs m Q X, bwenScBuildEdgeExtrapSpec xs m Q X →
      Func.wp Γ bwen_sc_build_edge_extrap_body xs m Q X := by
  rintro ⟨gridPtr, n, mv, outPtr, scrPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  dsimp only [Func.wp, bwen_sc_build_edge_extrap_body]
  have h0 := bv64_toNat_0; have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2; have h32 := bv64_toNat_32
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))
    · tactic =>
        obtain ⟨_, _, ows0, sws0, _, hm0, _, _, _, hQ⟩ :=
          hGood (by assumption) (by assumption) (bv64_toNat_ne_zero (by assumption))
            (Nat.le_of_not_lt (by assumption))
        exact hQ true ows0 sws0 mem rfl rfl hm0
    · ftactic =>
        have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : mv.toNat ≤ 32 := Nat.le_of_not_lt (by assumption)
        have hm1 : 1 ≤ mv.toNat := bv64_toNat_ne_zero (by assumption)
        obtain ⟨hnMax, gws, ows0, sws0, R, hm0, hgLen, hoLen, hsLen, hQ⟩ :=
          hGood (by assumption) (by assumption) hn1 hmLe
        dsimp only [bwenMaxDim] at hnMax
        sym =>
          fjoin_same (fun (mx : BitVec 64) => mx.toNat = max (mv.toNat + 1) 2)
          · ftactic =>
              rename_i mx hmx
              sym =>
                fjoin_same (fun (me : BitVec 64) =>
                  me.toNat = min n.toNat (max (mv.toNat + 1) 2))
                · ftactic =>
                    rename_i me hme
                    sym =>
                      fsteps_nogrp
                      fjoin_same
                      · fjoin_same
                        · fjoin_same
                          · fjoin_same
                            · fjoin_same
                              · fjoin_same
                                · ftactic =>
                                    let restWs := sws0.drop 256
                                    let Rscr : Mem 64 → Prop :=
                                      array64 (scrPtr + 2048#64) restWs ⋆ R
                                    have hSsplit := array64_split4_64 scrPtr sws0 hsLen
                                    have hSt0 :
                                        EdgeState outPtr scrPtr gridPtr ows0.length gws
                                          Rscr mem := by
                                      refine ⟨ows0, sws0.take 64, (sws0.drop 64).take 64,
                                        (sws0.drop 128).take 64, (sws0.drop 192).take 64, rfl,
                                        List.length_take_of_le (Nat.le_trans (by decide) hsLen),
                                        len_drop_take (Nat.le_trans (by decide) hsLen),
                                        len_drop_take (Nat.le_trans (by decide) hsLen),
                                        len_drop_take hsLen, ?_⟩
                                      rw [hSsplit] at hm0; exact fperm% [Rscr] hm0
                                    exact edge_loop_wp hSinCos hn1 hnMax hm1 hmLe hme hgLen
                                      hoLen hSt0 fun m' hSt' => by
                                        rcases hSt' with ⟨ows', ge', gt', ew', uu', hoL',
                                          h0L, h1L, h2L, h3L, hm'⟩
                                        refine hQ true ows' (ge' ++ gt' ++ ew' ++ uu' ++
                                          restWs) m' hoL' (len_join4_64 hsLen h0L h1L h2L h3L) ?_
                                        rw [← array64_join4_64 scrPtr ge' gt' ew' uu' restWs
                                          h0L h1L h2L h3L]
                                        exact fperm% [Rscr] hm'
                                · fsteps_nogrp
                              · fjoin0_same
                                · fsteps_nogrp
                                · fsteps_nogrp
                                  ftactic =>
                                    have hGL := hgLen (by assumption)
                                    rw [ite_eq_right (by assumption)] at hm0; sym => fsteps_nogrp
                            · fsteps_nogrp
                              ftactic =>
                                have hGL := hgLen (by assumption)
                                rw [ite_eq_right (by assumption)] at hm0; sym => fsteps_nogrp
                          · fsteps_nogrp
                        · fsteps_nogrp
                          ftactic =>
                            have hGL := hgLen (by assumption)
                            rw [ite_eq_right (by assumption)] at hm0; sym => fsteps_nogrp
                      · fsteps_nogrp
                        ftactic =>
                          have hGL := hgLen (by assumption)
                          rw [ite_eq_right (by assumption)] at hm0; sym => fsteps_nogrp
                · fsteps_nogrp
                  · tactic =>
                      exact (Nat.min_eq_left (Nat.le_of_lt (hmx ▸ by assumption))).symm
                  · tactic =>
                      exact hmx.trans
                        (Nat.min_eq_right (hmx ▸ Nat.le_of_not_lt (by assumption))).symm
          · fsteps_nogrp
            · tactic => exact max_m1_2_left hmLe (by assumption)
            · tactic => exact max_m1_2_right (by assumption)

/-! ## 6. Re-exported WP Proofs from `BuilderFilter2` -/

public theorem bwen_sc_cap_sigma_and_spikes_wp (Γ : Env)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec) :
    ∀ xs m Q X, bwenScCapSigmaAndSpikesSpec xs m Q X →
      Func.wp Γ bwen_sc_cap_sigma_and_spikes_body xs m Q X :=
  BuilderFilter2.bwen_sc_cap_sigma_and_spikes_wp Γ hSort

public theorem bwen_sc_form_normal_and_chol_wp (Γ : Env) :
    ∀ xs m Q X, bwenScFormNormalAndCholSpec xs m Q X →
      Func.wp Γ bwen_sc_form_normal_and_chol_body xs m Q X :=
  BuilderFilter2.bwen_sc_form_normal_and_chol_wp Γ

#assert_std3 bwen_sc_build_edge_extrap_wp
#assert_std3 bwen_sc_compose_filter_wp
#assert_std3 bwen_sc_colored_var_banded_wp
#assert_std3 bwen_sc_ar_levinson_durbin_wp
#assert_std3 bwen_sc_cap_sigma_and_spikes_wp
#assert_std3 bwen_sc_form_normal_and_chol_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter
