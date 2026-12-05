/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_watch`
(`Proofs.Definition.kissat_def_kitten_watch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def WatchKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4224 + 11 * mv ∨
      (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
      4224 + 47 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem watchKeep_set {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} (k : Nat)
    {x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat val)
    (hmv : mv.toNat ≤ 8192) (hk_bd : k = 11 ∨ k = 13 ∨ k = 21 ∨ k = 45)
    (hx : x.toNat < 8 * mv.toNat) (hx45 : k = 45 → x.toNat < 2 * mv.toNat)
    (hk : WatchKeep scr0 mv.toNat scra) :
    WatchKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun idx hi hor => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ idx := by
    rw [fa1_k6_off_add mv x hmv (by rcases hk_bd with rfl | rfl | rfl | rfl <;> decide) (by omega)]
    rcases hk_bd with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have := hx45 rfl; omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 idx hi hor

/-- FrameCalc WP soundness proof of `kissat_def_kitten_watch` against `defKittenWatchSpec`. -/
public theorem kissat_def_kitten_watch_wp (Γ : Env) :
    ∀ a m Q X, defKittenWatchSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_body a m Q X := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  let mv := scr[4214]'h4214
  have hmv_eq : (scr[fkhMaxV]?.getD 0#32) = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_watch_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        have hcid_lt : cid.toNat < 4 * mv.toNat := by
          have hmc : (mv <<< 2#32).toNat = 4 * mv.toNat := fa1_bv32_shl2 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 2#32).toNat ≤ cid.toNat := by assumption
          change ¬ (mv <<< 2#32).toNat ≤ cid.toNat at hnot
          omega
        have hl0_lt : l0.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 1#32).toNat ≤ l0.toNat := by assumption
          change ¬ (mv <<< 1#32).toNat ≤ l0.toNat at hnot
          omega
        have hl1_lt : l1.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 1#32).toNat ≤ l1.toNat := by assumption
          change ¬ (mv <<< 1#32).toNat ≤ l1.toNat at hnot
          omega
        have hmc8 : ((mv <<< 2#32) <<< 1#32).toNat = 8 * mv.toNat := by
          rw [fa1_bv32_shl1 (by rw [fa1_bv32_shl2 (by omega)]; omega), fa1_bv32_shl2 (by omega)]
          omega
        have hw0_n : (cid <<< 1#32).toNat = 2 * cid.toNat := fa1_bv32_shl1 (by omega)
        have hw1_n : ((cid <<< 1#32) ||| 1#32).toNat = 2 * cid.toNat + 1 :=
          fa1_bv32_shl1_or1 (by omega)
        have hw0_lt : (cid <<< 1#32).toNat < 8 * mv.toNat := by rw [hw0_n]; omega
        have hw1_lt : ((cid <<< 1#32) ||| 1#32).toNat < 8 * mv.toNat := by rw [hw1_n]; omega
        have ht_bound : ∀ (lst : List (BitVec 32)) (l : BitVec 32),
            l.toNat < 2 * mv.toNat → lst.length = scr.length →
            ∀ (h1 : (4224#32 + 45#32 * mv + l).toNat < lst.length)
              (h2 : (4224 + 45 % 2 ^ 32 * mv.toNat + l.toNat) % 2 ^ 32 < lst.length),
            ¬ ((mv <<< 2#32) <<< 1#32).toNat ≤
              (lst[(4224 + 45 % 2 ^ 32 * mv.toNat + l.toNat) % 2 ^ 32]'h2).toNat →
            (lst[(4224#32 + 45#32 * mv + l).toNat]'h1).toNat < 8 * mv.toNat := by
          intro lst l hl hlen h1 h2 hnot
          have hidx : (4224 + 45 % 2 ^ 32 * mv.toNat + l.toNat) % 2 ^ 32 =
              (4224#32 + 45#32 * mv + l).toNat := by
            rw [fa1_k6_off_add mv l hmv_hi (by decide) (by omega)]
            apply Nat.mod_eq_of_lt; omega
          rw [hmc8] at hnot
          have hget : lst[(4224 + 45 % 2 ^ 32 * mv.toNat + l.toNat) % 2 ^ 32]'h2 =
              lst[(4224#32 + 45#32 * mv + l).toNat]'h1 := by
            rw [← Option.some_inj, ← List.getElem?_eq_getElem h2, hidx,
              List.getElem?_eq_getElem h1]
          rw [hget] at hnot
          omega
        have hwb0 : (4224#32 + 21#32 * mv + (cid <<< 1#32)).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega), hw0_n]; omega
        have hwn0 : (4224#32 + 13#32 * mv + (cid <<< 1#32)).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega), hw0_n]; omega
        have hwt0 : (4224#32 + 45#32 * mv + l0).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega)]; omega
        have hwh0 : (4224#32 + 11#32 * mv + l0).toNat < scr.length := by
          rw [fa1_k6_off_add mv _ hmv_hi (by decide) (by omega)]; omega
        let wInv : Mem 64 → Prop := fun mj => ∃ scrj : List (BitVec 32),
          WatchKeep scr mv.toNat scrj ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun bf => (bf, ())) (fun _ => True)
          (fun _ bf _ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join0 wInv ?_ ?_
                · rintro _ m1 ⟨scr1, hk1, hm1⟩
                  have hl1_len : scr1.length = scr.length := hk1.1
                  have hwb1 : (4224#32 + 21#32 * mv + (cid <<< 1#32 ||| 1#32)).toNat <
                      scr1.length := by
                    rw [hl1_len, fa1_k6_off_add mv _ hmv_hi (by decide) (by omega), hw1_n]; omega
                  have hwn1 : (4224#32 + 13#32 * mv + (cid <<< 1#32 ||| 1#32)).toNat <
                      scr1.length := by
                    rw [hl1_len, fa1_k6_off_add mv _ hmv_hi (by decide) (by omega), hw1_n]; omega
                  have hwt1 : (4224#32 + 45#32 * mv + l1).toNat < scr1.length := by
                    rw [hl1_len, fa1_k6_off_add mv _ hmv_hi (by decide) (by omega)]; omega
                  have hwh1 : (4224#32 + 11#32 * mv + l1).toNat < scr1.length := by
                    rw [hl1_len, fa1_k6_off_add mv _ hmv_hi (by decide) (by omega)]; omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join0 wInv ?_ ?_
                      · rintro _ m2 ⟨scr2, hk2, hm2⟩
                        have hl2_len : scr2.length = scr.length := hk2.1
                        sym =>
                          fsteps
                          ftactic =>
                            have hkf := watchKeep_set 45 (by assumption) hmv_hi
                              (Or.inr (Or.inr (Or.inr rfl))) (by omega) (fun _ => hl1_lt) hk2
                            refine hQ _ _ hkf.1 (fun idx hi hor => ?_) (by framecalc)
                            rw [hmv_eq] at hor; exact hkf.2 idx hi hor
                      · intro J1 hJ1
                        sym =>
                          fsteps
                          · ftactic =>
                              refine ⟨_, watchKeep_set 11 (by assumption) hmv_hi (Or.inl rfl)
                                (by omega) (fun h => absurd h (by decide)) ?_, by framecalc⟩
                              refine watchKeep_set 13 (by assumption) hmv_hi (Or.inr (Or.inl rfl))
                                hw1_lt (fun h => absurd h (by decide)) ?_
                              refine watchKeep_set 21 (by assumption) hmv_hi
                                (Or.inr (Or.inr (Or.inl rfl))) hw1_lt
                                (fun h => absurd h (by decide)) ?_
                              exact watchKeep_set 45 (by assumption) hmv_hi
                                (Or.inr (Or.inr (Or.inr rfl))) (by omega) (fun _ => hl0_lt) hk1
                          · ftactic =>
                              refine ⟨_, watchKeep_set 13 (by assumption) hmv_hi
                                (Or.inr (Or.inl rfl))
                                (ht_bound _ l1 hl1_lt (by omega) _ _ (by assumption))
                                (fun h => absurd h (by decide)) ?_, by framecalc⟩
                              refine watchKeep_set 13 (by assumption) hmv_hi (Or.inr (Or.inl rfl))
                                hw1_lt (fun h => absurd h (by decide)) ?_
                              refine watchKeep_set 21 (by assumption) hmv_hi
                                (Or.inr (Or.inr (Or.inl rfl))) hw1_lt
                                (fun h => absurd h (by decide)) ?_
                              exact watchKeep_set 45 (by assumption) hmv_hi
                                (Or.inr (Or.inr (Or.inr rfl))) (by omega) (fun _ => hl0_lt) hk1
                · intro J0 hJ0
                  sym =>
                    fsteps
                    · ftactic =>
                        refine ⟨_, watchKeep_set 11 (by assumption) hmv_hi (Or.inl rfl)
                          (by omega) (fun h => absurd h (by decide)) ?_, by framecalc⟩
                        refine watchKeep_set 13 (by assumption) hmv_hi (Or.inr (Or.inl rfl))
                          hw0_lt (fun h => absurd h (by decide)) ?_
                        exact watchKeep_set 21 (by assumption) hmv_hi
                          (Or.inr (Or.inr (Or.inl rfl))) hw0_lt
                          (fun h => absurd h (by decide)) ⟨rfl, fun _ _ _ => rfl⟩
                    · ftactic =>
                        refine ⟨_, watchKeep_set 13 (by assumption) hmv_hi
                          (Or.inr (Or.inl rfl))
                          (ht_bound _ l0 hl0_lt (by omega) _ _ (by assumption))
                          (fun h => absurd h (by decide)) ?_, by framecalc⟩
                        refine watchKeep_set 13 (by assumption) hmv_hi (Or.inr (Or.inl rfl))
                          hw0_lt (fun h => absurd h (by decide)) ?_
                        exact watchKeep_set 21 (by assumption) hmv_hi
                          (Or.inr (Or.inr (Or.inl rfl))) hw0_lt
                          (fun h => absurd h (by decide)) ⟨rfl, fun _ _ _ => rfl⟩)
          (fun Jb hJb => by
            sym =>
              fsteps
              all_goals ftactic => trivial)

end LeanQbe.T.Examples.Kissat.Proofs.Definition