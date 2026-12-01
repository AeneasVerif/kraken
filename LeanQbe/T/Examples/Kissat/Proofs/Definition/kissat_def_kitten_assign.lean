/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_assign`
(`Proofs.Definition.kissat_def_kitten_assign`)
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

private def AssignKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
    (idx < 4224 ∨ 4224 + 2 * mv ≤ idx) →
    (idx < 4224 + 5 * mv ∨ 4224 + 7 * mv ≤ idx) →
    (idx < 4224 + 9 * mv ∨ 4224 + 11 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem assignKeep_eq_hdr {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {val : BitVec 32} (heq : scr' = scra.set idx val)
    (hidx : idx = fkhTrlEnd ∨ idx = fkhUnass ∨ idx = 16788 / 4 ∨ idx = 16792 / 4)
    (hk : AssignKeep scr0 mv scra) :
    AssignKeep scr0 mv scr' :=
  heq ▸ ⟨by simp [hk.1], fun i hi h97 h98 ha hb hc => by
    rw [List.getElem?_set_ne (by
      unfold fkhTrlEnd at h97 hidx; unfold fkhUnass at h98 hidx
      rcases hidx with rfl | rfl | rfl | rfl <;> omega)]
    exact hk.2 i hi h97 h98 ha hb hc⟩

private theorem assignKeep_eq_arr {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32}
    {k : Nat} {x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat val)
    (hmv : mv.toNat ≤ 8192) (hk_bd : k = 0 ∨ k = 1 ∨ k = 5 ∨ k = 6 ∨ k = 9)
    (hx : k = 9 → x.toNat < 2 * mv.toNat) (hx1 : k ≠ 9 → x.toNat < mv.toNat)
    (hk : AssignKeep scr0 mv.toNat scra) :
    AssignKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun i hi h97 h98 ha hb hc => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ i := by
    have hx_bd : x.toNat < 2 * mv.toNat := by
      rcases hk_bd with rfl | rfl | rfl | rfl | rfl
      · have := hx1 (by decide); omega
      · have := hx1 (by decide); omega
      · have := hx1 (by decide); omega
      · have := hx1 (by decide); omega
      · exact hx rfl
    rw [fa1_k6_off_add mv x hmv (by rcases hk_bd with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by omega)]
    rcases hk_bd with rfl | rfl | rfl | rfl | rfl
    · have := hx1 (by decide); omega
    · have := hx1 (by decide); omega
    · have := hx1 (by decide); omega
    · have := hx1 (by decide); omega
    · have := hx rfl; omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 i hi h97 h98 ha hb hc

private theorem assignKeep_eq_v {scr0 scra scr' : List (BitVec 32)} {mv x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + x).toNat val) (hmv : mv.toNat ≤ 8192)
    (hx : x.toNat < mv.toNat) (hk : AssignKeep scr0 mv.toNat scra) :
    AssignKeep scr0 mv.toNat scr' := by
  have heq' : scr' = scra.set (4224#32 + BitVec.ofNat 32 0 * mv + x).toNat val := by
    simpa using heq
  exact assignKeep_eq_arr heq' hmv (k := 0) (Or.inl rfl) (fun h => absurd h (by decide))
    (fun _ => hx) hk

private theorem assignKeep_eq_rsn {scr0 scra scr' : List (BitVec 32)} {mv x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + mv + x).toNat val) (hmv : mv.toNat ≤ 8192)
    (hx : x.toNat < mv.toNat) (hk : AssignKeep scr0 mv.toNat scra) :
    AssignKeep scr0 mv.toNat scr' := by
  have heq' : scr' = scra.set (4224#32 + BitVec.ofNat 32 1 * mv + x).toNat val := by
    simpa using heq
  exact assignKeep_eq_arr heq' hmv (k := 1) (Or.inr (Or.inl rfl))
    (fun h => absurd h (by decide)) (fun _ => hx) hk

/-- FrameCalc WP soundness proof of `kissat_def_kitten_assign` against `defKittenAssignSpec`. -/
public theorem kissat_def_kitten_assign_wp (Γ : Env) :
    ∀ a m Q X, defKittenAssignSpec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_body a m Q X := by
  rintro ⟨hp, lit, rsn_cid, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4197 : 4197 < scr.length := by omega
  let mv := scr[4214]'h4214
  let te := scr[4197]'h4197
  have hmv_eq : (scr[fkhMaxV]?.getD 0#32) = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ _ _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_assign_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ (scr[16856 / 4] <<< 1#32).toNat ≤ lit.toNat := by assumption
          change ¬ (mv <<< 1#32).toNat ≤ lit.toNat at hnot; omega
        have hte_lt : te.toNat < mv.toNat := by
          have hnot : ¬ scr[16856 / 4].toNat ≤ scr[16788 / 4].toNat := by assumption
          change ¬ mv.toNat ≤ te.toNat at hnot; omega
        let v := lit >>> 1#32
        have hv_n : v.toNat = lit.toNat / 2 := fa1_bv32_lshr1 lit
        have hv_lt : v.toNat < mv.toNat := by omega
        have hln_lt : (lit ^^^ 1#32).toNat < 2 * mv.toNat := fa1_bv32_xor1_lt lit hlit_lt
        have hv1_n : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat =
            4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat :=
          fa1_k6_off_add mv (lit ^^^ 1#32) (k := 9) hmv_hi (by decide) (by omega)
        have hlv_n : (4224#32 + 0#32 * mv + v).toNat = 4224 + 0 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 0) hmv_hi (by decide) (by omega)
        have hrs_n : (4224#32 + 1#32 * mv + v).toNat = 4224 + 1 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 1) hmv_hi (by decide) (by omega)
        have htr_n : (4224#32 + 5#32 * mv + te).toNat = 4224 + 5 * mv.toNat + te.toNat :=
          fa1_k6_off_add mv te (k := 5) hmv_hi (by decide) (by omega)
        have hfl_n : (4224#32 + 6#32 * mv + v).toNat = 4224 + 6 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 6) hmv_hi (by decide) (by omega)
        have hv1_lt : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat < scr.length := by
          rw [hv1_n]; omega
        have hlv_lt : (4224#32 + v).toNat < scr.length := by
          have : 4224#32 + v = 4224#32 + 0#32 * mv + v := by simp
          rw [this, hlv_n]; omega
        have hrs_lt : (4224#32 + mv + v).toNat < scr.length := by
          have : 4224#32 + mv + v = 4224#32 + 1#32 * mv + v := by simp
          rw [this, hrs_n]; omega
        have htr_lt : (4224#32 + 5#32 * mv + te).toNat < scr.length := by
          rw [htr_n]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0
              (fun mj => ∃ scrj : List (BitVec 32),
                AssignKeep scr mv.toNat scrj ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
              ?_ ?_
            · rintro _ mj ⟨scrj, hkj, hmj⟩
              have hlj : scrj.length = scr.length := hkj.1
              have hfl_lt : (4224#32 + 6#32 * mv + v).toNat < scrj.length := by
                rw [hlj, hfl_n]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                    (fun nfl => (nfl, ())) (fun _ => True) ?_ ?_
                  · intro _ nfl _
                    sym =>
                      fsteps
                      ftactic =>
                        have hkeep : AssignKeep scr mv.toNat _ :=
                          assignKeep_eq_arr (k := 6) (by assumption) hmv_hi
                            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                            (fun h => absurd h (by decide)) (fun _ => hv_lt) hkj
                        refine hQ _ _ hkeep.1 (fun idx hi h97 h98 ha hb hc' => ?_)
                          (by framecalc)
                        rw [hmv_eq] at ha hb hc'
                        exact hkeep.2 idx hi h97 h98 ha hb hc'
                  · intro Jf hJf
                    sym =>
                      fsteps
                      all_goals ftactic => trivial
            · intro J0 hJ0
              sym =>
                fsteps
                · ftactic =>
                    refine ⟨_, ?_, by framecalc⟩
                    refine assignKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inr rfl))) ?_
                    refine assignKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inl rfl))) ?_
                    refine assignKeep_eq_arr (k := 5) (by assumption) hmv_hi
                      (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide))
                      (fun _ => hte_lt) ?_
                    refine assignKeep_eq_rsn (by assumption) hmv_hi hv_lt ?_
                    refine assignKeep_eq_v (by assumption) hmv_hi hv_lt ?_
                    refine assignKeep_eq_arr (k := 9) (by assumption) hmv_hi
                      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ => hln_lt)
                      (fun h => absurd rfl h) ?_
                    refine assignKeep_eq_arr (k := 9) (by assumption) hmv_hi
                      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ => hlit_lt)
                      (fun h => absurd rfl h) ?_
                    exact ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩
                · ftactic =>
                    refine ⟨_, ?_, by framecalc⟩
                    refine assignKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inl rfl))) ?_
                    refine assignKeep_eq_arr (k := 5) (by assumption) hmv_hi
                      (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide))
                      (fun _ => hte_lt) ?_
                    refine assignKeep_eq_rsn (by assumption) hmv_hi hv_lt ?_
                    refine assignKeep_eq_v (by assumption) hmv_hi hv_lt ?_
                    refine assignKeep_eq_arr (k := 9) (by assumption) hmv_hi
                      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ => hln_lt)
                      (fun h => absurd rfl h) ?_
                    refine assignKeep_eq_arr (k := 9) (by assumption) hmv_hi
                      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ => hlit_lt)
                      (fun h => absurd rfl h) ?_
                    exact ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition