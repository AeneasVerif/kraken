/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_backtrack`
(`Proofs.Definition.kissat_def_kitten_backtrack`)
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

private def BtKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
      (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem btKeep_eq_hdr {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {val : BitVec 32} (heq : scr' = scra.set idx val)
    (hidx : (4195 ≤ idx ∧ idx < 4199) ∨ idx = 16808 / 4 ∨
      idx = 16788 / 4 ∨ idx = 16780 / 4 ∨ idx = 16784 / 4 ∨ idx = 16792 / 4)
    (hk : BtKeep scr0 mv scra) :
    BtKeep scr0 mv scr' :=
  heq ▸ ⟨by simp [hk.1], fun i hi hor => by
    rw [List.getElem?_set_ne
      (by rcases hidx with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl <;> omega)]
    exact hk.2 i hi hor⟩

private theorem btKeep_eq_arr {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} {k : Nat}
    {x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat val)
    (hmv : mv.toNat ≤ 8192) (hk_bd : k = 0 ∨ k = 1 ∨ k = 9)
    (hx : k = 9 → x.toNat < 2 * mv.toNat) (hx1 : k ≠ 9 → x.toNat < mv.toNat)
    (hk : BtKeep scr0 mv.toNat scra) :
    BtKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun i hi hor => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ i := by
    have hx_bd : x.toNat < 2 * mv.toNat := by
      rcases hk_bd with rfl | rfl | rfl
      · have := hx1 (by decide); omega
      · have := hx1 (by decide); omega
      · exact hx rfl
    rw [fa1_k6_off_add mv x hmv (by rcases hk_bd with rfl | rfl | rfl <;> decide) (by omega)]
    rcases hk_bd with rfl | rfl | rfl
    · have := hx1 (by decide); omega
    · have := hx1 (by decide); omega
    · have := hx rfl; omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 i hi hor

private theorem btKeep_eq_v {scr0 scra scr' : List (BitVec 32)} {mv x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + x).toNat val) (hmv : mv.toNat ≤ 8192)
    (hx : x.toNat < mv.toNat) (hk : BtKeep scr0 mv.toNat scra) :
    BtKeep scr0 mv.toNat scr' := by
  have heq' : scr' = scra.set (4224#32 + BitVec.ofNat 32 0 * mv + x).toNat val := by
    simpa using heq
  exact btKeep_eq_arr heq' hmv (k := 0) (Or.inl rfl) (fun h => absurd h (by decide))
    (fun _ => hx) hk

private theorem btKeep_eq_rsn {scr0 scra scr' : List (BitVec 32)} {mv x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + mv + x).toNat val) (hmv : mv.toNat ≤ 8192)
    (hx : x.toNat < mv.toNat) (hk : BtKeep scr0 mv.toNat scra) :
    BtKeep scr0 mv.toNat scr' := by
  have heq' : scr' = scra.set (4224#32 + BitVec.ofNat 32 1 * mv + x).toNat val := by
    simpa using heq
  exact btKeep_eq_arr heq' hmv (k := 1) (Or.inr (Or.inl rfl))
    (fun h => absurd h (by decide)) (fun _ => hx) hk

/-- FrameCalc WP soundness proof of `kissat_def_kitten_backtrack` against
`defKittenBacktrackSpec`. -/
public theorem kissat_def_kitten_backtrack_wp (Γ : Env) :
    ∀ a m Q X, defKittenBacktrackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_body a m Q X := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4192 : 4192 < scr.length := by omega
  let mv := scr[4214]'h4214
  let nv := scr[4192]'h4192
  have hmv_eq : (scr[fkhMaxV]?.getD 0#32) = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_backtrack_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic =>
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ scr[16856 / 4].toNat < scr[16768 / 4].toNat := by assumption
          change ¬ mv.toNat < nv.toNat at hnot; omega
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun te => (te, ())) (fun te => te.toNat ≤ mv.toNat)
          (fun _ te0 hte0 => by
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_break_group (brkTs := [i32]) (lpTs := [i32])
                  (fun (te, ()) me => ∃ scre : List (BitVec 32), BtKeep scr mv.toNat scre ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me)
                  (fun rem (te, ()) ml => ∃ scrl : List (BitVec 32), te.toNat ≤ mv.toNat ∧
                    rem = te.toNat ∧ BtKeep scr mv.toNat scrl ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
                  (fun _ ⟨te, ⟨⟩⟩ me ⟨scre, hke, hme⟩ => by
                    have hle : scre.length = scr.length := hke.1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join0
                          (fun mf => ∃ scrf : List (BitVec 32), BtKeep scr mv.toNat scrf ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf)
                          (fun _ mf ⟨scrf, hbf, hmf⟩ => by
                            sym =>
                              fsteps
                              ftactic =>
                                refine hQ scrf mf hbf.1 (fun idx hi hor => ?_) hmf
                                rw [hmv_eq] at hor; exact hbf.2 idx hi hor)
                          (fun J0 hJ0 => by
                            sym =>
                              fsteps
                              · ftactic =>
                                  refine ⟨_, ?_, by framecalc⟩
                                  refine btKeep_eq_hdr (by assumption)
                                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_
                                  refine btKeep_eq_hdr (by assumption)
                                    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_
                                  exact btKeep_eq_hdr (by assumption)
                                    (Or.inr (Or.inr (Or.inl rfl))) hke
                              · ftactic =>
                                  refine ⟨_, ?_, by framecalc⟩
                                  refine btKeep_eq_hdr (by assumption)
                                    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_
                                  exact btKeep_eq_hdr (by assumption)
                                    (Or.inr (Or.inr (Or.inl rfl))) hke))
                  (fun Je Lt rem ⟨te, ⟨⟩⟩ ml hJe hLt ⟨scrl, hte_le, hrem, hkl, hml⟩ => by
                    subst hrem
                    have hll : scrl.length = scr.length := hkl.1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨scrl, hkl, hml⟩
                      · ftactic => exact ⟨scrl, hkl, hml⟩
                      · ftactic =>
                          have hte_pos : 0 < te.toNat := by assumption
                          have hte1 : (te - 1#32).toNat = te.toNat - 1 := fa1_bv32_sub1 hte_pos
                          have htr0 : (4224#32 + 5#32 * mv + te).toNat =
                              4224 + 5 * mv.toNat + te.toNat :=
                            fa1_k6_off_add mv te (k := 5) hmv_hi (by decide) (by omega)
                          have htr_n : (4224#32 + 5#32 * mv + te - 1#32).toNat =
                              4224 + 5 * mv.toNat + te.toNat - 1 := by
                            rw [fa1_bv32_sub1 (by omega), htr0]
                          have htr_lt : (4224#32 + 5#32 * mv + te - 1#32).toNat < scrl.length := by
                            rw [hll, htr_n]; omega
                          let lit := scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt
                          let v := lit >>> 1#32
                          have hv_n : v.toNat = lit.toNat / 2 := fa1_bv32_lshr1 lit
                          have hv_lt : v.toNat < nv.toNat := by
                            have hnot : ¬ scr[16768 / 4].toNat ≤
                                (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
                                  (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32] >>>
                                  1#32).toNat := by
                              assumption
                            have hidx : (2 ^ 32 - 1 % 2 ^ 32 +
                                  (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32 =
                                (4224#32 + 5#32 * mv + te - 1#32).toNat := by
                              rw [htr_n]; omega
                            have hget : scrl[(2 ^ 32 - 1 % 2 ^ 32 +
                                  (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
                                    rw [hidx]; exact htr_lt) = lit := by
                              rw [← Option.some_inj,
                                ← List.getElem?_eq_getElem (by rw [hidx]; exact htr_lt),
                                hidx, List.getElem?_eq_getElem htr_lt]
                            rw [hget] at hnot
                            change ¬ nv.toNat ≤ v.toNat at hnot; omega
                          have hlit_lt : lit.toNat < 2 * mv.toNat := by omega
                          have hln_lt : (lit ^^^ 1#32).toNat < 2 * mv.toNat :=
                            fa1_bv32_xor1_lt lit hlit_lt
                          have hlv_n : (4224#32 + v).toNat = 4224 + v.toNat := by
                            have := fa1_k6_off_add mv v (k := 0) hmv_hi (by decide) (by omega)
                            simpa using this
                          have hrs_n : (4224#32 + mv + v).toNat =
                              4224 + mv.toNat + v.toNat := by
                            have := fa1_k6_off_add mv v (k := 1) hmv_hi (by decide) (by omega)
                            simpa using this
                          have hv0_n : (4224#32 + 9#32 * mv + lit).toNat =
                              4224 + 9 * mv.toNat + lit.toNat :=
                            fa1_k6_off_add mv lit (k := 9) hmv_hi (by decide) (by omega)
                          have hv1_n : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat =
                              4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat :=
                            fa1_k6_off_add mv (lit ^^^ 1#32) (k := 9)
                              hmv_hi (by decide) (by omega)
                          have hlv_lt : (4224#32 + v).toNat < scrl.length := by
                            rw [hll, hlv_n]; omega
                          have hrs_lt : (4224#32 + mv + v).toNat < scrl.length := by
                            rw [hll, hrs_n]; omega
                          have hv0_lt : (4224#32 + 9#32 * mv + lit).toNat < scrl.length := by
                            rw [hll, hv0_n]; omega
                          have hv1_lt : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat <
                              scrl.length := by rw [hll, hv1_n]; omega
                          have h4202_lt : 16808 / 4 < scrl.length := by rw [hll]; omega
                          have hqsv_n : (4224#32 + 4#32 * mv + v).toNat =
                              4224 + 4 * mv.toNat + v.toNat :=
                            fa1_k6_off_add mv v (k := 4) hmv_hi (by decide) (by omega)
                          have hqsv_lt : (4224#32 + 4#32 * mv + v).toNat < scrl.length := by
                            rw [hll, hqsv_n]; omega
                          have hqs_ok : ∀ qs : BitVec 32, qs.toNat < nv.toNat →
                              (4224#32 + 4#32 * mv + qs).toNat < scrl.length := fun qs hqs => by
                            rw [hll, fa1_k6_off_add mv qs (k := 4) hmv_hi (by decide) (by omega)]
                            omega
                          let invBt : Mem 64 → Prop := fun m' =>
                            ∃ scr' : List (BitVec 32), BtKeep scr mv.toNat scr' ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m'
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hk5 : BtKeep scr mv.toNat _ :=
                                btKeep_eq_hdr (by assumption)
                                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                                  (btKeep_eq_rsn (by assumption) hmv_hi
                                    (Nat.lt_of_lt_of_le hv_lt hnv_le)
                                    (btKeep_eq_v (by assumption) hmv_hi
                                      (Nat.lt_of_lt_of_le hv_lt hnv_le)
                                      (btKeep_eq_arr (k := 9) (by assumption) hmv_hi
                                        (Or.inr (Or.inr rfl)) (fun _ => hln_lt)
                                        (fun h => absurd rfl h)
                                        (btKeep_eq_arr (k := 9) (by assumption) hmv_hi
                                          (Or.inr (Or.inr rfl)) (fun _ => hlit_lt)
                                          (fun h => absurd rfl h) hkl))))
                              refine wp_join0 invBt
                                (fun _ m' ⟨scr', hk', hm'⟩ => by
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact hLt (te - 1#32).toNat (te - 1#32, ()) m' (by omega)
                                        ⟨scr', by omega, rfl, hk', hm'⟩)
                                (fun _ _ => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join0 invBt
                                        (fun _ m' ⟨scr', hk', hm'⟩ => by
                                          have h4202' : 4202 < scr'.length := by rw [hk'.1]; omega
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              exact ⟨_, btKeep_eq_hdr (by assumption)
                                                (Or.inr (Or.inl rfl)) hk', by framecalc⟩)
                                        (fun _ _ => by
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact ⟨_, hk5, by framecalc⟩
                                            · ftactic => exact ⟨_, hk5, by framecalc⟩
                                            · ftactic => exact ⟨_, hk5, by framecalc⟩))
                      · ftactic => exact ⟨scrl, hkl, hml⟩)
                  (fun _ Lt _ hLt => by
                    sym =>
                      fsteps
                      ftactic =>
                        exact hLt te0.toNat (te0, ()) m
                          ⟨scr, hte0, rfl, ⟨rfl, fun _ _ _ => rfl⟩, hm⟩))
          (fun Jt hJt => by
            sym =>
              fsteps
              · ftactic => exact Nat.le_refl _
              · ftactic =>
                  have hnot : ¬ mv.toNat < scr[16788 / 4].toNat := by assumption
                  exact Nat.le_of_not_lt hnot)

end LeanQbe.T.Examples.Kissat.Proofs.Definition