/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropLoop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_propagate` (`Proofs.Definition.*`)

Provides both:
- `kissat_def_kitten_propagate_wp_framed` over any `Fr : Fa1Frame` (used by `ShimFa1`)
- `kissat_def_kitten_propagate_wp` against `defKittenPropagateSpec`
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

/-- Framed FrameCalc WP soundness proof of `kissat_def_kitten_propagate` parameterized by
`Fr : Fa1Frame`. -/
public theorem kissat_def_kitten_propagate_wp_framed (Γ : Env) (Fr : Fa1Frame)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr)) :
    ∀ a m Q X, fa1KittenPropagateSpecWith Fr a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok, hFr, hm0, hQ⟩
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have hmv_lo : 256 ≤ (scr0[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr0[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 45 * (scr0[fkhMaxV]?.getD 0#32).toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤
      scr0.length := fidK6BufOk_fit hok
  have hcap_lt : scr0.length < 2 ^ 30 := fidK6BufOk_len_lt hok
  have hnc_le : (scr0[fkhNc]?.getD 0#32).toNat ≤ 4 * (scr0[fkhMaxV]?.getD 0#32).toNat :=
    fidK6BufOk_nc_le hok
  have h4214 : 4214 < scr0.length := by unfold fkhMaxV at *; omega
  have h4192 : 4192 < scr0.length := by omega
  have h4193 : 4193 < scr0.length := by omega
  have h4207 : 4207 < scr0.length := by omega
  have h4196 : 4196 < scr0.length := by omega
  let mv := scr0[4214]'h4214
  let nv := scr0[4192]'h4192
  let nc := scr0[4193]'h4193
  let acap := scr0[4207]'h4207
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hac_eq : scr0[fkhAcap]?.getD 0#32 = acap := by
    unfold fkhAcap; rw [List.getElem?_eq_getElem h4207, Option.getD_some]
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := by
    unfold fkhNc; rw [List.getElem?_eq_getElem h4193, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le
  rw [hac_eq] at hfit
  rw [hnc_eq] at hnc_le
  have hbge : 4224 + 45 * mv.toNat ≤ scr0.length := by omega
  have hret_noop : Q (4294967295#32, ()) m0 :=
    hQ 4294967295#32 scr0 m0 hok rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hm0
  have hq_ret : ∀ r (scrb : List (BitVec 32)) mb, FidPropKeep scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (r, ()) mb := by
    intro r scrb mb hkb hmb
    refine hQ r scrb mb (fidPropKeep_bufOk hok h4214 hmv_eq hkb) hkb.1 hkb.2.1 hkb.2.2.1
      hkb.2.2.2.1 ?_ ?_ ?_ hmb
    · intro i h1 h2; rw [hmv_eq] at h1 h2; exact hkb.2.2.2.2.1 i h1 h2
    · intro i h1 h2; rw [hmv_eq] at h1 h2; exact hkb.2.2.2.2.2.1 i h1 h2
    · intro i h1 h2; rw [hmv_eq] at h1 h2; exact hkb.2.2.2.2.2.2 i h1 h2
  clear hQ
  unfold Func.wp kissat_def_kitten_propagate_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ scr0[16856 / 4].toNat < scr0[16768 / 4].toNat := by assumption
          change ¬ mv.toNat < nv.toNat at hnot; omega
        refine wp_loop_group (ts := [i64])
          (fun rem (ticks, ()) m => ∃ scrl : List (BitVec 32), ∃ qp : BitVec 32,
            scrl[4196]? = some qp ∧ FidPropKeep scr0 mv.toNat scrl ∧
            rem = mv.toNat - qp.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) m)
          ?_ (fun L1 hL1 => by
            sym =>
              fsteps
              ftactic =>
                exact hL1 (mv.toNat - (scr0[4196]'h4196).toNat) (0#64, ()) m0
                  ⟨scr0, scr0[4196]'h4196, List.getElem?_eq_getElem h4196,
                    fidPropKeep_refl scr0 mv.toNat, rfl, hm0⟩)
        rintro L1 rem ⟨ticks, ⟨⟩⟩ m hL1 ⟨scrl, qp, h4196_eq, hkl, hrem, hml⟩
        subst hrem
        have hll : scrl.length = scr0.length := hkl.1
        have h4196_l : 4196 < scrl.length := by omega
        have h4197_l : 4197 < scrl.length := by omega
        have hqp_eq : scrl[4196]'h4196_l = qp := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem]; exact h4196_eq
        let invOut : Mem 64 → Prop := fun m1 => ∃ scrb : List (BitVec 32),
          FidPropKeep scr0 mv.toNat scrb ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 invOut
              (fun _ mb ⟨scrb, hkb, hmb⟩ => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact fidProp_call_add_ticks hTicks hFr hmin (by framecalc) hkb
                      (fun scrc mc hkc _ hmc => hq_ret 4294967295#32 scrc mc hkc hmc))
              ?_
            intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hqp_lt : qp.toNat < mv.toNat := by
                    have hhc : (scrl[16784 / 4]).toNat < mv.toNat := by assumption
                    change (scrl[4196]'h4196_l).toNat < mv.toNat at hhc
                    rwa [hqp_eq] at hhc
                  have hqp1 : (qp + 1#32).toNat = qp.toNat + 1 := fa1_bv32_add1 (by omega)
                  have h4196_1 : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      x[4196]? = some (qp + 1#32) := fun x hx => by
                    subst hx
                    change (scrl.set 4196 (scrl[4196] + 1#32))[4196]? = some (qp + 1#32)
                    rw [List.getElem?_set_self h4196_l, hqp_eq]
                  refine hL1 (mv.toNat - (qp + 1#32).toNat) (ticks, ()) _ (by omega)
                    ⟨_, qp + 1#32, h4196_1 _ (by assumption), ?_, rfl, by framecalc⟩
                  exact fidPropKeep_eq_hdr (by assumption) (Or.inl rfl) hkl
              · ftactic =>
                  have hqp_lt : qp.toNat < mv.toNat := by
                    have hhc : (scrl[16784 / 4]).toNat < mv.toNat := by assumption
                    change (scrl[4196]'h4196_l).toNat < mv.toNat at hhc
                    rwa [hqp_eq] at hhc
                  have hqp1 : (qp + 1#32).toNat = qp.toNat + 1 := fa1_bv32_add1 (by omega)
                  have htr_n : (4224#32 + 5#32 * mv + qp).toNat =
                      4224 + 5 * mv.toNat + qp.toNat :=
                    fa1_k6_off_add mv qp (k := 5) hmv_hi (by decide) (by omega)
                  have htr_lt : (4224#32 + 5#32 * mv + qp).toNat < scrl.length := by
                    rw [hll, htr_n]; exact fidProp_k_lt 5 (by omega) hmv_lo hbge
                  have htr_mod : (4224 + 5 % 2 ^ 32 * mv.toNat + scrl[4196].toNat) % 2 ^ 32 =
                      (4224#32 + 5#32 * mv + qp).toNat := by
                    change (4224 + 5 % 2 ^ 32 * mv.toNat +
                      (scrl[4196]'h4196_l).toNat) % 2 ^ 32 = _
                    rw [hqp_eq, htr_n]; apply Nat.mod_eq_of_lt; omega
                  let plit := scrl[(4224#32 + 5#32 * mv + qp).toNat]'htr_lt
                  have hplit_eq : scrl[(4224 + 5 % 2 ^ 32 * mv.toNat + scrl[4196].toNat) %
                      2 ^ 32]'(by rw [htr_mod]; exact htr_lt) = plit := by
                    rw [← Option.some_inj,
                      ← List.getElem?_eq_getElem (by rw [htr_mod]; exact htr_lt),
                      htr_mod, List.getElem?_eq_getElem htr_lt]
                  have hplit_lt : plit.toNat < 2 * nv.toNat := by
                    have hnot : ¬ (nv <<< 1#32).toNat ≤
                        (scrl[(4224 + 5 % 2 ^ 32 * mv.toNat + scrl[4196].toNat) %
                          2 ^ 32]'(by rw [htr_mod]; exact htr_lt)).toNat := by assumption
                    rw [hplit_eq, fa1_bv32_shl1 (x := nv) (by omega)] at hnot; omega
                  let flit := plit ^^^ 1#32
                  have hflit_lt : flit.toNat < 2 * nv.toNat :=
                    fa1_bv32_xor1_lt plit hplit_lt
                  have hwh_n : (4224#32 + 11#32 * mv + flit).toNat =
                      4224 + 11 * mv.toNat + flit.toNat :=
                    fa1_k6_off_add mv flit (k := 11) hmv_hi (by decide) (by omega)
                  have hwh_lt : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      (4224#32 + 11#32 * mv + flit).toNat < x.length := fun x hx => by
                    subst hx; rw [List.length_set, hll, hwh_n]
                    exact fidProp_k_lt 11 (by omega) hmv_lo hbge
                  have hwh_lt' := hwh_lt _ (by assumption)
                  have h4196_1 : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      x[4196]? = some (qp + 1#32) := fun x hx => by
                    subst hx
                    change (scrl.set 4196 (scrl[4196] + 1#32))[4196]? = some (qp + 1#32)
                    rw [List.getElem?_set_self h4196_l, hqp_eq]
                  have h4196_p := h4196_1 _ (by assumption)
                  have hk_p : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      FidPropKeep scr0 mv.toNat x := fun x hx =>
                    fidPropKeep_eq_hdr hx (Or.inl rfl) hkl
                  have hk_p' := hk_p _ (by assumption)
                  have hmv4 : (mv <<< 2#32).toNat = 4 * mv.toNat :=
                    fa1_bv32_shl2 (x := mv) (by omega)
                  have hqp_raw : ∀ h' : 4196 < scrl.length, scrl[4196]'h' = qp :=
                    fun _ => hqp_eq
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      simp only [hqp_raw]
                      refine fidProp_watch_loop_wp Γ Fr h hp R Q X scr0 _ (mv <<< 2#32)
                        flit _ ticks L1 _ hTicks hAssign hFr hok h4214 hmv_lo hmv_hi hnv_le
                        hnc_le hfit hbge hcap_lt hmv4 hflit_lt hk_p' ?_
                        (fun scrb ticks' mb hkb h4196b hmb => by
                          sym =>
                            fsteps
                            ftactic =>
                              exact hL1 (mv.toNat - (qp + 1#32).toNat) (ticks', ()) mb
                                (by omega) ⟨scrb, qp + 1#32, h4196b.trans h4196_p, hkb, rfl, hmb⟩)
                        hq_ret
                      framecalc
              · ftactic => exact ⟨scrl, hkl, hml⟩
              · ftactic => exact ⟨scrl, hkl, hml⟩

/-- FrameCalc WP soundness proof of `kissat_def_kitten_propagate` against
`defKittenPropagateSpec`. -/
public theorem kissat_def_kitten_propagate_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec) :
    ∀ a m Q X, defKittenPropagateSpec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_body a m Q X :=
  fun a m Q X hs =>
    kissat_def_kitten_propagate_wp_framed Γ (fun _ _ _ _ => True)
      (fun a m Q X ⟨h, scr, R, hmin, _, hm, hQ⟩ => hTicks a m Q X ⟨h, scr, R, hmin, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hAssign a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      a m Q X (defKittenPropagateSpec_le_with a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
