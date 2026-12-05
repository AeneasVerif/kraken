/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_find_if_then_else_gate`
(`Proofs.Gates.kissat_find_if_then_else_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem gatesBveHdrRel_ite {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h'.cur_vars = h.cur_vars ∧ h'.wlen = h.wlen ∧ h'.scratch_cap = h.scratch_cap := by
  rcases hr with ⟨ag, ni, nr, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical FrameCalc WP proof for `kissat_find_if_then_else_gate`. -/
public theorem kissat_find_if_then_else_gate_wp (Γ : Env)
    (hSide : Γ.Has "kissat_find_ite_gate_side" findIteGateSideSpec) :
    ∀ a m Q X, findIfThenElseGateSpec a m Q X →
      Func.wp Γ kissat_find_if_then_else_gate_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap, hlen, hlay, hv, hnp, hnn, hp_ok, hn_ok, hhidx, hm0, hQ⟩
  unfold Func.wp kissat_find_if_then_else_gate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _
        (hSide (hp, v, np, nn, false, ()) m0 _ X
          ⟨h, vs, R, hb, hcap, hlen, hlay, hv, hnp, hnn,
            fun i hi => gateEntryOk_to_hdr (hp_ok i hi),
            fun j hj => gateEntryOk_to_hdr (hn_ok j hj), hhidx, hm0, ?_⟩)
      intro ok1 h1 vs1 m1 hrel1 hlen1 hval1 hwv1 hws1 hqs1 hsc1 hfl1 hgarb1 hfr1 hhidx1 hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ true h1 vs1 m1 hrel1 hlen1 hval1 hwv1 hws1 hqs1 hsc1
              hfl1 hgarb1 hfr1 hhidx1 hm1
        · ftactic =>
            have hf1 := gatesBveHdrRel_ite hrel1
            have hscr0 : vs.scratch_buf.length = h.scratch_cap.toNat :=
              hlen .scratch_buf (by decide)
            have h16 : 16384 ≤ vs.scratch_buf.length := by
              rw [hscr0]; exact hcap
            have hcap1 : gatesM8Ite.capMin ≤ h1.scratch_cap.toNat := by
              rw [hf1.2.2]; exact hcap
            have hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat
                vs1.watch_vec vs1.watch_stk := by
              rw [hf1.1, hf1.2.1, hwv1, hws1]; exact hlay
            have hv1 : v.toNat < h1.cur_vars.toNat := by rw [hf1.1]; exact hv
            have hp1_ok : ∀ i < np.toNat,
                GateHdrEntryOk vs1.arena (vs1.scratch_buf[i]?.getD 0#32) := by
              intro i hi
              have hi4 : i < 4002 := by dsimp [gatesM8Ite] at hnp; omega
              rw [hfr1.2 i (by omega) (Or.inl hi4)]
              exact gateHdrEntryOk_garb hgarb1 (gateEntryOk_to_hdr (hp_ok i hi))
            have hn1_ok : ∀ j < nn.toNat,
                GateHdrEntryOk vs1.arena
                  (vs1.scratch_buf[gatesM8Ite.half + j]?.getD 0#32) := by
              intro j hj
              have hj4 : gatesM8Ite.half + j < 4002 := by dsimp [gatesM8Ite] at hnn ⊢; omega
              rw [hfr1.2 (gatesM8Ite.half + j) (by omega) (Or.inl hj4)]
              exact gateHdrEntryOk_garb hgarb1 (gateEntryOk_to_hdr (hn_ok j hj))
            have hhidx1' : (vs1.scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤
                h1.cur_vars.toNat := by
              rw [bveHeapIdx_eq_of_hdrRel hrel1, hf1.1]; exact hhidx1
            refine wp_call_of_spec _ _
              (hSide (hp, v, np, nn, true, ()) m1 _ X
                ⟨h1, vs1, R, gatesBveHdrRel_bounds hb hrel1, hcap1, hlen1, hlay1, hv1,
                  hnp, hnn, hp1_ok, hn1_ok, hhidx1', hm1, ?_⟩)
            intro ok2 h2 vs2 m2 hrel2 hlen2 hval2 hwv2 hws2 hqs2 hsc2 hfl2 hgarb2 hfr2
              hhidx2 hm2
            have hgarb2_m : GateClausesMarkedGarb
                (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat) vs1.arena vs2.arena := by
              refine gateClausesMarkedGarb_mono hgarb2 fun cr hcr => ?_
              rcases hcr with ⟨i, hi, hnb, hcri⟩ | ⟨j, hj, hnb, hcrj⟩
              · have hi4 : i < 4002 := by dsimp [gatesM8Ite] at hnp; omega
                have heq := hfr1.2 i (by omega) (Or.inl hi4)
                rw [Nat.zero_add] at hnb hcri
                rw [heq] at hnb hcri
                exact Or.inl ⟨i, hi, by simpa using hnb, by simpa using hcri⟩
              · have hj4 : gatesM8.half + j < 4002 := by dsimp [gatesM8Ite, gatesM8] at hnn ⊢; omega
                have heq := hfr1.2 (gatesM8.half + j) (by omega) (Or.inl hj4)
                change vs1.scratch_buf[gatesM8.half + j]? = vs.scratch_buf[gatesM8.half + j]? at heq
                rw [heq] at hnb hcrj
                exact Or.inr ⟨j, hj, hnb, hcrj⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hQ ok2 h2 vs2 m2 (gatesBveHdrRel_trans hrel1 hrel2) hlen2
                  (hval2.trans hval1) (hwv2.trans hwv1) (hws2.trans hws1)
                  (hqs2.trans hqs1) (hsc2.trans hsc1)
                  (bveFlagsRel_trans hfl1 (hval1 ▸ hfl2))
                  (gateClausesMarkedGarb_trans hgarb1 hgarb2_m)
                  (scrFrame_trans hfr1 hfr2)
                  (by rw [← bveHeapIdx_eq_of_hdrRel hrel1, ← hf1.1]; exact hhidx2) hm2

end LeanQbe.T.Examples.Kissat.Proofs.Gates
