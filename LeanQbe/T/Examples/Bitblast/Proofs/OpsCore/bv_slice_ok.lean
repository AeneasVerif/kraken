/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_slice_ok` (`Proofs.OpsCore.bv_slice_ok`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

/-- WP soundness proof for `bv_slice_ok` against `bvSliceOkSpec`. -/
public theorem bv_slice_ok_wp (Γ : Env) :
    ∀ xs m Q X, bvSliceOkSpec xs m Q X → Func.wp Γ bv_slice_ok_body xs m Q X := by
  rintro ⟨h, off, w, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  c0_hstraight
  c0_hsplit
  · c0_hstraight
    have hgt : hdr.lits_cap.toNat < hdr.lits_len.toNat := by
      simpa [BitVec.ult, BitVec.toNat_setWidth] using hc
    have hsf : sliceBoundsOk hdr off w = false := by
      simp only [sliceBoundsOk, decide_eq_false_iff_not]; omega
    rwa [← hsf]
  · have hle : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by
      simpa [BitVec.ult, BitVec.toNat_setWidth] using hc
    clear hc
    refine wp_join_group (fun _ ml => ml = m ∧ (0 < w.toNat → hdr.lits_ptr ≠ 0#64))
      (fun _ ⟨⟩ ml ⟨hml, hptr⟩ => by
        subst hml
        dsimp only [Blocks.get_here]
        c0_hstraight
        refine wp_join_group (fun (b, ⟨⟩) ml2 => ml2 = ml ∧
            (b = true ↔ off.toNat ≤ hdr.lits_len.toNat ∧
              w.toNat ≤ hdr.lits_len.toNat - off.toNat))
          (fun _ ⟨b, ⟨⟩⟩ ml2 ⟨hml2, hb⟩ => by
            subst hml2
            dsimp only [Blocks.get_here]
            c0_hstraight
            have hsb : sliceBoundsOk hdr off w = b := by
              by_cases hb1 : b = true
              · subst hb1; simp only [sliceBoundsOk, decide_eq_true_eq]
                exact ⟨hle, hptr, hb.mp rfl⟩
              · have hbf : b = false := Bool.eq_false_iff.mpr hb1
                subst hbf; simp only [sliceBoundsOk, decide_eq_false_iff_not]
                intro hcon; exact Bool.noConfusion (hb.mpr ⟨hcon.2.2.1, hcon.2.2.2⟩)
            rwa [← hsb])
          (fun J' hJ' => by
            c0_hstraight
            c0_hsplit
            · have hof_le : off.toNat ≤ hdr.lits_len.toNat := hc
              clear hc
              c0_hstraight
              c0_hsplit
              · have hmod : (2 ^ 64 - off.toNat + hdr.lits_len.toNat) % 2 ^ 64 =
                    hdr.lits_len.toNat - off.toNat := by
                  have h1 := hdr.lits_len.isLt; have h2 := off.isLt
                  rw [show 2 ^ 64 - off.toNat + hdr.lits_len.toNat =
                      2 ^ 64 + (hdr.lits_len.toNat - off.toNat) by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                have hw_le : w.toNat ≤ hdr.lits_len.toNat - off.toNat := by rw [← hmod]; exact hc
                c0_hstraight
                exact hJ' (true, ⟨⟩) ml ⟨rfl, ⟨fun _ => ⟨hof_le, hw_le⟩, fun _ => rfl⟩⟩
              · c0_hstraight
                apply hJ' (false, ⟨⟩) ml
                refine ⟨rfl, ⟨fun hf => Bool.noConfusion hf, fun ⟨_, hw_le⟩ => ?_⟩⟩
                have h1 := hdr.lits_len.isLt; have h2 := off.isLt
                have hmod : (2 ^ 64 - off.toNat + hdr.lits_len.toNat) % 2 ^ 64 =
                    hdr.lits_len.toNat - off.toNat := by
                  rw [show 2 ^ 64 - off.toNat + hdr.lits_len.toNat =
                      2 ^ 64 + (hdr.lits_len.toNat - off.toNat) by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                exact False.elim (hc (hmod ▸ hw_le))
            · c0_hstraight
              apply hJ' (false, ⟨⟩) ml
              refine ⟨rfl, ⟨fun hf => Bool.noConfusion hf, fun ⟨hof_le, _⟩ =>
                False.elim (hc hof_le)⟩⟩))
      (fun J hJ => by
        c0_hstraight
        c0_hsplit
        · have hwpos : 0 < w.toNat := by bv_omega
          clear hc
          c0_hstraight
          c0_hsplit
          · c0_hstraight
            have hsf : sliceBoundsOk hdr off w = false := by
              simp only [sliceBoundsOk, decide_eq_false_iff_not]
              intro hcon; exact hcon.2.1 hwpos hc
            rwa [← hsf]
          · c0_hstraight; exact hJ () m ⟨rfl, fun _ => hc⟩
        · c0_hstraight; exact hJ () m ⟨rfl, fun hw => False.elim (hc (by bv_omega))⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
