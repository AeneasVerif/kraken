/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_slice_ok` (`Proofs.OpsCore.bv_slice_ok`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

open scoped LeanQbe.T.C0Grind

/-- WP soundness proof for `bv_slice_ok` against `bvSliceOkSpec`. -/
public theorem bv_slice_ok_wp (Γ : Env) :
    ∀ xs m Q X, bvSliceOkSpec xs m Q X → Func.wp Γ bv_slice_ok_body xs m Q X := by
  rintro ⟨h, off, w, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : hdr.lits_cap.toNat < hdr.lits_len.toNat := by c0_grind
        have hsf : sliceBoundsOk hdr off w = false := by
          simp only [sliceBoundsOk, decide_eq_false_iff_not]; c0_grind
        rwa [← hsf]
    · ftactic =>
        have hle : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by c0_grind
        refine wp_join_group (fun _ ml => ml = m ∧ (0 < w.toNat → hdr.lits_ptr ≠ 0#64))
          (fun _ ⟨⟩ ml ⟨hml, hptr⟩ => by
            subst hml
            dsimp only [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (fun (b, ⟨⟩) ml2 => ml2 = ml ∧
                    (b = true ↔ off.toNat ≤ hdr.lits_len.toNat ∧
                      w.toNat ≤ hdr.lits_len.toNat - off.toNat))
                  (fun _ ⟨b, ⟨⟩⟩ ml2 ⟨hml2, hb⟩ => by
                    subst hml2
                    dsimp only [Blocks.get_here]
                    sym =>
                      fsteps
                      ftactic =>
                        have hsb : sliceBoundsOk hdr off w = b := by
                          by_cases hb1 : b = true
                          · subst hb1; simp only [sliceBoundsOk, decide_eq_true_eq]
                            exact ⟨hle, hptr, hb.mp rfl⟩
                          · have hbf : b = false := Bool.eq_false_iff.mpr hb1
                            subst hbf; simp only [sliceBoundsOk, decide_eq_false_iff_not]
                            intro hcon; exact Bool.noConfusion (hb.mpr ⟨hcon.2.2.1, hcon.2.2.2⟩)
                        rwa [← hsb])
                  (fun J' hJ' => by
                    sym =>
                      fsteps
                      · ftactic =>
                          have hof_le : off.toNat ≤ hdr.lits_len.toNat := by c0_grind
                          refine ⟨rfl, ⟨fun _ => ⟨hof_le, by c0_grind⟩, fun _ => rfl⟩⟩
                      · ftactic =>
                          refine ⟨rfl, ⟨fun hf => Bool.noConfusion hf, fun ⟨hof_le, hw_le⟩ => by
                            c0_grind⟩⟩
                      · ftactic =>
                          refine ⟨rfl, ⟨fun hf => Bool.noConfusion hf, fun ⟨hof_le, _⟩ => by
                            c0_grind⟩⟩))
          (fun J hJ => by
            sym =>
              fsteps
              · ftactic =>
                  have hwpos : 0 < w.toNat := by c0_grind
                  have hsf : sliceBoundsOk hdr off w = false := by
                    simp only [sliceBoundsOk, decide_eq_false_iff_not]
                    intro hcon; exact hcon.2.1 hwpos (by c0_grind)
                  rwa [← hsf]
              · ftactic => exact ⟨rfl, fun _ => by c0_grind⟩
              · ftactic => exact ⟨rfl, fun hw => by c0_grind⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
