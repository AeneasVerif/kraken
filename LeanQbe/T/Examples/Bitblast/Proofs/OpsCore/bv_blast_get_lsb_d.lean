/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_get_lsb_d
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_get_lsb_d` (`Proofs.OpsCore.bv_blast_get_lsb_d`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

attribute [local framecalc] bvHdrMem_eq_bytes

/-- WP soundness proof for `bv_blast_get_lsb_d` against `bvBlastGetLsbDSpec`. -/
public theorem bv_blast_get_lsb_d_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec) :
    ∀ xs m Q X, bvBlastGetLsbDSpec xs m Q X →
      Func.wp Γ bv_blast_get_lsb_d_body xs m Q X := by
  rintro ⟨h, a_off, aw, idx, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hlen, hQ⟩
  refine wp_join_group
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off aw = true))
    (fun _ ⟨⟩ ml ⟨hml, hfail⟩ => by
      subst hml
      dsimp only [Blocks.get_here]
      sym =>
        fsteps
        ftactic =>
          let hdr' : BVHdrState := { hdr with oom := 1#32 }
          have hfr : hdr.AigFrame hdr' := Modifies.set_oom _ hdr 1#32
          exact hQ 0#32 hdr' _ hfr rfl (fun _ => by simp [hdr'])
            (fun h0 hs => False.elim (hfail ⟨h0, hs⟩))
            (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => rfl) (by framecalc))
    (fun J hJ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, fun ⟨h0, _⟩ => by bv_omega⟩
        · ftactic =>
            have h0 : hdr.oom = 0#32 := by bv_omega
            c0_hcall hSliceOk
            · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R, ops_sep_assoc_r hm, ?_⟩
              dsimp only [Arg.val]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsok : sliceBoundsOk hdr a_off aw = true := by assumption
                    obtain ⟨hs_cap, hs_ptr, hs_sum⟩ := sliceBoundsOk_sum hsok
                    have hidx : idx < aw := by assumption
                    have hwrap : a_off.toNat + idx.toNat < 2 ^ 32 := by
                      have := hdr.lits_len.isLt; bv_omega
                    have hlt_len : a_off.toNat + idx.toNat < litsPool.length := by bv_omega
                    have ha_lt : (a_off + idx).toNat < litsPool.length := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwrap]; exact hlt_len
                    have ha_idx : (a_off + idx).toNat = a_off.toNat + idx.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwrap]
                    sym =>
                      fsteps
                      ftactic =>
                        have hfr : hdr.AigFrame hdr := Modifies.refl _ hdr
                        have hget : litsPool[a_off.toNat + idx.toNat]'hlt_len =
                            litsPool.getD (a_off.toNat + idx.toNat) 0#32 :=
                          list_getD_eq_getElem litsPool 0#32 hlt_len
                        refine hQ _ hdr m hfr rfl (fun hne => absurd h0 hne)
                          (fun _ _ => h0) ?_ (fun hne => absurd h0 hne) hm
                        intro _
                        refine ⟨h0, sliceBoundsOk_of_parts hs_cap hs_ptr hs_sum, ?_⟩
                        simp [hidx, hget, ha_idx]
                · ftactic =>
                    have hsok : sliceBoundsOk hdr a_off aw = true := by assumption
                    obtain ⟨hs_cap, hs_ptr, hs_sum⟩ := sliceBoundsOk_sum hsok
                    have hge : ¬ idx < aw := by bv_omega
                    have hfr : hdr.AigFrame hdr := Modifies.refl _ hdr
                    refine hQ 0#32 hdr m hfr rfl (fun hne => absurd h0 hne)
                      (fun _ _ => h0) ?_ (fun hne => absurd h0 hne) hm
                    intro _
                    refine ⟨h0, sliceBoundsOk_of_parts hs_cap hs_ptr hs_sum, ?_⟩
                    simp [hge]
                · ftactic => exact ⟨rfl, fun ⟨_, hs⟩ => by simp_all⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
