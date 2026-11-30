/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_init_ptrs` (`Proofs.Internal.kissat_init_ptrs`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_init_ptrs`. -/
public theorem kissat_init_ptrs_wp (Γ : Env) :
    ∀ a m Q X, kissatInitPtrsSpec a m Q X → Func.wp Γ kissat_init_ptrs_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, ⟨⟩⟩ m Q X ⟨hd, R, hmax, hm, hQ⟩
  have hmx : max_v.toNat < 2 * dimacsBound := hmax; unfold dimacsBound at hmx
  have hshl1 : max_v <<< (1 : Nat) = BitVec.ofNat 64 (2 * max_v.toNat) := bv64_shl_eq 1 (by omega)
  have hvb : (max_v <<< OfNat.ofNat 1 + 7 &&& ~~~7 : BitVec 64) =
      BitVec.ofNat 64 (valsBytes max_v.toNat) := by
    change max_v <<< (1 : Nat) + 7#64 &&& ~~~7#64 = _
    rw [hshl1]; exact bv64_align8_ofNat (by omega)
  have hmb : (max_v + 7 &&& ~~~7 : BitVec 64) = BitVec.ofNat 64 (markBytes max_v.toNat) := by
    change max_v + 7#64 &&& ~~~7#64 = _; exact bv64_align8_add7 (by omega)
  have hub_eq : (max_v + 1#64) <<< (2 : Nat) = BitVec.ofNat 64 (4 * (max_v.toNat + 1)) := by
    have hadd : (max_v + 1#64).toNat = max_v.toNat + 1 := by bv_omega
    rw [bv64_shl_eq 2 (by omega), hadd]
  have hub : ((max_v + 1) <<< OfNat.ofNat 2 + 7 &&& ~~~7 : BitVec 64) =
      BitVec.ofNat 64 (u32FullBytes max_v.toNat) := by
    change (max_v + 1#64) <<< (2 : Nat) + 7#64 &&& ~~~7#64 = _
    rw [hub_eq]; exact bv64_align8_ofNat (by omega)
  have hu64b : (max_v <<< OfNat.ofNat 3 : BitVec 64) = BitVec.ofNat 64 (8 * max_v.toNat) :=
    bv64_shl_eq 3 (by omega)
  have hnl3 : (max_v <<< OfNat.ofNat 1 <<< OfNat.ofNat 3 : BitVec 64) =
      BitVec.ofNat 64 (16 * max_v.toNat) := by
    change max_v <<< (1 : Nat) <<< (3 : Nat) = _
    rw [hshl1, bv64_shl_eq 3 (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 * max_v.toNat < 2 ^ 64),
      show 8 * (2 * max_v.toNat) = 16 * max_v.toNat by omega]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (md, ()) m0 => m0 = m ∧ md = BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)) ?_ ?_
      · rintro _ ⟨md, ⟨⟩⟩ m0 ⟨rfl, rfl⟩
        have hmdl := fullMinDepthOf_le max_v.toNat
        have hmd3 : (BitVec.ofNat 64 (fullMinDepthOf max_v.toNat) <<< OfNat.ofNat 3 : BitVec 64) =
            BitVec.ofNat 64 (8 * fullMinDepthOf max_v.toNat) := by
          change BitVec.ofNat 64 (fullMinDepthOf max_v.toNat) <<< (3 : Nat) = _
          rw [bv64_shl_eq 3 (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : fullMinDepthOf max_v.toNat < 2 ^ 64)]
        rw [Blocks.get_here]; dsimp only; rw [hvb, hmb, hub, hu64b]
        have hnl3' : max_v <<< (1 : Nat) <<< (3 : Nat) = BitVec.ofNat 64 (16 * max_v.toNat) := hnl3
        have hmd3' : BitVec.ofNat 64 (fullMinDepthOf max_v.toNat) <<< (3 : Nat) =
            BitVec.ofNat 64 (8 * fullMinDepthOf max_v.toNat) := hmd3
        set_option maxRecDepth 4096 in
        sym =>
          fsteps
          ftactic => simp only [hnl3', hmd3'] at *; first | exact ‹_› | framecalc
      · intro _ hJ
        sym =>
          fsteps
          · ftactic =>
              have h1 : max_v.toNat + 1 < 1000 := by bv_omega
              refine ⟨rfl, ?_⟩; unfold fullMinDepthOf; simp only [h1, ↓reduceIte]
              apply BitVec.eq_of_toNat_eq
              simp [Nat.mod_eq_of_lt (by omega : max_v.toNat + 1 < 2 ^ 64)]
          · ftactic =>
              have h1 : ¬ max_v.toNat + 1 < 1000 := by bv_omega
              refine ⟨rfl, ?_⟩; unfold fullMinDepthOf; simp only [h1, ↓reduceIte]; rfl

end LeanQbe.T.Examples.Kissat.Proofs.Internal