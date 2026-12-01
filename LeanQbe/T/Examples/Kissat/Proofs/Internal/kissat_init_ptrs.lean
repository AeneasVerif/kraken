/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_init_ptrs` (`Proofs.Internal.kissat_init_ptrs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Internal

/-- Tail-array WP soundness proof for `kissat_init_ptrs` (owns only `hp + 32 .. hp + 1152`). -/
public theorem kissat_init_ptrs_wp_gen (Γ : Env) (hd0 : FullHdr)
    (hp hdr_addr max_v : BitVec 64) (m : Mem 64) (R : Mem 64 → Prop)
    (Q : Post []) (X : XPost)
    (hmax : max_v.toNat < 2 * dimacsBound)
    (hm : (array64 (hp + 32) (hdrWords140 hd0) ⋆ R) m)
    (hQ : ∀ m', (array64 (hp + 32) (hdrWords140 (initPtrsUpd hd0 hdr_addr max_v.toNat)) ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_init_ptrs_body (hp, hdr_addr, max_v, ()) m Q X := by
  have hmx : max_v.toNat < 2 * dimacsBound := hmax; unfold dimacsBound at hmx
  obtain ⟨ws, hws⟩ : ∃ ws, ws = hdrWords140 hd0 := ⟨_, rfl⟩
  have hws_len : ws.length = 140 := by rw [hws, hdrWords140_len]
  rw [← hws] at hm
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
        sym =>
          fsteps
          ftactic => (
            rename_i m_out pk_out pk_h_out hpk_out hm_out
            have heq : pk_out = hdrWords140 (initPtrsUpd hd0 hdr_addr max_v.toNat) := by
              rw_pk_sets
              rw [hws]
              simp only [hnl3', hmd3']
              dsimp [hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, initPtrsUpd]
            rw [← heq]
            exact hm_out)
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

/-- WP soundness proof for `kissat_init_ptrs`. -/
public theorem kissat_init_ptrs_wp (Γ : Env) :
    ∀ a m Q X, kissatInitPtrsSpec a m Q X → Func.wp Γ kissat_init_ptrs_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, ⟨⟩⟩ m Q X ⟨hd, R, hmax, hm, hQ⟩
  rw [hdrAt_eq_dimacs_array64] at hm
  refine kissat_init_ptrs_wp_gen Γ hd hp hdr_addr max_v m (Eq (hd.d.At hp) ⋆ R) Q X hmax
    (by framecalc) fun m' hm' => hQ m' ?_
  have hd'd : (initPtrsUpd hd hdr_addr max_v.toNat).d = hd.d := by
    set_option maxRecDepth 4096 in rfl
  rw [hdrAt_eq_dimacs_array64, hd'd]
  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal