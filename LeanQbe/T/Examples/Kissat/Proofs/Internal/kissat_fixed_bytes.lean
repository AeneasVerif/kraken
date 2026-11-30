/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_fixed_bytes` (`Proofs.Internal.kissat_fixed_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Internal LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_fixed_bytes`. -/
public theorem kissat_fixed_bytes_wp (Γ : Env) :
    ∀ a m Q X, kissatFixedBytesSpec a m Q X →
      Func.wp Γ kissat_fixed_bytes_body a m Q X := by
  rintro ⟨max_v, ⟨⟩⟩ m Q X ⟨hmax, hQ⟩
  have hmx : max_v.toNat < 2 * dimacsBound := hmax; unfold dimacsBound at hmx
  have hshl1 : max_v <<< (1 : Nat) = BitVec.ofNat 64 (2 * max_v.toNat) := bv64_shl_eq 1 (by omega)
  have hvb : max_v <<< (1 : Nat) + 7#64 &&& ~~~7#64 = BitVec.ofNat 64 (valsBytes max_v.toNat) := by
    rw [hshl1]; exact bv64_align8_ofNat (by omega)
  have hmb : max_v + 7#64 &&& ~~~7#64 = BitVec.ofNat 64 (markBytes max_v.toNat) :=
    bv64_align8_add7 (by omega)
  have hub_eq : (max_v + 1#64) <<< (2 : Nat) = BitVec.ofNat 64 (4 * (max_v.toNat + 1)) := by
    have hadd : (max_v + 1#64).toNat = max_v.toNat + 1 := by bv_omega
    rw [bv64_shl_eq 2 (by omega), hadd]
  have hub : (max_v + 1#64) <<< (2 : Nat) + 7#64 &&& ~~~7#64 =
      BitVec.ofNat 64 (u32FullBytes max_v.toNat) := by
    rw [hub_eq]; exact bv64_align8_ofNat (by omega)
  have hshl3 : BitVec.ofNat 64 (2 * max_v.toNat) <<< (3 : Nat) =
      BitVec.ofNat 64 (16 * max_v.toNat) := by
    rw [bv64_shl_eq 3 (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 * max_v.toNat < 2 ^ 64),
      show 8 * (2 * max_v.toNat) = 16 * max_v.toNat by omega]
  have hshl6 : max_v <<< (6 : Nat) = BitVec.ofNat 64 (64 * max_v.toNat) := bv64_shl_eq 6 (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (md, ()) m0 => m0 = m ∧ md = BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)) ?_ ?_
      · rintro _ ⟨md, ⟨⟩⟩ m0 ⟨rfl, rfl⟩
        sym =>
          fsteps
          ftactic =>
            have hmdl := fullMinDepthOf_le max_v.toNat
            have hmd3 : BitVec.ofNat 64 (fullMinDepthOf max_v.toNat) <<< (3 : Nat) =
                BitVec.ofNat 64 (8 * fullMinDepthOf max_v.toNat) := by
              rw [bv64_shl_eq 3 (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : fullMinDepthOf max_v.toNat < 2 ^ 64)]
            have heq_ret :
                1152#64 + 320#64 + (max_v <<< (1 : Nat) + 7#64 &&& ~~~7#64) * 3#64 +
                  (max_v + 7#64 &&& ~~~7#64) * 5#64 +
                  ((max_v + 1#64) <<< (2 : Nat) + 7#64 &&& ~~~7#64) * 15#64 +
                  max_v <<< (1 : Nat) <<< (3 : Nat) + max_v <<< (6 : Nat) +
                  BitVec.ofNat 64 (fullMinDepthOf max_v.toNat) <<< (3 : Nat) =
                BitVec.ofNat 64 (fullFixedBytes max_v.toNat) := by
              rw [hvb, hmb, hub, hshl1, hshl3, hshl6, hmd3]
              have hv_lt : valsBytes max_v.toNat < 2 ^ 64 := by unfold valsBytes; omega
              have hm_lt : markBytes max_v.toNat < 2 ^ 64 := by unfold markBytes; omega
              have hu_lt : u32FullBytes max_v.toNat < 2 ^ 64 := by unfold u32FullBytes; omega
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hu_lt]
              unfold fullFixedBytes; omega
            refine Eq.mpr (congrArg (fun v => Q (v, ()) m0) ?_) hQ
            simpa [show (1 : Nat) = OfNat.ofNat 1 from rfl,
              show (2 : Nat) = OfNat.ofNat 2 from rfl,
              show (3 : Nat) = OfNat.ofNat 3 from rfl,
              show (6 : Nat) = OfNat.ofNat 6 from rfl] using heq_ret
      · intro _ hJ
        sym =>
          fsteps
          all_goals ftactic =>
            refine ⟨by first | trivial | rfl, ?_⟩
            first
              | (have h1 : max_v.toNat + 1 < 1000 := by bv_omega
                 unfold fullMinDepthOf; simp only [h1, ↓reduceIte]
                 apply BitVec.eq_of_toNat_eq
                 simp [Nat.mod_eq_of_lt (by omega : max_v.toNat + 1 < 2 ^ 64)])
              | (have h1 : ¬ max_v.toNat + 1 < 1000 := by bv_omega
                 unfold fullMinDepthOf; simp only [h1, ↓reduceIte]; rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Internal