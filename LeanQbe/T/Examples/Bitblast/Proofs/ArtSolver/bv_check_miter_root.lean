/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_check_miter_root
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_check_miter_root` (`Proofs.ArtSolver.bv_check_miter_root`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_check_miter_root` against
`bvCheckMiterRootSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

private theorem bv_u32_ofNat_eq_iff {x c : Nat} (hx : x < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 x = BitVec.ofNat 32 c) ↔ x = c := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have ht := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at ht

private theorem bv_nodeWord64_add1_eq {nv nc idx : Nat}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hidx : idx < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64) + (1 : BitVec 64)).toNat =
      nodesOff nv nc + 5 * idx + 1 := by
  rw [BitVec.toNat_add, bv_nodeWord64_eq hnv hnc hidx, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by unfold nodesOff; c0_grind)]

private theorem bv_nodeWord64_add2_eq {nv nc idx : Nat}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hidx : idx < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64) + (2 : BitVec 64)).toNat =
      nodesOff nv nc + 5 * idx + 2 := by
  rw [BitVec.toNat_add, bv_nodeWord64_eq hnv hnc hidx, show (2 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by unfold nodesOff; c0_grind)]

private theorem miter_eq_of_bnot {bs : List UInt8} (hv : ValidBVP1 bs)
    (hr_op : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5) = opBNot) :
    miterEqNode bs < u32At bs 3 ∧ miterEqNode bs < 2 ^ 32 := by
  have hrt_lt := hv.root_lt
  have hnn_lt : u32At bs 3 < 2 ^ 32 := u32At_lt bs 3
  have hw_r : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 1) = 1 := by
    have hv_r := hv.nodes_ok (u32At bs 5) hrt_lt
    by_cases h1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 1) = 1
    · exact h1
    · rw [validNodeAt_w_ne1 (by rw [hr_op]; unfold opAshr opBNot; decide)
        (by rw [hr_op]; unfold opBNot; decide) h1] at hv_r
      cases hv_r
  have hval_r := hv.nodes_ok (u32At bs 5) hrt_lt
  rw [validNodeAt_bnot hr_op hw_r] at hval_r; dsimp only at hval_r
  have heq_lt : miterEqNode bs < u32At bs 5 := by
    split at hval_r
    · cases hval_r
    · unfold miterEqNode; c0_grind
  exact ⟨by c0_grind, by c0_grind⟩

private theorem miter_lhs_of_eq {bs : List UInt8} (hv : ValidBVP1 bs)
    (heq_lt_nn : miterEqNode bs < u32At bs 3)
    (he_op : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs) = opEq) :
    miterLhsNode bs < miterEqNode bs ∧ miterLhsNode bs < 2 ^ 32 := by
  have hnn_lt : u32At bs 3 < 2 ^ 32 := u32At_lt bs 3
  have hw_eq : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs + 1) = 1 := by
    have hv_e := hv.nodes_ok (miterEqNode bs) heq_lt_nn
    by_cases h1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs + 1) = 1
    · exact h1
    · rw [validNodeAt_w_ne1 (by rw [he_op]; unfold opAshr opEq; decide)
        (by rw [he_op]; unfold opEq; decide) h1] at hv_e
      cases hv_e
  have hval_e := hv.nodes_ok (miterEqNode bs) heq_lt_nn
  rw [validNodeAt_cmp (by rw [he_op]; unfold opAshr opEq; decide)
    (by rw [he_op]; unfold opUlt opEq; decide) hw_eq] at hval_e
  dsimp only at hval_e
  have hlhs_lt : miterLhsNode bs < miterEqNode bs := by
    split at hval_e
    · cases hval_e
    · rename_i hor
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hor
      unfold miterLhsNode; exact hor.1
  exact ⟨hlhs_lt, by c0_grind⟩

private abbrev chk_read_const_step := @bv_read_const_step

/-- FrameCalc WP soundness proof for `bv_check_miter_root` against `bvCheckMiterRootSpec`. -/
public theorem bv_check_miter_root_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) :
    bvCheckMiterRootSpec.Le (Func.wp Γ bv_check_miter_root_body) := by
  rintro ⟨progPtr, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, hfit, hm, hQ⟩
  have hretF : ¬ MiterRootOk progBytes → Q (false, ()) m :=
    fun hno => hQ false ⟨fun h => Bool.noConfusion h, fun hmit => False.elim (hno hmit)⟩
  have hlen32 := hv.len_ge
  have htot := hv.total_len
  have hrt_lt := hv.root_lt
  have hnv_lt : u32At progBytes 2 < 2 ^ 32 := u32At_lt progBytes 2
  have hnc_lt : u32At progBytes 4 < 2 ^ 32 := u32At_lt progBytes 4
  have hrt_32 : u32At progBytes 5 < 2 ^ 32 := u32At_lt progBytes 5
  unfold Func.wp bv_check_miter_root_body
  refine chk_read_const_step hRead hfit hm 2 rfl rfl (by c0_grind) ?_
  refine chk_read_const_step hRead hfit hm 4 rfl rfl (by c0_grind) ?_
  refine chk_read_const_step hRead hfit hm 5 rfl rfl (by c0_grind) ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hRead _ _ _ _ ⟨progBytes, R, hfit,
        by dsimp only [Arg.val]; rw [bv_nodeWord64_eq hnv_lt hnc_lt hrt_32]
           unfold nodesOff at *; c0_grind, hm, ?_⟩)
      dsimp only [Arg.val]; rw [bv_nodeWord64_eq hnv_lt hnc_lt hrt_32]
      sym =>
        fsteps_nogrp
        · ftactic => exact hretF fun hmit => hc (by rw [hmit.1]; rfl)
        · ftactic =>
            have hr_op : u32At progBytes
                (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5) =
                opBNot :=
              (bv_u32_ofNat_eq_iff (u32At_lt _ _) (by unfold opBNot; decide)).mp hc
            clear hc
            obtain ⟨heq_lt_nn, heq_32⟩ := miter_eq_of_bnot hv hr_op
            refine wp_call_of_spec _ _ (hRead _ _ _ _ ⟨progBytes, R, hfit,
              by dsimp only [Arg.val]; rw [bv_nodeWord64_add2_eq hnv_lt hnc_lt hrt_32]
                 unfold nodesOff at *; c0_grind, hm, ?_⟩)
            dsimp only [Arg.val]; rw [bv_nodeWord64_add2_eq hnv_lt hnc_lt hrt_32]
            rw [show u32At progBytes
                (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5 + 2) =
                miterEqNode progBytes from rfl]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ (hRead _ _ _ _ ⟨progBytes, R, hfit,
                  by dsimp only [Arg.val]; rw [bv_nodeWord64_eq hnv_lt hnc_lt heq_32]
                     unfold nodesOff at *; c0_grind, hm, ?_⟩)
                dsimp only [Arg.val]; rw [bv_nodeWord64_eq hnv_lt hnc_lt heq_32]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hretF fun hmit => hc (by rw [hmit.2.1]; rfl)
                  · ftactic =>
                      have he_op : u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * miterEqNode progBytes) = opEq :=
                        (bv_u32_ofNat_eq_iff (u32At_lt _ _) (by unfold opEq; decide)).mp hc
                      clear hc
                      obtain ⟨hlhs_lt, hlhs_32⟩ := miter_lhs_of_eq hv heq_lt_nn he_op
                      refine wp_call_of_spec _ _ (hRead _ _ _ _ ⟨progBytes, R, hfit,
                        by dsimp only [Arg.val]; rw [bv_nodeWord64_add2_eq hnv_lt hnc_lt heq_32]
                           unfold nodesOff at *; c0_grind, hm, ?_⟩)
                      dsimp only [Arg.val]; rw [bv_nodeWord64_add2_eq hnv_lt hnc_lt heq_32]
                      rw [show u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * miterEqNode progBytes + 2) = miterLhsNode progBytes from rfl]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_of_spec _ _ (hRead _ _ _ _ ⟨progBytes, R, hfit,
                            by dsimp only [Arg.val]
                               rw [bv_nodeWord64_add1_eq hnv_lt hnc_lt hlhs_32]
                               unfold nodesOff at *; c0_grind, hm, ?_⟩)
                          dsimp only [Arg.val]; rw [bv_nodeWord64_add1_eq hnv_lt hnc_lt hlhs_32]
                          rw [show u32At progBytes
                              (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                                5 * miterLhsNode progBytes + 1) = miterWidth progBytes from rfl]
                          have hew_lt : miterWidth progBytes < 2 ^ 32 := u32At_lt _ _
                          sym =>
                            fsteps
                            · ftactic =>
                                rename_i hc_ge1
                                rw [Nat.mod_eq_of_lt hew_lt,
                                  show (1 : BitVec 32).toNat = 1 from rfl] at hc_ge1
                                rw [Nat.mod_eq_of_lt hew_lt,
                                  show (128 : BitVec 32).toNat = 128 from rfl] at hc
                                exact hQ true ⟨fun _ => ⟨hr_op, he_op, hc_ge1, hc⟩, fun _ => rfl⟩
                            · ftactic =>
                                rw [Nat.mod_eq_of_lt hew_lt,
                                  show (128 : BitVec 32).toNat = 128 from rfl] at hc
                                exact hretF fun hmit => hc hmit.2.2.2
                            · ftactic =>
                                rw [Nat.mod_eq_of_lt hew_lt,
                                  show (1 : BitVec 32).toNat = 1 from rfl] at hc
                                exact hretF fun hmit => hc hmit.2.2.1

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
