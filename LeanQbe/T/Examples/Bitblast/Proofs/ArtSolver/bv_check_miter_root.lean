/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_check_miter_root
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_check_miter_root` (`Proofs.ArtSolver.bv_check_miter_root`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_check_miter_root` against
`bvCheckMiterRootSpec` (`set_option framecalc.check true`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

private theorem bv_u32_ofNat_eq_iff {x c : Nat} (hx : x < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 x = BitVec.ofNat 32 c) ↔ x = c := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at ht
  · intro h; subst h; rfl

private theorem bv_nodesOff64_eq {nv nc : Nat} (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) :
    ((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
      (BitVec.ofNat 32 nc).setWidth 64).toNat = nodesOff nv nc := by
  unfold nodesOff
  have h1 : ((BitVec.ofNat 32 nv).setWidth 64).toNat = nv := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : ((BitVec.ofNat 32 nc).setWidth 64).toNat = nc := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc,
      Nat.mod_eq_of_lt (by omega)]
  have hsh : ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)).toNat = 2 * nv := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, hsh, h2,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv_nodeWord64_eq {nv nc idx : Nat}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hidx : idx < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64)).toNat = nodesOff nv nc + 5 * idx := by
  have hnw := bv_nodesOff64_eq hnv hnc
  have hi : ((BitVec.ofNat 32 idx).setWidth 64).toNat = idx := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx,
      Nat.mod_eq_of_lt (by omega)]
  have h5 : ((BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64)).toNat = 5 * idx := by
    rw [BitVec.toNat_mul, hi, show (5 : BitVec 64).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_add, hnw, h5, Nat.mod_eq_of_lt (by unfold nodesOff; omega)]

private theorem bv_nodeWord64_add1_eq {nv nc idx : Nat}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hidx : idx < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64) + (1 : BitVec 64)).toNat =
      nodesOff nv nc + 5 * idx + 1 := by
  rw [BitVec.toNat_add, bv_nodeWord64_eq hnv hnc hidx, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by unfold nodesOff; omega)]

private theorem bv_nodeWord64_add2_eq {nv nc idx : Nat}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hidx : idx < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64) + (2 : BitVec 64)).toNat =
      nodesOff nv nc + 5 * idx + 2 := by
  rw [BitVec.toNat_add, bv_nodeWord64_eq hnv hnc hidx, show (2 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by unfold nodesOff; omega)]

local macro "art_call" h:term : tactic =>
  `(tactic| refine wp_call_of_spec _ _ ($h _ _ _ _ ?_) <;>
    try dsimp only [vals, Arg.val, Prod.fst, Prod.snd])

private theorem art_wp_group {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (bodies : Tup Cont sig → Blocks Val Cont rs sig)
    (k : Tup Cont sig → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.group bodies k) m =
      ∀ Js, Closed Γ Q X (bodies Js) Js → wp Γ Q X (k Js) m := rfl

private theorem art_closed_cons {Γ : Env} {rs : List Ty} {ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (b : Tup Val ts → Expr Val Cont rs)
    (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m, wp Γ Q X (b xs) m → Js.1 xs m) ∧ Closed Γ Q X bs Js.2) := rfl

private theorem art_wp_ret {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (vs : Tup (Arg Val) rs) (m : Mem 64) :
    wp Γ Q X (.ret vs) m = Q (vals vs) m := rfl

/-- FrameCalc WP soundness proof for `bv_check_miter_root` against `bvCheckMiterRootSpec`. -/
public theorem bv_check_miter_root_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) :
    bvCheckMiterRootSpec.Le (Func.wp Γ bv_check_miter_root_body) := by
  rintro ⟨progPtr, ⟨⟩⟩ m Q X ⟨progBytes, R, hv, hfit, hm, hQ⟩
  have hlen32 := hv.len_ge
  have htot := hv.total_len
  have hrt_lt := hv.root_lt
  have hnv_lt : u32At progBytes 2 < 2 ^ 32 := u32At_lt progBytes 2
  have hnc_lt : u32At progBytes 4 < 2 ^ 32 := u32At_lt progBytes 4
  have hnn_lt : u32At progBytes 3 < 2 ^ 32 := u32At_lt progBytes 3
  have hrt_32 : u32At progBytes 5 < 2 ^ 32 := u32At_lt progBytes 5
  unfold Func.wp bv_check_miter_root_body
  art_call hRead
  refine ⟨progBytes, R, hfit, by c0_bv_omega [hlen32], hm, ?_⟩
  dsimp only
  rw [show (2 : BitVec 64).toNat = 2 from rfl]
  art_call hRead
  refine ⟨progBytes, R, hfit, by c0_bv_omega [hlen32], hm, ?_⟩
  dsimp only
  rw [show (4 : BitVec 64).toNat = 4 from rfl]
  art_call hRead
  refine ⟨progBytes, R, hfit, by c0_bv_omega [hlen32], hm, ?_⟩
  dsimp only
  rw [show (5 : BitVec 64).toNat = 5 from rfl]
  sym =>
    fsteps_nogrp
    ftactic =>
      have htot_r :
          4 * (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
            5 * (u32At progBytes 5 + 1)) ≤ progBytes.length := by
        unfold nodesOff at *; omega
      have hrb0 := bv_nodeWord64_eq hnv_lt hnc_lt hrt_32
      art_call hRead
      refine ⟨progBytes, R, hfit, by rw [hrb0]; omega, hm, ?_⟩
      dsimp only
      rw [hrb0]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hne : u32At progBytes
                (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5) ≠
                opBNot := by
              intro h
              exact hc (by rw [h]; rfl)
            exact ⟨fun h => absurd h Bool.false_ne_true, fun hmit => absurd hmit.1 hne⟩
        · ftactic =>
            have hr_op : u32At progBytes
                (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5) =
                opBNot := by
              have hrop_lt := u32At_lt progBytes
                (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5)
              exact (bv_u32_ofNat_eq_iff hrop_lt (by unfold opBNot; decide)).mp hc
            have hw_r : u32At progBytes
                (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5 + 1) =
                1 := by
              have hv_r := hv.nodes_ok (u32At progBytes 5) hrt_lt
              by_cases h1 : u32At progBytes
                  (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * u32At progBytes 5 + 1) =
                  1
              · exact h1
              · rw [validNodeAt_w_ne1 (by rw [hr_op]; unfold opAshr opBNot; decide)
                  (by rw [hr_op]; unfold opBNot; decide) h1] at hv_r
                cases hv_r
            have hval_r := hv.nodes_ok (u32At progBytes 5) hrt_lt
            rw [validNodeAt_bnot hr_op hw_r] at hval_r
            dsimp only at hval_r
            have heq_lt : miterEqNode progBytes < u32At progBytes 5 := by
              split at hval_r
              · cases hval_r
              · unfold miterEqNode; omega
            have heq_lt_nn : miterEqNode progBytes < u32At progBytes 3 := by omega
            have heq_32 : miterEqNode progBytes < 2 ^ 32 := by omega
            have hrb2 := bv_nodeWord64_add2_eq hnv_lt hnc_lt hrt_32
            sym =>
              fsteps_nogrp
              ftactic =>
                art_call hRead
                refine ⟨progBytes, R, hfit, by rw [hrb2]; omega, hm, ?_⟩
                dsimp only
                rw [hrb2]
                have heb0 := bv_nodeWord64_eq hnv_lt hnc_lt heq_32
                unfold miterEqNode at heb0
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    art_call hRead
                    refine ⟨progBytes, R, hfit,
                      by rw [heb0]; unfold miterEqNode at *; unfold nodesOff at *; omega, hm, ?_⟩
                    dsimp only
                    rw [heb0]
                    have heop_lt := u32At_lt progBytes
                      (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                        5 * u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                          5 * u32At progBytes 5 + 2))
                    generalize heop_def : u32At progBytes
                      (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                        5 * u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                          5 * u32At progBytes 5 + 2)) = eop at heop_lt ⊢
                    c0_hstraight
                    c0_hsplit
                    · c0_hstraight
                      have hne : u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * miterEqNode progBytes) ≠ opEq := by
                        intro h
                        rw [show miterEqNode progBytes = u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * u32At progBytes 5 + 2) from rfl, heop_def] at h
                        exact hc (by rw [h]; rfl)
                      exact hQ false ⟨fun h => absurd h Bool.false_ne_true,
                        fun hmit => absurd hmit.2.1 hne⟩
                    · unfold u32Bound at heop_lt
                      have he_op_v : eop = opEq :=
                        (bv_u32_ofNat_eq_iff heop_lt (by unfold opEq; decide)).mp hc
                      have he_op : u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * miterEqNode progBytes) = opEq := by
                        rw [show miterEqNode progBytes = u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * u32At progBytes 5 + 2) from rfl, heop_def]
                        exact he_op_v
                      have hw_eq : u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * miterEqNode progBytes + 1) = 1 := by
                        have hv_e := hv.nodes_ok (miterEqNode progBytes) heq_lt_nn
                        by_cases h1 : u32At progBytes
                            (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                              5 * miterEqNode progBytes + 1) = 1
                        · exact h1
                        · rw [validNodeAt_w_ne1 (by rw [he_op]; unfold opAshr opEq; decide)
                            (by rw [he_op]; unfold opEq; decide) h1] at hv_e
                          cases hv_e
                      have hval_e := hv.nodes_ok (miterEqNode progBytes) heq_lt_nn
                      rw [validNodeAt_cmp (by rw [he_op]; unfold opAshr opEq; decide)
                        (by rw [he_op]; unfold opUlt opEq; decide) hw_eq] at hval_e
                      dsimp only at hval_e
                      have hlhs_lt : miterLhsNode progBytes < miterEqNode progBytes := by
                        split at hval_e
                        · cases hval_e
                        · rename_i hor
                          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hor
                          unfold miterLhsNode; exact hor.1
                      have hlhs_lt_nn : miterLhsNode progBytes < u32At progBytes 3 := by omega
                      have hlhs_32 : miterLhsNode progBytes < 2 ^ 32 := by omega
                      have heb2 := bv_nodeWord64_add2_eq hnv_lt hnc_lt heq_32
                      unfold miterEqNode at heb2
                      c0_hstraight
                      art_call hRead
                      refine ⟨progBytes, R, hfit,
                        by rw [heb2]; unfold miterEqNode at *; unfold nodesOff at *; omega,
                        hm, ?_⟩
                      dsimp only
                      rw [heb2]
                      have hlb1 := bv_nodeWord64_add1_eq hnv_lt hnc_lt hlhs_32
                      unfold miterLhsNode miterEqNode at hlb1
                      c0_hstraight
                      art_call hRead
                      refine ⟨progBytes, R, hfit,
                        by
                          rw [hlb1]
                          unfold miterLhsNode miterEqNode at *
                          unfold nodesOff at *
                          omega,
                        hm, ?_⟩
                      dsimp only
                      rw [hlb1]
                      have hew_lt : miterWidth progBytes < 2 ^ 32 := u32At_lt progBytes
                        (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                          5 * miterLhsNode progBytes + 1)
                      rw [show u32At progBytes
                          (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                            5 * u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                              5 * u32At progBytes (nodesOff (u32At progBytes 2)
                                (u32At progBytes 4) + 5 * u32At progBytes 5 + 2) + 2) + 1) =
                          miterWidth progBytes from rfl]
                      generalize hew_def : miterWidth progBytes = ew at hew_lt ⊢
                      rw [art_wp_group]
                      intro Js hJs
                      rw [art_closed_cons] at hJs
                      c0_hstraight
                      c0_hsplit
                      · have hw1_v : 1 ≤ ew := by
                          simpa [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hew_lt] using hc
                        have hw1 : 1 ≤ miterWidth progBytes := hew_def ▸ hw1_v
                        clear hc
                        c0_hstraight
                        c0_hsplit
                        · c0_hstraight
                          refine hJs.1 (true, ()) m ?_
                          rw [art_wp_ret]; dsimp only [vals, Arg.val]
                          have hw128_v : ew ≤ 128 := by
                            simpa [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hew_lt] using hc
                          exact hQ true ⟨fun _ => ⟨hr_op, he_op, hw1, hew_def ▸ hw128_v⟩,
                            fun _ => rfl⟩
                        · c0_hstraight
                          refine hJs.1 (false, ()) m ?_
                          rw [art_wp_ret]; dsimp only [vals, Arg.val]
                          exact hQ false ⟨fun h => absurd h Bool.false_ne_true, fun hmit => by
                            have hw128 : ew ≤ 128 := hew_def ▸ hmit.2.2.2
                            have hgt : 128 < ew := by
                              simpa [BitVec.ule, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hew_lt] using hc
                            omega⟩
                      · c0_hstraight
                        refine hJs.1 (false, ()) m ?_
                        rw [art_wp_ret]; dsimp only [vals, Arg.val]
                        exact hQ false ⟨fun h => absurd h Bool.false_ne_true, fun hmit => by
                          have hw1 : 1 ≤ ew := hew_def ▸ hmit.2.2.1
                          have hlt : ew < 1 := by
                            simpa [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hew_lt] using hc
                          omega⟩

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
