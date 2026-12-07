/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_sift
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_less
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_reducible_sift` (`Proofs.Reduce.kissat_reducible_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Reduce

/-- FrameCalc WP soundness proof for `kissat_reducible_sift` against `reducibleSiftSpec`. -/
public theorem kissat_reducible_sift_wp (Γ : Env)
    (hLess : Γ.Has "kissat_reducible_less" reducibleLessSpec) :
    ∀ xs m Q X, reducibleSiftSpec xs m Q X →
      Func.wp Γ kissat_reducible_sift_body xs m Q X := by
  rintro ⟨arp, rrp, start, n, ⟨⟩⟩ m Q X ⟨ar, rr, R, hst, hn_rr, hn62, hrefs, hm, hQ⟩
  unfold Func.wp kissat_reducible_sift_body
  let Inv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (idx, rr1) m1 =>
    idx.toNat ≤ n.toNat ∧ rr1.length = rr.length ∧
    (∀ k, n.toNat ≤ k → rr1[k]? = rr[k]?) ∧
    RedRefsSubset rr rr1 n.toNat ∧
    (array (t := i32) arp ar ⋆ array (t := i32) rrp rr1 ⋆ R) m1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state
        (fun st => (st.1, ())) Inv
        (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat) Inv
        ?_ ?_ ?_
      · rintro _ ⟨idx, rr1⟩ m1 ⟨_, hlen1, hout1, hsub1, hm1⟩
        rw [Blocks.get_here]
        sym =>
          fsteps
          ftactic => exact hQ rr1 m1 hlen1 hout1 hsub1 hm1
      · rintro B L ⟨idx, rr1⟩ m1 hB hL ⟨hidx_le, hlen1, hout1, hsub1, hm1⟩
        rw [Blocks.get_here]
        dsimp only
        have hsh1 : idx <<< (1#64) = idx <<< (1 : Nat) := rfl
        have hch1_eq : (idx <<< (1#64) + 1#64).toNat = 2 * idx.toNat + 1 := by
          rw [hsh1]; exact bv64_shl1_add_toNat (by omega)
        have hch2_eq : (idx <<< (1#64) + 1#64 + 1#64).toNat = 2 * idx.toNat + 2 := by
          have : (idx <<< (1#64) + 1#64).toNat = 2 * idx.toNat + 1 := hch1_eq
          bv_omega
        sym =>
          fsteps_nogrp
          · ftactic => exact hB ⟨idx, rr1⟩ m1 ⟨hidx_le, hlen1, hout1, hsub1, hm1⟩
          · ftactic =>
              have hch1_lt : 2 * idx.toNat + 1 < n.toNat := by
                have h1 : ¬ n.toNat ≤ ((idx <<< (1#64)).toNat + (1#64).toNat) % 2 ^ 64 :=
                  by assumption
                have : ((idx <<< (1#64)).toNat + (1#64).toNat) % 2 ^ 64 =
                    (idx <<< (1#64) + 1#64).toNat := (BitVec.toNat_add _ _).symm
                omega
              let ch1 : BitVec 64 := idx <<< (1#64) + 1#64
              refine wp_join_group (ts := [i64])
                (fun (best, ()) mb =>
                  (array (t := i32) arp ar ⋆ array (t := i32) rrp rr1 ⋆ R) mb ∧
                  idx.toNat < best.toNat ∧ best.toNat < n.toNat)
                ?_ ?_
              · rintro _ ⟨best, ⟨⟩⟩ mb ⟨hmb, hbi, hbn⟩
                have hbest_rr : best.toNat < rr1.length := by omega
                have hidx_rr : idx.toNat < rr1.length := by omega
                have hb1 := redRefsBounded_of_subset hrefs hsub1
                have href_idx := redRefsBounded_getElem hb1 (by omega) hidx_rr
                have href_best := redRefsBounded_getElem hb1 hbn hbest_rr
                have hidx_div : (idx * 4#64).toNat / 4 = idx.toNat := by bv_omega
                have hbest_div : (best * 4#64).toNat / 4 = best.toNat := by bv_omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ ?_
                    dsimp only [LeanQbe.T.vals, Arg.val]
                    apply hLess
                    refine ⟨ar, array (t := i32) rrp rr1 ⋆ R,
                      by simpa only [hidx_div] using href_idx,
                      by simpa only [hbest_div] using href_best,
                      by framecalc, ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hsw := list_swap_subset (n := n.toNat) hidx_rr hbest_rr
                            (by omega) hbn
                          have hdec : n.toNat - best.toNat < n.toNat - idx.toNat := by omega
                          refine hL ⟨best,
                            (rr1.set idx.toNat (rr1[best.toNat]'hbest_rr)).set best.toNat
                              (rr1[idx.toNat]'hidx_rr)⟩ _ hdec
                            ⟨Nat.le_of_lt hbn, by simp [hlen1],
                             fun k hk => (hsw.1 k hk).trans (hout1 k hk),
                             redRefsSubset_trans hsub1 hsw.2, by framecalc⟩
                      · ftactic =>
                          exact hB ⟨idx, rr1⟩ mb ⟨hidx_le, hlen1, hout1, hsub1, by framecalc⟩
              · intro _ hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hch2_lt : 2 * idx.toNat + 2 < n.toNat := by
                        have h1 :
                            ((idx <<< (1#64)).toNat + (1#64).toNat +
                              (1#64).toNat) % 2 ^ 64 < n.toNat := by assumption
                        have : ((idx <<< (1#64)).toNat + (1#64).toNat +
                            (1#64).toNat) % 2 ^ 64 = 2 * idx.toNat + 2 := by
                          have : idx.toNat < 2 ^ 62 := by omega
                          bv_omega
                        omega
                      have hch1_rr : ch1.toNat < rr1.length := by dsimp only [ch1]; omega
                      have hch2_rr : (ch1 + 1#64).toNat < rr1.length := by
                        dsimp only [ch1]; omega
                      have hb1 := redRefsBounded_of_subset hrefs hsub1
                      have href_ch1 :=
                        redRefsBounded_getElem hb1 (by dsimp only [ch1]; omega) hch1_rr
                      have href_ch2 :=
                        redRefsBounded_getElem hb1 (by dsimp only [ch1]; omega) hch2_rr
                      have hch1_div :
                          ((idx <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 = ch1.toNat := by
                        dsimp only [ch1]; bv_omega
                      have hch2_div :
                          ((idx <<< (1 : Nat) + 1#64 + 1#64) * 4#64).toNat / 4 =
                            (ch1 + 1#64).toNat := by
                        dsimp only [ch1]; bv_omega
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hLess
                      refine ⟨ar, array (t := i32) rrp rr1 ⋆ R,
                        by simpa only [hch2_div] using href_ch2,
                        by simpa only [hch1_div] using href_ch1,
                        by framecalc, ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact ⟨by framecalc,
                              by change idx.toNat < (idx <<< (1#64) + 1#64).toNat; omega,
                              by change (idx <<< (1#64) + 1#64).toNat < n.toNat; omega⟩
                        · ftactic =>
                            exact ⟨by framecalc,
                              by change idx.toNat < (idx <<< (1#64) + 1#64 + 1#64).toNat; omega,
                              by change (idx <<< (1#64) + 1#64 + 1#64).toNat < n.toNat; omega⟩
                  · ftactic =>
                      exact ⟨hm1, by change idx.toNat < (idx <<< (1#64) + 1#64).toNat; omega,
                        by change (idx <<< (1#64) + 1#64).toNat < n.toNat; omega⟩
      · intro _ L _ hL
        exact hL ⟨start, rr⟩ m ⟨hst, rfl, fun _ _ => rfl, redRefsSubset_refl rr n.toNat, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
