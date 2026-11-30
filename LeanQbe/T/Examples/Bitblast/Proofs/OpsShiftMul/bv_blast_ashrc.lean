/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashrc
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_blast_ashrc` (`Proofs.OpsShiftMul.bv_blast_ashrc`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

attribute [local framecalc] bvHdrMem_eq_bytes

/-- FrameCalc WP soundness proof for `bv_blast_ashrc` against `bvBlastAshrcSpec`. -/
public theorem bv_blast_ashrc_wp (Γ : Env)
    (hSlice : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastAshrcSpec xs m Q X →
      Func.wp Γ bv_blast_ashrc_body xs m Q X := by
  rintro ⟨h, aOff, w, n, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hcap, hm, hQ⟩
  let okFn : BVHdrState → Bool := fun hd =>
    decide (hd.oom = 0#32 ∧ sliceOkBool hd aOff w = true ∧
      w.toNat ≤ hd.lits_cap.toNat - hd.lits_len.toNat)
  let idxFn : Nat → Nat := fun j =>
    aOff.toNat + (if n.toNat + j < w.toNat then n.toNat + j else w.toNat - 1)
  unfold Func.wp bv_blast_ashrc_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun mb => mb = m ∧ (hdr.oom ≠ 0#32 ∨ sliceOkBool hdr aOff w = false)) ?_ ?_
      · intro _ mb ⟨hmb, hbad⟩; subst hmb
        sym =>
          fsteps
          ftactic =>
            exact pureOp_oom_close (ok := okFn) (pureOp_bad_decide_false hbad)
              (by framecalc) hQ
      · intro J_bad hJ_bad
        sym =>
          fsteps
          · ftactic => exact ⟨rfl, Or.inl (by bv_omega)⟩
          · ftactic =>
              have hoom0 : hdr.oom = 0#32 := by bv_omega
              fcall hSlice
              sym =>
                fsteps
                · ftactic =>
                    have hsl_t : sliceOkBool hdr aOff w = true := by
                      cases hok : sliceOkBool hdr aOff w <;> simp_all
                    clear hJ_bad
                    have hsl' := hsl_t; rw [sliceOkBool_true_iff] at hsl'
                    by_cases hfit : w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat
                    · have ⟨hcond, hbd_all⟩ := pureOp_guard_false_alloc hcap hoom0 hsl_t hfit
                      fcall hAlloc
                      have hok_t : okFn hdr = true := by simp [okFn, hoom0, hsl_t, hfit]
                      let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + w }
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hw0 : w = 0#32 := by bv_omega
                            exact pureOp_ok_close (ok := okFn) hok_t hoom0 rfl (fun _ _ => rfl)
                              (fun j hj => by rw [hw0] at hj; cases hj) (by framecalc) hQ
                        · ftactic =>
                            have hw_pos : 0 < w.toNat := by bv_omega
                            have hsign_nw : aOff.toNat + (w.toNat - 1) < 2 ^ 32 := by
                              have := hdr.lits_cap.isLt; omega
                            have hsign_toNat :
                                (aOff + (w - 1#32)).toNat = aOff.toNat + (w.toNat - 1) := by
                              have hw1 : (w - 1#32).toNat = w.toNat - 1 := by bv_omega
                              rw [BitVec.toNat_add, hw1, Nat.mod_eq_of_lt hsign_nw]
                            refine wp_while_state
                              (α := BitVec 32 × List (BitVec 32))
                              (fun (j, _) => (j, ())) (fun (j, _) => w.toNat - j.toNat)
                              (pureOpLoopInv h hdr1 hdr.lits_len.toNat w litsPool idxFn R) ?_ ?_
                            · intro J hJ
                              exact hJ (0#32, litsPool) _
                                ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
                                  fun _ hk => absurd hk (Nat.not_lt_zero _), by framecalc⟩
                            · intro J ⟨j, lp⟩ ml ⟨hj_le, hlp_len, hpre, hin, hml⟩ ih
                              have hout_nw : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                                have := hdr.lits_cap.isLt; omega
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hj_lt : j.toNat < w.toNat := by bv_omega
                                    have hout_idx :
                                        (hdr.lits_len + j).toNat =
                                        hdr.lits_len.toNat + j.toNat := by
                                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hout_nw]
                                    have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                                      have := w.isLt; bv_omega
                                    refine wp_join0 (fun m' => ∃ lp' : List (BitVec 32),
                                      lp'.length = litsPool.length ∧
                                      (∀ p < hdr.lits_len.toNat,
                                        lp'.getD p 0#32 = litsPool.getD p 0#32) ∧
                                      (∀ k < j.toNat + 1, lp'.getD (hdr.lits_len.toNat + k) 0#32 =
                                        litsPool.getD (idxFn k) 0#32) ∧
                                      (bvHdrMem h hdr1 ⋆
                                        array (t := i32) hdr1.lits_ptr lp' ⋆ R) m') ?_ ?_
                                    · intro _ m' ⟨lp', hlen', hpre', hin', hm'⟩
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          exact ih (j + 1#32, lp') _ (by dsimp only; omega)
                                            ⟨by omega, hlen', hpre', hj1 ▸ hin', by framecalc⟩
                                    · intro J_if hJ_if
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            have hnj : n.toNat + j.toNat < w.toNat := by bv_omega
                                            have hidx : idxFn j.toNat =
                                                aOff.toNat + (n.toNat + j.toNat) := by
                                              dsimp only [idxFn]
                                              split <;> first | rfl | contradiction
                                            have hn64 : n.toNat < 2 ^ 64 :=
                                              Nat.lt_trans n.isLt (by decide)
                                            have hj64 : j.toNat < 2 ^ 64 :=
                                              Nat.lt_trans j.isLt (by decide)
                                            have hnj64 : n.toNat + j.toNat < 2 ^ 64 := by omega
                                            have hnj32 : n.toNat + j.toNat < 2 ^ 32 := by
                                              have := w.isLt; omega
                                            have hsum32 :
                                                ((n.setWidth 64 + j.setWidth 64).setWidth 32).toNat
                                                  = n.toNat + j.toNat := by
                                              rw [BitVec.toNat_setWidth, BitVec.toNat_add,
                                                BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                                                Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hj64,
                                                Nat.mod_eq_of_lt hnj64, Nat.mod_eq_of_lt hnj32]
                                            have hsrc_idx :
                                                (aOff +
                                                  (n.setWidth 64 + j.setWidth 64).setWidth 32).toNat
                                                  = idxFn j.toNat := by
                                              have hnw :
                                                  aOff.toNat + (n.toNat + j.toNat) < 2 ^ 32 := by
                                                have := hdr.lits_cap.isLt; omega
                                              rw [BitVec.toNat_add, hsum32, Nat.mod_eq_of_lt hnw,
                                                hidx]
                                            have hsrc_lt :
                                                (aOff +
                                                  (n.setWidth 64 + j.setWidth 64).setWidth 32).toNat
                                                  < lp.length := by
                                              rw [hsrc_idx, hidx, hlp_len]; omega
                                            have hstep := pureOp_loop_step (idxFn := idxFn)
                                              (srcIdx := (aOff +
                                                (n.setWidth 64 + j.setWidth 64).setWidth 32).toNat)
                                              hlp_len hpre hin (by rw [hlp_len]; omega)
                                              (by rw [hsrc_idx, hidx]; omega)
                                              hsrc_lt hsrc_idx
                                            rw [← hout_idx] at hstep
                                            exact ⟨_, hstep.1, hstep.2.1, hstep.2.2, by framecalc⟩
                                        · ftactic =>
                                            have hnj : ¬ n.toNat + j.toNat < w.toNat := by bv_omega
                                            have hidx : idxFn j.toNat =
                                                aOff.toNat + (w.toNat - 1) := by
                                              dsimp only [idxFn]
                                              split <;> first | rfl | contradiction
                                            have hv :
                                                litsPool[(aOff + (w - 1#32)).toNat] =
                                                litsPool.getD (idxFn j.toNat) 0#32 := by
                                              rw [← ops_getD_eq_getElem litsPool 0#32, hsign_toNat,
                                                hidx]
                                            have hstep := pureOp_loop_step_val (idxFn := idxFn)
                                              hlp_len hpre hin (by rw [hlp_len]; omega) hv
                                            rw [← hout_idx] at hstep
                                            exact ⟨_, hstep.1, hstep.2.1, hstep.2.2, by framecalc⟩
                                · ftactic =>
                                    have hj_eq : j.toNat = w.toNat := by bv_omega
                                    exact pureOp_ok_close (ok := okFn) hok_t hoom0 hlp_len hpre
                                      (fun k hk => hin k (hj_eq ▸ hk)) hml hQ
                    · have hfail : okFn hdr = false := by simp [okFn, hoom0, hsl_t, hfit]
                      have hno : ¬ (hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
                          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat) := fun h => hfit h.2.2
                      have hoom1 : (if hdr.oom ≠ 0#32 then hdr.oom else 1#32) = 1#32 :=
                        ite_eq_right (fun h => h hoom0)
                      fcall hAlloc
                      sym =>
                        fsteps
                        ftactic =>
                          exact pureOp_oom_close (ok := okFn) hfail (by framecalc) hQ
                · ftactic =>
                    exact ⟨rfl, Or.inr (by cases hok : sliceOkBool hdr aOff w <;> simp_all)⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
