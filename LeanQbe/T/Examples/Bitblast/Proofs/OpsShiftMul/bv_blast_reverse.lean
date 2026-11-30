/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_reverse
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_blast_reverse` (`Proofs.OpsShiftMul.bv_blast_reverse`)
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

/-- FrameCalc WP soundness proof for `bv_blast_reverse` against `bvBlastReverseSpec`. -/
public theorem bv_blast_reverse_wp (Γ : Env)
    (hSlice : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastReverseSpec xs m Q X →
      Func.wp Γ bv_blast_reverse_body xs m Q X := by
  rintro ⟨h, aOff, w, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hcap, hm, hQ⟩
  let okFn : BVHdrState → Bool := fun hd =>
    decide (hd.oom = 0#32 ∧ sliceOkBool hd aOff w = true ∧
      w.toNat ≤ hd.lits_cap.toNat - hd.lits_len.toNat)
  let idxFn : Nat → Nat := fun j => aOff.toNat + (w.toNat - 1 - j)
  unfold Func.wp bv_blast_reverse_body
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
                        ftactic =>
                          refine wp_while_state (α := BitVec 32 × List (BitVec 32))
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
                              fsteps
                              · ftactic =>
                                  have hj_lt : j.toNat < w.toNat := by bv_omega
                                  have hsub1 : (w - 1#32).toNat = w.toNat - 1 := by
                                    have := w.isLt; bv_omega
                                  have hsub2 : (w - 1#32 - j).toNat = w.toNat - 1 - j.toNat := by
                                    bv_omega
                                  have hsrc_nw : aOff.toNat + (w - 1#32 - j).toNat < 2 ^ 32 := by
                                    rw [hsub2]; have := hdr.lits_cap.isLt; omega
                                  have hsrc_lt : (aOff + (w - 1#32 - j)).toNat < lp.length := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsrc_nw, hlp_len]
                                    rw [hsub2]; omega
                                  have hout_lt : (hdr.lits_len + j).toNat < lp.length := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hout_nw, hlp_len]
                                    omega
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                                        have := w.isLt; bv_omega
                                      have hout_idx :
                                          (hdr.lits_len + j).toNat = hdr.lits_len.toNat + j.toNat :=
                                        by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hout_nw]
                                      have hsrc_idx :
                                          (aOff + (w - 1#32 - j)).toNat = idxFn j.toNat := by
                                        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsrc_nw, hsub2]
                                      have hstep := pureOp_loop_step (idxFn := idxFn)
                                        (srcIdx := (aOff + (w - 1#32 - j)).toNat)
                                        hlp_len hpre hin (by rw [hlp_len]; omega)
                                        (by rw [hsrc_idx]; dsimp only [idxFn]; omega)
                                        hsrc_lt hsrc_idx
                                      rw [← hout_idx] at hstep
                                      refine ih (j + 1#32, _) _ (by dsimp only; omega)
                                        ⟨by omega, hstep.1, hstep.2.1, hj1 ▸ hstep.2.2,
                                          by framecalc⟩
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
