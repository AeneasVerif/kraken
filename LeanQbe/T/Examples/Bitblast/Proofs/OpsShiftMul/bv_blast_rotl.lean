/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotl
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_rotl` (`Proofs.OpsShiftMul.bv_blast_rotl`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

/-- FrameCalc WP soundness proof for `bv_blast_rotl` against `bvBlastRotlSpec`. -/
public theorem bv_blast_rotl_wp (Γ : Env)
    (hSlice : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastRotlSpec xs m Q X →
      Func.wp Γ bv_blast_rotl_body xs m Q X := by
  rintro ⟨h, aOff, w, n, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hcap, hm, hQ⟩
  let okFn : BVHdrState → Bool := fun hd =>
    decide (hd.oom = 0#32 ∧ sliceOkBool hd aOff w = true ∧
      w.toNat ≤ hd.lits_cap.toNat - hd.lits_len.toNat)
  let r : Nat := n.toNat % w.toNat
  let idxFn : Nat → Nat := fun j => aOff.toNat + (if j < r then w.toNat - r + j else j - r)
  unfold Func.wp bv_blast_rotl_body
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
              (sep_cast ‹_› (by ac_rfl)) hQ
      · intro J_bad hJ_bad
        sym =>
          fsteps
          · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
          · ftactic =>
              have hoom0 : hdr.oom = 0#32 := by c0_grind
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
                            have hw0 : w = 0#32 := by c0_grind
                            simp only [hcond] at hm; rw [← hoom0] at hm
                            exact pureOp_ok_close (ok := okFn) hok_t hoom0 rfl (fun _ _ => rfl)
                              (fun j hj => by rw [hw0] at hj; cases hj)
                              (sep_cast hm (by ac_rfl)) hQ
                        · ftactic =>
                            simp only [hcond] at hm; rw [← hoom0] at hm
                            have hw_pos : 0 < w.toNat := by c0_grind
                            have hr_eq : (n % w).toNat = r := BitVec.toNat_umod
                            have hr_lt : r < w.toNat := Nat.mod_lt _ hw_pos
                            refine wp_while_state
                              (α := BitVec 32 × List (BitVec 32))
                              (fun (j, _) => (j, ())) (fun (j, _) => w.toNat - j.toNat)
                              (pureOpLoopInv h hdr1 hdr.lits_len.toNat w litsPool idxFn R) ?_ ?_
                            · intro J hJ
                              exact hJ (0#32, litsPool) _
                                ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
                                  fun _ hk => absurd hk (Nat.not_lt_zero _),
                                  by dsimp +zetaDelta only [hdr1]; exact sep_cast hm (by ac_rfl)⟩
                            · intro J ⟨j, lp⟩ ml ⟨hj_le, hlp_len, hpre, hin, hml⟩ ih
                              have hout_nw : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                                have := hdr.lits_cap.isLt; c0_grind
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hj_lt : j.toNat < w.toNat := by c0_grind
                                    have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                                      have := w.isLt; c0_grind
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
                                          exact ih (j + 1#32, lp') _ (by dsimp only; c0_grind)
                                            ⟨by c0_grind, hlen', hpre', hj1 ▸ hin', hm'⟩
                                    · intro J_if hJ_if
                                      have hwr_lt : hdr.lits_len.toNat + j.toNat < lp.length := by
                                        rw [hlp_len]; c0_grind
                                      have hrd2_lt :
                                          aOff.toNat + (j.toNat - n.toNat % w.toNat) <
                                            lp.length := by
                                        rw [hlp_len]; c0_grind
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hjr : j.toNat < r := by
                                              have : j.toNat < (n % w).toNat := by c0_grind
                                              c0_grind
                                            have hrd1_lt :
                                                aOff.toNat +
                                                  (w.toNat - n.toNat % w.toNat + j.toNat) <
                                                  lp.length := by
                                              rw [hlp_len]; c0_grind
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                rename_i m_st pk pk_h _ hm_st
                                                have hidx : idxFn j.toNat =
                                                    aOff.toNat + (w.toNat - r + j.toNat) := by
                                                  dsimp only [idxFn]
                                                  split <;> first | rfl | contradiction
                                                have hstep := pureOp_loop_step (idxFn := idxFn)
                                                  (srcIdx :=
                                                    aOff.toNat +
                                                      (w.toNat - n.toNat % w.toNat + j.toNat))
                                                  hlp_len hpre hin hwr_lt (by c0_grind)
                                                  hrd1_lt hidx.symm
                                                exact ⟨pk, pk_h ▸ hstep.1, pk_h ▸ hstep.2.1,
                                                  pk_h ▸ hstep.2.2, sep_cast hm_st (by ac_rfl)⟩
                                        · ftactic =>
                                            have hjr : ¬ j.toNat < r := by
                                              have : ¬ j.toNat < (n % w).toNat := by c0_grind
                                              c0_grind
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                rename_i m_st pk pk_h _ hm_st
                                                have hidx : idxFn j.toNat =
                                                    aOff.toNat + (j.toNat - r) := by
                                                  dsimp only [idxFn]
                                                  split <;> first | rfl | contradiction
                                                have hstep := pureOp_loop_step (idxFn := idxFn)
                                                  (srcIdx :=
                                                    aOff.toNat + (j.toNat - n.toNat % w.toNat))
                                                  hlp_len hpre hin hwr_lt (by c0_grind)
                                                  hrd2_lt hidx.symm
                                                exact ⟨pk, pk_h ▸ hstep.1, pk_h ▸ hstep.2.1,
                                                  pk_h ▸ hstep.2.2, sep_cast hm_st (by ac_rfl)⟩
                                · ftactic =>
                                    have hj_eq : j.toNat = w.toNat := by c0_grind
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
                          simp only [hoom1] at hm
                          exact pureOp_oom_close (ok := okFn) hfail (sep_cast hm (by ac_rfl)) hQ
                · ftactic =>
                    exact ⟨rfl, Or.inr (by cases hok : sliceOkBool hdr aOff w <;> simp_all)⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
