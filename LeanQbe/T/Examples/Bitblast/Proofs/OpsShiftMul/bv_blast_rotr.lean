/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotr
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_blast_rotr` (`Proofs.OpsShiftMul.bv_blast_rotr`)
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
open LeanQbe.T.ProofUtil

open scoped LeanQbe.T.C0Grind

private theorem mod32_sub_eq {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    (2 ^ 32 - b + a) % 2 ^ 32 = a - b := by
  rw [show 2 ^ 32 - b + a = 2 ^ 32 + (a - b) by c0_grind, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by c0_grind)]

/-- FrameCalc WP soundness proof for `bv_blast_rotr` against `bvBlastRotrSpec`. -/
public theorem bv_blast_rotr_wp (Γ : Env)
    (hSlice : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastRotrSpec xs m Q X →
      Func.wp Γ bv_blast_rotr_body xs m Q X := by
  rintro ⟨h, aOff, w, n, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hcap, hm, hQ⟩
  let okFn : BVHdrState → Bool := fun hd =>
    decide (hd.oom = 0#32 ∧ sliceOkBool hd aOff w = true ∧
      w.toNat ≤ hd.lits_cap.toNat - hd.lits_len.toNat)
  let r : Nat := n.toNat % w.toNat
  let cut : Nat := w.toNat - r
  let idxFn : Nat → Nat := fun j => aOff.toNat + (if j < cut then r + j else j - cut)
  unfold Func.wp bv_blast_rotr_body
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
              (by fperm) hQ
      · intro J_bad hJ_bad
        sym =>
          fsteps
          · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic =>
              have hoom0 : hdr.oom = 0#32 := hc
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
                            have hw0 : w = 0#32 := hc
                            simp only [hcond] at hm; rw [← hoom0] at hm
                            exact pureOp_ok_close (ok := okFn) hok_t hoom0 rfl (fun _ _ => rfl)
                              (fun j hj => by rw [hw0] at hj; cases hj) (by fperm hm) hQ
                        · ftactic =>
                            simp only [hcond] at hm; rw [← hoom0] at hm
                            have hw_pos : 0 < w.toNat :=
                              Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
                            have hr_eq : (n % w).toNat = r := BitVec.toNat_umod
                            have hr_lt : r < w.toNat := Nat.mod_lt _ hw_pos
                            have hcut_eq : (w - n % w).toNat = cut :=
                              BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt
                                (hr_eq ▸ hr_lt))) ▸ congrArg (w.toNat - ·) hr_eq
                            refine wp_while_state
                              (α := BitVec 32 × List (BitVec 32))
                              (fun (j, _) => (j, ())) (fun (j, _) => w.toNat - j.toNat)
                              (pureOpLoopInv h hdr1 hdr.lits_len.toNat w litsPool idxFn R) ?_ ?_
                            · intro J hJ
                              exact hJ (0#32, litsPool) _
                                ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
                                  fun _ hk => absurd hk (Nat.not_lt_zero _),
                                  by dsimp +zetaDelta only [hdr1]; fperm hm⟩
                            · intro J ⟨j, lp⟩ ml ⟨hj_le, hlp_len, hpre, hin, hml⟩ ih
                              have hout_nw : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                                have := hdr.lits_cap.isLt; c0_grind
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hj_lt : j.toNat < w.toNat := hc
                                    have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                                      rw [BitVec.toNat_add,
                                        show (1#32 : BitVec 32).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj_lt w.isLt)]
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
                                          exact ih (j + 1#32, lp') _
                                            (by
                                              dsimp only; rw [hj1]
                                              exact Nat.sub_succ_lt_self _ _ hj_lt)
                                            ⟨hj1 ▸ hj_lt, hlen', hpre', hj1 ▸ hin', hm'⟩
                                    · intro J_if hJ_if
                                      have hwr_lt : hdr.lits_len.toNat + j.toNat < lp.length :=
                                        hlp_len.symm ▸ Nat.lt_of_lt_of_le
                                          (Nat.add_lt_add_left hj_lt _) hbd_all
                                      have hlits_le_lp : hdr.lits_len.toNat ≤ lp.length :=
                                        hlp_len.symm ▸ hcap.symm ▸ hsl'.1
                                      have ha_add_w : aOff.toNat + w.toNat ≤ hdr.lits_len.toNat :=
                                        Nat.add_comm w.toNat aOff.toNat ▸
                                          Nat.add_le_of_le_sub hsl'.2.2.1 hsl'.2.2.2
                                      have hrd2_lt : aOff.toNat +
                                          (j.toNat - (w.toNat - n.toNat % w.toNat)) < lp.length :=
                                        Nat.lt_of_lt_of_le (Nat.add_lt_add_left
                                          (Nat.lt_of_le_of_lt (Nat.sub_le ..) hj_lt) _)
                                          (Nat.le_trans ha_add_w hlits_le_lp)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hjc : j.toNat < cut := by
                                              rwa [mod32_sub_eq (Nat.le_of_lt (hr_eq ▸ hr_lt))
                                                w.isLt, hr_eq] at hc
                                            have hrj_lt : n.toNat % w.toNat + j.toNat < w.toNat :=
                                              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjc _)
                                                (Nat.le_of_eq (Nat.add_sub_of_le
                                                  (Nat.le_of_lt hr_lt)))
                                            have hrd1_lt : aOff.toNat +
                                                (n.toNat % w.toNat + j.toNat) < lp.length :=
                                              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrj_lt _)
                                                (Nat.le_trans ha_add_w hlits_le_lp)
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                rename_i m_st pk pk_h hpk hm_st
                                                have hidx : idxFn j.toNat =
                                                    aOff.toNat + (r + j.toNat) := by
                                                  dsimp only [idxFn]
                                                  split <;> first | rfl | contradiction
                                                have hstep := pureOp_loop_step (idxFn := idxFn)
                                                  (srcIdx := aOff.toNat + (r + j.toNat))
                                                  hlp_len hpre hin hwr_lt
                                                  (Nat.lt_of_lt_of_le
                                                    (Nat.add_lt_add_left hrj_lt _) ha_add_w)
                                                  hrd1_lt hidx.symm
                                                exact ⟨pk, pk_h ▸ hstep.1, pk_h ▸ hstep.2.1,
                                                  pk_h ▸ hstep.2.2, (by fperm hm_st)⟩
                                        · ftactic =>
                                            have hjc : ¬ j.toNat < cut := by
                                              rwa [mod32_sub_eq (Nat.le_of_lt (hr_eq ▸ hr_lt))
                                                w.isLt, hr_eq] at hc
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                rename_i m_st pk pk_h hpk hm_st
                                                have hidx : idxFn j.toNat =
                                                    aOff.toNat + (j.toNat - cut) := by
                                                  dsimp only [idxFn]
                                                  split <;> first | rfl | contradiction
                                                have hstep := pureOp_loop_step (idxFn := idxFn)
                                                  (srcIdx := aOff.toNat + (j.toNat - cut))
                                                  hlp_len hpre hin hwr_lt
                                                  (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
                                                    (Nat.lt_of_le_of_lt (Nat.sub_le ..) hj_lt) _)
                                                    ha_add_w)
                                                  hrd2_lt hidx.symm
                                                exact ⟨pk, pk_h ▸ hstep.1, pk_h ▸ hstep.2.1,
                                                  pk_h ▸ hstep.2.2, (by fperm hm_st)⟩
                                · ftactic =>
                                    have hj_eq : j.toNat = w.toNat :=
                                      Nat.le_antisymm hj_le (Nat.not_lt.mp hc)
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
                          exact pureOp_oom_close (ok := okFn) hfail (by fperm hm) hQ
                · ftactic =>
                    exact ⟨rfl, Or.inr (by cases hok : sliceOkBool hdr aOff w <;> simp_all)⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
