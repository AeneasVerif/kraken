/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_replicate
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_replicate` (`Proofs.OpsShiftMul.bv_blast_replicate`)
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

private abbrev repLoopInv (h : BitVec 64) (hdr1 : BVHdrState) (litsLen : Nat)
    (aOff aw n : BitVec 32) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop) :
    (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (k, lp) ml =>
    k.toNat ≤ n.toNat ∧
    lp.length = litsPool.length ∧
    (∀ p < litsLen, lp.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ j < k.toNat * aw.toNat,
      lp.getD (litsLen + j) 0#32 = litsPool.getD (aOff.toNat + j % aw.toNat) 0#32) ∧
    (bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr lp ⋆ R) ml

/-- FrameCalc WP soundness proof for `bv_blast_replicate` against `bvBlastReplicateSpec`. -/
public theorem bv_blast_replicate_wp (Γ : Env)
    (hSlice : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hCopy : Γ.Has "bv_copy_lits" bvCopyLitsSpec) :
    ∀ xs m Q X, bvBlastReplicateSpec xs m Q X →
      Func.wp Γ bv_blast_replicate_body xs m Q X := by
  rintro ⟨h, aOff, aw, n, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hcap, hm, hQ⟩
  let okFn : BVHdrState → Bool := fun hd =>
    decide (hd.oom = 0#32 ∧ sliceOkBool hd aOff aw = true ∧
      aw.toNat * n.toNat ≤ hd.lits_cap.toNat - hd.lits_len.toNat)
  unfold Func.wp bv_blast_replicate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun mb => mb = m ∧ (hdr.oom ≠ 0#32 ∨ sliceOkBool hdr aOff aw = false)) ?_ ?_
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
                    have hsl_t : sliceOkBool hdr aOff aw = true := by
                      cases hok : sliceOkBool hdr aOff aw <;> simp_all
                    have htot := bv32_setWidth64_mul_toNat aw n
                    have haw64 : aw.toNat < 2 ^ 64 := Nat.lt_trans aw.isLt (by decide)
                    have hn64 : n.toNat < 2 ^ 64 := Nat.lt_trans n.isLt (by decide)
                    have hgt : aw.toNat * n.toNat > 0xFFFFFFFF := by
                      have hc' : BitVec.toNat 4294967295 <
                          aw.toNat % 2 ^ 64 * (n.toNat % 2 ^ 64) % 2 ^ 64 := ‹_›
                      rw [Nat.mod_eq_of_lt haw64, Nat.mod_eq_of_lt hn64,
                        Nat.mod_eq_of_lt (bv32_mul_lt_2p64 aw n)] at hc'
                      exact hc'
                    have hfail : okFn hdr = false := by
                      simp only [okFn, decide_eq_false_iff_not, not_and]
                      intro _ _ hle; have := hdr.lits_cap.isLt; c0_grind
                    exact pureOp_oom_close (ok := okFn) hfail (sep_cast ‹_› (by ac_rfl)) hQ
                · ftactic =>
                    have hsl_t : sliceOkBool hdr aOff aw = true := by
                      cases hok : sliceOkBool hdr aOff aw <;> simp_all
                    clear hJ_bad
                    have hsl' := hsl_t; rw [sliceOkBool_true_iff] at hsl'
                    have htot := bv32_setWidth64_mul_toNat aw n
                    have haw64 : aw.toNat < 2 ^ 64 := Nat.lt_trans aw.isLt (by decide)
                    have hn64 : n.toNat < 2 ^ 64 := Nat.lt_trans n.isLt (by decide)
                    have hle32 : aw.toNat * n.toNat ≤ 0xFFFFFFFF := by
                      have hc' : ¬ BitVec.toNat 4294967295 <
                          aw.toNat % 2 ^ 64 * (n.toNat % 2 ^ 64) % 2 ^ 64 := ‹_›
                      rw [Nat.mod_eq_of_lt haw64, Nat.mod_eq_of_lt hn64,
                        Nat.mod_eq_of_lt (bv32_mul_lt_2p64 aw n)] at hc'
                      have hnum : BitVec.toNat (4294967295 : BitVec 64) = 0xFFFFFFFF := by decide
                      rw [hnum] at hc'
                      exact Nat.le_of_not_lt hc'
                    have hcnt_eq : (aw.setWidth 64 * n.setWidth 64).setWidth 32 =
                        BitVec.ofNat 32 (aw.toNat * n.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_setWidth, htot, BitVec.toNat_ofNat]
                    have hcnt_toNat : (BitVec.ofNat 32 (aw.toNat * n.toNat)).toNat =
                        aw.toNat * n.toNat := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)]
                    rw [hcnt_eq]
                    by_cases hfit : aw.toNat * n.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat
                    · have ⟨hcond, hbd_all⟩ :=
                        pureOp_guard_false_alloc hcap hoom0 hsl_t (hcnt_toNat ▸ hfit)
                      fcall hAlloc
                      have hok_t : okFn hdr = true := by simp [okFn, hoom0, hsl_t, hfit]
                      let outW := BitVec.ofNat 32 (aw.toNat * n.toNat)
                      let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + outW }
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          simp only [hcond] at hm; rw [← hoom0] at hm
                          refine wp_join0 (fun m2 => ∃ lp' : List (BitVec 32),
                            lp'.length = litsPool.length ∧
                            (∀ p < hdr.lits_len.toNat,
                              lp'.getD p 0#32 = litsPool.getD p 0#32) ∧
                            (∀ j < outW.toNat, lp'.getD (hdr.lits_len.toNat + j) 0#32 =
                              litsPool.getD (aOff.toNat + j % aw.toNat) 0#32) ∧
                            (bvHdrMem h hdr1 ⋆
                              array (t := i32) hdr1.lits_ptr lp' ⋆ R) m2) ?_ ?_
                          · intro _ m2 ⟨lp', hlen', hpre', hin', hm2⟩
                            sym =>
                              fsteps
                              ftactic =>
                                exact pureOp_ok_close (ok := okFn) hok_t hoom0 hlen'
                                  hpre' hin' hm2 hQ
                          · intro J_skip hJ_skip
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have haw_pos : 0 < aw.toNat := by c0_grind
                                  have hn_pos : 0 < n.toNat := by c0_grind
                                  refine wp_while_state
                                    (α := BitVec 32 × List (BitVec 32))
                                    (fun (k, _) => (k, ()))
                                    (fun (k, _) => n.toNat - k.toNat)
                                    (repLoopInv h hdr1 hdr.lits_len.toNat aOff aw n
                                      litsPool R) ?_ ?_
                                  · intro J hJ
                                    exact hJ (0#32, litsPool) _
                                      ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
                                        fun _ hj => by simp at hj,
                                        by
                                          dsimp +zetaDelta only [hdr1, outW]
                                          exact sep_cast hm (by ac_rfl)⟩
                                  · intro J ⟨k, lp⟩ ml
                                      ⟨hk_le, hlp_len, hpre, hin, hml⟩ ih
                                    sym =>
                                      fsteps
                                      · ftactic =>
                                          have hk_lt : k.toNat < n.toNat := by c0_grind
                                          have hk_aw_lt :
                                              k.toNat * aw.toNat + aw.toNat ≤
                                                aw.toNat * n.toNat := by
                                            have : (k.toNat + 1) * aw.toNat ≤
                                                n.toNat * aw.toNat :=
                                              Nat.mul_le_mul_right _ hk_lt
                                            rw [Nat.add_mul, Nat.one_mul,
                                              Nat.mul_comm n.toNat aw.toNat] at this
                                            exact this
                                          have hdst_toNat :
                                              (hdr.lits_len + k * aw).toNat =
                                              hdr.lits_len.toNat +
                                                k.toNat * aw.toNat := by
                                            rw [BitVec.toNat_add, BitVec.toNat_mul,
                                              Nat.mod_eq_of_lt (by c0_grind),
                                              Nat.mod_eq_of_lt (by c0_grind)]
                                          have hlt_cap : lp.length < 2 ^ 32 := by
                                            rw [hlp_len, hcap]; exact hdr.lits_cap.isLt
                                          have hdst_bd : (hdr.lits_len + k * aw).toNat +
                                              aw.toNat ≤ lp.length := by
                                            rw [hdst_toNat, hlp_len]; c0_grind
                                          have hsrc_bd : aOff.toNat + aw.toNat ≤
                                              lp.length := by rw [hlp_len]; c0_grind
                                          have hdisj :
                                              (hdr.lits_len + k * aw).toNat + aw.toNat ≤
                                                aOff.toNat ∨
                                              aOff.toNat + aw.toNat ≤
                                                (hdr.lits_len + k * aw).toNat :=
                                            Or.inr (by rw [hdst_toNat]; c0_grind)
                                          fcall hCopy
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              rename_i lp' _ hcp_len hcp_out hcp_in
                                              have hk1 : (k + 1#32).toNat =
                                                  k.toNat + 1 := by
                                                have := n.isLt; c0_grind
                                              refine ih (k + 1#32, lp') _
                                                (by dsimp only; c0_grind)
                                                ⟨by c0_grind, by c0_grind,
                                                  fun p hp => ?_,
                                                  fun j hj => ?_, sep_cast ‹_› (by ac_rfl)⟩
                                              · rw [hcp_out p (Or.inl (by
                                                  rw [hdst_toNat]; c0_grind)), hpre p hp]
                                              · by_cases hjk : j < k.toNat * aw.toNat
                                                · rw [hcp_out _ (Or.inl (by
                                                    rw [hdst_toNat]; c0_grind)), hin j hjk]
                                                · have hge : k.toNat * aw.toNat ≤ j :=
                                                    Nat.le_of_not_lt hjk
                                                  rw [hk1] at hj
                                                  have hj_lt : j - k.toNat * aw.toNat <
                                                      aw.toNat := by
                                                    rw [Nat.add_mul, Nat.one_mul] at hj
                                                    c0_grind
                                                  have hplus : hdr.lits_len.toNat + j =
                                                      (hdr.lits_len + k * aw).toNat +
                                                        (j - k.toNat * aw.toNat) := by
                                                    rw [hdst_toNat]; c0_grind
                                                  have hmod : j % aw.toNat =
                                                      j - k.toNat * aw.toNat := by
                                                    have hsp : j =
                                                        (j - k.toNat * aw.toNat) +
                                                          aw.toNat * k.toNat := by
                                                      rw [Nat.mul_comm aw.toNat k.toNat]
                                                      c0_grind
                                                    conv =>
                                                      lhs
                                                      rw [hsp, Nat.add_mul_mod_self_left,
                                                        Nat.mod_eq_of_lt hj_lt]
                                                  rw [hplus, hcp_in _ hj_lt,
                                                    hpre _ (by c0_grind), hmod]
                                      · ftactic =>
                                          have hk_eq : k.toNat = n.toNat := by c0_grind
                                          have hmul : k.toNat * aw.toNat =
                                              outW.toNat := by
                                            rw [hk_eq, Nat.mul_comm, hcnt_toNat]
                                          exact ⟨lp, hlp_len, hpre,
                                            fun j hj => hin j (hmul.symm ▸ hj),
                                            hml⟩
                              · ftactic =>
                                  have hn0 : n.toNat = 0 := by c0_grind
                                  exact ⟨litsPool, rfl, fun _ _ => rfl,
                                    (fun j hj => by
                                      rw [hcnt_toNat, hn0, Nat.mul_zero] at hj
                                      cases hj),
                                    by
                                      dsimp +zetaDelta only [hdr1, outW]
                                      exact sep_cast hm (by ac_rfl)⟩
                              · ftactic =>
                                  have haw0 : aw.toNat = 0 := by c0_grind
                                  exact ⟨litsPool, rfl, fun _ _ => rfl,
                                    (fun j hj => by
                                      rw [hcnt_toNat, haw0, Nat.zero_mul] at hj
                                      cases hj),
                                    by
                                      dsimp +zetaDelta only [hdr1, outW]
                                      exact sep_cast hm (by ac_rfl)⟩
                    · have hfail : okFn hdr = false := by simp [okFn, hoom0, hsl_t, hfit]
                      have hno : ¬ (hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
                          (BitVec.ofNat 32 (aw.toNat * n.toNat)).toNat ≤
                            hdr.lits_cap.toNat - hdr.lits_len.toNat) := by
                        rw [hcnt_toNat]; intro h; exact hfit h.2.2
                      have hoom1 : (if hdr.oom ≠ 0#32 then hdr.oom else 1#32) = 1#32 :=
                        ite_eq_right (fun h => h hoom0)
                      fcall hAlloc
                      sym =>
                        fsteps
                        ftactic =>
                          simp only [hoom1] at hm
                          exact pureOp_oom_close (ok := okFn) hfail (sep_cast hm (by ac_rfl)) hQ
                · ftactic =>
                    exact ⟨rfl, Or.inr (by cases hok : sliceOkBool hdr aOff aw <;> simp_all)⟩
