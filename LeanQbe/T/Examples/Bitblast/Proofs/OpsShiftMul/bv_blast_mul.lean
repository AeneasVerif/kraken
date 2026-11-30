/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_mul
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.ClzHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.MulHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_blast_mul` (`Proofs.OpsShiftMul.bv_blast_mul`)

Proves canonical `Func.wp` contract for `bv_blast_mul` against `bvBlastMulSpec`
using FrameCalc (`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.Tactic.BVDecide
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

attribute [local framecalc] bvHdrMem_eq_bytes

private theorem mul_ite_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mA : Mem 64}
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff bOff w ys added : BitVec 32} {s : Nat}
    {hdr0 hdrA : BVHdrState} {g0 gA : Aig} {awA : List (BitVec 64)}
    {htA lp0 lpA : List (BitVec 32)} {R : Mem 64 → Prop} {J_rel : Cont [i32]}
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (_hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (_hfit2 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hl2_eq : (hdr0.lits_len + w + w).toNat = hdr0.lits_len.toNat + w.toNat + w.toNat)
    (hs1 : 1 ≤ s) (hs_lt : s < w.toNat)
    (hb_hi : bOff.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfb0 : SliceLitsWf g0 lp0 bOff.toNat w.toNat)
    (hys_eq : ys = lp0.getD (bOff.toNat + s) 0#32)
    (hadded_eq : added = hdr0.lits_len + w + w)
    (hadded_fit : hdr0.lits_len.toNat + w.toNat + w.toNat + w.toNat ≤ hdr0.lits_cap.toNat)
    (hinvA : MulIteInv aOff bOff w s ys added hdr0 g0 lp0 R
      (0, hdrA, gA, awA, htA, lpA) mA h)
    (hJ_rel : ∀ (jNext : BitVec 32) (mR : Mem 64),
      (∃ hdrR gR awR htR lpR,
        MulOuterInv aOff bOff w hdr0 g0 lp0 R (s + 1, hdrR, gR, awR, htR, lpR) mR h) →
      J_rel (jNext, ()) mR)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ true = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ true = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff w = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (va * vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (mulIteExpr h w hdr0.lits_len (hdr0.lits_len + w) ys added
      (hdr0.lits_len + w + w) hdr0.lits_ptr J_rel) mA := by
  dsimp only [mulIteExpr, m2Cmp, m2Bin, m2AddrLit, m2LoadLit, m2LoadOom, m2Zext, m2Add64]
  have hadded_n : added.toNat = hdr0.lits_len.toNat + w.toNat + w.toNat := by
    rw [hadded_eq, hl2_eq]
  refine wp_while_state (ts := [i32])
    (α := Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (fun (j, _) => (BitVec.ofNat 32 j, ())) (fun (j, _) => w.toNat - j)
    (fun st mJ => MulIteInv aOff bOff w s ys added hdr0 g0 lp0 R st mJ h) ?_ ?_
  · intro J_j hJ_j
    sym =>
      fsteps
      ftactic => exact hJ_j (0, hdrA, gA, awA, htA, lpA) mA hinvA
  · intro J_j ⟨j, hdrJ, gJ, awJ, htJ, lpJ⟩ mJ hinvJ ih_j
    have hj_w := hinvJ.1
    have hj32 : (BitVec.ofNat 32 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j < w.toNat := by bv_omega
          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_ysJ,
            hwf_addJ, hwf_outJ, hev_addJ, hbefJ, hmJ⟩
          have haddj_sw : (added + BitVec.ofNat 32 j).toNat = added.toNat + j := by
            rw [BitVec.toNat_add, hj32, hadded_n,
              Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
          have houtj_sw : (hdr0.lits_len + BitVec.ofNat 32 j).toNat =
              hdr0.lits_len.toNat + j := by
            rw [BitVec.toNat_add, hj32,
              Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
          have hadd_ag :
              lpJ[(added + BitVec.ofNat 32 j).toNat]'(by
                rw [haddj_sw, hlpJ_len, hcap0]; omega) =
              lpJ.getD (added.toNat + j) 0#32 := by
            rw [← ops_getD_eq_getElem lpJ 0#32 (by rw [haddj_sw, hlpJ_len, hcap0]; omega),
              haddj_sw]
          have hout_ag :
              lpJ[(hdr0.lits_len + BitVec.ofNat 32 j).toNat]'(by
                rw [houtj_sw, hlpJ_len, hcap0]; omega) =
              lpJ.getD (hdr0.lits_len.toNat + j) 0#32 := by
            rw [← ops_getD_eq_getElem lpJ 0#32 (by rw [houtj_sw, hlpJ_len, hcap0]; omega),
              houtj_sw]
          sym =>
            fsteps
            ftactic =>
              c0_hcall hIte
              refine ⟨hdrJ, gJ, awJ, htJ, array (t := i32) hdr0.lits_ptr lpJ ⋆ R, haigJ,
                fun _ => ⟨by rw [haigJ.aig_len_eq]; exact hwf_ysJ,
                  by rw [hadd_ag, haigJ.aig_len_eq]; exact hwf_addJ j hj_lt,
                  by rw [hout_ag, haigJ.aig_len_eq]; exact hwf_outJ j hj_lt⟩,
                by framecalc, ?_⟩
              intro ret hdrN gN awN htN mN hfrN hextN _ haigN hoomN _ hevN hmN
              have hfr0N := hfrJ.trans hfrN.mono
              have hext0N := Aig.extends_trans hextJ hextN
              have hlenN : hdrN.lits_len = hdr0.lits_len + w + w + w := hfrN.lits_len.trans hlenJ
              sym =>
                fsteps
                · ftactic =>
                    have hoom_ne : hdrN.oom ≠ 0#32 := by bv_omega
                    have hlenN_n : hdrN.lits_len.toNat =
                        hdr0.lits_len.toNat + w.toNat + w.toNat + w.toNat := by
                      rw [hlenN, BitVec.toNat_add, hl2_eq,
                        Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                    have hrel_bd : (hdr0.lits_len + w).toNat ≤ hdrN.lits_len.toNat := by
                      rw [hl1_eq, hlenN_n]; omega
                    fcall hRel
                    sym =>
                      fsteps
                      ftactic =>
                        have hfrO := mul2_opsFrame_with_lits_len hfr0N (hdr0.lits_len + w)
                        have haigO := mul2_aigInv_with_lits_len haigN (hdr0.lits_len + w)
                        exact mul_oom_close (hdr' := { hdrN with lits_len := hdr0.lits_len + w })
                          (lp' := lpJ.set (hdr0.lits_len.toNat + j) ret)
                          hfrO hext0N haigO (by simp [hlpJ_len])
                          (by dsimp only; rw [hl1_eq]; omega)
                          (by dsimp only; rw [hl1_eq, hfr0N.lits_cap]; omega)
                          (fun q hq => by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                              ← List.getD_eq_getElem?_getD]
                            exact hpreJ q hq)
                          hoom_ne
                          (by
                            dsimp only
                            rw [show array (t := i32) hdrN.lits_ptr
                                  (lpJ.set (hdr0.lits_len.toNat + j) ret) =
                                array (t := i32) hdr0.lits_ptr
                                  (lpJ.set (hdr0.lits_len.toNat + j) ret) from
                                congrArg (array (t := i32) · _) hfr0N.lits_ptr, ← houtj_sw]
                            framecalc)
                          hQ
                · ftactic =>
                    have hoomN0 : hdrN.oom = 0#32 := by bv_omega
                    obtain ⟨hret_bd, hret_ev⟩ := hevN hoomN0
                    rw [haigN.aig_len_eq] at hret_bd
                    have hstep := mul_ite_step_ok hlpJ_len hpreJ hwf_ysJ hys_eq hwfb0
                      hwf_addJ hwf_outJ hev_addJ hbefJ hs1 hs_lt hj_lt (by rw [hadded_n]; omega)
                      (by rw [hlpJ_len, hcap0]; omega) (by rw [hcap0]; omega) hextJ hextN
                      hret_bd (fun ρ => by rw [hret_ev ρ, hadd_ag, hout_ag]) rfl
                    rw [mul2_bv32_succ_add (by have := w.isLt; omega)]
                    exact ih_j (j + 1, hdrN, gN, awN, htN, _) _ (by dsimp only; omega)
                      ⟨by omega, hfr0N, hext0N, haigN, hoomN0, hlenN, hstep.1, hstep.2.1,
                        hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
                        hstep.2.2.2.2.2.2, by rw [← houtj_sw]; framecalc⟩
      · ftactic =>
          have hj_eq : j = w.toNat := by bv_omega
          subst hj_eq
          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_ysJ,
            hwf_addJ, hwf_outJ, hev_addJ, hbefJ, hmJ⟩
          have hlenJ_n : hdrJ.lits_len.toNat =
              hdr0.lits_len.toNat + w.toNat + w.toNat + w.toNat := by
            rw [hlenJ, BitVec.toNat_add, hl2_eq,
              Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
          have hrel_bd : (hdr0.lits_len + w + w).toNat ≤ hdrJ.lits_len.toNat := by
            rw [hl2_eq, hlenJ_n]; omega
          fcall hRel
          sym =>
            fsteps
            ftactic =>
              have hdone := mulIteInv_done hs1 hs_lt hfrJ.lits_ptr
                ⟨Nat.le_refl _, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_ysJ,
                  hwf_addJ, hwf_outJ, hev_addJ, hbefJ, hmJ⟩
              refine ⟨{ hdrJ with lits_len := hdr0.lits_len + w + w }, gJ, awJ, htJ, lpJ, ?_⟩
              apply hdone
              framecalc

private theorem mul_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mS : Mem 64}
    (hMark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hAdd : Γ.Has "bv_blast_add" smBvBlastAddSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff bOff w ys : BitVec 32} {s : Nat}
    {hdr0 hdrS : BVHdrState} {g0 gS : Aig} {awS : List (BitVec 64)}
    {htS lp0 lpS : List (BitVec 32)} {R : Mem 64 → Prop} {J_next : Cont [i32]}
    (_hoom0 : hdr0.oom = 0#32)
    (hsla : sliceOkBool hdr0 aOff w = true) (hslb : sliceOkBool hdr0 bOff w = true)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hfit2 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hl2_eq : (hdr0.lits_len + w + w).toNat = hdr0.lits_len.toNat + w.toNat + w.toNat)
    (hs1 : 1 ≤ s) (hs_lt : s < w.toNat) (hs32 : (BitVec.ofNat 32 s).toNat = s)
    (ha_hi : aOff.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hb_hi : bOff.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfa0 : SliceLitsWf g0 lp0 aOff.toNat w.toNat)
    (hwfb0 : SliceLitsWf g0 lp0 bOff.toNat w.toNat)
    (hys_eq : ys = lp0.getD (bOff.toNat + s) 0#32)
    (hinvS : MulOuterInv aOff bOff w hdr0 g0 lp0 R (s, hdrS, gS, awS, htS, lpS) mS h)
    (hJ_next : ∀ (jNext : BitVec 32) (mR : Mem 64),
      (∃ hdrR gR awR htR lpR,
        MulOuterInv aOff bOff w hdr0 g0 lp0 R (s + 1, hdrR, gR, awR, htR, lpR) mR h) →
      J_next (jNext, ()) mR)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ true = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ true = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff w = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (va * vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (mulIterExpr h aOff w hdr0.lits_len (hdr0.lits_len + w) (hdr0.lits_len + w)
      (BitVec.ofNat 32 s) ys hdr0.lits_ptr J_next) mS := by
  have _ := hslb
  have hlen0_cap : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat := by
    unfold sliceOkBool at hsla; simp only [decide_eq_true_eq] at hsla; exact hsla.1
  dsimp only [mulIterExpr, m2Cmp, m2Bin, m2AddrLit, m2LoadLit, m2LoadOom, m2Zext, m2Add64]
  rcases hinvS with ⟨_, _, hfrS, hextS, haigS, hoomS, hlenS, hlpS_len, hpreS, hwfS, hevS, hmS⟩
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun (j, _) => (BitVec.ofNat 32 j, ())) (fun (j, _) => s - j)
    (fun st mZ => MulZeroInv aOff bOff w s hdr0 hdrS g0 gS awS htS lp0 R st mZ h) ?_ ?_
  · intro J_z hJ_z
    sym =>
      fsteps
      ftactic =>
        exact hJ_z (0, lpS) mS ⟨Nat.zero_le _, hlpS_len,
          fun q hq => by
            by_cases hq0 : q < hdr0.lits_len.toNat
            · exact Or.inl (hpreS q hq0)
            · exact Or.inr ⟨by omega, hq⟩,
          hpreS, hwfS, hevS, fun _ hk => by omega, by framecalc⟩
  · intro J_z ⟨j, lpZ⟩ mZ hinvZ ih_z
    have hj_s := hinvZ.1
    have hj32 : (BitVec.ofNat 32 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j < s := by
            have hlt : BitVec.ofNat 32 j < BitVec.ofNat 32 s := by bv_omega
            rw [BitVec.lt_def, hj32, hs32] at hlt; exact hlt
          rcases hinvZ with ⟨_, hlpZ_len, _, hpreZ, hwfZ, hevZ, hzerosZ, hmZ⟩
          have hshj_sw : (hdr0.lits_len + w + BitVec.ofNat 32 j).toNat =
              hdr0.lits_len.toNat + w.toNat + j := by
            rw [BitVec.toNat_add, hj32, hl1_eq,
              Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
          sym =>
            fsteps
            ftactic =>
              have hstep := mul_zero_step_ok hlpZ_len hpreZ hwfZ hevZ hzerosZ hj_lt (by omega)
                (by rw [hlpZ_len, hcap0]; omega)
              rw [mul2_bv32_succ_add (by have := w.isLt; omega)]
              exact ih_z (j + 1, _) _ (by dsimp only; omega)
                ⟨by omega, hstep.1, fun q hq => by
                    by_cases hq0 : q < hdr0.lits_len.toNat
                    · exact Or.inl (hstep.2.1 q hq0)
                    · exact Or.inr ⟨by omega, hq⟩,
                  hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2,
                  by rw [← hshj_sw]; framecalc⟩
      · ftactic =>
          have hj_eq : j = s := by
            have hge : ¬ BitVec.ofNat 32 j < BitVec.ofNat 32 s := by bv_omega
            rw [BitVec.lt_def, hj32, hs32] at hge; omega
          subst j
          rcases hinvZ with ⟨_, hlpZ_len, _, hpreZ, hwfZ, hevZ, hzerosZ, hmZ⟩
          refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
            (fun (j, _) => (BitVec.ofNat 32 j, ())) (fun (j, _) => w.toNat - j)
            (fun st mC =>
              MulCopyInv aOff bOff w s hdr0 hdrS g0 gS awS htS lp0 R st mC h) ?_ ?_
          · intro J_c hJ_c
            sym =>
              fsteps
              ftactic =>
                exact hJ_c (s, lpZ) mZ ⟨Nat.le_refl _, by omega, hlpZ_len, hpreZ, hwfZ, hevZ,
                  hzerosZ, fun _ h1 h2 => by omega, by framecalc⟩
          · intro J_c ⟨j, lpC⟩ mC hinvC ih_c
            have hj_w := hinvC.2.1
            have hj32 : (BitVec.ofNat 32 j).toNat = j := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hj_lt : j < w.toNat := by bv_omega
                  rcases hinvC with ⟨hs_j, _, hlpC_len, hpreC, hwfC, hevC, hzerosC, hcopiesC, hmC⟩
                  have hsub_to : (BitVec.ofNat 32 j - BitVec.ofNat 32 s).toNat = j - s := by
                    rw [mul2_sub_eq_toNat (by rw [hj32, hs32]; exact hs_j), hj32, hs32]
                  have hshj_sw : (hdr0.lits_len + w + BitVec.ofNat 32 j).toNat =
                      hdr0.lits_len.toNat + w.toNat + j := by
                    rw [BitVec.toNat_add, hj32, hl1_eq,
                      Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                  have hasub_sw : (aOff + (BitVec.ofNat 32 j - BitVec.ofNat 32 s)).toNat =
                      aOff.toNat + (j - s) := by
                    rw [BitVec.toNat_add, hsub_to,
                      Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                  sym =>
                    fsteps
                    ftactic =>
                      have hstep := mul_copy_step_ok hlpC_len hpreC hwfC hevC hzerosC hcopiesC
                        ha_hi hs_j hj_lt (by rw [hlpC_len, hcap0]; omega)
                      rw [mul2_bv32_succ_add (by have := w.isLt; omega)]
                      exact ih_c (j + 1, _) _ (by dsimp only; omega)
                        ⟨by omega, by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
                          hstep.2.2.2.2.1, hstep.2.2.2.2.2, by
                            rw [← hshj_sw, ← hasub_sw, ops_getD_eq_getElem lpC 0#32
                              (by rw [hasub_sw, hlpC_len, hcap0]; omega)]
                            framecalc⟩
              · ftactic =>
                  have hj_eq : j = w.toNat := by bv_omega
                  subst j
                  rcases hinvC with ⟨_, _, hlpC_len, hpreC, hwfC, hevC, hzerosC, hcopiesC, hmC⟩
                  have hsh_pair := mul_shifted_wf_eval hs_lt hextS hwfa0 hpreC ha_hi
                    (by rw [hcap0]; omega) hzerosC hcopiesC
                  fcall hMark
                  rw [hlenS]
                  have hsl_out : sliceOkBool hdrS hdr0.lits_len w = true := by
                    unfold sliceOkBool at hsla ⊢
                    simp only [decide_eq_true_eq] at hsla ⊢
                    refine ⟨by rw [hlenS, hl2_eq, hfrS.lits_cap]; omega,
                      fun hw => by rw [hfrS.lits_ptr]; exact hsla.2.1 hw,
                      by rw [hlenS, hl2_eq]; omega, by rw [hlenS, hl2_eq]; omega⟩
                  have hsl_sh : sliceOkBool hdrS (hdr0.lits_len + w) w = true := by
                    unfold sliceOkBool at hsla ⊢
                    simp only [decide_eq_true_eq] at hsla ⊢
                    refine ⟨by rw [hlenS, hl2_eq, hfrS.lits_cap]; omega,
                      fun hw => by rw [hfrS.lits_ptr]; exact hsla.2.1 hw,
                      by rw [hlenS, hl2_eq, hl1_eq]; omega, by rw [hlenS, hl2_eq, hl1_eq]; omega⟩
                  c0_hcall hAdd
                  refine ⟨hdrS, gS, awS, htS, lpC, R, haigS,
                    (by rw [hlpC_len, hcap0, hfrS.lits_cap]),
                    fun _ => ⟨hoomS, rfl, hsl_out, hsl_sh⟩,
                    fun _ _ _ _ => ⟨hwfC, by rw [hl1_eq]; exact hsh_pair.1⟩,
                    by rw [hfrS.lits_ptr]; framecalc, ?_⟩
                  intro ret hdrA gA awA htA lpA mA hfrA hextA haigA hlpA hlenA1 hlenA2 hpreA
                    _ hoomA hokA hmA
                  have hfr0A := hfrS.trans hfrA
                  have hext0A := Aig.extends_trans hextS hextA
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hoom_ne : hdrA.oom ≠ 0#32 := by bv_omega
                        have hrel_bd : (hdr0.lits_len + w).toNat ≤ hdrA.lits_len.toNat := by
                          rw [hl1_eq]; rw [hlenS, hl2_eq] at hlenA1; omega
                        fcall hRel
                        sym =>
                          fsteps
                          ftactic =>
                            have hfrO := mul2_opsFrame_with_lits_len hfr0A (hdr0.lits_len + w)
                            have haigO := mul2_aigInv_with_lits_len haigA (hdr0.lits_len + w)
                            exact mul_oom_close hfrO hext0A haigO (hlpA.trans hlpC_len)
                              (by dsimp only; rw [hl1_eq]; omega)
                              (by dsimp only; rw [hl1_eq, hfr0A.lits_cap]; omega)
                              (fun q hq => (hpreA q (by rw [hlenS, hl2_eq]; omega)).trans
                                (hpreC q hq))
                              hoom_ne (by framecalc) hQ
                    · ftactic =>
                        have hoomA0 : hdrA.oom = 0#32 := by bv_omega
                        obtain ⟨_, _, _, _, hret_eq, hlenA, hwf_add, hsemA⟩ := hokA hoomA0
                        have hcapA : hdrS.lits_len.toNat ≤ hdrS.lits_cap.toNat := by
                          rw [hlenS, hl2_eq, hfrS.lits_cap]; omega
                        have hlenA_cap := hlenA2 hcapA
                        have hno_wrap : hdrS.lits_len.toNat + w.toNat < 2 ^ 32 := by
                          have hw32 := w.isLt
                          rw [hlenA, BitVec.toNat_add] at hlenA1
                          rcases Nat.lt_or_ge (hdrS.lits_len.toNat + w.toNat) (2 ^ 32) with
                              hlt | hge
                          · exact hlt
                          · have hlt2 :
                                (hdrS.lits_len.toNat + w.toNat) % 2 ^ 32 < hdrS.lits_len.toNat := by
                              rw [Nat.mod_eq_sub_mod (by omega)]
                              exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
                            omega
                        have hadded_fit :
                            hdr0.lits_len.toNat + w.toNat + w.toNat + w.toNat ≤
                              hdr0.lits_cap.toNat := by
                          rw [← hfr0A.lits_cap, ← hl2_eq, ← hlenS]
                          have := hlenA_cap
                          rw [hlenA, BitVec.toNat_add, Nat.mod_eq_of_lt hno_wrap] at this
                          exact this
                        have hlenA_eq : hdrA.lits_len = hdr0.lits_len + w + w + w := by
                          rw [hlenA, hlenS]
                        have hwf_ysA : (ys >>> 1).toNat < gA.A + 1 + gA.nodes.size := by
                          have hsz : g0.A + 1 + g0.nodes.size ≤ gA.A + 1 + gA.nodes.size := by
                            have := hext0A.1; have := hext0A.2.1; omega
                          rw [hys_eq]; exact Nat.lt_of_lt_of_le (hwfb0 s hs_lt) hsz
                        have hpreA_out : ∀ q < hdr0.lits_len.toNat + w.toNat,
                            lpA.getD q 0#32 = lpC.getD q 0#32 :=
                          fun q hq => hpreA q (by rw [hlenS, hl2_eq]; omega)
                        have hinv_ite : MulIteInv aOff bOff w s ys ret hdr0 g0 lp0 R
                            (0, hdrA, gA, awA, htA, lpA) mA h := by
                          refine ⟨Nat.zero_le _, hfr0A, hext0A, haigA, hoomA0, hlenA_eq,
                            hlpA.trans hlpC_len,
                            fun q hq => (hpreA_out q (by omega)).trans (hpreC q hq),
                            hwf_ysA, hwf_add,
                            SliceLitsWf.of_agree
                              (fun k hk => hpreA_out (hdr0.lits_len.toNat + k) (by omega))
                              (hwfC.extend hextA),
                            fun ρ va vb hva hvb => ?_, fun ρ va vb i hi hva hvb => ?_,
                            by rw [hfr0A.lits_ptr] at hmA; framecalc⟩
                          · have ha_den : SliceDenotes gS ρ
                                (litsSlice lpC hdr0.lits_len.toNat w.toNat)
                                (va.mulRec vb (s - 1)) :=
                              by rw [← hevC ρ va vb hva hvb]
                                 exact sliceDenotes_evalPoolSlice (by rw [hlpC_len, hcap0]; omega)
                            have hs_den : SliceDenotes gS ρ
                                (litsSlice lpC (hdr0.lits_len + w).toNat w.toNat) (va <<< s) := by
                              rw [hl1_eq, ← hsh_pair.2 ρ va hva]
                              exact sliceDenotes_evalPoolSlice (by rw [hlpC_len, hcap0]; omega)
                            have hsd := hsemA ρ (va.mulRec vb (s - 1)) (va <<< s) ha_den hs_den
                            apply BitVec.eq_of_getLsbD_eq
                            intro i hi
                            rw [evalPoolSlice_getLsbD hi, ← litsSlice_getD
                              (by rw [hlpA, hlpC_len, hcap0, hret_eq, hlenS, hl2_eq]; omega) hi]
                            exact hsd.2 i hi
                          · rw [ite_eq_right (by omega),
                              hpreA_out (hdr0.lits_len.toNat + i) (by omega),
                              Aig.evalLit_extend_node hextA
                                (by rw [ofBv_shr1_toNat]; exact hwfC i hi),
                              ← evalPoolSlice_getLsbD hi, hevC ρ va vb hva hvb]
                        exact mul_ite_wp hRel hIte hcap0 hfit1 hfit2 hl1_eq hl2_eq hs1 hs_lt hb_hi
                          hwfb0 hys_eq (hret_eq.trans hlenS) hadded_fit hinv_ite hJ_next hQ

private theorem mul_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m0 : Mem 64}
    (hMark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hAdd : Γ.Has "bv_blast_add" smBvBlastAddSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff bOff w : BitVec 32} {jInit : BitVec 32}
    {hdr0 hdrS0 : BVHdrState} {g0 gS0 : Aig} {awS0 : List (BitVec 64)}
    {htS0 lp0 lpS0 : List (BitVec 32)} {R : Mem 64 → Prop}
    (hoom0 : hdr0.oom = 0#32)
    (hsla : sliceOkBool hdr0 aOff w = true) (hslb : sliceOkBool hdr0 bOff w = true)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hfit2 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hl2_eq : (hdr0.lits_len + w + w).toNat = hdr0.lits_len.toNat + w.toNat + w.toNat)
    (hw_gt1 : 1 < w.toNat)
    (ha_hi : aOff.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hb_hi : bOff.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfa0 : SliceLitsWf g0 lp0 aOff.toNat w.toNat)
    (hwfb0 : SliceLitsWf g0 lp0 bOff.toNat w.toNat)
    (hinv0 : MulOuterInv aOff bOff w hdr0 g0 lp0 R (1, hdrS0, gS0, awS0, htS0, lpS0) m0 h)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ true = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ true = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff w = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va vb : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat w.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (va * vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (mulLoopExpr h aOff bOff w hdr0.lits_len (hdr0.lits_len + w)
      (hdr0.lits_len + w) hdr0.lits_ptr jInit) m0 := by
  dsimp only [mulLoopExpr, m2Cmp, m2Bin, m2AddrLit, m2LoadLit, m2LoadOom, m2Zext, m2Add64]
  refine wp_while_state (ts := [i32, i32])
    (α := BitVec 32 × Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
      List (BitVec 32))
    (fun (jd, s, _) => (jd, BitVec.ofNat 32 s, ())) (fun (_, s, _) => w.toNat - s)
    (fun (_, s, st) mS => MulOuterInv aOff bOff w hdr0 g0 lp0 R (s, st) mS h) ?_ ?_
  · intro J_s hJ_s
    sym =>
      fsteps
      ftactic => exact hJ_s (jInit, 1, hdrS0, gS0, awS0, htS0, lpS0) m0 hinv0
  · intro J_s ⟨jd, s, hdrS, gS, awS, htS, lpS⟩ mS hinvS ih_s
    have hs1 := hinvS.1
    have hs_w := hinvS.2.1
    have hs32 : (BitVec.ofNat 32 s).toNat = s := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hs_lt : s < w.toNat := by bv_omega
          rcases hinvS with ⟨_, _, hfrS, hextS, haigS, hoomS, hlenS, hlpS_len, hpreS, hwfS,
            hevS, hmS⟩
          have hbs_sw : (bOff + BitVec.ofNat 32 s).toNat = bOff.toNat + s := by
            rw [BitVec.toNat_add, hs32,
              Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
          have hbs_ag :
              lpS[(bOff + BitVec.ofNat 32 s).toNat]'(by
                rw [hbs_sw, hlpS_len, hcap0]; omega) =
              lp0.getD (bOff.toNat + s) 0#32 := by
            rw [← ops_getD_eq_getElem lpS 0#32 (by rw [hbs_sw, hlpS_len, hcap0]; omega), hbs_sw]
            exact hpreS _ (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun jn => (jn, ()))
                (fun _ mR => ∃ hdrR gR awR htR lpR,
                  MulOuterInv aOff bOff w hdr0 g0 lp0 R (s + 1, hdrR, gR, awR, htR, lpR) mR h)
                ?_ ?_
              · intro _ jn mR ⟨hdrR, gR, awR, htR, lpR, hinvR⟩
                sym =>
                  fsteps
                  ftactic =>
                    rw [mul2_bv32_succ_add (by have := w.isLt; omega)]
                    exact ih_s (jn, s + 1, hdrR, gR, awR, htR, lpR) mR (by dsimp only; omega) hinvR
              · intro J_next hJ_next
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact mul_iter_wp hMark hRel hAdd hIte hoom0 hsla hslb hcap0 hfit1 hfit2
                        hl1_eq hl2_eq hs1 hs_lt hs32 ha_hi hb_hi hwfa0 hwfb0 hbs_ag
                        ⟨hs1, hs_w, hfrS, hextS, haigS, hoomS, hlenS, hlpS_len, hpreS, hwfS,
                          hevS, hmS⟩
                        (fun jn mR hinvR => hJ_next jn mR hinvR) hQ
                  · ftactic =>
                      have hys0 : lp0.getD (bOff.toNat + s) 0#32 = 0#32 := by
                        refine hbs_ag.symm.trans ?_
                        rw [← ops_getD_eq_getElem lpS 0#32
                            (by rw [hbs_sw, hlpS_len, hcap0]; omega),
                          hbs_sw, ← Nat.mod_eq_of_lt (show bOff.toNat + s < 2 ^ 32 by
                            have := hdr0.lits_cap.isLt; omega),
                          ops_getD_eq_getElem lpS 0#32 (by
                            rw [Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega),
                              hlpS_len, hcap0]
                            omega)]
                        exact hc
                      exact ⟨hdrS, gS, awS, htS, lpS, by
                        refine ⟨by omega, by omega, hfrS, hextS, haigS, hoomS, hlenS, hlpS_len,
                          hpreS, hwfS, ?_, hmS⟩
                        have hys0' : lpS.getD (bOff.toNat + s) 0#32 = 0#32 := by
                          rw [hpreS _ (by omega)]; exact hys0
                        exact mul_skip_step_ok hys0' hpreS hb_hi (by rw [hcap0]; omega)
                          hs1 hs_lt hevS⟩
      · ftactic =>
          have hs_eq : s = w.toNat := by bv_omega
          subst hs_eq
          rcases hinvS with ⟨_, _, hfrS, hextS, haigS, hoomS, hlenS, hlpS_len, hpreS, hwfS,
            hevS, hmS⟩
          have hrel_bd : (hdr0.lits_len + w).toNat ≤ hdrS.lits_len.toNat := by
            rw [hlenS, hl1_eq, hl2_eq]; omega
          fcall hRel
          sym =>
            fsteps
            ftactic =>
              have hfrR := mul2_opsFrame_with_lits_len hfrS (hdr0.lits_len + w)
              have haigR := mul2_aigInv_with_lits_len haigS (hdr0.lits_len + w)
              exact mul_ok_close hoom0 hsla hslb hfrR hextS haigR hlpS_len
                (by dsimp only; rw [hl1_eq]; omega)
                (by dsimp only; rw [hl1_eq, hfrR.lits_cap]; omega)
                hcap0 (by omega) hpreS hoomS rfl hwfS
                (fun ρ va vb hva hvb => by
                  rw [hevS ρ va vb hva hvb, mul_eq_mulRec_last va vb (by omega)])
                (by
                  rw [show array (t := i32) hdrS.lits_ptr lpS = array (t := i32) hdr0.lits_ptr lpS
                    from congrArg (array (t := i32) · lpS) hfrR.lits_ptr]
                  framecalc) hQ

/-- FrameCalc WP soundness proof for `bv_blast_mul` against `bvBlastMulSpec`. -/
public theorem bv_blast_mul_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hMark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hAdd : Γ.Has "bv_blast_add" smBvBlastAddSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    (xs : Tup Val [i64, i32, i32, i32]) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hpre : bvBlastMulSpec xs m Q X) :
    Func.wp Γ bv_blast_mul_body xs m Q X := by
  rcases xs with ⟨h, aOff, bOff, w, ⟨⟩⟩
  rcases hpre with ⟨hdr0, g0, aw0, ht0, lp0, R, haig0, hcap0, _, hwf_imp, hm0, hQ⟩
  dsimp only [Func.wp]
  rw [bv_blast_mul_split_eq]
  dsimp only [m2Cmp, m2Bin, m2Add64, m2Zext, m2LoadLit, m2AddrLit, m2LoadOom]
  refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
    (fun _ mB =>
      (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff w = false) ∧
      mB = m) ?_ ?_
  · intro _ _ mB ⟨hbad, hmB⟩
    subst hmB
    sym =>
      fsteps
      ftactic => exact mul_bad_close haig0 hbad (by framecalc) hQ
  · intro _ hJ_bad
    sym =>
      fsteps
      · ftactic => exact hJ_bad PUnit.unit m ⟨Or.inl (by bv_omega), rfl⟩
      · ftactic =>
          have hoom0 : hdr0.oom = 0#32 := by bv_omega
          fcall hSliceOk
          sym =>
            fsteps
            · ftactic =>
                have hsla : sliceOkBool hdr0 aOff w = true := by
                  cases hb : sliceOkBool hdr0 aOff w <;> simp_all
                fcall hSliceOk
                sym =>
                  fsteps
                  · ftactic =>
                      have hslb : sliceOkBool hdr0 bOff w = true := by
                        cases hb : sliceOkBool hdr0 bOff w <;> simp_all
                      obtain ⟨hwfa0, hwfb0⟩ := hwf_imp hoom0 rfl hsla hslb
                      have hlen0_cap : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat := by
                        unfold sliceOkBool at hsla; simp only [decide_eq_true_eq] at hsla
                        exact hsla.1
                      have ha_hi : aOff.toNat + w.toNat ≤ hdr0.lits_len.toNat := by
                        unfold sliceOkBool at hsla; simp only [decide_eq_true_eq] at hsla; omega
                      have hb_hi : bOff.toNat + w.toNat ≤ hdr0.lits_len.toNat := by
                        unfold sliceOkBool at hslb; simp only [decide_eq_true_eq] at hslb; omega
                      fcall hAlloc
                      by_cases hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat
                      · rw [ite_eq_left ⟨hoom0, hlen0_cap, hfit1⟩]
                        intro mA hmA
                        have hl1_eq :
                            (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat := by
                          rw [BitVec.toNat_add,
                            Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hw0 : w = 0#32 := by bv_omega
                              have hw_n : w.toNat = 0 := by rw [hw0]; rfl
                              exact mul_ok_close hoom0 hsla hslb
                                (mul2_opsFrame_with_lits_len (Modifies.refl _ hdr0)
                                  (hdr0.lits_len + w))
                                (mul2_aig_le_self g0)
                                (mul2_aigInv_with_lits_len haig0 (hdr0.lits_len + w)) rfl
                                (by dsimp only; rw [hl1_eq]; omega)
                                (by dsimp only; rw [hl1_eq]; omega)
                                hcap0 (by omega) (fun _ _ => rfl) hoom0 rfl (fun _ hk => by omega)
                                (fun _ _ _ _ _ => BitVec.eq_of_getLsbD_eq fun i hi => by omega)
                                (by framecalc) hQ
                          · ftactic =>
                              have hw_pos : 0 < w.toNat := by bv_omega
                              have hb0_ag :
                                  lp0[bOff.toNat]'(by rw [hcap0]; omega) =
                                  lp0.getD bOff.toNat 0#32 := by
                                rw [← ops_getD_eq_getElem lp0 0#32 (by rw [hcap0]; omega)]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_while_state (ts := [i32])
                                    (α := Nat × BVHdrState × Aig × List (BitVec 64) ×
                                      List (BitVec 32) × List (BitVec 32))
                                    (fun (j, _) => (BitVec.ofNat 32 j, ()))
                                    (fun (j, _) => w.toNat - j)
                                    (fun st mJ =>
                                      MulInitInv aOff bOff w hdr0 g0 lp0 R
                                        lp0[bOff.toNat] st mJ h) ?_ ?_
                                  · intro J_i hJ_i
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        exact hJ_i (0, { hdr0 with lits_len := hdr0.lits_len + w },
                                            g0, aw0, ht0, lp0) mA
                                          ⟨Nat.zero_le _,
                                            mul2_opsFrame_with_lits_len (Modifies.refl _ hdr0)
                                              (hdr0.lits_len + w),
                                            mul2_aig_le_self g0,
                                            mul2_aigInv_with_lits_len haig0 (hdr0.lits_len + w),
                                            hoom0, rfl, rfl, fun _ _ => rfl,
                                            by rw [hb0_ag]; exact hwfb0 0 hw_pos,
                                            fun _ hk => by omega, fun _ _ _ _ hk => by omega,
                                            by framecalc⟩
                                  · intro J_i ⟨j, hdrJ, gJ, awJ, htJ, lpJ⟩ mJ hinvJ ih_i
                                    have hj_w := hinvJ.1
                                    have hj32 : (BitVec.ofNat 32 j).toNat = j := by
                                      rw [BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by have := w.isLt; omega)]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hj_lt : j < w.toNat := by bv_omega
                                          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ,
                                            hlpJ_len, hpreJ, hwf_y0J, hwf_prevJ, hev_prevJ, hmJ⟩
                                          have houtj_sw :
                                              (hdr0.lits_len + BitVec.ofNat 32 j).toNat =
                                              hdr0.lits_len.toNat + j := by
                                            rw [BitVec.toNat_add, hj32,
                                              Nat.mod_eq_of_lt
                                                (by have := hdr0.lits_cap.isLt; omega)]
                                          have haj_sw : (aOff + BitVec.ofNat 32 j).toNat =
                                              aOff.toNat + j := by
                                            rw [BitVec.toNat_add, hj32,
                                              Nat.mod_eq_of_lt
                                                (by have := hdr0.lits_cap.isLt; omega)]
                                          have haj_ag :
                                              lpJ[(aOff + BitVec.ofNat 32 j).toNat]'(by
                                                rw [haj_sw, hlpJ_len, hcap0]; omega) =
                                              lp0.getD (aOff.toNat + j) 0#32 := by
                                            rw [← ops_getD_eq_getElem lpJ 0#32
                                              (by rw [haj_sw, hlpJ_len, hcap0]; omega), haj_sw]
                                            exact hpreJ _ (by omega)
                                          have hwf_aj :
                                              ((lp0.getD (aOff.toNat + j) 0#32) >>> 1).toNat <
                                                gJ.A + 1 + gJ.nodes.size := by
                                            have hsz : g0.A + 1 + g0.nodes.size ≤
                                                gJ.A + 1 + gJ.nodes.size := by
                                              have := hextJ.1; have := hextJ.2.1; omega
                                            exact Nat.lt_of_lt_of_le (hwfa0 j hj_lt) hsz
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              c0_hcall hAnd
                                              refine ⟨hdrJ, gJ, awJ, htJ,
                                                array (t := i32) hdr0.lits_ptr lpJ ⋆ R, haigJ,
                                                fun _ => ⟨by rw [haigJ.aig_len_eq]; exact hwf_y0J,
                                                  by rw [haj_ag, haigJ.aig_len_eq]; exact hwf_aj⟩,
                                                by framecalc, ?_⟩
                                              intro ret hdrN gN awN htN mN hfrN hextN _ haigN
                                                hoomN _ hevN hmN
                                              have hfr0N := hfrJ.trans hfrN.mono
                                              have hext0N := Aig.extends_trans hextJ hextN
                                              have hlenN : hdrN.lits_len = hdr0.lits_len + w :=
                                                hfrN.lits_len.trans hlenJ
                                              sym =>
                                                fsteps
                                                · ftactic =>
                                                    have hoom_ne : hdrN.oom ≠ 0#32 := by bv_omega
                                                    exact mul_oom_close
                                                      (lp' := lpJ.set (hdr0.lits_len.toNat + j) ret)
                                                      hfr0N hext0N haigN (by simp [hlpJ_len])
                                                      (by rw [hlenN, hl1_eq]; omega)
                                                      (by rw [hlenN, hl1_eq, hfr0N.lits_cap]; omega)
                                                      (fun q hq => by
                                                        rw [List.getD_eq_getElem?_getD,
                                                          List.getElem?_set_ne (by omega),
                                                          ← List.getD_eq_getElem?_getD]
                                                        exact hpreJ q hq)
                                                      hoom_ne (by
                                                        rw [hfr0N.lits_ptr, ← houtj_sw]
                                                        framecalc)
                                                      hQ
                                                · ftactic =>
                                                    have hoomN0 : hdrN.oom = 0#32 := by bv_omega
                                                    obtain ⟨hret_bd, hret_ev⟩ := hevN hoomN0
                                                    rw [haigN.aig_len_eq] at hret_bd
                                                    have hstep := mul_and_step_ok hlpJ_len hpreJ
                                                      hwf_y0J hwfa0 hwfb0 hb0_ag hwf_prevJ
                                                      hev_prevJ hj_lt
                                                      (by rw [hlpJ_len, hcap0]; omega)
                                                      hextN hextJ (by rw [hcap0]; omega)
                                                      (by rw [hcap0]; omega) hret_bd
                                                      (fun ρ => by rw [hret_ev ρ, haj_ag]) rfl
                                                    rw [mul2_bv32_succ_add
                                                      (by have := w.isLt; omega)]
                                                    exact ih_i (j + 1, hdrN, gN, awN, htN, _) _
                                                      (by dsimp only; omega)
                                                      ⟨by omega, hfr0N, hext0N, haigN, hoomN0,
                                                        hlenN, hstep.1, hstep.2.1, hstep.2.2.1,
                                                        hstep.2.2.2.1, hstep.2.2.2.2,
                                                        by rw [← houtj_sw]; framecalc⟩
                                      · ftactic =>
                                          have hj_eq : j = w.toNat := by bv_omega
                                          subst j
                                          obtain ⟨hwf_outJ, hev_outJ⟩ :=
                                            mulInitInv_to_eval (y0 := 0#64) hinvJ
                                          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ,
                                            hlpJ_len, hpreJ, _, _, _, hmJ⟩
                                          have hw1 : w = 1#32 := by bv_omega
                                          have hw1_n : w.toNat = 1 := by rw [hw1]; rfl
                                          exact mul_ok_close hoom0 hsla hslb hfrJ hextJ haigJ
                                            hlpJ_len (by rw [hlenJ, hl1_eq]; omega)
                                            (by rw [hlenJ, hl1_eq, hfrJ.lits_cap]; omega)
                                            hcap0 (by omega) hpreJ hoomJ hlenJ hwf_outJ
                                            (fun ρ va vb hva hvb => by
                                              apply BitVec.eq_of_getLsbD_eq
                                              intro i hi
                                              have hi0 : i = 0 := by omega
                                              subst hi0
                                              rw [hev_outJ ρ va vb hva hvb,
                                                mulRec_zero_getLsbD va vb (by omega),
                                                BitVec.getLsbD_eq_getElem (by omega),
                                                BitVec.getLsbD_eq_getElem (by omega),
                                                BitVec.getLsbD_eq_getElem (by omega),
                                                BitVec.getElem_eq_testBit_toNat,
                                                BitVec.getElem_eq_testBit_toNat,
                                                BitVec.getElem_eq_testBit_toNat,
                                                BitVec.toNat_mul]
                                              have hpow : 2 ^ w.toNat = 2 := by rw [hw1_n]
                                              have ha : va.toNat = 0 ∨ va.toNat = 1 := by
                                                have hlt : va.toNat < 2 := by
                                                  rw [← hpow]; exact va.isLt
                                                omega
                                              have hb : vb.toNat = 0 ∨ vb.toNat = 1 := by
                                                have hlt : vb.toNat < 2 := by
                                                  rw [← hpow]; exact vb.isLt
                                                omega
                                              rcases ha with ha0 | ha1 <;>
                                                rcases hb with hb0 | hb1 <;> simp [*])
                                            (by rw [hfrJ.lits_ptr]; framecalc) hQ
                                      · ftactic =>
                                          have hj_eq : j = w.toNat := by bv_omega
                                          subst j
                                          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ,
                                            hlpJ_len, hpreJ, hwf_y0J, hwf_prevJ, hev_prevJ, hmJ⟩
                                          have hw_gt1 : 1 < w.toNat := by bv_omega
                                          obtain ⟨hwf_outJ, hev_outJ⟩ :=
                                            mulInitInv_to_eval (y0 := 0#64)
                                              ⟨Nat.le_refl _, hfrJ, hextJ, haigJ, hoomJ, hlenJ,
                                                hlpJ_len, hpreJ, hwf_y0J, hwf_prevJ, hev_prevJ, hmJ⟩
                                          fcall hMark
                                          fcall hAlloc
                                          by_cases hfit2 :
                                              w.toNat ≤ hdrJ.lits_cap.toNat - hdrJ.lits_len.toNat
                                          · have hfit2' :
                                                w.toNat ≤
                                                  hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat :=
                                              by rwa [hlenJ, hfrJ.lits_cap] at hfit2
                                            have hlenJ_cap :
                                                hdrJ.lits_len.toNat ≤ hdrJ.lits_cap.toNat := by
                                              rw [hlenJ, hl1_eq, hfrJ.lits_cap]; omega
                                            rw [ite_eq_left ⟨hoomJ, hlenJ_cap, hfit2⟩]
                                            intro mA2 hmA2
                                            have hl2_eq :
                                                (hdr0.lits_len + w + w).toNat =
                                                  hdr0.lits_len.toNat + w.toNat + w.toNat := by
                                              rw [BitVec.toNat_add, hl1_eq,
                                                Nat.mod_eq_of_lt
                                                  (by have := hdr0.lits_cap.isLt; omega)]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rw [hlenJ] at hmA2 ⊢
                                                exact mul_loop_wp
                                                  (hdrS0 :=
                                                    { hdrJ with
                                                      lits_len := hdr0.lits_len + w + w })
                                                  hMark hRel hAdd hIte hoom0 hsla hslb hcap0
                                                  hfit1 hfit2' hl1_eq hl2_eq hw_gt1 ha_hi
                                                  hb_hi hwfa0 hwfb0
                                                  ⟨by omega, by omega,
                                                    mul2_opsFrame_with_lits_len hfrJ
                                                      (hdr0.lits_len + w + w),
                                                    hextJ,
                                                    mul2_aigInv_with_lits_len haigJ
                                                      (hdr0.lits_len + w + w),
                                                    hoomJ, rfl, hlpJ_len, hpreJ, hwf_outJ,
                                                    hev_outJ, by framecalc⟩
                                                  hQ
                                          · rw [ite_eq_right (fun ⟨_, _, h3⟩ => hfit2 h3)]
                                            rw [ite_eq_right
                                              (show ¬ hdrJ.oom ≠ 0#32 from fun h => h hoomJ)]
                                            intro mA2 hmA2
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                have hoom_ne : (1#32 : BitVec 32) ≠ 0#32 :=
                                                  by decide
                                                have hrel_bd :
                                                    hdrJ.lits_len.toNat ≤
                                                      hdrJ.lits_len.toNat :=
                                                  Nat.le_refl _
                                                fcall hRel
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    exact mul_oom_close
                                                      (mul2_opsFrame_with_lits_len
                                                        (hfrJ.trans
                                                          (ops_lits_pure_guard_oom hdrJ).2.2.2)
                                                        hdrJ.lits_len)
                                                      hextJ
                                                      (mul2_aigInv_with_lits_len
                                                        (mul2_aigInv_with_oom haigJ 1#32) _)
                                                      hlpJ_len (by rw [hlenJ, hl1_eq]; omega)
                                                      (by rw [hlenJ, hl1_eq, hfrJ.lits_cap]; omega)
                                                      hpreJ hoom_ne
                                                      (by
                                                        dsimp only
                                                        rw [show array (t := i32) hdrJ.lits_ptr
                                                              lpJ =
                                                            array (t := i32) hdr0.lits_ptr lpJ from
                                                          congrArg (array (t := i32) · lpJ)
                                                            hfrJ.lits_ptr]
                                                        framecalc) hQ
                      · rw [ite_eq_right (fun ⟨_, _, h3⟩ => hfit1 h3)]
                        rw [ite_eq_right (show ¬ hdr0.oom ≠ 0#32 from fun h => h hoom0)]
                        intro mA hmA
                        sym =>
                          fsteps
                          ftactic =>
                            exact mul_oom_close (ops_lits_pure_guard_oom hdr0).2.2.2
                              (mul2_aig_le_self g0) (mul2_aigInv_with_oom haig0 1#32) rfl
                              (Nat.le_refl _) hlen0_cap (fun _ _ => rfl)
                              (show (1#32 : BitVec 32) ≠ 0#32 from by decide) (by framecalc) hQ
                  · ftactic =>
                      exact hJ_bad PUnit.unit m
                        ⟨Or.inr (Or.inr
                          (by cases hb : sliceOkBool hdr0 bOff w <;> simp_all)), rfl⟩
            · ftactic =>
                exact hJ_bad PUnit.unit m
                  ⟨Or.inr (Or.inl (by cases hb : sliceOkBool hdr0 aOff w <;> simp_all)), rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
