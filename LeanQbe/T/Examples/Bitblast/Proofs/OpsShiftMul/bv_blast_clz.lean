/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_clz
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.ClzHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_blast_clz` (`Proofs.OpsShiftMul.bv_blast_clz`)

Proves canonical `Func.wp` contract for `bv_blast_clz` against `bvBlastClzSpec`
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

private theorem clz_inner_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mC : Mem 64}
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff w xc : BitVec 32} {curr : Nat}
    {hdr0 hdrC : BVHdrState} {g0 gC : Aig} {awC : List (BitVec 64)}
    {htC lp0 lpC : List (BitVec 32)} {R : Mem 64 → Prop} {J_next : Cont [i32]}
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hcurr : curr < w.toNat) (hcurr32 : (BitVec.ofNat 32 curr).toNat = curr)
    (ha_hi : aOff.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfa0 : SliceLitsWf g0 lp0 aOff.toNat w.toNat)
    (hinvC : ClzOuterInv aOff w hdr0 g0 lp0 R (curr, hdrC, gC, awC, htC, lpC) mC h)
    (hxc_eq : xc = lp0.getD (aOff.toNat + curr) 0#32)
    (hJ_next : ∀ (j : BitVec 32) (mN : Mem 64),
      (∃ hdrN gN awN htN lpN,
        ClzOuterInv aOff w hdr0 g0 lp0 R (curr + 1, hdrN, gN, awN, htN, lpN) mN h) →
      J_next (j, ()) mN)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ p < hdr0.lits_len.toNat, litsPool'.getD p 0#32 = lp0.getD p 0#32) →
      (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ sliceOkBool hdr0 aOff w = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) va.clz) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (clzInnerExpr h w hdr0.lits_len hdr0.lits_ptr
      (BitVec.ofNat 32 curr) xc J_next) mC := by
  dsimp only [clzInnerExpr, m2Cmp, m2Bin, m2AddrLit, m2LoadLit, m2LoadOom, m2Zext, m2Add64]
  rcases hinvC with ⟨_, hfrC, hextC, haigC, hoomC, hlenC, hlpC_len, hpreC, hwfC, hevC, hmC⟩
  have hwf_xcC : (xc >>> 1).toNat < gC.A + 1 + gC.nodes.size := by
    have hsz : g0.A + 1 + g0.nodes.size ≤ gC.A + 1 + gC.nodes.size := by
      have := hextC.1; have := hextC.2.1; omega
    rw [hxc_eq]; exact Nat.lt_of_lt_of_le (hwfa0 curr hcurr) hsz
  have hval_eq : (w - 1#32 - BitVec.ofNat 32 curr).toNat = w.toNat - 1 - curr := by
    rw [mul2_sub_eq_toNat (by
      rw [mul2_sub_eq_toNat (by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl, hcurr32]
      omega),
      mul2_sub_eq_toNat (by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega),
      show (1#32 : BitVec 32).toNat = 1 from rfl, hcurr32]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i32])
        (α := Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
        (fun (j, _) => (BitVec.ofNat 32 j, ())) (fun (j, _) => w.toNat - j)
        (fun st mJ => ClzInnerInv aOff w curr xc hdr0 g0 lp0 R st mJ h) ?_ ?_
      · intro J_j hJ_j
        sym =>
          fsteps
          ftactic =>
            exact hJ_j (0, hdrC, gC, awC, htC, lpC) mC
              ⟨Nat.zero_le _, hfrC, hextC, haigC, hoomC, hlenC, hlpC_len, hpreC, hwf_xcC, hwfC,
                fun ρ va i hi hva => by
                  rw [ite_eq_right (by omega), ← evalPoolSlice_getLsbD hi, hevC ρ va hva],
                by framecalc⟩
      · intro J_j ⟨j, hdrJ, gJ, awJ, htJ, lpJ⟩ mJ hinvJ ih_j
        have hj_w := hinvJ.1
        have hj32 : (BitVec.ofNat 32 j).toNat = j := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j < w.toNat := by bv_omega
              rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ,
                hwf_xcJ, hwf_sJ, hbefJ, hmJ⟩
              let cbit : BitVec 32 :=
                if BitVec.ofNat 32 j < 32#32 then
                  (w - 1#32 - BitVec.ofNat 32 curr) >>> BitVec.ofNat 32 j &&& 1#32
                else 0#32
              refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun c => (c, ()))
                (fun c mCb => c = cbit ∧ mCb = mJ) ?_ ?_
              · intro _ cb mCb ⟨hcb, hmCb⟩; subst hcb hmCb
                have houtj_sw : (hdr0.lits_len + BitVec.ofNat 32 j).toNat =
                    hdr0.lits_len.toNat + j := by
                  rw [BitVec.toNat_add, hj32,
                    Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                have hout_ag :
                    lpJ[(hdr0.lits_len + BitVec.ofNat 32 j).toNat]'(by
                      rw [houtj_sw, hlpJ_len, hcap0]; omega) =
                    lpJ.getD (hdr0.lits_len.toNat + j) 0#32 := by
                  rw [← ops_getD_eq_getElem lpJ 0#32 (by rw [houtj_sw, hlpJ_len, hcap0]; omega),
                    houtj_sw]
                have hwf_cb : (cbit >>> 1).toNat < gJ.A + 1 + gJ.nodes.size := by
                  dsimp only [cbit]; split
                  · exact mul2_clz_bitSelect_wf gJ _ _
                  · exact SliceLitsWf.zero_shr1 gJ
                sym =>
                  fsteps
                  ftactic =>
                    c0_hcall hIte
                    refine ⟨hdrJ, gJ, awJ, htJ, array (t := i32) hdr0.lits_ptr lpJ ⋆ R, haigJ,
                      fun _ => ⟨by rw [haigJ.aig_len_eq]; exact hwf_xcJ,
                        by rw [haigJ.aig_len_eq]; exact hwf_cb,
                        by rw [hout_ag, haigJ.aig_len_eq]; exact hwf_sJ j hj_lt⟩,
                      by framecalc, ?_⟩
                    intro ret hdrN gN awN htN mN hfrN hextN _ haigN hoomN _ hevN hmN
                    have hfr0N := hfrJ.trans hfrN.mono
                    have hext0N := Aig.extends_trans hextJ hextN
                    have hlenN : hdrN.lits_len = hdr0.lits_len + w := hfrN.lits_len.trans hlenJ
                    sym =>
                      fsteps
                      · ftactic =>
                          have hoom_ne : hdrN.oom ≠ 0#32 := by bv_omega
                          exact clz_oom_close (lp' := lpJ.set (hdr0.lits_len.toNat + j) ret)
                            hfr0N hext0N haigN (by simp [hlpJ_len])
                            (by rw [hlenN, hl1_eq]; omega)
                            (by rw [hlenN, hl1_eq, hfr0N.lits_cap]; omega)
                            (fun q hq => by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                                ← List.getD_eq_getElem?_getD]
                              exact hpreJ q hq)
                            hoom_ne (by rw [hfr0N.lits_ptr, ← houtj_sw]; framecalc) hQ
                      · ftactic =>
                          have hoomN0 : hdrN.oom = 0#32 := by bv_omega
                          obtain ⟨hret_bd, hret_ev⟩ := hevN hoomN0
                          rw [haigN.aig_len_eq] at hret_bd
                          have hstep := clz_ite_step_ok hlpJ_len hpreJ hwf_xcJ hxc_eq hwfa0
                            hwf_sJ hbefJ hval_eq hcurr hj_lt hj32
                            (by rw [hlpJ_len, hcap0]; omega) (by rw [hcap0]; omega) hextJ
                            hextN hret_bd (fun ρ => by rw [hret_ev ρ, hout_ag]) rfl
                          rw [mul2_bv32_succ_add (by have := w.isLt; omega)]
                          exact ih_j (j + 1, hdrN, gN, awN, htN, _) _ (by dsimp only; omega)
                            ⟨by omega, hfr0N, hext0N, haigN, hoomN0, hlenN, hstep.1, hstep.2.1,
                              hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2,
                              by rw [← houtj_sw]; framecalc⟩
              · intro J_cb hJ_cb
                sym =>
                  fsteps
                  · ftactic =>
                      have hj32_lt : BitVec.ofNat 32 j < 32#32 := by
                        rw [BitVec.lt_def, hj32]; bv_omega
                      have hmod : (BitVec.ofNat 32 j).toNat % 32 = (BitVec.ofNat 32 j).toNat :=
                        Nat.mod_eq_of_lt (BitVec.lt_def.mp hj32_lt)
                      exact ⟨by dsimp only [cbit]; rw [ite_eq_left hj32_lt, hmod]; rfl, rfl⟩
                  · ftactic =>
                      have hj32_ge : ¬ BitVec.ofNat 32 j < 32#32 := by
                        rw [BitVec.lt_def, hj32]; bv_omega
                      exact ⟨by dsimp only [cbit]; rw [ite_eq_right hj32_ge]; rfl, rfl⟩
          · ftactic =>
              have hj_eq : j = w.toNat := by bv_omega
              subst hj_eq
              exact ⟨hdrJ, gJ, awJ, htJ, lpJ, clzInnerInv_done hcurr hinvJ⟩

/-- FrameCalc WP soundness proof for `bv_blast_clz` against `bvBlastClzSpec`. -/
public theorem bv_blast_clz_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    (xs : Tup Val [i64, i32, i32]) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hpre : bvBlastClzSpec xs m Q X) :
    Func.wp Γ bv_blast_clz_body xs m Q X := by
  rcases xs with ⟨h, aOff, w, ⟨⟩⟩
  rcases hpre with ⟨hdr0, g0, aw0, ht0, lp0, R, haig0, hcap0, hwfa_imp, hm0, hQ⟩
  dsimp only [Func.wp]
  rw [bv_blast_clz_split_eq]
  dsimp only [m2Cmp, m2Bin, m2Add64, m2Zext, m2LoadLit, m2AddrLit, m2LoadOom]
  refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
    (fun _ mB => (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false) ∧ mB = m) ?_ ?_
  · intro _ _ mB ⟨hbad, hmB⟩
    subst hmB
    sym =>
      fsteps
      ftactic => exact clz_bad_close haig0 hbad (by framecalc) hQ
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
                have hwfa0 := hwfa_imp hoom0 hsla
                have hlen0_cap : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat := by
                  unfold sliceOkBool at hsla; simp only [decide_eq_true_eq] at hsla; exact hsla.1
                have ha_hi : aOff.toNat + w.toNat ≤ hdr0.lits_len.toNat := by
                  unfold sliceOkBool at hsla; simp only [decide_eq_true_eq] at hsla; omega
                fcall hAlloc
                by_cases hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat
                · rw [ite_eq_left ⟨hoom0, hlen0_cap, hfit1⟩]
                  intro mA hmA
                  have hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat := by
                    rw [BitVec.toNat_add,
                      Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hw0 : w = 0#32 := by bv_omega
                        have hw_n : w.toNat = 0 := by rw [hw0]; rfl
                        exact clz_ok_close hoom0 hsla
                          (mul2_opsFrame_with_lits_len (Modifies.refl _ hdr0) (hdr0.lits_len + w))
                          (mul2_aig_le_self g0)
                          (mul2_aigInv_with_lits_len haig0 (hdr0.lits_len + w)) rfl
                          (by dsimp only; rw [hl1_eq]; omega) (by dsimp only; rw [hl1_eq]; omega)
                          hcap0 (by omega) (fun _ _ => rfl) hoom0 rfl (fun _ hk => by omega)
                          (fun _ _ _ => BitVec.eq_of_getLsbD_eq fun i hi => by omega)
                          (by framecalc) hQ
                    · ftactic =>
                        have hw_pos : 0 < w.toNat := by bv_omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
                              (fun (j, _) => (BitVec.ofNat 32 j, ()))
                              (fun (j, _) => w.toNat - j)
                              (fun st mJ => ClzInitInv w hdr0
                                { hdr0 with lits_len := hdr0.lits_len + w }
                                g0 aw0 ht0 lp0 R st mJ h) ?_ ?_
                            · intro J_i hJ_i
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hJ_i (0, lp0) mA
                                    ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ hk => by omega,
                                      fun _ _ hk => by omega, by framecalc⟩
                            · intro J_i ⟨j, lpJ⟩ mJ hinvJ ih_i
                              have hj_w := hinvJ.1
                              have hj32 : (BitVec.ofNat 32 j).toNat = j := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hj_lt : j < w.toNat := by bv_omega
                                    rcases hinvJ with
                                      ⟨_, hlpJ_len, hpreJ, hwf_prevJ, hev_prevJ, hmJ⟩
                                    refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                      (fun c => (c, ()))
                                      (fun c mCb =>
                                        c = (if BitVec.ofNat 32 j < 32#32 then
                                          w >>> BitVec.ofNat 32 j &&& 1#32 else 0#32) ∧
                                        mCb = mJ) ?_ ?_
                                    · intro _ wb mCb ⟨hwb, hmCb⟩; subst hwb hmCb
                                      have houtj_sw : (hdr0.lits_len + BitVec.ofNat 32 j).toNat =
                                          hdr0.lits_len.toNat + j := by
                                        rw [BitVec.toNat_add, hj32,
                                          Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          have hstep := clz_init_step_ok hlpJ_len hpreJ hwf_prevJ
                                            hev_prevJ hj_lt hj32
                                            (by rw [hlpJ_len, hcap0]; omega) rfl
                                          rw [mul2_bv32_succ_add (by have := w.isLt; omega)]
                                          exact ih_i (j + 1, _) _ (by dsimp only; omega)
                                            ⟨by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2,
                                              by rw [← houtj_sw]; framecalc⟩
                                    · intro J_cb hJ_cb
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            have hj32_lt : BitVec.ofNat 32 j < 32#32 := by
                                              rw [BitVec.lt_def, hj32]; bv_omega
                                            have hmod : (BitVec.ofNat 32 j).toNat % 32 =
                                                (BitVec.ofNat 32 j).toNat :=
                                              Nat.mod_eq_of_lt (BitVec.lt_def.mp hj32_lt)
                                            exact ⟨by rw [ite_eq_left hj32_lt, hmod]; rfl, rfl⟩
                                        · ftactic =>
                                            have hj32_ge : ¬ BitVec.ofNat 32 j < 32#32 := by
                                              rw [BitVec.lt_def, hj32]; bv_omega
                                            exact ⟨by rw [ite_eq_right hj32_ge]; rfl, rfl⟩
                                · ftactic =>
                                    have hj_eq : j = w.toNat := by bv_omega
                                    subst hj_eq
                                    rcases hinvJ with
                                      ⟨_, hlpJ_len, hpreJ, hwf_prevJ, hev_prevJ, hmJ⟩
                                    refine wp_while_state (ts := [i32, i32])
                                      (α := BitVec 32 × Nat × BVHdrState × Aig × List (BitVec 64) ×
                                        List (BitVec 32) × List (BitVec 32))
                                      (fun (jd, curr, _) => (jd, BitVec.ofNat 32 curr, ()))
                                      (fun (_, curr, _) => w.toNat - curr)
                                      (fun (_, curr, st) mC =>
                                        ClzOuterInv aOff w hdr0 g0 lp0 R (curr, st) mC h) ?_ ?_
                                    · intro J_c hJ_c
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          refine hJ_c (BitVec.ofNat 32 w.toNat, 0,
                                              { hdr0 with lits_len := hdr0.lits_len + w },
                                              g0, aw0, ht0, lpJ) mJ
                                            ⟨Nat.zero_le _,
                                              mul2_opsFrame_with_lits_len (Modifies.refl _ hdr0)
                                                (hdr0.lits_len + w),
                                              mul2_aig_le_self g0,
                                              mul2_aigInv_with_lits_len haig0 (hdr0.lits_len + w),
                                              hoom0, rfl, hlpJ_len, hpreJ,
                                              fun k hk => hwf_prevJ k hk, fun ρ va _ => ?_,
                                              by framecalc⟩
                                          apply BitVec.eq_of_getLsbD_eq
                                          intro i hi
                                          rw [evalPoolSlice_getLsbD hi, hev_prevJ ρ i hi,
                                            clzAux_zero]
                                    · intro J_c ⟨jd, curr, hdrC, gC, awC, htC, lpC⟩ mC hinvC ih_c
                                      have hcurr_w := hinvC.1
                                      have hcurr32 : (BitVec.ofNat 32 curr).toNat = curr := by
                                        rw [BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by have := w.isLt; omega)]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hcurr_lt : curr < w.toNat := by bv_omega
                                            rcases hinvC with ⟨_, hfrC, hextC, haigC, hoomC, hlenC,
                                              hlpC_len, hpreC, hwfC, hevC, hmC⟩
                                            have hac_sw : (aOff + BitVec.ofNat 32 curr).toNat =
                                                aOff.toNat + curr := by
                                              rw [BitVec.toNat_add, hcurr32,
                                                Nat.mod_eq_of_lt
                                                  (by have := hdr0.lits_cap.isLt; omega)]
                                            have hxc_ag :
                                                lpC[(aOff + BitVec.ofNat 32 curr).toNat]'(by
                                                  rw [hac_sw, hlpC_len, hcap0]; omega) =
                                                lp0.getD (aOff.toNat + curr) 0#32 := by
                                              rw [← ops_getD_eq_getElem lpC 0#32
                                                (by rw [hac_sw, hlpC_len, hcap0]; omega), hac_sw]
                                              exact hpreC _ (by omega)
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                                  (fun jn => (jn, ()))
                                                  (fun _ mN => ∃ hdrN gN awN htN lpN,
                                                    ClzOuterInv aOff w hdr0 g0 lp0 R
                                                      (curr + 1, hdrN, gN, awN, htN, lpN) mN h)
                                                  ?_ ?_
                                                · intro _ jn mN ⟨hdrN, gN, awN, htN, lpN, hinvN⟩
                                                  sym =>
                                                    fsteps
                                                    ftactic =>
                                                      rw [mul2_bv32_succ_add
                                                        (by have := w.isLt; omega)]
                                                      exact ih_c (jn, curr + 1, hdrN, gN, awN, htN,
                                                        lpN) mN (by dsimp only; omega) hinvN
                                                · intro J_next hJ_next
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact clz_inner_wp hIte hcap0 hfit1 hl1_eq
                                                          hcurr_lt hcurr32 ha_hi hwfa0
                                                          ⟨hcurr_w, hfrC, hextC, haigC, hoomC,
                                                            hlenC, hlpC_len, hpreC, hwfC, hevC,
                                                            hmC⟩
                                                          hxc_ag (fun jn mN hinvN =>
                                                            hJ_next jn mN hinvN) hQ
                                                    · ftactic =>
                                                        have hxc0 : lp0.getD (aOff.toNat + curr)
                                                            0#32 = 0#32 := by
                                                          refine hxc_ag.symm.trans ?_
                                                          rw [← ops_getD_eq_getElem lpC 0#32 (by
                                                              rw [hac_sw, hlpC_len, hcap0]; omega),
                                                            hac_sw, ← Nat.mod_eq_of_lt
                                                              (show aOff.toNat + curr < 2 ^ 32 by
                                                                have := hdr0.lits_cap.isLt; omega),
                                                            ops_getD_eq_getElem lpC 0#32 (by
                                                              rw [Nat.mod_eq_of_lt (by
                                                                  have := hdr0.lits_cap.isLt
                                                                  omega),
                                                                hlpC_len, hcap0]
                                                              omega)]
                                                          exact hc
                                                        exact ⟨hdrC, gC, awC, htC,
                                                          lpC, by
                                                          refine ⟨by omega, hfrC, hextC, haigC,
                                                            hoomC, hlenC, hlpC_len, hpreC, hwfC,
                                                            ?_, hmC⟩
                                                          have hxc0' : lpC.getD (aOff.toNat + curr)
                                                              0#32 = 0#32 := by
                                                            rw [hpreC _ (by omega)]; exact hxc0
                                                          exact clz_skip_step_ok hxc0' hpreC ha_hi
                                                            (by rw [hcap0]; omega) hcurr_lt hevC⟩
                                        · ftactic =>
                                            have hcurr_eq : curr = w.toNat := by bv_omega
                                            subst curr
                                            rcases hinvC with ⟨_, hfrC, hextC, haigC, hoomC, hlenC,
                                              hlpC_len, hpreC, hwfC, hevC, hmC⟩
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                exact clz_ok_close hoom0 hsla hfrC hextC haigC
                                                  hlpC_len (by rw [hlenC, hl1_eq]; omega)
                                                  (by rw [hlenC, hl1_eq, hfrC.lits_cap]; omega)
                                                  hcap0 (by omega) hpreC hoomC hlenC hwfC
                                                  (fun ρ va hva => by
                                                    rw [hevC ρ va hva, clzAux_eq_clz va])
                                                  (by rw [hfrC.lits_ptr]; framecalc) hQ
                · rw [ite_eq_right (fun ⟨_, _, h3⟩ => hfit1 h3)]
                  rw [ite_eq_right (show ¬ hdr0.oom ≠ 0#32 from fun h => h hoom0)]
                  intro mA hmA
                  sym =>
                    fsteps
                    ftactic =>
                      exact clz_oom_close (ops_lits_pure_guard_oom hdr0).2.2.2
                        (mul2_aig_le_self g0) (mul2_aigInv_with_oom haig0 1#32) rfl
                        (Nat.le_refl _) hlen0_cap (fun _ _ => rfl)
                        (show (1#32 : BitVec 32) ≠ 0#32 from by decide) (by framecalc) hQ
            · ftactic =>
                exact hJ_bad PUnit.unit m
                  ⟨Or.inr (by cases hb : sliceOkBool hdr0 aOff w <;> simp_all), rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
