/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_simulate
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_signatures
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_simulate`
(`Proofs.Sweep.kissat_sweep_simulate`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private theorem sim_set_fuel_self (h : FullHdr) : h.set_fuel h.fuel = h := by
  cases h; rfl

private theorem sim_vs_self (vs : ArrVals) :
    ((vs.set .sim_sig vs.sim_sig).set .glue_used vs.glue_used).set .scratch_buf vs.scratch_buf =
      vs := by
  cases vs; rfl

private theorem sim_arr_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepSimArrs vs =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i64) h.sim_sig vs.sim_sig ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [sweepSimArrs, ArrSet.cons, ArrSet.nil, arrset_simp, array64_eq_array, sep_emp,
    sep_assoc]

private theorem sim_tailEq_trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h01 : kittenTailEq L ks0 ks1) (h12 : kittenTailEq L ks1 ks2) :
    kittenTailEq L ks0 ks2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun v hv1 hv2 => by
    have a := h01.2.2 v hv1 hv2
    have b := h12.2.2 v (h01.1 ▸ hv1) (h01.2.1 ▸ hv2)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
      b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2⟩⟩

/-- FrameCalc WP soundness proof for `kissat_sweep_simulate`. -/
public theorem kissat_sweep_simulate_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec) :
    ∀ args m Q X, sweepSimSpec args m Q X →
      Func.wp Γ kissat_sweep_simulate_body args m Q X := by
  rintro ⟨hp, nv, tick_lim, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hkOk, hlen, hcone, hhw, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  obtain ⟨ks, hks⟩ : ∃ ks, ks = kittenStateOfScratch L vs.scratch_buf := ⟨_, rfl⟩
  have hcap_lt : h.scratch_cap.toNat < dimacsBound := hkOk.toBounds.scratch_cap_lt
  have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hkOk.toBounds.dense.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hkOk.toBounds.dense.cur_vars_le
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hws_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat := hcone.scr_ge
  have hL : L.Valid := kittenLayoutOfCap_valid hmin_scr hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin_scr
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hmin_scr
  have hmv_nat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  unfold Func.wp kissat_sweep_simulate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsf := sim_set_fuel_self h; have hvs := sim_vs_self vs
            exact hQ 0#32 h.fuel vs.sim_sig vs.glue_used vs.scratch_buf m hsig_len hgu_len
              hscr_len (Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl
              (by rw [hsf, hvs]; exact hcone) (by rw [hsf, hvs]; exact hhw)
              (fun hc => by contradiction) (fun _ => by decide) (by rw [hsf, hvs]; exact hm)
        · ftactic =>
            have hsf := sim_set_fuel_self h; have hvs := sim_vs_self vs
            exact hQ 0#32 h.fuel vs.sim_sig vs.glue_used vs.scratch_buf m hsig_len hgu_len
              hscr_len (Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl
              (by rw [hsf, hvs]; exact hcone) (by rw [hsf, hvs]; exact hhw)
              (fun hc => by contradiction) (fun _ => by decide) (by rw [hsf, hvs]; exact hm)
        · ftactic =>
            have hkPtr := sim_kPtr_eq L hL h.scratch_buf
            rw [sim_arr_eq] at hm
            rw [hmv_eq, hkPtr]
            sym =>
              fsteps_nogrp
              ftactic =>
                let Rloop :=
                  Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                  array (t := i32) h.glue_used vs.glue_used ⋆
                  array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R
                refine wp_loop_inv (ts := [i32])
                  (fun (i, ()) ml => i.toNat ≤ nv.toNat ∧ ∃ sig : List (BitVec 64),
                    sig.length = h.max_vars.toNat ∧
                    (array (t := i64) h.sim_sig sig ⋆ Rloop) ml)
                  (fun (i, ()) _ => nv.toNat - i.toNat) ?_ ?_
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨Nat.zero_le _, vs.sim_sig, hsig_len, ?_⟩
                      exact sep_cast hm (by dsimp only [Rloop]; ac_rfl)
                · rintro _ ⟨i, ⟨⟩⟩ ml ⟨hi_le, sig, hsigL, hml⟩ hJ
                  rw [Blocks.get_here]; dsimp only
                  dsimp only [Rloop] at hml
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi_lt : i.toNat < nv.toNat := by assumption
                        have hi_ws : (i.setWidth 64).toNat < vs.work_stk1.length := by
                          rw [hws_len, BitVec.toNat_setWidth]
                          have hi_u64 : i.toNat < 2 ^ 64 := Nat.lt_trans (BitVec.isLt i) (by decide)
                          rw [Nat.mod_eq_of_lt hi_u64]
                          have := hcone.nv_le_cv
                          omega
                        have hgv_lt :
                            (vs.work_stk1[(i.setWidth 64).toNat]'hi_ws).toNat <
                              h.max_vars.toNat := by
                          have hg := hcone.cone_lt i.toNat hi_lt
                          rw [List.getElem?_eq_getElem (by rw [hws_len]; grind),
                            Option.getD_some] at hg
                          grind
                        have hgv_sig :
                            ((vs.work_stk1[(i.setWidth 64).toNat]'hi_ws).setWidth 64).toNat <
                              sig.length := by
                          rw [hsigL]; grind
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by grind
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hi1]; omega
                          · ftactic =>
                              rename_i _ sig' _ hsig' hm_next
                              dsimp only [Rloop, FullHdr.At]
                              exact ⟨by grind, sig', hsig'.trans hsigL,
                                sep_cast hm_next (by simp only [sep_assoc])⟩
                    · ftactic =>
                        let P := ConeModelSet F_cur (sweepKExt L vs.scratch_buf) ks.nv.toNat
                        have hinv : KittenInv L P ks := by
                          dsimp only [P]; rw [hks]; exact hcone.inv
                        let E := kittenSubOf L ks.max_v.toNat
                        have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
                        have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV hinv.heff
                        have hE_mv : ks.max_v = E.mv32 := by
                          dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
                        have hE_eq : kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base) = E := by
                          dsimp only [E]; rw [hks]; rfl
                        have hscr_L : vs.scratch_buf.length = L.scrLen :=
                          hscr_len.trans hL_scr.symm
                        have hks_slab : KittenState.ofSlab L (vs.scratch_buf.drop L.k6Base) = ks :=
                          hks.symm
                        have hsh_ks : ks.ShapesOk E := hinv.shapes
                        have hkh_len : (kittenHdrWords ks).length = 32 :=
                          kittenHdrWords_length hsh_ks.hdrTail_len
                        have h15_inb : (15 : Nat) < (kittenHdrWords ks).length := by
                          rw [hkh_len]; omega
                        rw [array_scratch_eq_kitten hL hscr_L, hE_eq, hks_slab,
                          kittenMem_eq_sim] at hml
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m1 pk1 hpk1 _ hm1_raw
                            let ks1 : KittenState := { ks with nassump := 0#32 }
                            have hks1_hdr :
                                (kittenHdrWords ks).set 15 0#32 = kittenHdrWords ks1 :=
                              sim_hdr_set_nassump ks 0#32
                            have hm1_k : (array (t := i64) h.sim_sig sig ⋆ Eq (h.At hp) ⋆
                                array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                array (t := i32) h.glue_used vs.glue_used ⋆
                                array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
                                kittenMem E (L.kPtr h.scratch_buf) ks1 ⋆ R) m1 := by
                              dsimp only [FullHdr.At]
                              rw [hpk1, hks1_hdr] at hm1_raw
                              have hfl1 : ks1.flags = ks.flags := rfl
                              have hvs1 : ks1.vals = ks.vals := rfl
                              have hsr1 : kittenSimRest E (L.kPtr h.scratch_buf) ks1 =
                                  kittenSimRest E (L.kPtr h.scratch_buf) ks := rfl
                              rw [kittenMem_eq_sim, hfl1, hvs1, hsr1]
                              exact sep_cast hm1_raw (by simp only [sep_assoc])
                            have hm1 : (Eq (h.At hp) ⋆
                                array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
                                kittenMem E (L.kPtr h.scratch_buf) ks1 ⋆
                                (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                  array (t := i64) h.sim_sig sig ⋆
                                  array (t := i32) h.glue_used vs.glue_used ⋆ R)) m1 :=
                              sep_cast hm1_k (by ac_rfl)
                            have hsh1 : ks1.ShapesOk E := { hsh_ks with }
                            have hinv1 := kittenInv_set_nassump0 hinv
                            have htl1 := kittenTailEq_set_nassump (L := L) ks 0#32
                            have hkh1_len : (kittenHdrWords ks1).length = 32 :=
                              kittenHdrWords_length hsh1.hdrTail_len
                            have h11_inb : (11 : Nat) < (kittenHdrWords ks1).length := by
                              rw [hkh1_len]; omega
                            refine wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
                              (fun _ m' => m1 = m') ?_ ?_
                            · rintro _ rem0 _ rfl
                              rw [Blocks.get_here]; dsimp only
                              have hj1 := sim_join_scratch
                                (R0 := Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                  array (t := i64) h.sim_sig sig ⋆
                                  array (t := i32) h.glue_used vs.glue_used ⋆ R)
                                hL_scr hscr_len hE (kittenSubOf_cap L ks.max_v.toNat) hsh1 hE_mv
                                (sep_cast hm1 (by ac_rfl))
                              dsimp only at hj1
                              rcases hj1 with ⟨hscr1_len, hpre1, hof1, hm1_arr⟩
                              let scr1 := vs.scratch_buf.take L.k6Base ++ kittenToSlab ks1
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSolve
                              refine ⟨h, vs.glue_used, scr1, P,
                                array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                  array (t := i64) h.sim_sig sig ⋆ R,
                                hcap_lt, hgu_len, hscr1_len, hof1 ▸ hinv1, hcone.nv_le_maxV,
                                sep_cast hm1_arr (by ac_rfl), ?_⟩
                              intro st0 fuel' gu2 scr2 m2
                              dsimp only
                              intro hgu2_len hscr2_len hfuel' hgu2_other hpre2_1 hinv2 _ hnv2 htl2
                                hna2 _ _ _ hunsat2 hm2
                              have hpre2 : ∀ i < L.k6Base, scr2[i]? = vs.scratch_buf[i]? :=
                                fun i hi => (hpre2_1 i hi).trans (hpre1 i hi)
                              have htl12 : kittenTailEq L ks (kittenStateOfScratch L scr2) := by
                                rw [hof1] at htl2; exact sim_tailEq_trans htl1 htl2
                              have hgu2_hwm : gu2[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
                                hgu2_other swpGuHwm (by unfold swpGuHwm; omega)
                                  (by unfold swpGuHwm; decide) (by unfold swpGuHwm; decide)
                              have hhw2 : SweepHwmOk (h.set_fuel fuel') gu2 scr2 := by
                                have h0 := sweepHwmOk_setFuel_of_tailEq hhw (hks ▸ htl12) fuel'
                                dsimp only [SweepHwmOk] at h0 ⊢
                                rwa [hgu2_hwm]
                              have hnv2' :
                                  (kittenStateOfScratch L scr2).nv =
                                    (kittenStateOfScratch L vs.scratch_buf).nv := by
                                rw [hnv2, hof1, ← hks]
                              have hvs2_eq :
                                  ((vs.set .sim_sig sig).set .glue_used gu2).set .scratch_buf scr2 =
                                    { vs with
                                      sim_sig := sig
                                      glue_used := gu2
                                      scratch_buf := scr2 } := by
                                cases vs; rfl
                              have hcone2 : SweepConeOk F_cur (h.set_fuel fuel')
                                  { vs with
                                    sim_sig := sig
                                    glue_used := gu2
                                    scratch_buf := scr2 } nv.toNat :=
                                sweepConeOk_of_sim hcone fuel' sig gu2 scr2 hscr_len hscr2_len
                                  hpre2 (by dsimp only [P] at hinv2; rwa [hks] at hinv2) hnv2'
                              have hm2_full : (Eq ((h.set_fuel fuel').At hp) ⋆
                                  ArrSet (h.set_fuel fuel') sweepSimArrs
                                    { vs with
                                      sim_sig := sig
                                      glue_used := gu2
                                      scratch_buf := scr2 } ⋆ R) m2 := by
                                rw [sim_arr_eq]
                                exact sep_cast hm2 (by ac_rfl)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hna2' : (kittenStateOfScratch L scr2).nassump = 0#32 := by
                                      rw [hna2, hof1]
                                    exact hQ 0xFFFFFFFF#32 fuel' sig gu2 scr2 m2 hsigL hgu2_len
                                      hscr2_len hfuel' hgu2_other hpre2 hnv2'
                                      (hvs2_eq.symm ▸ hcone2) (by rw [hvs2_eq]; exact hhw2)
                                      (fun _ => sim_unsat_empty_assump hna2'
                                        (hunsat2 (by assumption)))
                                      (fun hne => absurd rfl hne) (hvs2_eq.symm ▸ hm2_full)
                                · ftactic =>
                                    exact hQ 0#32 fuel' sig gu2 scr2 m2 hsigL hgu2_len hscr2_len
                                      hfuel' hgu2_other hpre2 hnv2' (hvs2_eq.symm ▸ hcone2)
                                      (by rw [hvs2_eq]; exact hhw2) (fun hc => by contradiction)
                                      (fun _ => by decide) (hvs2_eq.symm ▸ hm2_full)
                                · ftactic =>
                                    have hlen2 : ArrLensOk (h.set_fuel fuel') sweepSimArrs
                                        { vs with
                                          sim_sig := sig
                                          glue_used := gu2
                                          scratch_buf := scr2 } := by
                                      intro a ha
                                      simp only [sweepSimArrs, List.mem_cons,
                                        List.not_mem_nil, or_false] at ha
                                      rcases ha with rfl | rfl | rfl | rfl
                                      · exact hws_len
                                      · exact hsigL
                                      · exact hgu2_len
                                      · exact hscr2_len
                                    have hknv_eff2 : (kittenStateOfScratch L scr2).nv.toNat ≤
                                        (kittenStateOfScratch L scr2).max_v.toNat := by
                                      have hle := hinv2.clauses.nv_le
                                      rw [kittenSubOf_effV hinv2.heff] at hle
                                      exact hle
                                    have hnv_mx2 :
                                        nv.toNat ≤ 2 * (h.set_fuel fuel').max_vars.toNat :=
                                      Nat.le_trans hcone2.nv_le_cv
                                        (Nat.le_trans hcv_le
                                          (Nat.le_mul_of_pos_left _ (by decide)))
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSig
                                    refine ⟨h.set_fuel fuel',
                                      { vs with
                                        sim_sig := sig
                                        glue_used := gu2
                                        scratch_buf := scr2 }, R,
                                      hmv_lt, hcap_lt, hcv_le,
                                      hlen2, hinv2.heff, hcone.nv_le_maxV, hknv_eff2, hnv_mx2,
                                      hcone2.cone_lt, hm2_full, ?_⟩
                                    intro sig' m' hsig' hm'
                                    have hvs'_eq :
                                        ((vs.set .sim_sig sig').set .glue_used gu2).set
                                          .scratch_buf scr2 =
                                        { vs with
                                          sim_sig := sig'
                                          glue_used := gu2
                                          scratch_buf := scr2 } := by
                                      cases vs; rfl
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hQ 1#32 fuel' sig' gu2 scr2 m' hsig' hgu2_len
                                          hscr2_len hfuel' hgu2_other hpre2 hnv2'
                                          (hvs'_eq.symm ▸ sweepConeOk_of_sim hcone fuel' sig' gu2
                                            scr2 hscr_len hscr2_len hpre2
                                            (by dsimp only [P] at hinv2; rwa [hks] at hinv2) hnv2')
                                          (by rw [hvs'_eq]; exact hhw2)
                                          (fun hc => by contradiction) (fun _ => by decide)
                                          (by rw [hvs'_eq]; exact hm')
                            · intro Jrem hJrem
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact rfl
                                · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
