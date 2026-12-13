/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.CommonPhases
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Initial Probing Branch Proof (`Proofs.Probe.InitPhases`)

Verifies `probeInitBranchExpr` (`initial = true` branch of `kissat_probe`: congruence,
backbone, sweep, substitute, and factor loop + execution) against `ProbeSpState` and `ProbePost`.

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Src.Probe

/-! ## 1. HOAS Sub-Phase Projectors for `initial = true` -/

@[expose] public def probeInitDummyContBool : Cont [.bool] := fun _ _ => True
@[expose] public def probeInitDummyCont0 : Cont [] := fun _ _ => True

@[expose] public def probeInitAfterCongExpr (hp dt saved_prob : BitVec 64) (J_t : Cont [])
    (b : Bool) : Expr Val Cont [i64] :=
  eGrpHead1 probeInitDummyContBool b (probeInitBranchExpr hp dt saved_prob J_t)

@[expose] public def probeInitAfterBackboneExpr (hp dt saved_prob : BitVec 64) (J_t : Cont [])
    (b : Bool) : Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eCall64 0#64 (eSkipLet (probeInitAfterCongExpr hp dt saved_prob J_t b))))

@[expose] public def probeInitAfterSweepExpr (hp dt saved_prob : BitVec 64) (J_t : Cont [])
    (b1 b2 : Bool) : Expr Val Cont [i64] :=
  eGrpHead1 probeInitDummyContBool b2 (probeInitAfterBackboneExpr hp dt saved_prob J_t b1)

@[expose] public def probeInitAfterSubstExpr (hp dt saved_prob : BitVec 64) (J_t : Cont [])
    (b1 : Bool) : Expr Val Cont [i64] :=
  eGrpHead0 probeInitDummyCont0 (probeInitAfterSweepExpr hp dt saved_prob J_t b1 true)

/-! ## 2. `initial = true` Phase 1: Congruence (`enter_dense_mode_extended` + `congruence`) -/

private theorem probeInit_cong_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} (hQ : ProbePost F F0 hp h0 R Q)
    (hs2 : ProbeSpState F0 hp h0 h2 ext2 vs2)
    (hm2 : (ProbeMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2)
    (hcont : ∀ b hc extc vsc mc,
      ProbeSpState F0 hp h0 hc extc vsc →
      (ProbeMem hp hc extc vsc ⋆ F hp hc ⋆ R) mc →
      wp Γ Q X (probeInitAfterCongExpr hp dt h0.probing J_t b) mc) :
    wp Γ Q X (probeInitBranchExpr hp dt h0.probing J_t) m2 := by
  unfold probeInitBranchExpr
  refine wp_join_group (ts := [.bool])
    (fun (b, _) mc => ∃ hc extc vsc,
      ProbeSpState F0 hp h0 hc extc vsc ∧
      (ProbeMem hp hc extc vsc ⋆ F hp hc ⋆ R) mc) ?_ ?_
  · rintro _ ⟨b, ⟨⟩⟩ mc ⟨hc, extc, vsc, hsc, hmc⟩
    rw [Blocks.get_here]
    exact hcont b hc extc vsc mc hsc hmc
  · intro J_cg hJ_cg
    refine wp_probe_delaying deps.delaying hs2.m6 hs2.bounds hs2.lens hm2 rfl rfl ?_
    intro bdel h3 ext3 vs3 m3 hm6_3 hv3 hcfg3 hb3 hl3 hfu3 _ hca3 hm3
    have hs3 := probeSpState_of_core hm6_3 hv3 hcfg3 hb3 hl3 hfu3 hca3 hs2
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨h3, ext3, vs3, hs3, hm3⟩
      · ftactic => {
          refine wp_join_group (ts := [.bool])
            (fun (b, _) mc => ∃ hc extc vsc,
              ProbeSpState F0 hp h0 hc extc vsc ∧
              (ProbeMem hp hc extc vsc ⋆ F hp hc ⋆ R) mc) ?_ ?_
          · rintro _ ⟨b, ⟨⟩⟩ mc ⟨hc, extc, vsc, hsc, hmc⟩
            rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => exact ⟨hc, extc, vsc, hsc, hmc⟩
          · intro J_cg1 hJ_cg1
            refine wp_probe_enterDenseCong deps.enterDenseCong hs3 hm3 rfl ?_ ?_
            · intro hd extd vsd md hsd hmd
              have hmd' : (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
                  ArrSet hd probeArrs vsd ⋆ swpSchedRegion hd ⋆ F hp hd ⋆ R) md := by
                unfold ProbeMem at hmd; framecalc using hmd
              sym =>
                fsteps_nogrp
                · ftactic => {
                    clear hmd'
                    refine wp_probe_dense deps.congruence hsd hmd rfl ?_
                    intro rc hc_d vsc_d mc_d hsc_d _ hrc h20c hmc_d
                    sym =>
                      fsteps_nogrp
                      · ftactic => {
                          have hunsat : F0.Unsat := h20c (by assumption)
                          refine wp_probe_resumeSparse deps.resumeSparse hsc_d hmc_d rfl ?_
                          intro _ hr_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp hfl_sp _ _ _
                            hm_sp
                          have hm_sp' : (Eq (hr_sp.At hp) ⋆ array64 (hp - 2304#64) ext_sp ⋆
                              ArrSet hr_sp probeArrs vs_sp ⋆ swpSchedRegion hr_sp ⋆
                              F hp hr_sp ⋆ R) m_sp := by
                            unfold ProbeMem at hm_sp; framecalc using hm_sp
                          clear hm_sp
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                rename_i m_s hm_s
                                let h_fin := hr_sp.set_probing h0.probing
                                have hfr := denseHdrFrame_set_probing hr_sp h0.probing
                                have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                clear hm_s hm_sp'
                                exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ
                                  hm6_sp hcfg_sp hb_sp hl_sp hfl_sp hunsat hm_fin rfl rfl rfl rfl
                                    rfl
                              }
                        }
                      · ftactic => {
                          have hmc_d' : (Eq (hc_d.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
                              ArrSet hc_d probeArrs vsc_d ⋆ swpSchedRegion hc_d ⋆
                              F hp hc_d ⋆ R) mc_d := by
                            unfold ProbeMem at hmc_d; framecalc using hmc_d
                          clear hmc_d
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                have hm_back : (ProbeMem hp hc_d extd vsc_d ⋆
                                    F hp hc_d ⋆ R) mc_d := by
                                  unfold ProbeMem; framecalc using hmc_d'
                                clear hmc_d'
                                refine wp_join_group (ts := [])
                                  (fun _ m_dl => ∃ h_dl e_dl vs_dl,
                                    ProbeDnState F0 hp h0 h_dl e_dl vs_dl ∧
                                    (ProbeMem hp h_dl e_dl vs_dl ⋆ F hp h_dl ⋆ R) m_dl) ?_ ?_
                                · rintro _ ⟨⟩ m_dl ⟨h_dl, e_dl, vs_dl, hs_dl, hm_dl⟩
                                  rw [Blocks.get_here]
                                  refine wp_probe_resumeSparse deps.resumeSparse
                                    hs_dl hm_dl rfl ?_
                                  intro r_sp h_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp
                                    hfl_sp
                                    _ hr20 hinv_sp hm_sp
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => {
                                        have hm_sp' : (Eq (h_sp.At hp) ⋆
                                            array64 (hp - 2304#64) ext_sp ⋆
                                            ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                                            F hp h_sp ⋆ R) m_sp := by
                                          unfold ProbeMem at hm_sp; framecalc using hm_sp
                                        clear hm_sp
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => {
                                              rename_i m_s hm_s
                                              let h_fin := h_sp.set_probing h0.probing
                                              have hfr := denseHdrFrame_set_probing h_sp h0.probing
                                              have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                              clear hm_s hm_sp'
                                              exact wp_probe_finish_ret20_setProbing deps.setWm
                                                (by decide) hQ hm6_sp hcfg_sp hb_sp hl_sp hfl_sp
                                                (hr20 (by assumption)) hm_fin rfl rfl rfl rfl rfl
                                            }
                                      }
                                    · ftactic => {
                                        have hs_sp : ProbeSpState F0 hp h0 h_sp ext_sp vs_sp :=
                                          ⟨hm6_sp, hcfg_sp, hb_sp, hl_sp, hinv_sp (by assumption),
                                            hfl_sp⟩
                                        refine wp_join_group (ts := [.bool])
                                          (fun (_, _) mj => ∃ hj ej vj,
                                            ProbeSpState F0 hp h0 hj ej vj ∧
                                            (ProbeMem hp hj ej vj ⋆ F hp hj ⋆ R) mj) ?_ ?_
                                        · rintro _ ⟨b2, ⟨⟩⟩ mj ⟨hj, ej, vj, hsj, hmj⟩
                                          rw [Blocks.get_here]
                                          sym => fsteps_nogrp; ftactic => exact ⟨hj, ej, vj, hsj,
                                            hmj⟩
                                        · intro J_s hJ_s
                                          have hm_sp' : (Eq (h_sp.At hp) ⋆
                                              array64 (hp - 2304#64) ext_sp ⋆
                                              ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                                              F hp h_sp ⋆ R) m_sp := by
                                            unfold ProbeMem at hm_sp; framecalc using hm_sp
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => {
                                                clear hm_sp'
                                                have hgu_len := glueUsed_len_64 hs_sp.lens
                                                have hgu_34 : 34 < vs_sp.glue_used.length := by
                                                  omega
                                                have hsp_ex := probeMem_extract_glueUsed hm_sp
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => {
                                                      rename_i m_gu pk_gu pk_h_gu hlen_gu hm_gu
                                                      have hgu_sp := probeSpState_set_glueUsed
                                                        hlen_gu (by
                                                          obtain ⟨_, hw⟩ := hs_sp.inv
                                                          rw [pk_h_gu, List.getElem?_set_ne
                                                            (by decide)]
                                                          exact hw.swp_sched_len_le) hs_sp
                                                      have hgu_m : (ProbeMem hp h_sp ext_sp
                                                          (vs_sp.set .glue_used pk_gu) ⋆
                                                          F hp h_sp ⋆ R) m_gu :=
                                                        probeMem_insert_glueUsed
                                                          (by framecalc using hm_gu)
                                                      clear hm_gu hsp_ex hm_sp
                                                      refine wp_probe_subst deps.substitute
                                                        hgu_sp hgu_m rfl ?_
                                                      intro r_sb h_sb ext_sb vs_sb m_sb hm6_sb
                                                        hcfg_sb hb_sb hl_sb hfl_sb hrs_sb h20_sb
                                                        hinv_sb hm_sb
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => {
                                                            have hm_sb' : (Eq (h_sb.At hp) ⋆
                                                                array64 (hp - 2304#64) ext_sb ⋆
                                                                ArrSet h_sb probeArrs vs_sb ⋆
                                                                swpSchedRegion h_sb ⋆
                                                                F hp h_sb ⋆ R) m_sb := by
                                                              unfold ProbeMem at hm_sb
                                                              framecalc using hm_sb
                                                            clear hm_sb
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic => {
                                                                  rename_i m_s hm_s
                                                                  let h_fin := h_sb.set_probing
                                                                    h0.probing
                                                                  have hfr :=
                                                                    denseHdrFrame_set_probing
                                                                      h_sb h0.probing
                                                                  have hm_fin :=
                                                                    probeMem_set_hdr_of_frame hF
                                                                      hfr hm_s
                                                                  clear hm_s hm_sb'
                                                                  exact
                                                                    wp_probe_finish_ret20_setProbing
                                                                      deps.setWm (by decide) hQ
                                                                      hm6_sb hcfg_sb hb_sb hl_sb
                                                                      hfl_sb
                                                                      (h20_sb (by assumption))
                                                                      hm_fin rfl rfl rfl rfl rfl
                                                                }
                                                          }
                                                        · ftactic => exact ⟨h_sb, ext_sb, vs_sb,
                                                            ⟨hm6_sb, hcfg_sb, hb_sb, hl_sb,
                                                              hinv_sb (by
                                                                rcases hrs_sb with rfl | h20 <;>
                                                                  first | exact rfl |
                                                                    exact absurd h20
                                                                      (by assumption)),
                                                              hfl_sb⟩,
                                                            hm_sb⟩
                                                    }
                                              }
                                            · ftactic => {
                                                clear hm_sp'
                                                exact ⟨h_sp, ext_sp, vs_sp, hs_sp, hm_sp⟩
                                              }
                                      }
                                · intro J_dl hJ_dl
                                  refine wp_join_group (ts := [])
                                    (fun _ m_bp => ∃ h_bp e_bp vs_bp,
                                      ProbeDnState F0 hp h0 h_bp e_bp vs_bp ∧
                                      (ProbeMem hp h_bp e_bp vs_bp ⋆ F hp h_bp ⋆ R) m_bp) ?_ ?_
                                  · rintro _ ⟨⟩ m_bp ⟨h_bp, e_bp, vs_bp, hs_bp, hm_bp⟩
                                    rw [Blocks.get_here]
                                    refine wp_probe_bumpDelay deps.bumpDelay hs_bp.m6
                                      hs_bp.bounds hs_bp.lens hm_bp rfl rfl ?_
                                    intro h_bp' e_bp' vs_bp' m_bp' hm6' hv' hc' hb' hl' hfu' _
                                      hca' hm_bp'
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨h_bp', e_bp', vs_bp',
                                          probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca'
                                            hs_bp,
                                          hm_bp'⟩
                                  · intro J_bp hJ_bp
                                    have hmc_dl : (Eq (hc_d.At hp) ⋆
                                        array64 (hp - 2304#64) extd ⋆
                                        ArrSet hc_d probeArrs vsc_d ⋆ swpSchedRegion hc_d ⋆
                                        F hp hc_d ⋆ R) mc_d := by
                                      unfold ProbeMem at hm_back
                                      framecalc using hm_back
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => {
                                          clear hmc_dl
                                          refine wp_probe_reduceDelay deps.reduceDelay hsc_d.m6
                                            hsc_d.bounds hsc_d.lens hm_back rfl rfl ?_
                                          intro h_rd e_rd vs_rd m_rd hm6' hv' hc' hb' hl' hfu' _
                                            hca' hm_rd
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact ⟨h_rd, e_rd, vs_rd,
                                                probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca'
                                                  hsc_d,
                                                hm_rd⟩
                                        }
                                      · ftactic => {
                                          clear hmc_dl
                                          exact ⟨hc_d, extd, vsc_d, hsc_d, hm_back⟩
                                        }
                                      · ftactic => {
                                          clear hmc_dl
                                          exact ⟨hc_d, extd, vsc_d, hsc_d, hm_back⟩
                                        }
                              }
                        }
                }
            · intro hsp_f ext_f vs_f m_f hs_f hm_f
              have hm_f' : (Eq (hsp_f.At hp) ⋆ array64 (hp - 2304#64) ext_f ⋆
                  ArrSet hsp_f probeArrs vs_f ⋆ swpSchedRegion hsp_f ⋆ F hp hsp_f ⋆ R) m_f := by
                unfold ProbeMem at hm_f; framecalc using hm_f
              sym =>
                fsteps_nogrp
                · ftactic => {
                    rename_i m_s hm_s
                    have hinc : hsp_f.inconsistent ≠ 0#64 := by assumption
                    have hunsat : F0.Unsat := probeSparseInv_inconsistent_unsat hs_f.inv hinc
                    let h_fin := hsp_f.set_probing h0.probing
                    have hfr := denseHdrFrame_set_probing hsp_f h0.probing
                    have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                    clear hm_s hm_f' hm_f
                    have hs_fin := probeSpState_set_probing h0.probing hs_f
                    exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin hunsat
                      hm_fin rfl rfl rfl rfl rfl
                  }
                · ftactic => {
                    clear hm_f'
                    exact ⟨hsp_f, ext_f, vs_f, hs_f, hm_f⟩
                  }
        }

/-! ## 3. `initial = true` Phase 2: Backbone & Sweep -/

private theorem probeInit_backbone_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hc0 : FullHdr} {extc : List (BitVec 64)}
    {vsc : ArrVals} {R : Mem 64 → Prop} {mc : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {b : Bool} (hQ : ProbePost F F0 hp h0 R Q)
    (hsc : ProbeSpState F0 hp h0 hc0 extc vsc)
    (hmc : (ProbeMem hp hc0 extc vsc ⋆ F hp hc0 ⋆ R) mc)
    (hcont : ∀ hb extb vsb mb,
      ProbeSpState F0 hp h0 hb extb vsb →
      (ProbeMem hp hb extb vsb ⋆ F hp hb ⋆ R) mb →
      wp Γ Q X (probeInitAfterBackboneExpr hp dt h0.probing J_t b) mb) :
    wp Γ Q X (probeInitAfterCongExpr hp dt h0.probing J_t b) mc := by
  unfold probeInitAfterCongExpr probeInitBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead1, eGrpHead0, eJnzT, eGrpBody0, eSkipStore, eSkipLet, eLd64, eCall64,
    Blocks.get_here, dite_true]
  have hmc' : (Eq (hc0.At hp) ⋆ array64 (hp - 2304#64) extc ⋆
      ArrSet hc0 probeArrs vsc ⋆ swpSchedRegion hc0 ⋆ F hp hc0 ⋆ R) mc := by
    unfold ProbeMem at hmc; framecalc using hmc
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hmc'
        refine wp_probe_sparseM6 deps.backbone hsc hmc rfl ?_
        intro rb hb extb vsb mb hsb _ h20b hmb
        sym =>
          fsteps_nogrp
          · ftactic => {
              have hmb' : (Eq (hb.At hp) ⋆ array64 (hp - 2304#64) extb ⋆
                  ArrSet hb probeArrs vsb ⋆ swpSchedRegion hb ⋆ F hp hb ⋆ R) mb := by
                unfold ProbeMem at hmb; framecalc using hmb
              clear hmb
              sym =>
                fsteps_nogrp
                · ftactic => {
                    rename_i m_s hm_s
                    let h_fin := hb.set_probing h0.probing
                    have hfr := denseHdrFrame_set_probing hb h0.probing
                    have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                    clear hm_s hmb'
                    have hs_fin := probeSpState_set_probing h0.probing hsb
                    exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin
                      (h20b (by assumption)) hm_fin rfl rfl rfl rfl rfl
                  }
            }
          · ftactic => exact hcont hb extb vsb mb hsb hmb
      }

private theorem probeInit_sweep_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hb : FullHdr} {extb : List (BitVec 64)}
    {vsb : ArrVals} {R : Mem 64 → Prop} {mb : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {b1 : Bool} (hQ : ProbePost F F0 hp h0 R Q)
    (hsb : ProbeSpState F0 hp h0 hb extb vsb)
    (hmb : (ProbeMem hp hb extb vsb ⋆ F hp hb ⋆ R) mb)
    (hcont : ∀ b2 hsw extsw vssw msw,
      ProbeSpState F0 hp h0 hsw extsw vssw →
      (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw →
      wp Γ Q X (probeInitAfterSweepExpr hp dt h0.probing J_t b1 b2) msw) :
    wp Γ Q X (probeInitAfterBackboneExpr hp dt h0.probing J_t b1) mb := by
  unfold probeInitAfterBackboneExpr probeInitAfterCongExpr probeInitBranchExpr
    probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead1, eGrpHead0, eJnzT, eJnzE, eGrpBody0, eSkipStore, eSkipLet, eLd64, eCall64,
    Blocks.get_here, dite_true]
  refine wp_join_group (ts := [.bool])
    (fun (b2, _) msw => ∃ hsw extsw vssw,
      ProbeSpState F0 hp h0 hsw extsw vssw ∧
      (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw) ?_ ?_
  · rintro _ ⟨b2, ⟨⟩⟩ msw ⟨hsw, extsw, vssw, hssw, hmsw⟩
    rw [Blocks.get_here]
    exact hcont b2 hsw extsw vssw msw hssw hmsw
  · intro J_sw hJ_sw
    refine wp_probe_delaying deps.delaying hsb.m6 hsb.bounds hsb.lens hmb rfl rfl ?_
    intro bdel h3 ext3 vs3 m3 hm6_3 hv3 hcfg3 hb3 hl3 hfu3 _ hca3 hm3
    have hs3 := probeSpState_of_core hm6_3 hv3 hcfg3 hb3 hl3 hfu3 hca3 hsb
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨h3, ext3, vs3, hs3, hm3⟩
      · ftactic => {
          refine wp_join_group (ts := [.bool])
            (fun (b2, _) msw => ∃ hsw extsw vssw,
              ProbeSpState F0 hp h0 hsw extsw vssw ∧
              (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw) ?_ ?_
          · rintro _ ⟨b2, ⟨⟩⟩ msw ⟨hsw, extsw, vssw, hssw, hmsw⟩
            rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => exact ⟨hsw, extsw, vssw, hssw, hmsw⟩
          · intro J_sw1 hJ_sw1
            refine wp_probe_enterDense deps.enterDense hs3 hm3 rfl ?_ ?_
            · intro hd extd vsd md hsd hmd
              have hgu_len := glueUsed_len_64 hsd.lens
              have hgu_32 : 32 < vsd.glue_used.length := by omega
              have hmd_ex := probeMem_extract_glueUsed hmd
              sym =>
                fsteps_nogrp
                · ftactic => {
                    rename_i m_gu pk_gu pk_h_gu hlen_gu hm_gu
                    let vsd' := vsd.set .glue_used pk_gu
                    have hmd' : (ProbeMem hp hd extd vsd' ⋆ F hp hd ⋆ R) m_gu :=
                      probeMem_insert_glueUsed (by framecalc using hm_gu)
                    have hsd' : ProbeDnState F0 hp h0 hd extd vsd' :=
                      probeDnState_set_glueUsed hlen_gu (by
                        obtain ⟨_, hw_gu⟩ := hsd.inv
                        rw [pk_h_gu, List.getElem?_set_ne (by decide)]
                        exact hw_gu.swp_sched_len_le) hsd
                    clear hm_gu hmd_ex hmd
                    refine wp_probe_dense deps.sweep hsd' hmd' rfl ?_
                    intro rsw hsw vssw msw hssw _ hrsw h20sw hmsw
                    sym =>
                      fsteps_nogrp
                      · ftactic => {
                          have hunsat : F0.Unsat := h20sw (by assumption)
                          refine wp_probe_resumeSparse deps.resumeSparse hssw hmsw rfl ?_
                          intro _ hr_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp hfl_sp _ _ _
                            hm_sp
                          have hm_sp' : (Eq (hr_sp.At hp) ⋆ array64 (hp - 2304#64) ext_sp ⋆
                              ArrSet hr_sp probeArrs vs_sp ⋆ swpSchedRegion hr_sp ⋆
                              F hp hr_sp ⋆ R) m_sp := by
                            unfold ProbeMem at hm_sp; framecalc using hm_sp
                          clear hm_sp
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                rename_i m_s hm_s
                                let h_fin := hr_sp.set_probing h0.probing
                                have hfr := denseHdrFrame_set_probing hr_sp h0.probing
                                have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                clear hm_s hm_sp'
                                exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ
                                  hm6_sp hcfg_sp hb_sp hl_sp hfl_sp hunsat hm_fin rfl rfl rfl rfl
                                    rfl
                              }
                        }
                      · ftactic => {
                          have hgu_len2 := glueUsed_len_64 hssw.lens
                          have hgu_32_2 : 32 < vssw.glue_used.length := by omega
                          have hgu_eq : hsw.glue_used = hd.glue_used :=
                            congrArg FullHdrCfg.glue_used (hsd'.cfg.symm.trans hssw.cfg)
                          have hmsw_ex := probeMem_extract_glueUsed hmsw
                          rw [hgu_eq] at hmsw_ex
                          clear hmsw
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                rw [← hgu_eq] at hmsw_ex
                                have hmsw : (ProbeMem hp hsw extd vssw ⋆ F hp hsw ⋆ R) msw := by
                                  have hset : vssw.set .glue_used vssw.glue_used = vssw := by
                                    ext a <;> cases a <;> rfl
                                  have h1 := probeMem_insert_glueUsed
                                    (by simpa only [sep_assoc] using hmsw_ex)
                                  rwa [hset] at h1
                                clear hmsw_ex
                                refine wp_join_group (ts := [])
                                  (fun _ m_dl => ∃ h_dl e_dl vs_dl,
                                    ProbeDnState F0 hp h0 h_dl e_dl vs_dl ∧
                                    (ProbeMem hp h_dl e_dl vs_dl ⋆ F hp h_dl ⋆ R) m_dl) ?_ ?_
                                · rintro _ ⟨⟩ m_dl ⟨h_dl, e_dl, vs_dl, hs_dl, hm_dl⟩
                                  rw [Blocks.get_here]
                                  refine wp_probe_resumeSparse deps.resumeSparse
                                    hs_dl hm_dl rfl ?_
                                  intro r_sp h_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp
                                    hfl_sp
                                    _ hr20 hinv_sp hm_sp
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => {
                                        have hm_sp' : (Eq (h_sp.At hp) ⋆
                                            array64 (hp - 2304#64) ext_sp ⋆
                                            ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                                            F hp h_sp ⋆ R) m_sp := by
                                          unfold ProbeMem at hm_sp
                                          framecalc using hm_sp
                                        clear hm_sp
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => {
                                              rename_i m_s hm_s
                                              let h_fin := h_sp.set_probing h0.probing
                                              have hfr := denseHdrFrame_set_probing h_sp h0.probing
                                              have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                              clear hm_s hm_sp'
                                              exact wp_probe_finish_ret20_setProbing deps.setWm
                                                (by decide) hQ hm6_sp hcfg_sp hb_sp hl_sp hfl_sp
                                                (hr20 (by assumption)) hm_fin rfl rfl rfl rfl rfl
                                            }
                                      }
                                    · ftactic => {
                                        have hs_sp : ProbeSpState F0 hp h0 h_sp ext_sp vs_sp :=
                                          ⟨hm6_sp, hcfg_sp, hb_sp, hl_sp, hinv_sp (by assumption),
                                            hfl_sp⟩
                                        refine wp_join_group (ts := [.bool])
                                          (fun (_, _) mj => ∃ hj ej vj,
                                            ProbeSpState F0 hp h0 hj ej vj ∧
                                            (ProbeMem hp hj ej vj ⋆ F hp hj ⋆ R) mj) ?_ ?_
                                        · rintro _ ⟨b2, ⟨⟩⟩ mj ⟨hj, ej, vj, hsj, hmj⟩
                                          rw [Blocks.get_here]
                                          sym => fsteps_nogrp; ftactic => exact ⟨hj, ej, vj, hsj,
                                            hmj⟩
                                        · intro J_s hJ_s
                                          have hm_sp' : (Eq (h_sp.At hp) ⋆
                                              array64 (hp - 2304#64) ext_sp ⋆
                                              ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                                              F hp h_sp ⋆ R) m_sp := by
                                            unfold ProbeMem at hm_sp
                                            framecalc using hm_sp
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => {
                                                clear hm_sp'
                                                have hgu_len := glueUsed_len_64 hs_sp.lens
                                                have hgu_34 : 34 < vs_sp.glue_used.length := by
                                                  omega
                                                have hsp_ex := probeMem_extract_glueUsed hm_sp
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => {
                                                      rename_i m_gu pk_gu pk_h_gu hlen_gu hm_gu
                                                      have hgu_sp := probeSpState_set_glueUsed
                                                        hlen_gu (by
                                                          obtain ⟨_, hw⟩ := hs_sp.inv
                                                          rw [pk_h_gu, List.getElem?_set_ne
                                                            (by decide)]
                                                          exact hw.swp_sched_len_le) hs_sp
                                                      have hgu_m : (ProbeMem hp h_sp ext_sp
                                                          (vs_sp.set .glue_used pk_gu) ⋆
                                                          F hp h_sp ⋆ R) m_gu :=
                                                        probeMem_insert_glueUsed
                                                          (by framecalc using hm_gu)
                                                      clear hm_gu hsp_ex hm_sp
                                                      refine wp_probe_subst deps.substitute
                                                        hgu_sp hgu_m rfl ?_
                                                      intro r_sb h_sb ext_sb vs_sb m_sb hm6_sb
                                                        hcfg_sb hb_sb hl_sb hfl_sb hrs_sb h20_sb
                                                        hinv_sb hm_sb
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => {
                                                            have hm_sb' : (Eq (h_sb.At hp) ⋆
                                                                array64 (hp - 2304#64) ext_sb ⋆
                                                                ArrSet h_sb probeArrs vs_sb ⋆
                                                                swpSchedRegion h_sb ⋆
                                                                F hp h_sb ⋆ R) m_sb := by
                                                              unfold ProbeMem at hm_sb
                                                              framecalc using hm_sb
                                                            clear hm_sb
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic => {
                                                                  rename_i m_s hm_s
                                                                  let h_fin := h_sb.set_probing
                                                                    h0.probing
                                                                  have hfr :=
                                                                    denseHdrFrame_set_probing
                                                                      h_sb h0.probing
                                                                  have hm_fin :=
                                                                    probeMem_set_hdr_of_frame hF
                                                                      hfr hm_s
                                                                  clear hm_s hm_sb'
                                                                  exact
                                                                    wp_probe_finish_ret20_setProbing
                                                                      deps.setWm (by decide) hQ
                                                                      hm6_sb hcfg_sb hb_sb hl_sb
                                                                      hfl_sb
                                                                      (h20_sb (by assumption))
                                                                      hm_fin rfl rfl rfl rfl rfl
                                                                }
                                                          }
                                                        · ftactic => exact ⟨h_sb, ext_sb, vs_sb,
                                                            ⟨hm6_sb, hcfg_sb, hb_sb, hl_sb,
                                                              hinv_sb (by
                                                                rcases hrs_sb with rfl | h20 <;>
                                                                  first | exact rfl |
                                                                    exact absurd h20
                                                                      (by assumption)),
                                                              hfl_sb⟩,
                                                            hm_sb⟩
                                                    }
                                              }
                                            · ftactic => {
                                                clear hm_sp'
                                                exact ⟨h_sp, ext_sp, vs_sp, hs_sp, hm_sp⟩
                                              }
                                      }
                                · intro J_dl hJ_dl
                                  refine wp_join_group (ts := [])
                                    (fun _ m_bp => ∃ h_bp e_bp vs_bp,
                                      ProbeDnState F0 hp h0 h_bp e_bp vs_bp ∧
                                      (ProbeMem hp h_bp e_bp vs_bp ⋆ F hp h_bp ⋆ R) m_bp) ?_ ?_
                                  · rintro _ ⟨⟩ m_bp ⟨h_bp, e_bp, vs_bp, hs_bp, hm_bp⟩
                                    rw [Blocks.get_here]
                                    refine wp_probe_bumpDelay deps.bumpDelay hs_bp.m6
                                      hs_bp.bounds hs_bp.lens hm_bp rfl rfl ?_
                                    intro h_bp' e_bp' vs_bp' m_bp' hm6' hv' hc' hb' hl' hfu' _
                                      hca' hm_bp'
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨h_bp', e_bp', vs_bp',
                                          probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca'
                                            hs_bp,
                                          hm_bp'⟩
                                  · intro J_bp hJ_bp
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => {
                                          refine wp_probe_reduceDelay deps.reduceDelay hssw.m6
                                            hssw.bounds hssw.lens hmsw rfl rfl ?_
                                          intro h_rd e_rd vs_rd m_rd hm6' hv' hc' hb' hl' hfu' _
                                            hca' hm_rd
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact ⟨h_rd, e_rd, vs_rd,
                                                probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca'
                                                  hssw,
                                                hm_rd⟩
                                        }
                                      · ftactic => exact ⟨hsw, extd, vssw, hssw, hmsw⟩
                                      · ftactic => exact ⟨hsw, extd, vssw, hssw, hmsw⟩
                                      · ftactic => exact ⟨hsw, extd, vssw, hssw, hmsw⟩
                              }
                        }
                  }
            · intro hsp_f ext_f vs_f m_f hs_f hm_f
              have hm_f' : (Eq (hsp_f.At hp) ⋆ array64 (hp - 2304#64) ext_f ⋆
                  ArrSet hsp_f probeArrs vs_f ⋆ swpSchedRegion hsp_f ⋆ F hp hsp_f ⋆ R) m_f := by
                unfold ProbeMem at hm_f; framecalc using hm_f
              sym =>
                fsteps_nogrp
                · ftactic => {
                    rename_i m_s hm_s
                    have hinc : hsp_f.inconsistent ≠ 0#64 := by assumption
                    have hunsat : F0.Unsat := probeSparseInv_inconsistent_unsat hs_f.inv hinc
                    let h_fin := hsp_f.set_probing h0.probing
                    have hfr := denseHdrFrame_set_probing hsp_f h0.probing
                    have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                    clear hm_s hm_f' hm_f
                    have hs_fin := probeSpState_set_probing h0.probing hs_f
                    exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin hunsat
                      hm_fin rfl rfl rfl rfl rfl
                  }
                · ftactic => {
                    clear hm_f'
                    exact ⟨hsp_f, ext_f, vs_f, hs_f, hm_f⟩
                  }
        }

/-! ## 5. `initial = true` Phase 4: Substitute (`clauses_irred > 0` → `kissat_substitute`) -/

private theorem probeInit_subst_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 h3 : FullHdr} {ext3 : List (BitVec 64)}
    {vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} (b1 b2 : Bool) (hQ : ProbePost F F0 hp h0 R Q)
    (hs3 : ProbeSpState F0 hp h0 h3 ext3 vs3)
    (hm3 : (ProbeMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3)
    (hcont : ∀ hf extf vsf mf,
      ProbeSpState F0 hp h0 hf extf vsf →
      (ProbeMem hp hf extf vsf ⋆ F hp hf ⋆ R) mf →
      wp Γ Q X (probeInitAfterSubstExpr hp dt h0.probing J_t b1) mf) :
    wp Γ Q X (probeInitAfterSweepExpr hp dt h0.probing J_t b1 b2) m3 := by
  unfold probeInitAfterSweepExpr probeInitAfterBackboneExpr probeInitAfterCongExpr
    probeInitBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead1, eGrpHead0, eJnzT, eJnzE, eGrpBody0, eSkipStore, eSkipLet, eLd64, eCall64,
    Blocks.get_here, dite_true]
  refine wp_join_group (ts := [])
    (fun _ mf => ∃ hf extf vsf,
      ProbeSpState F0 hp h0 hf extf vsf ∧
      (ProbeMem hp hf extf vsf ⋆ F hp hf ⋆ R) mf) ?_ ?_
  · rintro _ ⟨⟩ mf ⟨hf, extf, vsf, hsf, hmf⟩
    rw [Blocks.get_here]
    exact hcont hf extf vsf mf hsf hmf
  · intro J_sb hJ_sb
    have hm3' : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
        ArrSet h3 probeArrs vs3 ⋆ swpSchedRegion h3 ⋆ F hp h3 ⋆ R) m3 := by
      unfold ProbeMem at hm3; framecalc using hm3
    sym =>
      fsteps_nogrp
      · ftactic => {
          refine wp_probe_subst deps.substitute hs3 hm3' rfl ?_
          intro rsb hsb ext_sb vs_sb msb hm6sb hcfgsb hbsb hlsb hflsb hrssb h20sb hinvsb hm_sb
          have hm_sb' : (Eq (hsb.At hp) ⋆ array64 (hp - 2304#64) ext_sb ⋆
              ArrSet hsb probeArrs vs_sb ⋆ swpSchedRegion hsb ⋆ F hp hsb ⋆ R) msb := by
            unfold ProbeMem at hm_sb; framecalc using hm_sb
          clear hm3'
          sym =>
            fsteps_nogrp
            · ftactic => {
                rename_i m_s hm_s
                let h_fin := hsb.set_probing h0.probing
                have hfr := denseHdrFrame_set_probing hsb h0.probing
                have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                clear hm_s hm_sb' hm_sb
                exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ hm6sb
                  hcfgsb hbsb hlsb
                  hflsb (h20sb (by assumption)) hm_fin rfl rfl rfl rfl rfl
              }
            · ftactic => {
                clear hm_sb'
                exact ⟨hsb, ext_sb, vs_sb,
                  ⟨hm6sb, hcfgsb, hbsb, hlsb,
                    hinvsb (by rcases hrssb with rfl | h20 <;>
                      first | exact rfl | exact absurd h20 (by assumption)), hflsb⟩,
                  hm_sb⟩
              }
        }
      · ftactic => {
          clear hm3'
          exact ⟨h3, ext3, vs3, hs3, hm3⟩
        }

/-! ## 6. `initial = true` Phase 5: Factor (`clauses_irred / 10`, loop, `kissat_factor`) -/

private theorem probeInit_factor_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hf : FullHdr} {extf : List (BitVec 64)}
    {vsf : ArrVals} {R : Mem 64 → Prop} {mf : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} (b1 : Bool) (hQ : ProbePost F F0 hp h0 R Q)
    (hsf : ProbeSpState F0 hp h0 hf extf vsf)
    (hmf : (ProbeMem hp hf extf vsf ⋆ F hp hf ⋆ R) mf)
    (hJt : ∀ (x : Tup Val []) (mt : Mem 64),
      (∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
        (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) → J_t x mt) :
    wp Γ Q X (probeInitAfterSubstExpr hp dt h0.probing J_t b1) mf := by
  unfold probeInitAfterSubstExpr probeInitAfterSweepExpr probeInitAfterBackboneExpr
    probeInitAfterCongExpr probeInitBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead1, eGrpHead0, eJnzT, eJnzE, eGrpBody0, eSkipStore, eSkipLet, eLd64, eCall64,
    Blocks.get_here, dite_true]
  have hmf' : (Eq (hf.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
      ArrSet hf probeArrs vsf ⋆ swpSchedRegion hf ⋆ F hp hf ⋆ R) mf := by
    unfold ProbeMem at hmf; framecalc using hmf
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hmf'
        refine wp_while_state_pure (ts := [i64, i64])
          (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
          (μ := fun st => 19 - st.1.toNat) (Inv := fun _ => True) ?_ ?_
        · intro J_lp hJ_lp
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_lp (1#64, 10#64) trivial
        · intro J_lp st _ ih
          rw [Blocks.get_here]
          refine wp_join0 (fun m' => m' = mf) ?_ ?_
          · intro _ m_b hmb
            rcases hmb.symm with rfl
            rw [Blocks.get_here]
            refine wp_join_state1 (t := i64) (fun v : BitVec 64 => v)
              (fun _ m' => m' = mf) ?_ ?_
            · intro _ _ m' hm'
              rcases hm'.symm with rfl
              rw [Blocks.get_here]
              refine wp_join_group (ts := [])
                (fun _ mt => ∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
                  (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) ?_ ?_
              · rintro _ ⟨⟩ mt hmt
                rw [Blocks.get_here]
                exact hJt () mt hmt
              · intro Js hJs
                have hmb' : (Eq (hf.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
                    ArrSet hf probeArrs vsf ⋆ swpSchedRegion hf ⋆ F hp hf ⋆ R) mf := by
                  unfold ProbeMem at hmf; framecalc using hmf
                sym =>
                  fsteps_nogrp
                  · ftactic => {
                      clear hmb'
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply deps.extGet64
                      refine ⟨hf, extf, vsf, R, hsf.m6, hsf.bounds, hsf.lens, hmf, ?_⟩
                      intro _ hg1 extg1 vsg1 mg1 hm6g1 hvg1 hcg1 hbg1 hlg1 hfug1 _ hcag1 hmg1
                      have hsg1 := probeSpState_of_core hm6g1 hvg1 hcg1 hbg1 hlg1 hfug1 hcag1 hsf
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply deps.extGet64
                      refine ⟨hg1, extg1, vsg1, R, hsg1.m6, hsg1.bounds, hsg1.lens, hmg1, ?_⟩
                      intro _ hg2 extg2 vsg2 mg2 hm6g2 hvg2 hcg2 hbg2 hlg2 hfug2 _ hcag2 hmg2
                      have hsg2 := probeSpState_of_core hm6g2 hvg2 hcg2 hbg2 hlg2 hfug2 hcag2 hsg1
                      sym =>
                        fsteps_nogrp
                        · ftactic => {
                            refine wp_join_group (ts := [])
                              (fun _ md => ∃ hd ed vd, ProbeSpState F0 hp h0 hd ed vd ∧
                                (ProbeMem hp hd ed vd ⋆ F hp hd ⋆ R) md) ?_ ?_
                            · rintro _ ⟨⟩ md hmd
                              rw [Blocks.get_here]
                              sym => fsteps_nogrp; ftactic => exact hmd
                            · intro Js_d hJs_d
                              refine wp_probe_enterDenseEx deps.enterDenseEx hsg2 hmg2
                                rfl rfl ?_ ?_
                              · intro hd extd vsd md hsd hmd
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => {
                                      refine wp_probe_getWm deps.getWm (by decide) hsd.m6
                                        hsd.bounds hsd.lens hmd rfl rfl ?_
                                      intro _ hw extw vsw mw hm6w hvw hcw hbw hlw hfuw _
                                        hcaw hmw
                                      have hs_w1 := probeDnState_of_core hm6w hvw hcw hbw hlw
                                        hfuw hcaw hsd
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => {
                                            refine wp_probe_setWm deps.setWm (by decide) hm6w
                                              hbw hlw hmw rfl rfl rfl ?_
                                            intro hw2 extw2 vsw2 mw2 hm6w2 hvw2 hcw2 hbw2
                                              hlw2 hfuw2 _ hcaw2 hmw2
                                            have hsw := probeDnState_of_core hm6w2 hvw2 hcw2
                                              hbw2 hlw2 hfuw2 hcaw2 hs_w1
                                            refine wp_join_state1 (t := i64)
                                              (fun v : BitVec 64 => v)
                                              (fun _ ma => ma = mw2) ?_ ?_
                                            · intro J_a arg _ hma
                                              subst hma
                                              rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => {
                                                    refine wp_probe_dense deps.factor hsw hmw2
                                                      rfl ?_
                                                    intro _ hfa vsfa mfa hdnfa _ _ _ hmfa
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => {
                                                          refine wp_probe_resumeSparse
                                                            deps.resumeSparse hdnfa hmfa
                                                            rfl ?_
                                                          intro rres hsp extsp vssp msp hm6sp
                                                            hcfgsp hbsp hlsp hflsp hrres h20sp
                                                            hinvsp hmsp
                                                          have hmsp' : (Eq (hsp.At hp) ⋆
                                                              array64 (hp - 2304#64) extsp ⋆
                                                              ArrSet hsp probeArrs vssp ⋆
                                                              swpSchedRegion hsp ⋆
                                                              F hp hsp ⋆ R) msp := by
                                                            unfold ProbeMem at hmsp
                                                            framecalc using hmsp
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic => {
                                                                rename_i m_s hm_s
                                                                let h_fin :=
                                                                  hsp.set_probing h0.probing
                                                                have hfr :=
                                                                  denseHdrFrame_set_probing
                                                                    hsp h0.probing
                                                                have hm_fin :=
                                                                  probeMem_set_hdr_of_frame hF
                                                                    hfr hm_s
                                                                clear hm_s hmsp' hmsp
                                                                exact
                                                                  wp_probe_finish_ret20_setProbing
                                                                  deps.setWm (by decide) hQ
                                                                  hm6sp hcfgsp hbsp hlsp hflsp
                                                                  (h20sp (by assumption))
                                                                  hm_fin rfl rfl rfl rfl rfl
                                                              }
                                                            · ftactic => {
                                                                clear hmsp'
                                                                exact ⟨hsp, extsp, vssp,
                                                                  ⟨hm6sp, hcfgsp, hbsp, hlsp,
                                                                    hinvsp (by assumption),
                                                                    hflsp⟩,
                                                                  hmsp⟩
                                                              }
                                                        }
                                                  }
                                            · intro J_a hJ_a
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => exact rfl
                                                · ftactic => exact rfl
                                          }
                                    }
                              · intro hf' extf' vsf' mf' hsf' hmf'
                                have hmf'' : (Eq (hf'.At hp) ⋆ array64 (hp - 2304#64) extf' ⋆
                                    ArrSet hf' probeArrs vsf' ⋆ swpSchedRegion hf' ⋆
                                    F hp hf' ⋆ R) mf' := by
                                  unfold ProbeMem at hmf'
                                  framecalc using hmf'
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => {
                                      rename_i m_s hm_s
                                      have hinc : hf'.inconsistent ≠ 0#64 := by assumption
                                      have hunsat : F0.Unsat :=
                                        probeSparseInv_inconsistent_unsat hsf'.inv hinc
                                      let h_fin := hf'.set_probing h0.probing
                                      have hfr := denseHdrFrame_set_probing hf' h0.probing
                                      have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                      clear hm_s hmf'' hmf'
                                      have hs_fin := probeSpState_set_probing h0.probing hsf'
                                      exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ
                                        hs_fin hunsat hm_fin rfl rfl rfl rfl rfl
                                    }
                                  · ftactic => {
                                      clear hmf''
                                      exact ⟨hf', extf', vsf', hsf', hmf'⟩
                                    }
                          }
                        · ftactic => exact ⟨hg2, extg2, vsg2, hsg2, hmg2⟩
                    }
                  · ftactic => {
                      clear hmb'
                      exact ⟨hf, extf, vsf, hsf, hmf⟩
                    }
                  · ftactic => {
                      clear hmb'
                      exact ⟨hf, extf, vsf, hsf, hmf⟩
                    }
            · intro J_fa hJ_fa
              have hmf'' : (Eq (hf.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
                  ArrSet hf probeArrs vsf ⋆ swpSchedRegion hf ⋆ F hp hf ⋆ R) mf := by
                unfold ProbeMem at hmf; framecalc using hmf
              sym =>
                fsteps_nogrp
                · ftactic => {
                    clear hmf''
                    exact rfl
                  }
                · ftactic => {
                    clear hmf''
                    exact rfl
                  }
          · intro J_brk hJ_brk
            sym =>
              fsteps_nogrp
              · ftactic => {
                  have hfr : st.1.toNat < (19#64 : BitVec 64).toNat := by assumption
                  have h19 : (19#64 : BitVec 64).toNat = 19 := by decide
                  rw [h19] at hfr
                  have hfr1 : (st.1 + 1#64).toNat = st.1.toNat + 1 := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                    omega
                  exact ih (st.1 + 1#64, st.2 * 10#64)
                    (by change 19 - (st.1 + 1#64).toNat < 19 - st.1.toNat; omega) trivial
                }
              · ftactic => exact rfl
              · ftactic => exact rfl
      }

/-! ## 7. Combined `initial = true` Phase Driver -/

public theorem wp_probe_init (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} (hQ : ProbePost F F0 hp h0 R Q)
    (hs2 : ProbeSpState F0 hp h0 h2 ext2 vs2)
    (hm2 : (ProbeMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2)
    (hJt : ∀ (x : Tup Val []) (mt : Mem 64),
      (∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
        (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) → J_t x mt) :
    wp Γ Q X (probeInitBranchExpr hp dt h0.probing J_t) m2 := by
  refine probeInit_cong_wp Γ F hF deps hQ hs2 hm2 ?_
  intro b1 hc extc vsc mc hsc hmc
  refine probeInit_backbone_wp Γ F hF deps hQ hsc hmc ?_
  intro hb extb vsb mb hsb hmb
  refine probeInit_sweep_wp Γ F hF deps hQ hsb hmb ?_
  intro b2 h3 ext3 vs3 m3 hs3 hm3
  refine probeInit_subst_wp Γ F hF deps b1 b2 hQ hs3 hm3 ?_
  intro hf extf vsf mf hsf hmf
  exact probeInit_factor_wp Γ F hF deps b1 hQ hsf hmf hJt

end LeanQbe.T.Examples.Kissat.Proofs.Probe
