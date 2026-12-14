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
# Iterative Probing Loop Proof (`Proofs.Probe.LoopPhases`)

Verifies `probeLoopBranchExpr` (`initial = false` branch of `kissat_probe`: two-round outer loop,
active-variable scan over `flags`, congruence, substitute, backbone, vivify, sweep, transitive
reduction, and factor) against `ProbeSpState` and `ProbePost`.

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

/-! ## 1. HOAS Sub-Phase Projectors for `initial = false` -/

@[expose] public def probeLoopDummyCont0 : Cont [] := fun _ _ => True
@[expose] public def probeLoopDummyCont1 : Cont [i64] := fun _ _ => True
@[expose] public def probeLoopDummyCont2 : Cont [i64, i64] := fun _ _ => True

@[expose] public def eGrpBody1 {rs : List Ty} {t : Ty} (J : Cont [t]) :
    Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := [ts]) _ k) =>
    if h : ts = [t] then k (h ▸ J, PUnit.unit) else e
  | e => e

@[expose] public def probeLoopAfterDoneExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done : Cont [i64]) : Expr Val Cont [i64] :=
  eGrpBody1 J_done (probeLoopBranchExpr hp dt saved_prob J_t)

@[expose] public def probeLoopRoundExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round : BitVec 64) : Expr Val Cont [i64] :=
  eGrpHead1 J_round round (probeLoopAfterDoneExpr hp dt saved_prob J_t J_done)

@[expose] public def probeLoopAfterCountExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  let eRound := eJnzT (eSkipLet (probeLoopRoundExpr hp dt saved_prob J_t J_done J_round round))
  let eLoop := eGrpHead2 probeLoopDummyCont2 active 0#64 (eLd64 0#64 (eSkipLet eRound))
  eJnzE (eSkipLet (eLd64 0#64 (eSkipLet eLoop)))

@[expose] public def probeLoopAfterCongExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eGrpHead0 probeLoopDummyCont0
    (probeLoopAfterCountExpr hp dt saved_prob J_t J_done J_round round active)

@[expose] public def probeLoopAfterSubstExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eCall64 0#64
    (probeLoopAfterCongExpr hp dt saved_prob J_t J_done J_round round active)))

@[expose] public def probeLoopAfterBbExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eCall64 0#64 (eSkipLet
    (probeLoopAfterSubstExpr hp dt saved_prob J_t J_done J_round round active))))

@[expose] public def probeLoopAfterVivExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eJnzE (eSkipLet
    (eCall64 0#64 (probeLoopAfterBbExpr hp dt saved_prob J_t J_done J_round round active)))

@[expose] public def probeLoopAfterSweepExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eGrpHead0 probeLoopDummyCont0
    (probeLoopAfterVivExpr hp dt saved_prob J_t J_done J_round round active)

@[expose] public def probeLoopAfterSubst2Expr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eCall64 0#64
    (probeLoopAfterSweepExpr hp dt saved_prob J_t J_done J_round round active)))

@[expose] public def probeLoopAfterTrExpr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eCall64 0#64 (eSkipLet
    (probeLoopAfterSubst2Expr hp dt saved_prob J_t J_done J_round round active))))

@[expose] public def probeLoopAfterBb2Expr (hp dt saved_prob : BitVec 64)
    (J_t : Cont []) (J_done J_round : Cont [i64]) (round active : BitVec 64) :
    Expr Val Cont [i64] :=
  eJnzE (eSkipLet (eCall64 0#64 (eSkipLet
    (probeLoopAfterTrExpr hp dt saved_prob J_t J_done J_round round active))))

/-! ## 2. Active-Variable Count Loop (`flags[ai] & 1`) -/

private theorem probeLoop_count_wp (Γ : Env) (F : ProbeExtraFrame)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round : BitVec 64)
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hround : round.toNat < 2)
    (hcont : ∀ active,
      wp Γ Q X (probeLoopAfterCountExpr hp dt h0.probing J_t J_done J_round round active) m) :
    wp Γ Q X (probeLoopRoundExpr hp dt h0.probing J_t J_done J_round round) m := by
  unfold probeLoopRoundExpr probeLoopAfterDoneExpr probeLoopBranchExpr probeAfterTailGroup
    kissat_probe_body
  simp only [eGrpHead0, eGrpHead1, eGrpBody1, eGrpBody0, eJnzE, eSkipStore, eSkipLet, eLd64,
    eCall64, Blocks.get_here, dite_true]
  have h1 : round.toNat < (2#64 : BitVec 64).toNat := by
    have : (2#64 : BitVec 64).toNat = 2 := by decide
    omega
  have hfl_eq : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hfl : h.cur_vars.toNat ≤ vs.flags.length := by
    rw [hfl_eq]; exact hs.bounds.dense.cur_vars_le
  have hm_fl := probeMem_extract_flags hm
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hm_fl
        refine wp_while_state_pure (ts := [i64, i64])
          (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
          (μ := fun st => h.cur_vars.toNat - st.2.toNat) (Inv := fun _ => True) ?_ ?_
        · intro J_cnt hJ_cnt
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_cnt (0#64, 0#64) trivial
        · intro J_cnt st _ ih
          rw [Blocks.get_here]
          have hm_lp := probeMem_extract_flags hm
          sym =>
            fsteps_nogrp
            · ftactic => {
                have hlt : st.2.toNat < h.cur_vars.toNat := by assumption
                have hlen_fl : st.2.toNat < vs.flags.length := Nat.lt_of_lt_of_le hlt hfl
                refine wp_join_state1 (t := i64) (fun v : BitVec 64 => v)
                  (fun _ m' => m' = m) ?_ ?_
                · intro _ active' m' hm'
                  rcases hm'.symm with rfl
                  rw [Blocks.get_here]
                  clear hm_lp
                  sym =>
                    fsteps_nogrp
                    · ftactic => {
                        have hlt1 : (st.2 + 1#64).toNat = st.2.toNat + 1 := by
                          have hb := hs.bounds.dense.cur_vars_le
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                          omega
                        exact ih (active', st.2 + 1#64)
                          (by change h.cur_vars.toNat - (st.2 + 1#64).toNat <
                              h.cur_vars.toNat - st.2.toNat; omega) trivial
                      }
                · intro J_inc hJ_inc
                  sym =>
                    fsteps_nogrp
                    · ftactic => { clear hm_lp; exact rfl }
                    · ftactic => { clear hm_lp; exact rfl }
              }
            · ftactic => {
                clear hm_lp
                exact hcont st.1
              }
      }

/-! ## 3. Iterative Phase 1: Congruence (`enter_dense_mode_extended` + `congruence`) -/

private theorem probeLoop_cong_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hs1 : ProbeSpState F0 hp h0 h1 ext1 vs1)
    (hm1 : (ProbeMem hp h1 ext1 vs1 ⋆ F hp h1 ⋆ R) m1)
    (hcont : ∀ hc extc vsc mc,
      ProbeSpState F0 hp h0 hc extc vsc →
      (ProbeMem hp hc extc vsc ⋆ F hp hc ⋆ R) mc →
      wp Γ Q X (probeLoopAfterCongExpr hp dt h0.probing J_t J_done J_round round active) mc) :
    wp Γ Q X (probeLoopAfterCountExpr hp dt h0.probing J_t J_done J_round round active) m1 := by
  unfold probeLoopAfterCountExpr probeLoopRoundExpr probeLoopAfterDoneExpr probeLoopBranchExpr
    probeAfterTailGroup kissat_probe_body
  simp only [eJnzE, eSkipLet, eLd64, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1, eGrpBody0,
    eSkipStore, eCall64]
  refine wp_join_group (ts := [])
    (fun _ mc => ∃ hc extc vsc,
      ProbeSpState F0 hp h0 hc extc vsc ∧
      (ProbeMem hp hc extc vsc ⋆ F hp hc ⋆ R) mc) ?_ ?_
  · rintro _ ⟨⟩ mc ⟨hc, extc, vsc, hsc, hmc⟩
    rw [Blocks.get_here]
    exact hcont hc extc vsc mc hsc hmc
  · intro J_cg hJ_cg
    refine wp_probe_delaying deps.delaying hs1.m6 hs1.bounds hs1.lens hm1 rfl rfl ?_
    intro bdel h_d ext2 vs2 m2 hm6_2 hv2 hc2 hb2 hl2 hfu2 _ hca2 hm2
    have hs2 := probeSpState_of_core hm6_2 hv2 hc2 hb2 hl2 hfu2 hca2 hs1
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨h_d, ext2, vs2, hs2, hm2⟩
      · ftactic => {
          refine wp_join_group (ts := [])
            (fun _ mc => ∃ hc extc vsc,
              ProbeSpState F0 hp h0 hc extc vsc ∧
              (ProbeMem hp hc extc vsc ⋆ F hp hc ⋆ R) mc) ?_ ?_
          · rintro _ ⟨⟩ mc ⟨hc, extc, vsc, hsc, hmc⟩
            rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => exact ⟨hc, extc, vsc, hsc, hmc⟩
          · intro J_cg1 hJ_cg1
            refine wp_probe_enterDenseCong deps.enterDenseCong hs2 hm2 rfl ?_ ?_
            · intro hd extd vsd md hsd hmd
              have hmd' : (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
                  ArrSet hd probeArrs vsd ⋆ swpSchedRegion hd ⋆ F hp hd ⋆ R) md := by
                unfold ProbeMem at hmd; framecalc using hmd
              sym =>
                fsteps_nogrp
                · ftactic => {
                    clear hmd'
                    refine wp_probe_dense deps.congruence hsd hmd rfl ?_
                    intro rcg hcg vscg mcg hscg _ hrcg h20cg hmcg
                    sym =>
                      fsteps_nogrp
                      · ftactic => {
                          have hunsat : F0.Unsat := h20cg (by assumption)
                          refine wp_probe_resumeSparse deps.resumeSparse hscg hmcg rfl ?_
                          intro _ hsp extsp vssp msp hm6sp hcfgsp hbsp hlsp hflsp _ _ _ hmsp
                          have hmsp' : (Eq (hsp.At hp) ⋆ array64 (hp - 2304#64) extsp ⋆
                              ArrSet hsp probeArrs vssp ⋆ swpSchedRegion hsp ⋆
                              F hp hsp ⋆ R) msp := by
                            unfold ProbeMem at hmsp; framecalc using hmsp
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                rename_i m_s hm_s
                                let h_fin := hsp.set_probing h0.probing
                                have hfr := denseHdrFrame_set_probing hsp h0.probing
                                have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                clear hm_s hmsp' hmsp
                                exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ
                                  hm6sp hcfgsp hbsp hlsp hflsp hunsat hm_fin rfl rfl rfl rfl rfl
                              }
                        }
                      · ftactic => {
                          have hmcg' : (Eq (hcg.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
                              ArrSet hcg probeArrs vscg ⋆ swpSchedRegion hcg ⋆
                              F hp hcg ⋆ R) mcg := by
                            unfold ProbeMem at hmcg; framecalc using hmcg
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                clear hmcg'
                                refine wp_join_group (ts := [])
                                  (fun _ mr => ∃ hr er vsr, ProbeDnState F0 hp h0 hr er vsr ∧
                                    (ProbeMem hp hr er vsr ⋆ F hp hr ⋆ R) mr) ?_ ?_
                                · rintro _ ⟨⟩ mr ⟨hr, er, vsr, hsr, hmr⟩
                                  rw [Blocks.get_here]
                                  refine wp_probe_resumeSparse deps.resumeSparse hsr hmr rfl ?_
                                  intro r_sp h_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp
                                    hfl_sp
                                    _ hr20 hinv_sp hm_sp
                                  have hm_sp' : (Eq (h_sp.At hp) ⋆
                                      array64 (hp - 2304#64) ext_sp ⋆
                                      ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                                      F hp h_sp ⋆ R) m_sp := by
                                    unfold ProbeMem at hm_sp
                                    framecalc using hm_sp
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => {
                                        rename_i m_s hm_s
                                        let h_fin := h_sp.set_probing h0.probing
                                        have hfr := denseHdrFrame_set_probing h_sp h0.probing
                                        have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                        clear hm_s hm_sp' hm_sp
                                        exact wp_probe_finish_ret20_setProbing deps.setWm
                                          (by decide)
                                          hQ hm6_sp hcfg_sp hb_sp hl_sp hfl_sp
                                          (hr20 (by assumption)) hm_fin rfl rfl rfl rfl rfl
                                      }
                                    · ftactic => {
                                        clear hm_sp'
                                        exact ⟨h_sp, ext_sp, vs_sp,
                                          ⟨hm6_sp, hcfg_sp, hb_sp, hl_sp, hinv_sp (by assumption),
                                            hfl_sp⟩,
                                          hm_sp⟩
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
                                    have hmcg_u : (Eq (hcg.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
                                        ArrSet hcg probeArrs vscg ⋆ swpSchedRegion hcg ⋆
                                        F hp hcg ⋆ R) mcg := by
                                      unfold ProbeMem at hmcg; framecalc using hmcg
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => {
                                          clear hmcg_u
                                          refine wp_probe_reduceDelay deps.reduceDelay hscg.m6
                                            hscg.bounds hscg.lens hmcg rfl rfl ?_
                                          intro h_rd e_rd vs_rd m_rd hm6' hv' hc' hb' hl' hfu' _
                                            hca' hm_rd
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact ⟨h_rd, e_rd, vs_rd,
                                                probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca'
                                                  hscg,
                                                hm_rd⟩
                                        }
                                      · ftactic => {
                                          clear hmcg_u
                                          exact ⟨hcg, extd, vscg, hscg, hmcg⟩
                                        }
                                      · ftactic => {
                                          clear hmcg_u
                                          exact ⟨hcg, extd, vscg, hscg, hmcg⟩
                                        }
                              }
                        }
                  }
            · intro hsp_f ext_f vs_f m_f hs_f hm_f
              have hm_f' : (Eq (hsp_f.At hp) ⋆ array64 (hp - 2304#64) ext_f ⋆
                  ArrSet hsp_f probeArrs vs_f ⋆ swpSchedRegion hsp_f ⋆
                  F hp hsp_f ⋆ R) m_f := by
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

/-! ## 4. Iterative Phases 2–4: Substitute, Backbone (`dt / 50`), and Vivify -/

private theorem probeLoop_subst_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hc0 : FullHdr} {extc : List (BitVec 64)}
    {vsc : ArrVals} {R : Mem 64 → Prop} {mc : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hsc : ProbeSpState F0 hp h0 hc0 extc vsc)
    (hmc : (ProbeMem hp hc0 extc vsc ⋆ F hp hc0 ⋆ R) mc)
    (hcont : ∀ hsb extsb vssb msb,
      ProbeSpState F0 hp h0 hsb extsb vssb →
      (ProbeMem hp hsb extsb vssb ⋆ F hp hsb ⋆ R) msb →
      wp Γ Q X (probeLoopAfterSubstExpr hp dt h0.probing J_t J_done J_round round active) msb) :
    wp Γ Q X (probeLoopAfterCongExpr hp dt h0.probing J_t J_done J_round round active) mc := by
  unfold probeLoopAfterCongExpr probeLoopAfterCountExpr probeLoopRoundExpr
    probeLoopAfterDoneExpr probeLoopBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead0, eJnzE, eSkipLet, eLd64, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, eCall64, Blocks.get_here, dite_true]
  refine wp_probe_subst deps.substitute hsc hmc rfl ?_
  intro rsb hsb extsb vssb msb hm6sb hcfgsb hbsb hlsb hflsb hrssb h20sb hinvsb hmsb
  sym =>
    fstep
    fstep
    · ftactic => {
        have hmsb' : (Eq (hsb.At hp) ⋆ array64 (hp - 2304#64) extsb ⋆
            ArrSet hsb probeArrs vssb ⋆ swpSchedRegion hsb ⋆ F hp hsb ⋆ R) msb := by
          unfold ProbeMem at hmsb; framecalc using hmsb
        sym =>
          fsteps_nogrp
          · ftactic => {
              rename_i m_s hm_s
              let h_fin := hsb.set_probing h0.probing
              have hfr := denseHdrFrame_set_probing hsb h0.probing
              have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
              clear hm_s hmsb' hmsb
              exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ hm6sb
                hcfgsb hbsb hlsb
                hflsb (h20sb (by assumption)) hm_fin rfl rfl rfl rfl rfl
            }
      }
    · ftactic => {
        exact hcont hsb extsb vssb msb
          ⟨hm6sb, hcfgsb, hbsb, hlsb,
            hinvsb (by rcases hrssb with rfl | h20 <;>
              first | exact rfl | exact absurd h20 (by assumption)), hflsb⟩
          hmsb
      }

private theorem probeLoop_bb_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hsb : FullHdr} {extsb : List (BitVec 64)}
    {vssb : ArrVals} {R : Mem 64 → Prop} {msb : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hssb : ProbeSpState F0 hp h0 hsb extsb vssb)
    (hmsb : (ProbeMem hp hsb extsb vssb ⋆ F hp hsb ⋆ R) msb)
    (hcont : ∀ hbb extbb vsbb mbb,
      ProbeSpState F0 hp h0 hbb extbb vsbb →
      (ProbeMem hp hbb extbb vsbb ⋆ F hp hbb ⋆ R) mbb →
      wp Γ Q X (probeLoopAfterBbExpr hp dt h0.probing J_t J_done J_round round active) mbb) :
    wp Γ Q X (probeLoopAfterSubstExpr hp dt h0.probing J_t J_done J_round round active) msb := by
  unfold probeLoopAfterSubstExpr probeLoopAfterCongExpr probeLoopAfterCountExpr probeLoopRoundExpr
    probeLoopAfterDoneExpr probeLoopBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eJnzE, eSkipLet, eCall64, eGrpHead0, eLd64, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, Blocks.get_here, dite_true]
  have hmsb' : (Eq (hsb.At hp) ⋆ array64 (hp - 2304#64) extsb ⋆
      ArrSet hsb probeArrs vssb ⋆ swpSchedRegion hsb ⋆ F hp hsb ⋆ R) msb := by
    unfold ProbeMem at hmsb; framecalc using hmsb
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hmsb'
        refine wp_probe_sparseM6 deps.backbone hssb hmsb rfl ?_
        intro rbb hbb extbb vsbb mbb hsbb _ h20bb hmbb
        have hmbb' : (Eq (hbb.At hp) ⋆ array64 (hp - 2304#64) extbb ⋆
            ArrSet hbb probeArrs vsbb ⋆ swpSchedRegion hbb ⋆ F hp hbb ⋆ R) mbb := by
          unfold ProbeMem at hmbb; framecalc using hmbb
        sym =>
          fsteps_nogrp
          · ftactic => {
              rename_i m_s hm_s
              let h_fin := hbb.set_probing h0.probing
              have hfr := denseHdrFrame_set_probing hbb h0.probing
              have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
              clear hm_s hmbb' hmbb
              have hs_fin := probeSpState_set_probing h0.probing hsbb
              exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin
                (h20bb (by assumption)) hm_fin rfl rfl rfl rfl rfl
            }
          · ftactic => {
              clear hmbb'
              exact hcont hbb extbb vsbb mbb hsbb hmbb
            }
      }

private theorem probeLoop_viv_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hbb : FullHdr} {extbb : List (BitVec 64)}
    {vsbb : ArrVals} {R : Mem 64 → Prop} {mbb : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hsbb : ProbeSpState F0 hp h0 hbb extbb vsbb)
    (hmbb : (ProbeMem hp hbb extbb vsbb ⋆ F hp hbb ⋆ R) mbb)
    (hcont : ∀ hvv extvv vsvv mvv,
      ProbeSpState F0 hp h0 hvv extvv vsvv →
      (ProbeMem hp hvv extvv vsvv ⋆ F hp hvv ⋆ R) mvv →
      wp Γ Q X (probeLoopAfterVivExpr hp dt h0.probing J_t J_done J_round round active) mvv) :
    wp Γ Q X (probeLoopAfterBbExpr hp dt h0.probing J_t J_done J_round round active) mbb := by
  unfold probeLoopAfterBbExpr probeLoopAfterSubstExpr probeLoopAfterCongExpr
    probeLoopAfterCountExpr probeLoopRoundExpr probeLoopAfterDoneExpr probeLoopBranchExpr
    probeAfterTailGroup kissat_probe_body
  simp only [eJnzE, eSkipLet, eCall64, eGrpHead0, eLd64, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, Blocks.get_here, dite_true]
  refine wp_probe_sparseM6 deps.vivify hsbb hmbb rfl ?_
  intro rvv hvv extvv vsvv mvv hsvv _ h20vv hmvv
  have hmvv' : (Eq (hvv.At hp) ⋆ array64 (hp - 2304#64) extvv ⋆
      ArrSet hvv probeArrs vsvv ⋆ swpSchedRegion hvv ⋆ F hp hvv ⋆ R) mvv := by
    unfold ProbeMem at hmvv; framecalc using hmvv
  sym =>
    fsteps_nogrp
    · ftactic => {
        rename_i m_s hm_s
        let h_fin := hvv.set_probing h0.probing
        have hfr := denseHdrFrame_set_probing hvv h0.probing
        have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
        clear hm_s hmvv' hmvv
        have hs_fin := probeSpState_set_probing h0.probing hsvv
        exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin
          (h20vv (by assumption)) hm_fin rfl rfl rfl rfl rfl
      }
    · ftactic => {
        clear hmvv'
        exact hcont hvv extvv vsvv mvv hsvv hmvv
      }

/-! ## 5. Iterative Phases 5–6: Sweep & Transitive Reduction -/

private theorem probeLoop_sweep_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hvv : FullHdr} {extvv : List (BitVec 64)}
    {vsvv : ArrVals} {R : Mem 64 → Prop} {mvv : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hsvv : ProbeSpState F0 hp h0 hvv extvv vsvv)
    (hmvv : (ProbeMem hp hvv extvv vsvv ⋆ F hp hvv ⋆ R) mvv)
    (hcont : ∀ hsw extsw vssw msw,
      ProbeSpState F0 hp h0 hsw extsw vssw →
      (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw →
      wp Γ Q X (probeLoopAfterSweepExpr hp dt h0.probing J_t J_done J_round round active) msw) :
    wp Γ Q X (probeLoopAfterVivExpr hp dt h0.probing J_t J_done J_round round active) mvv := by
  unfold probeLoopAfterVivExpr probeLoopAfterBbExpr probeLoopAfterSubstExpr
    probeLoopAfterCongExpr probeLoopAfterCountExpr probeLoopRoundExpr probeLoopAfterDoneExpr
    probeLoopBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eJnzE, eSkipLet, eCall64, eGrpHead0, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, eLd64, Blocks.get_here, dite_true]
  refine wp_join_group (ts := [])
    (fun _ msw => ∃ hsw extsw vssw,
      ProbeSpState F0 hp h0 hsw extsw vssw ∧
      (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw) ?_ ?_
  · rintro _ ⟨⟩ msw ⟨hsw, extsw, vssw, hssw, hmsw⟩
    rw [Blocks.get_here]
    exact hcont hsw extsw vssw msw hssw hmsw
  · intro J_sw hJ_sw
    refine wp_probe_delaying deps.delaying hsvv.m6 hsvv.bounds hsvv.lens hmvv rfl rfl ?_
    intro bdel h_d ext3 vs3 m3 hm6_3 hv3 hc3 hb3 hl3 hfu3 _ hca3 hm3
    have hs3 := probeSpState_of_core hm6_3 hv3 hc3 hb3 hl3 hfu3 hca3 hsvv
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨h_d, ext3, vs3, hs3, hm3⟩
      · ftactic => {
          refine wp_join_group (ts := [])
            (fun _ msw => ∃ hsw extsw vssw,
              ProbeSpState F0 hp h0 hsw extsw vssw ∧
              (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw) ?_ ?_
          · rintro _ ⟨⟩ msw ⟨hsw, extsw, vssw, hssw, hmsw⟩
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
                    have hmd' : (ProbeMem hp hd extd (vsd.set .glue_used pk_gu) ⋆
                        F hp hd ⋆ R) m_gu :=
                      probeMem_insert_glueUsed (by framecalc using hm_gu)
                    have hsd' : ProbeDnState F0 hp h0 hd extd (vsd.set .glue_used pk_gu) :=
                      probeDnState_set_glueUsed hlen_gu (by
                        obtain ⟨_, hw_gu⟩ := hsd.inv
                        rw [pk_h_gu, List.getElem?_set_ne (by decide)]
                        exact hw_gu.swp_sched_len_le) hsd
                    clear hm_gu hmd_ex
                    refine wp_probe_dense deps.sweep hsd' hmd' rfl ?_
                    intro rsw hsw vssw msw hssw _ hrsw h20sw hmsw
                    sym =>
                      fsteps_nogrp
                      · ftactic => {
                          refine wp_probe_resumeSparse deps.resumeSparse hssw hmsw rfl ?_
                          intro _ h_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp hfl_sp _ _ _
                            hm_sp
                          have hm_sp' : (Eq (h_sp.At hp) ⋆ array64 (hp - 2304#64) ext_sp ⋆
                              ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                              F hp h_sp ⋆ R) m_sp := by
                            unfold ProbeMem at hm_sp; framecalc using hm_sp
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                rename_i m_s hm_s
                                let h_fin := h_sp.set_probing h0.probing
                                have hfr := denseHdrFrame_set_probing h_sp h0.probing
                                have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                clear hm_s hm_sp' hm_sp
                                exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ
                                  hm6_sp hcfg_sp hb_sp hl_sp hfl_sp (h20sw (by assumption)) hm_fin
                                  rfl rfl rfl rfl rfl
                              }
                        }
                      · ftactic => {
                          have hgu_len2 := glueUsed_len_64 hssw.lens
                          have hgu_32_2 : 32 < vssw.glue_used.length := by omega
                          have hgu_eq : hsw.glue_used = hd.glue_used :=
                            congrArg FullHdrCfg.glue_used (hsd'.cfg.symm.trans hssw.cfg)
                          have hmsw_ex := probeMem_extract_glueUsed hmsw
                          rw [hgu_eq] at hmsw_ex
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                have hmsw2 : (ProbeMem hp hsw extd vssw ⋆ F hp hsw ⋆ R) msw := by
                                  clear hmsw_ex; exact hmsw
                                clear hmsw_ex
                                refine wp_join_group (ts := [])
                                  (fun _ m_dl => ∃ h_dl e_dl vs_dl,
                                    ProbeDnState F0 hp h0 h_dl e_dl vs_dl ∧
                                    (ProbeMem hp h_dl e_dl vs_dl ⋆ F hp h_dl ⋆ R) m_dl) ?_ ?_
                                · rintro _ ⟨⟩ m_dl ⟨h_dl, e_dl, vs_dl, hs_dl, hm_dl⟩
                                  rw [Blocks.get_here]
                                  refine wp_probe_resumeSparse deps.resumeSparse hs_dl hm_dl
                                    rfl ?_
                                  intro _ h_sp ext_sp vs_sp m_sp hm6_sp hcfg_sp hb_sp hl_sp hfl_sp
                                    _ hr_sp hinv_sp hm_sp
                                  have hm_sp' : (Eq (h_sp.At hp) ⋆
                                      array64 (hp - 2304#64) ext_sp ⋆
                                      ArrSet h_sp probeArrs vs_sp ⋆ swpSchedRegion h_sp ⋆
                                      F hp h_sp ⋆ R) m_sp := by
                                    unfold ProbeMem at hm_sp; framecalc using hm_sp
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => {
                                        rename_i m_s hm_s
                                        let h_fin := h_sp.set_probing h0.probing
                                        have hfr := denseHdrFrame_set_probing h_sp h0.probing
                                        have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                                        clear hm_s hm_sp' hm_sp
                                        exact wp_probe_finish_ret20_setProbing deps.setWm
                                          (by decide)
                                          hQ hm6_sp hcfg_sp hb_sp hl_sp hfl_sp
                                          (hr_sp (by assumption)) hm_fin rfl rfl rfl rfl rfl
                                      }
                                    · ftactic => {
                                        clear hm_sp'
                                        exact ⟨h_sp, ext_sp, vs_sp,
                                          ⟨hm6_sp, hcfg_sp, hb_sp, hl_sp, hinv_sp (by assumption),
                                            hfl_sp⟩,
                                          hm_sp⟩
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
                                    have hmsw_u : (Eq (hsw.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
                                        ArrSet hsw probeArrs vssw ⋆ swpSchedRegion hsw ⋆
                                        F hp hsw ⋆ R) msw := by
                                      unfold ProbeMem at hmsw2
                                      framecalc using hmsw2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => {
                                          clear hmsw_u
                                          refine wp_probe_reduceDelay deps.reduceDelay hssw.m6
                                            hssw.bounds hssw.lens hmsw2 rfl rfl ?_
                                          intro h_rd e_rd vs_rd m_rd hm6' hv' hc' hb' hl' hfu' _
                                            hca' hm_rd
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact ⟨h_rd, e_rd, vs_rd,
                                                probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca'
                                                  hssw,
                                                hm_rd⟩
                                        }
                                      · ftactic => {
                                          clear hmsw_u
                                          exact ⟨hsw, extd, vssw, hssw, hmsw2⟩
                                        }
                                      · ftactic => {
                                          clear hmsw_u
                                          exact ⟨hsw, extd, vssw, hssw, hmsw2⟩
                                        }
                                      · ftactic => {
                                          clear hmsw_u
                                          exact ⟨hsw, extd, vssw, hssw, hmsw2⟩
                                        }
                              }
                        }
                  }
            · intro hsp_f ext_f vs_f m_f hs_f hm_f
              have hm_f' : (Eq (hsp_f.At hp) ⋆ array64 (hp - 2304#64) ext_f ⋆
                  ArrSet hsp_f probeArrs vs_f ⋆ swpSchedRegion hsp_f ⋆
                  F hp hsp_f ⋆ R) m_f := by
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

/-! ## 6. Iterative Phases 6–8: Second Substitute, Transitive Reduction, and Second Backbone -/

private theorem probeLoop_subst2_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hsw : FullHdr} {extsw : List (BitVec 64)}
    {vssw : ArrVals} {R : Mem 64 → Prop} {msw : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hssw : ProbeSpState F0 hp h0 hsw extsw vssw)
    (hmsw : (ProbeMem hp hsw extsw vssw ⋆ F hp hsw ⋆ R) msw)
    (hcont : ∀ hs2 exts2 vss2 ms2,
      ProbeSpState F0 hp h0 hs2 exts2 vss2 →
      (ProbeMem hp hs2 exts2 vss2 ⋆ F hp hs2 ⋆ R) ms2 →
      wp Γ Q X (probeLoopAfterSubst2Expr hp dt h0.probing J_t J_done J_round round active) ms2) :
    wp Γ Q X (probeLoopAfterSweepExpr hp dt h0.probing J_t J_done J_round round active) msw := by
  unfold probeLoopAfterSweepExpr probeLoopAfterVivExpr probeLoopAfterBbExpr
    probeLoopAfterSubstExpr probeLoopAfterCongExpr probeLoopAfterCountExpr probeLoopRoundExpr
    probeLoopAfterDoneExpr probeLoopBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead0, eJnzE, eSkipLet, eCall64, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, eLd64, Blocks.get_here, dite_true]
  refine wp_probe_subst deps.substitute hssw hmsw rfl ?_
  intro rs2 hs2 exts2 vss2 ms2 hm6s2 hcfgs2 hbs2 hls2 hfls2 hrss2 h20s2 hinvs2 hms2
  sym =>
    fstep
    fstep
    · ftactic => {
        have hms2' : (Eq (hs2.At hp) ⋆ array64 (hp - 2304#64) exts2 ⋆
            ArrSet hs2 probeArrs vss2 ⋆ swpSchedRegion hs2 ⋆ F hp hs2 ⋆ R) ms2 := by
          unfold ProbeMem at hms2; framecalc using hms2
        sym =>
          fsteps_nogrp
          · ftactic => {
              rename_i m_s hm_s
              let h_fin := hs2.set_probing h0.probing
              have hfr := denseHdrFrame_set_probing hs2 h0.probing
              have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
              clear hm_s hms2' hms2
              exact wp_probe_finish_ret20_setProbing deps.setWm (by decide) hQ hm6s2
                hcfgs2 hbs2 hls2
                hfls2 (h20s2 (by assumption)) hm_fin rfl rfl rfl rfl rfl
            }
      }
    · ftactic => {
        exact hcont hs2 exts2 vss2 ms2
          ⟨hm6s2, hcfgs2, hbs2, hls2,
            hinvs2 (by rcases hrss2 with rfl | h20 <;>
              first | exact rfl | exact absurd h20 (by assumption)), hfls2⟩
          hms2
      }

private theorem probeLoop_tr_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hs2 : FullHdr} {exts2 : List (BitVec 64)}
    {vss2 : ArrVals} {R : Mem 64 → Prop} {ms2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hss2 : ProbeSpState F0 hp h0 hs2 exts2 vss2)
    (hms2 : (ProbeMem hp hs2 exts2 vss2 ⋆ F hp hs2 ⋆ R) ms2)
    (hcont : ∀ htr exttr vstr mtr,
      ProbeSpState F0 hp h0 htr exttr vstr →
      (ProbeMem hp htr exttr vstr ⋆ F hp htr ⋆ R) mtr →
      wp Γ Q X (probeLoopAfterTrExpr hp dt h0.probing J_t J_done J_round round active) mtr) :
    wp Γ Q X (probeLoopAfterSubst2Expr hp dt h0.probing J_t J_done J_round round active) ms2 := by
  unfold probeLoopAfterSubst2Expr probeLoopAfterSweepExpr probeLoopAfterVivExpr
    probeLoopAfterBbExpr probeLoopAfterSubstExpr probeLoopAfterCongExpr probeLoopAfterCountExpr
    probeLoopRoundExpr probeLoopAfterDoneExpr probeLoopBranchExpr probeAfterTailGroup
    kissat_probe_body
  simp only [eJnzE, eSkipLet, eCall64, eGrpHead0, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, eLd64, Blocks.get_here, dite_true]
  have hms2' : (Eq (hs2.At hp) ⋆ array64 (hp - 2304#64) exts2 ⋆
      ArrSet hs2 probeArrs vss2 ⋆ swpSchedRegion hs2 ⋆ F hp hs2 ⋆ R) ms2 := by
    unfold ProbeMem at hms2; framecalc using hms2
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hms2'
        refine wp_probe_transRed deps.transRed hss2 hms2 rfl rfl ?_
        intro rtr htr exttr vstr mtr hstr _ h20tr hmtr
        sym =>
          fstep
          fstep
          · ftactic => {
              have hmtr' : (Eq (htr.At hp) ⋆ array64 (hp - 2304#64) exttr ⋆
                  ArrSet htr probeArrs vstr ⋆ swpSchedRegion htr ⋆ F hp htr ⋆ R) mtr := by
                unfold ProbeMem at hmtr; framecalc using hmtr
              sym =>
                fsteps_nogrp
                · ftactic => {
                    rename_i m_s hm_s
                    let h_fin := htr.set_probing h0.probing
                    have hfr := denseHdrFrame_set_probing htr h0.probing
                    have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                    clear hm_s hmtr' hmtr
                    have hs_fin := probeSpState_set_probing h0.probing hstr
                    exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin
                      (h20tr (by assumption)) hm_fin rfl rfl rfl rfl rfl
                  }
            }
          · ftactic => exact hcont htr exttr vstr mtr hstr hmtr
      }

private theorem probeLoop_bb2_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 htr : FullHdr} {exttr : List (BitVec 64)}
    {vstr : ArrVals} {R : Mem 64 → Prop} {mtr : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hstr : ProbeSpState F0 hp h0 htr exttr vstr)
    (hmtr : (ProbeMem hp htr exttr vstr ⋆ F hp htr ⋆ R) mtr)
    (hcont : ∀ hb2 extb2 vsb2 mb2,
      ProbeSpState F0 hp h0 hb2 extb2 vsb2 →
      (ProbeMem hp hb2 extb2 vsb2 ⋆ F hp hb2 ⋆ R) mb2 →
      wp Γ Q X (probeLoopAfterBb2Expr hp dt h0.probing J_t J_done J_round round active) mb2) :
    wp Γ Q X (probeLoopAfterTrExpr hp dt h0.probing J_t J_done J_round round active) mtr := by
  unfold probeLoopAfterTrExpr probeLoopAfterSubst2Expr probeLoopAfterSweepExpr
    probeLoopAfterVivExpr probeLoopAfterBbExpr probeLoopAfterSubstExpr probeLoopAfterCongExpr
    probeLoopAfterCountExpr probeLoopRoundExpr probeLoopAfterDoneExpr probeLoopBranchExpr
    probeAfterTailGroup kissat_probe_body
  simp only [eJnzE, eSkipLet, eCall64, eGrpHead0, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, eLd64, Blocks.get_here, dite_true]
  have hmtr' : (Eq (htr.At hp) ⋆ array64 (hp - 2304#64) exttr ⋆
      ArrSet htr probeArrs vstr ⋆ swpSchedRegion htr ⋆ F hp htr ⋆ R) mtr := by
    unfold ProbeMem at hmtr; framecalc using hmtr
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hmtr'
        refine wp_probe_sparseM6 deps.backbone hstr hmtr rfl ?_
        intro rb2 hb2 extb2 vsb2 mb2 hsb2 _ h20b2 hmb2
        sym =>
          fstep
          fstep
          · ftactic => {
              have hmb2' : (Eq (hb2.At hp) ⋆ array64 (hp - 2304#64) extb2 ⋆
                  ArrSet hb2 probeArrs vsb2 ⋆ swpSchedRegion hb2 ⋆ F hp hb2 ⋆ R) mb2 := by
                unfold ProbeMem at hmb2; framecalc using hmb2
              sym =>
                fsteps_nogrp
                · ftactic => {
                    rename_i m_s hm_s
                    let h_fin := hb2.set_probing h0.probing
                    have hfr := denseHdrFrame_set_probing hb2 h0.probing
                    have hm_fin := probeMem_set_hdr_of_frame hF hfr hm_s
                    clear hm_s hmb2' hmb2
                    have hs_fin := probeSpState_set_probing h0.probing hsb2
                    exact wp_probe_finish_ret20_sp deps.setWm (by decide) hQ hs_fin
                      (h20b2 (by assumption)) hm_fin rfl rfl rfl rfl rfl
                  }
            }
          · ftactic => exact hcont hb2 extb2 vsb2 mb2 hsb2 hmb2
      }

/-! ## 7. Iterative Phases 9–10: Factor, Re-Count Active, and Outer Two-Round Loop -/

private theorem probeLoop_factor_wp (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 hb2 : FullHdr} {extb2 : List (BitVec 64)}
    {vsb2 : ArrVals} {R : Mem 64 → Prop} {mb2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} {J_done J_round : Cont [i64]} (round active : BitVec 64)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hsb2 : ProbeSpState F0 hp h0 hb2 extb2 vsb2)
    (hmb2 : (ProbeMem hp hb2 extb2 vsb2 ⋆ F hp hb2 ⋆ R) mb2)
    (hDone : ∀ (mt : Mem 64),
      (∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
        (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) → J_done (round, ()) mt)
    (hNext : ∀ (ht : FullHdr) (et : List (BitVec 64)) (vt : ArrVals) (mt : Mem 64),
      ProbeSpState F0 hp h0 ht et vt → (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt →
      J_round (round + 1#64, ()) mt) :
    wp Γ Q X
      (probeLoopAfterBb2Expr hp dt h0.probing J_t J_done J_round round active) mb2 := by
  unfold probeLoopAfterBb2Expr probeLoopAfterTrExpr probeLoopAfterSubst2Expr
    probeLoopAfterSweepExpr probeLoopAfterVivExpr probeLoopAfterBbExpr probeLoopAfterSubstExpr
    probeLoopAfterCongExpr probeLoopAfterCountExpr probeLoopRoundExpr probeLoopAfterDoneExpr
    probeLoopBranchExpr probeAfterTailGroup kissat_probe_body
  simp only [eGrpHead0, eSkipLet, eJnzE, eCall64, eGrpHead2, eJnzT, eGrpHead1, eGrpBody1,
    eGrpBody0, eSkipStore, eLd64, Blocks.get_here, dite_true]
  have hmb2' : (Eq (hb2.At hp) ⋆ array64 (hp - 2304#64) extb2 ⋆
      ArrSet hb2 probeArrs vsb2 ⋆ swpSchedRegion hb2 ⋆ F hp hb2 ⋆ R) mb2 := by
    unfold ProbeMem at hmb2; framecalc using hmb2
  sym =>
    fsteps_nogrp
    · ftactic => {
        clear hmb2'
        refine wp_while_state_pure (ts := [i64, i64])
          (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
          (μ := fun st => 19 - st.1.toNat) (Inv := fun _ => True) ?_ ?_
        · intro J_lp hJ_lp
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_lp (1#64, 10#64) trivial
        · intro J_lp st _ ih
          rw [Blocks.get_here]
          refine wp_join0 (fun m' => m' = mb2) ?_ ?_
          · intro _ m_b hmb
            rcases hmb.symm with rfl
            rw [Blocks.get_here]
            refine wp_join_state1 (t := i64) (fun v : BitVec 64 => v)
              (fun _ m' => m' = mb2) ?_ ?_
            · intro _ _ m' hm'
              rcases hm'.symm with rfl
              rw [Blocks.get_here]
              refine wp_join_group (ts := [])
                (fun _ mt => ∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
                  (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) ?_ ?_
              · rintro _ ⟨⟩ mt ⟨ht, et, vt, hst, hmt⟩
                rw [Blocks.get_here]
                have hfl_eq : vt.flags.length = ht.max_vars.toNat := hst.lens .flags (by decide)
                have hfl : ht.cur_vars.toNat ≤ vt.flags.length := by
                  rw [hfl_eq]; exact hst.bounds.dense.cur_vars_le
                have hm_fl := probeMem_extract_flags hmt
                sym =>
                  fsteps_nogrp
                  · ftactic => {
                      clear hm_fl
                      refine wp_while_state_pure (ts := [i64, i64])
                        (proj := fun st2 : BitVec 64 × BitVec 64 => (st2.1, st2.2, ()))
                        (μ := fun st2 => ht.cur_vars.toNat - st2.1.toNat) (Inv := fun _ => True)
                        ?_ ?_
                      · intro J_rc hJ_rc
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hJ_rc (0#64, 0#64) trivial
                      · intro J_rc st2 _ ih2
                        rw [Blocks.get_here]
                        have hm_lp := probeMem_extract_flags hmt
                        sym =>
                          fsteps_nogrp
                          · ftactic => {
                              have hlt : st2.1.toNat < ht.cur_vars.toNat := by assumption
                              have hlen_fl : st2.1.toNat < vt.flags.length :=
                                Nat.lt_of_lt_of_le hlt hfl
                              refine wp_join_state1 (t := i64) (fun v : BitVec 64 => v)
                                (fun _ m' => m' = mt) ?_ ?_
                              · intro _ active2' m' hm'
                                rcases hm'.symm with rfl
                                rw [Blocks.get_here]
                                clear hm_lp
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => {
                                      have hlt1 : (st2.1 + 1#64).toNat = st2.1.toNat + 1 := by
                                        have hb := hst.bounds.dense.cur_vars_le
                                        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                                        omega
                                      exact ih2 (st2.1 + 1#64, active2')
                                        (by change ht.cur_vars.toNat - (st2.1 + 1#64).toNat <
                                            ht.cur_vars.toNat - st2.1.toNat; omega) trivial
                                    }
                              · intro J_inc hJ_inc
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => { clear hm_lp; exact rfl }
                                  · ftactic => { clear hm_lp; exact rfl }
                            }
                          · ftactic => {
                              clear hm_lp
                              exact ⟨ht, et, vt, hst, hmt⟩
                            }
                          · ftactic => {
                              clear hm_lp
                              exact hNext ht et vt mt hst hmt
                            }
                    }
              · intro Js hJs
                have hmb'' : (Eq (hb2.At hp) ⋆ array64 (hp - 2304#64) extb2 ⋆
                    ArrSet hb2 probeArrs vsb2 ⋆ swpSchedRegion hb2 ⋆ F hp hb2 ⋆ R) mb2 := by
                  unfold ProbeMem at hmb2; framecalc using hmb2
                sym =>
                  fsteps_nogrp
                  · ftactic => {
                      clear hmb''
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply deps.extGet64
                      refine ⟨hb2, extb2, vsb2, R, hsb2.m6, hsb2.bounds, hsb2.lens, hmb2, ?_⟩
                      intro _ hg1 extg1 vsg1 mg1 hm6g1 hvg1 hcg1 hbg1 hlg1 hfug1 _ hcag1 hmg1
                      have hsg1 := probeSpState_of_core hm6g1 hvg1 hcg1 hbg1 hlg1 hfug1 hcag1 hsb2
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
                                      intro _ hw extw vsw mw hm6w hvw hcw hbw hlw hfuw _ hcaw hmw
                                      have hs_w1 := probeDnState_of_core hm6w hvw hcw hbw hlw hfuw
                                        hcaw hsd
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => {
                                            refine wp_probe_setWm deps.setWm (by decide) hm6w
                                              hbw hlw hmw rfl rfl rfl ?_
                                            intro hw2 extw2 vsw2 mw2 hm6w2 hvw2 hcw2 hbw2 hlw2 hfuw2
                                              _ hcaw2 hmw2
                                            have hsw := probeDnState_of_core hm6w2 hvw2 hcw2 hbw2
                                              hlw2 hfuw2 hcaw2 hs_w1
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
                                                                  deps.setWm (by decide) hQ hm6sp
                                                                  hcfgsp hbsp hlsp hflsp
                                                                  (h20sp (by assumption)) hm_fin
                                                                  rfl rfl rfl rfl rfl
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
                      clear hmb''
                      exact ⟨hb2, extb2, vsb2, hsb2, hmb2⟩
                    }
                  · ftactic => {
                      clear hmb''
                      exact ⟨hb2, extb2, vsb2, hsb2, hmb2⟩
                    }
            · intro J_fa hJ_fa
              have hmf'' : (Eq (hb2.At hp) ⋆ array64 (hp - 2304#64) extb2 ⋆
                  ArrSet hb2 probeArrs vsb2 ⋆ swpSchedRegion hb2 ⋆ F hp hb2 ⋆ R) mb2 := by
                unfold ProbeMem at hmb2; framecalc using hmb2
              sym =>
                fsteps_nogrp
                · ftactic => { clear hmf''; exact rfl }
                · ftactic => { clear hmf''; exact rfl }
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

public theorem wp_probe_loop (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    {F0 : CNF Nat} {hp dt : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J_t : Cont []} (hQ : ProbePost F F0 hp h0 R Q)
    (hs2 : ProbeSpState F0 hp h0 h2 ext2 vs2)
    (hm2 : (ProbeMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2)
    (hJt : ∀ (x : Tup Val []) (mt : Mem 64),
      (∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
        (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) → J_t x mt) :
    wp Γ Q X (probeLoopBranchExpr hp dt h0.probing J_t) m2 := by
  unfold probeLoopBranchExpr
  refine wp_join_group (ts := [i64])
    (fun _ mt => ∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
      (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ mt hmt
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact hmt
  · intro J_done hJ_done
    refine wp_while_state (ts := [i64])
      (α := BitVec 64 × FullHdr × List (BitVec 64) × ArrVals)
      (proj := fun st => (st.1, ()))
      (μ := fun st => 2 - st.1.toNat)
      (Inv := fun (round, h, ext, vs) m =>
        round.toNat ≤ 2 ∧ ProbeSpState F0 hp h0 h ext vs ∧ (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
      ?_ ?_
    · intro J_round hJ_round
      sym =>
        fsteps_nogrp
        · ftactic => exact hJ_round (0#64, h2, ext2, vs2) m2 ⟨by decide, hs2, hm2⟩
    · intro J_round ⟨round, h, ext, vs⟩ m' ⟨hr_le, hs, hm⟩ ih
      rw [Blocks.get_here]
      by_cases hround : round.toNat < 2
      · change wp Γ Q X
          (probeLoopRoundExpr hp dt h0.probing J_t J_done J_round round) m'
        refine probeLoop_count_wp Γ F round hs hm hround ?_
        intro active
        refine probeLoop_cong_wp Γ F hF deps round active hQ hs hm ?_
        intro hc0 extc vsc mc hsc hmc
        refine probeLoop_subst_wp Γ F hF deps round active hQ hsc hmc ?_
        intro hsb extsb vssb msb hssb hmsb
        refine probeLoop_bb_wp Γ F hF deps round active hQ hssb hmsb ?_
        intro hbb extbb vsbb mbb hsbb hmbb
        refine probeLoop_viv_wp Γ F hF deps round active hQ hsbb hmbb ?_
        intro hvv extvv vsvv mvv hsvv hmvv
        refine probeLoop_sweep_wp Γ F hF deps round active hQ hsvv hmvv ?_
        intro hsw extsw vssw msw hssw hmsw
        refine probeLoop_subst2_wp Γ F hF deps round active hQ hssw hmsw ?_
        intro hs2 exts2 vss2 ms2 hss2 hms2
        refine probeLoop_tr_wp Γ F hF deps round active hQ hss2 hms2 ?_
        intro htr exttr vstr mtr hstr hmtr
        refine probeLoop_bb2_wp Γ F hF deps round active hQ hstr hmtr ?_
        intro hb2 extb2 vsb2 mb2 hsb2 hmb2
        refine probeLoop_factor_wp Γ F hF deps round active hQ hsb2 hmb2
          (fun mt hmt => hJ_done (round, ()) mt hmt)
          (fun ht et vt mt hst hmt => by
            have hr1 : (round + 1#64).toNat = round.toNat + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            exact ih (round + 1#64, ht, et, vt) mt
              (by change 2 - (round + 1#64).toNat < 2 - round.toNat; omega)
              ⟨by omega, hst, hmt⟩)
      · sym =>
          fsteps_nogrp
          · ftactic => exact ⟨h, ext, vs, hs, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Probe
