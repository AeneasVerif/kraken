/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_subsume_during_elimination
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.SubsumeLoops
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Proof of `kissat_forward_subsume_during_elimination`
(`Proofs.Forward.kissat_forward_subsume_during_elimination`)

Proves `kissat_forward_subsume_during_elimination_wp_framed` (parameterized by an arbitrary
`F : FwdExtraFrame` with `FwdFrameOk F`) and the canonical `ArrSet` contract
`kissat_forward_subsume_during_elimination_wp` with `0` `public section`, `framecalc.check true`,
and `framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Framed FrameCalc WP soundness proof for `kissat_forward_subsume_during_elimination`. -/
private theorem kissat_forward_subsume_during_elimination_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hRec : Γ.Has "kissat_forward_reconnect_irredundant" (forwardReconnectIrredundantSpecWith F))
    (hDedup : Γ.Has "kissat_remove_duplicated_binaries" (removeDuplicatedBinariesSpecWith F))
    (hFlushU : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hCol : Γ.Has "kissat_forward_collect_and_sort" (forwardCollectAndSortSpecWith F))
    (hFlushL : Γ.Has "kissat_forward_flush_large" (forwardFlushLargeSpecWith F))
    (hChk : Γ.Has "kissat_forward_check_clause" (forwardCheckClauseSpecWith F))
    (hConn : Γ.Has "kissat_forward_connect_subsumer" (forwardConnectSubsumerSpecWith F))
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F)) :
    Spec.Le (forwardSubsumeDuringEliminationSpecWith F)
      (Func.wp Γ kissat_forward_subsume_during_elimination_body) := by
  intro ⟨hp, budget, ()⟩ m Q X
  rintro ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, hnd0, hl0, hdm0, hm0, hQ⟩
  have hs0 : SubsumeInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ForwardDenseFrame.refl hl0, hb0, hcap0, hlen0, hw0, hlm0, hnd0, rfl, rfl, hm0⟩
  unfold Func.wp kissat_forward_subsume_during_elimination_body
  dsimp only [vals, Arg.val]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine sub_call_reconnect hRec hs0 hdm0 ?_
        intro h1 vs1 m1 hs1 _
        sym =>
          fsteps_nogrp
          ftactic => exact sub_finish hQ hs1 1#64 (Or.inl rfl) (fun h => by cases h)
    · ftactic =>
        refine sub_call_dedup hDedup hs0 hdm0 ?_
        intro ok1 h1 vs1 m1 hs1 huns1
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine sub_call_flush_units hFlushU hs1 hdm0 ?_
              intro ok2 h2 vs2 m2 hs2 huns2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hm2 := hs2.mem
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hm2
                        refine sub_call_collect hCol hs2 ?_
                        intro ncand h3 vs3 m3 hs3 hncand_le hncand_refs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hm3 := hs3.mem
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  clear hm3
                                  refine sub_clear_flags_inv hs3 ?_
                                  intro _ m4 hs4
                                  refine sub_call_reconnect hRec hs4 hdm0 ?_
                                  intro h5 vs5 m5 hs5 _
                                  refine wp_join_state1 (t := i64) (α := BitVec 64) id
                                    (fun r m' => m' = m5 ∧ (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) ∧
                                      (r = 20#64 → F0.Unsat)) ?_ ?_
                                  · rintro _ r m' ⟨rfl, hr, huns⟩
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact sub_finish hQ hs5 r hr huns
                                  · intro _ _
                                    have hm5 := hs5.mem
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨rfl, Or.inr (Or.inr rfl),
                                            fun _ => hs5.unsat_of_inc (by assumption)⟩
                                      · ftactic =>
                                          exact ⟨rfl, Or.inr (Or.inl rfl), fun h => by cases h⟩
                          · ftactic =>
                              refine sub_call_flush_large hFlushL hs3 hdm0 ?_
                              intro h4 vs40 m40 hs40 hrr40
                              have hnlits4 : (h4.cur_vars <<< 1#64).toNat = 2 * h4.cur_vars.toNat :=
                                Common.bv64_shl1_bv_lt63_toNat (by
                                  have h1 := hs40.bounds.max_vars_lt
                                  have h2 := hs40.bounds.cur_vars_le
                                  unfold dimacsBound at h1; omega)
                              have hm40 := hs40.mem
                              sym => fsteps_nogrp; ftactic =>
                                clear hm40
                                refine sub_init_occ_inv hs40 hnlits4 ?_
                                intro occ4 m4 hs4
                                let vs4 := { vs40 with work_stk2 := occ4 }
                                have hrr4 : vs4.red_refs = vs3.red_refs := hrr40
                                have hm4 := hs4.mem
                                sym => fsteps_nogrp; ftactic =>
                                  rename_i m4' hm4'
                                  have hs4' := sub_set_ant_sz hF 0#64 hs4 (sub_sep_lr.mp hm4')
                                  clear hm4 hm4'
                                  have hrefs4 : ∀ i < ncand.toNat,
                                      (vs4.red_refs[i]?.getD 0#32).toNat ∈
                                        arenaClauseRefs vs4.arena h4.arena_len.toNat := by
                                    intro i hi
                                    rw [hrr4, hs4.refs, ← hs3.refs]; exact hncand_refs i hi
                                  have hnc4 : ncand.toNat ≤ h4.red_cap.toNat / 2 := by
                                    have hrc : h4.red_cap = h3.red_cap :=
                                      (congrArg FullHdrCfg.red_cap hs4.frame.hdr.cfg).trans
                                        (congrArg FullHdrCfg.red_cap hs3.frame.hdr.cfg).symm
                                    rw [hrc]; exact hncand_le
                                  let LoopInv : (BitVec 64 × BitVec 64 × FullHdr × ArrVals) →
                                      Mem 64 → Prop := fun (iv, _steps, hL, vsL) mL =>
                                    iv.toNat ≤ ncand.toNat ∧
                                    hL.red_refs = h4.red_refs ∧ hL.arena = h4.arena ∧
                                    vsL.red_refs = vs4.red_refs ∧
                                    SubsumeInv F F0 F_cur hp h0 vs0 R hL vsL mL
                                  refine wp_while_state (ts := [i64, i64])
                                    (α := BitVec 64 × BitVec 64 × FullHdr × ArrVals)
                                    (fun s => (s.1, s.2.1, ()))
                                    (fun s => ncand.toNat - s.1.toNat) LoopInv ?_ ?_
                                  · intro _ hJ
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hJ (0#64, 0#64, h4.set_ant_sz 0#64, vs4) m4'
                                          ⟨Nat.zero_le _, rfl, rfl, rfl, hs4'⟩
                                  · rintro _ ⟨iv, remv, hL, vsL⟩ mL
                                      ⟨hiv_le, hrr_ptr, har_ptr, hrrL, hsL⟩ hJ
                                    rw [Blocks.get_here]; dsimp only
                                    let ExitInv : (FullHdr × ArrVals) → Mem 64 → Prop :=
                                      fun (hE, vsE) mE =>
                                        hE.red_refs = h4.red_refs ∧ hE.arena = h4.arena ∧
                                        vsE.red_refs = vs4.red_refs ∧
                                        SubsumeInv F F0 F_cur hp h0 vs0 R hE vsE mE
                                    refine wp_join_state0 (α := FullHdr × ArrVals) ExitInv ?_ ?_
                                    · rintro _ ⟨hE, vsE⟩ mE ⟨hrrE, harE, hrrEv, hsE⟩
                                      rw [Blocks.get_here]
                                      have hmE := hsE.mem
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i mE' hmE'
                                          let hE' := hE.set_ant_sz 0#64
                                          have hsE' : SubsumeInv F F0 F_cur hp h0 vs0 R hE' vsE
                                              mE' := sub_set_ant_sz hF 0#64 hsE (sub_sep_lr.mp hmE')
                                          clear hmE hmE'
                                          let PostInv : (Bool × FullHdr × ArrVals) → Mem 64 →
                                              Prop := fun (_r, hP, vsP) mP =>
                                            SubsumeInv F F0 F_cur hp h0 vs0 R hP vsP mP
                                          refine wp_join_state1 (t := .bool)
                                            (α := Bool × FullHdr × ArrVals) (fun s => s.1)
                                            PostInv ?_ ?_
                                          · rintro _ ⟨reactF, hP, vsP⟩ mP hsP
                                            rw [Blocks.get_here]; dsimp only
                                            exact sub_epilogue_wp hF hRec hFlushU hdm0 hsP hQ
                                          · intro JPost hPost
                                            have hmE2 := hsE'.mem
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  clear hmE2
                                                  refine sub_clear_flags_inv hsE' ?_
                                                  intro flR0 mR0 hsR0
                                                  let vsR0 := { vsE with flags := flR0 }
                                                  refine wp_join_state1 (t := .bool) (α := Bool)
                                                    id (fun _ m' => m' = mR0) ?_ ?_
                                                  · intro _ react0 m' hm'
                                                    cases hm'; rw [Blocks.get_here]; dsimp only
                                                    have hmR0_c := hsR0.mem
                                                    rw [ArrSet.carve (h := hE')
                                                      (as := forwardSubArrs) (vs := vsR0)
                                                      subFlRrArArrs subFlRrArArrs_sub
                                                      forwardSubArrs_nodup
                                                      subFlRrArArrs_nodup] at hmR0_c
                                                    simp only [subFlRrArArrs, ArrSet.cons,
                                                      ArrSet.nil, arrset_simp] at hmR0_c
                                                    have hmR0_3 := sub_sep_arr3.mp hmR0_c
                                                    have hrrE' : hE'.red_refs = h4.red_refs := hrrE
                                                    have harE' : hE'.arena = h4.arena := harE
                                                    rw [hrrE', harE'] at hmR0_3
                                                    have hfl0_len : flR0.length =
                                                        hE'.max_vars.toNat :=
                                                      hsR0.lens .flags (by decide)
                                                    have hrr0_len : vsR0.red_refs.length =
                                                        hE'.red_cap.toNat :=
                                                      hsR0.lens .red_refs (by decide)
                                                    have har0_len : vsR0.arena.length =
                                                        hE'.arena_cap.toNat :=
                                                      hsR0.lens .arena (by decide)
                                                    have hrc_eq : hE'.red_cap = h4.red_cap :=
                                                      (congrArg FullHdrCfg.red_cap
                                                        hsR0.frame.hdr.cfg).trans
                                                        (congrArg FullHdrCfg.red_cap
                                                          hs4.frame.hdr.cfg).symm
                                                    have hnc_lt : ncand.toNat < 2 ^ 62 := by
                                                      have h1 := hs4.cap.red_cap_lt
                                                      unfold dimacsBound at h1; omega
                                                    refine sub_react_rr_wp
                                                      (cont := fun r =>
                                                        subReactArenaAst hp hE'.flags h4.arena
                                                          hE'.cur_vars r fun r' =>
                                                          Expr.jump (ts := [.bool]) JPost
                                                            (Arg.var r', PUnit.unit))
                                                      (by rw [hfl0_len]
                                                          exact hsR0.bounds.cur_vars_le)
                                                      hiv_le (by rw [hrr0_len, hrc_eq]; omega)
                                                      hnc_lt
                                                      (by rw [har0_len]
                                                          exact hsR0.bounds.arena_len_le)
                                                      (fun i hi => by
                                                        have hr := hrefs4 i hi
                                                        rw [← hrrEv, hs4.refs, ← hsR0.refs] at hr
                                                        have hwf := hsR0.wit.arena.refs_wf _ hr
                                                        exact ⟨hwf.1,
                                                          Nat.le_trans hwf.2.2.1 hwf.2.2.2.1⟩)
                                                      (sub_sep_rr3.mp hmR0_3) ?_
                                                    intro react1 fl1 m1 hlen1 hm1
                                                    have hm1' := sub_sep_rr3.mpr hm1
                                                    rw [← hrrE', ← harE'] at hm1'
                                                    have hsR1 := sub_set_flags_from_fl_rr_ar hsR0
                                                      (hlen1.trans hfl0_len) hm1'
                                                    rw [← harE']
                                                    refine sub_react_arena_wp hNext hsR1 ?_
                                                    intro react2 vs2 m2 hs2
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        exact hPost (react2, hE', vs2) m2 hs2
                                                  · intro _ _
                                                    have hmR0 := hsR0.mem
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => exact rfl
                                                      · ftactic => exact rfl
                                              · ftactic => exact hPost (true, hE', vsE) mE' hsE'
                                              · ftactic => exact hPost (true, hE', vsE) mE' hsE'
                                    · intro _ hExit
                                      have hmL := hsL.mem
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hiv_lt : iv.toNat < ncand.toNat := by assumption
                                            have hrr_len : vsL.red_refs.length =
                                                hL.red_cap.toNat := hsL.lens .red_refs (by decide)
                                            have hrc_eq : hL.red_cap = h4.red_cap :=
                                              (congrArg FullHdrCfg.red_cap hsL.frame.hdr.cfg).trans
                                                (congrArg FullHdrCfg.red_cap
                                                  hs4.frame.hdr.cfg).symm
                                            have hiv_rr : iv.toNat < vsL.red_refs.length := by
                                              rw [hrr_len, hrc_eq]; omega
                                            have hmL_c := hsL.mem
                                            rw [ArrSet.carve (h := hL) (as := forwardSubArrs)
                                              (vs := vsL) subRrArArrs subRrArArrs_sub
                                              forwardSubArrs_nodup subRrArArrs_nodup] at hmL_c
                                            simp only [subRrArArrs, ArrSet.cons, ArrSet.nil,
                                              arrset_simp] at hmL_c
                                            have hmL_rr := sub_sep_arr2.mp hmL_c
                                            rw [hrr_ptr] at hmL_rr
                                            clear hmL hmL_c
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rename_i mL1 hmL1
                                                rw [← hrr_ptr] at hmL1
                                                have hmL1' : (Eq ((hL.set_ant_sz 0#64).At hp) ⋆
                                                    ArrSet hL forwardSubArrs vsL ⋆ F hp hL ⋆ R)
                                                    mL1 := by
                                                  rw [ArrSet.carve (h := hL) (as := forwardSubArrs)
                                                    (vs := vsL) subRrArArrs subRrArArrs_sub
                                                    forwardSubArrs_nodup subRrArArrs_nodup]
                                                  simp only [subRrArArrs, ArrSet.cons, ArrSet.nil,
                                                    arrset_simp]
                                                  exact sub_sep_arr2.mpr (sub_sep_lr5.mp hmL1)
                                                have hsL1 := sub_set_ant_sz hF 0#64 hsL hmL1'
                                                clear hmL1 hmL1' hmL_rr
                                                have hcr_ref : (vsL.red_refs[iv.toNat]).toNat ∈
                                                    arenaClauseRefs vsL.arena hL.arena_len.toNat :=
                                                  by
                                                    have h1 := hrefs4 iv.toNat hiv_lt
                                                    rw [← hrrL, List.getElem?_eq_getElem hiv_rr,
                                                      Option.getD_some] at h1
                                                    rwa [hsL.refs, ← hs4.refs]
                                                refine sub_call_check_clause hChk hsL1 hdm0
                                                  hcr_ref ?_
                                                intro okc hL2 vsL2 mL2 hsL2 hrrL2 hunsC
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hcfg4 : hL2.CfgEq h4 :=
                                                        hsL2.frame.hdr.cfg.symm.trans
                                                          hs4.frame.hdr.cfg
                                                      refine sub_sync_prop_occ_inv hsL2
                                                        (congrArg FullHdrCfg.trail hcfg4)
                                                        (congrArg FullHdrCfg.work_stk2 hcfg4)
                                                        (congrArg FullHdrCfg.watch_vec hcfg4)
                                                        (by change (h4.cur_vars <<< 1#64).toNat = _
                                                            rw [hnlits4, hsL2.frame.hdr.cur_vars,
                                                              ← hs4.frame.hdr.cur_vars]) ?_
                                                      intro vsL3 mL3 hrrL3 hsL3
                                                      have hmL3 := hsL3.mem
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          clear hmL3
                                                          refine wp_join_state1 (t := i64)
                                                            (α := BitVec 64) id
                                                            (fun _ mR => mR = mL3) ?_ ?_
                                                          · intro _ rem' mR hmR
                                                            rw [Blocks.get_here]; dsimp only
                                                            cases hmR
                                                            let ConnInv : (FullHdr × ArrVals) →
                                                                Mem 64 → Prop := fun (hC, vsC) mC =>
                                                              vsC.red_refs = vsL3.red_refs ∧
                                                              SubsumeInv F F0 F_cur hp h0 vs0 R
                                                                hC vsC mC
                                                            refine wp_join_state0
                                                              (α := FullHdr × ArrVals) ConnInv ?_ ?_
                                                            · rintro _ ⟨hC, vsC⟩ mC ⟨hrrC, hsC⟩
                                                              rw [Blocks.get_here]
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  have hiv1 : (iv + 1).toNat =
                                                                      iv.toNat + 1 := by
                                                                    have hrc2 := hs4.cap.red_cap_lt
                                                                    unfold dimacsBound at hrc2
                                                                    rw [BitVec.toNat_add]
                                                                    simp; omega
                                                                  have hrr_ptrC :
                                                                      hC.red_refs = h4.red_refs :=
                                                                    (congrArg FullHdrCfg.red_refs
                                                                      hsC.frame.hdr.cfg).trans
                                                                      (congrArg FullHdrCfg.red_refs
                                                                        hs4.frame.hdr.cfg).symm
                                                                  have har_ptrC :
                                                                      hC.arena = h4.arena :=
                                                                    (congrArg FullHdrCfg.arena
                                                                      hsC.frame.hdr.cfg).trans
                                                                      (congrArg FullHdrCfg.arena
                                                                        hs4.frame.hdr.cfg).symm
                                                                  exact hJ (iv + 1, rem', hC, vsC)
                                                                    mC
                                                                    (by dsimp only
                                                                        rw [hiv1]; omega)
                                                                    ⟨by rw [hiv1]; omega, hrr_ptrC,
                                                                     har_ptrC,
                                                                     hrrC.trans (hrrL3.trans
                                                                       (hrrL2.trans hrrL)),
                                                                     hsC⟩
                                                            · intro _ hConnJ
                                                              have hcr_ref2 :
                                                                  (vsL.red_refs[iv.toNat]).toNat ∈
                                                                    arenaClauseRefs vsL3.arena
                                                                      hL2.arena_len.toNat := by
                                                                rwa [hsL3.refs, ← hsL.refs]
                                                              have hcr_lt2 :
                                                                  (vsL.red_refs[iv.toNat]).toNat <
                                                                    vsL3.arena.length := by
                                                                have hwf :=
                                                                  hsL3.wit.arena.refs_wf _ hcr_ref2
                                                                have hal : vsL3.arena.length =
                                                                    hL2.arena_cap.toNat :=
                                                                  hsL3.lens .arena (by decide)
                                                                have hale :=
                                                                  hsL3.bounds.arena_len_le
                                                                omega
                                                              have har_ptr2 :
                                                                  hL2.arena = h4.arena :=
                                                                (congrArg FullHdrCfg.arena
                                                                  hsL3.frame.hdr.cfg).trans
                                                                  (congrArg FullHdrCfg.arena
                                                                    hs4.frame.hdr.cfg).symm
                                                              have hmL3_c := hsL3.mem
                                                              rw [ArrSet.carve (h := hL2)
                                                                (as := forwardSubArrs) (vs := vsL3)
                                                                subArenaArrs subArenaArrs_sub
                                                                forwardSubArrs_nodup
                                                                subArenaArrs_nodup] at hmL3_c
                                                              simp only [subArenaArrs, ArrSet.cons,
                                                                ArrSet.nil, arrset_simp] at hmL3_c
                                                              have hmL3_a := sub_sep_arr1.mp hmL3_c
                                                              rw [har_ptr2] at hmL3_a
                                                              clear hmL3_c
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    clear hmL3_a
                                                                    refine sub_call_connect hConn
                                                                      hsL3 hdm0 hcr_ref2 ?_
                                                                    intro hC vsC mC hsC hrrC
                                                                    exact hConnJ (hC, vsC) mC
                                                                      ⟨hrrC, hsC⟩
                                                                · ftactic =>
                                                                    exact hConnJ (hL2, vsL3) mL3
                                                                      ⟨rfl, hsL3⟩
                                                                · ftactic =>
                                                                    exact hConnJ (hL2, vsL3) mL3
                                                                      ⟨rfl, hsL3⟩
                                                                · ftactic =>
                                                                    exact hConnJ (hL2, vsL3) mL3
                                                                      ⟨rfl, hsL3⟩
                                                          · intro _ _
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic => exact rfl
                                                              · ftactic => exact rfl
                                                  · ftactic =>
                                                      have hf : okc = false := by
                                                        cases okc with
                                                        | false => rfl
                                                        | true => contradiction
                                                      have hmL2 := hsL2.mem
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          rename_i mL2' hmL2'
                                                          have hsL2' := sub_set_ant_sz hF 0#64 hsL2
                                                            (sub_sep_lr.mp hmL2')
                                                          exact sub_finish hQ hsL2' 20#64
                                                            (Or.inr (Or.inr rfl))
                                                            (fun _ => hunsC hf)
                                        · ftactic =>
                                            exact hExit (hL, vsL) mL ⟨hrr_ptr, har_ptr, hrrL, hsL⟩
                                        · ftactic =>
                                            exact hExit (hL, vsL) mL ⟨hrr_ptr, har_ptr, hrrL, hsL⟩
                                        · ftactic =>
                                            exact hExit (hL, vsL) mL ⟨hrr_ptr, har_ptr, hrrL, hsL⟩
                                        · ftactic =>
                                            exact hExit (hL, vsL) mL ⟨hrr_ptr, har_ptr, hrrL, hsL⟩
                · ftactic =>
                    have hf : ok2 = false := by
                      cases ok2 with | false => rfl | true => contradiction
                    exact sub_finish hQ hs2 20#64 (Or.inr (Or.inr rfl)) (fun _ => huns2 hf)
          · ftactic =>
              have hf : ok1 = false := by
                cases ok1 with | false => rfl | true => contradiction
              exact sub_finish hQ hs1 20#64 (Or.inr (Or.inr rfl)) (fun _ => huns1 hf)

/-- Canonical `ArrSet` WP soundness proof for `kissat_forward_subsume_during_elimination`. -/
public theorem kissat_forward_subsume_during_elimination_wp (Γ : Env)
    (hRec : Γ.Has "kissat_forward_reconnect_irredundant" forwardReconnectIrredundantSpec)
    (hDedup : Γ.Has "kissat_remove_duplicated_binaries" removeDuplicatedBinariesSpec)
    (hFlushU : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec)
    (hCol : Γ.Has "kissat_forward_collect_and_sort" forwardCollectAndSortSpec)
    (hFlushL : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec)
    (hChk : Γ.Has "kissat_forward_check_clause" forwardCheckClauseSpec)
    (hConn : Γ.Has "kissat_forward_connect_subsumer" forwardConnectSubsumerSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    Spec.Le forwardSubsumeDuringEliminationSpec
      (Func.wp Γ kissat_forward_subsume_during_elimination_body) := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, hnd0, hl0, hdm0, hm0, hQ⟩
  exact kissat_forward_subsume_during_elimination_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardReconnectIrredundantSpecWith_emp_of_spec hRec)
    (removeDuplicatedBinariesSpecWith_emp_of_spec hDedup)
    (denseFlushUnitsSpecWithFwd_emp_of_spec hFlushU)
    (forwardCollectAndSortSpecWith_emp_of_spec hCol)
    (forwardFlushLargeSpecWith_emp_of_spec hFlushL)
    (forwardCheckClauseSpecWith_emp_of_spec hChk)
    (forwardConnectSubsumerSpecWith_emp_of_spec hConn)
    (arenaNextSpecWith_emp_of_spec hNext)
    (hp, budget, ()) m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, hnd0, hl0, hdm0,
      by simpa only [fwdEmpFrame, sep_emp] using hm0,
      fun r h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' hr huns hgu23' hm' =>
        hQ r h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' hr huns hgu23'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
