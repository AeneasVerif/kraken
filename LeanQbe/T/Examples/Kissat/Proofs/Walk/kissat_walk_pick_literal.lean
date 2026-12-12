/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_pick_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickTailHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_pick_literal`
(`Proofs.Walk.kissat_walk_pick_literal`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private def PMBox (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wk1 : List (BitVec 32)) (wk2_64 : List (BitVec 64)) (scr : List (BitVec 32))
    (m : Mem 64) : Prop :=
  PickMem h hp vs R wk1 wk2_64 scr m

private def PMLoopRest (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.scratch_buf scr ⋆ R

private theorem pmBox_to_loop {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hm : PMBox h hp vs R wk1 wk2_64 scr m) :
    (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      PMLoopRest h hp vs R scr) m := by
  unfold PMBox PickMem at hm; unfold PMLoopRest; exact by framecalc using hm

private theorem pmBox_of_loop {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64}
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      PMLoopRest h hp vs R scr) m) :
    PMBox h hp vs R wk1 wk2_64 scr m := by
  unfold PMBox PickMem; unfold PMLoopRest at hm; exact by framecalc using hm

public theorem kissat_walk_pick_literal_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec) :
    ∀ a m Q X, walkPickLiteralSpec a m Q X → Func.wp Γ kissat_walk_pick_literal_body a m Q X := by
  rintro ⟨hp, cl_id, ncl, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hexps, hm, hQ⟩
  have hmx := hbd.dense.max_vars_lt; unfold dimacsBound at hmx
  have hac := hbd.dense.arena_cap_lt; unfold dimacsBound at hac
  have hsc := hbd.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hbd.dense.cur_vars_le
  have hal_le := hbd.dense.arena_len_le
  have hal_lt : h.arena_len.toNat < 2 ^ 29 := by omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hwk2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  simp only [walkPickArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  have hret0 : Q (4294967295#64, ()) m := by
    refine hQ vs.work_stk1 vs.work_stk2 vs.scratch_buf 4294967295#64 m rfl rfl rfl hexps ?_
    simpa only [walkPickArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] using hm
  have h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  let wk2_0 := packU32ToU64 vs.work_stk2
  have hwk2_0_len : wk2_0.length = h.max_vars.toNat := by
    dsimp only [wk2_0]; rw [packU32ToU64_length, hwk2_len]; omega
  have hwk2_pk := array_i32_eq_array64_pack h.work_stk2 vs.work_stk2
    (by rw [hwk2_len]; omega)
  have hm0 : PickMem h hp vs R vs.work_stk1 wk2_0 vs.scratch_buf m := by
    unfold PickMem; rw [← hwk2_pk]; exact by framecalc using hm
  clear hm
  have hm_box : Unit → PickMem h hp vs R vs.work_stk1 wk2_0 vs.scratch_buf m := fun () => hm0
  obtain ⟨P_hdr, hm_hdr⟩ : ∃ P : Mem 64 → Prop, (Eq (h.At hp) ⋆ P) m :=
    ⟨array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array64 h.work_stk2 wk2_0 ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R,
      by unfold PickMem at hm0; exact by framecalc using hm0⟩
  clear hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
        have hcv_pos : 0 < h.cur_vars.toNat := by
          have hne : h.cur_vars ≠ 0 := by assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hncl_pos : 0 < ncl.toNat := by
          have hne : ncl ≠ 0 := by assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hcl_lt : cl_id.toNat < ncl.toNat := by
          have hc := cl_id.isLt
          have h64 : (cl_id.setWidth 64).toNat = cl_id.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          omega
        have hncl_le : ncl.toNat ≤ h.scratch_cap.toNat := by omega
        have h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat := by
          have h5 : (5#64 * ncl).toNat = 5 * ncl.toNat := by bv_omega
          have h2200 : (2200#64 + 5#64 * ncl).toNat = 2200 + 5 * ncl.toNat := by bv_omega
          omega
        have hcap2200 : 2200 ≤ vs.scratch_buf.length := by omega
        let tbl0 := packU32ToU64 (vs.scratch_buf.take 2200)
        have htbl0_len : tbl0.length = 1100 := by
          dsimp only [tbl0]; rw [packU32ToU64_length, List.length_take_of_le hcap2200]
        have h1080 : (1080#64 : BitVec 64).toNat < tbl0.length := by
          simp only [BitVec.toNat_ofNat]; omega
        have h1081 : (1081#64 : BitVec 64).toNat < tbl0.length := by
          simp only [BitVec.toNat_ofNat]; omega
        have htbl1080 : (tbl0[1080]?.getD 0#64).toNat ≤ 1080 :=
          walkTblExpsOk_to_tbl1080 hexps hcap2200
        clear hm_hdr P_hdr
        have hm_t0 := pick_scr_pack hcap2200 (hm_box ())
        unfold PickTblMem at hm_t0
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hm_t0
              have hm0 := hm_box ()
              have hexps_eq : tbl0[1080].toNat ≤ 1080 := by
                have h1080g := List.getElem?_eq_getElem (by omega : 1080 < tbl0.length)
                rw [h1080g, Option.getD_some] at htbl1080
                exact htbl1080
              have hdrop_len : (vs.scratch_buf.drop 2200).length = vs.scratch_buf.length - 2200 :=
                List.length_drop
              have hdrop_0 : 2 * cl_id.toNat < (vs.scratch_buf.drop 2200).length := by omega
              have hdrop_1 : 2 * cl_id.toNat + 1 < (vs.scratch_buf.drop 2200).length := by omega
              refine pick_ok_grp_wp
                (lit := (vs.scratch_buf.drop 2200)[2 * cl_id.toNat] &&& 2147483647#32)
                (two_v := h.cur_vars <<< (1 : Nat)) hcv_le hvals_len h2cv hm0
                fun ⟨ok0, ⟨⟩⟩ hok0 => ?_
              refine pick_ok_grp_wp
                (lit := (vs.scratch_buf.drop 2200)[2 * cl_id.toNat + 1])
                (two_v := h.cur_vars <<< (1 : Nat)) hcv_le hvals_len h2cv hm0
                fun ⟨ok1, ⟨⟩⟩ hok1 => ?_
              refine wp_join0 (fun m1 => m1 = m ∧ (ok0 = true ∨ ok1 = true)) ?_ ?_
              · intro _ m1 ⟨hm1, hdisj⟩
                rw [hm1, Blocks.get_here]
                refine wp_join0 (fun m2 => m2 = m ∧ ok1 = true) ?_ ?_
                · intro _ m2 ⟨hm2, hok1t⟩
                  rw [hm2, Blocks.get_here]
                  refine wp_join0 (fun m3 => m3 = m ∧ ok0 = true ∧ ok1 = true) ?_ ?_
                  · intro _ m3 ⟨hm3, hok0t, hok1t'⟩
                    rw [hm3, Blocks.get_here]
                    have hl0 : (((vs.scratch_buf.drop 2200)[2 * cl_id.toNat] &&&
                        2147483647#32)).toNat < 2 * h.cur_vars.toNat := hok0 hok0t
                    have hl1 : ((vs.scratch_buf.drop 2200)[2 * cl_id.toNat + 1]).toNat <
                        2 * h.cur_vars.toNat := hok1 hok1t'
                    exact pick_bin_both_wp hAdd hMul hFrom hBreak hmx hsc hcv_le rfl hwk2_len
                      hwk2_0_len htmk_len htrc_len hscr_len rfl hcap2200 hexps hexps_eq
                      hl0 hl1 hm0 hQ
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, by assumption, hok1t⟩
                      · ftactic =>
                          refine pick_one_lit_wp hBreak hmx hsc hcv_le rfl hwk2_len
                            hwk2_0_len htmk_len htrc_len hscr_len rfl hcap2200 hexps
                            (hok1 hok1t) hm0 hQ
                · intro _ _
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, by assumption⟩
                    · ftactic =>
                        refine pick_one_lit_wp hBreak hmx hsc hcv_le rfl hwk2_len
                          hwk2_0_len htmk_len htrc_len hscr_len rfl hcap2200 hexps
                          (hok0 (by assumption)) hm0 hQ
                    · ftactic =>
                        rcases hdisj with h0t | h1t
                        · cases ok0 <;> simp_all
                        · exact ⟨rfl, h1t⟩
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, Or.inl (by assumption)⟩
                  · ftactic => exact ⟨rfl, Or.inr (by assumption)⟩
                  · ftactic => exact hret0
          · ftactic => exact hret0
          · ftactic => exact hret0
          · ftactic => exact hret0
          · ftactic =>
              clear hm_t0
              have hm0 := hm_box ()
              have hexps_eq : tbl0[1080].toNat ≤ 1080 := by
                have h1080g := List.getElem?_eq_getElem (by omega : 1080 < tbl0.length)
                rw [h1080g, Option.getD_some] at htbl1080
                exact htbl1080
              have hdrop_len : (vs.scratch_buf.drop 2200).length = vs.scratch_buf.length - 2200 :=
                List.length_drop
              have hdrop_0 : 2 * cl_id.toNat < (vs.scratch_buf.drop 2200).length := by
                rw [hdrop_len]; omega
              let w0 := (vs.scratch_buf.drop 2200)[2 * cl_id.toNat]
              let csz := vs.arena[w0.toNat + 2]'(by dsimp only [w0]; omega)
              have hcsz_ge : 3 ≤ csz.toNat := by dsimp only [csz, w0]; assumption
              have hw0_ar : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat := by
                dsimp only [csz, w0]; assumption
              refine wp_loop_inv
                (Inv := fun (sum, stored, cnt, psteps, tail_i, last_lit, j, ()) mL =>
                  ∃ wk1 wk2_64 scr,
                    wk1.length = vs.work_stk1.length ∧ wk2_64.length = h.max_vars.toNat ∧
                    scr.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr ∧
                    stored.toNat ≤ h.max_vars.toNat ∧ tail_i.toNat ≤ csz.toNat ∧
                    j.toNat ≤ csz.toNat ∧ cnt.toNat ≤ j.toNat ∧
                    (last_lit ≠ 4294967295#32 → last_lit.toNat < 2 * h.cur_vars.toNat) ∧
                    (tail_i.toNat < csz.toNat → last_lit.toNat < 2 * h.cur_vars.toNat) ∧
                    PMBox h hp vs R wk1 wk2_64 scr mL)
                (μ := fun (_, _, _, _, _, _, j, ()) _ => csz.toNat - j.toNat) ?_ ?_
              · intro _ _
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨vs.work_stk1, wk2_0, vs.scratch_buf, rfl, hwk2_0_len, rfl, hexps,
                      Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, Nat.le_refl _,
                      fun hne => absurd rfl hne, fun hlt => absurd hlt (Nat.lt_irrefl _), hm0⟩
              · intro _ ⟨sum, stored, cnt, psteps, tail_i, last_lit, j, ⟨⟩⟩ mL
                  ⟨wk1, wk2_64, scr, hwk1L, hwk2L, hscrL, hexpsL, hstored, htail, hj_le, hcnt_le,
                    hlast, htail_lit, hmL⟩ ihL
                clear hm0
                rw [Blocks.get_here]
                have hmL_box : Unit → PMBox h hp vs R wk1 wk2_64 scr mL := fun () => hmL
                clear hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hmL := hmL_box ()
                      have hj_lt : j.toNat < csz.toNat := by assumption
                      have hj1_lt : j.toNat + 1 < 2 ^ 32 := by
                        have := csz.isLt; omega
                      have hj1_eq : (j + 1).toNat = j.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt hj1_lt]
                      have har_get : j.toNat + w0.toNat + 3 < vs.arena.length := by
                        dsimp only [w0]; omega
                      have har_idx : (((w0.setWidth 64 + 3#64 + j.setWidth 64) * 4#64).toNat / 4) <
                          vs.arena.length := by
                        have hw0w := w0.isLt; have hjw := j.isLt
                        have hw64 : (w0.setWidth 64).toNat = w0.toNat := by
                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                        have hj64 : (j.setWidth 64).toNat = j.toNat := by
                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                        have ha1 : (w0.setWidth 64 + 3#64 + j.setWidth 64).toNat =
                            w0.toNat + 3 + j.toNat := by
                          rw [BitVec.toNat_add, BitVec.toNat_add, hw64, hj64]
                          simp only [BitVec.toNat_ofNat]
                          repeat rw [Nat.mod_eq_of_lt (by omega)]
                        rw [BitVec.toNat_mul, ha1]; simp only [BitVec.toNat_ofNat]
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                      have hmL_lp := pmBox_to_loop hmL
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hmL_lp
                          refine wp_join_group (ts := [i64, i64, i64, i64, i32, i32])
                            (fun (st : Tup Val [i64, i64, i64, i64, i32, i32]) mC =>
                              ∃ wk1' wk2' scr',
                                wk1'.length = vs.work_stk1.length ∧
                                wk2'.length = h.max_vars.toNat ∧
                                scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
                                st.snd.fst.toNat ≤ h.max_vars.toNat ∧
                                st.snd.snd.snd.snd.fst.toNat ≤ csz.toNat ∧
                                st.snd.snd.fst.toNat ≤ j.toNat + 1 ∧
                                (st.snd.snd.snd.snd.snd.fst ≠ 4294967295#32 →
                                  st.snd.snd.snd.snd.snd.fst.toNat < 2 * h.cur_vars.toNat) ∧
                                (st.snd.snd.snd.snd.fst.toNat < csz.toNat →
                                  st.snd.snd.snd.snd.snd.fst.toNat < 2 * h.cur_vars.toNat) ∧
                                PMBox h hp vs R wk1' wk2' scr' mC) ?_ ?_
                          · intro _ ⟨s', st', c', ps', ti', ll', ⟨⟩⟩ mC
                              ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hst', hti', hcnt',
                                hll', htil', hmC⟩
                            clear hmL
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hj1_eq]; omega
                              · ftactic =>
                                  exact ⟨wk1', wk2', scr', hwk1', hwk2', hscr', hexps', hst',
                                    hti', by rw [hj1_eq]; omega, by rw [hj1_eq]; exact hcnt',
                                    hll', htil', hmC⟩
                          · intro _ hJs
                            let lit := vs.arena[j.toNat + w0.toNat + 3]'har_get
                            have hmL_v := pmBox_to_loop hmL
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  clear hmL_v
                                  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
                                    have hlw := lit.isLt
                                    have h64 : (lit.setWidth 64).toNat = lit.toNat := by
                                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                    dsimp only [lit, w0]
                                    omega
                                  refine pick_call_break_wp hBreak hmx hsc htmk_len htrc_len
                                    hscr_len hscrL (by unfold PMBox at hmL; exact hmL)
                                    fun _b m1 hm1_raw => ?_
                                  refine pick_score_grp_wp (b := _b) hscrL hcap2200 hexps_eq
                                    hm1_raw fun _sc => ?_
                                  have hm1 : PMBox h hp vs R wk1 wk2_64 scr m1 := hm1_raw
                                  clear hmL hm1_raw
                                  sym =>
                                    fsteps_nogrp
                                    fcall! hAdd
                                    ftactic =>
                                      have hti_lit :
                                          (lit ^^^ 1#32).toNat < vs.tarjan_reach.length := by
                                        have hnot := xor1_lt_twice_bv hlit_lt
                                        omega
                                      dsimp only [lit, w0] at hti_lit
                                      have hm1_lp := pmBox_to_loop hm1
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          try dsimp only [Prod.fst]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              clear hm1_lp
                                              refine wp_join_group (ts := [i64, i32])
                                                (fun (p2 : Tup Val [i64, i32]) m2 =>
                                                  ∃ wk1' wk2',
                                                    wk1'.length = vs.work_stk1.length ∧
                                                    wk2'.length = h.max_vars.toNat ∧
                                                    p2.fst.toNat ≤ h.max_vars.toNat ∧
                                                    p2.snd.fst.toNat ≤ csz.toNat ∧
                                                    (p2.snd.fst.toNat < csz.toNat →
                                                      lit.toNat < 2 * h.cur_vars.toNat) ∧
                                                    PMBox h hp vs R wk1' wk2' scr m2) ?_ ?_
                                              · intro _ ⟨st2, ti2, ⟨⟩⟩ m2
                                                  ⟨wk1', wk2', hwk1', hwk2', hst2, hti2, htl2, hm2⟩
                                                clear hm1
                                                rw [Blocks.get_here]
                                                have hcnt1 : (cnt + 1).toNat = cnt.toNat + 1 := by
                                                  have := csz.isLt
                                                  rw [BitVec.toNat_add,
                                                    show (1 : BitVec 64).toNat = 1 from rfl,
                                                    Nat.mod_eq_of_lt (by omega)]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    exact ⟨wk1', wk2', scr, hwk1', hwk2', hscrL,
                                                      hexpsL, hst2, hti2,
                                                      by rw [hcnt1]; omega,
                                                      fun _ => hlit_lt, htl2, hm2⟩
                                              · intro _ hJs2
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hst_lt :
                                                          stored.toNat < h.max_vars.toNat := by
                                                        have hsw := stored.isLt
                                                        omega
                                                      have hst1_eq : (stored + 1#64).toNat =
                                                          stored.toNat + 1 := by
                                                        rw [BitVec.toNat_add]
                                                        simp only [BitVec.toNat_ofNat]
                                                        rw [Nat.mod_eq_of_lt (by omega)]
                                                      have hwk1_st : stored.toNat < wk1.length := by
                                                        omega
                                                      have hwk2_st :
                                                          stored.toNat < wk2_64.length := by
                                                        omega
                                                      have hwk1_idx : (stored * 4#64).toNat / 4 <
                                                          wk1.length := by
                                                        rw [BitVec.toNat_mul]
                                                        simp only [BitVec.toNat_ofNat]
                                                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                                                      have hwk2_idx : (stored * 8#64).toNat / 8 <
                                                          wk2_64.length := by
                                                        rw [BitVec.toNat_mul]
                                                        simp only [BitVec.toNat_ofNat]
                                                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                                                      have hm1_st := pmBox_to_loop hm1
                                                      clear hm1
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine ⟨wk1.set stored.toNat lit,
                                                            wk2_64.set stored.toNat _sc.fst,
                                                            by rw [List.length_set, hwk1L],
                                                            by rw [List.length_set, hwk2L],
                                                            ?_, htail, fun _ => hlit_lt, ?_⟩
                                                          · rw [BitVec.toNat_add,
                                                              show (1 : BitVec 64).toNat = 1 from
                                                                rfl,
                                                              Nat.mod_eq_of_lt (by omega)]
                                                            exact hst_lt
                                                          · dsimp only [lit, w0]
                                                            clear hst_lt hst1_eq hwk1_st hwk2_st
                                                              hwk1_idx hwk2_idx
                                                            rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ hmN
                                                            rw [← hpk1, ← hpk2]
                                                            exact pmBox_of_loop
                                                              (by framecalc using hmN)
                                                  · ftactic =>
                                                      refine wp_join_group (ts := [i32])
                                                        (fun (p3 : Tup Val [i32]) m3 =>
                                                          m3 = m1 ∧ p3.fst.toNat ≤ csz.toNat ∧
                                                          (p3.fst.toNat < csz.toNat →
                                                            lit.toNat < 2 * h.cur_vars.toNat)) ?_ ?_
                                                      · intro _ ⟨ti3, ⟨⟩⟩ m3 ⟨hm3, hti3, htl3⟩
                                                        rw [hm3, Blocks.get_here]
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            exact ⟨wk1, wk2_64, hwk1L, hwk2L,
                                                              hstored, hti3, htl3, hm1⟩
                                                      · intro _ _
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              exact
                                                                ⟨rfl, by omega, fun _ => hlit_lt⟩
                                                          · ftactic =>
                                                              exact ⟨rfl, htail, fun _ => hlit_lt⟩
                              · ftactic =>
                                  clear hmL_v
                                  exact ⟨wk1, wk2_64, scr, hwk1L, hwk2L, hscrL, hexpsL,
                                    hstored, htail, by omega, hlast, htail_lit, hmL⟩
                              · ftactic =>
                                  clear hmL_v
                                  exact ⟨wk1, wk2_64, scr, hwk1L, hwk2L, hscrL, hexpsL,
                                    hstored, htail, by omega, hlast, htail_lit, hmL⟩
                  · ftactic =>
                      exact pick_ret_apply hwk2_len hwk1L hwk2L hscrL hexpsL (hmL_box ()) hQ
                  · ftactic =>
                      exact pick_ret_apply hwk2_len hwk1L hwk2L hscrL hexpsL (hmL_box ()) hQ
                  · ftactic =>
                      have hmL := hmL_box ()
                      refine pick_rng_rnd_wp hFrom hscrL hcap2200 hexpsL hmL
                        fun _rnd scr1 m1 hscr1 hexps1 hm1 => ?_
                      sym =>
                        fsteps_nogrp
                        fcall! hMul
                        ftactic =>
                          have hal_vs : h.arena_len.toNat ≤ vs.arena.length := by omega
                          exact pick_large_tail_wp hAdd hBreak hmx hsc hcv_le hal_vs
                            hvals_len hwk1L hwk1_len hwk2_len hwk2L htmk_len htrc_len hscr_len hscr1
                            hcap2200 rfl h2cv hexps1 hexps_eq hw0_ar hstored htail hm1 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Walk
