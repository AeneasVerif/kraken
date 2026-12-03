/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_rearm
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sweep_rearm` (`Proofs.Sweep.kissat_sweep_rearm`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private abbrev rearmHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (fl : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆
  array (t := i32) h.arena vs.arena ⋆
  array (t := i32) h.watch_stk vs.watch_stk ⋆
  R

private theorem rearmHeap_eq_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl : List (BitVec 32)} {R : Mem 64 → Prop} :
    rearmHeap hp h vs fl R =
      (Eq (h.At hp) ⋆ ArrSet h sweepRearmArrs { vs with flags := fl } ⋆ R) := by
  dsimp only [rearmHeap]
  unfold sweepRearmArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]

private theorem rearm_lit_toNat {v pol : BitVec 32} {cv : Nat}
    (hv : v.toNat < cv) (hcv : cv < 2 ^ 30) (hpol : pol.toNat < 2) :
    ((v <<< 1#32) ||| pol).toNat = 2 * v.toNat + pol.toNat ∧
    ((v <<< 1#32) ||| pol).toNat < 2 * cv := by
  have hshl : (v <<< 1#32).toNat = 2 * v.toNat := by
    apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  have heq : ((v <<< 1#32) ||| pol).toNat = 2 * v.toNat + pol.toNat := by
    rcases show pol = 0#32 ∨ pol = 1#32 by grind with rfl | rfl
    · simp only [BitVec.or_zero, BitVec.toNat_zero, Nat.add_zero]
      exact hshl
    · apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  exact ⟨heq, by omega⟩

private theorem rearm_mode_to_watches {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  unfold ModeWatchesInv at hmw
  split at hmw
  · exact hmw
  · exact denseWatchesInv_toWatchesInv hmw

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 by decide, Nat.mod_eq_of_lt hx]

private theorem bv32_add1_toNat {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 by decide, Nat.mod_eq_of_lt hx]

private theorem rearm_flags_upd {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.arena vs.arena ⋆
          (array (t := i32) h.watch_stk vs.watch_stk ⋆ R))))) m') :
    rearmHeap hp h vs fl' R m' := by
  simpa [rearmHeap, FullHdr.At, sep_assoc] using hm

private theorem rearm_slice_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p endp : Nat}
    (hp : p < endp) (hp_ws : p < wstk.length)
    (hbin : (wstk[p] &&& 0x80000000#32) ≠ 0#32)
    (hws : WatchSliceOk F_cur cv al ar wstk lit p (endp - p)) :
    WatchSliceOk F_cur cv al ar wstk lit (p + 1) (endp - (p + 1)) := by
  generalize hrem : endp - p = rem_p at hws
  cases hws with
  | empty => omega
  | @large _ _ _ _ hw0' _ hfl0 _ _ _ =>
    exfalso; rw [List.getElem?_eq_getElem hp_ws, Option.some.injEq] at hw0'
    exact hbin (by simpa [← hw0'] using hfl0)
  | @bin _ rem _ _ _ _ _ _ hws_next =>
    rw [show endp - (p + 1) = rem by omega]; exact hws_next

private theorem rearm_slice_step_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p endp : Nat}
    (hp : p < endp) (hp_ws : p < wstk.length)
    (hfl0 : (wstk[p] &&& 0x80000000#32) = 0#32)
    (hws : WatchSliceOk F_cur cv al ar wstk lit p (endp - p)) :
    ∃ cref : BitVec 32,
      p + 1 < endp ∧ wstk[p + 1]? = some cref ∧ cref.toNat ∈ arenaClauseRefs ar al ∧
      WatchSliceOk F_cur cv al ar wstk lit (p + 2) (endp - (p + 2)) := by
  generalize hrem : endp - p = rem_p at hws
  cases hws with
  | empty => omega
  | bin hw0' hbin' =>
    exfalso; rw [List.getElem?_eq_getElem hp_ws, Option.some.injEq] at hw0'
    exact hbin' (by simpa [← hw0'] using hfl0)
  | @large _ rem _ cref _ hcr' _ _ hcr_mem hws_next =>
    exact ⟨cref, by omega, hcr', hcr_mem,
      by rw [show endp - (p + 2) = rem by omega]; exact hws_next⟩

/-- FrameCalc WP soundness proof for `kissat_sweep_rearm`. -/
public theorem kissat_sweep_rearm_wp (Γ : Env) :
    ∀ args m Q X, sweepRearmSpec args m Q X →
      Func.wp Γ kissat_sweep_rearm_body args m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hb, hlen, hAr, hMw, hm0, hQ⟩
  have hWi := rearm_mode_to_watches hMw
  have hmv := hb.max_vars_lt
  have hcv_le := hb.cur_vars_le
  have hal_le := hb.arena_len_le
  have hwl_le := hb.wlen_le
  have hac_lt := hb.arena_cap_lt
  have hwc_lt := hb.wcap_lt
  unfold dimacsBound at hmv hac_lt hwc_lt
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hm : rearmHeap hp h vs vs.flags R m := by
    rw [rearmHeap_eq_arrSet]; exact hm0
  clear hm0 hMw hlen hb
  unfold Func.wp kissat_sweep_rearm_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ vs.flags m hfl_len (by rw [← rearmHeap_eq_arrSet]; exact hm)
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))] at hc; omega
        let InvO := fun (st : BitVec 32 × List (BitVec 32)) (mo : Mem 64) =>
          st.1.toNat ≤ 2 ∧ st.2.length = h.max_vars.toNat ∧ rearmHeap hp h vs st.2 R mo
        refine wp_while_state1 (t := i32) (fun st => st.1) (fun st => 2 - st.1.toNat) InvO ?_ ?_
        · intro _ hJo
          sym =>
            fsteps_nogrp
            ftactic => exact hJo (0#32, vs.flags) m ⟨by simp, hfl_len, hm⟩
        · rintro _ ⟨pol, fl1⟩ mo ⟨hpol_le, hfl1_len, hm1⟩ hJo
          rw [Blocks.get_here]; dsimp only
          dsimp only [InvO] at hpol_le hfl1_len hm1 hJo
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpol_lt : pol.toNat < 2 := by assumption
                obtain ⟨hlit_eq, hlit_lt⟩ := rearm_lit_toNat hv_lt (by omega) hpol_lt
                have hlit64 : (((v <<< 1#32) ||| pol).setWidth 64).toNat =
                    2 * v.toNat + pol.toNat := by
                  rw [Dense.bv32_setWidth64_toNat, hlit_eq]
                have hlit_w0 : ((((v <<< 1#32) ||| pol).setWidth 64) <<< 1#64).toNat =
                    2 * (2 * v.toNat + pol.toNat) := by
                  rw [bv64_shl1_bv_toNat (by omega), hlit64]
                have hlit_w1 : ((((v <<< 1#32) ||| pol).setWidth 64 <<< 1#64) + 1#64).toNat =
                    2 * (2 * v.toNat + pol.toNat) + 1 := by
                  rw [bv64_add1_toNat (by rw [hlit_w0]; omega), hlit_w0]
                have hlay_bd := hWi.layout.bounds ((v <<< 1#32) ||| pol).toNat hlit_lt
                have hslice := hWi.slices ((v <<< 1#32) ||| pol).toNat hlit_lt
                dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let w0Idx := 2 * (2 * v.toNat + pol.toNat)
                    let off_bv := (vs.watch_vec[2 * ((v <<< 1#32) ||| pol).toNat]'
                      (by omega)).setWidth 64
                    let sz_bv := (vs.watch_vec[2 * ((v <<< 1#32) ||| pol).toNat + 1]'
                      (by omega)).setWidth 64
                    let end_bv := off_bv + sz_bv
                    have hoff_eq : off_bv.toNat =
                        watchOff vs.watch_vec ((v <<< 1#32) ||| pol).toNat := by
                      dsimp only [off_bv, watchOff]
                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                        (by decide)), List.getElem?_eq_getElem (by omega), Option.getD_some]
                    have hsz_eq : sz_bv.toNat =
                        watchSize vs.watch_vec ((v <<< 1#32) ||| pol).toNat := by
                      dsimp only [sz_bv, watchSize]
                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                        (by decide)), List.getElem?_eq_getElem (by omega), Option.getD_some]
                    have hend_eq : end_bv.toNat = off_bv.toNat + sz_bv.toNat := by
                      dsimp only [end_bv]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    have hend_wcap : end_bv.toNat ≤ h.wcap.toNat := by omega
                    have hend_wvec :
                        ∀ (h0 : 2 * ((v <<< 1#32) ||| pol).toNat < vs.watch_vec.length)
                          (h1 : 2 * ((v <<< 1#32) ||| pol).toNat + 1 < vs.watch_vec.length),
                          ((vs.watch_vec[2 * ((v <<< 1#32) ||| pol).toNat]'h0).toNat +
                           (vs.watch_vec[2 * ((v <<< 1#32) ||| pol).toNat + 1]'h1).toNat) %
                            2 ^ 64 = end_bv.toNat := fun h0 h1 => by
                      rw [hend_eq, hoff_eq, hsz_eq]
                      unfold watchOff watchSize
                      rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
                        Option.getD_some, Option.getD_some, Nat.mod_eq_of_lt (by omega)]
                    let InvL := fun (st : BitVec 64 × BitVec 64 × List (BitVec 32))
                        (ml : Mem 64) =>
                      off_bv.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ end_bv.toNat ∧
                      st.2.1.toNat ≤ 128 ∧ st.2.2.length = h.max_vars.toNat ∧
                      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
                        ((v <<< 1#32) ||| pol).toNat st.1.toNat (end_bv.toNat - st.1.toNat) ∧
                      rearmHeap hp h vs st.2.2 R ml
                    refine wp_while_break_state (brkTs := [i64, i64]) (lpTs := [i64, i64])
                      (β := BitVec 64 × BitVec 64 × List (BitVec 32))
                      (α := BitVec 64 × BitVec 64 × List (BitVec 32))
                      (fun b => (b.1, b.2.1, ()))
                      (fun b mb => b.2.2.length = h.max_vars.toNat ∧ rearmHeap hp h vs b.2.2 R mb)
                      (fun st => (st.1, st.2.1, ())) (fun st => end_bv.toNat - st.1.toNat)
                      InvL ?_ ?_ ?_
                    · rintro _ ⟨_, _, flB⟩ mb ⟨hflB_len, hmB⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hpol1_eq : (pol + 1#32).toNat = pol.toNat + 1 :=
                            bv32_add1_toNat (by omega)
                          exact hJo (pol + 1#32, flB) mb (by dsimp only; omega)
                            ⟨by dsimp only; omega, hflB_len, hmB⟩
                    · rintro B L ⟨p, lim, fl2⟩ ml hB hL
                        ⟨hp_ge, hp_le, hlim_le, hfl2_len, hws_p, hm2⟩
                      rw [Blocks.get_here]; dsimp only
                      dsimp only [InvL] at hp_ge hp_le hlim_le hfl2_len hws_p hm2 hL
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hp_lt : p.toNat < end_bv.toNat := by assumption
                            have hlim_lt : lim.toNat < 128 := by assumption
                            have hp_ws : p.toNat < vs.watch_stk.length := by omega
                            let p1 := p + 1#64
                            let lim1 := lim + 1#64
                            have hp1_eq : p1.toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
                            have hlim1_eq : lim1.toNat = lim.toNat + 1 := bv64_add1_toNat (by omega)
                            dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hbin :
                                      (vs.watch_stk[p.toNat] &&& 0x80000000#32) ≠ 0#32 := by
                                    assumption
                                  have hws_n1 : WatchSliceOk F_cur h.cur_vars.toNat
                                      h.arena_len.toNat vs.arena vs.watch_stk
                                      ((v <<< 1#32) ||| pol).toNat p1.toNat
                                      (end_bv.toNat - p1.toNat) := by
                                    rw [hp1_eq]
                                    exact rearm_slice_step_bin hp_lt hp_ws hbin hws_p
                                  refine wp_join0
                                    (fun mj => ∃ fl', fl'.length = h.max_vars.toNat ∧
                                      rearmHeap hp h vs fl' R mj) ?_ ?_
                                  · rintro _ mj ⟨fl', hfl', hm'⟩
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hL (p1, lim1, fl') mj (by dsimp only; omega)
                                          ⟨by dsimp only; omega, by dsimp only; omega,
                                           by dsimp only; omega, hfl', hws_n1, hm'⟩
                                  · intro _ _
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i _ fl3 fl3_eq fl3_len hm3
                                          exact ⟨fl3, by rw [fl3_len]; exact hfl2_len,
                                            rearm_flags_upd hm3⟩
                                      · ftactic => exact ⟨fl2, hfl2_len, hm2⟩
                                      · ftactic => exact ⟨fl2, hfl2_len, hm2⟩
                                      · ftactic => exact ⟨fl2, hfl2_len, hm2⟩
                              · ftactic =>
                                  rename_i hc
                                  have hfl0_w0 :
                                      (vs.watch_stk[p.toNat] &&& 0x80000000#32) = 0#32 := by
                                    by_cases hfl0_eq :
                                        (vs.watch_stk[p.toNat] &&& 0x80000000#32) = 0#32
                                    · exact hfl0_eq
                                    · contradiction
                                  obtain ⟨_, hrem_p2, _⟩ :=
                                    rearm_slice_step_large hp_lt hp_ws hfl0_w0 hws_p
                                  exfalso
                                  have h1 := hend_wvec (by omega) (by omega)
                                  have hc0 :
                                      ((vs.watch_vec[2 * ((v <<< 1#32) ||| pol).toNat]'
                                          (by omega)).toNat +
                                        (vs.watch_vec[2 * ((v <<< 1#32) ||| pol).toNat + 1]'
                                          (by omega)).toNat) % 2 ^ 64 ≤ p.toNat + 1 := by
                                    simpa [Nat.mod_eq_of_lt
                                      (by omega : p.toNat + 1 < 2 ^ 64)] using hc
                                  rw [h1] at hc0
                                  omega
                              · ftactic =>
                                  have hfl0_w0 :
                                      (vs.watch_stk[p.toNat] &&& 0x80000000#32) = 0#32 := by
                                    by_cases hfl0_eq :
                                        (vs.watch_stk[p.toNat] &&& 0x80000000#32) = 0#32
                                    · exact hfl0_eq
                                    · contradiction
                                  obtain ⟨cref, hrem_p2, hcr', hcr_mem, hws_next⟩ :=
                                    rearm_slice_step_large hp_lt hp_ws hfl0_w0 hws_p
                                  have hcr_val :
                                      vs.watch_stk[p.toNat + 1]'(by omega) = cref := by
                                    rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]
                                    exact hcr'
                                  have hcr_wf := hAr.refs_wf cref.toNat hcr_mem
                                  let p2 := p1 + 1#64
                                  have hp2_eq : p2.toNat = p.toNat + 2 := by
                                    dsimp only [p2]
                                    rw [bv64_add1_toNat (by omega), hp1_eq]
                                  have hws_n2 : WatchSliceOk F_cur h.cur_vars.toNat
                                      h.arena_len.toNat vs.arena vs.watch_stk
                                      ((v <<< 1#32) ||| pol).toNat p2.toNat
                                      (end_bv.toNat - p2.toNat) := by
                                    rw [hp2_eq]; exact hws_next
                                  have hcr_m0 : ∀ hp', (vs.watch_stk[p.toNat + 1]'hp').toNat =
                                      cref.toNat := fun _ => congrArg BitVec.toNat hcr_val
                                  have hp1_lt : p1.toNat < vs.watch_stk.length := by omega
                                  have hcr_m : (vs.watch_stk[p1.toNat]'hp1_lt).toNat =
                                      cref.toNat := by
                                    simp only [hp1_eq]; rw [hcr_val]
                                  have hcr_sz : arenaClauseSize vs.arena cref.toNat =
                                      (vs.arena[cref.toNat + 2]'(by omega)).toNat := by
                                    unfold arenaClauseSize
                                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hL (p2, lim1, fl2) ml (by dsimp only; omega)
                                          ⟨by dsimp only; omega, by dsimp only; omega,
                                           by dsimp only; omega, hfl2_len, hws_n2, hm2⟩
                                    · ftactic =>
                                        exact hL (p2, lim1, fl2) ml (by dsimp only; omega)
                                          ⟨by dsimp only; omega, by dsimp only; omega,
                                           by dsimp only; omega, hfl2_len, hws_n2, hm2⟩
                                    · ftactic =>
                                        rename_i hc
                                        let sz := vs.arena[cref.toNat + 2]'(by omega)
                                        have hsz_congr : ∀ h',
                                            (vs.arena[cref.toNat + 2]'h').toNat = sz.toNat :=
                                          fun _ => rfl
                                        have hsz_le16 : sz.toNat ≤ 16 := by
                                          simp only [hcr_m0, hsz_congr] at hc
                                          have h16 : ¬ 16 < sz.toNat := by simpa using hc
                                          omega
                                        let InvI :=
                                          fun (st : BitVec 32 × List (BitVec 32))
                                              (mi : Mem 64) =>
                                            st.1.toNat ≤ sz.toNat ∧
                                            st.2.length = h.max_vars.toNat ∧
                                            rearmHeap hp h vs st.2 R mi
                                        refine wp_while_state1 (t := i32) (fun st => st.1)
                                          (fun st => sz.toNat - st.1.toNat) InvI ?_ ?_
                                        · intro _ hJi
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact hJi (0#32, fl2) ml ⟨by simp, hfl2_len, hm2⟩
                                        · rintro _ ⟨i, fl3⟩ mi ⟨hi_le, hfl3_len, hm3⟩ hJi
                                          rw [Blocks.get_here]; dsimp only
                                          dsimp only [InvI] at hi_le hfl3_len hm3 hJi
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i hc
                                                have hi_lt : i.toNat < sz.toNat := by
                                                  simp only [hcr_m0, hsz_congr] at hc
                                                  exact hc
                                                have hi1_eq : (i + 1#32).toNat = i.toNat + 1 :=
                                                  bv32_add1_toNat (by omega)
                                                refine wp_join0
                                                  (fun mj => ∃ fl',
                                                    fl'.length = h.max_vars.toNat ∧
                                                    rearmHeap hp h vs fl' R mj) ?_ ?_
                                                · rintro _ mj ⟨fl', hfl', hm'⟩
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hJi (i + 1#32, fl') mj
                                                        (by dsimp only; omega)
                                                        ⟨by dsimp only; omega, hfl', hm'⟩
                                                · intro _ _
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        rename_i _ fl4 fl4_eq fl4_len hm4
                                                        exact ⟨fl4,
                                                          by rw [fl4_len]; exact hfl3_len,
                                                          rearm_flags_upd hm4⟩
                                                    · ftactic => exact ⟨fl3, hfl3_len, hm3⟩
                                                    · ftactic => exact ⟨fl3, hfl3_len, hm3⟩
                                                    · ftactic => exact ⟨fl3, hfl3_len, hm3⟩
                                            · ftactic =>
                                                exact hL (p2, lim1, fl3) mi
                                                  (by dsimp only; omega)
                                                  ⟨by dsimp only; omega, by dsimp only; omega,
                                                   by dsimp only; omega, hfl3_len, hws_n2, hm3⟩
                        · ftactic => exact hB (p, lim, fl2) ml ⟨hfl2_len, hm2⟩
                        · ftactic => exact hB (p, lim, fl2) ml ⟨hfl2_len, hm2⟩
                    · intro _ _ _ hL
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL (off_bv, 0#64, fl1) mo
                            ⟨Nat.le_refl _, by dsimp only; rw [hend_eq]; omega,
                             by dsimp only; simp, hfl1_len,
                             by dsimp only; rw [hend_eq, Nat.add_sub_cancel_left,
                                  hoff_eq, hsz_eq]; exact hslice,
                             hm1⟩
            · ftactic =>
                exact hQ fl1 mo hfl1_len (by rw [← rearmHeap_eq_arrSet]; exact hm1)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
