/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_clause_lines
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_match_large
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.BvaHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FilterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_filter_row`
(`Proofs.Factor.kissat_factor_filter_row`)

Verifies `Src.Factor.kissat_factor_filter_row_body` against
`Spec.Factor.factorFilterRowSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Factor

c0_arr_set_lens!

private abbrev filterLens (h : FullHdr) :=
  arrSetLens h factorFilterRowArrs factorFilterRowArrs_nodup

private def FMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (ar sb : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    Ws.At (filterLens h).toStateLens (((vs.set .lit_mark lm).set .arena ar).set .scratch_buf sb) ⋆
    R) m

private theorem fMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorFilterRowArrs vs ⋆ R) m) :
    FMem hp h vs vs.lit_mark vs.arena vs.scratch_buf R m := by
  unfold FMem
  rwa [← arrSet_eq_wsAt,
    show ((vs.set .lit_mark vs.lit_mark).set .arena vs.arena).set .scratch_buf vs.scratch_buf = vs
      by cases vs; rfl]

private theorem fMem_to_arrSet {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FMem hp (h.set_ant_sz ant') vs vs.lit_mark vs.arena sb R m) :
    (Eq ((h.set_ant_sz ant').At hp) ⋆
      ArrSet (h.set_ant_sz ant') factorFilterRowArrs (vs.set .scratch_buf sb) ⋆ R) m := by
  unfold FMem at hm
  rwa [wsAt_eq_arrSet,
    show ((vs.set .lit_mark vs.lit_mark).set .arena vs.arena).set .scratch_buf sb =
      vs.set .scratch_buf sb by cases vs; rfl] at hm

private c0_subexpr! filterCleanupSub from kissat_factor_filter_row_body at
  [to_group, body 0, body 0]
private c0_subexpr! filterBinSub from kissat_factor_filter_row_body at
  [to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group]
private c0_subexpr_slice! filterMarkLoopSub from kissat_factor_filter_row_body at
  [to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzF, to_group]
  cut [raw kPost at [body 0]]
private c0_subexpr! filterClrLmSub from kissat_factor_filter_row_body at
  [to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzF, to_group,
   body 0, body 0]
private c0_subexpr! filterMatchLoopSub from kissat_factor_filter_row_body at
  [to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_jnz, jnzF, to_group,
   body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_group]

private theorem filter_bin_slice_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {qNat p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws qNat p (endNat - p))
    (hp : p < endNat) (hw : p < ws.length) :
    FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) ∧
    ((ws[p] &&& 0x80000000#32) ≠ 0#32 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [qNat, (ws[p] &&& 0x7FFFFFFF#32).toNat])) := by
  have hrem_eq : ∀ rem', endNat - p = rem' + 1 → rem' = endNat - (p + 1) := fun _ h => by omega
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => omega
  | bin hw0 hnz _ _ hent hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0
    exact ⟨(hrem_eq _ hrem) ▸ hrest, fun _ => hent⟩
  | occ hw0 hz _ _ hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0
    exact ⟨(hrem_eq _ hrem) ▸ hrest, fun hnz => absurd hz hnz⟩

private theorem filter_occ_slice_info {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {lit p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws lit p (endNat - p))
    (hp : p < endNat) (hw : p < ws.length) (hz : (ws[p] &&& 0x80000000#32) = 0#32) :
    (ws[p]).toNat ∈ arenaClauseRefs ar al ∧
    FactorWatchSliceOk F_cur cv al ar ws lit (p + 1) (endNat - (p + 1)) := by
  have hrem_eq : ∀ rem', endNat - p = rem' + 1 → rem' = endNat - (p + 1) := fun _ h => by omega
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => omega
  | bin hw0 hnz _ _ _ _ =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0; exact absurd hz hnz
  | occ hw0 _ _ href hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0
    exact ⟨href, (hrem_eq _ hrem) ▸ hrest⟩

private theorem filter_clr_lm_transfer {h : FullHdr} {ar ar0 ar' : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {qw csz k : Nat}
    (hlm : LmBit2Inv h ar0 lm0 qw 0 k lm) (hk : k ≤ csz)
    (har : ∀ t, t < csz → ar0[qw + 3 + t]? = ar[qw + 3 + t]?)
    (har' : ∀ t, t < csz → ar'[qw + 3 + t]? = ar[qw + 3 + t]?) :
    LmBit2ClrInv h ar' lm0 qw 0 csz lm := by
  have h0 := lmBit2ClrInv_of_lmBit2Inv hlm hk
  refine ⟨h0.1, h0.2.1, fun l hl hb2 => ?_⟩
  obtain ⟨t, ht1, ht2, hteq⟩ := h0.2.2 l hl hb2
  exact ⟨t, ht1, ht2, by rw [← hteq]; congr 2; exact (har' t ht2).trans (har t ht2).symm⟩

private theorem filter_cleanup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {nrow_off par_off new_qn : BitVec 32} {ticks : BitVec 64}
    {F_cur : List (List Nat)} {step cur_qn row_off best_lit : Nat}
    {ar sb : List (BitVec 32)} {mp : Mem 64}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (hno_le : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnew_le : new_qn.toNat ≤ par_off.toNat - nrow_off.toNat)
    (hout : FilterOutInv F_cur h vs step row_off nrow_off.toNat par_off.toNat cur_qn best_lit
      new_qn.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 new_qn.toNat sb ar)
    (hm : FMem hp h vs vs.lit_mark ar sb R mp)
    (hQ : ∀ (ant' : BitVec 64) (m' : Mem 64),
      FMem hp (h.set_ant_sz ant') vs vs.lit_mark vs.arena sb R m' → Q (new_qn, ()) m') :
    wp Γ Q X (filterCleanupSub hp nrow_off h.arena h.scratch_buf new_qn ticks) mp := by
  unfold filterCleanupSub
  have har_s : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hsb_len : sb.length = h.scratch_cap.toNat := hout.1
  have hsc_lt := hhb.scratch_cap_lt; have har_lt := hhb.arena_cap_lt
  unfold dimacsBound at hsc_lt har_lt
  floop_inv
    (inv := fun (ci, _) m' => ∃ ar', ci.toNat ≤ new_qn.toNat ∧
      FilterArInv h vs nrow_off.toNat ci.toNat new_qn.toNat sb ar' ∧
      FMem hp h vs vs.lit_mark ar' sb R m')
    (μ := fun (ci, _) => new_qn.toNat - ci.toNat)
  · fjump
    exact ⟨ar, Nat.zero_le _, har_inv, hm⟩
  · rename_i J m' ih ar' hci_le har_ci hm'
    have hm'_u := hm'
    dsimp only [FMem] at hm'
    focus_slice [.scratch_buf, .arena] at hm'
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < new_qn.toNat := hc
          have hsb_idx : (BitVec.setWidth 64 (nrow_off + ci)).toNat < sb.length := by
            rw [hsb_len]; c0_grind
          have hidx_sb : (nrow_off + ci).toNat = nrow_off.toNat + ci.toNat := by c0_grind
          have hci1 : (ci + 1).toNat = ci.toNat + 1 := by c0_grind
          sym => fsteps_nogrp; ftactic =>
          fjoin0! (fun m1 => ∃ ar1,
            FilterArInv h vs nrow_off.toNat (ci.toNat + 1) new_qn.toNat sb ar1 ∧
            FMem hp h vs vs.lit_mark ar1 sb R m1)
          · rename_i m1 ar1 har1 hm1
            sym =>
              fsteps_nogrp
              · ftactic => rw [hci1]; omega
              · ftactic => exact ⟨ar1, by rw [hci1]; omega, by rw [hci1]; exact har1, hm1⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hsb_b0 :
                      (sb[nrow_off.toNat + ci.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
                    flist; exact hc
                  obtain ⟨hidx_lt, har_next⟩ :=
                    filterArInv_clear_step har_s har_ci hci_lt hsb_b0
                  have har_ci_len : ar'.length = h.arena_cap.toNat := har_ci.1
                  have hidx_ar :
                      (sb[nrow_off.toNat + ci.toNat]'(by rw [hsb_len]; omega)).toNat <
                        ar'.length := by
                    rw [har_ci_len]; flist at hidx_lt; exact hidx_lt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i _ ar_next har_eq _ hm_next
                        unfocus_slice at hm_next
                        refine ⟨ar_next, ?_, by
                          dsimp only [FMem, filterLens, arrSetLens, ArrVals.set, id] at hm_next ⊢
                          framecalc using hm_next⟩
                        subst har_eq; flist at har_next; exact har_next
              · ftactic =>
                  have hne0 :
                      (sb[nrow_off.toNat + ci.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
                    flist; exact hc
                  exact ⟨ar', filterArInv_clear_skip har_ci hci_lt hne0, hm'_u⟩
      · ftactic =>
          clear hm'
          have hci_eq : ci.toNat = new_qn.toNat := by omega
          rw [hci_eq] at har_ci; rw [filterArInv_done har_s har_ci] at hm'_u
          fjoin_same
          · rename_i ant'
            dsimp only [FMem] at hm'_u
            sym =>
              fsteps_nogrp
              · ftactic =>
                  apply hQ ant'
                  dsimp only [FMem, filterLens]
                  rw [@arrSetLens_congr_hdr h (h.set_ant_sz ant') rfl]
                  simp only [FullHdr.set_ant_sz]; framecalc
          · dsimp only [FMem] at hm'_u
            sym => fsteps_nogrp

private theorem filter_bin_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {row_off nrow_off par_off cur_qn best_lit nq qi qw : BitVec 32}
    {tk' qoff endP : BitVec 64} {F_cur : List (List Nat)} {step : Nat}
    {ar sb : List (BitVec 32)} {mp : Mem 64} {Jstep : Cont [i32, i64]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat)
    (hqi_lt : qi.toNat < cur_qn.toNat)
    (hsb_cur_len : sb.length = h.scratch_cap.toNat)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar)
    (hqw_orig : qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    (hbin_flg : (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hq_lt : ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat <
      2 * h.cur_vars.toNat)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat ::
        [((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat])))
    (hent_f_q : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [(vs.scratch_buf[step - 1]?.getD 0#32).toNat,
       ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat]))
    (hqoff_nat : qoff.toNat = watchOff vs.watch_vec
      ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat)
    (hqend_nat : endP.toNat =
      watchOff vs.watch_vec
        ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat +
      watchSize vs.watch_vec
        ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat)
    (hmp : FMem hp h vs vs.lit_mark ar sb R mp)
    (hJstep : ∀ (nq' : BitVec 32) (sb' : List (BitVec 32)) (m' : Mem 64),
      nq'.toNat ≤ par_off.toNat - nrow_off.toNat →
      FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
        cur_qn.toNat best_lit.toNat nq'.toNat sb' →
      FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar →
      FMem hp h vs vs.lit_mark ar sb' R m' → Jstep (nq', tk', ()) m') :
    wp Γ Q X (filterBinSub nrow_off par_off best_lit h.watch_stk h.scratch_buf
      nq qi qw (Jstep, ()) qoff endP tk') mp := by
  unfold filterBinSub
  let qNat := ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hwcap_lt := hhb.wcap_lt; have hwlen_le := hhb.wlen_le; have hsc_lt := hhb.scratch_cap_lt
  unfold dimacsBound at hwcap_lt hsc_lt
  have hq_bd := hw.layout.bounds qNat hq_lt; have hq_sl := hw.slices qNat hq_lt
  have hqoff_q : qoff.toNat = watchOff vs.watch_vec qNat := hqoff_nat
  have hqend_q : endP.toNat = watchOff vs.watch_vec qNat + watchSize vs.watch_vec qNat := hqend_nat
  fbox_ctx hctx := [hw, hent_prev, hent_f_q]
  fwhile_brk_state
    (projB := (id : Tup Val [i32, i64] → _))
    (invB := fun (nq', _, _) m' => ∃ sb', nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
      FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat cur_qn.toNat
        best_lit.toNat nq'.toNat sb' ∧
      FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar ∧
      FMem hp h vs vs.lit_mark ar sb' R m')
    (projL := (id : Tup Val [i64] → _))
    (μ := fun (qp, _) => endP.toNat - qp.toNat)
    (invL := fun (qp, _) => watchOff vs.watch_vec qNat ≤ qp.toNat ∧ qp.toNat ≤ endP.toNat ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        qNat qp.toNat (endP.toNat - qp.toNat))
  · rename_i m' sb' hnq' ho' ha' hm'
    rcases bst with ⟨nq', qp', ⟨⟩⟩
    dsimp only [id] at *
    sym => fsteps_nogrp; · ftactic => exact hJstep nq' sb' m' hnq' ho' ha' hm'
  · rename_i hB hL hlo hhi hslice
    rcases st with ⟨qp, ⟨⟩⟩
    dsimp only [id] at *
    have hmp_ws := hmp
    dsimp only [FMem] at hmp_ws
    focus_slice [.watch_stk, .scratch_buf] at hmp_ws
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hqp_lt : qp.toNat < endP.toNat := hc
          have hqp_ws : qp.toNat < vs.watch_stk.length := by
            rw [hws_len]; rw [hqend_q] at hqp_lt; omega
          have hqp1 : (qp + 1).toNat = qp.toNat + 1 := by
            rw [hqend_q] at hqp_lt; c0_grind
          have hstep := filter_bin_slice_step hslice hqp_lt hqp_ws
          have hnext_inv : watchOff vs.watch_vec qNat ≤ (qp + 1).toNat ∧
              (qp + 1).toNat ≤ endP.toNat ∧
              FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
                qNat (qp + 1).toNat (endP.toNat - (qp + 1).toNat) :=
            ⟨by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hstep.1⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                fjoin_same
                · rw [hqp1]; omega
                · exact ⟨rfl, hnext_inv⟩
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        funbox_ctx hctx => [hw, hent_prev, hent_f_q]
                        have hw_eq : (vs.watch_stk[qp.toNat] &&& 2147483647#32) = best_lit := hc
                        have hbin_w : (vs.watch_stk[qp.toNat] &&& 0x80000000#32) ≠ 0#32 := by
                          simpa using (by assumption :
                            ¬(vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32)
                        have hent_q_best : (cnfOfClauses F_cur).EntailsClause
                            (cnfClause [qNat, best_lit.toNat]) := by
                          have hbl : (vs.watch_stk[qp.toNat] &&& 0x7FFFFFFF#32).toNat =
                              best_lit.toNat := by simpa using congrArg BitVec.toNat hw_eq
                          simpa [hbl] using hstep.2 hbin_w
                        have hent_best_q : (cnfOfClauses F_cur).EntailsClause
                            (cnfClause [best_lit.toNat, qNat]) :=
                          entailsClause_of_perm (List.Perm.swap _ _ []) hent_q_best
                        have hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat
                            vs.arena best_lit.toNat
                            (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) [qNat] := by
                          dsimp only [FactorRowEntryOk]; rw [ite_eq_left hbin_flg]
                          exact ⟨hq_lt, rfl, hent_best_q⟩
                        have hok_old' : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat
                            vs.arena (vs.scratch_buf[step - 1]?.getD 0#32).toNat
                            (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) [qNat] := by
                          dsimp only [FactorRowEntryOk]; rw [ite_eq_left hbin_flg]
                          exact ⟨hq_lt, rfl, hent_f_q⟩
                        have hno_nq_lt : (BitVec.setWidth 64 (nrow_off + nq)).toNat < sb.length :=
                          by rw [hsb_cur_len]; c0_grind
                        have hpo_nq_lt :
                            (BitVec.setWidth 64 (par_off + nq)).toNat < sb.length + 1 := by
                          rw [hsb_cur_len]; c0_grind
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i _ sb1 hsb1_eq _ _ _ sb2 hsb2_eq _ hm_bin
                              unfocus_slice at hm_bin
                              have hnq1 : (nq + 1).toNat = nq.toNat + 1 := by c0_grind
                              have hres_lt : ∀ x ∈ [qNat], x < 2 * h.cur_vars.toNat := by
                                intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hq_lt
                              have hres_nd : (([qNat] : List Nat).map (· / 2)).Nodup := by simp
                              have ho_push := filterOutInv_push hout hno_po hpo_fit hnq_lt
                                hqi_lt qi.isLt
                                (nw := vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
                                hres_lt hres_nd hok_old' hok_new hent_prev hent_best_q
                              have ha_push := filterArInv_push_bin har_inv
                                (par_off := par_off.toNat) (by omega) (by omega)
                                (par_idx := qi) hbin_flg
                              have hqi_bv : BitVec.ofNat 32 qi.toNat = qi :=
                                BitVec.eq_of_toNat_eq (by simp)
                              have hno_add : (nrow_off + nq).toNat = nrow_off.toNat + nq.toNat :=
                                by c0_grind
                              have hpo_add : (par_off + nq).toNat = par_off.toNat + nq.toNat :=
                                by c0_grind
                              have hsb2_eq' : sb2 =
                                  (sb.set (nrow_off.toNat + nq.toNat)
                                    (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)).set
                                    (par_off.toNat + nq.toNat) (BitVec.ofNat 32 qi.toNat) := by
                                simpa only [hno_add, hpo_add, BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (by omega : nrow_off.toNat + nq.toNat < 2 ^ 64),
                                  Nat.mod_eq_of_lt (by omega : par_off.toNat + nq.toNat < 2 ^ 64)]
                                  using (hsb2_eq.trans (by rw [hsb1_eq, hqw_orig, hqi_bv]))
                              exact ⟨sb2, by rw [hnq1]; omega,
                                by rw [hnq1, hsb2_eq']; exact ho_push,
                                by rw [hnq1, hsb2_eq']; simpa [hqw_orig] using ha_push, by
                                  dsimp only [FMem, filterLens, arrSetLens, ArrVals.set, id]
                                    at hm_bin ⊢
                                  framecalc using hm_bin⟩
      · ftactic => exact ⟨sb, Nat.le_of_lt hnq_lt, hout, har_inv, hmp⟩
  · fjump
    exact ⟨rfl, by rw [hqoff_q]; omega, by rw [hqoff_q, hqend_q]; omega,
      by rw [hqoff_q, hqend_q, Nat.add_sub_cancel_left]; exact hq_sl⟩

private theorem filter_clr_lm_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {nrow_off qw csz nq' : BitVec 32} {tk' : BitVec 64} {F_cur : List (List Nat)}
    {ar' sb' : List (BitVec 32)} {lm' : List (BitVec 8)} {hi' : Nat} {m' : Mem 64}
    {Jstep : Cont [i32, i64]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (har_inv' : FilterArInv h vs nrow_off.toNat 0 hi' sb' ar')
    (hlm_inv' : LmBit2ClrInv h ar' vs.lit_mark qw.toNat 0 csz.toNat lm')
    (hm' : FMem hp h vs lm' ar' sb' R m')
    (hJstep : ∀ mj, FMem hp h vs vs.lit_mark ar' sb' R mj → Jstep (nq', tk', ()) mj) :
    wp Γ Q X (filterClrLmSub h.arena h.lit_mark qw (Jstep, ()) csz nq' tk') m' := by
  unfold filterClrLmSub
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  have hwf := ha.refs_wf qw.toNat hqw_ref
  have har'_eq := filterArInv_clause_eq ha har_le har_inv' hqw_ref
  have hnodup_qw := filter_arena_nodup har_len har_le ha hnd hqw_ref hqw_garb
  have har'_len : ar'.length = h.arena_cap.toNat := har_inv'.1
  floop_inv
    (inv := fun (j, _) mj => ∃ lmj, j.toNat ≤ csz.toNat ∧
      LmBit2ClrInv h ar' vs.lit_mark qw.toNat j.toNat csz.toNat lmj ∧
      FMem hp h vs lmj ar' sb' R mj)
    (μ := fun (j, _) => csz.toNat - j.toNat)
  · fjump; exact ⟨lm', Nat.zero_le _, hlm_inv', hm'⟩
  · rename_i Jj mj ih_j lmj hj_le hlmj hmj
    have hmj_u := hmj
    dsimp only [FMem] at hmj
    focus_slice [.arena, .lit_mark] at hmj
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < csz.toNat := hc
          have hlmj_len : lmj.length = 2 * h.max_vars.toNat := hlmj.1
          have hidx_nat : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat =
              qw.toNat + 3 + j.toNat := by c0_grind
          have hidx_ar : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat <
              ar'.length := by rw [har'_len, hidx_nat]; omega
          have hget : ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat] =
              ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega) := by simp [hidx_nat]
          have hl_eq : ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega) =
              vs.arena[qw.toNat + 3 + j.toNat]'(by rw [har_len]; omega) := by
            have := har'_eq.2 j.toNat (by omega); flist at this; exact Option.some.inj this
          have hl_nat_lt : (ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega)).toNat <
              2 * h.max_vars.toNat := by
            have hl_lt_cv := ha.lits_lt qw.toNat hqw_ref hqw_garb _
              (filter_arena_lit_mem har_len har_le ha hqw_ref (j := j.toNat) (by omega))
            flist at hl_lt_cv; rw [← hl_eq] at hl_lt_cv; omega
          have hl_lm : (BitVec.setWidth 64
              (ar'[qw.toNat + j.toNat + 3]'(by rw [har'_len]; omega))).toNat <
              lmj.length := by
            have hnorm : ar'[qw.toNat + j.toNat + 3]'(by rw [har'_len]; omega) =
                ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega) := by congr 1; omega
            rw [hlmj_len, hnorm]; c0_grind
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hj1 : (j + 1).toNat = j.toNat + 1 := by c0_grind
                rw [hj1]; omega
            · ftactic =>
                rename_i m_nxt lm_nxt hlm_nxt_eq _ hm_nxt
                unfocus_slice at hm_nxt
                have hj1 : (j + 1).toNat = j.toNat + 1 := by c0_grind
                have har'_j : (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat <
                    2 * h.max_vars.toNat := by flist; exact hl_nat_lt
                have hnj : ∀ t, j.toNat < t → t < csz.toNat →
                    ar'[qw.toNat + 3 + t]?.getD 0#32 ≠ ar'[qw.toNat + 3 + j.toNat]?.getD 0#32 := by
                  intro t ht1 ht2
                  rw [har'_eq.2 t (by omega), har'_eq.2 j.toNat (by omega)]
                  exact hnodup_qw j.toNat t ht1 (by omega)
                have hlm_eq' : lm_nxt =
                    lmj.set (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat
                      ((lmj[(ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat]?.getD 0#8) &&&
                        ~~~2#8) := by
                  have hidx_eq : (ar'[qw.toNat + j.toNat + 3]'(by rw [har'_len]; omega)).toNat =
                      (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat := by
                    flist; congr 1; congr 1; omega
                  have hbv8 : ∀ x : BitVec 8,
                      BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 253#32) = x &&& ~~~2#8 := by
                    intro x; c0_bv_bit_grind
                  rw [hlm_nxt_eq]; simp only [hidx_eq, hbv8]; congr 2; flist
                refine ⟨lm_nxt, by rw [hj1]; omega, ?_, by
                  dsimp only [FMem, filterLens, arrSetLens, ArrVals.set, id] at hm_nxt ⊢
                  framecalc using hm_nxt⟩
                rw [hj1, hlm_eq']; exact lmBit2ClrInv_step hlmj hj_lt har'_j hnj
      · ftactic =>
          have hdone : j.toNat = csz.toNat := by omega
          rw [hdone] at hlmj; rw [lmBit2ClrInv_done hlm_len hlm2 hlmj] at hmj_u
          exact hmj_u

private theorem filter_mark_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {F_cur : List (List Nat)} {ar sb : List (BitVec 32)} {qw csz nrow_off : BitVec 32}
    {mp : Mem 64} {step : Nat} {kPost : Tup Val [i32, i32, i32, i32] → Expr Val Cont [i32]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 step sb ar)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (hmp : FMem hp h vs vs.lit_mark ar sb R mp)
    (hkPost : ∀ (min_l min_d fc k : BitVec 32) (lm : List (BitVec 8)) (m' : Mem 64),
      k.toNat ≤ csz.toNat →
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm →
      (fc = 1#32 → k.toNat = csz.toNat) →
      (min_l ≠ 0xFFFFFFFF#32 → min_l.toNat < 2 * h.cur_vars.toNat) →
      FMem hp h vs lm ar sb R m' →
      wp Γ Q X (kPost (min_l, min_d, fc, k, ())) m') :
    wp Γ Q X (filterMarkLoopSub h.arena h.lit_mark h.repr qw csz kPost) mp := by
  unfold filterMarkLoopSub
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  have hwf := ha.refs_wf qw.toNat hqw_ref
  have har_eq := filterArInv_clause_eq ha har_le har_inv hqw_ref
  have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
  fwhile_brk_state
    (projB := (id : Tup Val [i32, i32, i32, i32] → _))
    (invB := fun (ml, _, fc, k, _) m' => ∃ lm, k.toNat ≤ csz.toNat ∧
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm ∧ (fc = 1#32 → k.toNat = csz.toNat) ∧
      (ml ≠ 0xFFFFFFFF#32 → ml.toNat < 2 * h.cur_vars.toNat) ∧
      FMem hp h vs lm ar sb R m')
    (projL := (id : Tup Val [i32, i32, i32, i32] → _))
    (μ := fun (_, _, _, k, _) => csz.toNat - k.toNat)
    (invL := fun (ml, _, fc, k, _) m' => ∃ lm, k.toNat ≤ csz.toNat ∧ fc.toNat ≤ 1 ∧
      (ml ≠ 0xFFFFFFFF#32 → ml.toNat < 2 * h.cur_vars.toNat) ∧
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm ∧
      FMem hp h vs lm ar sb R m')
  · rename_i m' lm hk_le hlm hfc_ok hml_ok hm'
    rcases bst with ⟨ml, md, fc, k, ⟨⟩⟩
    dsimp only [id] at *
    exact hkPost ml md fc k lm m' hk_le hlm hfc_ok hml_ok hm'
  · rename_i m' hB hL lm hk_le hfc_le hml_lt hlm hm'
    rcases st with ⟨ml, md, fc, k, ⟨⟩⟩
    dsimp only [id] at *
    have hm'_u := hm'
    dsimp only [FMem] at hm'
    focus_slice [.arena, .lit_mark, .repr] at hm'
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < csz.toNat := hc
          have hlm_cur_len : lm.length = 2 * h.max_vars.toNat := hlm.1
          have hk_idx : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat =
              qw.toNat + 3 + k.toNat := by c0_grind
          have hk_ar : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat <
              ar.length := by rw [har_cur_len, hk_idx]; omega
          let l := ar[qw.toNat + 3 + k.toNat]'(by rw [har_cur_len]; omega)
          have hl_get : ar[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat] = l := by
            simp [l, hk_idx]
          have hl_norm : l = ar[qw.toNat + k.toNat + 3]'(by rw [har_cur_len]; omega) := by
            dsimp only [l]; congr 1; omega
          have hl_eq : l = vs.arena[qw.toNat + 3 + k.toNat]'(by rw [har_len]; omega) := by
            have := har_eq.2 k.toNat (by omega); flist at this; exact Option.some.inj this
          have hl_lt_cv : l.toNat < 2 * h.cur_vars.toNat := by
            have hl' := ha.lits_lt qw.toNat hqw_ref hqw_garb _
              (filter_arena_lit_mem har_len har_le ha hqw_ref (j := k.toNat) (by omega))
            flist at hl'; rwa [← hl_eq] at hl'
          have hl_lt_mv : l.toNat < 2 * h.max_vars.toNat := by omega
          have hk1 : (k + 1).toNat = k.toNat + 1 := by c0_grind
          sym =>
            fsteps_nogrp
            · ftactic =>
                fjoin! (fun (ml', md', fc', _) m'' => ∃ lm', fc'.toNat ≤ 1 ∧
                  (ml' ≠ 0xFFFFFFFF#32 → ml'.toNat < 2 * h.cur_vars.toNat) ∧
                  LmBit2Inv h ar vs.lit_mark qw.toNat 0 (k.toNat + 1) lm' ∧
                  FMem hp h vs lm' ar sb R m'')
                · rename_i m'' lm' hfc' hml' hlm' hm''
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hk1]; omega
                    · ftactic =>
                        exact ⟨lm', by rw [hk1]; omega, hfc', hml', by rw [hk1]; exact hlm', hm''⟩
                · have hl_lm : (BitVec.setWidth 64
                      (ar[qw.toNat + k.toNat + 3]'(by rw [har_cur_len]; omega))).toNat <
                      lm.length := by
                    rw [← hl_norm, hlm_cur_len]; c0_grind
                  have har_idx_eq : ar[qw.toNat + 3 + k.toNat]?.getD 0#32 = l := by flist; rfl
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hfc1_ne1 : fc + 1#32 ≠ 1#32 := by have := hc; c0_grind
                        exact ⟨lm, Nat.le_of_lt hk_lt, hlm, fun h1 => absurd h1 hfc1_ne1, hml_lt,
                          hm'_u⟩
                    · ftactic =>
                        have hlk_lt : l.toNat < lm.length := by
                          rw [hlm_cur_len]; exact hl_lt_mv
                        have hnz : (BitVec.setWidth 32 (lm[l.toNat]'hlk_lt) &&& 1#32) ≠ 0#32 := by
                          have h0 : (BitVec.setWidth 32 lm[(ar[qw.toNat + k.toNat + 3]'(by
                              rw [har_cur_len]; omega)).toNat] &&& 1#32) ≠ 0#32 := by assumption
                          simpa only [← hl_norm] using h0
                        have hb0_ne : (lm[l.toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 := by
                          flist; intro hz; apply hnz
                          have : BitVec.setWidth 32 (lm[l.toNat]'hlk_lt) &&& 1#32 =
                              BitVec.setWidth 32 ((lm[l.toNat]'hlk_lt) &&& 1#8) := by
                            c0_bv_bit_grind
                          rw [this, hz]; rfl
                        have hlm0_b0 : (vs.lit_mark[(ar[qw.toNat + 3 + k.toNat]?.getD
                            0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 := by
                          rw [har_idx_eq, ← lmBit2Inv_preserves_bit0 hlm hl_lt_mv]; exact hb0_ne
                        have hfc1_le : (fc + 1#32).toNat ≤ 1 := by
                          have : fc.toNat + 1 ≤ 1 := hc; c0_grind
                        exact ⟨lm, hfc1_le, hml_lt, lmBit2Inv_skip hlm hlm0_b0, hm'_u⟩
                    · ftactic =>
                        have hlk_lt : l.toNat < lm.length := by
                          rw [hlm_cur_len]; exact hl_lt_mv
                        have hb0_u32 :
                            (BitVec.setWidth 32 (lm[l.toNat]'hlk_lt) &&& 1#32) = 0#32 := by
                          have h0 : (BitVec.setWidth 32 lm[(ar[qw.toNat + k.toNat + 3]'(by
                              rw [har_cur_len]; omega)).toNat] &&& 1#32) = 0#32 := hc
                          simpa only [← hl_norm] using h0
                        have hb0_lm : (lm[l.toNat]?.getD 0#8 &&& 1#8) = 0#8 := by
                          flist; exact filter_bv8_bit0_zero_of_u32 hb0_u32
                        have hlm0_b0 : (vs.lit_mark[(ar[qw.toNat + 3 + k.toNat]?.getD
                            0#32).toNat]?.getD 0#8 &&& 1#8) = 0#8 := by
                          rw [har_idx_eq, ← lmBit2Inv_preserves_bit0 hlm hl_lt_mv]; exact hb0_lm
                        have hl_rp : (BitVec.setWidth 64 ar[qw.toNat + k.toNat + 3]).toNat <
                            vs.repr.length := by rw [← hl_norm, hrp_len]; c0_grind
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              clear hm'
                              rename_i m_or lm_or hlm_or_eq _ hm_or
                              unfocus_slice at hm_or
                              have hlm_or_inv : LmBit2Inv h ar vs.lit_mark qw.toNat 0
                                  (k.toNat + 1) lm_or := by
                                have hk_lt_mv : (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat <
                                    2 * h.max_vars.toNat := by rw [har_idx_eq]; exact hl_lt_mv
                                have hidx_eq : (ar[qw.toNat + k.toNat + 3]'(by
                                    rw [har_cur_len]; omega)).toNat =
                                    (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat := by
                                  rw [← hl_norm, har_idx_eq]
                                have hbv8 : ∀ x : BitVec 8,
                                    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 2#32) =
                                      x ||| 2#8 := by intro x; c0_bv_bit_grind
                                have hlm_eq' : lm_or =
                                    lm.set (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat
                                      ((lm[(ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat]?.getD
                                        0#8) ||| 2#8) := by
                                  rw [hlm_or_eq]; simp only [hidx_eq, hbv8]; congr 2; flist
                                rw [hlm_eq']; exact lmBit2Inv_or2 hlm hk_lt_mv hlm0_b0
                              fjoin_same (fun (ml', md', _) =>
                                ml' ≠ 0xFFFFFFFF#32 → ml'.toNat < 2 * h.cur_vars.toNat)
                              · rename_i hml'
                                exact ⟨lm_or, hfc_le, hml', hlm_or_inv, by
                                  dsimp only [FMem, filterLens, arrSetLens, ArrVals.set, id]
                                    at hm_or ⊢
                                  framecalc using hm_or⟩
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic => intro _; rw [← hl_norm]; exact hl_lt_cv
                                  · ftactic => intro _; rw [← hl_norm]; exact hl_lt_cv
                                  · ftactic => exact hml_lt
      · ftactic =>
          exact ⟨lm, hk_le, hlm, fun _ => (by omega : k.toNat = csz.toNat), hml_lt, hm'_u⟩
  · fjump
    exact ⟨vs.lit_mark, Nat.zero_le _, Nat.zero_le _, fun hne => absurd rfl hne,
      lmBit2Inv_init hlm_len hlm2, hmp⟩

private theorem filter_match_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {row_off nrow_off par_off cur_qn best_lit nq qi min_l qw csz : BitVec 32}
    {tk2 qoff endM : BitVec 64} {F_cur : List (List Nat)} {step : Nat}
    {ar sb : List (BitVec 32)} {lm : List (BitVec 8)} {mp : Mem 64}
    {Jclr : Cont [i32, i64]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat)
    (hqi_lt : qi.toNat < cur_qn.toNat)
    (hsb_cur_len : sb.length = h.scratch_cap.toNat)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar)
    (hlm_inv : LmBit2Inv h ar vs.lit_mark qw.toNat 0 csz.toNat lm)
    (hlm1_r : (vs.lit_mark[(vs.scratch_buf[step - 1]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8)
    (hmin_lt : min_l.toNat < 2 * h.cur_vars.toNat)
    (hqw_orig : qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hqw_sz3 : 3 ≤ arenaClauseSize vs.arena qw.toNat)
    (hqw_sz5 : arenaClauseSize vs.arena qw.toNat ≤ 5)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    {res : List Nat} (hres_lt : ∀ x ∈ res, x < 2 * h.cur_vars.toNat)
    (hres_nd : (res.map (· / 2)).Nodup)
    (hok_old : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      (vs.scratch_buf[step - 1]?.getD 0#32).toNat qw res)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res)))
    (hres_perm : res.Perm ((arenaClauseLits vs.arena qw.toNat).filter
      (· != (vs.scratch_buf[step - 1]?.getD 0#32).toNat)))
    (hlits_perm : (arenaClauseLits vs.arena qw.toNat).Perm
      ((vs.scratch_buf[step - 1]?.getD 0#32).toNat :: res))
    (hqoff_nat : qoff.toNat = watchOff vs.watch_vec min_l.toNat)
    (hqend_nat :
      endM.toNat = watchOff vs.watch_vec min_l.toNat + watchSize vs.watch_vec min_l.toNat)
    (hmp : FMem hp h vs lm ar sb R mp)
    (hJclr : ∀ (nq' : BitVec 32) (tk' : BitVec 64) (ar' sb' : List (BitVec 32)) (m' : Mem 64),
      nq'.toNat ≤ par_off.toNat - nrow_off.toNat → FilterOutInv F_cur h vs step row_off.toNat
        nrow_off.toNat par_off.toNat cur_qn.toNat best_lit.toNat nq'.toNat sb' →
      FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' →
      FMem hp h vs lm ar' sb' R m' → Jclr (nq', tk', ()) m') :
    wp Γ Q X (filterMatchLoopSub hp nrow_off par_off best_lit h.watch_stk h.arena h.scratch_buf
      nq qi qw (Jclr, ()) qoff endM tk2) mp := by
  unfold filterMatchLoopSub
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
  have hlm_cur_len : lm.length = 2 * h.max_vars.toNat := hlm_inv.1
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hwcap_lt := hhb.wcap_lt; have hwlen_le := hhb.wlen_le
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  have hsc_lt := hhb.scratch_cap_lt
  unfold dimacsBound at har_lt hwcap_lt hmv_lt hsc_lt
  have hbd := hw.layout.bounds min_l.toNat hmin_lt; have hsl := hw.slices min_l.toNat hmin_lt
  have hcongr := filterArBvaq_congr har_le har_len ha hnd har_cur_len (filterArInv_congr_pt har_inv)
  have har_eq_qw := filterArInv_clause_eq ha har_le har_inv hqw_ref
  have hqw_wf := ha.refs_wf qw.toNat hqw_ref
  have hlen_ml : ArrLensOk h factorMatchLargeArrs ((vs.set .lit_mark lm).set .arena ar) :=
    arrLensOk_subset (by decide)
      (arrLensOk_set (arrLensOk_set hlen .lit_mark lm hlm_cur_len) .arena ar har_cur_len)
  have hqw_ref_ar : qw.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := hcongr.1 ▸ hqw_ref
  have hqw_garb_ar : arenaClauseGarb ar qw.toNat = false :=
    (hcongr.2.1 qw.toNat hqw_ref).1 ▸ hqw_garb
  have hqw_sz_ar : arenaClauseSize ar qw.toNat = res.length + 1 := by
    rw [(hcongr.2.1 qw.toNat hqw_ref).2.1]
    have hl_len := arenaClauseLits_length (ar := vs.arena) (r := qw.toNat) (by omega)
    have hp_l := hlits_perm.length_eq; simp only [List.length_cons] at hp_l; omega
  have hres_nodup : res.Nodup := filter_nodup_of_map hres_nd
  have hlm_sub_res : ∀ l < 2 * h.cur_vars.toNat,
      (((vs.set .lit_mark lm).set .arena ar).lit_mark[l]?.getD 0#8 &&& 2#8) ≠ 0#8 → l ∈ res := by
    intro l hl hl_b2; dsimp only [ArrVals.set] at hl_b2
    have hl_mv : l < 2 * h.max_vars.toNat := by omega
    obtain ⟨k, _, hk_lt, hk_eq, hb0⟩ := (hlm_inv.2.2 l hl_mv).mp hl_b2
    have hk_vs : (vs.arena[qw.toNat + 3 + k]?.getD 0#32).toNat = l := by
      rw [← hk_eq]; congr 2; exact (har_eq_qw.2 k (hcsz_eq ▸ hk_lt)).symm
    have hmem_qw : l ∈ arenaClauseLits vs.arena qw.toNat := by
      rw [← hk_vs]; exact filter_arena_lit_mem har_len har_le ha hqw_ref (hcsz_eq ▸ hk_lt)
    have hne_f : l ≠ (vs.scratch_buf[step - 1]?.getD 0#32).toNat :=
      fun heq => hlm1_r (heq ▸ hb0)
    exact hres_perm.symm.subset (List.mem_filter.mpr ⟨hmem_qw, bne_iff_ne.mpr hne_f⟩)
  fwhile_brk_state
    (projB := (id : Tup Val [i32, i64, i64] → _))
    (invB := fun (nq', tk', _, _) m' => ∃ ar' sb', nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
      FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat cur_qn.toNat
        best_lit.toNat nq'.toNat sb' ∧ FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' ∧
      FMem hp h vs lm ar' sb' R m')
    (projL := (id : Tup Val [i64, i64] → _))
    (μ := fun (_, qp, _) => endM.toNat - qp.toNat)
    (invL := fun (_, qp, _) => watchOff vs.watch_vec min_l.toNat ≤ qp.toNat ∧
      qp.toNat ≤ endM.toNat ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        min_l.toNat qp.toNat (endM.toNat - qp.toNat))
  · rename_i m' ar' sb' hnq' ho' ha' hm'
    rcases bst with ⟨nq', tk', qp', ⟨⟩⟩
    dsimp only [id] at *
    sym => fsteps_nogrp; · ftactic => exact hJclr nq' tk' ar' sb' m' hnq' ho' ha' hm'
  · rename_i hB hL hlo hhi hslice
    rcases st with ⟨tk_m, qp, ⟨⟩⟩
    dsimp only [id] at *
    have hws_lt : ∀ qp' : BitVec 64, qp'.toNat < endM.toNat →
        qp'.toNat < vs.watch_stk.length ∧ (qp' + 1).toNat = qp'.toNat + 1 := by
      intro qp' hlt; rw [hqend_nat] at hlt
      exact ⟨by rw [hws_len]; omega, by c0_grind⟩
    have hm_ws := hmp
    dsimp only [FMem] at hm_ws
    focus_slice .watch_stk at hm_ws
    sym =>
      fsteps_nogrp
      · ftactic =>
          obtain ⟨_, hqp1⟩ := hws_lt qp (by assumption)
          rw [hqp1]; omega
      · ftactic =>
          have hqp_lt : qp.toNat < endM.toNat := by assumption
          obtain ⟨hqp_ws, hqp1⟩ := hws_lt qp hqp_lt
          have hstep := filter_bin_slice_step hslice hqp_lt hqp_ws
          exact ⟨rfl, by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hstep.1⟩
      · ftactic =>
          obtain ⟨_, hqp1⟩ := hws_lt qp (by assumption)
          rw [hqp1]; omega
      · ftactic =>
          have hqp_lt : qp.toNat < endM.toNat := by assumption
          obtain ⟨hqp_ws, hqp1⟩ := hws_lt qp hqp_lt
          have hocc := filter_occ_slice_info hslice hqp_lt hqp_ws (by simpa using (by assumption :
            (vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32))
          exact ⟨rfl, by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hocc.2⟩
      · ftactic =>
          clear hm_ws
          have hqp_lt : qp.toNat < endM.toNat := by assumption
          obtain ⟨hqp_ws, hqp1⟩ := hws_lt qp hqp_lt
          have hocc := filter_occ_slice_info hslice hqp_lt hqp_ws (by simpa using (by assumption :
            (vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32))
          have hdr_ref_ar : vs.watch_stk[qp.toNat].toNat ∈
              arenaClauseRefs ar h.arena_len.toNat := hcongr.1 ▸ hocc.1
          have hm_ml := hmp; unfold FMem at hm_ml; rw [wsAt_eq_arrSet] at hm_ml
          refine wp_call_of_spec _ _ (hMatch _ _ _ _ ?_)
          dsimp only [factorMatchLargeSpec, vals, Arg.val]
          refine ⟨F_cur, h, ((vs.set .lit_mark lm).set .arena ar), res, _, hhb.max_vars_lt, hcv_le,
            hhb.arena_cap_lt, har_le, hlen_ml, hcongr.2.2.1, hcongr.2.2.2, hqw_ref_ar,
            hqw_garb_ar, hdr_ref_ar, hres_nodup, hres_lt, hqw_sz_ar, hlm_sub_res,
            by framecalc using hm_ml, fun r hr => ?_⟩
          cases r
          · simp at hr; sym =>
              fsteps_nogrp
              · ftactic => rw [hqp1]; omega
              · ftactic =>
                  exact ⟨rfl, by rw [hqp1]; omega, by rw [hqp1]; omega,
                    by rw [hqp1]; exact hocc.2⟩
          · obtain ⟨hdr_g_ar, hdr_nbvaq_ar, hdr_sz_ar, hbl_mem_ar, hdr_perm_ar, hdr_filt_ar,
              hdr_ent_ar⟩ := hr rfl
            have hdr_wf := ha.refs_wf _ hocc.1
            have hdr_lt_cap : vs.watch_stk[qp.toNat].toNat < h.arena_cap.toNat := by omega
            have hdr_ar_len : (BitVec.setWidth 64 vs.watch_stk[qp.toNat]).toNat <
                ar.length := by rw [har_cur_len]; c0_grind
            have hno_nq_lt : (BitVec.setWidth 64 (nrow_off + nq)).toNat < sb.length := by
              rw [hsb_cur_len]; c0_grind
            have hpo_nq_lt : (BitVec.setWidth 64 (par_off + nq)).toNat < sb.length + 1 := by
              rw [hsb_cur_len]; c0_grind
            have hm_st := hmp
            dsimp only [FMem] at hm_st
            focus_slice [.arena, .scratch_buf] at hm_st
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i _ ar' har'_eq _ _ _ sb1 hsb1_eq _ _ _ sb2 hsb2_eq _ hm_ok
                  unfocus_slice at hm_ok
                  let dr := vs.watch_stk[qp.toNat]
                  have hdr_bin0 : (dr &&& 0x80000000#32) = 0#32 := by simpa using (by assumption :
                    (vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32)
                  have hdr_nbvaq : (ar[dr.toNat]'(by rw [har_cur_len]; exact hdr_lt_cap) &&&
                      0x02000000#32) = 0#32 := by
                    dsimp only [ArrVals.set] at hdr_nbvaq_ar
                    flist at hdr_nbvaq_ar; exact hdr_nbvaq_ar
                  have hdr_eq_vs := hcongr.2.1 dr.toNat hocc.1
                  have hqw_eq_vs := hcongr.2.1 qw.toNat hqw_ref
                  have hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat
                      vs.arena best_lit.toNat dr res := by
                    dsimp only [FactorRowEntryOk]; rw [ite_eq_right (fun h => h hdr_bin0)]
                    dsimp only [ArrVals.set] at hdr_g_ar hdr_sz_ar hbl_mem_ar
                    dsimp only [ArrVals.set] at hdr_perm_ar hdr_filt_ar
                    dsimp only [dr]
                    refine ⟨hocc.1, hdr_eq_vs.1 ▸ hdr_g_ar, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [← hdr_eq_vs.2.1, hdr_sz_ar, hqw_eq_vs.2.1]; exact hqw_sz3
                    · rw [← hdr_eq_vs.2.1, hdr_sz_ar, hqw_eq_vs.2.1]; exact hqw_sz5
                    · rw [← hdr_eq_vs.2.2]; exact hbl_mem_ar
                    · rw [← hdr_eq_vs.2.2]; exact hdr_filt_ar
                    · rw [← hdr_eq_vs.2.2]; exact hdr_perm_ar
                  have hnq1 : (nq + 1).toNat = nq.toNat + 1 := by c0_grind
                  have hqi_bv : BitVec.ofNat 32 qi.toNat = qi := BitVec.eq_of_toNat_eq (by simp)
                  have hho_push := filterOutInv_push hout hno_po hpo_fit hnq_lt hqi_lt
                    qi.isLt (nw := dr) hres_lt hres_nd (hqw_orig ▸ hok_old) hok_new
                    (fun t ht => hent_prev t (by omega)) hdr_ent_ar
                  have hha_push := filterArInv_push_large har_inv (par_off := par_off.toNat)
                    (par_idx := qi.toNat) (by omega) (by omega) hdr_bin0 hocc.1 hdr_lt_cap
                    hdr_nbvaq
                  have hno_add : (nrow_off + nq).toNat = nrow_off.toNat + nq.toNat := by c0_grind
                  have hpo_add : (par_off + nq).toNat = par_off.toNat + nq.toNat := by c0_grind
                  have hsb2_eq' : sb2 = (sb.set (nrow_off.toNat + nq.toNat) dr).set
                      (par_off.toNat + nq.toNat) (BitVec.ofNat 32 qi.toNat) := by
                    simpa only [hno_add, hpo_add, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by omega : nrow_off.toNat + nq.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : par_off.toNat + nq.toNat < 2 ^ 64)]
                      using (hsb2_eq.trans (by rw [hsb1_eq, hqi_bv]))
                  have har'_eq' : ar' = ar.set dr.toNat
                      ((ar[dr.toNat]'(by rw [har_cur_len]; exact hdr_lt_cap)) ||| 0x02000000#32) :=
                    by simpa only [BitVec.toNat_setWidth,
                         Nat.mod_eq_of_lt (by omega : dr.toNat < 2 ^ 64)] using har'_eq
                  exact ⟨ar', sb2, by rw [hnq1]; omega, by rw [hnq1, hsb2_eq']; exact hho_push,
                    by rw [hnq1, hsb2_eq', har'_eq']; exact hha_push.2, by
                      dsimp only [FMem, filterLens, arrSetLens, ArrVals.set, id] at hm_ok ⊢
                      framecalc using hm_ok⟩
      · ftactic =>
          exact ⟨ar, sb, Nat.le_of_lt hnq_lt, hout, har_inv, hmp⟩
  · fjump
    exact ⟨rfl, by rw [hqoff_nat]; omega, by rw [hqoff_nat, hqend_nat]; omega,
      by rw [hqoff_nat, hqend_nat, Nat.add_sub_cancel_left]; exact hsl⟩

public theorem kissat_factor_filter_row_wp {Γ : Env}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    (hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec) :
    ∀ a m Q X, factorFilterRowSpec a m Q X →
      Func.wp Γ kissat_factor_filter_row_body a m Q X := by
  rintro ⟨hp, row_off, nrow_off, par_off, cur_qn, best_lit, ⟨⟩⟩ m Q X hPre
  rcases hPre with ⟨F_cur, h, vs, step, bump, R, hhb, hlen, ha, hw, hnd, hl0, hdm, hscap,
    hs1, hslt, hro, hcqn, hnro, hno_po, hpo_fit, hbest, hmat, hlm2, hlm1, hm, hQ⟩
  dsimp only [Func.wp, kissat_factor_filter_row_body, vals]
  have hm0 := fMem_of_arrSet hm; clear hm
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hsc_lt := hhb.scratch_cap_lt; have hmv_lt := hhb.max_vars_lt
  have hwcap_lt := hhb.wcap_lt; have har_cap_lt := hhb.arena_cap_lt
  unfold dimacsBound at hsc_lt hmv_lt hwcap_lt har_cap_lt
  have hcv_le := hhb.cur_vars_le; have hwlen_le := hhb.wlen_le; have har_len_le := hhb.arena_len_le
  dsimp only [FMem] at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        fcall! hClines; sym =>
          fsteps_nogrp
          · ftactic =>
              floop_inv
                (inv := fun (nq, qi, tk, _) mp => ∃ ar sb,
                  qi.toNat ≤ cur_qn.toNat ∧
                  nq.toNat ≤ par_off.toNat - nrow_off.toNat ∧
                  FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
                    cur_qn.toNat best_lit.toNat nq.toNat sb ∧
                  FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar ∧
                  FMem hp h vs vs.lit_mark ar sb R mp)
                (μ := fun (_, qi, _, _) => cur_qn.toNat - qi.toNat)
              · fjump
                exact ⟨vs.arena, vs.scratch_buf, Nat.zero_le _, Nat.zero_le _,
                  filterOutInv_init hsb_len, filterArInv_init har_len hsb_len (by omega), hm0⟩
              · rename_i J mp ih ar sb hqi_le hnq_le hout har_inv hmp
                fjoin0! (fun m' => m' = mp)
                · fsplit_wp (filter_cleanup_wp hhb hlen hno_po hpo_fit hnq_le hout har_inv hmp
                    (fun ant' m'' hm'' => hQ nq sb ant' m'' hout.1 hnq_le hout.2.2.1
                      hout.2.2.2 (fMem_to_arrSet hm'')))
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hqi_lt : qi.toNat < cur_qn.toNat := by assumption
                        have hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat := hc
                        have hsb_cur_len : sb.length = h.scratch_cap.toNat := hout.1
                        have hm_r := hmat.2.2.2.2.2 (step - 1) (by omega)
                        have hro_qi : (row_off + qi).toNat = row_off.toNat + qi.toNat := by c0_grind
                        have hro_qi_lt : (BitVec.setWidth 64 (row_off + qi)).toNat < sb.length := by
                          rw [hsb_cur_len]; c0_grind
                        have hmp_sb := hmp; dsimp only [FMem] at hmp_sb
                        focus_slice .scratch_buf at hmp_sb
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              clear hmp_sb
                              fjoin! (fun (nq', tk', _) m'' => ∃ ar' sb',
                                nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
                                FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat
                                  par_off.toNat cur_qn.toNat best_lit.toNat nq'.toNat sb' ∧
                                FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' ∧
                                FMem hp h vs vs.lit_mark ar' sb' R m'')
                              · rename_i m'' ar' sb' hnq' ho' ha' hm'
                                have hqi1 : (qi + 1).toNat = qi.toNat + 1 := by c0_grind
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hqi1]; omega
                                  · ftactic =>
                                      exact ⟨ar', sb', by rw [hqi1]; omega, hnq', ho', ha', hm'⟩
                              · rename_i Jstep hJstep
                                have hro_bound : row_off.toNat + qi.toNat < nrow_off.toNat := by
                                  rw [← hro, ← hcqn] at hm_r; omega
                                have hqw_orig : sb[row_off.toNat + qi.toNat] =
                                    vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 := by
                                  have hp_eq := hout.2.2.1 (row_off.toNat + qi.toNat)
                                    (by omega) (by omega) (by omega)
                                  flist at hp_eq ⊢; exact Option.some.inj hp_eq
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hbin_flg :
                                          (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&&
                                            0x80000000#32) ≠ 0#32 := by
                                        rw [← hqw_orig]; exact hc
                                      obtain ⟨res, _, _, hok_old, hent_prev, _⟩ :=
                                        hm_r.2.2.2.2.2 qi.toNat (hcqn ▸ hqi_lt)
                                      rw [← hro] at hok_old
                                      dsimp only [FactorRowEntryOk] at hok_old
                                      rw [ite_eq_left hbin_flg] at hok_old
                                      rcases hok_old with ⟨hq_lt, hres_eq, hent_q⟩
                                      let q := sb[row_off.toNat + qi.toNat] &&& 2147483647#32
                                      have hq_lt' : q.toNat < 2 * h.cur_vars.toNat := by
                                        dsimp only [q]; rw [hqw_orig]; exact hq_lt
                                      have hq_shl :
                                          (BitVec.setWidth 64 q <<<
                                            BitVec.signExtend 64 1#32).toNat = 2 * q.toNat := by
                                        change (BitVec.setWidth 64 q <<< 1#64).toNat = _
                                        c0_grind
                                      have hq_wv0 :
                                          (BitVec.setWidth 64 q <<<
                                            BitVec.signExtend 64 1#32).toNat <
                                            vs.watch_vec.length := by
                                        rw [hq_shl, hwv_len]; omega
                                      have hq_wv1 :
                                          (BitVec.setWidth 64 q <<<
                                            BitVec.signExtend 64 1#32 + 1#64).toNat <
                                            vs.watch_vec.length := by
                                        rw [BitVec.toNat_add, hq_shl, hwv_len,
                                          show (1#64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]; omega
                                      have hq_rp : (BitVec.setWidth 64 q).toNat <
                                          vs.repr.length := by
                                        rw [hrp_len]; c0_grind
                                      have hmp_br := hmp; dsimp only [FMem] at hmp_br
                                      focus_slice [.watch_vec, .repr] at hmp_br
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            fcall! hClines; sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  clear hmp_br
                                                  let qNat :=
                                                    sb[row_off.toNat + qi.toNat].toNat % 2 ^ 31
                                                  have hqNat_eq : qNat = q.toNat := by
                                                    dsimp only [qNat, q]; c0_grind
                                                  have hq_lt_cv : qNat < 2 * h.cur_vars.toNat :=
                                                    hqNat_eq ▸ hq_lt'
                                                  have hq_bd := hw.layout.bounds qNat hq_lt_cv
                                                  have hq0 : (BitVec.setWidth 64
                                                      (vs.watch_vec[2 * qNat]'(by
                                                        rw [hwv_len]; omega))).toNat =
                                                      watchOff vs.watch_vec qNat := by
                                                    unfold watchOff; flist; c0_grind
                                                  have hq1 : (BitVec.setWidth 64
                                                      (vs.watch_vec[2 * qNat + 1]'(by
                                                        rw [hwv_len]; omega))).toNat =
                                                      watchSize vs.watch_vec qNat := by
                                                    unfold watchSize; flist; c0_grind
                                                  have hqe : (BitVec.setWidth 64
                                                      (vs.watch_vec[2 * qNat]'(by
                                                        rw [hwv_len]; omega)) +
                                                      BitVec.setWidth 64
                                                      (vs.watch_vec[2 * qNat + 1]'(by
                                                        rw [hwv_len]; omega))).toNat =
                                                      watchOff vs.watch_vec qNat +
                                                        watchSize vs.watch_vec qNat := by
                                                    rw [BitVec.toNat_add, hq0, hq1,
                                                      Nat.mod_eq_of_lt (by omega)]
                                                  have hqNat_orig : qNat =
                                                      ((vs.scratch_buf[row_off.toNat +
                                                        qi.toNat]?.getD 0#32) &&&
                                                        0x7FFFFFFF#32).toNat := by
                                                    rw [hqNat_eq]; dsimp only [q]; rw [hqw_orig]
                                                  fsplit_wp (filter_bin_wp hhb hlen hw hno_po
                                                    hpo_fit hnq_lt hqi_lt hsb_cur_len hout har_inv
                                                    hqw_orig hbin_flg hq_lt
                                                    (fun t ht => hres_eq ▸ hent_prev t (by omega))
                                                    hent_q
                                                    (hq0.trans (congrArg (watchOff vs.watch_vec)
                                                      hqNat_orig))
                                                    (hqe.trans (congrArg (fun k =>
                                                      watchOff vs.watch_vec k +
                                                        watchSize vs.watch_vec k) hqNat_orig))
                                                    hmp)
                                                  intro nq' sb' m' hnq' ho' ha' hm'
                                                  exact hJstep (nq', _, ()) m'
                                                    ⟨ar, sb', hnq', ho', ha', hm'⟩
                                  · ftactic =>
                                      have hbin0 : (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD
                                          0#32 &&& 0x80000000#32) = 0#32 := by
                                        rw [← hqw_orig]; exact hc
                                      obtain ⟨res, hres_lt, hres_nd, hok_old, hent_prev, _⟩ :=
                                        hm_r.2.2.2.2.2 qi.toNat (hcqn ▸ hqi_lt)
                                      rw [← hro] at hok_old; have hok_old_r := hok_old
                                      dsimp only [FactorRowEntryOk] at hok_old
                                      rw [ite_eq_right (fun h => h hbin0)] at hok_old
                                      rcases hok_old with ⟨hqw_ref, hqw_garb, hsz3, hsz5, _,
                                        hres_perm, hlits_perm⟩
                                      have hqw_ref' : sb[row_off.toNat + qi.toNat].toNat ∈
                                          arenaClauseRefs vs.arena h.arena_len.toNat :=
                                        hqw_orig ▸ hqw_ref
                                      have hqw_garb' : arenaClauseGarb vs.arena
                                          sb[row_off.toNat + qi.toNat].toNat = false :=
                                        hqw_orig ▸ hqw_garb
                                      have hwf := ha.refs_wf _ hqw_ref'
                                      have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
                                      have hqw2_lt : (BitVec.setWidth 64 sb[row_off.toNat +
                                          qi.toNat] + 2#64).toNat < ar.length := by
                                        rw [har_cur_len]; c0_grind
                                      have har_eq :=
                                        filterArInv_clause_eq ha har_len_le har_inv hqw_ref'
                                      have hcsz_eq :
                                          (ar[sb[row_off.toNat + qi.toNat].toNat + 2]).toNat =
                                            arenaClauseSize vs.arena
                                              sb[row_off.toNat + qi.toNat].toNat := by
                                        unfold arenaClauseSize; rw [← har_eq.1]; flist
                                      have hlm1_step : (vs.lit_mark[(vs.scratch_buf[step - 1]?.getD
                                          0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 :=
                                        hlm1 (step - 1) (by omega)
                                      have hmp_ar := hmp; dsimp only [FMem] at hmp_ar
                                      focus_slice .arena at hmp_ar
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            clear hmp_ar
                                            fsplit_wp (filter_mark_loop_wp (step := nq.toNat)
                                              (nrow_off := nrow_off) hhb hlen ha hlm2 har_inv
                                              hqw_ref' hqw_garb' hcsz_eq hmp)
                                            intro ml md fc k lm m1 hk_le hlm1_k hfc1 hml_ok hm1
                                            dsimp only
                                            fjoin! (fun (nq', tk', _) m2 => ∃ ar' sb',
                                              nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
                                              FilterOutInv F_cur h vs step row_off.toNat
                                                nrow_off.toNat par_off.toNat cur_qn.toNat
                                                best_lit.toNat nq'.toNat sb' ∧
                                              FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' ∧
                                              LmBit2ClrInv h ar' vs.lit_mark
                                                sb[row_off.toNat + qi.toNat].toNat 0
                                                (ar[sb[row_off.toNat + qi.toNat].toNat + 2]).toNat
                                                lm ∧
                                              FMem hp h vs lm ar' sb' R m2)
                                            · rename_i m2 ar' sb' hnq' ho' ha' hlm_clr hm2
                                              fsplit_wp (filter_clr_lm_wp hhb hlen ha hnd hlm2
                                                hqw_ref' hqw_garb' hcsz_eq ha' hlm_clr hm2
                                                (fun mj hmj => hJstep (nq', tk', ()) mj
                                                  ⟨ar', sb', hnq', ho', ha', hmj⟩))
                                            · rename_i Jclr hJclr
                                              have hm1_wv := hm1; dsimp only [FMem] at hm1_wv
                                              focus_slice .watch_vec at hm1_wv
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hfc_eq : fc = 1#32 := by assumption
                                                    have hml_ne : ml ≠ 0xFFFFFFFF#32 := hc
                                                    have hml_cv := hml_ok hml_ne
                                                    have hshl1 : (BitVec.setWidth 64 ml <<<
                                                        BitVec.signExtend 64 1#32).toNat =
                                                        2 * ml.toNat := by
                                                      change (BitVec.setWidth 64 ml <<< 1#64).toNat
                                                        = _; c0_grind
                                                    have hml0_wv : (BitVec.setWidth 64 ml <<<
                                                        BitVec.signExtend 64 1#32).toNat <
                                                        vs.watch_vec.length := by
                                                      rw [hshl1, hwv_len]; omega
                                                    have hml1_wv : (BitVec.setWidth 64 ml <<<
                                                        BitVec.signExtend 64 1#32 + 1#64).toNat <
                                                        vs.watch_vec.length := by
                                                      rw [BitVec.toNat_add, hshl1, hwv_len,
                                                        show (1#64).toNat = 1 from rfl,
                                                        Nat.mod_eq_of_lt (by omega)]; omega
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          fcall! hClines; sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                clear hm1_wv
                                                                have hlm_full : LmBit2Inv h ar
                                                                    vs.lit_mark sb[row_off.toNat +
                                                                    qi.toNat].toNat 0
                                                                    (ar[sb[row_off.toNat +
                                                                      qi.toNat].toNat + 2]).toNat
                                                                    lm := hfc1 hfc_eq ▸ hlm1_k
                                                                have hml_bd :=
                                                                  hw.layout.bounds _ hml_cv
                                                                have hqoff_nat :
                                                                    (BitVec.setWidth 64
                                                                      (vs.watch_vec[2 * ml.toNat]'
                                                                        (by rw [hwv_len]; omega))
                                                                    ).toNat =
                                                                    watchOff vs.watch_vec
                                                                      ml.toNat := by
                                                                  unfold watchOff; flist; c0_grind
                                                                have hqsz_nat :
                                                                    (BitVec.setWidth 64
                                                                      (vs.watch_vec[2 * ml.toNat +
                                                                        1]'(by rw [hwv_len]; omega))
                                                                    ).toNat =
                                                                    watchSize vs.watch_vec
                                                                      ml.toNat := by
                                                                  unfold watchSize; flist; c0_grind
                                                                have hqend_nat :
                                                                    (BitVec.setWidth 64
                                                                      (vs.watch_vec[2 * ml.toNat]'
                                                                        (by rw [hwv_len]; omega)) +
                                                                     BitVec.setWidth 64
                                                                      (vs.watch_vec[2 * ml.toNat +
                                                                        1]'(by rw [hwv_len]; omega))
                                                                    ).toNat =
                                                                    watchOff vs.watch_vec ml.toNat +
                                                                      watchSize vs.watch_vec
                                                                        ml.toNat := by
                                                                  rw [BitVec.toNat_add, hqoff_nat,
                                                                    hqsz_nat,
                                                                    Nat.mod_eq_of_lt (by omega)]
                                                                fsplit_wp (filter_match_loop_wp
                                                                  hMatch hhb hlen ha hw hnd hno_po
                                                                  hpo_fit hnq_lt hqi_lt hsb_cur_len
                                                                  hout har_inv hlm_full hlm1_step
                                                                  hml_cv hqw_orig hqw_ref' hqw_garb'
                                                                  (hqw_orig ▸ hsz3)
                                                                  (hqw_orig ▸ hsz5) hcsz_eq hres_lt
                                                                  hres_nd (hqw_orig ▸ hok_old_r)
                                                                  (fun t ht => hent_prev t
                                                                    (by omega))
                                                                  (hqw_orig ▸ hres_perm)
                                                                  (hqw_orig ▸ hlits_perm) hqoff_nat
                                                                  hqend_nat hm1)
                                                                intro nq' tk' ar' sb' m2 hnq' ho'
                                                                  ha' hm2
                                                                have har'_eq :=
                                                                  filterArInv_clause_eq ha
                                                                    har_len_le ha' hqw_ref'
                                                                exact hJclr (nq', tk', ()) m2
                                                                  ⟨ar', sb', hnq', ho', ha',
                                                                   filter_clr_lm_transfer hlm1_k
                                                                     hk_le
                                                                     (fun t ht => har_eq.2 t
                                                                       (hcsz_eq ▸ ht))
                                                                     (fun t ht => har'_eq.2 t
                                                                       (hcsz_eq ▸ ht)), hm2⟩
                                                · ftactic =>
                                                    exact ⟨ar, sb, Nat.le_of_lt hnq_lt, hout,
                                                      har_inv,
                                                      lmBit2ClrInv_of_lmBit2Inv hlm1_k hk_le, hm1⟩
                                                · ftactic =>
                                                    exact ⟨ar, sb, Nat.le_of_lt hnq_lt, hout,
                                                      har_inv,
                                                      lmBit2ClrInv_of_lmBit2Inv hlm1_k hk_le, hm1⟩
                    · ftactic => rfl
                    · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Factor
