/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_pop_heap
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_next_decision_variable`
(`Proofs.Decide.kissat_next_decision_variable`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem nextDecVar_mem_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h nextDecVarArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
        array (t := i32) h.q_stamp vs.q_stamp) := by
  simp only [nextDecVarArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem nextDecVar_mem_unfold_sep (h : FullHdr) (vs : ArrVals) (P R : Mem 64 → Prop) :
    (P ⋆ ArrSet h nextDecVarArrs vs ⋆ R) =
      (P ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ R) := by
  rw [nextDecVar_mem_unfold]; simp only [sep_assoc]

private theorem nextDecVarHdr_eq_set_hl (h : FullHdr) (hl' : BitVec 64) :
    nextDecVarHdr h hl' h.q_search_idx h.q_search_stamp = h.set_heap_len hl' := by
  cases h; rfl

private theorem nextDecVarHdr_self (h : FullHdr) :
    nextDecVarHdr h h.heap_len h.q_search_idx h.q_search_stamp = h := by
  cases h; rfl

private theorem set_heap_len_self (h : FullHdr) : h.set_heap_len h.heap_len = h := by
  cases h; rfl

private theorem nextDecVarOk_upd_heap {h : FullHdr} {vs : ArrVals}
    (hok : NextDecVarOk h vs) (hl' : BitVec 64) {hp' ps' : List (BitVec 32)}
    (hhp : hp'.length = vs.heap.length) (hps : ps'.length = vs.pos.length) :
    NextDecVarOk (h.set_heap_len hl') { vs with heap := hp', pos := ps' } :=
  { cur_vars_lt := hok.cur_vars_lt
    values_le := hok.values_le
    flags_le := hok.flags_le
    heap_le := hhp ▸ hok.heap_le
    pos_le := hps ▸ hok.pos_le
    score_le := hok.score_le
    q_prev_le := hok.q_prev_le
    q_stamp_le := hok.q_stamp_le }

/-- Soundness proof of `kissat_next_decision_variable` against `nextDecVarSpec`. -/
public theorem kissat_next_decision_variable_wp (Γ : Env)
    (hPop : Γ.Has "kissat_pop_heap" popHeapSpec) :
    ∀ xs m Q X, nextDecVarSpec xs m Q X →
      Func.wp Γ kissat_next_decision_variable_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hm, hQ⟩
  rw [nextDecVar_mem_unfold_sep] at hm
  let St := BitVec 64 × List (BitVec 32) × List (BitVec 32)
  let FallbackInv : St → Mem 64 → Prop := fun (hl', hp', ps') m1 =>
    hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length ∧
    (Eq ((h.set_heap_len hl').At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.heap hp' ⋆
      array (t := i32) h.pos ps' ⋆ array64 h.score vs.score ⋆
      array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆ R) m1
  let FallbackMem (m1 : Mem 64) : Prop := ∃ st : St, FallbackInv st m1
  have hcv_lt : h.cur_vars.toNat < 2 ^ 32 := hok.cur_vars_lt
  have hvals_le : 2 * h.cur_vars.toNat ≤ vs.values.length := hok.values_le
  have hfl_le : h.cur_vars.toNat ≤ vs.flags.length := hok.flags_le
  have hhp_le : h.cur_vars.toNat ≤ vs.heap.length := hok.heap_le
  have hqp_le : h.cur_vars.toNat ≤ vs.q_prev.length := hok.q_prev_le
  have hqs_le : h.cur_vars.toNat ≤ vs.q_stamp.length := hok.q_stamp_le
  unfold Func.wp kissat_next_decision_variable_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_join0 FallbackMem ?_ ?_
      · rintro J m1 ⟨⟨hl', hp', ps'⟩, hhp', hps', hm1⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic => (
            refine wp_while_state_pure (fun v : BitVec 64 => (v, ()))
              (fun v => h.cur_vars.toNat - v.toNat) (fun v => v.toNat ≤ h.cur_vars.toNat) ?_ ?_
            · intro Jv hJv
              exact hJv 0#64 (by simp)
            · intro Jv v hv ih
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => (
                    have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                    refine wp_join0 (fun m2 => m1 = m2) ?_ ?_
                    · rintro Jinc m2 hm2
                      subst hm2
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => bv_omega
                        ftactic => bv_omega
                    · intro Jinc hJinc
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            have hsh : (v <<< (1 : Nat)).toNat = 2 * v.toNat :=
                              LeanQbe.T.bv64_shl1_toNat (by omega)
                            have hidx_lt : (v <<< (1 : Nat)).toNat / 1 < vs.values.length := by
                              rw [hsh]; omega
                            have hse : (vs.values[(v <<< (1 : Nat)).toNat / 1].signExtend 32) =
                                0#32 := by
                              simpa using (by assumption :
                                BitVec.signExtend 32
                                  vs.values[(v <<< (1 : Nat)).toNat / 1] = 0#32)
                            have hval0 : vs.values[2 * v.toNat]?.getD 0#8 = 0#8 := by
                              rw [← hsh, ← Nat.div_one (v <<< (1 : Nat)).toNat,
                                List.getElem?_eq_getElem hidx_lt, Option.getD_some]
                              exact bv8_sext32_eq0_of_eq0 hse
                            refine hQ hl' h.q_search_idx h.q_search_stamp hp' ps' v m1
                              hhp' hps' (.inr ⟨hv_lt, hval0⟩) ?_
                            rw [nextDecVarHdr_eq_set_hl,
                              ← ArrSet.congr_hdr (h := h) (h' := h.set_heap_len hl') rfl,
                              nextDecVar_mem_unfold_sep]
                            exact hm1)
                        · ftactic => rfl
                        · ftactic => rfl)
                · ftactic => (
                    refine hQ hl' h.q_search_idx h.q_search_stamp hp' ps' 0xFFFFFFFFFFFFFFFF#64 m1
                      hhp' hps' (.inl rfl) ?_
                    rw [nextDecVarHdr_eq_set_hl,
                      ← ArrSet.congr_hdr (h := h) (h' := h.set_heap_len hl') rfl,
                      nextDecVar_mem_unfold_sep]
                    exact hm1))
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic => (
              refine wp_while_break_state
                (fun st : St => (st.1, ())) FallbackInv
                (fun st : St => (st.1, ())) (fun st => st.1.toNat) FallbackInv
                ?_ ?_ ?_
              · intro B st m1 hst
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨st, hst⟩
              · intro B L ⟨hl', hp', ps'⟩ m1 hB hL ⟨hhp', hps', hm1⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hB (hl', hp', ps') m1 ⟨hhp', hps', hm1⟩
                  · ftactic => (
                      have hhl_pos : 0 < hl'.toNat := by
                        have hlt : BitVec.toNat 0#64 < hl'.toNat := by assumption
                        simpa using hlt
                      have hhl_le : hl'.toNat ≤ h.cur_vars.toNat := by assumption
                      have h0_lt : 0 < hp'.length := by omega
                      let top := hp'[0]
                      have htop_lt : top.toNat < h.cur_vars.toNat := by
                        have hngt : ¬h.cur_vars.toNat ≤ hp'[0 / 4].toNat % 2 ^ 64 := by assumption
                        change ¬h.cur_vars.toNat ≤ top.toNat % 2 ^ 64 at hngt
                        rw [Nat.mod_eq_of_lt (Nat.lt_trans top.isLt (by decide))] at hngt
                        exact Nat.lt_of_not_le hngt
                      refine wp_join0 (fun m2 => m1 = m2) ?_ ?_
                      · rintro Jpop m2 hm2
                        subst hm2
                        rw [Blocks.get_here]
                        refine wp_call_of_spec _ _ ?_
                        dsimp only [LeanQbe.T.vals, Arg.val]
                        apply hPop
                        refine ⟨h.set_heap_len hl', hp', ps', vs.score, _,
                          ⟨hcv_lt, hhp' ▸ hhp_le, hps' ▸ hok.pos_le, hok.score_le⟩,
                          by dsimp only [HeapMem]; framecalc, ?_⟩
                        intro r hl2 hp2 ps2 m2 _ hhl2 hhp2 hps2 hm2
                        have hhl2_eq : hl2 = hl' - 1#64 := hhl2 ⟨hhl_pos, hhl_le⟩
                        have hhl2_lt : hl2.toNat < hl'.toNat := by rw [hhl2_eq]; bv_omega
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            refine hL (hl2, hp2, ps2) m2 hhl2_lt ⟨by omega, by omega, ?_⟩
                            rw [show (h.set_heap_len hl').set_heap_len hl2 =
                                h.set_heap_len hl2 by cases h; rfl] at hm2
                            framecalc)
                      · intro Jpop hJpop
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              let t64 := top.setWidth 64
                              have ht64_n : t64.toNat = top.toNat := bv32_setWidth64_toNat top
                              have hidx_lt : 2 * top.toNat / 1 < vs.values.length := by omega
                              have hc_se : BitVec.signExtend 32 vs.values[2 * top.toNat / 1] =
                                  BitVec.ofNat 32 0 := by
                                assumption
                              have hse : vs.values[2 * top.toNat / 1].signExtend 32 = 0#32 := by
                                simpa using hc_se
                              have hval0 : vs.values[2 * top.toNat]?.getD 0#8 = 0#8 := by
                                rw [← Nat.div_one (2 * top.toNat),
                                  List.getElem?_eq_getElem hidx_lt, Option.getD_some]
                                exact bv8_sext32_eq0_of_eq0 hse
                              refine hQ hl' h.q_search_idx h.q_search_stamp hp' ps' t64 m1
                                hhp' hps' (.inr ⟨by omega, by rwa [ht64_n]⟩) ?_
                              rw [nextDecVarHdr_eq_set_hl,
                                ← ArrSet.congr_hdr (h := h) (h' := h.set_heap_len hl') rfl,
                                nextDecVar_mem_unfold_sep]
                              exact hm1)
                          · ftactic => rfl
                          · ftactic => rfl)
                  · ftactic =>
                      exact hB (hl', hp', ps') m1 ⟨hhp', hps', hm1⟩
                  · ftactic =>
                      exact hB (hl', hp', ps') m1 ⟨hhp', hps', hm1⟩
              · intro B L hB hL
                sym =>
                  fsteps_nogrp
                  ftactic => exact hL (h.heap_len, vs.heap, vs.pos) m ⟨rfl, rfl,
                    by rw [set_heap_len_self]; exact hm⟩)
          · ftactic => (
              let QSt := BitVec 64 × BitVec 64
              let QInv : QSt → Mem 64 → Prop := fun (_, steps) m1 =>
                steps.toNat ≤ h.cur_vars.toNat ∧ m1 = m
              refine wp_while_state (ts := [i64, i64])
                (fun st : QSt => (st.1, st.2, ()))
                (fun st => h.cur_vars.toNat - st.2.toNat) QInv ?_ ?_
              · intro L1 hL1
                exact hL1 (h.q_search_idx, 0#64) m ⟨by simp, rfl⟩
              · intro L1 ⟨cur, steps⟩ m1 ⟨hst, hm1⟩ ih1
                subst m1
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => (
                    refine wp_join0 (fun m1' => m1' = m) ?_ ?_
                    · intro Jq1 m1' hm1'
                      subst m1'
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_while_state (ts := [i64, i64])
                            (fun st : QSt => (st.1, st.2, ()))
                            (fun st => h.cur_vars.toNat - st.2.toNat) QInv ?_ ?_
                          · intro L2 hL2
                            exact hL2 (h.q_last, 0#64) m ⟨by simp, rfl⟩
                          · intro L2 ⟨cur2, steps2⟩ m2 ⟨hst2, hm2⟩ ih2
                            subst m2
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic => (
                                  have hcur_lt : cur2.toNat < h.cur_vars.toNat := by assumption
                                  have hst_lt : steps2.toNat < h.cur_vars.toNat := by assumption
                                  have hmul4 : (cur2 * 4#64).toNat = cur2.toNat * 4 := by
                                    rw [BitVec.toNat_mul,
                                      show (4#64 : BitVec 64).toNat = 4 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  refine wp_join0 (fun m3 => m3 = m) ?_ ?_
                                  · rintro Jnext m3 hm3
                                    subst m3
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => (
                                        have hst1 : (steps2 + 1#64).toNat = steps2.toNat + 1 :=
                                          bv64_add1_toNat (by omega)
                                        have hprev_lt : (cur2 * 4#64).toNat / 4 <
                                            vs.q_prev.length := by
                                          rw [hmul4, Nat.mul_div_cancel _ (by decide)]; omega
                                        rw [show (steps2 + 1 : BitVec 64) = steps2 + 1#64 from rfl]
                                        exact ih2
                                          (vs.q_prev[(cur2 * 4#64).toNat / 4].setWidth 64,
                                            steps2 + 1#64) m
                                          (by dsimp only; rw [hst1]
                                              exact Nat.sub_lt_sub_left hst_lt (Nat.lt_succ_self _))
                                          ⟨by rw [hst1]; exact hst_lt, rfl⟩)
                                  · intro Jnext hJnext
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => (
                                          have hsh : (cur2 <<< (1 : Nat)).toNat = 2 * cur2.toNat :=
                                            LeanQbe.T.bv64_shl1_toNat (by omega)
                                          have hidx_lt : (cur2 <<< (1 : Nat)).toNat / 1 <
                                              vs.values.length := by rw [hsh]; omega
                                          have hse : (vs.values[(cur2 <<< (1 : Nat)).toNat /
                                              1].signExtend 32) = 0#32 := by assumption
                                          have hval0 : vs.values[2 * cur2.toNat]?.getD 0#8 =
                                              0#8 := by
                                            rw [← hsh, ← Nat.div_one (cur2 <<< (1 : Nat)).toNat,
                                              List.getElem?_eq_getElem hidx_lt, Option.getD_some]
                                            exact bv8_sext32_eq0_of_eq0 hse
                                          let qss' := (vs.q_stamp[(cur2 * 4#64).toNat / 4]'(by
                                            rw [hmul4, Nat.mul_div_cancel _ (by decide)]
                                            omega)).setWidth 64
                                          refine hQ h.heap_len cur2 qss' vs.heap vs.pos cur2 _
                                            rfl rfl (.inr ⟨hcur_lt, hval0⟩) ?_
                                          rw [show nextDecVarHdr h h.heap_len cur2 qss' =
                                              ((h.set_q_search_idx cur2).set_q_search_stamp qss')
                                            by cases h; rfl]
                                          rw [← ArrSet.congr_hdr (h := h)
                                            (h' := (h.set_q_search_idx cur2).set_q_search_stamp
                                              qss') rfl, nextDecVar_mem_unfold_sep]
                                          framecalc)
                                      · ftactic => rfl
                                      · ftactic => rfl)
                              · ftactic =>
                                  exact ⟨(h.heap_len, vs.heap, vs.pos),
                                    ⟨rfl, rfl, by rw [set_heap_len_self]; exact hm⟩⟩
                              · ftactic =>
                                  exact ⟨(h.heap_len, vs.heap, vs.pos),
                                    ⟨rfl, rfl, by rw [set_heap_len_self]; exact hm⟩⟩)
                    · intro Jq1 hJq1
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            have hcur_lt : cur.toNat < h.cur_vars.toNat := by assumption
                            have hst_lt : steps.toNat < h.cur_vars.toNat := by assumption
                            have hmul4 : (cur * 4#64).toNat = cur.toNat * 4 := by
                              rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            refine wp_join0 (fun m3 => m3 = m) ?_ ?_
                            · rintro Jnext m3 hm3
                              subst m3
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  have hst1 : (steps + 1#64).toNat = steps.toNat + 1 :=
                                    bv64_add1_toNat (by omega)
                                  have hprev_lt : (cur * 4#64).toNat / 4 < vs.q_prev.length := by
                                    rw [hmul4, Nat.mul_div_cancel _ (by decide)]; omega
                                  rw [show (steps + 1 : BitVec 64) = steps + 1#64 from rfl]
                                  exact ih1
                                    (vs.q_prev[(cur * 4#64).toNat / 4].setWidth 64, steps + 1#64)
                                    m (by dsimp only; rw [hst1]
                                          exact Nat.sub_lt_sub_left hst_lt (Nat.lt_succ_self _))
                                    ⟨by rw [hst1]; exact hst_lt, rfl⟩)
                            · intro Jnext hJnext
                              sym =>
                                fsteps_nogrp
                                · ftactic => (
                                    have hsh : (cur <<< (1 : Nat)).toNat = 2 * cur.toNat :=
                                      LeanQbe.T.bv64_shl1_toNat (by omega)
                                    have hidx_lt : (cur <<< (1 : Nat)).toNat / 1 <
                                        vs.values.length := by rw [hsh]; omega
                                    have hse : (vs.values[(cur <<< (1 : Nat)).toNat /
                                        1].signExtend 32) = 0#32 := by assumption
                                    have hval0 : vs.values[2 * cur.toNat]?.getD 0#8 = 0#8 := by
                                      rw [← hsh, ← Nat.div_one (cur <<< (1 : Nat)).toNat,
                                        List.getElem?_eq_getElem hidx_lt, Option.getD_some]
                                      exact bv8_sext32_eq0_of_eq0 hse
                                    let qss' := (vs.q_stamp[(cur * 4#64).toNat / 4]'(by
                                      rw [hmul4, Nat.mul_div_cancel _ (by decide)]; omega)).setWidth
                                      64
                                    refine hQ h.heap_len cur qss' vs.heap vs.pos cur _
                                      rfl rfl (.inr ⟨hcur_lt, hval0⟩) ?_
                                    rw [show nextDecVarHdr h h.heap_len cur qss' =
                                        ((h.set_q_search_idx cur).set_q_search_stamp qss') by
                                      cases h; rfl]
                                    rw [← ArrSet.congr_hdr (h := h)
                                      (h' := (h.set_q_search_idx cur).set_q_search_stamp qss')
                                      rfl, nextDecVar_mem_unfold_sep]
                                    framecalc)
                                · ftactic => rfl
                                · ftactic => rfl)
                        · ftactic => rfl
                        · ftactic => rfl)))

end LeanQbe.T.Examples.Kissat.Proofs.Decide
