/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue_sift
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof for `kissat_compact_queue` (`Proofs.Compact.kissat_compact_queue`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private c0_subexpr! queue_heapsort_sub from kissat_compact_queue_body at
  [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_group]

private c0_subexpr! queue_link_sub from kissat_compact_queue_body at
  [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! queue_finish_sub from queue_link_sub at
  [to_group, body 0, to_jnz, jnzF, to_group]

private structure QLoop1St (qs qp qn ws : List (BitVec 32)) (ncv : Nat) where
  qlen : BitVec 64
  i : BitVec 64
  qsL : List (BitVec 32)
  qpL : List (BitVec 32)
  qnL : List (BitVec 32)
  wsL : List (BitVec 32)
  hqlen : qlen.toNat ≤ i.toNat
  hi : i.toNat ≤ ncv
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv

private structure QSortSt (ws : List (BitVec 32)) (qlen ncv : Nat) where
  wsL : List (BitVec 32)
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv

private structure QHeapifySt (ws : List (BitVec 32)) (qlen ncv : Nat) where
  start : BitVec 64
  wsL : List (BitVec 32)
  hst : start.toNat ≤ qlen
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv

private structure QHeapsortSt (ws : List (BitVec 32)) (qlen ncv : Nat) where
  endIdx : BitVec 64
  wsL : List (BitVec 32)
  hend : endIdx.toNat < qlen
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv

private structure QLinkSt (qs qp qn : List (BitVec 32)) (qlen : Nat) where
  i : BitVec 64
  qsL : List (BitVec 32)
  qpL : List (BitVec 32)
  qnL : List (BitVec 32)
  hi : i.toNat ≤ qlen
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length

private structure QLoop1BodySt (qs qp qn ws : List (BitVec 32)) (i ncv : Nat) where
  qlen : BitVec 64
  qsL : List (BitVec 32)
  qpL : List (BitVec 32)
  qnL : List (BitVec 32)
  wsL : List (BitVec 32)
  hqlen : qlen.toNat ≤ i + 1
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv

private theorem qinit_step_lo {wsL : List (BitVec 32)} {qlen i : BitVec 64} {ncv : Nat}
    (hi_lt : i.toNat < ncv) (hq_ws : qlen.toNat < wsL.length)
    (hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv) :
    ∀ k, k < qlen.toNat + 1 →
      ((wsL.set qlen.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hkq : k = qlen.toNat
  · subst hkq; rw [List.getElem?_set_self hq_ws, Option.getD_some]
    exact Nat.lt_of_le_of_lt (by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _) hi_lt
  · rw [List.getElem?_set_ne (Ne.symm hkq)]; exact hlo k (by omega)

private theorem qsort_lo_of_sift {wsL ws' : List (BitVec 32)} {m qlen ncv : Nat}
    (hm : m ≤ qlen)
    (hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv)
    (hhi : ∀ k, m ≤ k → ws'[k]? = wsL[k]?)
    (hsift_lo : ∀ k, k < m → ∃ j, j < m ∧ ws'[k]? = wsL[j]?) :
    ∀ k, k < qlen → (ws'[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hkm : k < m
  · obtain ⟨j, hj, hj_eq⟩ := hsift_lo k hkm
    rw [hj_eq]; exact hlo j (Nat.lt_of_lt_of_le hj hm)
  · rw [hhi k (Nat.le_of_not_lt hkm)]; exact hlo k hk

private theorem qswap_lo {wsL : List (BitVec 32)} {qlen ncv e : Nat}
    (he : e < qlen) (he_len : e < wsL.length) (h0_len : 0 < wsL.length)
    (hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv) :
    let ws1 := wsL.set 0 (wsL[e]'he_len)
    let ws2 := ws1.set e (wsL[0]'h0_len)
    ∀ k, k < qlen → (ws2[k]?.getD 0#32).toNat < ncv := by
  intro ws1 ws2 k hk
  by_cases hke : k = e
  · subst hke
    rw [List.getElem?_set_self (by dsimp only [ws1]; rw [List.length_set]; exact he_len),
      Option.getD_some]
    have h0 := hlo 0 (by omega)
    rwa [List.getElem?_eq_getElem h0_len, Option.getD_some] at h0
  · rw [List.getElem?_set_ne (Ne.symm hke)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [List.getElem?_set_self h0_len, Option.getD_some]
      have he0 := hlo e he
      rwa [List.getElem?_eq_getElem he_len, Option.getD_some] at he0
    · rw [List.getElem?_set_ne (Ne.symm hk0)]; exact hlo k hk

private theorem compactQueueUpdHdr_eq (h : FullHdr) (qf ql qsi qss qcs : BitVec 64) :
    compactQueueUpdHdr h qf ql qsi qss qcs =
      ((((h.set_q_first qf).set_q_last ql).set_q_search_idx qsi).set_q_search_stamp
        qss).set_q_cur_stamp qcs := by
  cases h; rfl

private theorem hdr_set_search_idx_self (h : FullHdr) (qf ql : BitVec 64) :
    ((h.set_q_first qf).set_q_last ql).set_q_search_idx h.q_search_idx =
      (h.set_q_first qf).set_q_last ql := by
  cases h; rfl

private theorem queue_finish_sub_wp (Γ : Env) {hp ncv qlen qf' ql' : BitVec 64}
    {h : FullHdr} {qsL fl : List (BitVec 32)} {Rpn : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m4 : Mem 64}
    (hqs_len : ncv.toNat ≤ qsL.length) (hfl_len : ncv.toNat ≤ fl.length)
    (hm4 : (Eq (((h.set_q_first qf').set_q_last ql').At hp) ⋆
      array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.flags fl ⋆ Rpn) m4)
    (hDone : ∀ (qsi' qss' qcs' : BitVec 64) (m' : Mem 64),
      (Eq ((compactQueueUpdHdr h qf' ql' qsi' qss' qcs').At hp) ⋆
        array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.flags fl ⋆ Rpn) m' →
      Q () m') :
    wp Γ Q X (queue_finish_sub hp ncv h.q_stamp h.flags qlen) m4 := by
  refine wp_join_state (fun _ : BitVec 64 × BitVec 64 => ())
    (fun stE mE => (Eq (((((h.set_q_first qf').set_q_last ql').set_q_search_idx
      stE.1).set_q_search_stamp stE.2).At hp) ⋆ array (t := i32) h.q_stamp qsL ⋆
      array (t := i32) h.flags fl ⋆ Rpn) mE) ?_ ?_
  · rintro _ ⟨qsi', qss'⟩ mE hmE
    rw [Blocks.get_here]
    sym => fsteps; ftactic =>
      exact hDone qsi' qss' qlen _ (by rw [compactQueueUpdHdr_eq]; framecalc)
  · intro Js_end hJs_end
    clear hDone
    refine wp_join_state (fun _ : Unit => ())
      (fun _ m1 => (Eq (((h.set_q_first qf').set_q_last ql').At hp) ⋆
        array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.flags fl ⋆ Rpn) m1) ?_ ?_
    · rintro _ ⟨⟩ m1 hm1
      rw [Blocks.get_here]; dsimp only
      sym => fsteps; ftactic => exact hJs_end (ql', qlen) _ (by framecalc)
    · intro Js_1 hJs_1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsi_lt_qs : h.q_search_idx.toNat < qsL.length := by wnf_omega
            exact hJs_end (h.q_search_idx, (qsL[h.q_search_idx.toNat]'hsi_lt_qs).setWidth 64) _
              (by dsimp only; rw [hdr_set_search_idx_self]; framecalc)
        · ftactic => exact hJs_1 () _ hm4
        · ftactic => exact hJs_1 () _ hm4

private theorem queue_link_sub_wp (Γ : Env) {hp ncv qlen : BitVec 64}
    {h : FullHdr} {qs qp qn ws ws2 fl : List (BitVec 32)} {R : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m2 : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32)
    (hqlen_pos : 0 < qlen.toNat) (hqlen_le : qlen.toNat ≤ ncv.toNat)
    (hqs_len : ncv.toNat ≤ qs.length) (hqp_len : ncv.toNat ≤ qp.length)
    (hqn_len : ncv.toNat ≤ qn.length) (hws_len : ncv.toNat ≤ ws.length)
    (hfl_len : ncv.toNat ≤ fl.length) (hws2_len : ws2.length = ws.length)
    (hlo : ∀ k, k < qlen.toNat → (ws2[k]?.getD 0#32).toNat < ncv.toNat)
    (hm2 : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
      array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
      array (t := i32) h.wsort ws2 ⋆ array (t := i32) h.flags fl ⋆ R) m2)
    (hQ : ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (qs' qp' qn' ws' : List (BitVec 32))
        (m' : Mem 64),
      let h' := compactQueueUpdHdr h qf' ql' qsi' qss' qcs'
      qs'.length = qs.length → qp'.length = qp.length →
      qn'.length = qn.length → ws'.length = ws.length →
      (Eq (h'.At hp) ⋆ array (t := i32) h.q_stamp qs' ⋆ array (t := i32) h.q_prev qp' ⋆
        array (t := i32) h.q_next qn' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.flags fl ⋆ R) m' →
      Q () m') :
    wp Γ Q X (queue_link_sub hp ncv h.q_stamp h.q_prev h.q_next h.wsort h.flags qlen) m2 := by
  have hws2_ge : ncv.toNat ≤ ws2.length := by rw [hws2_len]; exact hws_len
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st4 : QLinkSt qs qp qn qlen.toNat => (st4.i, ()))
        (fun st4 => qlen.toNat - st4.i.toNat)
        (fun st4 m4 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp st4.qsL ⋆
          array (t := i32) h.q_prev st4.qpL ⋆ array (t := i32) h.q_next st4.qnL ⋆
          array (t := i32) h.wsort ws2 ⋆ (array (t := i32) h.flags fl ⋆ R)) m4)
        ?_ ?_
      · intro J4 hJ4
        exact hJ4 ⟨0#64, qs, qp, qn, Nat.zero_le _, rfl, rfl, rfl⟩ m2
          (by simp only [Std.ExtHashMap.sep_assoc] at hm2 ⊢; exact hm2)
      · rintro J4 st4 m4 hm4 hstep4
        clear hm2
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hQ
              have hi_ws2 : st4.i.toNat < ws2.length := by wnf_omega
              let v := ws2[st4.i.toNat]'hi_ws2
              have hv_lt_ncv : v.toNat < ncv.toNat := by
                have htmp := hlo st4.i.toNat hc
                rwa [List.getElem?_eq_getElem hi_ws2, Option.getD_some] at htmp
              have hv_qp : v.toNat < st4.qpL.length := by rw [st4.hqp]; wnf_omega
              have hv_qn : v.toNat < st4.qnL.length := by rw [st4.hqn]; wnf_omega
              have hv_qs : v.toNat < st4.qsL.length := by rw [st4.hqs]; wnf_omega
              have hi1 : (st4.i + 1#64).toNat = st4.i.toNat + 1 := by wnf_omega
              refine wp_join_state (fun x : BitVec 32 => (x, ())) (fun _ mx => mx = m4) ?_ ?_
              · rintro _ prev mx rfl
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m4p _ _ _ hm4p
                    refine wp_join_state (fun x : BitVec 32 => (x, ()))
                      (fun _ my => my = m4p) ?_ ?_
                    · rintro _ nxt my rfl
                      rw [Blocks.get_here]; dsimp only
                      sym => fsteps; ftactic =>
                        refine hstep4 ⟨st4.i + 1#64,
                          st4.qsL.set v.toNat ((st4.i + 1#64).setWidth 32),
                          st4.qpL.set v.toNat prev, st4.qnL.set v.toNat nxt,
                          by wnf_omega,
                          by rw [List.length_set]; exact st4.hqs,
                          by rw [List.length_set]; exact st4.hqp,
                          by rw [List.length_set]; exact st4.hqn⟩ _
                          (by dsimp only; wnf_omega) (by framecalc)
                    · intro Jn hJn
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic =>
                            have : (st4.i + 1#64).toNat < ws2.length := by wnf_omega
                            sym => fsteps; ftactic => rfl
              · intro Jp hJp
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic =>
                      have : (st4.i - 1#64).toNat < ws2.length := by wnf_omega
                      sym => fsteps; ftactic => rfl
          · ftactic =>
              rename_i m4b hm4b
              have h0_lt : 0 < ws2.length := by wnf_omega
              have hqm1_lt : qlen.toNat - 1 < ws2.length := by wnf_omega
              let qf' := (ws2[0]'h0_lt).setWidth 64
              let ql' := (ws2[qlen.toNat - 1]'hqm1_lt).setWidth 64
              have hm4_pn : (Eq (((h.set_q_first qf').set_q_last ql').At hp) ⋆
                  array (t := i32) h.q_stamp st4.qsL ⋆ array (t := i32) h.flags fl ⋆
                  (array (t := i32) h.q_prev st4.qpL ⋆ array (t := i32) h.q_next st4.qnL ⋆
                    array (t := i32) h.wsort ws2 ⋆ R)) m4b :=
                sep_cast hm4b (by ac_rfl)
              have hqs4_len : ncv.toNat ≤ st4.qsL.length := by rw [st4.hqs]; exact hqs_len
              have hDone4 : ∀ (qsi' qss' qcs' : BitVec 64) (m' : Mem 64),
                  (Eq ((compactQueueUpdHdr h qf' ql' qsi' qss' qcs').At hp) ⋆
                    array (t := i32) h.q_stamp st4.qsL ⋆ array (t := i32) h.flags fl ⋆
                    (array (t := i32) h.q_prev st4.qpL ⋆ array (t := i32) h.q_next st4.qnL ⋆
                      array (t := i32) h.wsort ws2 ⋆ R)) m' → Q () m' :=
                fun qsi' qss' qcs' m' hm' =>
                  hQ qf' ql' qsi' qss' qcs' st4.qsL st4.qpL st4.qnL ws2 m'
                    st4.hqs st4.hqp st4.hqn hws2_len (sep_cast hm' (by ac_rfl))
              fsplit_wp (queue_finish_sub_wp Γ Q X hqs4_len hfl_len hm4_pn hDone4)

private theorem queue_heapsort_sub_wp {Γ : Env}
    (hsift : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec)
    {qlen ncv : BitVec 64} {qStampPtr wsortPtr : BitVec 64}
    {qsL ws wsL : List (BitVec 32)} {Ro : Mem 64 → Prop}
    {J2 : Cont []} (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32) (hqlen_gt1 : 1 < qlen.toNat)
    (hqlen_le : qlen.toNat ≤ ncv.toNat)
    (hqs_len : ncv.toNat ≤ qsL.length) (hws_len : ncv.toNat ≤ ws.length)
    (hwsL_len : wsL.length = ws.length)
    (hlo1 : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv.toNat)
    (hm1 : (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr wsL ⋆ Ro) m1)
    (hJ2 : ∀ (st2 : QSortSt ws qlen.toNat ncv.toNat) (m2 : Mem 64),
      (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr st2.wsL ⋆ Ro) m2 →
      J2 () m2) :
    wp Γ Q X (queue_heapsort_sub qStampPtr wsortPtr qlen (J2, ()) (qlen >>> 1#64)) m1 := by
  have hsh_le : (qlen >>> 1#64).toNat ≤ qlen.toNat := by wnf_omega
  refine wp_while_state
    (fun st2 : QHeapifySt ws qlen.toNat ncv.toNat => (st2.start, ()))
    (fun st2 => st2.start.toNat)
    (fun st2 m2 => (array (t := i32) qStampPtr qsL ⋆
      array (t := i32) wsortPtr st2.wsL ⋆ Ro) m2)
    ?_ ?_
  · intro J3 hJ3
    exact hJ3 ⟨qlen >>> 1#64, wsL, hsh_le, hwsL_len, hlo1⟩ m1 hm1
  · rintro J3 st3 m3 hm3 hstep3
    clear hm1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hst_pos : 0 < st3.start.toNat := hc
          have _ := st3.hst
          let Ps : Post [] := fun _ m' =>
            ∃ ws' : List (BitVec 32),
              ws'.length = st3.wsL.length ∧
              (∀ k, qlen.toNat ≤ k → ws'[k]? = st3.wsL[k]?) ∧
              (∀ k, k < qlen.toNat → ∃ j, j < qlen.toNat ∧ ws'[k]? = st3.wsL[j]?) ∧
              (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr ws' ⋆ Ro) m'
          unfold wp; dsimp only [vals, Arg.val]
          refine ⟨Ps, X, hsift _ m3 Ps X ?_, fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
          · refine ⟨qsL, st3.wsL, Ro, by wnf_omega, by rw [st3.hlen]; wnf_omega,
              by wnf_omega, fun k hk => Nat.lt_of_lt_of_le (st3.hlo k hk) hqs_len, hm3,
              fun ws' m' hlen' hhi' hlo' hm' => ⟨ws', hlen', hhi', hlo', hm'⟩⟩
          · rcases hm' with ⟨ws', hlen', hhi', hlo', hm''⟩
            have hlo_all' := qsort_lo_of_sift (Nat.le_refl _) st3.hlo hhi' hlo'
            sym => fstep; ftactic =>
              exact hstep3 ⟨st3.start - 1#64, ws', by wnf_omega,
                by rw [hlen', st3.hlen], hlo_all'⟩ m' (by dsimp only; wnf_omega) hm''
      · ftactic =>
          clear hstep3
          refine wp_while_state
            (fun st4 : QHeapsortSt ws qlen.toNat ncv.toNat => (st4.endIdx, ()))
            (fun st4 => st4.endIdx.toNat)
            (fun st4 m4 => (array (t := i32) qStampPtr qsL ⋆
              array (t := i32) wsortPtr st4.wsL ⋆ Ro) m4)
            ?_ ?_
          · intro J4 hJ4
            exact hJ4 ⟨qlen - 1#64, st3.wsL, by wnf_omega, st3.hlen, st3.hlo⟩ m3 hm3
          · rintro J4 st4 m4 hm4 hstep4
            clear hm3
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have he_pos : 0 < st4.endIdx.toNat := hc
                  have _ := st4.hend
                  have h0_lt : 0 < st4.wsL.length := by rw [st4.hlen]; wnf_omega
                  have he_lt : st4.endIdx.toNat < st4.wsL.length := by
                    rw [st4.hlen]; wnf_omega
                  have he_lt' : st4.endIdx.toNat <
                      (st4.wsL.set 0 (st4.wsL[st4.endIdx.toNat]'he_lt)).length := by
                    rw [List.length_set]; exact he_lt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m4b _ _ _ hm4b
                      let ws2 := (st4.wsL.set 0 (st4.wsL[st4.endIdx.toNat]'he_lt)).set
                        st4.endIdx.toNat (st4.wsL[0]'h0_lt)
                      have hlo_sw : ∀ k, k < qlen.toNat →
                          (ws2[k]?.getD 0#32).toNat < ncv.toNat :=
                        qswap_lo st4.hend he_lt h0_lt st4.hlo
                      have hws2_len : ws2.length = ws.length := by
                        dsimp only [ws2]; rw [List.length_set, List.length_set, st4.hlen]
                      let Ps : Post [] := fun _ m' =>
                        ∃ ws' : List (BitVec 32),
                          ws'.length = ws2.length ∧
                          (∀ k, st4.endIdx.toNat ≤ k → ws'[k]? = ws2[k]?) ∧
                          (∀ k, k < st4.endIdx.toNat →
                            ∃ j, j < st4.endIdx.toNat ∧ ws'[k]? = ws2[j]?) ∧
                          (array (t := i32) qStampPtr qsL ⋆
                            array (t := i32) wsortPtr ws' ⋆ Ro) m'
                      unfold wp; dsimp only [vals, Arg.val]
                      refine ⟨Ps, X, hsift _ m4b Ps X ?_,
                        fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                      · refine ⟨qsL, ws2, Ro, he_pos, by rw [hws2_len]; wnf_omega,
                          by wnf_omega, fun k hk => Nat.lt_of_lt_of_le
                            (hlo_sw k (Nat.lt_trans hk st4.hend)) hqs_len,
                          by dsimp only [ws2]; framecalc,
                          fun ws' m' hlen' hhi' hlo' hm' => ⟨ws', hlen', hhi', hlo', hm'⟩⟩
                      · rcases hm' with ⟨ws', hlen', hhi', hlo', hm''⟩
                        have hlo_all' := qsort_lo_of_sift (Nat.le_of_lt st4.hend)
                          hlo_sw hhi' hlo'
                        sym => fsteps; ftactic =>
                          exact hstep4 ⟨st4.endIdx - 1#64, ws', by wnf_omega,
                            by rw [hlen', hws2_len], hlo_all'⟩ m'
                            (by dsimp only; wnf_omega) hm''
              · ftactic =>
                  exact hJ2 ⟨st4.wsL, st4.hlen, st4.hlo⟩ m4 hm4

/-- Canonical FrameCalc WP proof for `kissat_compact_queue`. -/
public theorem kissat_compact_queue_wp (Γ : Env)
    (hsift : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec) :
    ∀ a m Q X, compactQueueSpec a m Q X →
      Func.wp Γ kissat_compact_queue_body a m Q X := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, qs, qp, qn, ws, fl, R, hOk, hm, hQ⟩
  rcases hOk with ⟨hncv_bd, hqs_len, hqp_len, hqn_len, hws_len, hfl_len⟩
  unfold Func.wp kissat_compact_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st : QLoop1St qs qp qn ws ncv.toNat => (st.qlen, st.i, ()))
        (fun st => ncv.toNat - st.i.toNat)
        (fun st m1 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp st.qsL ⋆
          array (t := i32) h.q_prev st.qpL ⋆ array (t := i32) h.q_next st.qnL ⋆
          array (t := i32) h.wsort st.wsL ⋆ array (t := i32) h.flags fl ⋆ R) m1)
        ?_ ?_
      · intro J1 hJ1
        exact hJ1 ⟨0#64, 0#64, qs, qp, qn, ws, Nat.le_refl _, Nat.zero_le _, rfl, rfl, rfl, rfl,
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩ m
          (by simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm)
      · rintro J1 st1 m1 hm1 hstep1
        clear hm
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hQ hsift
              refine wp_join_state
                (fun stB : QLoop1BodySt qs qp qn ws st1.i.toNat ncv.toNat => (stB.qlen, ()))
                (fun stB m2 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp stB.qsL ⋆
                  array (t := i32) h.q_prev stB.qpL ⋆ array (t := i32) h.q_next stB.qnL ⋆
                  array (t := i32) h.wsort stB.wsL ⋆ array (t := i32) h.flags fl ⋆ R) m2)
                ?_ ?_
              · rintro _ stB m2 hm2
                rw [Blocks.get_here]; dsimp only
                sym => fsteps; ftactic =>
                  have hi1 : (st1.i + 1#64).toNat = st1.i.toNat + 1 := by wnf_omega
                  exact hstep1 ⟨stB.qlen, st1.i + 1#64, stB.qsL, stB.qpL, stB.qnL, stB.wsL,
                    by rw [hi1]; exact stB.hqlen, by rw [hi1]; exact hc,
                    stB.hqs, stB.hqp, stB.hqn, stB.hlen, stB.hlo⟩ m2
                    (by dsimp only; rw [hi1]; wnf_omega) hm2
              · intro Js_1 hJs_1
                clear hstep1
                have hi_lt : st1.i.toNat < ncv.toNat := hc
                have hi_fl : st1.i.toNat < fl.length := by wnf_omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have _ := st1.hqlen
                      have hq_ws : st1.qlen.toNat < st1.wsL.length := by
                        rw [st1.hlen]; wnf_omega
                      sym => fsteps; ftactic =>
                        have hq1 : (st1.qlen + 1#64).toNat = st1.qlen.toNat + 1 := by wnf_omega
                        have hlo' : ∀ k, k < (st1.qlen + 1#64).toNat →
                            ((st1.wsL.set st1.qlen.toNat (st1.i.setWidth 32))[k]?.getD 0#32).toNat <
                              ncv.toNat := by
                          rw [hq1]; exact qinit_step_lo hi_lt hq_ws st1.hlo
                        exact hJs_1 ⟨st1.qlen + 1#64, st1.qsL, st1.qpL, st1.qnL,
                          st1.wsL.set st1.qlen.toNat (st1.i.setWidth 32),
                          by rw [hq1]; wnf_omega, st1.hqs, st1.hqp, st1.hqn,
                          by rw [List.length_set]; exact st1.hlen, hlo'⟩ _ (by framecalc)
                  · ftactic =>
                      have hi_qp : st1.i.toNat < st1.qpL.length := by rw [st1.hqp]; wnf_omega
                      have hi_qn : st1.i.toNat < st1.qnL.length := by rw [st1.hqn]; wnf_omega
                      have hi_qs : st1.i.toNat < st1.qsL.length := by rw [st1.hqs]; wnf_omega
                      sym => fsteps; ftactic =>
                        exact hJs_1 ⟨st1.qlen, st1.qsL.set st1.i.toNat 0#32,
                          st1.qpL.set st1.i.toNat 0xFFFFFFFF#32,
                          st1.qnL.set st1.i.toNat 0xFFFFFFFF#32, st1.wsL,
                          Nat.le_succ_of_le st1.hqlen,
                          by rw [List.length_set]; exact st1.hqs,
                          by rw [List.length_set]; exact st1.hqp,
                          by rw [List.length_set]; exact st1.hqn,
                          st1.hlen, st1.hlo⟩ _ (by framecalc)
          · ftactic =>
              exact hQ 0xFFFFFFFF#64 0xFFFFFFFF#64 0xFFFFFFFF#64 0#64 0#64
                st1.qsL st1.qpL st1.qnL st1.wsL _ st1.hqs st1.hqp st1.hqn st1.hlen (by
                  rw [compactQueueUpdHdr_eq]; framecalc)
          · ftactic =>
              clear hstep1
              have hqlen_le : st1.qlen.toNat ≤ ncv.toNat :=
                Nat.le_trans st1.hqlen st1.hi
              have hqlen_pos : 0 < st1.qlen.toNat :=
                Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
              refine wp_join_state
                (fun _ : QSortSt ws st1.qlen.toNat ncv.toNat => ())
                (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp st1.qsL ⋆
                  array (t := i32) h.q_prev st1.qpL ⋆ array (t := i32) h.q_next st1.qnL ⋆
                  array (t := i32) h.wsort st2.wsL ⋆ array (t := i32) h.flags fl ⋆ R) m2)
                ?_ ?_
              · rintro _ st2 m2 hm2
                clear hm1 hsift
                rw [Blocks.get_here]
                have hqs1 : ncv.toNat ≤ st1.qsL.length := by rw [st1.hqs]; exact hqs_len
                have hqp1 : ncv.toNat ≤ st1.qpL.length := by rw [st1.hqp]; exact hqp_len
                have hqn1 : ncv.toNat ≤ st1.qnL.length := by rw [st1.hqn]; exact hqn_len
                fsplit_wp (queue_link_sub_wp Γ Q X hncv_bd hqlen_pos hqlen_le
                  hqs1 hqp1 hqn1 hws_len hfl_len st2.hlen st2.hlo hm2
                  (fun qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m' hqs' hqp' hqn' hws' hm' =>
                    hQ qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m'
                      (hqs'.trans st1.hqs) (hqp'.trans st1.hqp) (hqn'.trans st1.hqn) hws' hm'))
              · intro J2 hJ2
                clear hQ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgt1 : 1 < st1.qlen.toNat := hc
                      have hqs1 : ncv.toNat ≤ st1.qsL.length := by rw [st1.hqs]; exact hqs_len
                      have hm1_ro : (array (t := i32) h.q_stamp st1.qsL ⋆
                          array (t := i32) h.wsort st1.wsL ⋆
                          (Eq (h.At hp) ⋆ array (t := i32) h.q_prev st1.qpL ⋆
                            array (t := i32) h.q_next st1.qnL ⋆
                            array (t := i32) h.flags fl ⋆ R)) m1 :=
                        sep_cast hm1 (by ac_rfl)
                      have hJ2_ro : ∀ (st2 : QSortSt ws st1.qlen.toNat ncv.toNat) (m2 : Mem 64),
                          (array (t := i32) h.q_stamp st1.qsL ⋆
                            array (t := i32) h.wsort st2.wsL ⋆
                            (Eq (h.At hp) ⋆ array (t := i32) h.q_prev st1.qpL ⋆
                              array (t := i32) h.q_next st1.qnL ⋆
                              array (t := i32) h.flags fl ⋆ R)) m2 → J2 () m2 :=
                        fun st2 m2 hm2 => hJ2 st2 m2 (sep_cast hm2 (by ac_rfl))
                      fsplit_wp (queue_heapsort_sub_wp hsift Q X hncv_bd hgt1 hqlen_le
                        hqs1 hws_len st1.hlen st1.hlo hm1_ro hJ2_ro)
                  · ftactic =>
                      exact hJ2 ⟨st1.wsL, st1.hlen, st1.hlo⟩ m1 (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
