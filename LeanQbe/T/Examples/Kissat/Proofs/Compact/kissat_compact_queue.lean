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

private c0_subexpr! queue_loop1_sub from kissat_compact_queue_body at
  [to_group]

private c0_subexpr! queue_loop1_fl_sub from queue_loop1_sub at
  [body 0, to_jnz, jnzT, to_group, entry]

private c0_subexpr! queue_loop1_ws_sub from queue_loop1_sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr! queue_loop1_q3_sub from queue_loop1_sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private c0_subexpr! queue_post_loop1_sub from kissat_compact_queue_body at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! queue_empty_sub from queue_post_loop1_sub at
  [to_jnz, jnzT]

private c0_subexpr! queue_heapsort_sub from kissat_compact_queue_body at
  [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_group]

private c0_subexpr! queue_sort2_sub from queue_heapsort_sub at
  [body 0, to_jnz, jnzF]

private c0_subexpr! queue_link_sub from kissat_compact_queue_body at
  [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! queue_link_prev_sub from queue_link_sub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry]

private c0_subexpr! queue_link_nxt_sub from queue_link_sub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, entry]

private c0_subexpr! queue_post_link_sub from queue_link_sub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! queue_finish_sub from queue_link_sub at
  [to_group, body 0, to_jnz, jnzF, to_group]

private c0_subexpr! queue_finish_end_sub from queue_finish_sub at
  [body 0]

private c0_subexpr! queue_finish_reset_sub from queue_finish_sub at
  [entry, body 0]

private theorem sep_q_to_hdr {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (H ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_q_from_hdr {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  framecalc using h

private theorem sep_q_to_l1 {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ (H ⋆ R)) m := by
  framecalc using h

private theorem sep_q_from_l1 {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ (H ⋆ R)) m) : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  framecalc using h

private theorem sep_q_to_sort {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ D ⋆ (H ⋆ B ⋆ C ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_q_from_sort {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ D ⋆ (H ⋆ B ⋆ C ⋆ E ⋆ R)) m) : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  framecalc using h

private theorem sep_q_to_lnk {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ B ⋆ C ⋆ D ⋆ (H ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_q_lnk_to_qfql {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (H ⋆ E ⋆ R)) m) : (H ⋆ D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_q_qfql_to_fin {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R))) m) : (H ⋆ A ⋆ E ⋆ (B ⋆ C ⋆ D ⋆ R)) m := by
  framecalc using h

private theorem sep_q_from_fin {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ E ⋆ (B ⋆ C ⋆ D ⋆ R)) m) : (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  framecalc using h

private theorem sep_lnk_focus_ws {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := by
  framecalc using h

private theorem sep_lnk_focus_ws_p {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := by
  framecalc using h

private theorem sep_fin_focus_hdr {H A E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ E ⋆ R) m) : (H ⋆ (A ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_fin_unfocus_hdr {H A E R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ E ⋆ R)) m) : (H ⋆ A ⋆ E ⋆ R) m := by
  framecalc using h

private theorem sep_l1_focus_fl {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := by
  framecalc using h

private theorem sep_l1_focus_ws {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_l1_unfocus_ws {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  framecalc using h

private theorem sep_l1_focus_q3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ R)) m := by
  framecalc using h

private theorem sep_l1_unfocus_q3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E ⋆ R)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  framecalc using h

private structure QLoop1Inv (qs qp qn ws : List (BitVec 32)) (ncv : Nat)
    (qlen i : BitVec 64) (qsL qpL qnL wsL : List (BitVec 32)) : Prop where
  hqlen : qlen.toNat ≤ i.toNat
  hi : i.toNat ≤ ncv
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv

private structure QSortInv (ws : List (BitVec 32)) (qlen ncv : Nat)
    (wsL : List (BitVec 32)) : Prop where
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv

private structure QHeapifyInv (ws : List (BitVec 32)) (qlen ncv : Nat)
    (start : BitVec 64) (wsL : List (BitVec 32)) : Prop where
  hst : start.toNat ≤ qlen
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv

private structure QHeapsortInv (ws : List (BitVec 32)) (qlen ncv : Nat)
    (endIdx : BitVec 64) (wsL : List (BitVec 32)) : Prop where
  hend : endIdx.toNat < qlen
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv

private structure QLinkInv (qs qp qn : List (BitVec 32)) (qlen : Nat)
    (i : BitVec 64) (qsL qpL qnL : List (BitVec 32)) : Prop where
  hi : i.toNat ≤ qlen
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length

private structure QLoop1BodyInv (qs qp qn ws : List (BitVec 32)) (i ncv : Nat)
    (qlen : BitVec 64) (qsL qpL qnL wsL : List (BitVec 32)) : Prop where
  hqlen : qlen.toNat ≤ i + 1
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  change (x.toNat + 1) % 2 ^ 64 = x.toNat + 1
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hx) (by decide : 2 ^ 32 + 1 < 2 ^ 64))

private theorem bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)

private theorem bv64_shr1_le (x : BitVec 64) : (x >>> 1#64).toNat ≤ x.toNat := by
  change x.toNat >>> 1 ≤ x.toNat
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

private theorem lt_pow62_of_lt32 {a b : Nat} (h1 : a < b) (h2 : b < 2 ^ 32) : a < 2 ^ 62 :=
  Nat.lt_trans h1 (Nat.lt_trans h2 (by decide : 2 ^ 32 < 2 ^ 62))

private theorem qinit_step_lo {wsL : List (BitVec 32)} {qlen i : BitVec 64} {ncv : Nat}
    (hi_lt : i.toNat < ncv) (hq_ws : qlen.toNat < wsL.length)
    (hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv) :
    ∀ k, k < qlen.toNat + 1 →
      ((wsL.set qlen.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hkq : k = qlen.toNat
  · subst hkq; rw [List.getElem?_set_self hq_ws, Option.getD_some]
    exact Nat.lt_of_le_of_lt (by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _) hi_lt
  · rw [List.getElem?_set_ne (Ne.symm hkq)]
    exact hlo k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkq)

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
    have h0 := hlo 0 (Nat.zero_lt_of_lt he)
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

private theorem hdr_set_search_idx_self (h0 : FullHdr) :
    h0.set_q_search_idx h0.q_search_idx = h0 := by
  cases h0; rfl

private theorem queue_finish_end_sub_wp (Γ : Env) {hp qlen : BitVec 64}
    {hE : FullHdr} {R_hdr : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {mE : Mem 64}
    (hmE : (Eq (hE.At hp) ⋆ R_hdr) mE)
    (hDone : ∀ mF, (Eq ((hE.set_q_cur_stamp qlen).At hp) ⋆ R_hdr) mF → Q () mF) :
    wp Γ Q X (queue_finish_end_sub hp qlen) mE := by
  unfold queue_finish_end_sub
  sym => fsteps; ftactic =>
    rename_i mF hmF
    first | exact hmF | exact hDone mF hmF

private theorem queue_finish_reset_sub_wp (Γ : Env) {hp qlen : BitVec 64}
    {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {Js_end : Cont []}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (hm1 : (Eq (h0.At hp) ⋆ R_hdr) m1)
    (hEnd : ∀ mE,
      (Eq (((h0.set_q_search_idx h0.q_search_idx).set_q_search_stamp qlen).At hp) ⋆ R_hdr) mE ∨
      (Eq (((h0.set_q_search_idx h0.q_last).set_q_search_stamp qlen).At hp) ⋆ R_hdr) mE →
      Js_end () mE) :
    wp Γ Q X (queue_finish_reset_sub hp qlen (Js_end, ())) m1 := by
  unfold queue_finish_reset_sub
  sym => fsteps; ftactic =>
    rename_i mE hmE
    first | exact Or.inr hmE | exact hEnd mE (Or.inr hmE)

private theorem queue_finish_sub_wp (Γ : Env) {hp ncv qsp flp qlen : BitVec 64}
    {h0 : FullHdr} {qsL fl : List (BitVec 32)} {Rpn : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m4 : Mem 64}
    (hqs_len : ncv.toNat ≤ qsL.length) (hfl_len : ncv.toNat ≤ fl.length)
    (hm4 : (Eq (h0.At hp) ⋆ array (t := i32) qsp qsL ⋆
      array (t := i32) flp fl ⋆ Rpn) m4)
    (hDone : ∀ (qsi' qss' : BitVec 64) (m' : Mem 64),
      (Eq ((((h0.set_q_search_idx qsi').set_q_search_stamp qss').set_q_cur_stamp qlen).At hp) ⋆
        array (t := i32) qsp qsL ⋆ array (t := i32) flp fl ⋆ Rpn) m' →
      Q () m') :
    wp Γ Q X (queue_finish_sub hp ncv qsp flp qlen) m4 := by
  refine wp_join_state (fun _ : BitVec 64 × BitVec 64 => ())
    (fun stE mE => (Eq (((h0.set_q_search_idx stE.1).set_q_search_stamp stE.2).At hp) ⋆
      array (t := i32) qsp qsL ⋆ array (t := i32) flp fl ⋆ Rpn) mE) ?_ ?_
  · rintro _ ⟨qsi', qss'⟩ mE hmE
    rw [Blocks.get_here]
    fsplit_wp (queue_finish_end_sub_wp Γ Q X (sep_fin_focus_hdr hmE) fun mF hmF =>
      hDone qsi' qss' mF (sep_fin_unfocus_hdr hmF))
  · intro Js_end hJs_end
    clear hDone
    refine wp_join_state (fun _ : Unit => ())
      (fun _ m1 => (Eq (h0.At hp) ⋆
        array (t := i32) qsp qsL ⋆ array (t := i32) flp fl ⋆ Rpn) m1) ?_ ?_
    · rintro _ ⟨⟩ m1 hm1
      rw [Blocks.get_here]; dsimp only
      have hEnd : ∀ mE,
          (Eq (((h0.set_q_search_idx h0.q_search_idx).set_q_search_stamp qlen).At hp) ⋆
            (array (t := i32) qsp qsL ⋆ array (t := i32) flp fl ⋆ Rpn)) mE ∨
          (Eq (((h0.set_q_search_idx h0.q_last).set_q_search_stamp qlen).At hp) ⋆
            (array (t := i32) qsp qsL ⋆ array (t := i32) flp fl ⋆ Rpn)) mE →
          Js_end () mE := fun mE hmE => by
        rcases hmE with hmE | hmE
        · exact hJs_end (h0.q_search_idx, qlen) mE (sep_fin_unfocus_hdr hmE)
        · exact hJs_end (h0.q_last, qlen) mE (sep_fin_unfocus_hdr hmE)
      fsplit_wp (queue_finish_reset_sub_wp Γ Q X (sep_fin_focus_hdr hm1) hEnd)
    · intro Js_1 hJs_1
      sym =>
        fstep
        fstep
        fstep
        fstep
        · ftactic =>
            have hsi_fl : h0.q_search_idx.toNat < fl.length := Nat.lt_of_lt_of_le hc hfl_len
            have hsi_lt_qs : h0.q_search_idx.toNat < qsL.length := Nat.lt_of_lt_of_le hc hqs_len
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i mE hmE
                  exact hJs_end
                    (h0.q_search_idx, (qsL[h0.q_search_idx.toNat]'hsi_lt_qs).setWidth 64) mE
                    (by
                      dsimp only
                      rw [hdr_set_search_idx_self]
                      simpa only [Std.ExtHashMap.sep_assoc] using hmE)
              · ftactic => exact hJs_1 () _ hm4
        · ftactic => exact hJs_1 () _ hm4

private theorem queue_link_prev_sub_wp (Γ : Env) {wsp i : BitVec 64}
    {ws2 : List (BitVec 32)} {R_ws : Mem 64 → Prop} {Jp : Cont [i32]}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m4 : Mem 64}
    (hi_ws2 : i.toNat < ws2.length) (hi_bd62 : i.toNat < 2 ^ 62)
    (hm4 : (array (t := i32) wsp ws2 ⋆ R_ws) m4)
    (hJp : ∀ prev m', m' = m4 → Jp (prev, ()) m') :
    wp Γ Q X (queue_link_prev_sub wsp i (Jp, ())) m4 := by
  unfold queue_link_prev_sub
  sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic =>
        have hi_pos : 0 < i.toNat := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
        have him1 : (i - 1#64).toNat = i.toNat - 1 := bv64_sub1_toNat hi_pos
        have him1_ws2 : (i - 1#64).toNat < ws2.length := by
          rw [him1]; exact Nat.lt_trans (Nat.sub_lt hi_pos (by decide)) hi_ws2
        have him1_bd62 : (i - 1#64).toNat < 2 ^ 62 := by
          rw [him1]; exact Nat.lt_trans (Nat.sub_lt hi_pos (by decide)) hi_bd62
        sym => fsteps; ftactic => rfl

private theorem queue_link_nxt_sub_wp (Γ : Env) {wsp qlen i : BitVec 64}
    {ws2 : List (BitVec 32)} {R_ws : Mem 64 → Prop} {Jn : Cont [i32]}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m4p : Mem 64}
    (hi1 : (i + 1#64).toNat = i.toNat + 1)
    (hqlen_ws : qlen.toNat ≤ ws2.length) (hqlen_bd32 : qlen.toNat < 2 ^ 32)
    (hm4p : (array (t := i32) wsp ws2 ⋆ R_ws) m4p)
    (hJn : ∀ nxt m', m' = m4p → Jn (nxt, ()) m') :
    wp Γ Q X (queue_link_nxt_sub wsp qlen i (Jn, ())) m4p := by
  unfold queue_link_nxt_sub
  sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic =>
        have hi1_lt : (i + 1#64).toNat < qlen.toNat :=
          Nat.lt_of_not_le (by rwa [← BitVec.toNat_add] at hc)
        have hi1_ws2 : (i + 1#64).toNat < ws2.length :=
          Nat.lt_of_lt_of_le hi1_lt hqlen_ws
        have hi1_ws2' : i.toNat + 1 < ws2.length := hi1 ▸ hi1_ws2
        have hi1_bd62 : (i + 1#64).toNat < 2 ^ 62 :=
          lt_pow62_of_lt32 hi1_lt hqlen_bd32
        sym => fsteps; ftactic => rfl

private theorem queue_post_link_sub_wp (Γ : Env) {hp ncv qlen : BitVec 64}
    {h : FullHdr} {qsL qpL qnL ws ws2 fl : List (BitVec 32)} {R : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m4 : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32)
    (hqlen_pos : 0 < qlen.toNat) (hqlen_le : qlen.toNat ≤ ncv.toNat)
    (hqs4_len : ncv.toNat ≤ qsL.length) (hfl_len : ncv.toNat ≤ fl.length)
    (hws2_ge : ncv.toNat ≤ ws2.length) (hws2_len : ws2.length = ws.length)
    (hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.wsort ws2 ⋆
      (array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.q_prev qpL ⋆
        array (t := i32) h.q_next qnL ⋆ array (t := i32) h.flags fl ⋆ R)) m4)
    (hDone : ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = ws.length →
      (Eq ((compactQueueUpdHdr h qf' ql' qsi' qss' qcs').At hp) ⋆
        array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.q_prev qpL ⋆
        array (t := i32) h.q_next qnL ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.flags fl ⋆ R) m' →
      Q () m') :
    wp Γ Q X (queue_post_link_sub hp ncv h.q_stamp h.wsort h.flags qlen) m4 := by
  have hqlen_ws : qlen.toNat ≤ ws2.length := Nat.le_trans hqlen_le hws2_ge
  have h0_lt : 0 < ws2.length := Nat.lt_of_lt_of_le hqlen_pos hqlen_ws
  have hqm1_lt : qlen.toNat - 1 < ws2.length :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hqlen_pos (by decide)) hqlen_ws
  have hqm1_eq : (qlen - 1#64).toNat = qlen.toNat - 1 := bv64_sub1_toNat hqlen_pos
  have hqm1_bv : (qlen - 1#64).toNat < ws2.length := hqm1_eq.symm ▸ hqm1_lt
  have hqm1_bd62 : (qlen - 1#64).toNat < 2 ^ 62 :=
    lt_pow62_of_lt32 (by rw [hqm1_eq]; exact Nat.sub_lt hqlen_pos (by decide))
      (Nat.lt_of_le_of_lt hqlen_le hncv_bd)
  unfold queue_post_link_sub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m4b hm4b
      let qf' := (ws2[0]'h0_lt).setWidth 64
      let ql' := (ws2[qlen.toNat - 1]'hqm1_lt).setWidth 64
      obtain ⟨h0, hh0⟩ : ∃ h0 : FullHdr, h0 = (h.set_q_first qf').set_q_last ql' := ⟨_, rfl⟩
      have hm4b' : (Eq (h0.At hp) ⋆ (array (t := i32) h.wsort ws2 ⋆
          (array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.q_prev qpL ⋆
            array (t := i32) h.q_next qnL ⋆ array (t := i32) h.flags fl ⋆ R))) m4b := by
        rw [hh0]; simpa only [Std.ExtHashMap.sep_assoc] using hm4b
      have hDone0 : ∀ (qsi' qss' : BitVec 64) (m' : Mem 64),
          (Eq ((((h0.set_q_search_idx qsi').set_q_search_stamp qss').set_q_cur_stamp qlen).At hp) ⋆
            array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.flags fl ⋆
            (array (t := i32) h.q_prev qpL ⋆ array (t := i32) h.q_next qnL ⋆
              array (t := i32) h.wsort ws2 ⋆ R)) m' → Q () m' :=
        fun qsi' qss' m' hm' => by
          rw [hh0, ← compactQueueUpdHdr_eq] at hm'
          exact hDone qf' ql' qsi' qss' qlen ws2 m' hws2_len (sep_q_from_fin hm')
      fsplit_wp (queue_finish_sub_wp (h0 := h0) Γ Q X hqs4_len hfl_len
        (sep_q_qfql_to_fin hm4b') hDone0)

private theorem queue_link_loop_wp (Γ : Env)
    {hp ncv qsp qpp qnp wsp flp qlen : BitVec 64}
    {qs qp qn ws2 : List (BitVec 32)} {R_lnk : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m2 : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32) (hqlen_le : qlen.toNat ≤ ncv.toNat)
    (hqs_len : ncv.toNat ≤ qs.length) (hqp_len : ncv.toNat ≤ qp.length)
    (hqn_len : ncv.toNat ≤ qn.length) (hws2_ge : ncv.toNat ≤ ws2.length)
    (hlo : ∀ k, k < qlen.toNat → (ws2[k]?.getD 0#32).toNat < ncv.toNat)
    (hm2 : (array (t := i32) qsp qs ⋆ array (t := i32) qpp qp ⋆
      array (t := i32) qnp qn ⋆ array (t := i32) wsp ws2 ⋆ R_lnk) m2)
    (hExit : ∀ (qsL qpL qnL : List (BitVec 32)) (m4 : Mem 64),
      qsL.length = qs.length → qpL.length = qp.length → qnL.length = qn.length →
      (array (t := i32) qsp qsL ⋆ array (t := i32) qpp qpL ⋆
        array (t := i32) qnp qnL ⋆ array (t := i32) wsp ws2 ⋆ R_lnk) m4 →
      wp Γ Q X (queue_post_link_sub hp ncv qsp wsp flp qlen) m4) :
    wp Γ Q X (queue_link_sub hp ncv qsp qpp qnp wsp flp qlen) m2 := by
  unfold queue_link_sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun i : BitVec 64 => (i, ()))
        (fun i => qlen.toNat - i.toNat)
        (fun i m4 => ∃ qsL qpL qnL,
          QLinkInv qs qp qn qlen.toNat i qsL qpL qnL ∧
          (array (t := i32) qsp qsL ⋆ array (t := i32) qpp qpL ⋆
            array (t := i32) qnp qnL ⋆ array (t := i32) wsp ws2 ⋆ R_lnk) m4)
        ?_ ?_
      · intro J4 hJ4
        exact hJ4 0#64 m2 ⟨qs, qp, qn, ⟨Nat.zero_le _, rfl, rfl, rfl⟩, hm2⟩
      · rintro J4 i m4 ⟨qsL, qpL, qnL, st4, hm4⟩ hstep4
        clear hm2
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep
          fstep
          · ftactic =>
              clear hExit
              have hi_ncv : i.toNat < ncv.toNat := Nat.lt_of_lt_of_le hc hqlen_le
              have hi_bd62 : i.toNat < 2 ^ 62 := lt_pow62_of_lt32 hi_ncv hncv_bd
              have hi_ws2 : i.toNat < ws2.length := Nat.lt_of_lt_of_le hi_ncv hws2_ge
              let v := ws2[i.toNat]'hi_ws2
              have hv_lt_ncv : v.toNat < ncv.toNat := by
                have htmp := hlo i.toNat hc
                rwa [List.getElem?_eq_getElem hi_ws2, Option.getD_some] at htmp
              have hv_qp : v.toNat < qpL.length := by
                rw [st4.hqp]; exact Nat.lt_of_lt_of_le hv_lt_ncv hqp_len
              have hv_qn : v.toNat < qnL.length := by
                rw [st4.hqn]; exact Nat.lt_of_lt_of_le hv_lt_ncv hqn_len
              have hv_qs : v.toNat < qsL.length := by
                rw [st4.hqs]; exact Nat.lt_of_lt_of_le hv_lt_ncv hqs_len
              have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                bv64_add1_toNat (Nat.lt_trans hi_ncv hncv_bd)
              sym =>
                fsteps_nogrp
                ftactic =>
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
                          sym =>
                            fsteps
                            · ftactic =>
                                erw [hi1]; exact Nat.sub_lt_sub_left hc (Nat.lt_succ_self _)
                            · ftactic =>
                                exact ⟨qsL.set v.toNat ((i + 1).setWidth 32),
                                  qpL.set v.toNat prev, qnL.set v.toNat nxt,
                                  ⟨by erw [hi1]; exact hc,
                                    by rw [List.length_set]; exact st4.hqs,
                                    by rw [List.length_set]; exact st4.hqp,
                                    by rw [List.length_set]; exact st4.hqn⟩,
                                  by framecalc⟩
                        · intro Jn hJn
                          fsplit_wp (queue_link_nxt_sub_wp Γ Q X hi1
                            (Nat.le_trans hqlen_le hws2_ge)
                            (Nat.lt_of_le_of_lt hqlen_le hncv_bd)
                            (sep_lnk_focus_ws_p hm4p) hJn)
                  · intro Jp hJp
                    fsplit_wp (queue_link_prev_sub_wp Γ Q X hi_ws2 hi_bd62
                      (sep_lnk_focus_ws hm4) hJp)
          · ftactic =>
              fsplit_wp (hExit qsL qpL qnL m4 st4.hqs st4.hqp st4.hqn hm4)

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
  refine queue_link_loop_wp Γ Q X hncv_bd hqlen_le hqs_len hqp_len hqn_len hws2_ge hlo
    (sep_q_to_lnk hm2) ?_
  intro qsL qpL qnL m4 hqs hqp hqn hm4
  have hqs4_len : ncv.toNat ≤ qsL.length := by rw [hqs]; exact hqs_len
  exact queue_post_link_sub_wp Γ Q X hncv_bd hqlen_pos hqlen_le hqs4_len hfl_len hws2_ge hws2_len
    (sep_q_lnk_to_qfql hm4) fun qf' ql' qsi' qss' qcs' ws' m' hws' hm' =>
      hQ qf' ql' qsi' qss' qcs' qsL qpL qnL ws' m' hqs hqp hqn hws' hm'

private theorem queue_sort2_sub_wp {Γ : Env}
    (hsift : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec)
    {qlen ncv : BitVec 64} {qStampPtr wsortPtr : BitVec 64}
    {qsL ws wsH : List (BitVec 32)} {Ro : Mem 64 → Prop}
    {J2 : Cont []} (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m3 : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32) (hqlen_gt1 : 1 < qlen.toNat)
    (hqlen_le : qlen.toNat ≤ ncv.toNat)
    (hqs_len : ncv.toNat ≤ qsL.length) (hws_len : ncv.toNat ≤ ws.length)
    (hwsH_len : wsH.length = ws.length)
    (hloH : ∀ k, k < qlen.toNat → (wsH[k]?.getD 0#32).toNat < ncv.toNat)
    (hm3 : (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr wsH ⋆ Ro) m3)
    (hJ2 : ∀ (wsL : List (BitVec 32)) (m2 : Mem 64),
      QSortInv ws qlen.toNat ncv.toNat wsL →
      (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr wsL ⋆ Ro) m2 →
      J2 () m2) :
    wp Γ Q X (queue_sort2_sub qStampPtr wsortPtr qlen (J2, ())) m3 := by
  unfold queue_sort2_sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun endIdx : BitVec 64 => (endIdx, ()))
        (fun endIdx => endIdx.toNat)
        (fun endIdx m4 => ∃ wsL,
          QHeapsortInv ws qlen.toNat ncv.toNat endIdx wsL ∧
          (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr wsL ⋆ Ro) m4)
        ?_ ?_
      · intro J4 hJ4
        have hql_pos : 0 < qlen.toNat := Nat.lt_trans (by decide) hqlen_gt1
        exact hJ4 (qlen - 1#64) m3 ⟨wsH,
          ⟨by erw [bv64_sub1_toNat hql_pos]; exact Nat.sub_lt hql_pos (by decide),
            hwsH_len, hloH⟩, hm3⟩
      · rintro J4 endIdx m4 ⟨wsL, st4, hm4⟩ hstep4
        clear hm3
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hJ2
              have he_pos : 0 < endIdx.toNat := hc
              have hql_ws : qlen.toNat ≤ ws.length := Nat.le_trans hqlen_le hws_len
              have h0_lt : 0 < wsL.length := by
                rw [st4.hlen]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (by decide) hqlen_gt1) hql_ws
              have he_lt : endIdx.toNat < wsL.length := by
                rw [st4.hlen]; exact Nat.lt_of_lt_of_le st4.hend hql_ws
              have he_bd62 : endIdx.toNat < 2 ^ 62 :=
                lt_pow62_of_lt32 (Nat.lt_of_lt_of_le st4.hend hqlen_le) hncv_bd
              have he_lt' : endIdx.toNat < (wsL.set 0 (wsL[endIdx.toNat]'he_lt)).length := by
                rw [List.length_set]; exact he_lt
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pk1 hpk1 _ _ m4b pk2 hpk2 _ hm4b
                  let ws2 := (wsL.set 0 (wsL[endIdx.toNat]'he_lt)).set
                    endIdx.toNat (wsL[0]'h0_lt)
                  have hlo_sw : ∀ k, k < qlen.toNat → (ws2[k]?.getD 0#32).toNat < ncv.toNat :=
                    qswap_lo st4.hend he_lt h0_lt st4.hlo
                  have hws2_len : ws2.length = ws.length := by
                    dsimp only [ws2]; rw [List.length_set, List.length_set, st4.hlen]
                  let Ps : Post [] := fun _ m' =>
                    ∃ ws' : List (BitVec 32),
                      ws'.length = ws2.length ∧
                      (∀ k, endIdx.toNat ≤ k → ws'[k]? = ws2[k]?) ∧
                      (∀ k, k < endIdx.toNat →
                        ∃ j, j < endIdx.toNat ∧ ws'[k]? = ws2[j]?) ∧
                      (array (t := i32) qStampPtr qsL ⋆
                        array (t := i32) wsortPtr ws' ⋆ Ro) m'
                  unfold wp; dsimp only [vals, Arg.val]
                  refine ⟨Ps, X, hsift _ m4b Ps X ?_,
                    fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                  · refine ⟨qsL, ws2, Ro, he_pos,
                      by rw [hws2_len]; exact Nat.le_trans (Nat.le_of_lt st4.hend) hql_ws,
                      he_bd62, fun k hk => Nat.lt_of_lt_of_le
                        (hlo_sw k (Nat.lt_trans hk st4.hend)) hqs_len,
                      by rw [hpk2, hpk1] at hm4b
                         simpa only [Std.ExtHashMap.sep_assoc] using hm4b,
                      fun ws' m' hlen' hhi' hlo' hm' => ⟨ws', hlen', hhi', hlo', hm'⟩⟩
                  · rcases hm' with ⟨ws', hlen', hhi', hlo', hm''⟩
                    have hlo_all' := qsort_lo_of_sift (Nat.le_of_lt st4.hend) hlo_sw hhi' hlo'
                    have hem1_eq : (endIdx - 1#64).toNat = endIdx.toNat - 1 :=
                      bv64_sub1_toNat he_pos
                    sym =>
                      fsteps
                      · ftactic => erw [hem1_eq]; exact Nat.sub_lt he_pos (by decide)
                      · ftactic =>
                          exact ⟨ws', ⟨by
                            erw [hem1_eq]
                            exact Nat.lt_trans (Nat.sub_lt he_pos (by decide)) st4.hend,
                            by rw [hlen', hws2_len], hlo_all'⟩, hm''⟩
          · ftactic =>
              exact hJ2 wsL m4 ⟨st4.hlen, st4.hlo⟩ hm4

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
    (hJ2 : ∀ (ws2 : List (BitVec 32)) (m2 : Mem 64),
      QSortInv ws qlen.toNat ncv.toNat ws2 →
      (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr ws2 ⋆ Ro) m2 →
      J2 () m2) :
    wp Γ Q X (queue_heapsort_sub qStampPtr wsortPtr qlen (J2, ()) (qlen >>> 1#64)) m1 := by
  have hsh_le : (qlen >>> 1#64).toNat ≤ qlen.toNat := bv64_shr1_le qlen
  unfold queue_heapsort_sub
  refine wp_while_state
    (fun start : BitVec 64 => (start, ()))
    (fun start => start.toNat)
    (fun start m2 => ∃ wsH,
      QHeapifyInv ws qlen.toNat ncv.toNat start wsH ∧
      (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr wsH ⋆ Ro) m2)
    ?_ ?_
  · intro J3 hJ3
    exact hJ3 (qlen >>> 1#64) m1 ⟨wsL, ⟨hsh_le, hwsL_len, hlo1⟩, hm1⟩
  · rintro J3 start m3 ⟨wsH, st3, hm3⟩ hstep3
    clear hm1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep
      fstep
      · ftactic =>
          clear hJ2
          have hst_pos : 0 < start.toNat := hc
          have hstm1_eq : (start - 1#64).toNat = start.toNat - 1 := bv64_sub1_toNat hst_pos
          have hstm1_lt : (start - 1#64).toNat < qlen.toNat := by
            rw [hstm1_eq]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hst_pos (by decide)) st3.hst
          sym =>
            fsteps_nogrp
            ftactic =>
              let Ps : Post [] := fun _ m' =>
                ∃ ws' : List (BitVec 32),
                  ws'.length = wsH.length ∧
                  (∀ k, qlen.toNat ≤ k → ws'[k]? = wsH[k]?) ∧
                  (∀ k, k < qlen.toNat → ∃ j, j < qlen.toNat ∧ ws'[k]? = wsH[j]?) ∧
                  (array (t := i32) qStampPtr qsL ⋆ array (t := i32) wsortPtr ws' ⋆ Ro) m'
              unfold wp; dsimp only [vals, Arg.val]
              refine ⟨Ps, X, hsift _ m3 Ps X ?_, fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
              · refine ⟨qsL, wsH, Ro, hstm1_lt,
                  by rw [st3.hlen]; exact Nat.le_trans hqlen_le hws_len,
                  Nat.lt_of_le_of_lt hqlen_le (Nat.lt_trans hncv_bd (by decide)),
                  fun k hk => Nat.lt_of_lt_of_le (st3.hlo k hk) hqs_len, hm3,
                  fun ws' m' hlen' hhi' hlo' hm' => ⟨ws', hlen', hhi', hlo', hm'⟩⟩
              · rcases hm' with ⟨ws', hlen', hhi', hlo', hm''⟩
                have hlo_all' := qsort_lo_of_sift (Nat.le_refl _) st3.hlo hhi' hlo'
                sym => fstep; ftactic =>
                  exact hstep3 (start - 1#64) m'
                    (by rw [hstm1_eq]; exact Nat.sub_lt hst_pos (by decide))
                    ⟨ws', ⟨Nat.le_of_lt hstm1_lt, by rw [hlen', st3.hlen], hlo_all'⟩, hm''⟩
      · ftactic =>
          fsplit_wp (queue_sort2_sub_wp hsift Q X hncv_bd hqlen_gt1 hqlen_le hqs_len hws_len
            st3.hlen st3.hlo hm3 hJ2)

private theorem queue_empty_sub_wp (Γ : Env) {hp : BitVec 64} {h : FullHdr}
    {R_hdr : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (hm1 : (Eq (h.At hp) ⋆ R_hdr) m1)
    (hDone : ∀ m',
      (Eq ((compactQueueUpdHdr h 0xFFFFFFFF#64 0xFFFFFFFF#64
        0xFFFFFFFF#64 0#64 0#64).At hp) ⋆ R_hdr) m' → Q () m') :
    wp Γ Q X (queue_empty_sub hp) m1 := by
  unfold queue_empty_sub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' hm'
      rw [show ((((((h.set_q_first 0xFFFFFFFF#64).set_q_last 0xFFFFFFFF#64).set_q_search_idx
          0xFFFFFFFF#64).set_q_search_stamp 0#64).set_q_cur_stamp 0#64).toBytes.At hp) =
        (compactQueueUpdHdr h 0xFFFFFFFF#64 0xFFFFFFFF#64 0xFFFFFFFF#64 0#64 0#64).At hp by
        rw [compactQueueUpdHdr_eq]] at hm'
      exact hm'

private theorem queue_post_loop1_sub_wp (Γ : Env)
    (hsift : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec)
    {hp ncv qlen i : BitVec 64} {h : FullHdr}
    {qs qp qn ws qsL qpL qnL wsL fl : List (BitVec 32)} {R : Mem 64 → Prop}
    (st1 : QLoop1Inv qs qp qn ws ncv.toNat qlen i qsL qpL qnL wsL)
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32)
    (hqs_len : ncv.toNat ≤ qs.length) (hqp_len : ncv.toNat ≤ qp.length)
    (hqn_len : ncv.toNat ≤ qn.length) (hws_len : ncv.toNat ≤ ws.length)
    (hfl_len : ncv.toNat ≤ fl.length)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qsL ⋆
      array (t := i32) h.q_prev qpL ⋆ array (t := i32) h.q_next qnL ⋆
      array (t := i32) h.wsort wsL ⋆ array (t := i32) h.flags fl ⋆ R) m1)
    (hQ : ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (qs' qp' qn' ws' : List (BitVec 32))
        (m' : Mem 64),
      let h' := compactQueueUpdHdr h qf' ql' qsi' qss' qcs'
      qs'.length = qs.length → qp'.length = qp.length →
      qn'.length = qn.length → ws'.length = ws.length →
      (Eq (h'.At hp) ⋆ array (t := i32) h.q_stamp qs' ⋆ array (t := i32) h.q_prev qp' ⋆
        array (t := i32) h.q_next qn' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.flags fl ⋆ R) m' →
      Q () m') :
    wp Γ Q X
      (queue_post_loop1_sub hp ncv h.q_stamp h.q_prev h.q_next h.wsort h.flags qlen) m1 := by
  unfold queue_post_loop1_sub
  sym =>
    fstep
    fstep
    · ftactic =>
        fsplit_wp (queue_empty_sub_wp Γ Q X (sep_q_to_hdr hm1) fun m' hm' =>
          hQ 0xFFFFFFFF#64 0xFFFFFFFF#64 0xFFFFFFFF#64 0#64 0#64
            qsL qpL qnL wsL m' st1.hqs st1.hqp st1.hqn st1.hlen
            (sep_q_from_hdr hm'))
    · ftactic =>
        have hqlen_le : qlen.toNat ≤ ncv.toNat := Nat.le_trans st1.hqlen st1.hi
        have hqlen_pos : 0 < qlen.toNat :=
          Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
        refine wp_join_state
          (fun _ : Unit => ())
          (fun _ m2 => ∃ ws2,
            QSortInv ws qlen.toNat ncv.toNat ws2 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qsL ⋆
              array (t := i32) h.q_prev qpL ⋆ array (t := i32) h.q_next qnL ⋆
              array (t := i32) h.wsort ws2 ⋆ array (t := i32) h.flags fl ⋆ R) m2)
          ?_ ?_
        · rintro _ ⟨⟩ m2 ⟨ws2, st2, hm2⟩
          clear hm1 hsift
          rw [Blocks.get_here]
          have hqs1 : ncv.toNat ≤ qsL.length := by rw [st1.hqs]; exact hqs_len
          have hqp1 : ncv.toNat ≤ qpL.length := by rw [st1.hqp]; exact hqp_len
          have hqn1 : ncv.toNat ≤ qnL.length := by rw [st1.hqn]; exact hqn_len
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
                have hgt1 : 1 < qlen.toNat := hc
                have hqs1 : ncv.toNat ≤ qsL.length := by rw [st1.hqs]; exact hqs_len
                fsplit_wp (queue_heapsort_sub_wp hsift Q X hncv_bd hgt1 hqlen_le
                  hqs1 hws_len st1.hlen st1.hlo (sep_q_to_sort hm1)
                  fun ws2 m2 st2 hm2 => hJ2 () m2 ⟨ws2, st2, sep_q_from_sort hm2⟩)
            · ftactic =>
                exact hJ2 () m1 ⟨wsL, ⟨st1.hlen, st1.hlo⟩, hm1⟩

private theorem queue_loop1_ws_sub_wp (Γ : Env) {wsp qlen i : BitVec 64}
    {wsL : List (BitVec 32)} {R_ws : Mem 64 → Prop} {Js_1 : Cont [i64]}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (_hq_bd62 : qlen.toNat < 2 ^ 62) (hq_ws : qlen.toNat < wsL.length)
    (hm1 : (array (t := i32) wsp wsL ⋆ R_ws) m1)
    (hJs_1 : ∀ m2,
      (array (t := i32) wsp (wsL.set qlen.toNat (i.setWidth 32)) ⋆ R_ws) m2 →
      Js_1 (qlen + 1, ()) m2) :
    wp Γ Q X (queue_loop1_ws_sub wsp qlen i (Js_1, ())) m1 := by
  unfold queue_loop1_ws_sub
  sym => fsteps; ftactic =>
    rename_i pk hpk _ hm2
    rw [hpk] at hm2
    exact hm2

private theorem queue_loop1_q3_sub_wp (Γ : Env) {qsp qpp qnp qlen i : BitVec 64}
    {qsL qpL qnL : List (BitVec 32)} {R_q3 : Mem 64 → Prop} {Js_1 : Cont [i64]}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (_hi_bd62 : i.toNat < 2 ^ 62)
    (hi_qs : i.toNat < qsL.length) (hi_qp : i.toNat < qpL.length) (hi_qn : i.toNat < qnL.length)
    (hm1 : (array (t := i32) qsp qsL ⋆ array (t := i32) qpp qpL ⋆
      array (t := i32) qnp qnL ⋆ R_q3) m1)
    (hJs_1 : ∀ m2,
      (array (t := i32) qsp (qsL.set i.toNat 0#32) ⋆
        (array (t := i32) qpp (qpL.set i.toNat 0xFFFFFFFF#32) ⋆
          (array (t := i32) qnp (qnL.set i.toNat 0xFFFFFFFF#32) ⋆ R_q3))) m2 →
      Js_1 (qlen, ()) m2) :
    wp Γ Q X (queue_loop1_q3_sub qsp qpp qnp qlen i (Js_1, ())) m1 := by
  unfold queue_loop1_q3_sub
  sym => fsteps; ftactic =>
    rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ hm2
    rw [hpk1, hpk2, hpk3] at hm2
    exact hm2

private theorem queue_loop1_fl_check_wp (Γ : Env)
    {qsp qpp qnp wsp flp qlen i : BitVec 64}
    {fl : List (BitVec 32)} {R_fl : Mem 64 → Prop} {Js_1 : Cont [i64]}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m1 : Mem 64}
    (_hi_bd62 : i.toNat < 2 ^ 62) (hi_fl : i.toNat < fl.length)
    (hm1_fl : (array (t := i32) flp fl ⋆ R_fl) m1)
    (hT : wp Γ Q X (queue_loop1_ws_sub wsp qlen i (Js_1, ())) m1)
    (hF : wp Γ Q X (queue_loop1_q3_sub qsp qpp qnp qlen i (Js_1, ())) m1) :
    wp Γ Q X (queue_loop1_fl_sub qsp qpp qnp wsp flp qlen i (Js_1, ())) m1 := by
  unfold queue_loop1_fl_sub
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic => fsplit_wp hT
    · ftactic => fsplit_wp hF

private theorem queue_loop1_sub_wp (Γ : Env)
    {hp ncv qsp qpp qnp wsp flp : BitVec 64}
    {qs qp qn ws fl : List (BitVec 32)} {R_l1 : Mem 64 → Prop}
    (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m : Mem 64}
    (hncv_bd : ncv.toNat < 2 ^ 32)
    (hqs_len : ncv.toNat ≤ qs.length) (hqp_len : ncv.toNat ≤ qp.length)
    (hqn_len : ncv.toNat ≤ qn.length) (hws_len : ncv.toNat ≤ ws.length)
    (hfl_len : ncv.toNat ≤ fl.length)
    (hm : (array (t := i32) qsp qs ⋆ array (t := i32) qpp qp ⋆
      array (t := i32) qnp qn ⋆ array (t := i32) wsp ws ⋆
      array (t := i32) flp fl ⋆ R_l1) m)
    (hExit : ∀ (qlen i : BitVec 64) (qsL qpL qnL wsL : List (BitVec 32)) (m1 : Mem 64),
      QLoop1Inv qs qp qn ws ncv.toNat qlen i qsL qpL qnL wsL →
      (array (t := i32) qsp qsL ⋆ array (t := i32) qpp qpL ⋆
        array (t := i32) qnp qnL ⋆ array (t := i32) wsp wsL ⋆
        array (t := i32) flp fl ⋆ R_l1) m1 →
      wp Γ Q X (queue_post_loop1_sub hp ncv qsp qpp qnp wsp flp qlen) m1) :
    wp Γ Q X (queue_loop1_sub hp ncv qsp qpp qnp wsp flp) m := by
  unfold queue_loop1_sub
  refine wp_while_state
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p => ncv.toNat - p.2.toNat)
    (fun p m1 => ∃ qsL qpL qnL wsL,
      QLoop1Inv qs qp qn ws ncv.toNat p.1 p.2 qsL qpL qnL wsL ∧
      (array (t := i32) qsp qsL ⋆ array (t := i32) qpp qpL ⋆
        array (t := i32) qnp qnL ⋆ array (t := i32) wsp wsL ⋆
        array (t := i32) flp fl ⋆ R_l1) m1)
    ?_ ?_
  · intro J1 hJ1
    exact hJ1 (0#64, 0#64) m ⟨qs, qp, qn, ws,
      ⟨Nat.le_refl _, Nat.zero_le _, rfl, rfl, rfl, rfl,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩, hm⟩
  · rintro J1 ⟨qlen, i⟩ m1 ⟨qsL, qpL, qnL, wsL, st1, hm1⟩ hstep1
    clear hm
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep
      fstep
      · ftactic =>
          clear hExit
          refine wp_join_state
            (fun qlen' : BitVec 64 => (qlen', ()))
            (fun qlen' m2 => ∃ qsB qpB qnB wsB,
              QLoop1BodyInv qs qp qn ws i.toNat ncv.toNat qlen' qsB qpB qnB wsB ∧
              (array (t := i32) qsp qsB ⋆ array (t := i32) qpp qpB ⋆
                array (t := i32) qnp qnB ⋆ array (t := i32) wsp wsB ⋆
                array (t := i32) flp fl ⋆ R_l1) m2)
            ?_ ?_
          · rintro _ qlen' m2 ⟨qsB, qpB, qnB, wsB, stB, hm2⟩
            rw [Blocks.get_here]; dsimp only
            sym => fsteps; ftactic =>
              have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                bv64_add1_toNat (Nat.lt_trans hc hncv_bd)
              exact hstep1 (qlen', i + 1#64) m2
                (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hc (Nat.lt_succ_self _))
                ⟨qsB, qpB, qnB, wsB,
                  ⟨by rw [hi1]; exact stB.hqlen, by rw [hi1]; exact hc,
                    stB.hqs, stB.hqp, stB.hqn, stB.hlen, stB.hlo⟩, hm2⟩
          · intro Js_1 hJs_1
            clear hstep1
            have hi_lt : i.toNat < ncv.toNat := hc
            have hi_bd62 : i.toNat < 2 ^ 62 := lt_pow62_of_lt32 hi_lt hncv_bd
            have hi_fl : i.toNat < fl.length := Nat.lt_of_lt_of_le hi_lt hfl_len
            have hT1 := queue_loop1_ws_sub_wp Γ Q X
              (lt_pow62_of_lt32 (Nat.lt_of_le_of_lt st1.hqlen hi_lt) hncv_bd)
              (by
                rw [st1.hlen]
                exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt st1.hqlen hi_lt) hws_len)
              (sep_l1_focus_ws hm1) fun m2 hm2 => by
                have hq_ncv : qlen.toNat < ncv.toNat := Nat.lt_of_le_of_lt st1.hqlen hi_lt
                have hq_ws : qlen.toNat < wsL.length := by
                  rw [st1.hlen]; exact Nat.lt_of_lt_of_le hq_ncv hws_len
                have hq1 : (qlen + 1).toNat = qlen.toNat + 1 :=
                  bv64_add1_toNat (Nat.lt_trans hq_ncv hncv_bd)
                have hlo' : ∀ j, j < (qlen + 1).toNat →
                    ((wsL.set qlen.toNat (i.setWidth 32))[j]?.getD 0#32).toNat < ncv.toNat := by
                  rw [hq1]; exact qinit_step_lo hi_lt hq_ws st1.hlo
                exact hJs_1 (qlen + 1) m2
                  ⟨qsL, qpL, qnL, wsL.set qlen.toNat (i.setWidth 32),
                    ⟨by rw [hq1]; exact Nat.succ_le_succ st1.hqlen,
                      st1.hqs, st1.hqp, st1.hqn,
                      by rw [List.length_set]; exact st1.hlen, hlo'⟩,
                    sep_l1_unfocus_ws hm2⟩
            have hF1 := queue_loop1_q3_sub_wp Γ Q X hi_bd62
              (by rw [st1.hqs]; exact Nat.lt_of_lt_of_le hi_lt hqs_len)
              (by rw [st1.hqp]; exact Nat.lt_of_lt_of_le hi_lt hqp_len)
              (by rw [st1.hqn]; exact Nat.lt_of_lt_of_le hi_lt hqn_len)
              (sep_l1_focus_q3 hm1) fun m2 hm2 =>
                hJs_1 qlen m2
                  ⟨qsL.set i.toNat 0#32, qpL.set i.toNat 0xFFFFFFFF#32,
                    qnL.set i.toNat 0xFFFFFFFF#32, wsL,
                    ⟨Nat.le_succ_of_le st1.hqlen,
                      by rw [List.length_set]; exact st1.hqs,
                      by rw [List.length_set]; exact st1.hqp,
                      by rw [List.length_set]; exact st1.hqn,
                      st1.hlen, st1.hlo⟩,
                    sep_l1_unfocus_q3 hm2⟩
            fsplit_wp (queue_loop1_fl_check_wp Γ Q X hi_bd62 hi_fl (sep_l1_focus_fl hm1) hT1 hF1)
      · ftactic =>
          fsplit_wp (hExit qlen i qsL qpL qnL wsL m1 st1 hm1)

private theorem queue_entry_wp (Γ : Env) {hp ncv : BitVec 64} {h : FullHdr}
    {R_prol : Mem 64 → Prop} (Q : Tup Val [] → Mem 64 → Prop) (X : XPost) {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ R_prol) m)
    (hNext : wp Γ Q X
      (queue_loop1_sub hp ncv h.q_stamp h.q_prev h.q_next h.wsort h.flags) m) :
    Func.wp Γ kissat_compact_queue_body (hp, ncv, ()) m Q X := by
  unfold Func.wp kissat_compact_queue_body
  sym =>
    fsteps_nogrp
    ftactic => fsplit_wp hNext

/-- Canonical FrameCalc WP proof for `kissat_compact_queue`. -/
public theorem kissat_compact_queue_wp (Γ : Env)
    (hsift : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec) :
    ∀ a m Q X, compactQueueSpec a m Q X →
      Func.wp Γ kissat_compact_queue_body a m Q X := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, qs, qp, qn, ws, fl, R, hOk, hm, hQ⟩
  rcases hOk with ⟨hncv_bd, hqs_len, hqp_len, hqn_len, hws_len, hfl_len⟩
  refine queue_entry_wp Γ Q X (sep_q_to_hdr hm) ?_
  refine queue_loop1_sub_wp Γ Q X hncv_bd hqs_len hqp_len hqn_len hws_len hfl_len
    (sep_q_to_l1 hm) ?_
  intro qlen i qsL qpL qnL wsL m1 st1 hm1
  exact queue_post_loop1_sub_wp Γ hsift st1 Q X hncv_bd hqs_len hqp_len hqn_len
    hws_len hfl_len (sep_q_from_l1 hm1) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Compact
