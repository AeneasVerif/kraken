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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_queue` (`Proofs.Compact.kissat_compact_queue`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure QLoop1St (ws : List (BitVec 32)) (ncv : Nat) where
  i : BitVec 64
  wsL : List (BitVec 32)
  hi : i.toNat ≤ ncv
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < i.toNat → (wsL[k]?.getD 0#32).toNat < ncv

private structure QSortSt (ws : List (BitVec 32)) (ncv : Nat) where
  wsL : List (BitVec 32)
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < ncv → (wsL[k]?.getD 0#32).toNat < ncv

private structure QHeapifySt (ws : List (BitVec 32)) (ncv : Nat) where
  start : BitVec 64
  wsL : List (BitVec 32)
  hst : start.toNat ≤ ncv
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < ncv → (wsL[k]?.getD 0#32).toNat < ncv

private structure QHeapsortSt (ws : List (BitVec 32)) (ncv : Nat) where
  endIdx : BitVec 64
  wsL : List (BitVec 32)
  hend : endIdx.toNat < ncv
  hlen : wsL.length = ws.length
  hlo : ∀ k, k < ncv → (wsL[k]?.getD 0#32).toNat < ncv

private structure QLinkSt (qs qp qn : List (BitVec 32)) (ncv : Nat) where
  i : BitVec 64
  qsL : List (BitVec 32)
  qpL : List (BitVec 32)
  qnL : List (BitVec 32)
  hi : i.toNat ≤ ncv
  hqs : qsL.length = qs.length
  hqp : qpL.length = qp.length
  hqn : qnL.length = qn.length

private theorem qinit_step_lo {wsL : List (BitVec 32)} {i : BitVec 64} {ncv : Nat}
    (hi_lt : i.toNat < ncv) (hi_ws : i.toNat < wsL.length) (hncv_bd : ncv < 2 ^ 32)
    (hlo : ∀ k, k < i.toNat → (wsL[k]?.getD 0#32).toNat < ncv) :
    ∀ k, k < i.toNat + 1 →
      ((wsL.set i.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hki : k = i.toNat
  · subst hki
    rw [List.getElem?_set_self hi_ws, Option.getD_some, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega)]
    exact hi_lt
  · rw [List.getElem?_set_ne (Ne.symm hki)]
    exact hlo k (by omega)

private theorem qsort_lo_of_sift {wsL ws' : List (BitVec 32)} {m ncv : Nat}
    (hm : m ≤ ncv)
    (hlo : ∀ k, k < ncv → (wsL[k]?.getD 0#32).toNat < ncv)
    (hhi : ∀ k, m ≤ k → ws'[k]? = wsL[k]?)
    (hsift_lo : ∀ k, k < m → ∃ j, j < m ∧ ws'[k]? = wsL[j]?) :
    ∀ k, k < ncv → (ws'[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hkm : k < m
  · obtain ⟨j, hj, hj_eq⟩ := hsift_lo k hkm
    rw [hj_eq]
    exact hlo j (Nat.lt_of_lt_of_le hj hm)
  · rw [hhi k (Nat.le_of_not_lt hkm)]
    exact hlo k hk

private theorem qswap_lo {wsL : List (BitVec 32)} {n e : Nat}
    (he : e < n) (he_len : e < wsL.length) (h0_len : 0 < wsL.length)
    (hlo : ∀ k, k < n → (wsL[k]?.getD 0#32).toNat < n) :
    let ws1 := wsL.set 0 (wsL[e]'he_len)
    let ws2 := ws1.set e (wsL[0]'h0_len)
    ∀ k, k < n → (ws2[k]?.getD 0#32).toNat < n := by
  intro ws1 ws2 k hk
  by_cases hke : k = e
  · subst hke
    rw [List.getElem?_set_self (by simp [ws1]; exact he_len), Option.getD_some]
    have h0 := hlo 0 (by omega)
    rwa [List.getElem?_eq_getElem h0_len, Option.getD_some] at h0
  · rw [List.getElem?_set_ne (Ne.symm hke)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [List.getElem?_set_self h0_len, Option.getD_some]
      have he0 := hlo e he
      rwa [List.getElem?_eq_getElem he_len, Option.getD_some] at he0
    · rw [List.getElem?_set_ne (Ne.symm hk0)]
      exact hlo k hk

private theorem compactQueueUpdHdr_eq (h : FullHdr) (qf ql qsi qss qcs : BitVec 64) :
    compactQueueUpdHdr h qf ql qsi qss qcs =
      ((((h.set_q_first qf).set_q_last ql).set_q_search_idx qsi).set_q_search_stamp
        qss).set_q_cur_stamp qcs := by
  cases h; rfl

private theorem sep_lcomm (p q r : Mem 64 → Prop) : (p ⋆ (q ⋆ r)) = (q ⋆ (p ⋆ r)) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm p q, Std.ExtHashMap.sep_assoc]

private theorem qmem_to_sift {h : FullHdr} {hp : BitVec 64}
    {qs qp qn wsL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.q_prev qp ⋆
      array (t := i32) h.q_next qn ⋆ array (t := i32) h.wsort wsL ⋆ R) m) :
    (array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.wsort wsL ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆ R)) m := by
  simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
  rw [sep_lcomm (array (t := i32) h.q_next qn) (array (t := i32) h.wsort wsL) R] at hm
  rw [sep_lcomm (array (t := i32) h.q_prev qp) (array (t := i32) h.wsort wsL)
    (sep (array (t := i32) h.q_next qn) R)] at hm
  rw [sep_lcomm (Eq (h.At hp)) (array (t := i32) h.q_stamp qs)] at hm
  rw [sep_lcomm (Eq (h.At hp)) (array (t := i32) h.wsort wsL)] at hm
  exact hm

private theorem qmem_from_sift {h : FullHdr} {hp : BitVec 64}
    {qs qp qn wsL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.wsort wsL ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.q_prev qp ⋆
      array (t := i32) h.q_next qn ⋆ array (t := i32) h.wsort wsL ⋆ R) m := by
  simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
  rw [sep_lcomm (array (t := i32) h.wsort wsL) (Eq (h.At hp))] at hm
  rw [sep_lcomm (array (t := i32) h.q_stamp qs) (Eq (h.At hp))] at hm
  rw [sep_lcomm (array (t := i32) h.wsort wsL) (array (t := i32) h.q_prev qp)] at hm
  rw [sep_lcomm (array (t := i32) h.wsort wsL) (array (t := i32) h.q_next qn) R] at hm
  exact hm

/-- Canonical FrameCalc WP proof for `kissat_compact_queue`. -/
public theorem kissat_compact_queue_wp (Γ : Env)
    (hsift : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec) :
    ∀ a m Q X, compactQueueSpec a m Q X →
      Func.wp Γ kissat_compact_queue_body a m Q X := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, qs, qp, qn, ws, R, hOk, hm, hQ⟩
  rcases hOk with ⟨hncv_bd, hqs_len, hqp_len, hqn_len, hws_len⟩
  unfold Func.wp kissat_compact_queue_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        sym =>
          fsteps
          ftactic =>
            rename_i hm_out
            exact hQ 0xFFFFFFFF#64 0xFFFFFFFF#64 0xFFFFFFFF#64 0#64 0#64 qs qp qn ws _
              rfl rfl rfl rfl (by
                rw [compactQueueUpdHdr_zero]
                simp only [Std.ExtHashMap.sep_assoc] at hm_out ⊢
                exact hm_out)
    · ftactic =>
        have hncv_pos : 0 < ncv.toNat :=
          Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state
              (fun st : QLoop1St ws ncv.toNat => (st.i, ()))
              (fun st => ncv.toNat - st.i.toNat)
              (fun st m1 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
                array (t := i32) h.wsort st.wsL ⋆ R) m1)
              ?_ ?_
            · intro J1 hJ1
              exact hJ1 ⟨0#64, ws, Nat.zero_le _, rfl,
                fun k hk => absurd hk (Nat.not_lt_zero k)⟩ m
                (by simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm)
            · rintro J1 st1 m1 hm1 hstep1
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_ws : st1.i.toNat < st1.wsL.length := by
                      rw [st1.hlen]; exact Nat.lt_of_lt_of_le hc hws_len
                    have hi4_div : (st1.i * 4#64).toNat / 4 = st1.i.toNat :=
                      bv64_mul4_div4 (by have := hc; omega)
                    have hi4_mod : (st1.i * 4#64).toNat % 4 = 0 :=
                      bv64_mul4_mod4 (by have := hc; omega)
                    sym =>
                      fsteps
                      ftactic =>
                        rename_i m2 ws1 hws1 hlen1 hm2
                        have hi1 : (st1.i + 1#64).toNat = st1.i.toNat + 1 :=
                          bv64_add1_toNat (by have := hc; omega)
                        have hlo' : ∀ k, k < (st1.i + 1#64).toNat →
                            (ws1[k]?.getD 0#32).toNat < ncv.toNat := by
                          rw [hi1, hws1, hi4_div]
                          exact qinit_step_lo hc hi_ws hncv_bd st1.hlo
                        have hdec : ncv.toNat - (st1.i + 1#64).toNat < ncv.toNat - st1.i.toNat := by
                          rw [hi1]; have := hc; omega
                        exact hstep1 ⟨st1.i + 1#64, ws1, by omega, by rw [hlen1, st1.hlen], hlo'⟩
                          m2 hdec
                          (by simp only [Std.ExtHashMap.sep_assoc] at hm2 ⊢; exact hm2)
                · ftactic =>
                    have hlo_all : ∀ k, k < ncv.toNat → (st1.wsL[k]?.getD 0#32).toNat < ncv.toNat :=
                      fun k hk => st1.hlo k (by have := st1.hi; omega)
                    refine wp_join_state
                      (fun _ : QSortSt ws ncv.toNat => ())
                      (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                        array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
                        array (t := i32) h.wsort st2.wsL ⋆ R) m2)
                      ?_ ?_
                    · rintro _ st2 m2 hm2
                      rw [Blocks.get_here]
                      have hws2_len : ncv.toNat ≤ st2.wsL.length := by
                        rw [st2.hlen]; exact hws_len
                      refine wp_while_state
                        (fun st4 : QLinkSt qs qp qn ncv.toNat => (st4.i, ()))
                        (fun st4 => ncv.toNat - st4.i.toNat)
                        (fun st4 m4 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp st4.qsL ⋆
                          array (t := i32) h.q_prev st4.qpL ⋆ array (t := i32) h.q_next st4.qnL ⋆
                          array (t := i32) h.wsort st2.wsL ⋆ R) m4)
                        ?_ ?_
                      · intro J4 hJ4
                        exact hJ4 ⟨0#64, qs, qp, qn, Nat.zero_le _, rfl, rfl, rfl⟩ m2 hm2
                      · rintro J4 st4 m4 hm4 hstep4
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hi_ws2 : st4.i.toNat < st2.wsL.length :=
                                Nat.lt_of_lt_of_le hc hws2_len
                              have hi4_div : (st4.i * 4#64).toNat / 4 = st4.i.toNat :=
                                bv64_mul4_div4 (by have := hc; omega)
                              have hi4_mod : (st4.i * 4#64).toNat % 4 = 0 :=
                                bv64_mul4_mod4 (by have := hc; omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  let v := st2.wsL[(st4.i * 4#64).toNat / 4]'(by
                                    rw [hi4_div]; exact hi_ws2)
                                  have hv_eq : v = st2.wsL[st4.i.toNat]'hi_ws2 := by
                                    dsimp only [v]; congr 1
                                  have hv_lt_ncv : v.toNat < ncv.toNat := by
                                    rw [hv_eq]
                                    have htmp := st2.hlo st4.i.toNat hc
                                    rwa [List.getElem?_eq_getElem hi_ws2, Option.getD_some] at htmp
                                  have hv_bd : (v.setWidth 64).toNat < 2 ^ 62 := by
                                    rw [bv32_setWidth64_toNat]; omega
                                  have hv4_div : (v.setWidth 64 * 4#64).toNat / 4 = v.toNat := by
                                    rw [bv64_mul4_div4 hv_bd, bv32_setWidth64_toNat]
                                  have hv4_mod : (v.setWidth 64 * 4#64).toNat % 4 = 0 :=
                                    bv64_mul4_mod4 hv_bd
                                  refine wp_join_state
                                    (fun x : BitVec 32 => (x, ())) (fun _ mx => mx = m4) ?_ ?_
                                  · rintro _ prev mx rfl
                                    rw [Blocks.get_here]; dsimp only
                                    have hv_qp : (v.setWidth 64 * 4#64).toNat / 4 <
                                        st4.qpL.length := by
                                      rw [hv4_div, st4.hqp]; omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rename_i m4p qp1 hqp1 hlen_qp1 hm4p
                                        refine wp_join_state
                                          (fun x : BitVec 32 => (x, ()))
                                          (fun _ my => my = m4p) ?_ ?_
                                        · rintro _ nxt my rfl
                                          rw [Blocks.get_here]; dsimp only
                                          have hv_qn : (v.setWidth 64 * 4#64).toNat / 4 <
                                              st4.qnL.length := by
                                            rw [hv4_div, st4.hqn]; omega
                                          have hv_qs : (v.setWidth 64 * 4#64).toNat / 4 <
                                              st4.qsL.length := by
                                            rw [hv4_div, st4.hqs]; omega
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              rename_i m4n qn1 hqn1 hlen_qn1 hm4n m4s qs1 hqs1
                                                hlen_qs1 hm4s
                                              have hi1 : (st4.i + 1#64).toNat = st4.i.toNat + 1 :=
                                                bv64_add1_toNat (by have := hc; omega)
                                              have hdec : ncv.toNat - (st4.i + 1#64).toNat <
                                                  ncv.toNat - st4.i.toNat := by
                                                rw [hi1]; have := hc; omega
                                              refine hstep4 ⟨st4.i + 1#64, qs1, qp1, qn1, by omega,
                                                by rw [hlen_qs1, st4.hqs],
                                                by rw [hlen_qp1, st4.hqp],
                                                by rw [hlen_qn1, st4.hqn]⟩ m4s hdec ?_
                                              dsimp only
                                              simp only [Std.ExtHashMap.sep_assoc] at hm4s ⊢
                                              exact hm4s
                                        · intro Jn hJn
                                          have hi1 : (st4.i + 1#64).toNat = st4.i.toNat + 1 :=
                                            bv64_add1_toNat (by have := hc; omega)
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => rfl
                                            · ftactic =>
                                                have hi1_lt : (st4.i + 1#64).toNat <
                                                    st2.wsL.length := by
                                                  have hlt' := hc
                                                  change ¬ ncv.toNat ≤
                                                      (st4.i.toNat + (1#64).toNat) % 2 ^ 64 at hlt'
                                                  rw [← BitVec.toNat_add] at hlt'
                                                  have := Nat.lt_of_not_le hlt'
                                                  omega
                                                have hi1_div :
                                                    ((st4.i + 1#64) * 4#64).toNat / 4 =
                                                      (st4.i + 1#64).toNat :=
                                                  bv64_mul4_div4 (by omega)
                                                have hi1_mod :
                                                    ((st4.i + 1#64) * 4#64).toNat % 4 = 0 :=
                                                  bv64_mul4_mod4 (by omega)
                                                sym =>
                                                  fsteps
                                                  ftactic => rfl
                                  · intro Jp hJp
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => rfl
                                      · ftactic =>
                                          have hi_pos : 0 < st4.i.toNat :=
                                            Nat.pos_of_ne_zero fun h0 =>
                                              hc (BitVec.eq_of_toNat_eq h0)
                                          have him1 : (st4.i - 1#64).toNat = st4.i.toNat - 1 :=
                                            bv64_sub1_toNat hi_pos
                                          have him1_lt : (st4.i - 1#64).toNat < st2.wsL.length := by
                                            omega
                                          have him1_div : ((st4.i - 1#64) * 4#64).toNat / 4 =
                                              (st4.i - 1#64).toNat := bv64_mul4_div4 (by omega)
                                          have him1_mod : ((st4.i - 1#64) * 4#64).toNat % 4 = 0 :=
                                            bv64_mul4_mod4 (by omega)
                                          sym =>
                                            fsteps
                                            ftactic => rfl
                          · ftactic =>
                              have h0_lt : (0#64 : BitVec 64).toNat < st2.wsL.length := by
                                have : (0#64 : BitVec 64).toNat = 0 := rfl
                                omega
                              have hnm1 : (ncv - 1#64).toNat = ncv.toNat - 1 :=
                                bv64_sub1_toNat hncv_pos
                              have hnm1_lt : (ncv - 1#64).toNat < st2.wsL.length := by
                                rw [hnm1]; omega
                              have hnm1_div : ((ncv - 1#64) * 4#64).toNat / 4 =
                                  (ncv - 1#64).toNat := bv64_mul4_div4 (by omega)
                              have hnm1_mod : ((ncv - 1#64) * 4#64).toNat % 4 = 0 :=
                                bv64_mul4_mod4 (by omega)
                              sym =>
                                fsteps
                                ftactic =>
                                  rename_i hm_out
                                  exact hQ _ _ _ ncv ncv st4.qsL st4.qpL st4.qnL st2.wsL _
                                    st4.hqs st4.hqp st4.hqn st2.hlen
                                    (by
                                      rw [compactQueueUpdHdr_eq]
                                      simp only [Std.ExtHashMap.sep_assoc] at hm_out ⊢
                                      exact hm_out)
                    · intro J2 hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_while_state
                              (fun st2 : QHeapifySt ws ncv.toNat => (st2.start, ()))
                              (fun st2 => st2.start.toNat)
                              (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
                                array (t := i32) h.wsort st2.wsL ⋆ R) m2)
                              ?_ ?_
                            · intro J3 hJ3
                              exact hJ3 ⟨ncv >>> 1#64, st1.wsL,
                                by rw [bv64_shr1_toNat]; exact Nat.div_le_self _ _,
                                st1.hlen, hlo_all⟩ m1
                                (by simp only [Std.ExtHashMap.sep_assoc] at hm1 ⊢; exact hm1)
                            · rintro J3 st3 m3 hm3 hstep3
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hst_pos : 0 < st3.start.toNat := hc
                                    have hsm1 : (st3.start - 1#64).toNat = st3.start.toNat - 1 :=
                                      bv64_sub1_toNat hst_pos
                                    let Rs := (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆
                                      array (t := i32) h.q_next qn ⋆ R)
                                    let Ps : Post [] := fun _ m' =>
                                      ∃ ws' : List (BitVec 32),
                                        ws'.length = st3.wsL.length ∧
                                        (∀ k, ncv.toNat ≤ k → ws'[k]? = st3.wsL[k]?) ∧
                                        (∀ k, k < ncv.toNat → ∃ j, j < ncv.toNat ∧
                                          ws'[k]? = st3.wsL[j]?) ∧
                                        (array (t := i32) h.q_stamp qs ⋆
                                          array (t := i32) h.wsort ws' ⋆ Rs) m'
                                    unfold wp
                                    dsimp only [vals, Arg.val]
                                    refine ⟨Ps, X, hsift _ m3 Ps X ?_,
                                      fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                                    · refine ⟨qs, st3.wsL, Rs,
                                        by
                                          change (st3.start - 1#64).toNat < ncv.toNat
                                          rw [hsm1]; have := hst_pos; have := st3.hst; omega,
                                        by rw [st3.hlen]; exact hws_len,
                                        by have := hncv_bd; omega,
                                        fun k hk => Nat.lt_of_lt_of_le (st3.hlo k hk) hqs_len,
                                        qmem_to_sift hm3, ?_⟩
                                      intro ws' m' hlen' hhi' hlo' hm'
                                      exact ⟨ws', hlen', hhi', hlo', hm'⟩
                                    · rcases hm' with ⟨ws', hlen', hhi', hlo', hm''⟩
                                      have hlo_all' : ∀ k, k < ncv.toNat →
                                          (ws'[k]?.getD 0#32).toNat < ncv.toNat :=
                                        qsort_lo_of_sift (Nat.le_refl _) st3.hlo hhi' hlo'
                                      sym =>
                                        fstep
                                        ftactic =>
                                          refine hstep3 ⟨st3.start - 1#64, ws',
                                            by have := hsm1; have := st3.hst; omega,
                                            by rw [hlen', st3.hlen], hlo_all'⟩ m' ?_
                                            (qmem_from_sift hm'')
                                          dsimp only; have := hsm1; have := hst_pos; omega
                                · ftactic =>
                                    rename_i hc_gt1 _
                                    refine wp_while_state
                                      (fun st4 : QHeapsortSt ws ncv.toNat => (st4.endIdx, ()))
                                      (fun st4 => st4.endIdx.toNat)
                                      (fun st4 m4 => (Eq (h.At hp) ⋆
                                        array (t := i32) h.q_stamp qs ⋆
                                        array (t := i32) h.q_prev qp ⋆
                                        array (t := i32) h.q_next qn ⋆
                                        array (t := i32) h.wsort st4.wsL ⋆ R) m4)
                                      ?_ ?_
                                    · intro J4 hJ4
                                      have hnm1 : (ncv - 1#64).toNat = ncv.toNat - 1 :=
                                        bv64_sub1_toNat hncv_pos
                                      exact hJ4 ⟨ncv - 1#64, st3.wsL, by omega, st3.hlen,
                                        st3.hlo⟩ m3 hm3
                                    · rintro J4 st4 m4 hm4 hstep4
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have he_pos : 0 < st4.endIdx.toNat := hc
                                            have h0_lt : 0 < st4.wsL.length := by
                                              rw [st4.hlen]; omega
                                            have h0_lt' : (0#64 : BitVec 64).toNat <
                                                st4.wsL.length := by
                                              simpa using h0_lt
                                            have he_lt : st4.endIdx.toNat < st4.wsL.length := by
                                              rw [st4.hlen]; have := st4.hend; omega
                                            have he4_div : (st4.endIdx * 4#64).toNat / 4 =
                                                st4.endIdx.toNat :=
                                              bv64_mul4_div4 (by have := st4.hend; omega)
                                            have he4_mod : (st4.endIdx * 4#64).toNat % 4 = 0 :=
                                              bv64_mul4_mod4 (by have := st4.hend; omega)
                                            have he_idx : (st4.endIdx * 4#64).toNat / 4 <
                                                st4.wsL.length := by
                                              rw [he4_div]; exact he_lt
                                            have he_lt' : (st4.endIdx * 4#64).toNat / 4 <
                                                (st4.wsL.set 0 (st4.wsL[(st4.endIdx * 4#64).toNat /
                                                  4]'he_idx)).length := by
                                              rw [List.length_set]; exact he_idx
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rename_i m4a ws1 hws1 hlen1 hm4a m4b ws2 hws2 hlen2
                                                  hm4b
                                                have hlo_sw : ∀ k, k < ncv.toNat →
                                                    (ws2[k]?.getD 0#32).toNat < ncv.toNat := by
                                                  have h_eq : st4.wsL[(st4.endIdx * 4#64).toNat /
                                                      4]'he_idx =
                                                      st4.wsL[st4.endIdx.toNat]'he_lt := by
                                                    congr 1
                                                  have hws_eq : ws2 =
                                                      (st4.wsL.set 0 (st4.wsL[st4.endIdx.toNat]'
                                                        he_lt)).set st4.endIdx.toNat
                                                        (st4.wsL[0]'h0_lt) := by
                                                    rw [hws2, hws1, h_eq, he4_div]
                                                  rw [hws_eq]
                                                  exact qswap_lo st4.hend he_lt h0_lt st4.hlo
                                                have hws2_len : ws2.length = ws.length := by
                                                  rw [hlen2, hlen1, st4.hlen]
                                                have hm4b' : (Eq (h.At hp) ⋆
                                                    array (t := i32) h.q_stamp qs ⋆
                                                    array (t := i32) h.q_prev qp ⋆
                                                    array (t := i32) h.q_next qn ⋆
                                                    array (t := i32) h.wsort ws2 ⋆ R) m4b := by
                                                  simp only [Std.ExtHashMap.sep_assoc] at hm4b ⊢
                                                  exact hm4b
                                                let Rs := (Eq (h.At hp) ⋆
                                                  array (t := i32) h.q_prev qp ⋆
                                                  array (t := i32) h.q_next qn ⋆ R)
                                                let Ps : Post [] := fun _ m' =>
                                                  ∃ ws' : List (BitVec 32),
                                                    ws'.length = ws2.length ∧
                                                    (∀ k, st4.endIdx.toNat ≤ k →
                                                      ws'[k]? = ws2[k]?) ∧
                                                    (∀ k, k < st4.endIdx.toNat →
                                                      ∃ j, j < st4.endIdx.toNat ∧
                                                        ws'[k]? = ws2[j]?) ∧
                                                    (array (t := i32) h.q_stamp qs ⋆
                                                      array (t := i32) h.wsort ws' ⋆ Rs) m'
                                                unfold wp
                                                dsimp only [vals, Arg.val]
                                                refine ⟨Ps, X, hsift _ m4b Ps X ?_,
                                                  fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                                                · refine ⟨qs, ws2, Rs,
                                                    by exact he_pos,
                                                    by rw [hws2_len]; have := st4.hend; omega,
                                                    by have := st4.hend; have := hncv_bd; omega,
                                                    fun k hk => Nat.lt_of_lt_of_le (hlo_sw k
                                                      (Nat.lt_trans hk st4.hend)) hqs_len,
                                                    qmem_to_sift hm4b', ?_⟩
                                                  intro ws' m' hlen' hhi' hlo' hm'
                                                  exact ⟨ws', hlen', hhi', hlo', hm'⟩
                                                · rcases hm' with
                                                    ⟨ws', hlen', hhi', hlo', hm''⟩
                                                  have hlo_all' : ∀ k, k < ncv.toNat →
                                                      (ws'[k]?.getD 0#32).toNat < ncv.toNat :=
                                                    qsort_lo_of_sift (Nat.le_of_lt st4.hend)
                                                      hlo_sw hhi' hlo'
                                                  have hem1 : (st4.endIdx - 1#64).toNat =
                                                      st4.endIdx.toNat - 1 :=
                                                    bv64_sub1_toNat he_pos
                                                  sym =>
                                                    fsteps
                                                    ftactic =>
                                                      refine hstep4 ⟨st4.endIdx - 1#64, ws',
                                                        by have := hem1; have := st4.hend; omega,
                                                        by rw [hlen', hws2_len], hlo_all'⟩ m' ?_
                                                        (qmem_from_sift hm'')
                                                      dsimp only; have := hem1; have := he_pos
                                                      omega
                                        · ftactic =>
                                            exact hJ2 ⟨st4.wsL, st4.hlen, st4.hlo⟩ m4 hm4
                        · ftactic =>
                            exact hJ2 ⟨st1.wsL, st1.hlen, hlo_all⟩ m1
                              (by simp only [Std.ExtHashMap.sep_assoc] at hm1 ⊢; exact hm1)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
