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
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0HeadStep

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

private theorem qinit_step_lo {wsL : List (BitVec 32)} {qlen i : BitVec 64} {ncv : Nat}
    (hi_lt : i.toNat < ncv) (hq_ws : qlen.toNat < wsL.length)
    (hlo : ∀ k, k < qlen.toNat → (wsL[k]?.getD 0#32).toNat < ncv) :
    ∀ k, k < qlen.toNat + 1 →
      ((wsL.set qlen.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hkq : k = qlen.toNat
  · subst hkq; rw [List.getElem?_set_self hq_ws, Option.getD_some]; grind (instances := 0)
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
    rw [hj_eq]
    exact hlo j (Nat.lt_of_lt_of_le hj hm)
  · rw [hhi k (Nat.le_of_not_lt hkm)]
    exact hlo k hk

private theorem qswap_lo {wsL : List (BitVec 32)} {qlen ncv e : Nat}
    (he : e < qlen) (he_len : e < wsL.length) (h0_len : 0 < wsL.length)
    (hlo : ∀ k, k < qlen → (wsL[k]?.getD 0#32).toNat < ncv) :
    let ws1 := wsL.set 0 (wsL[e]'he_len)
    let ws2 := ws1.set e (wsL[0]'h0_len)
    ∀ k, k < qlen → (ws2[k]?.getD 0#32).toNat < ncv := by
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

private theorem queue_link_and_finish {Γ : Env} {hp ncv qlen : BitVec 64}
    {h : FullHdr} {qs qp qn ws ws2 fl : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Tup Val [] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hncv_bd : ncv.toNat < 2 ^ 32)
    (hqlen_pos : 0 < qlen.toNat) (hqlen_le : qlen.toNat ≤ ncv.toNat)
    (hqs_len : ncv.toNat ≤ qs.length) (hqp_len : ncv.toNat ≤ qp.length)
    (hqn_len : ncv.toNat ≤ qn.length) (hws_len : ncv.toNat ≤ ws.length)
    (hfl_len : ncv.toNat ≤ fl.length)
    (hws2_len : ws2.length = ws.length)
    (hlo : ∀ k, k < qlen.toNat → (ws2[k]?.getD 0#32).toNat < ncv.toNat)
    (hQ : ∀ (qf' ql' qsi' qss' qcs' : BitVec 64) (qs' qp' qn' ws' : List (BitVec 32))
        (m' : Mem 64),
      let h' := compactQueueUpdHdr h qf' ql' qsi' qss' qcs'
      qs'.length = qs.length → qp'.length = qp.length →
      qn'.length = qn.length → ws'.length = ws.length →
      (Eq (h'.At hp) ⋆ array (t := i32) h.q_stamp qs' ⋆ array (t := i32) h.q_prev qp' ⋆
        array (t := i32) h.q_next qn' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.flags fl ⋆ R) m' →
      Q () m') :
    ∀ m2,
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
        array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
        array (t := i32) h.wsort ws2 ⋆ array (t := i32) h.flags fl ⋆ R) m2 →
      wp Γ Q X
        ((Expr.group (sig := [[i64]]) (fun Js =>
          Blocks.cons (fun p_10 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              (Arg.var p_10.1, Arg.var qlen, ())⟩ fun p_11 =>
            Expr.jnz (Arg.var p_11.1)
              (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_10.1, Arg.imm 4, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var h.wsort, Arg.var p.1, ())⟩ fun p =>
              Expr.load i32 (Arg.var p.1) fun ld_5 =>
              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var h.q_prev, Arg.var p.1, ())⟩ fun p =>
              Expr.group (sig := [[i32]]) (fun _Js_1 =>
                Blocks.cons (fun p_12 =>
                  Expr.store (Arg.var p_12.1) (Arg.var p.1)
                    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var h.q_next, Arg.var p.1, ())⟩ fun p =>
                    Expr.group (sig := [[i32]]) (fun _Js_2 =>
                      Blocks.cons (fun p_13 =>
                        Expr.store (Arg.var p_13.1) (Arg.var p.1)
                          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var h.q_stamp, Arg.var p.1, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var p_10.1, Arg.imm 1, ())⟩ fun p_14 =>
                          Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_14.1, ())⟩ fun p_15 =>
                          Expr.store (Arg.var p_15.1) (Arg.var p.1)
                            (Expr.let_ ⟨OpCode.add i64,
                              (Arg.var p_10.1, Arg.imm 1, ())⟩ fun p =>
                            Expr.jump Js.1 (Arg.var p.1, ()))))
                        Blocks.nil) fun Js_2 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var p_10.1, Arg.imm 1, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                        (Arg.var p.1, Arg.var qlen, ())⟩ fun p =>
                      Expr.jnz (Arg.var p.1) (Expr.jump Js_2.1 (Arg.imm 4294967295, ()))
                        (Expr.let_ ⟨OpCode.add i64, (Arg.var p_10.1, Arg.imm 1, ())⟩ fun p =>
                        Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                        Expr.let_ ⟨OpCode.add i64, (Arg.var h.wsort, Arg.var p.1, ())⟩ fun p =>
                        Expr.load i32 (Arg.var p.1) fun ld =>
                        Expr.jump Js_2.1 (Arg.var ld, ()))))
                  Blocks.nil) fun Js_1 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  (Arg.var p_10.1, Arg.imm 0, ())⟩ fun p =>
                Expr.jnz (Arg.var p.1) (Expr.jump Js_1.1 (Arg.imm 4294967295, ()))
                  (Expr.let_ ⟨OpCode.sub i64, (Arg.var p_10.1, Arg.imm 1, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var h.wsort, Arg.var p.1, ())⟩ fun p =>
                  Expr.load i32 (Arg.var p.1) fun ld =>
                  Expr.jump Js_1.1 (Arg.var ld, ())))
              (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_12 =>
              Expr.let_ ⟨OpCode.mul i64, (Arg.var p_12.1, Arg.imm 4, ())⟩ fun p_13 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var h.wsort, Arg.var p_13.1, ())⟩ fun p_14 =>
              Expr.load i32 (Arg.var p_14.1) fun ld_5 =>
              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p_15 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 608, ())⟩ fun p_16 =>
              Expr.store (Arg.var p_15.1) (Arg.var p_16.1)
                (Expr.let_ ⟨OpCode.sub i64, (Arg.var qlen, Arg.imm 1, ())⟩ fun p_17 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p_17.1, Arg.imm 4, ())⟩ fun p_18 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var h.wsort, Arg.var p_18.1, ())⟩ fun p_19 =>
                Expr.load i32 (Arg.var p_19.1) fun ld_6 =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_20 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 616, ())⟩ fun p_21 =>
                Expr.store (Arg.var p_20.1) (Arg.var p_21.1)
                  (Expr.group (sig := [[]]) (fun _Js =>
                    Blocks.cons (fun _ =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 640, ())⟩ fun p =>
                      Expr.store (t := i64) (Arg.var qlen) (Arg.var p.1) (Expr.ret ()))
                      Blocks.nil) fun Js =>
                  Expr.group (sig := [[]]) (fun _Js_1 =>
                    Blocks.cons (fun _ =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 616, ())⟩ fun p_23 =>
                      Expr.load i64 (Arg.var p_23.1) fun ld =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 624, ())⟩ fun p_24 =>
                      Expr.store (t := i64) (Arg.var ld) (Arg.var p_24.1)
                        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 632, ())⟩ fun p =>
                        Expr.store (t := i64) (Arg.var qlen) (Arg.var p.1) (Expr.jump Js.1 ())))
                      Blocks.nil) fun Js_1 =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 624, ())⟩ fun p_22 =>
                  Expr.load i64 (Arg.var p_22.1) fun ld_7 =>
                  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    (Arg.var ld_7, Arg.var ncv, ())⟩ fun p_23 =>
                  Expr.jnz (Arg.var p_23.1)
                    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 624, ())⟩ fun p_24 =>
                    Expr.load i64 (Arg.var p_24.1) fun ld_8 =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var ld_8, Arg.imm 4, ())⟩ fun p_25 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var h.flags, Arg.var p_25.1, ())⟩ fun p_26 =>
                    Expr.load i32 (Arg.var p_26.1) fun ld_9 =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var ld_9, Arg.imm 1, ())⟩ fun p_27 =>
                    Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      (Arg.var p_27.1, Arg.imm 0, ())⟩ fun p_28 =>
                    Expr.jnz (Arg.var p_28.1)
                      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 624, ())⟩ fun p_29 =>
                      Expr.load i64 (Arg.var p_29.1) fun ld_10 =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var ld_10, Arg.imm 4, ())⟩ fun p_30 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var h.q_stamp, Arg.var p_30.1, ())⟩
                        fun p_31 =>
                      Expr.load i32 (Arg.var p_31.1) fun ld =>
                      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_32 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 632, ())⟩ fun p =>
                      Expr.store (Arg.var p_32.1) (Arg.var p.1) (Expr.jump Js.1 ()))
                      (Expr.jump Js_1.1 ()))
                    (Expr.jump Js_1.1 ())))))
            Blocks.nil)
          (fun Js => Expr.jump Js.1 (Arg.imm 0, ())) : Expr Val Cont []))
        m2 := by
  intro m2 hm2
  have hws2_ge : ncv.toNat ≤ ws2.length := by rw [hws2_len]; exact hws_len
  refine wp_while_state
    (fun st4 : QLinkSt qs qp qn qlen.toNat => (st4.i, ()))
    (fun st4 => qlen.toNat - st4.i.toNat)
    (fun st4 m4 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp st4.qsL ⋆
      array (t := i32) h.q_prev st4.qpL ⋆ array (t := i32) h.q_next st4.qnL ⋆
      array (t := i32) h.wsort ws2 ⋆ array (t := i32) h.flags fl ⋆ R) m4)
    ?_ ?_
  · intro J4 hJ4
    exact hJ4 ⟨0#64, qs, qp, qn, Nat.zero_le _, rfl, rfl, rfl⟩ m2 hm2
  · rintro J4 st4 m4 hm4 hstep4
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_ws2 : st4.i.toNat < ws2.length := by omega
          have hi4_div : (st4.i * 4#64).toNat / 4 = st4.i.toNat := by
            have := hc; grind (instances := 0)
          have hi4_mod : (st4.i * 4#64).toNat % 4 = 0 := by
            have := hc; grind (instances := 0)
          sym =>
            fsteps_nogrp
            ftactic =>
              let v := ws2[(st4.i * 4#64).toNat / 4]'(by rw [hi4_div]; exact hi_ws2)
              have hv_eq : v = ws2[st4.i.toNat]'hi_ws2 := by dsimp only [v]; congr 1
              have hv_lt_ncv : v.toNat < ncv.toNat := by
                rw [hv_eq]
                have htmp := hlo st4.i.toNat hc
                rwa [List.getElem?_eq_getElem hi_ws2, Option.getD_some] at htmp
              have hv4_div : (v.setWidth 64 * 4#64).toNat / 4 = v.toNat := by
                grind (instances := 0)
              have hv4_mod : (v.setWidth 64 * 4#64).toNat % 4 = 0 := by
                grind (instances := 0)
              refine wp_join_state
                (fun x : BitVec 32 => (x, ())) (fun _ mx => mx = m4) ?_ ?_
              · rintro _ prev mx rfl
                rw [Blocks.get_here]; dsimp only
                have hv_qp : (v.setWidth 64 * 4#64).toNat / 4 < st4.qpL.length := by
                  rw [hv4_div, st4.hqp]; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m4p qp1 hqp1 hlen_qp1 hm4p
                    refine wp_join_state
                      (fun x : BitVec 32 => (x, ())) (fun _ my => my = m4p) ?_ ?_
                    · rintro _ nxt my rfl
                      rw [Blocks.get_here]; dsimp only
                      have hv_qn : (v.setWidth 64 * 4#64).toNat / 4 < st4.qnL.length := by
                        rw [hv4_div, st4.hqn]; omega
                      have hv_qs : (v.setWidth 64 * 4#64).toNat / 4 < st4.qsL.length := by
                        rw [hv4_div, st4.hqs]; omega
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m4n qn1 hqn1 hlen_qn1 hm4n m4s qs1 hqs1 hlen_qs1 hm4s
                          have hi1 : (st4.i + 1#64).toNat = st4.i.toNat + 1 := by
                            have := hc; grind (instances := 0)
                          refine hstep4 ⟨st4.i + 1#64, qs1, qp1, qn1, by omega,
                            by rw [hlen_qs1, st4.hqs], by rw [hlen_qp1, st4.hqp],
                            by rw [hlen_qn1, st4.hqn]⟩ m4s
                            (by dsimp only; rw [hi1]; have := hc; omega) ?_
                          dsimp only
                          simp only [Std.ExtHashMap.sep_assoc] at hm4s ⊢
                          exact hm4s
                    · intro Jn hJn
                      have hi1 : (st4.i + 1#64).toNat = st4.i.toNat + 1 := by
                        have := hc; grind (instances := 0)
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic =>
                            have hi1_lt : (st4.i + 1#64).toNat < ws2.length := by
                              have hlt' := hc; grind (instances := 0)
                            have hi1_div : ((st4.i + 1#64) * 4#64).toNat / 4 =
                                (st4.i + 1#64).toNat := by grind (instances := 0)
                            have hi1_mod : ((st4.i + 1#64) * 4#64).toNat % 4 = 0 := by
                              grind (instances := 0)
                            sym => fsteps; ftactic => rfl
              · intro Jp hJp
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic =>
                      have hi_pos : 0 < st4.i.toNat := by have := hc; grind (instances := 0)
                      have him1 : (st4.i - 1#64).toNat = st4.i.toNat - 1 := by
                        grind (instances := 0)
                      have him1_lt : (st4.i - 1#64).toNat < ws2.length := by omega
                      have him1_div : ((st4.i - 1#64) * 4#64).toNat / 4 =
                          (st4.i - 1#64).toNat := by grind (instances := 0)
                      have him1_mod : ((st4.i - 1#64) * 4#64).toNat % 4 = 0 := by
                        grind (instances := 0)
                      sym => fsteps; ftactic => rfl
      · ftactic =>
          have h0_lt : (0#64 : BitVec 64).toNat < ws2.length := by
            simpa using (by omega : 0 < ws2.length)
          have hqm1 : (qlen - 1#64).toNat = qlen.toNat - 1 := by grind (instances := 0)
          have hqm1_lt : (qlen - 1#64).toNat < ws2.length := by rw [hqm1]; omega
          have hqm1_div : ((qlen - 1#64) * 4#64).toNat / 4 = (qlen - 1#64).toNat := by
            grind (instances := 0)
          have hqm1_mod : ((qlen - 1#64) * 4#64).toNat % 4 = 0 := by
            grind (instances := 0)
          let qf' := (ws2[(0#64 * 4#64).toNat / 4]'h0_lt).setWidth 64
          let ql' := (ws2[((qlen - 1#64) * 4#64).toNat / 4]'(by
            rw [hqm1_div]; exact hqm1_lt)).setWidth 64
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m4b hm4b
              refine wp_join_state
                (fun _ : BitVec 64 × BitVec 64 => ())
                (fun stE mE => (Eq (((((h.set_q_first qf').set_q_last ql').set_q_search_idx
                  stE.1).set_q_search_stamp stE.2).At hp) ⋆ array (t := i32) h.q_stamp st4.qsL ⋆
                  array (t := i32) h.q_prev st4.qpL ⋆ array (t := i32) h.q_next st4.qnL ⋆
                  array (t := i32) h.wsort ws2 ⋆ array (t := i32) h.flags fl ⋆ R) mE)
                ?_ ?_
              · rintro _ ⟨qsi', qss'⟩ mE hmE
                rw [Blocks.get_here]
                sym =>
                  fsteps
                  ftactic =>
                    rename_i hm_out
                    exact hQ qf' ql' qsi' qss' qlen st4.qsL st4.qpL st4.qnL ws2 _
                      st4.hqs st4.hqp st4.hqn hws2_len (by
                        rw [compactQueueUpdHdr_eq]
                        simp only [Std.ExtHashMap.sep_assoc] at hm_out ⊢
                        exact hm_out)
              · intro Js_end hJs_end
                refine wp_join_state
                  (fun _ : Unit => ())
                  (fun _ m1 => (Eq (((h.set_q_first qf').set_q_last ql').At hp) ⋆
                    array (t := i32) h.q_stamp st4.qsL ⋆ array (t := i32) h.q_prev st4.qpL ⋆
                    array (t := i32) h.q_next st4.qnL ⋆ array (t := i32) h.wsort ws2 ⋆
                    array (t := i32) h.flags fl ⋆ R) m1)
                  ?_ ?_
                · rintro _ ⟨⟩ m1 hm1
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i hm1_out
                      exact hJs_end (ql', qlen) _ (by
                        simp only [Std.ExtHashMap.sep_assoc] at hm1_out ⊢; exact hm1_out)
                · intro Js_1 hJs_1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsi_lt_ncv : h.q_search_idx.toNat < ncv.toNat := by assumption
                        have hsi_div :
                            (h.q_search_idx * 4#64).toNat / 4 = h.q_search_idx.toNat := by
                          grind (instances := 0)
                        have hsi_mod : (h.q_search_idx * 4#64).toNat % 4 = 0 := by
                          grind (instances := 0)
                        have hsi_lt_qs : (h.q_search_idx * 4#64).toNat / 4 < st4.qsL.length := by
                          have := st4.hqs; omega
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i hm_kept
                            exact hJs_end (h.q_search_idx, _) _ (by
                              simp only [Std.ExtHashMap.sep_assoc] at hm_kept ⊢
                              exact hm_kept)
                    · ftactic =>
                        exact hJs_1 () m4b (by
                          simp only [Std.ExtHashMap.sep_assoc] at hm4b ⊢; exact hm4b)
                    · ftactic =>
                        exact hJs_1 () m4b (by
                          simp only [Std.ExtHashMap.sep_assoc] at hm4b ⊢; exact hm4b)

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
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_state
                (fun stB : QLoop1BodySt qs qp qn ws st1.i.toNat ncv.toNat => (stB.qlen, ()))
                (fun stB m2 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp stB.qsL ⋆
                  array (t := i32) h.q_prev stB.qpL ⋆ array (t := i32) h.q_next stB.qnL ⋆
                  array (t := i32) h.wsort stB.wsL ⋆ array (t := i32) h.flags fl ⋆ R) m2)
                ?_ ?_
              · rintro _ stB m2 hm2
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps
                  ftactic =>
                    have hi1 : (st1.i + 1#64).toNat = st1.i.toNat + 1 := by
                      have := hc; grind (instances := 0)
                    refine hstep1 ⟨stB.qlen, st1.i + 1#64, stB.qsL, stB.qpL, stB.qnL, stB.wsL,
                      by rw [hi1]; exact stB.hqlen, by rw [hi1]; exact hc,
                      stB.hqs, stB.hqp, stB.hqn, stB.hlen, stB.hlo⟩ m2
                      (by dsimp only; rw [hi1]; have := hc; omega) hm2
              · intro Js_1 hJs_1
                have hi_lt : st1.i.toNat < ncv.toNat := hc
                have hi_fl : (st1.i * 4#64).toNat / 4 < fl.length := by
                  have : (st1.i * 4#64).toNat / 4 = st1.i.toNat := by grind (instances := 0)
                  omega
                have hi4_div : (st1.i * 4#64).toNat / 4 = st1.i.toNat := by grind (instances := 0)
                have hi4_mod : (st1.i * 4#64).toNat % 4 = 0 := by grind (instances := 0)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hq_ws : (st1.qlen * 4#64).toNat / 4 < st1.wsL.length := by
                        have : (st1.qlen * 4#64).toNat / 4 = st1.qlen.toNat := by
                          have := st1.hqlen; grind (instances := 0)
                        rw [this, st1.hlen]; have := st1.hqlen; omega
                      have hq4_div : (st1.qlen * 4#64).toNat / 4 = st1.qlen.toNat := by
                        have := st1.hqlen; grind (instances := 0)
                      have hq4_mod : (st1.qlen * 4#64).toNat % 4 = 0 := by
                        have := st1.hqlen; grind (instances := 0)
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m2 ws1 hws1 hlen1 hm2
                          have hq1 : (st1.qlen + 1#64).toNat = st1.qlen.toNat + 1 := by
                            have := st1.hqlen; grind (instances := 0)
                          have hlo' : ∀ k, k < (st1.qlen + 1#64).toNat →
                              (ws1[k]?.getD 0#32).toNat < ncv.toNat := by
                            rw [hq1, hws1, hq4_div]
                            exact qinit_step_lo hi_lt (by rw [← hq4_div]; exact hq_ws) st1.hlo
                          exact hJs_1 ⟨st1.qlen + 1#64, st1.qsL, st1.qpL, st1.qnL, ws1,
                            by rw [hq1]; have := st1.hqlen; omega,
                            st1.hqs, st1.hqp, st1.hqn, by rw [hlen1, st1.hlen], hlo'⟩ m2
                            (by simp only [Std.ExtHashMap.sep_assoc] at hm2 ⊢; exact hm2)
                  · ftactic =>
                      have hi_qp : (st1.i * 4#64).toNat / 4 < st1.qpL.length := by
                        rw [hi4_div, st1.hqp]; omega
                      have hi_qn : (st1.i * 4#64).toNat / 4 < st1.qnL.length := by
                        rw [hi4_div, st1.hqn]; omega
                      have hi_qs : (st1.i * 4#64).toNat / 4 < st1.qsL.length := by
                        rw [hi4_div, st1.hqs]; omega
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m2p qp1 hqp1 hlen_qp1 _hm2p m2n qn1 hqn1 hlen_qn1 _hm2n m2s
                            qs1 hqs1 hlen_qs1 hm2s
                          exact hJs_1 ⟨st1.qlen, qs1, qp1, qn1, st1.wsL,
                            Nat.le_succ_of_le st1.hqlen, by rw [hlen_qs1, st1.hqs],
                            by rw [hlen_qp1, st1.hqp], by rw [hlen_qn1, st1.hqn],
                            st1.hlen, st1.hlo⟩ m2s
                            (by simp only [Std.ExtHashMap.sep_assoc] at hm2s ⊢; exact hm2s)
          · ftactic =>
              exact hQ 0xFFFFFFFF#64 0xFFFFFFFF#64 0xFFFFFFFF#64 0#64 0#64
                st1.qsL st1.qpL st1.qnL st1.wsL _ st1.hqs st1.hqp st1.hqn st1.hlen (by
                  rw [compactQueueUpdHdr_eq]
                  rename_i hm_out
                  simp only [Std.ExtHashMap.sep_assoc] at hm_out ⊢
                  exact hm_out)
          · ftactic =>
              have hqlen_le : st1.qlen.toNat ≤ ncv.toNat := by
                have := st1.hqlen; have := st1.hi; omega
              have hqlen_pos : 0 < st1.qlen.toNat :=
                Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
              refine wp_join_state
                (fun _ : QSortSt ws st1.qlen.toNat ncv.toNat => ())
                (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp st1.qsL ⋆
                  array (t := i32) h.q_prev st1.qpL ⋆ array (t := i32) h.q_next st1.qnL ⋆
                  array (t := i32) h.wsort st2.wsL ⋆ array (t := i32) h.flags fl ⋆ R) m2)
                ?_ ?_
              · rintro _ st2 m2 hm2
                rw [Blocks.get_here]
                exact queue_link_and_finish hncv_bd hqlen_pos hqlen_le
                  (by rw [st1.hqs]; exact hqs_len) (by rw [st1.hqp]; exact hqp_len)
                  (by rw [st1.hqn]; exact hqn_len) hws_len hfl_len st2.hlen st2.hlo
                  (fun qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m' hqs' hqp' hqn' hws' hm' =>
                    hQ qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m'
                      (hqs'.trans st1.hqs) (hqp'.trans st1.hqp)
                      (hqn'.trans st1.hqn) hws' hm') m2 hm2
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_while_state
                        (fun st2 : QHeapifySt ws st1.qlen.toNat ncv.toNat => (st2.start, ()))
                        (fun st2 => st2.start.toNat)
                        (fun st2 m2 => (Eq (h.At hp) ⋆
                          array (t := i32) h.q_stamp st1.qsL ⋆
                          array (t := i32) h.q_prev st1.qpL ⋆
                          array (t := i32) h.q_next st1.qnL ⋆
                          array (t := i32) h.wsort st2.wsL ⋆
                          array (t := i32) h.flags fl ⋆ R) m2)
                        ?_ ?_
                      · intro J3 hJ3
                        exact hJ3 ⟨st1.qlen >>> 1#64, st1.wsL, by grind (instances := 0),
                          st1.hlen, st1.hlo⟩ m1
                          (by simp only [Std.ExtHashMap.sep_assoc] at hm1 ⊢; exact hm1)
                      · rintro J3 st3 m3 hm3 hstep3
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hst_pos : 0 < st3.start.toNat := hc
                              let Rs := (Eq (h.At hp) ⋆
                                array (t := i32) h.q_prev st1.qpL ⋆
                                array (t := i32) h.q_next st1.qnL ⋆
                                (array (t := i32) h.flags fl ⋆ R))
                              let Ps : Post [] := fun _ m' =>
                                ∃ ws' : List (BitVec 32),
                                  ws'.length = st3.wsL.length ∧
                                  (∀ k, st1.qlen.toNat ≤ k → ws'[k]? = st3.wsL[k]?) ∧
                                  (∀ k, k < st1.qlen.toNat → ∃ j, j < st1.qlen.toNat ∧
                                    ws'[k]? = st3.wsL[j]?) ∧
                                  (array (t := i32) h.q_stamp st1.qsL ⋆
                                    array (t := i32) h.wsort ws' ⋆ Rs) m'
                              have hm3' : (Eq (h.At hp) ⋆
                                  array (t := i32) h.q_stamp st1.qsL ⋆
                                  array (t := i32) h.q_prev st1.qpL ⋆
                                  array (t := i32) h.q_next st1.qnL ⋆
                                  array (t := i32) h.wsort st3.wsL ⋆
                                  (array (t := i32) h.flags fl ⋆ R)) m3 := by
                                simp only [Std.ExtHashMap.sep_assoc] at hm3 ⊢; exact hm3
                              unfold wp
                              dsimp only [vals, Arg.val]
                              refine ⟨Ps, X, hsift _ m3 Ps X ?_,
                                fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                              · refine ⟨st1.qsL, st3.wsL, Rs,
                                  by have := st3.hst; grind (instances := 0),
                                  by rw [st3.hlen]; omega,
                                  by have := hncv_bd; omega,
                                  fun k hk => Nat.lt_of_lt_of_le (st3.hlo k hk)
                                    (by rw [st1.hqs]; exact hqs_len),
                                  qmem_to_sift hm3', ?_⟩
                                intro ws' m' hlen' hhi' hlo' hm'
                                exact ⟨ws', hlen', hhi', hlo', hm'⟩
                              · rcases hm' with ⟨ws', hlen', hhi', hlo', hm''⟩
                                have hlo_all' : ∀ k, k < st1.qlen.toNat →
                                    (ws'[k]?.getD 0#32).toNat < ncv.toNat :=
                                  qsort_lo_of_sift (Nat.le_refl _) st3.hlo hhi' hlo'
                                sym =>
                                  fstep
                                  ftactic =>
                                    refine hstep3 ⟨st3.start - 1#64, ws',
                                      by have := st3.hst; grind (instances := 0),
                                      by rw [hlen', st3.hlen], hlo_all'⟩ m' ?_ ?_
                                    · dsimp only; grind (instances := 0)
                                    · have hm_back := qmem_from_sift hm''
                                      simp only [Std.ExtHashMap.sep_assoc] at hm_back ⊢
                                      exact hm_back
                          · ftactic =>
                              refine wp_while_state
                                (fun st4 : QHeapsortSt ws st1.qlen.toNat ncv.toNat =>
                                  (st4.endIdx, ()))
                                (fun st4 => st4.endIdx.toNat)
                                (fun st4 m4 => (Eq (h.At hp) ⋆
                                  array (t := i32) h.q_stamp st1.qsL ⋆
                                  array (t := i32) h.q_prev st1.qpL ⋆
                                  array (t := i32) h.q_next st1.qnL ⋆
                                  array (t := i32) h.wsort st4.wsL ⋆
                                  array (t := i32) h.flags fl ⋆ R) m4)
                                ?_ ?_
                              · intro J4 hJ4
                                exact hJ4 ⟨st1.qlen - 1#64, st3.wsL, by grind (instances := 0),
                                  st3.hlen, st3.hlo⟩ m3 hm3
                              · rintro J4 st4 m4 hm4 hstep4
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have he_pos : 0 < st4.endIdx.toNat := hc
                                      have h0_lt : 0 < st4.wsL.length := by
                                        rw [st4.hlen]; omega
                                      have h0_lt' : (0#64 : BitVec 64).toNat <
                                          st4.wsL.length := by simpa using h0_lt
                                      have he_lt : st4.endIdx.toNat < st4.wsL.length := by
                                        rw [st4.hlen]; have := st4.hend; omega
                                      have he4_div : (st4.endIdx * 4#64).toNat / 4 =
                                          st4.endIdx.toNat := by
                                        have := st4.hend; grind (instances := 0)
                                      have he4_mod : (st4.endIdx * 4#64).toNat % 4 = 0 := by
                                        have := st4.hend; grind (instances := 0)
                                      have he_idx : (st4.endIdx * 4#64).toNat / 4 <
                                          st4.wsL.length := by rw [he4_div]; exact he_lt
                                      have he_lt' : (st4.endIdx * 4#64).toNat / 4 <
                                          (st4.wsL.set 0 (st4.wsL[(st4.endIdx * 4#64).toNat /
                                            4]'he_idx)).length := by
                                        rw [List.length_set]; exact he_idx
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i m4a ws1 hws1 hlen1 hm4a m4b ws2 hws2 hlen2
                                            hm4b
                                          have hlo_sw : ∀ k, k < st1.qlen.toNat →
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
                                              array (t := i32) h.q_stamp st1.qsL ⋆
                                              array (t := i32) h.q_prev st1.qpL ⋆
                                              array (t := i32) h.q_next st1.qnL ⋆
                                              array (t := i32) h.wsort ws2 ⋆
                                              (array (t := i32) h.flags fl ⋆ R)) m4b := by
                                            simp only [Std.ExtHashMap.sep_assoc] at hm4b ⊢
                                            exact hm4b
                                          let Rs := (Eq (h.At hp) ⋆
                                            array (t := i32) h.q_prev st1.qpL ⋆
                                            array (t := i32) h.q_next st1.qnL ⋆
                                            (array (t := i32) h.flags fl ⋆ R))
                                          let Ps : Post [] := fun _ m' =>
                                            ∃ ws' : List (BitVec 32),
                                              ws'.length = ws2.length ∧
                                              (∀ k, st4.endIdx.toNat ≤ k →
                                                ws'[k]? = ws2[k]?) ∧
                                              (∀ k, k < st4.endIdx.toNat →
                                                ∃ j, j < st4.endIdx.toNat ∧
                                                  ws'[k]? = ws2[j]?) ∧
                                              (array (t := i32) h.q_stamp st1.qsL ⋆
                                                array (t := i32) h.wsort ws' ⋆ Rs) m'
                                          unfold wp
                                          dsimp only [vals, Arg.val]
                                          refine ⟨Ps, X, hsift _ m4b Ps X ?_,
                                            fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                                          · refine ⟨st1.qsL, ws2, Rs,
                                              by exact he_pos,
                                              by rw [hws2_len]; have := st4.hend; omega,
                                              by have := st4.hend; have := hncv_bd; omega,
                                              fun k hk => Nat.lt_of_lt_of_le (hlo_sw k
                                                (Nat.lt_trans hk st4.hend))
                                                (by rw [st1.hqs]; exact hqs_len),
                                              qmem_to_sift hm4b', ?_⟩
                                            intro ws' m' hlen' hhi' hlo' hm'
                                            exact ⟨ws', hlen', hhi', hlo', hm'⟩
                                          · rcases hm' with
                                              ⟨ws', hlen', hhi', hlo', hm''⟩
                                            have hlo_all' : ∀ k, k < st1.qlen.toNat →
                                                (ws'[k]?.getD 0#32).toNat < ncv.toNat :=
                                              qsort_lo_of_sift (Nat.le_of_lt st4.hend)
                                                hlo_sw hhi' hlo'
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                refine hstep4 ⟨st4.endIdx - 1#64, ws',
                                                  by have := st4.hend; grind (instances := 0),
                                                  by rw [hlen', hws2_len], hlo_all'⟩ m' ?_ ?_
                                                · dsimp only; grind (instances := 0)
                                                · have hm_back := qmem_from_sift hm''
                                                  simp only [Std.ExtHashMap.sep_assoc] at hm_back ⊢
                                                  exact hm_back
                                  · ftactic =>
                                      exact hJ2 ⟨st4.wsL, st4.hlen, st4.hlo⟩ m4 hm4
                  · ftactic =>
                      exact hJ2 ⟨st1.wsL, st1.hlen, st1.hlo⟩ m1
                        (by simp only [Std.ExtHashMap.sep_assoc] at hm1 ⊢; exact hm1)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
