/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Congruence Top-Level Worklist Setup Proof (`Proofs.Congruence.CongTopWorklist`)

`O(1)` head-step WP proof for `cg_worklist_setup_expr`, covering the hash-table / occurrence-bucket
and control-header allocation plus `kissat_congruence_worklist_extract` invocation inside
`kissat_congruence`. Zero `FullMem`, zero `public section`, zero `Proof.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Congruence

private theorem cg_inq_words_toNat (cv : BitVec 64) (hcv : cv.toNat < 2 * dimacsBound) :
    let w0 := (cv + 31#64) >>> BitVec.signExtend 64 5#32
    w0.toNat = (cv.toNat + 31) / 32 ∧
      (w0 = 0#64 → (1#64 : BitVec 64).toNat = congInqWords cv.toNat) ∧
      (w0 ≠ 0#64 → w0.toNat = congInqWords cv.toNat) := by
  have hcv30 : cv.toNat < 2 ^ 30 := Nat.lt_of_lt_of_le hcv (by decide)
  have hadd : (cv + 31#64).toNat = cv.toNat + 31 := by
    rw [BitVec.toNat_add, show (31#64 : BitVec 64).toNat = 31 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hcv30 31) (by decide))]
  have hse : BitVec.signExtend 64 5#32 = 5#64 := by decide
  have hw0 : ((cv + 31#64) >>> BitVec.signExtend 64 5#32).toNat = (cv.toNat + 31) / 32 := by
    rw [hse, show (cv + 31#64) >>> 5#64 = (cv + 31#64) >>> (5#64 : BitVec 64).toNat from rfl,
      BitVec.toNat_ushiftRight, show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.shiftRight_eq_div_pow, hadd]
  refine ⟨hw0, fun hz => ?_, fun hnz => ?_⟩
  · have h0 : (cv.toNat + 31) / 32 = 0 := by rw [← hw0, hz]; rfl
    unfold congInqWords; rw [h0]; decide
  · have hpos : 1 ≤ (cv.toNat + 31) / 32 :=
      match Nat.eq_zero_or_pos ((cv.toNat + 31) / 32) with
      | .inl h0 => absurd (BitVec.eq_of_toNat_eq (by rw [hw0, h0]; rfl)) hnz
      | .inr hp => hp
    unfold congInqWords; rw [hw0, Nat.max_eq_right hpos]

/-- Worklist state carried from `worklist_extract` through `attach` / `find_units_equivs` to
`worklist_merge`. -/
@[expose] public def CgWlState (F_cur : List (List Nat)) (g_len ctrl_off : BitVec 64)
    (has_wl : Bool) (h : FullHdr) (vs : ArrVals) : Prop :=
  if has_wl then
    0 < g_len.toNat ∧ g_len.toNat ≤ ctrl_off.toNat ∧
    ∃ occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz,
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      CongCtrlLayout h vs.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
        g_len.toNat ht_off ht_sz ∧
      ∃ occ_end, CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs.scratch_buf
  else ctrl_off = 0#64

public theorem cg_wlState_congr {F_cur : List (List Nat)} {g_len ctrl_off : BitVec 64}
    {has_wl : Bool} {h h' : FullHdr} {vs vs' : ArrVals}
    (hwl : CgWlState F_cur g_len ctrl_off has_wl h vs)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hscr : vs'.scratch_buf = vs.scratch_buf) :
    CgWlState F_cur g_len ctrl_off has_wl h' vs' := by
  cases has_wl
  · exact hwl
  · dsimp only [CgWlState] at hwl ⊢
    obtain ⟨h1, h2, ob, bo, to_, io, qo, ho, hs, hseq, hlay, hht, hocc⟩ := hwl
    have hsc_e : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
    refine ⟨h1, h2, ob, bo, to_, io, qo, ho, hs, ?_, ?_, ?_, ?_⟩
    · rw [hcv, hscr]; exact hseq
    · dsimp only [CongCtrlLayout] at hlay ⊢
      rw [hsc_e, hcv, hscr]; exact hlay
    · rw [hcv, hscr]; exact hht
    · rw [hscr]; exact hocc

@[expose] public noncomputable def cg_worklist_ctrl_exit_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool, i64, .bool]) (h tick_lim g_len pScr te_init : V i64)
    (early20 has_wl : V .bool)
    (ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz k : V i64) : Expr V L [i64] :=
  let st32 (off val : V i64) (cont : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var off, (.imm 4, ()))⟩ fun m =>
    .let_ ⟨.add i64, (.var pScr, (.var m.1, ()))⟩ fun a =>
    .let_ ⟨.trunc 64 32, (.var val, ())⟩ fun v =>
    .store (t := i32) (.var v.1) (.var a.1) cont
  let st32_0 (off : V i64) (cont : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var off, (.imm 4, ()))⟩ fun m =>
    .let_ ⟨.add i64, (.var pScr, (.var m.1, ()))⟩ fun a =>
    .store (t := i32) (.imm 0) (.var a.1) cont
  .let_ ⟨.add i64, (.var h, (.imm 1144, ()))⟩ fun r1 =>
  .store (t := i64) (.imm 0) (.var r1.1)
    (st32 ctrl_off occ_bkt
      (.let_ ⟨.add i64, (.var ctrl_off, (.imm 1, ()))⟩ fun k1 =>
       st32 k1.1 bkt_off
         (.let_ ⟨.add i64, (.var ctrl_off, (.imm 2, ()))⟩ fun k2 =>
          st32 k2.1 inq_off
            (.let_ ⟨.add i64, (.var ctrl_off, (.imm 3, ()))⟩ fun k3 =>
             st32 k3.1 q_off
               (.let_ ⟨.add i64, (.var ctrl_off, (.imm 4, ()))⟩ fun k4 =>
                st32_0 k4.1
                  (.let_ ⟨.add i64, (.var ctrl_off, (.imm 5, ()))⟩ fun k5 =>
                   st32_0 k5.1
                     (.let_ ⟨.add i64, (.var ctrl_off, (.imm 6, ()))⟩ fun k6 =>
                      st32 k6.1 ht_off
                        (.let_ ⟨.add i64, (.var ctrl_off, (.imm 7, ()))⟩ fun k7 =>
                         st32 k7.1 ht_sz
                           (.let_ ⟨.add i64, (.var ctrl_off, (.imm 8, ()))⟩ fun k8 =>
                            st32 k8.1 te_init
                              (.let_ ⟨.add i64, (.var ctrl_off, (.imm 9, ()))⟩ fun k9 =>
                               st32 k9.1 tail_off
                                 (.group (sig := [[.bool]]) (fun _Js9 =>
                                    .cons (fun q =>
                                      .jump J_out (.var k, (.var q.1,
                                        (.var ctrl_off, (.var has_wl, ()))))) .nil)
                                  fun Js9 =>
                                  .call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "kissat_congruence_worklist_extract"
                                    (.var h, (.var g_len, (.var ctrl_off,
                                      (.var tick_lim, ()))))
                                    fun wr =>
                                  .let_ ⟨.cmp .eq i64 .bool rfl, (.var wr.1, (.imm 20, ()))⟩
                                    fun wc =>
                                  .jnz (.var wc.1) (.jump Js9.1 (.imm true, ()))
                                    (.jump Js9.1 (.var early20, ())))))))))))))

@[expose] public noncomputable def cg_worklist_ctrl_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool, i64, .bool]) (h tick_lim g_len pScr te_init : V i64)
    (early20 has_wl : V .bool)
    (ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js8 => .cons (fun p50 =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var p50.1, (.var ht_sz, ()))⟩ fun hc =>
     .jnz (.var hc.1)
       (.let_ ⟨.add i64, (.var ht_off, (.var p50.1, ()))⟩ fun ha0 =>
        .let_ ⟨.mul i64, (.var ha0.1, (.imm 4, ()))⟩ fun ha1 =>
        .let_ ⟨.add i64, (.var pScr, (.var ha1.1, ()))⟩ fun ha2 =>
        .store (t := i32) (.imm 4294967295) (.var ha2.1)
          (.let_ ⟨.add i64, (.var p50.1, (.imm 1, ()))⟩ fun hi1 =>
           .jump Js8.1 (.var hi1.1, ())))
       (cg_worklist_ctrl_exit_expr J_out h tick_lim g_len pScr te_init early20 has_wl
         ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz p50.1)) .nil)
    fun Js8 => .jump Js8.1 (.imm 0, ())

@[expose] public noncomputable def cg_ht_sz_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool, i64, .bool]) (h tick_lim g_len pScr te_init : V i64)
    (early20 has_wl : V .bool)
    (ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off : V i64) : Expr V L [i64] :=
  let sext1 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o => k o.1
  .group (sig := [[i64]]) (fun Js6 => .cons (fun p48 =>
     .group (sig := [[]]) (fun _Js7 => .cons (fun _ =>
        cg_worklist_ctrl_expr J_out h tick_lim g_len pScr te_init early20 has_wl ht_off occ_bkt
          bkt_off tail_off inq_off q_off ctrl_off p48.1) .nil)
     fun Js7 =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var p48.1, (.var g_len, ()))⟩ fun sc =>
     .jnz (.var sc.1)
       (sext1 fun o =>
        .let_ ⟨.shl i64, (.var p48.1, (.var o, ()))⟩ fun sh =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var sh.1, (.var ht_max, ()))⟩ fun s2 =>
        .jnz (.var s2.1)
          (sext1 fun o2 =>
           .let_ ⟨.shl i64, (.var p48.1, (.var o2, ()))⟩ fun sh2 =>
           .jump Js6.1 (.var sh2.1, ()))
          (.jump Js7.1 ()))
       (.jump Js7.1 ())) .nil) fun Js6 => .jump Js6.1 (.imm 64, ())

@[expose] public noncomputable def cg_occ_bkt_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool, i64, .bool]) (h tick_lim g_len pScr nlits te_init : V i64)
    (early20 has_wl : V .bool) (ht_max ht_off rem_occ inq_words : V i64) : Expr V L [i64] :=
  let sext1 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o => k o.1
  .group (sig := [[i64]]) (fun Js4 => .cons (fun p41 =>
     .group (sig := [[]]) (fun _Js5 => .cons (fun _ =>
        .let_ ⟨.sub i64, (.var ht_off, (.var p41.1, ()))⟩ fun bkt_off =>
        .let_ ⟨.sub i64, (.var bkt_off.1, (.var p41.1, ()))⟩ fun tail_off =>
        .let_ ⟨.sub i64, (.var tail_off.1, (.var inq_words, ()))⟩ fun inq_off =>
        .let_ ⟨.sub i64, (.var inq_off.1, (.var p41.1, ()))⟩ fun q_off =>
        .let_ ⟨.sub i64, (.var q_off.1, (.imm 12, ()))⟩ fun ctrl_off =>
        cg_ht_sz_expr J_out h tick_lim g_len pScr te_init early20 has_wl ht_max ht_off p41.1
          bkt_off.1 tail_off.1 inq_off.1 q_off.1 ctrl_off.1) .nil)
     fun Js5 =>
     sext1 fun o =>
     .let_ ⟨.shl i64, (.var p41.1, (.var o, ()))⟩ fun sh =>
     .let_ ⟨.cmp .ule i64 .bool rfl, (.var sh.1, (.imm 4194304, ()))⟩ fun c1 =>
     .jnz (.var c1.1)
       (sext1 fun o2 =>
        .let_ ⟨.shl i64, (.var p41.1, (.var o2, ()))⟩ fun sh2 =>
        sext1 fun o2b =>
        .let_ ⟨.shl i64, (.var nlits, (.var o2b, ()))⟩ fun nl2 =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var sh2.1, (.var nl2.1, ()))⟩ fun c2 =>
        .jnz (.var c2.1)
          (sext1 fun o3 =>
           .let_ ⟨.shl i64, (.var p41.1, (.var o3, ()))⟩ fun sh3 =>
           .let_ ⟨.mul i64, (.var sh3.1, (.imm 19, ()))⟩ fun m19 =>
           .let_ ⟨.add i64, (.var m19.1, (.var inq_words, ()))⟩ fun a1 =>
           .let_ ⟨.add i64, (.var a1.1, (.imm 12, ()))⟩ fun a2 =>
           .let_ ⟨.cmp .ule i64 .bool rfl, (.var a2.1, (.var rem_occ, ()))⟩ fun c3 =>
           .jnz (.var c3.1)
             (sext1 fun o4 =>
              .let_ ⟨.shl i64, (.var p41.1, (.var o4, ()))⟩ fun sh4 =>
              .let_ ⟨.mul i64, (.var sh4.1, (.imm 20, ()))⟩ fun m20 =>
              .let_ ⟨.cmp .ule i64 .bool rfl, (.var m20.1, (.var rem_occ, ()))⟩ fun c4 =>
              .jnz (.var c4.1)
                (sext1 fun o5 =>
                 .let_ ⟨.shl i64, (.var p41.1, (.var o5, ()))⟩ fun sh5 =>
                 .jump Js4.1 (.var sh5.1, ()))
                (.jump Js5.1 ()))
             (.jump Js5.1 ()))
          (.jump Js5.1 ()))
       (.jump Js5.1 ())) .nil) fun Js4 => .jump Js4.1 (.imm 16, ())

@[expose] public noncomputable def cg_worklist_setup_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool, i64, .bool]) (h tick_lim cv nlits g_len pScr te_init d0 : V i64)
    (early20 has_wl : V .bool) : Expr V L [i64] :=
  let ld64_928 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.add i64, (.var h, (.imm 928, ()))⟩ fun a => .load i64 (.var a.1) k
  let sext1 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o => k o.1
  .jnz (.var has_wl)
    (ld64_928 fun sc0 =>
     .let_ ⟨.sub i64, (.var sc0, (.var g_len, ()))⟩ fun free_scr =>
     .group (sig := [[i64]]) (fun Js1 => .cons (fun p30 =>
        .group (sig := [[]]) (fun _Js2 => .cons (fun _ =>
           ld64_928 fun sc1 =>
           .let_ ⟨.sub i64, (.var sc1, (.var p30.1, ()))⟩ fun ht_off =>
           .let_ ⟨.sub i64, (.var ht_off.1, (.var g_len, ()))⟩ fun rem_occ =>
           .let_ ⟨.add i64, (.var cv, (.imm 31, ()))⟩ fun cv31 =>
           .let_ ⟨.sext 32 64, (.imm 5, ())⟩ fun s5 =>
           .let_ ⟨.lshr i64, (.var cv31.1, (.var s5.1, ()))⟩ fun iw0 =>
           .group (sig := [[i64]]) (fun _Js3 => .cons (fun inq_w =>
              .group (sig := [[i64, .bool, i64, .bool]]) (fun _Js4 => .cons (fun q =>
                 .jump J_out (.var q.1, (.var q.2.1, (.var q.2.2.1, (.var q.2.2.2.1, ()))))) .nil)
              fun Js4 =>
              .let_ ⟨.add i64, (.var inq_w.1, (.imm 60, ()))⟩ fun iw60 =>
              .let_ ⟨.cmp .ult i64 .bool rfl, (.var rem_occ.1, (.var iw60.1, ()))⟩ fun c_rem =>
              .jnz (.var c_rem.1)
                (.jump Js4.1 (.var d0, (.var early20, (.imm 0, (.imm false, ())))))
                (cg_occ_bkt_expr Js4.1 h tick_lim g_len pScr nlits te_init early20 has_wl p30.1
                  ht_off.1 rem_occ.1 inq_w.1)) .nil)
           fun Js3 =>
           .let_ ⟨.cmp .eq i64 .bool rfl, (.var iw0.1, (.imm 0, ()))⟩ fun c_iw0 =>
           .jnz (.var c_iw0.1) (.jump Js3.1 (.imm 1, ())) (.jump Js3.1 (.var iw0.1, ()))) .nil)
        fun Js2 =>
        .let_ ⟨.mul i64, (.var p30.1, (.imm 4, ()))⟩ fun m4 =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var m4.1, (.var free_scr.1, ()))⟩ fun c1 =>
        .jnz (.var c1.1)
          (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p30.1, (.imm 8388608, ()))⟩ fun c2 =>
           .jnz (.var c2.1)
             (sext1 fun o =>
              .let_ ⟨.shl i64, (.var p30.1, (.var o, ()))⟩ fun sh =>
              .jump Js1.1 (.var sh.1, ()))
             (.jump Js2.1 ()))
          (.jump Js2.1 ())) .nil) fun Js1 => .jump Js1.1 (.imm 64, ()))
    (.jump J_out (.var d0, (.var early20, (.imm 0, (.var has_wl, ())))))

/-! ## 0. Pure Bounds, Memory & `O(1)` Head-Step Micro-Kit -/

private def CgOutInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hp g_len : BitVec 64) (R : Mem 64 → Prop) (e' : Bool) (co' : BitVec 64) (hwl' : Bool)
    (mb : Mem 64) : Prop :=
  ∃ hb vsb, CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
    CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧ CgWlState F_cur g_len co' hwl' hb vsb ∧
    (e' = true → F0.Unsat) ∧ (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb

private def CgLayout (ha : FullHdr) (g_len ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off
    ctrl_off : BitVec 64) (p : Nat) : Prop :=
  0 < g_len.toNat ∧ g_len.toNat ≤ 67108863 ∧ 4 ≤ p ∧ p ≤ 22 ∧ occ_bkt.toNat = 2 ^ p ∧
  occ_bkt.toNat ≤ congOccBktMax ∧
  3 * occ_bkt.toNat + congInqWords ha.cur_vars.toNat + 12 ≤
    ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat ∧
  ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat ∧
  bkt_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat ∧
  tail_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat ∧
  inq_off.toNat =
    ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat ∧
  q_off.toNat =
    ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat ∧
  ctrl_off.toNat =
    ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat - 12

private theorem cw_add_le_of_sub {a b c : Nat} (ha : 0 < a) (h : a ≤ c - b) : b + a ≤ c :=
  match Nat.lt_or_ge c b with
  | .inl hlt => by
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] at h
    exact absurd (Nat.lt_of_lt_of_le ha h) (Nat.not_lt_zero _)
  | .inr hle => Nat.add_comm a b ▸ Nat.add_le_of_le_sub hle h

private theorem cw_inq_lt {cv : Nat} (hcv : cv < 2 * dimacsBound) : congInqWords cv < 2 ^ 30 :=
  Nat.max_lt.mpr ⟨by decide, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) <| Nat.lt_trans
    (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hcv (by decide : 2 * dimacsBound ≤ 2 ^ 29)) 31)
    (by decide)⟩

private theorem cg_ctrl_off_arith {sc hm b w g co : Nat} (hsc : sc < 2 ^ 31)
    (h3 : 3 * b + w + 12 ≤ sc - hm - g) (hco : co = sc - hm - 3 * b - w - 12) :
    g ≤ co ∧ co + 10 ≤ sc ∧ hm ≤ sc ∧ g ≤ sc - hm ∧
      ∀ (d : BitVec 64), d.toNat ≤ 9 → ∀ (x : BitVec 64), x.toNat = co →
        (x + d).toNat = co + d.toNat := by
  have hpos : 0 < 3 * b + w + 12 := Nat.add_pos_right _ (by decide)
  have hg_sum : g + (3 * b + w + 12) ≤ sc - hm := cw_add_le_of_sub hpos h3
  have h3_schm : 3 * b + w + 12 ≤ sc - hm := Nat.le_trans (Nat.le_add_left _ g) hg_sum
  have hhm_le : hm ≤ sc := Nat.le_trans (Nat.le_add_right _ _) (cw_add_le_of_sub hpos h3_schm)
  have hco_eq : co = sc - hm - (3 * b + w + 12) := by
    rw [hco, Nat.sub_sub (sc - hm), Nat.sub_sub (sc - hm)]
  have h12_le : 12 ≤ sc - hm - 3 * b - w := by
    rw [Nat.sub_sub (sc - hm)]; exact Nat.le_sub_of_add_le (Nat.add_comm _ 12 ▸ h3_schm)
  have hco12 : co + 12 ≤ sc := by
    rw [hco, Nat.sub_add_cancel h12_le]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hco10 : co + 10 ≤ sc := Nat.le_trans (Nat.add_le_add_left (by decide : 10 ≤ 12) co) hco12
  refine ⟨hco_eq.symm ▸ Nat.le_sub_of_add_le hg_sum, hco10, hhm_le,
    Nat.le_trans (Nat.le_add_right _ _) hg_sum, fun d hd x hx => ?_⟩
  rw [BitVec.toNat_add, hx, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.le_trans hd (by decide : 9 ≤ 10)) co)
    (Nat.lt_of_le_of_lt hco10 hsc)) (by decide))]

private theorem cw_occ_subs {sc hm b w g : Nat} {ht_off occ_bkt inq_words : BitVec 64}
    (hht_o : ht_off.toNat = sc - hm) (hb : occ_bkt.toNat = b) (hw : inq_words.toNat = w)
    (h3 : 3 * b + w + 12 ≤ sc - hm - g) :
    (ht_off - occ_bkt).toNat = sc - hm - b ∧
    (ht_off - occ_bkt - occ_bkt).toNat = sc - hm - 2 * b ∧
    (ht_off - occ_bkt - occ_bkt - inq_words).toNat = sc - hm - 2 * b - w ∧
    (ht_off - occ_bkt - occ_bkt - inq_words - occ_bkt).toNat = sc - hm - 3 * b - w ∧
    (ht_off - occ_bkt - occ_bkt - inq_words - occ_bkt - 12#64).toNat =
      sc - hm - 3 * b - w - 12 := by
  have hsum : 3 * b + w + 12 ≤ sc - hm := Nat.le_trans h3 (Nat.sub_le _ _)
  have h3bw : 3 * b + w ≤ sc - hm := Nat.le_trans (Nat.le_add_right _ 12) hsum
  have h3b : 3 * b ≤ sc - hm := Nat.le_trans (Nat.le_add_right _ w) h3bw
  have h2b_eq : 2 * b + b = 3 * b := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have hbkt : (ht_off - occ_bkt).toNat = sc - hm - b := by
    rw [cg_bv64_sub_toNat (hht_o.symm ▸ hb.symm ▸
      Nat.le_trans (Nat.le_mul_of_pos_left b (by decide)) h3b), hht_o, hb]
  have h2b : b + b ≤ sc - hm := by
    rw [← Nat.two_mul]; exact Nat.le_trans (Nat.mul_le_mul_right b (by decide : 2 ≤ 3)) h3b
  have htail : (ht_off - occ_bkt - occ_bkt).toNat = sc - hm - 2 * b := by
    rw [cg_bv64_sub_toNat (hbkt.symm ▸ hb.symm ▸ Nat.le_sub_of_add_le h2b), hbkt, hb,
      Nat.sub_sub, ← Nat.two_mul]
  have h2bw : 2 * b + w ≤ sc - hm :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right b (by decide : 2 ≤ 3)) w) h3bw
  have hinq : (ht_off - occ_bkt - occ_bkt - inq_words).toNat = sc - hm - 2 * b - w := by
    rw [cg_bv64_sub_toNat (htail.symm ▸ hw.symm ▸ Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ h2bw)),
      htail, hw]
  have hq : (ht_off - occ_bkt - occ_bkt - inq_words - occ_bkt).toNat = sc - hm - 3 * b - w := by
    have hle : b ≤ sc - hm - 2 * b - w := by
      rw [Nat.sub_sub (sc - hm)]
      exact Nat.le_sub_of_add_le
        (by rw [← Nat.add_assoc, Nat.add_comm b (2 * b), h2b_eq]; exact h3bw)
    rw [cg_bv64_sub_toNat (hinq.symm ▸ hb.symm ▸ hle), hinq, hb, Nat.sub_right_comm _ w b,
      Nat.sub_sub (sc - hm), h2b_eq]
  have hctrl : (ht_off - occ_bkt - occ_bkt - inq_words - occ_bkt - 12#64).toNat =
      sc - hm - 3 * b - w - 12 := by
    have h12 : 12 ≤ sc - hm - 3 * b - w := by
      rw [Nat.sub_sub (sc - hm)]; exact Nat.le_sub_of_add_le (Nat.add_comm _ 12 ▸ hsum)
    rw [cg_bv64_sub_toNat (hq.symm ▸ h12), hq]; rfl
  exact ⟨hbkt, htail, hinq, hq, hctrl⟩

private theorem cw_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem cw_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem cw_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem cw_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem cw_hdr_ld_base {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem cw_hdr_st_base {hp v0 v : BitVec 64} {h h' : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : h.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem cw_ld_sc {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congAllArrs vs ⋆ R) m) (hk : wp Γ Q X (k h.scratch_cap) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun a => .load i64 (.var a.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (cw_ld_l hm fun h1 => cw_ld_l h1 fun h2 => cw_hdr_ld_base (by decide) h.slice_scratch_cap h2) hk
private theorem cw_st_res0 {hp : BitVec 64} {h : FullHdr} {scr : List (BitVec 32)}
    {S R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ S ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_res_sz 0#64).At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ S ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun r1 =>
      .store (t := i64) (.imm 0) (.var r1.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl
    (cw_st_l hm fun h1 => cw_st_l h1 fun h2 => cw_st_l h2 fun h3 =>
      cw_hdr_st_base (by decide) h.slice_res_sz (h.set_res_sz_toBytes 0#64) h3) hk
private theorem cw_st_scr_u64 {H S R : Mem 64 → Prop} {pScr off val : BitVec 64}
    {scr : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs}
    (hm : (H ⋆ array (t := i32) pScr scr ⋆ S ⋆ R) m) (hn : off.toNat = n) (hi : n < scr.length)
    (hk : ∀ m', (H ⋆ array (t := i32) pScr (scr.set n (val.setWidth 32)) ⋆ S ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var off, (.imm 4, ()))⟩ fun pm =>
      .let_ ⟨.add i64, (.var pScr, (.var pm.1, ()))⟩ fun pa =>
      .let_ ⟨.trunc 64 32, (.var val, ())⟩ fun pv => .store (t := i32) (.var pv.1) (.var pa.1) k)
      m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_store rfl (cw_addr4 hn) (cw_st_l hm fun h1 => cw_st_l h1 fun h2 =>
      cw_st_r (t := i32) (val.setWidth 32) (by decide) hi h2) hk
private theorem cw_st_scr_imm {H S R : Mem 64 → Prop} {pScr off : BitVec 64} {v : BitVec 32}
    {scr : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs}
    (hm : (H ⋆ array (t := i32) pScr scr ⋆ S ⋆ R) m) (hn : off.toNat = n) (hi : n < scr.length)
    (hk : ∀ m', (H ⋆ array (t := i32) pScr (scr.set n v) ⋆ S ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var off, (.imm 4, ()))⟩ fun pm =>
      .let_ ⟨.add i64, (.var pScr, (.var pm.1, ()))⟩ fun pa =>
      .store (t := i32) (.imm v) (.var pa.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_store rfl (cw_addr4 hn) (cw_st_l hm fun h1 => cw_st_l h1 fun h2 =>
      cw_st_r (t := i32) v (by decide) hi h2) hk
private theorem cw_jnz_eq {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i64 .bool rfl, (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF fun heq => Bool.noConfusion ((beq_iff_eq.mpr heq).symm.trans hf))
private theorem cw_jnz_ult {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i64 .bool rfl, (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))
private theorem cw_jnz_ule {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule i64 .bool rfl, (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))
private theorem cw_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x <<< 1#64, ())) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o =>
      .let_ ⟨.shl i64, (.var x, (.var o.1, ()))⟩ k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide)
    (by simpa only [Arg.val, Lib.KissatBvKit.bv64_shl_nat1_eq] using hk)

end HeadKit

/-! ## 1. Worklist Hash-Table Init, Control Header & Extract Call -/

private theorem cg_worklist_ctrl_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len te_init ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off
      ht_sz : BitVec 64} {p : Nat} {J_out : Cont [i64, .bool, i64, .bool]}
    (hL : CgLayout ha g_len ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off p)
    (hpos : 0 < ht_sz.toNat) (hle_sz : ht_sz.toNat ≤ ht_max.toNat)
    (hmax_sz : ht_sz.toNat ≤ 8388608)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ d e' co' hwl' mb, CgOutInv F0 F_cur h0 vs0 hp g_len R e' co' hwl' mb →
      J_out (d, e', co', hwl', ()) mb) :
    wp Γ Q X (cg_worklist_ctrl_expr J_out hp tick_lim g_len ha.scratch_buf te_init false true
      ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz) ma := by
  obtain ⟨hgl0, hgl67, hp4, hp22, hvp, hmax_o, h3_o, hht_o, hbkt_o, htail_o, hinq_o, hq_o,
    hctrl_o⟩ := hL
  have hsc31 : ha.scratch_cap.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le hsta.core.caps.scratch_cap_lt (by decide)
  obtain ⟨hgl_ctrl, hco_sc, hhm_le, hgl_le_off, hco_add⟩ := cg_ctrl_off_arith hsc31 h3_o hctrl_o
  have hm_scr : (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf vsa.scratch_buf ⋆
      ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa ⋆ R) ma := by
    rw [cg_carve_scr, ← sep_assoc (Eq (ha.At hp))] at hma; exact hma
  unfold cg_worklist_ctrl_expr
  refine wp_loop_inv (ts := [i64])
    (fun xs m7 => ∃ scr7 : List (BitVec 32),
      xs.1.toNat ≤ ht_sz.toNat ∧ scr7.length = ha.scratch_cap.toNat ∧
      (∀ idx, idx < g_len.toNat → scr7[idx]? = vsa.scratch_buf[idx]?) ∧
      (∀ t, t < xs.1.toNat → scr7[ht_off.toNat + t]? = some 4294967295#32) ∧
      (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf scr7 ⋆
        ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa ⋆ R) m7)
    (fun xs _ => ht_sz.toNat - xs.1.toNat)
    (fun _ hJ8 => head_wp_jump rfl rfl (hJ8 _ _ ⟨vsa.scratch_buf, Nat.zero_le _,
      hsta.arr_lens .scratch_buf (by decide), fun _ _ => rfl,
      fun _ ht => absurd ht (Nat.not_lt_zero _), hm_scr⟩)) ?_
  rintro _ ⟨k, ⟨⟩⟩ m7 ⟨scr7, _, hlen7, hpref7, hclr7, hm7⟩ hJ8
  rw [Blocks.get_here]; dsimp only
  refine cw_jnz_ult rfl rfl (fun hk_lt => ?_) (fun hk_nlt => ?_)
  · have hk1 : (k + 1).toNat = k.toNat + 1 := by
      change (k.toNat + 1) % 2 ^ 64 = k.toNat + 1
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt) ht_sz.isLt)
    have hidx_lt : ht_off.toNat + k.toNat < scr7.length := by
      rw [hlen7, hht_o]
      have hlt := Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk_lt hle_sz)
        (ha.scratch_cap.toNat - ht_max.toNat)
      rwa [Nat.sub_add_cancel hhm_le] at hlt
    have hsum_eq : (ht_off + k).toNat = ht_off.toNat + k.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans (hlen7 ▸ hidx_lt)
        (Nat.lt_trans hsc31 (by decide)))]
    refine head_wp_add rfl rfl <| cw_st_scr_imm hm7 hsum_eq hidx_lt fun m8 hm8 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJ8 _ _
        (hk1.symm ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
        ⟨_, hk1.symm ▸ Nat.succ_le_of_lt hk_lt, List.length_set.trans hlen7,
          fun idx hidx => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hidx
              (Nat.le_trans (hht_o.symm ▸ hgl_le_off) (Nat.le_add_right _ _))))]
            exact hpref7 idx hidx,
          fun t ht => by
            dsimp only [vals, Arg.val] at ht; rw [hk1] at ht
            by_cases ht_k : t = k.toNat
            · subst ht_k; exact List.getElem?_set_self hidx_lt
            · rw [List.getElem?_set_ne fun he => ht_k (Nat.add_left_cancel he).symm]
              exact hclr7 t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) ht_k),
          hm8⟩)
  · have hslot : ∀ {i : Nat} {s : List (BitVec 32)}, i < 10 → s.length = scr7.length →
        ctrl_off.toNat + i < s.length := fun hi hs =>
      hs.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (hlen7.symm ▸ hco_sc)
    unfold cg_worklist_ctrl_exit_expr
    refine cw_st_res0 hm7 fun _ hm0 =>
      cw_st_scr_u64 hm0 rfl (hslot (by decide : 0 < 10) rfl) fun _ hm1 =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm1 (hco_add 1#64 (by decide) _ rfl)
        (hslot (by decide) List.length_set) fun _ hm2 =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm2 (hco_add 2#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm3 =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm3 (hco_add 3#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm4 =>
      head_wp_add rfl rfl <| cw_st_scr_imm hm4 (hco_add 4#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm5 =>
      head_wp_add rfl rfl <| cw_st_scr_imm hm5 (hco_add 5#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm6 =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm6 (hco_add 6#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm7' =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm7' (hco_add 7#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm8 =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm8 (hco_add 8#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun _ hm9 =>
      head_wp_add rfl rfl <| cw_st_scr_u64 hm9 (hco_add 9#64 (by decide) _ rfl)
        (hslot (by decide) (by simp only [List.length_set])) fun m10 hm10 => ?_
    have hbd := cg_ctrl_bundle (maxA := congAndArityMax) (F_cur := F_cur)
      (cv := ha.cur_vars.toNat) (te_init := te_init) hlen7 hsc31 hpref7 hclr7 hk_nlt hgl0
      (Nat.le_refl g_len.toNat) hgl67 hp4 hp22 hvp hmax_o h3_o hpos hle_sz hmax_sz
      hht_o hbkt_o htail_o hinq_o hq_o hctrl_o
    let scr_c :=
      (((((((((scr7.set ctrl_off.toNat (occ_bkt.setWidth 32)).set
        (ctrl_off.toNat + 1) (bkt_off.setWidth 32)).set
        (ctrl_off.toNat + 2) (inq_off.setWidth 32)).set
        (ctrl_off.toNat + 3) (q_off.setWidth 32)).set
        (ctrl_off.toNat + 4) 0#32).set (ctrl_off.toNat + 5) 0#32).set
        (ctrl_off.toNat + 6) (ht_off.setWidth 32)).set
        (ctrl_off.toNat + 7) (ht_sz.setWidth 32)).set
        (ctrl_off.toNat + 8) (te_init.setWidth 32)).set
        (ctrl_off.toNat + 9) (tail_off.setWidth 32)
    let vs_r := vsa.set .scratch_buf scr_c
    let h_r := ha.set_res_sz 0#64
    have hst_r0 : CongCoreState F0 F_cur congAllArrs h0 h_r vs0 vsa :=
      cg_coreState_with_ant_res hsta ha.ant_sz 0#64
    have hst_r := cg_coreState_set_arr hst_r0 (a := .scratch_buf) (by decide)
      (show vs_r.scratch_buf.length = expectedArrLen h_r .scratch_buf from hbd.1)
    have h_eq_arr : ArrSet h_r congAllArrs vs_r =
        (array (t := i32) ha.scratch_buf vs_r.scratch_buf ⋆
          ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa) := by
      rw [cg_carve_scr, ArrSet.congr_hdr (rfl : h_r.CfgEq ha)]
      exact congrArg (array (t := i32) ha.scratch_buf vs_r.scratch_buf ⋆ ·) <|
        ArrSet.congr_vals fun b hb => ArrVals.get_set_ne _ (fun e => absurd (e ▸ hb) (by decide)) _
    have hm_pre : (Eq (h_r.At hp) ⋆ ArrSet h_r congAllArrs vs_r ⋆ R) m10 := by
      rw [h_eq_arr, ← sep_assoc (Eq (h_r.At hp))]; exact hm10
    have hm_wkl : (Eq (h_r.At hp) ⋆ ArrSet h_r congEvalGateArrs vs_r ⋆
        (ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r ⋆ R)) m10 := by
      rw [cg_carve_worklist, ← sep_assoc (Eq (h_r.At hp)), sep_assoc] at hm_pre; exact hm_pre
    have hht_r : CongHtInv congAndArityMax F_cur h_r.cur_vars.toNat
        vs_r.scratch_buf vs_r.scratch_buf g_len.toNat ht_off.toNat ht_sz.toNat := fun t ht =>
      match hbd.2.2.2 t ht with
      | .inl h1 => Or.inl h1
      | .inr (.inl h2) => Or.inr (Or.inl h2)
      | .inr (.inr ⟨hg, hin⟩) => Or.inr (Or.inr
          ⟨congGateAt_frame hbd.2.2.1 hg, congGateInSeq_frame hbd.2.2.1 hin⟩)
    refine wp_join_group (ts := [.bool])
      (fun xs mb => CgOutInv F0 F_cur h0 vs0 hp g_len R xs.1 ctrl_off true mb)
      (fun _ xs mb hst => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ_out k xs.1 ctrl_off true mb hst)) ?_
    intro _ hJs9
    refine wp_call_of_spec _ _ (hWork _ m10 _ X ?_)
    dsimp only [congWorklistExtractSpec, vals, Arg.val]
    refine ⟨F0, F_cur, h_r, vs_r, occ_bkt.toNat, bkt_off.toNat, tail_off.toNat,
      inq_off.toNat, q_off.toNat, ht_off.toNat, ht_sz.toNat,
      ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r ⋆ R,
      (fun _ ha' => hst_r.arr_lens _ (congEvalGateArrs_sub_all ha')), hst_r.core,
      hlma, hst_r.repr_inv, hgl0, hgl_ctrl,
      congGateSeqOk_frame_slice (fun idx _ hi => hbd.2.2.1 idx hi) hgates, hbd.2.1, hht_r,
      hm_wkl, ?_⟩
    intro r hw vs_w ht_sz' mw hcfgw hlenw hcorew hlmw hcvw hflw halw htmpw hmcw hextw hdelw hdw
      hrefsw hreprw hseqw hlayw hhtw hoccw _ hunsw hguw hmw
    let vs_m := cgOverlay congEvalGateArrs vs_w vs_r
    have hst_m := cg_coreState_of_sub_cong hst_r
      ⟨hcfgw, hcvw, hflw, halw, htmpw, hmcw, hextw, hdelw, hdw⟩ hlenw hcorew hrefsw hreprw
      (fun _ => hguw) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hlm_m : CongLitMarksClear hw.max_vars.toNat vs_m.lit_mark := by
      change CongLitMarksClear hw.max_vars.toNat (vs_m.get .lit_mark)
      rw [cgOverlay_mem (a := .lit_mark) (by decide)]; exact hlmw
    have hscr_m : vs_m.scratch_buf = vs_w.scratch_buf :=
      cgOverlay_mem (sub := congEvalGateArrs) (a := .scratch_buf) (by decide)
    have hwl_m : CgWlState F_cur g_len ctrl_off true hw vs_m :=
      ⟨hgl0, hgl_ctrl, occ_bkt.toNat, bkt_off.toNat, tail_off.toNat, inq_off.toNat, q_off.toNat,
        ht_off.toNat, ht_sz', hscr_m.symm ▸ hseqw, hscr_m.symm ▸ hlayw, hscr_m.symm ▸ hhtw,
        hscr_m.symm ▸ hoccw⟩
    have hm_all : (Eq (hw.At hp) ⋆ ArrSet hw congAllArrs vs_m ⋆ R) mw := by
      have hre : ArrSet hw (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r =
          ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r :=
        (ArrSet.congr_hdr hcfgw).symm
      rw [cgOverlay_arrSet congEvalGateArrs_sub_all congAllArrs_nodup (by decide), hre,
        ← sep_assoc (Eq (hw.At hp)), sep_assoc]
      exact hmw
    exact cw_jnz_eq rfl rfl
      (fun hr20 => head_wp_jump rfl rfl
        (hJs9 _ _ ⟨hw, vs_m, hst_m, hlm_m, hwl_m, fun _ => hunsw hr20, hm_all⟩))
      (fun _ => head_wp_jump rfl rfl
        (hJs9 _ _ ⟨hw, vs_m, hst_m, hlm_m, hwl_m, fun h => Bool.noConfusion h, hm_all⟩))

/-! ## 2. Occurrence-Bucket, Hash-Table Size & Top-Level Setup -/

private theorem cg_occ_bkt_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len nlits te_init ht_max ht_off rem_occ inq_words : BitVec 64}
    {J_out : Cont [i64, .bool, i64, .bool]}
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hge : 64 ≤ ht_max.toNat) (hle : ht_max.toNat ≤ 8388608)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hrem : rem_occ.toNat = ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hinq_w : inq_words.toNat = congInqWords ha.cur_vars.toNat)
    (h3_16 : 3 * 16 + congInqWords ha.cur_vars.toNat + 12 ≤
      ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ d e' co' hwl' mb, CgOutInv F0 F_cur h0 vs0 hp g_len R e' co' hwl' mb →
      J_out (d, e', co', hwl', ()) mb) :
    wp Γ Q X (cg_occ_bkt_expr J_out hp tick_lim g_len ha.scratch_buf nlits te_init false true
      ht_max ht_off rem_occ inq_words) ma := by
  have hsc_64 : ha.scratch_cap.toNat < 2 ^ 64 := ha.scratch_cap.isLt
  have hinq_lt : inq_words.toNat < 2 ^ 30 := hinq_w.symm ▸ cw_inq_lt
    (Nat.lt_of_le_of_lt hsta.core.bounds.cur_vars_le hsta.core.bounds.max_vars_lt)
  unfold cg_occ_bkt_expr
  refine wp_loop_inv (ts := [i64])
    (fun xs m3 => ma = m3 ∧ (∃ p : Nat, 4 ≤ p ∧ p ≤ 22 ∧ xs.1.toNat = 2 ^ p) ∧
      16 ≤ xs.1.toNat ∧ xs.1.toNat ≤ congOccBktMax ∧
      3 * xs.1.toNat + congInqWords ha.cur_vars.toNat + 12 ≤
        ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (fun xs _ => 4194304 - xs.1.toNat)
    (fun _ hJ4 => head_wp_jump rfl rfl (hJ4 _ _ ⟨rfl, ⟨4, Nat.le_refl _, by decide, rfl⟩,
      by decide, by decide, h3_16⟩)) ?_
  rintro _ ⟨occ_bkt, ⟨⟩⟩ m3 ⟨rfl, ⟨p, hp4, hp22, hvp⟩, hge_o, hmax_o, h3_o⟩ hJ4
  rw [Blocks.get_here]; dsimp only
  refine wp_join_group (ts := []) (fun _ m4 => ma = m4) (fun _ _ m4 hm4 => by
    subst hm4; rw [Blocks.get_here]
    obtain ⟨hbkt, htail, hinq, hq, hctrl⟩ := cw_occ_subs hht_o rfl hinq_w h3_o
    refine head_wp_sub rfl rfl <| head_wp_sub rfl rfl <| head_wp_sub rfl rfl <|
      head_wp_sub rfl rfl <| head_wp_sub rfl rfl ?_
    unfold cg_ht_sz_expr
    refine wp_loop_inv (ts := [i64])
      (fun xs m5 => ma = m5 ∧ 0 < xs.1.toNat ∧ xs.1.toNat ≤ ht_max.toNat ∧ xs.1.toNat ≤ 8388608)
      (fun xs _ => ht_max.toNat - xs.1.toNat)
      (fun _ hJ6 => head_wp_jump rfl rfl (hJ6 _ _ ⟨rfl, by decide, hge, by decide⟩)) ?_
    rintro _ ⟨ht_sz, ⟨⟩⟩ m5 ⟨rfl, hpos, hle_sz, hmax_sz⟩ hJ6
    rw [Blocks.get_here]; dsimp only
    refine wp_join_group (ts := []) (fun _ m6 => ma = m6) (fun _ _ m6 hm6 => by
      subst hm6; rw [Blocks.get_here]
      exact cg_worklist_ctrl_wp Γ hWork ⟨hgl0, hgl67, hp4, hp22, hvp, hmax_o, h3_o, hht_o, hbkt,
        htail, hinq, hq, hctrl⟩ hpos hle_sz hmax_sz hsta hlma hgates hma hJ_out) ?_
    intro _ hJ7
    refine cw_jnz_ult rfl rfl (fun hlt_g => cw_shl1 <| cw_jnz_ule rfl rfl (fun hsh_le => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ7 () ma rfl)))
      (fun _ => head_wp_jump rfl rfl (hJ7 () ma rfl))
    have hs := cg_ht_sz_step hpos hlt_g hle_sz hle (by rw [cg_bv64_sext_one]; exact hsh_le)
    exact cw_shl1 <| head_wp_jump rfl rfl (hJ6 _ _ hs.1 ⟨rfl, hs.2.1, hs.2.2.1, hs.2.2.2⟩)) ?_
  intro _ hJ5
  refine cw_shl1 <| cw_jnz_ule rfl rfl (fun hsh1 => cw_shl1 <| cw_shl1 <| cw_jnz_ult rfl rfl
    (fun _ => cw_shl1 <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      cw_jnz_ule rfl rfl (fun hsh3_bv => cw_shl1 <| head_wp_mul rfl rfl <| cw_jnz_ule rfl rfl
        (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ5 () ma rfl)))
      (fun _ => head_wp_jump rfl rfl (hJ5 () ma rfl)))
    (fun _ => head_wp_jump rfl rfl (hJ5 () ma rfl)))
    (fun _ => head_wp_jump rfl rfl (hJ5 () ma rfl))
  have h19_lt : (occ_bkt <<< 1#64).toNat * 19 < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 19 hsh1) (by decide)
  have h19 : ((occ_bkt <<< 1#64) * 19).toNat = (occ_bkt <<< 1#64).toNat * 19 := by
    rw [BitVec.toNat_mul, show (19 : BitVec 64).toNat = 19 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h19_lt (by decide))]
  have ha1_lt : (occ_bkt <<< 1#64).toNat * 19 + inq_words.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.add_lt_add h19_lt hinq_lt) (by decide)
  have ha1 : ((occ_bkt <<< 1#64) * 19 + inq_words).toNat =
      (occ_bkt <<< 1#64).toNat * 19 + inq_words.toNat := by
    rw [BitVec.toNat_add, h19, Nat.mod_eq_of_lt (Nat.lt_trans ha1_lt (by decide))]
  have hsh3 : (occ_bkt <<< 1#64).toNat * 19 + congInqWords ha.cur_vars.toNat + 12 ≤
      rem_occ.toNat := by
    dsimp only [Arg.val] at hsh3_bv
    rw [BitVec.toNat_add, ha1, show (12 : BitVec 64).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right ha1_lt 12) (by decide)),
      hinq_w] at hsh3_bv
    exact hsh3_bv
  have hstep := cg_occ_step hp4 hp22 hvp hge_o hmax_o hsc_64 h3_o
    (by rw [cg_bv64_sext_one]; exact hsh1) (by rw [cg_bv64_sext_one, ← hrem]; exact hsh3)
  exact cw_shl1 <| head_wp_jump rfl rfl (hJ4 _ _ hstep.1 ⟨rfl, hstep.2⟩)

public theorem cg_worklist_setup_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim cv nlits g_len g_cap te_init d0 : BitVec 64} {early20 has_wl : Bool}
    {J_out : Cont [i64, .bool, i64, .bool]}
    (hscr_ge : 256 ≤ ha.scratch_cap.toNat)
    (hg_cap : g_cap.toNat ≤ 3 * ha.scratch_cap.toNat / 8)
    (hg_cap67 : g_cap.toNat ≤ 67108863)
    (hcv_eq : cv = ha.cur_vars)
    (_hnlits : nlits.toNat = 2 * ha.cur_vars.toNat)
    (hhwl : has_wl = true → early20 = false ∧ 0 < g_len.toNat ∧ g_len.toNat ≤ g_cap.toNat)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (huns_e : early20 = true → F0.Unsat)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (co' : Val i64) (hwl' : Bool)
      (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CgWlState F_cur g_len co' hwl' hb vsb →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', co', hwl', ()) mb) :
    wp Γ Q X (cg_worklist_setup_expr J_out hp tick_lim cv nlits g_len ha.scratch_buf te_init d0
      early20 has_wl) ma := by
  have hsc_64 : ha.scratch_cap.toNat < 2 ^ 64 := ha.scratch_cap.isLt
  have hcv_lt : ha.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hsta.core.bounds.cur_vars_le hsta.core.bounds.max_vars_lt
  unfold cg_worklist_setup_expr
  refine head_wp_jnz rfl (fun hhw => ?_) (fun hhw => ?_)
  · subst hhw
    obtain ⟨he_f, hgl0, hgl_c⟩ := hhwl rfl
    subst he_f; subst hcv_eq
    have hgl_le_38 : g_len.toNat ≤ 3 * ha.scratch_cap.toNat / 8 := Nat.le_trans hgl_c hg_cap
    have hgl_le_sc : g_len.toNat ≤ ha.scratch_cap.toNat := Nat.le_trans hgl_le_38 <|
      Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by decide : 3 ≤ 8)))
        (Nat.mul_div_right _ (by decide : 0 < 8) ▸ Nat.le_refl _)
    have hgl67 : g_len.toNat ≤ 67108863 := Nat.le_trans hgl_c hg_cap67
    have hfree_n : (ha.scratch_cap - g_len).toNat = ha.scratch_cap.toNat - g_len.toNat :=
      cg_bv64_sub_toNat hgl_le_sc
    refine cw_ld_sc hma <| head_wp_sub rfl rfl ?_
    refine wp_loop_inv (ts := [i64])
      (fun xs m1 => ma = m1 ∧ (∃ p547 : Nat, 6 ≤ p547 ∧ p547 ≤ 23 ∧ xs.1.toNat = 2 ^ p547) ∧
        64 ≤ xs.1.toNat ∧ xs.1.toNat ≤ 8388608 ∧
        (xs.1.toNat = 64 ∨ 2 * xs.1.toNat ≤ ha.scratch_cap.toNat - g_len.toNat))
      (fun xs _ => 8388608 - xs.1.toNat)
      (fun _ hJ1 => head_wp_jump rfl rfl (hJ1 _ _ ⟨rfl, ⟨6, Nat.le_refl _, by decide, rfl⟩,
        by decide, by decide, Or.inl rfl⟩)) ?_
    rintro _ ⟨ht_max, ⟨⟩⟩ m1 ⟨rfl, ⟨p547, hp6, hp23, hvp⟩, hv_ge, hv_le, hv_top⟩ hJ1
    rw [Blocks.get_here]; dsimp only
    have h56 := cg_ht_bkt_bound hscr_ge hgl_le_38 hv_ge hv_top
    refine wp_join_group (ts := [])
      (fun _ m2 => ma = m2 ∧ (ht_max.toNat = 64 ∨
        2 * ht_max.toNat ≤ ha.scratch_cap.toNat - g_len.toNat) ∧
        64 ≤ ht_max.toNat ∧ ht_max.toNat ≤ 8388608) ?_ ?_
    · rintro _ _ m2 ⟨rfl, _, hge, hle⟩; rw [Blocks.get_here]
      have hhm_gl : ht_max.toNat + g_len.toNat ≤ ha.scratch_cap.toNat :=
        Nat.add_le_of_le_sub hgl_le_sc (Nat.le_trans (Nat.le_add_right _ 56) h56)
      have hht_o : (ha.scratch_cap - ht_max).toNat = ha.scratch_cap.toNat - ht_max.toNat :=
        cg_bv64_sub_toNat (Nat.le_trans (Nat.le_add_right _ _) hhm_gl)
      have hrem : (ha.scratch_cap - ht_max - g_len).toNat =
          ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat := by
        rw [cg_bv64_sub_toNat (hht_o.symm ▸ Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hhm_gl)),
          hht_o]
      obtain ⟨_, hiw0, hiwnz⟩ := cg_inq_words_toNat ha.cur_vars hcv_lt
      refine cw_ld_sc hma <| head_wp_sub rfl rfl <| head_wp_sub rfl rfl <| head_wp_add rfl rfl <|
        head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl ?_
      refine wp_join_group (ts := [i64])
        (fun xs m3 => ma = m3 ∧ xs.1.toNat = congInqWords ha.cur_vars.toNat) ?_
        (fun _ hJ3 => cw_jnz_eq rfl rfl
          (fun hz => head_wp_jump rfl rfl (hJ3 _ _ ⟨rfl, hiw0 hz⟩))
          (fun hnz => head_wp_jump rfl rfl (hJ3 _ _ ⟨rfl, hiwnz hnz⟩)))
      rintro _ ⟨inq_w, ⟨⟩⟩ m3 ⟨rfl, hinq_w⟩; rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [i64, .bool, i64, .bool])
        (fun xs mb => CgOutInv F0 F_cur h0 vs0 hp g_len R xs.2.1 xs.2.2.1 xs.2.2.2.1 mb)
        (fun _ xs mb ⟨hb, vsb, hstb, hlmb, hwlb, hunsb, hmb⟩ => by
          rw [Blocks.get_here]
          exact head_wp_jump rfl rfl (hJ_out xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 hb vsb mb hstb
            hlmb hwlb hunsb hmb)) ?_
      intro _ hJ4
      have hinq60 : (inq_w + 60).toNat = congInqWords ha.cur_vars.toNat + 60 := by
        rw [BitVec.toNat_add, hinq_w, show (60 : BitVec 64).toNat = 60 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right (cw_inq_lt hcv_lt) 60) (by decide))]
      refine head_wp_add rfl rfl <| cw_jnz_ult rfl rfl
        (fun _ => head_wp_jump rfl rfl (hJ4 _ _ ⟨ha, vsa, hsta, hlma, rfl, huns_e, hma⟩))
        (fun hge_rem => ?_)
      have h3_16 : 3 * 16 + congInqWords ha.cur_vars.toNat + 12 ≤
          ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat := by
        dsimp only [Arg.val] at hge_rem; rw [hrem, hinq60] at hge_rem
        simpa only [Nat.add_right_comm 48 _ 12, Nat.add_comm 60] using Nat.le_of_not_lt hge_rem
      exact cg_occ_bkt_wp Γ hWork hgl0 hgl67 hge hle hht_o hrem hinq_w h3_16 hsta hlma hgates hma
        fun d e' co' hwl' mb hst => hJ4 (d, e', co', hwl', ()) mb hst
    · intro _ hJ2
      have hm4_eq : (ht_max * 4#64).toNat = 4 * ht_max.toNat := by
        rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hv_le) (by decide)),
          Nat.mul_comm]
      refine head_wp_mul rfl rfl <| cw_jnz_ule rfl rfl
        (fun h4 => cw_jnz_ult rfl rfl (fun hlt => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ2 () ma ⟨rfl, hv_top, hv_ge, hv_le⟩)))
        (fun _ => head_wp_jump rfl rfl (hJ2 () ma ⟨rfl, hv_top, hv_ge, hv_le⟩))
      have hstep := cg_ht_step hp6 hp23 hvp hv_ge hv_le hsc_64 hgl_le_sc hlt
        (hfree_n ▸ hm4_eq ▸ h4)
      exact cw_shl1 <| head_wp_jump rfl rfl (hJ1 _ _ hstep.1 ⟨rfl, hstep.2⟩)
  · subst hhw
    exact head_wp_jump rfl rfl (hJ_out d0 early20 0#64 false ha vsa ma hsta hlma rfl huns_e hma)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
