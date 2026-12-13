/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Congruence Top-Level Worklist Setup Proof (`Proofs.Congruence.CongTopWorklist`)

FrameCalc V2 WP proof for `cg_worklist_setup_expr`, covering the hash-table / occurrence-bucket /
control-header allocation and `kissat_congruence_worklist_extract` invocation inside
`kissat_congruence`. Zero `FullMem`, zero `public section`, zero `Proof.*`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

private theorem cg_inq_words_toNat (cv : BitVec 64) (hcv : cv.toNat < 2 * dimacsBound) :
    let w0 := (cv + 31#64) >>> BitVec.signExtend 64 5#32
    w0.toNat = (cv.toNat + 31) / 32 ∧
      (w0 = 0#64 → (1#64 : BitVec 64).toNat = congInqWords cv.toNat) ∧
      (w0 ≠ 0#64 → w0.toNat = congInqWords cv.toNat) := by
  unfold dimacsBound at hcv
  have hadd : (cv + 31#64).toNat = cv.toNat + 31 := by bv_alg
  have hse : BitVec.signExtend 64 5#32 = 5#64 := by decide
  have hw0 : ((cv + 31#64) >>> BitVec.signExtend 64 5#32).toNat = (cv.toNat + 31) / 32 := by
    rw [hse, show (cv + 31#64) >>> 5#64 = (cv + 31#64) >>> (5#64 : BitVec 64).toNat from rfl,
      BitVec.toNat_ushiftRight, show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.shiftRight_eq_div_pow, hadd]
  refine ⟨hw0, fun hz => ?_, fun hnz => ?_⟩
  · have h0 : (cv.toNat + 31) / 32 = 0 := by rw [← hw0, hz]; rfl
    unfold congInqWords; rw [h0]; decide
  · have hpos : 0 < (cv.toNat + 31) / 32 := by
      rcases Nat.eq_zero_or_pos ((cv.toNat + 31) / 32) with h0 | hp
      · exfalso; apply hnz; apply BitVec.eq_of_toNat_eq; rw [hw0, h0]; rfl
      · exact hp
    unfold congInqWords; rw [hw0]; omega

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

private theorem cg_ctrl_off_arith {sc hm b w g co : Nat} (hsc : sc < 2 ^ 31)
    (h3 : 3 * b + w + 12 ≤ sc - hm - g) (hco : co = sc - hm - 3 * b - w - 12) :
    g ≤ co ∧ co + 10 ≤ sc ∧
      ∀ (d : BitVec 64), d.toNat ≤ 9 → ∀ (x : BitVec 64), x.toNat = co →
        (x + d).toNat = co + d.toNat := by
  refine ⟨by omega, by omega, fun d hd x hx => ?_⟩
  rw [BitVec.toNat_add, hx, Nat.mod_eq_of_lt (by omega)]

private theorem cg_step_wkl_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_r : FullHdr} {vs0 vs_r : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_pre : Mem 64}
    {hp tick_lim g_len k ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz : BitVec 64}
    {J_out : Cont [i64, .bool, i64, .bool]}
    (hst_r : CongCoreState F0 F_cur congAllArrs h0 h_r vs0 vs_r)
    (hlma : CongLitMarksClear h_r.max_vars.toNat vs_r.lit_mark)
    (hgl0 : 0 < g_len.toNat) (hgl_ctrl : g_len.toNat ≤ ctrl_off.toNat)
    (hgates_r : CongGateSeqOk congAndArityMax F_cur h_r.cur_vars.toNat vs_r.scratch_buf
      g_len.toNat 0)
    (hlay_r : CongCtrlLayout h_r vs_r.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt.toNat
      bkt_off.toNat tail_off.toNat inq_off.toNat q_off.toNat ht_off.toNat ht_sz.toNat)
    (hht_r : CongHtInv congAndArityMax F_cur h_r.cur_vars.toNat vs_r.scratch_buf vs_r.scratch_buf
      g_len.toNat ht_off.toNat ht_sz.toNat)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (co' : Val i64) (hwl' : Bool)
      (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CgWlState F_cur g_len co' hwl' hb vsb →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', co', hwl', ()) mb)
    (hm_pre : (Eq (h_r.At hp) ⋆ ArrSet h_r congAllArrs vs_r ⋆ R) m_pre) :
    wp Γ Q X (.group (sig := [[.bool]])
      (fun _Js9 => .cons (fun q =>
        .jump J_out (.var k, (.var q.1, (.var ctrl_off, (.var true, ()))))) .nil) fun Js9 =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "kissat_congruence_worklist_extract"
        (.var hp, (.var g_len, (.var ctrl_off, (.var tick_lim, ())))) fun wr =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var wr.1, (.imm 20, ()))⟩ fun wc =>
      .jnz (.var wc.1) (.jump Js9.1 (.imm true, ())) (.jump Js9.1 (.var false, ())))
      m_pre := by
  have hm_wkl : (Eq (h_r.At hp) ⋆ ArrSet h_r congEvalGateArrs vs_r ⋆
      (ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r ⋆ R)) m_pre := by
    rw [cg_carve_worklist] at hm_pre; framecalc using hm_pre
  refine wp_join_group (ts := [.bool])
    (fun (e', ()) mb => ∃ hb vsb, CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
      CgWlState F_cur g_len ctrl_off true hb vsb ∧
      (e' = true → F0.Unsat) ∧
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb)
    (fun _ (e', ()) mb ⟨hb, vsb, hstb, hlmb, hwlb, hunsb, hmb⟩ => by
      sym => fsteps_nogrp
             ftactic => exact hJ_out k e' ctrl_off true hb vsb mb hstb hlmb hwlb hunsb hmb)
    fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hWork
            refine ⟨F0, F_cur, h_r, vs_r, occ_bkt.toNat, bkt_off.toNat, tail_off.toNat,
              inq_off.toNat, q_off.toNat, ht_off.toNat, ht_sz.toNat,
              ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r ⋆ R,
              (fun _ ha => hst_r.arr_lens _ (congEvalGateArrs_sub_all ha)), hst_r.core,
              hlma, hst_r.repr_inv, hgl0, hgl_ctrl, hgates_r, hlay_r, hht_r,
              by simpa only [FullHdr.At] using hm_wkl,
              fun r hw vs_w ht_sz' mw hcfgw hlenw hcorew hlmw hcvw hflw halw htmpw hmcw
                hextw hdelw hdw hrefsw hreprw hseqw hlayw hhtw hoccw hrw hunsw hguw
                hmw => ?_⟩
            let vs_m := cgOverlay congEvalGateArrs vs_w vs_r
            have hst_m := cg_coreState_of_sub_cong hst_r
              ⟨hcfgw, hcvw, hflw, halw, htmpw, hmcw, hextw, hdelw, hdw⟩
              hlenw hcorew hrefsw hreprw (fun _ => hguw) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)
            have hlm_m : CongLitMarksClear hw.max_vars.toNat vs_m.lit_mark := by
              change CongLitMarksClear hw.max_vars.toNat (vs_m.get .lit_mark)
              rw [cgOverlay_mem (a := .lit_mark) (by decide)]; exact hlmw
            have hscr_m : vs_m.scratch_buf = vs_w.scratch_buf :=
              cgOverlay_mem (sub := congEvalGateArrs) (a := .scratch_buf) (by decide)
            have hwl_m : CgWlState F_cur g_len ctrl_off true hw vs_m := by
              dsimp only [CgWlState]
              refine ⟨hgl0, hgl_ctrl, occ_bkt.toNat, bkt_off.toNat,
                tail_off.toNat, inq_off.toNat, q_off.toNat, ht_off.toNat, ht_sz', ?_, ?_,
                ?_, ?_⟩
              · rw [hscr_m]; exact hseqw
              · rw [hscr_m]; exact hlayw
              · rw [hscr_m]; exact hhtw
              · rw [hscr_m]; exact hoccw
            have hm_all : (Eq (hw.At hp) ⋆ ArrSet hw congAllArrs vs_m ⋆ R) mw := by
              rw [cgOverlay_arrSet congEvalGateArrs_sub_all congAllArrs_nodup (by decide)]
              have hre : ArrSet hw (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r =
                  ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r :=
                (ArrSet.congr_hdr hcfgw).symm
              rw [hre]; framecalc
            by_cases hr20 : r = 20#64
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨hw, vs_m, hst_m, hlm_m, hwl_m, fun _ => hunsw hr20,
                  hm_all⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨hw, vs_m, hst_m, hlm_m, hwl_m,
                    (fun h => absurd h (by decide)), hm_all⟩

private theorem cg_worklist_ctrl_exit_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m7 : Mem 64}
    {hp tick_lim g_len te_init ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off
      ht_sz k : BitVec 64}
    {scr7 : List (BitVec 32)} {p : Nat} {J_out : Cont [i64, .bool, i64, .bool]}
    (hsc31 : ha.scratch_cap.toNat < 2 ^ 31)
    (hlen7 : scr7.length = ha.scratch_cap.toNat)
    (hpref7 : ∀ idx, idx < g_len.toNat → scr7[idx]? = vsa.scratch_buf[idx]?)
    (hclr7 : ∀ t, t < k.toNat → scr7[ht_off.toNat + t]? = some 4294967295#32)
    (hk_lt : ¬ k.toNat < ht_sz.toNat)
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hvp : occ_bkt.toNat = 2 ^ p)
    (hmax_o : occ_bkt.toNat ≤ congOccBktMax)
    (h3_o : 3 * occ_bkt.toNat + congInqWords ha.cur_vars.toNat + 12 ≤
      ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hpos : 0 < ht_sz.toNat) (hle_sz : ht_sz.toNat ≤ ht_max.toNat)
    (hmax_sz : ht_sz.toNat ≤ 8388608)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hbkt_o : bkt_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat)
    (htail_o : tail_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat)
    (hinq_o : inq_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat)
    (hq_o : q_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat)
    (hctrl_o : ctrl_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat - 12)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hm7 : (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf scr7 ⋆
      ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa ⋆ R) m7)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (co' : Val i64) (hwl' : Bool)
      (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CgWlState F_cur g_len co' hwl' hb vsb →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', co', hwl', ()) mb) :
    wp Γ Q X (cg_worklist_ctrl_exit_expr J_out hp tick_lim g_len ha.scratch_buf te_init false true
      ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz k) m7 := by
  obtain ⟨hgl_ctrl, hco_sc, hco_add⟩ := cg_ctrl_off_arith hsc31 h3_o hctrl_o
  have hco_len : ctrl_off.toNat + 10 ≤ scr7.length := hlen7.symm ▸ hco_sc
  have hco1 : (ctrl_off + 1#64).toNat = ctrl_off.toNat + 1 := hco_add 1#64 (by decide) ctrl_off rfl
  have hco2 : (ctrl_off + 2#64).toNat = ctrl_off.toNat + 2 := hco_add 2#64 (by decide) ctrl_off rfl
  have hco3 : (ctrl_off + 3#64).toNat = ctrl_off.toNat + 3 := hco_add 3#64 (by decide) ctrl_off rfl
  have hco4 : (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4 := hco_add 4#64 (by decide) ctrl_off rfl
  have hco5 : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5 := hco_add 5#64 (by decide) ctrl_off rfl
  have hco6 : (ctrl_off + 6#64).toNat = ctrl_off.toNat + 6 := hco_add 6#64 (by decide) ctrl_off rfl
  have hco7 : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 := hco_add 7#64 (by decide) ctrl_off rfl
  have hco8 : (ctrl_off + 8#64).toNat = ctrl_off.toNat + 8 := hco_add 8#64 (by decide) ctrl_off rfl
  have hco9 : (ctrl_off + 9#64).toNat = ctrl_off.toNat + 9 := hco_add 9#64 (by decide) ctrl_off rfl
  unfold cg_worklist_ctrl_exit_expr
  sym =>
    fsteps_nogrp
    ftactic =>
      have hbd := cg_ctrl_bundle (maxA := congAndArityMax) (F_cur := F_cur)
        (cv := ha.cur_vars.toNat) (te_init := te_init) hlen7 hsc31 hpref7 hclr7 hk_lt hgl0
        (Nat.le_refl g_len.toNat) hgl67 hp4 hp22 hvp hmax_o h3_o hpos hle_sz hmax_sz
        hht_o hbkt_o htail_o hinq_o hq_o hctrl_o
      let scr_c :=
        (((((((((scr7.set ctrl_off.toNat (BitVec.setWidth 32 occ_bkt)).set
          (ctrl_off.toNat + 1) (BitVec.setWidth 32 bkt_off)).set
          (ctrl_off.toNat + 2) (BitVec.setWidth 32 inq_off)).set
          (ctrl_off.toNat + 3) (BitVec.setWidth 32 q_off)).set
          (ctrl_off.toNat + 4) 0#32).set (ctrl_off.toNat + 5) 0#32).set
          (ctrl_off.toNat + 6) (BitVec.setWidth 32 ht_off)).set
          (ctrl_off.toNat + 7) (BitVec.setWidth 32 ht_sz)).set
          (ctrl_off.toNat + 8) (BitVec.setWidth 32 te_init)).set
          (ctrl_off.toNat + 9) (BitVec.setWidth 32 tail_off)
      let vs_r := vsa.set .scratch_buf scr_c
      let h_r := ha.set_res_sz 0#64
      have hst_r0 := cg_coreState_with_ant_res hsta ha.ant_sz 0#64
      have hhdr_r : h_r = (ha.set_ant_sz ha.ant_sz).set_res_sz 0#64 := rfl
      rw [← hhdr_r] at hst_r0
      have hst_r := cg_coreState_set_arr hst_r0 (a := .scratch_buf) (by decide)
        (show vs_r.scratch_buf.length = expectedArrLen h_r .scratch_buf from hbd.1)
      have h_eq_arr : ArrSet h_r congAllArrs vs_r =
          (array (t := i32) ha.scratch_buf vs_r.scratch_buf ⋆
            ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa) := by
        rw [cg_carve_scr]
        have h1 : array (t := i32) h_r.scratch_buf vs_r.scratch_buf =
            array (t := i32) ha.scratch_buf vs_r.scratch_buf := rfl
        have h2 : ArrSet h_r (congAllArrs.filter (· ∉ [.scratch_buf])) vs_r =
            ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa := by
          rw [ArrSet.congr_hdr (rfl : h_r.CfgEq ha)]
          exact ArrSet.congr_vals fun b hb => ArrVals.get_set_ne _ (fun e => by
            subst e; simp at hb) _
        rw [h1, h2]
      have hgates_r : CongGateSeqOk congAndArityMax F_cur h_r.cur_vars.toNat
          vs_r.scratch_buf g_len.toNat 0 :=
        congGateSeqOk_frame_slice (fun idx _ hi => hbd.2.2.1 idx hi) hgates
      have hht_r : CongHtInv congAndArityMax F_cur h_r.cur_vars.toNat
          vs_r.scratch_buf vs_r.scratch_buf g_len.toNat ht_off.toNat ht_sz.toNat := by
        intro t ht
        rcases hbd.2.2.2 t ht with h1 | h2 | ⟨hg, hin⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr
            ⟨congGateAt_frame hbd.2.2.1 hg, congGateInSeq_frame hbd.2.2.1 hin⟩)
      have hlay_r : CongCtrlLayout h_r vs_r.scratch_buf g_len.toNat ctrl_off.toNat
          occ_bkt.toNat bkt_off.toNat tail_off.toNat inq_off.toNat q_off.toNat
          ht_off.toNat ht_sz.toNat := hbd.2.1
      apply cg_step_wkl_wp (h_r := h_r) (vs_r := vs_r) (k := k) Γ hWork hst_r hlma hgl0 hgl_ctrl
        hgates_r hlay_r hht_r hJ_out
      rw [h_eq_arr]
      dsimp only [h_r, vs_r, scr_c, ArrVals.set]
      rw [← hco1, ← hco2, ← hco3, ← hco4, ← hco5, ← hco6, ← hco7, ← hco8, ← hco9]
      framecalc

private theorem cg_worklist_ctrl_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len te_init ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off
      ht_sz : BitVec 64}
    {p : Nat} {J_out : Cont [i64, .bool, i64, .bool]}
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hvp : occ_bkt.toNat = 2 ^ p)
    (hmax_o : occ_bkt.toNat ≤ congOccBktMax)
    (h3_o : 3 * occ_bkt.toNat + congInqWords ha.cur_vars.toNat + 12 ≤
      ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hpos : 0 < ht_sz.toNat) (hle_sz : ht_sz.toNat ≤ ht_max.toNat)
    (hmax_sz : ht_sz.toNat ≤ 8388608)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hbkt_o : bkt_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat)
    (htail_o : tail_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat)
    (hinq_o : inq_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat)
    (hq_o : q_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat)
    (hctrl_o : ctrl_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat - 12)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (co' : Val i64) (hwl' : Bool)
      (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CgWlState F_cur g_len co' hwl' hb vsb →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', co', hwl', ()) mb) :
    wp Γ Q X (cg_worklist_ctrl_expr J_out hp tick_lim g_len ha.scratch_buf te_init false true
      ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off ht_sz) ma := by
  have hsc_lt := hsta.core.caps.scratch_cap_lt
  have hsc31 : ha.scratch_cap.toNat < 2 ^ 31 := by unfold dimacsBound at hsc_lt; omega
  have har_d0 := hsta.arr_lens .scratch_buf (by decide)
  have hm_scr : (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf vsa.scratch_buf ⋆
      ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa ⋆ R) ma := by
    rw [cg_carve_scr] at hma; framecalc
  unfold cg_worklist_ctrl_expr
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) m7 => ∃ scr7 : List (BitVec 32),
      k.toNat ≤ ht_sz.toNat ∧ scr7.length = ha.scratch_cap.toNat ∧
      (∀ idx, idx < g_len.toNat → scr7[idx]? = vsa.scratch_buf[idx]?) ∧
      (∀ t, t < k.toNat → scr7[ht_off.toNat + t]? = some 4294967295#32) ∧
      (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf scr7 ⋆
        ArrSet ha (congAllArrs.filter (· ∉ [.scratch_buf])) vsa ⋆ R) m7)
    (fun (k, ()) _ => ht_sz.toNat - k.toNat)
    (fun J8 _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vsa.scratch_buf, Nat.zero_le _, har_d0, fun _ _ => rfl,
            fun _ ht => by simp at ht, hm_scr⟩)
    fun J8 (k, ()) m7 ⟨scr7, hk_le, hlen7, hpref7, hclr7, hm7⟩ _ih8 => by
      by_cases hk_lt : k.toNat < ht_sz.toNat
      · have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_alg
        have hidx_lt : ht_off.toNat + k.toNat < scr7.length := by rw [hlen7, hht_o]; omega
        sym =>
          fsteps_nogrp
          · ftactic => rw [hk1]; omega
          · ftactic =>
              refine ⟨scr7.set (ht_off.toNat + k.toNat) 4294967295#32, by rw [hk1]; omega,
                by rw [List.length_set, hlen7],
                fun idx hidx => by
                  rw [List.getElem?_set_ne (by rw [hht_o]; omega)]; exact hpref7 idx hidx,
                fun t ht => by
                  rw [hk1] at ht
                  by_cases ht_k : t = k.toNat
                  · subst ht_k; rw [List.getElem?_set_self hidx_lt]
                  · rw [List.getElem?_set_ne (by omega)]; exact hclr7 t (by omega),
                ?_⟩
              framecalc
      · sym =>
          fsteps_nogrp
          ftactic =>
            exact cg_worklist_ctrl_exit_wp Γ hWork hsc31 hlen7 hpref7 hclr7 hk_lt hgl0 hgl67 hp4
              hp22 hvp hmax_o h3_o hpos hle_sz hmax_sz hht_o hbkt_o htail_o hinq_o hq_o hctrl_o
              hsta hlma hgates hm7 hJ_out

private theorem cg_ht_sz_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len te_init ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off
      ctrl_off : BitVec 64}
    {p : Nat} {J_out : Cont [i64, .bool, i64, .bool]}
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hge : 64 ≤ ht_max.toNat) (hle : ht_max.toNat ≤ 8388608)
    (hp4 : 4 ≤ p) (hp22 : p ≤ 22) (hvp : occ_bkt.toNat = 2 ^ p)
    (hmax_o : occ_bkt.toNat ≤ congOccBktMax)
    (h3_o : 3 * occ_bkt.toNat + congInqWords ha.cur_vars.toNat + 12 ≤
      ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hbkt_o : bkt_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat)
    (htail_o : tail_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat)
    (hinq_o : inq_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat)
    (hq_o : q_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat)
    (hctrl_o : ctrl_off.toNat =
      ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - congInqWords ha.cur_vars.toNat - 12)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (co' : Val i64) (hwl' : Bool)
      (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CgWlState F_cur g_len co' hwl' hb vsb →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', co', hwl', ()) mb) :
    wp Γ Q X (cg_ht_sz_expr J_out hp tick_lim g_len ha.scratch_buf te_init false true
      ht_max ht_off occ_bkt bkt_off tail_off inq_off q_off ctrl_off) ma := by
  unfold cg_ht_sz_expr
  refine wp_loop_inv (ts := [i64])
    (fun (ht_sz, ()) m5 => m5 = ma ∧ 0 < ht_sz.toNat ∧ ht_sz.toNat ≤ ht_max.toNat ∧
      ht_sz.toNat ≤ 8388608)
    (fun (ht_sz, ()) _ => ht_max.toNat - ht_sz.toNat)
    (fun J6 _ => by
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, by decide, hge, by decide⟩)
    fun J6 (ht_sz, ()) m5 ⟨hm5, hpos, hle_sz, hmax_sz⟩ _ih6 => by
      refine wp_join_group (ts := []) (fun _ m6 => m6 = ma)
        (fun _ _ m6 hm6 => by
          subst m6
          sym =>
            fsteps_nogrp
            ftactic =>
              exact cg_worklist_ctrl_wp Γ hWork hgl0 hgl67 hp4 hp22 hvp hmax_o h3_o
                hpos hle_sz hmax_sz hht_o hbkt_o htail_o hinq_o hq_o hctrl_o hsta hlma hgates
                hma hJ_out)
        fun J7 _ => by
          by_cases hlt_g : ht_sz.toNat < g_len.toNat
          · by_cases hsh_le : (ht_sz <<< 1#64).toNat ≤ ht_max.toNat
            · have hsh_se : (ht_sz <<< BitVec.signExtend 64 1#32).toNat ≤ ht_max.toNat := by
                rw [cg_bv64_sext_one]; exact hsh_le
              have hsh_n : (ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat := by
                rw [Lib.KissatBvKit.bv64_shl_nat1_eq]; exact hsh_le
              have hs := cg_ht_sz_step hpos hlt_g hle_sz hle hsh_se
              sym =>
                fsteps_nogrp
                · ftactic => rw [Lib.KissatBvKit.bv64_shl_nat1_eq]; exact hs.1
                · ftactic =>
                    simp only [Lib.KissatBvKit.bv64_shl_nat1_eq]; exact ⟨hm5, hs.2.1, hs.2.2.1,
                      hs.2.2.2⟩
            · have hsh_n : ¬(ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat := by
                rw [Lib.KissatBvKit.bv64_shl_nat1_eq]; exact hsh_le
              sym => fsteps_nogrp; ftactic => exact hm5
          · sym => fsteps_nogrp; ftactic => exact hm5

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
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (co' : Val i64) (hwl' : Bool)
      (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CgWlState F_cur g_len co' hwl' hb vsb →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', co', hwl', ()) mb) :
    wp Γ Q X (cg_occ_bkt_expr J_out hp tick_lim g_len ha.scratch_buf nlits te_init false true
      ht_max ht_off rem_occ inq_words) ma := by
  have hsc_64 : ha.scratch_cap.toNat < 2 ^ 64 := ha.scratch_cap.isLt
  unfold cg_occ_bkt_expr
  refine wp_loop_inv (ts := [i64])
    (fun (occ_bkt, ()) m3 => m3 = ma ∧ (∃ p : Nat, 4 ≤ p ∧ p ≤ 22 ∧ occ_bkt.toNat = 2 ^ p) ∧
      16 ≤ occ_bkt.toNat ∧ occ_bkt.toNat ≤ congOccBktMax ∧
      3 * occ_bkt.toNat + congInqWords ha.cur_vars.toNat + 12 ≤
        ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (fun (occ_bkt, ()) _ => 4194304 - occ_bkt.toNat)
    (fun J4 _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, ⟨4, Nat.le_refl _, by omega, rfl⟩, by decide, by decide, h3_16⟩)
    fun J4 (occ_bkt, ()) m3 ⟨hm3, ⟨p, hp4, hp22, hvp⟩, hge_o, hmax_o, h3_o⟩ _ih4 => by
      refine wp_join_group (ts := []) (fun _ m4 => m4 = ma)
        (fun _ _ m4 hm4 => by
          have hbkt : (ht_off - occ_bkt).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat := by
            rw [cg_bv64_sub_toNat (by rw [hht_o]; omega), hht_o]
          have htail : (ht_off - occ_bkt - occ_bkt).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat := by
            rw [cg_bv64_sub_toNat (by rw [hbkt]; omega), hbkt]; omega
          have hinq : (ht_off - occ_bkt - occ_bkt - inq_words).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat -
                congInqWords ha.cur_vars.toNat := by
            rw [cg_bv64_sub_toNat (by rw [htail, hinq_w]; omega), htail, hinq_w]
          have hq : (ht_off - occ_bkt - occ_bkt - inq_words - occ_bkt).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat -
                congInqWords ha.cur_vars.toNat := by
            rw [cg_bv64_sub_toNat (by rw [hinq]; omega), hinq]; omega
          have hctrl : (ht_off - occ_bkt - occ_bkt - inq_words - occ_bkt - 12#64).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat -
                congInqWords ha.cur_vars.toNat - 12 := by
            rw [cg_bv64_sub_toNat (by rw [hq, show (12#64 : BitVec 64).toNat = 12 from rfl]; omega),
              hq]; rfl
          subst m4
          sym =>
            fsteps_nogrp
            ftactic =>
              exact cg_ht_sz_wp Γ hWork hgl0 hgl67 hge hle hp4 hp22 hvp hmax_o h3_o hht_o hbkt
                htail hinq hq hctrl hsta hlma hgates hma hJ_out)
        fun J5 hJ5 => by
          have hsext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
          have hsh1_eq : (occ_bkt <<< BitVec.signExtend 64 1#32) = occ_bkt <<< 1#64 := by
            rw [cg_bv64_sext_one]
          dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, lift2, liftCmp, CmpOp.evalBits]
          simp only [i64, hsext1]
          have hsh_n : occ_bkt <<< ((1#64 : BitVec 64).toNat % 64) = occ_bkt <<< 1#64 := rfl
          rw [hsh_n]
          refine ⟨fun hc1 => ⟨fun hc2 => ⟨fun hc3 => ⟨fun hc4 => ?_,
            fun _ => hJ5 () m3 hm3⟩, fun _ => hJ5 () m3 hm3⟩,
            fun _ => hJ5 () m3 hm3⟩, fun _ => hJ5 () m3 hm3⟩
          have hsh1 : (occ_bkt <<< 1#64).toNat ≤ 4194304 := by
            simpa [BitVec.ule] using hc1
          have hsh3_bv : (((occ_bkt <<< 1#64) * 19#64 + inq_words) + 12#64).toNat ≤
              rem_occ.toNat := by simpa [BitVec.ule] using hc3
          have hsh_mul19 : (((occ_bkt <<< 1#64) * 19#64 + inq_words) + 12#64).toNat =
              (occ_bkt <<< 1#64).toNat * 19 + congInqWords ha.cur_vars.toNat + 12 := by
            have hmx := hsta.core.bounds.max_vars_lt
            have hcv_le := hsta.core.bounds.cur_vars_le
            unfold dimacsBound at hmx
            have hinq_lt : inq_words.toNat < 2 ^ 30 := by
              rw [hinq_w]; unfold congInqWords; omega
            have h19 : ((occ_bkt <<< 1#64) * 19#64).toNat = (occ_bkt <<< 1#64).toNat * 19 := by
              rw [BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have ha1 : ((occ_bkt <<< 1#64) * 19#64 + inq_words).toNat =
                (occ_bkt <<< 1#64).toNat * 19 + inq_words.toNat := by
              rw [BitVec.toNat_add, h19, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_add, ha1, show (12#64 : BitVec 64).toNat = 12 from rfl,
              Nat.mod_eq_of_lt (by omega), hinq_w]
          have hsh3 : (occ_bkt <<< 1#64).toNat * 19 + congInqWords ha.cur_vars.toNat + 12 ≤
              rem_occ.toNat := by rw [← hsh_mul19]; exact hsh3_bv
          have hstep := cg_occ_step hp4 hp22 hvp hge_o hmax_o hsc_64 h3_o
            (by rw [hsh1_eq]; exact hsh1) (by rw [hsh1_eq, ← hrem]; exact hsh3)
          exact _ih4 (occ_bkt <<< 1#64, ()) m3 hstep.1 ⟨hm3, hstep.2⟩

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
  by_cases hhw : has_wl = true
  · subst hhw
    obtain ⟨he_f, hgl0, hgl_c⟩ := hhwl rfl
    subst he_f
    have hgl_le_38 : g_len.toNat ≤ 3 * ha.scratch_cap.toNat / 8 := by omega
    have hgl_le_sc : g_len.toNat ≤ ha.scratch_cap.toNat := by omega
    have hgl67 : g_len.toNat ≤ 67108863 := by omega
    have hfree_n : (ha.scratch_cap - g_len).toNat = ha.scratch_cap.toNat - g_len.toNat :=
      cg_bv64_sub_toNat hgl_le_sc
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (ht_max, ()) m1 => m1 = ma ∧ (∃ p547 : Nat, 6 ≤ p547 ∧ p547 ≤ 23 ∧
            ht_max.toNat = 2 ^ p547) ∧ 64 ≤ ht_max.toNat ∧ ht_max.toNat ≤ 8388608 ∧
            (ht_max.toNat = 64 ∨ 2 * ht_max.toNat ≤ ha.scratch_cap.toNat - g_len.toNat))
          (fun (ht_max, ()) _ => 8388608 - ht_max.toNat)
          (fun J1 _ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨rfl, ⟨6, Nat.le_refl _, by omega, rfl⟩, by decide, by decide,
                  Or.inl rfl⟩)
          fun J1 (ht_max, ()) m1 ⟨hm1, ⟨p547, hp6, hp23, hvp⟩, hv_ge, hv_le, hv_top⟩ _ih1 => by
            have h56 := cg_ht_bkt_bound hscr_ge hgl_le_38 hv_ge hv_top
            refine wp_join_group (ts := [])
              (fun _ m2 => m2 = ma ∧ (ht_max.toNat = 64 ∨
                  2 * ht_max.toNat ≤ ha.scratch_cap.toNat - g_len.toNat) ∧
                64 ≤ ht_max.toNat ∧ ht_max.toNat ≤ 8388608)
              (fun _ _ m2 ⟨hm2, _htop, hge, hle⟩ => by
                have hht_o : (ha.scratch_cap - ht_max).toNat =
                    ha.scratch_cap.toNat - ht_max.toNat :=
                  cg_bv64_sub_toNat (by omega)
                have hrem : (ha.scratch_cap - ht_max - g_len).toNat =
                    ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat := by
                  rw [cg_bv64_sub_toNat (by rw [hht_o]; omega), hht_o]
                subst m2
                obtain ⟨_, hiw0, hiwnz⟩ := cg_inq_words_toNat ha.cur_vars hcv_lt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i64])
                      (fun (inq_w, ()) m3 => m3 = ma ∧ inq_w.toNat = congInqWords ha.cur_vars.toNat)
                      (fun _ ⟨inq_w, ⟨⟩⟩ m3 ⟨hm3, hinq_w⟩ => by
                        subst hm3
                        rw [Blocks.get_here]; dsimp only
                        refine wp_join_group (ts := [i64, .bool, i64, .bool])
                          (fun (d, e', co', hwl', ()) mb => ∃ hb vsb,
                            CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
                            CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
                            CgWlState F_cur g_len co' hwl' hb vsb ∧
                            (e' = true → F0.Unsat) ∧
                            (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb)
                          (fun _ (d, e', co', hwl', ()) mb h => by
                            rcases h with ⟨hb, vsb, hstb, hlmb, hwlb, hunsb, hmb⟩
                            exact hJ_out d e' co' hwl' hb vsb mb hstb hlmb hwlb hunsb hmb)
                          fun J4 hJ4 => by
                            have hinq60 : (inq_w + 60#64).toNat =
                                congInqWords ha.cur_vars.toNat + 60 := by
                              have hmx := hsta.core.bounds.max_vars_lt
                              have hcv_le := hsta.core.bounds.cur_vars_le
                              unfold dimacsBound at hmx
                              have : congInqWords ha.cur_vars.toNat < 2 ^ 30 := by
                                unfold congInqWords; omega
                              bv_alg
                            by_cases hlt_rem :
                                (ha.scratch_cap - ht_max - g_len).toNat <
                                  congInqWords ha.cur_vars.toNat + 60
                            · sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨ha, vsa, hsta, hlma, rfl, huns_e, hma⟩
                            · have h3_16 : 3 * 16 + congInqWords ha.cur_vars.toNat + 12 ≤
                                  ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat := by
                                rw [hrem] at hlt_rem; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact cg_occ_bkt_wp Γ hWork hgl0 hgl67 hge hle hht_o hrem
                                    hinq_w h3_16 hsta hlma hgates hma
                                    fun d e' co' hwl' hb vsb mb hstb hlmb hwlb hunsb hmb =>
                                      hJ4 (d, e', co', hwl', ()) mb
                                        ⟨hb, vsb, hstb, hlmb, hwlb, hunsb, hmb⟩)
                      fun J3 _ => by
                        subst hcv_eq
                        by_cases hz : (ha.cur_vars + 31#64) >>> BitVec.signExtend 64 5#32 = 0#64
                        · sym => fsteps_nogrp; ftactic => exact ⟨rfl, hiw0 hz⟩
                        · sym => fsteps_nogrp; ftactic => exact ⟨rfl, hiwnz hz⟩)
              fun J2 _ => by
                have hm4_eq : (ht_max * 4#64).toNat = 4 * ht_max.toNat := by bv_alg
                by_cases h4 : 4 * ht_max.toNat ≤ (ha.scratch_cap - g_len).toNat
                · have h4' : 4 * ht_max.toNat ≤ ha.scratch_cap.toNat - g_len.toNat := by
                    rw [← hfree_n]; exact h4
                  by_cases hlt : ht_max.toNat < 8388608
                  · have hstep := cg_ht_step hp6 hp23 hvp hv_ge hv_le hsc_64 hgl_le_sc hlt h4'
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [Lib.KissatBvKit.bv64_shl_nat1_eq]; exact hstep.1
                      · ftactic => simp only [Lib.KissatBvKit.bv64_shl_nat1_eq]; exact ⟨hm1,
                        hstep.2⟩
                  · sym => fsteps_nogrp; ftactic => exact ⟨hm1, hv_top, hv_ge, hv_le⟩
                · sym => fsteps_nogrp; ftactic => exact ⟨hm1, hv_top, hv_ge, hv_le⟩
  · have hhw_f : has_wl = false := Bool.eq_false_iff.mpr hhw
    subst hhw_f
    sym =>
      fsteps_nogrp
      ftactic => exact hJ_out d0 early20 0#64 false ha vsa ma hsta hlma rfl huns_e hma

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
