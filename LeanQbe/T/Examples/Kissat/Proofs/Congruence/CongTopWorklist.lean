/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CongTopHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Top-Level Worklist Setup Proof (`Proofs.Congruence.CongTopWorklist`)

FrameCalc V2 WP proof for `cg_worklist_setup_expr`, covering the hash-table / occurrence-bucket /
control-header allocation and `kissat_congruence_worklist` invocation inside `kissat_congruence`.
Zero `FullMem`, zero `public section`, zero `Proof.*`.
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
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

private theorem cg_bv64_shl_nat1 (x : BitVec 64) : (x <<< (1 : Nat)) = x <<< 1#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]

@[expose] public def cg_worklist_ctrl_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool]) (h tick_lim g_len pScr : V i64) (early20 : V .bool)
    (ht_off occ_bkt bkt_off inq_off q_off ctrl_off ht_sz : V i64) : Expr V L [i64] :=
  let st32 (off val : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var off, (.imm 4, ()))⟩ fun m =>
    .let_ ⟨.add i64, (.var pScr, (.var m.1, ()))⟩ fun a =>
    .let_ ⟨.trunc 64 32, (.var val, ())⟩ fun v =>
    .store (t := i32) (.var v.1) (.var a.1) k
  let st32_0 (off : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var off, (.imm 4, ()))⟩ fun m =>
    .let_ ⟨.add i64, (.var pScr, (.var m.1, ()))⟩ fun a =>
    .store (t := i32) (.imm 0) (.var a.1) k
  .group (sig := [[i64]]) (fun Js7 => .cons (fun p48 =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var p48.1, (.var ht_sz, ()))⟩ fun hc =>
     .jnz (.var hc.1)
       (.let_ ⟨.add i64, (.var ht_off, (.var p48.1, ()))⟩ fun ha0 =>
        .let_ ⟨.mul i64, (.var ha0.1, (.imm 4, ()))⟩ fun ha1 =>
        .let_ ⟨.add i64, (.var pScr, (.var ha1.1, ()))⟩ fun ha2 =>
        .store (t := i32) (.imm 4294967295) (.var ha2.1)
          (.let_ ⟨.add i64, (.var p48.1, (.imm 1, ()))⟩ fun hi1 =>
           .jump Js7.1 (.var hi1.1, ())))
       (.let_ ⟨.add i64, (.var h, (.imm 1144, ()))⟩ fun r1 =>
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
                                 (.group (sig := [[.bool]]) (fun _Js8 =>
                                    .cons (fun q => .jump J_out (.var p48.1, (.var q.1, ()))) .nil)
                                  fun Js8 =>
                                  .call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "kissat_congruence_worklist"
                                    (.var h, (.var g_len, (.var ctrl_off, (.var tick_lim, ()))))
                                    fun wr =>
                                  .let_ ⟨.cmp .eq i64 .bool rfl, (.var wr.1, (.imm 20, ()))⟩
                                    fun wc =>
                                  .jnz (.var wc.1) (.jump Js8.1 (.imm true, ()))
                                    (.jump Js8.1 (.var early20, ()))))))))))))) .nil)
    fun Js7 => .jump Js7.1 (.imm 0, ())

@[expose] public def cg_ht_sz_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool]) (h tick_lim g_len pScr : V i64) (early20 : V .bool)
    (ht_max ht_off occ_bkt bkt_off inq_off q_off ctrl_off : V i64) : Expr V L [i64] :=
  let sext1 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o => k o.1
  .group (sig := [[i64]]) (fun Js5 => .cons (fun p46 =>
     .group (sig := [[]]) (fun _Js6 => .cons (fun _ =>
        cg_worklist_ctrl_expr J_out h tick_lim g_len pScr early20 ht_off occ_bkt bkt_off inq_off
          q_off ctrl_off p46.1) .nil)
     fun Js6 =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var p46.1, (.var g_len, ()))⟩ fun sc =>
     .jnz (.var sc.1)
       (sext1 fun o =>
        .let_ ⟨.shl i64, (.var p46.1, (.var o, ()))⟩ fun sh =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var sh.1, (.var ht_max, ()))⟩ fun s2 =>
        .jnz (.var s2.1)
          (sext1 fun o2 =>
           .let_ ⟨.shl i64, (.var p46.1, (.var o2, ()))⟩ fun sh2 =>
           .jump Js5.1 (.var sh2.1, ()))
          (.jump Js6.1 ()))
       (.jump Js6.1 ())) .nil) fun Js5 => .jump Js5.1 (.imm 64, ())

@[expose] public def cg_occ_bkt_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool]) (h tick_lim g_len pScr nlits : V i64) (early20 : V .bool)
    (ht_max ht_off rem_occ : V i64) : Expr V L [i64] :=
  let sext1 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o => k o.1
  .group (sig := [[i64]]) (fun Js3 => .cons (fun p40 =>
     .group (sig := [[]]) (fun _Js4 => .cons (fun _ =>
        .let_ ⟨.sub i64, (.var ht_off, (.var p40.1, ()))⟩ fun bkt_off =>
        .let_ ⟨.sub i64, (.var bkt_off.1, (.var p40.1, ()))⟩ fun inq_off =>
        .let_ ⟨.sub i64, (.var inq_off.1, (.var p40.1, ()))⟩ fun q_off =>
        .let_ ⟨.sub i64, (.var q_off.1, (.imm 8, ()))⟩ fun ctrl_off =>
        cg_ht_sz_expr J_out h tick_lim g_len pScr early20 ht_max ht_off p40.1 bkt_off.1 inq_off.1
          q_off.1 ctrl_off.1) .nil)
     fun Js4 =>
     sext1 fun o =>
     .let_ ⟨.shl i64, (.var p40.1, (.var o, ()))⟩ fun sh =>
     .let_ ⟨.cmp .ule i64 .bool rfl, (.var sh.1, (.imm 2097152, ()))⟩ fun c1 =>
     .jnz (.var c1.1)
       (sext1 fun o2 =>
        .let_ ⟨.shl i64, (.var p40.1, (.var o2, ()))⟩ fun sh2 =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var sh2.1, (.var nlits, ()))⟩ fun c2 =>
        .jnz (.var c2.1)
          (sext1 fun o3 =>
           .let_ ⟨.shl i64, (.var p40.1, (.var o3, ()))⟩ fun sh3 =>
           .let_ ⟨.mul i64, (.var sh3.1, (.imm 16, ()))⟩ fun m16 =>
           .let_ ⟨.cmp .ule i64 .bool rfl, (.var m16.1, (.var rem_occ, ()))⟩ fun c3 =>
           .jnz (.var c3.1)
             (sext1 fun o4 =>
              .let_ ⟨.shl i64, (.var p40.1, (.var o4, ()))⟩ fun sh4 =>
              .jump Js3.1 (.var sh4.1, ()))
             (.jump Js4.1 ()))
          (.jump Js4.1 ()))
       (.jump Js4.1 ())) .nil) fun Js3 => .jump Js3.1 (.imm 16, ())

@[expose] public def cg_worklist_setup_expr {V : Ty → Type} {L : List Ty → Type}
    (J_out : L [i64, .bool]) (h tick_lim g_len g_cap pScr nlits d0 : V i64)
    (early20 : V .bool) : Expr V L [i64] :=
  let ld64_928 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.add i64, (.var h, (.imm 928, ()))⟩ fun a => .load i64 (.var a.1) k
  let sext1 (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun o => k o.1
  .jnz (.var early20) (.jump J_out (.var d0, (.var early20, ())))
    (.let_ ⟨.cmp .ugt i64 .bool rfl, (.var g_len, (.imm 0, ()))⟩ fun c0 =>
     .jnz (.var c0.1)
       (.let_ ⟨.cmp .ule i64 .bool rfl, (.var g_len, (.var g_cap, ()))⟩ fun cc =>
        .jnz (.var cc.1)
          (ld64_928 fun sc0 =>
           .let_ ⟨.sub i64, (.var sc0, (.var g_len, ()))⟩ fun free_scr =>
           .group (sig := [[i64]]) (fun Js1 => .cons (fun p35 =>
              .group (sig := [[]]) (fun _Js2 => .cons (fun _ =>
                 ld64_928 fun sc1 =>
                 .let_ ⟨.sub i64, (.var sc1, (.var p35.1, ()))⟩ fun ht_off =>
                 .let_ ⟨.sub i64, (.var ht_off.1, (.var g_len, ()))⟩ fun rem_occ =>
                 cg_occ_bkt_expr J_out h tick_lim g_len pScr nlits early20 p35.1 ht_off.1
                   rem_occ.1) .nil)
              fun Js2 =>
              .let_ ⟨.mul i64, (.var p35.1, (.imm 4, ()))⟩ fun m4 =>
              .let_ ⟨.cmp .ule i64 .bool rfl, (.var m4.1, (.var free_scr.1, ()))⟩ fun c1 =>
              .jnz (.var c1.1)
                (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p35.1, (.imm 8388608, ()))⟩ fun c2 =>
                 .jnz (.var c2.1)
                   (sext1 fun o =>
                    .let_ ⟨.shl i64, (.var p35.1, (.var o, ()))⟩ fun sh =>
                    .jump Js1.1 (.var sh.1, ()))
                   (.jump Js2.1 ()))
                (.jump Js2.1 ())) .nil) fun Js1 => .jump Js1.1 (.imm 64, ()))
          (.jump J_out (.var d0, (.var early20, ()))))
       (.jump J_out (.var d0, (.var early20, ()))))

private theorem cg_worklist_ctrl_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len ht_max ht_off occ_bkt bkt_off inq_off q_off ctrl_off ht_sz : BitVec 64}
    {p : Nat} {J_out : Cont [i64, .bool]}
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hp4 : 4 ≤ p) (hp21 : p ≤ 21) (hvp : occ_bkt.toNat = 2 ^ p)
    (hmax_o : occ_bkt.toNat ≤ congOccBktMax)
    (h3_o : 3 * occ_bkt.toNat + 8 ≤ ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hpos : 0 < ht_sz.toNat) (hle_sz : ht_sz.toNat ≤ ht_max.toNat)
    (hmax_sz : ht_sz.toNat ≤ 8388608)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hbkt_o : bkt_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat)
    (hinq_o : inq_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat)
    (hq_o : q_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat)
    (hctrl_o : ctrl_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - 8)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', ()) mb) :
    wp Γ Q X (cg_worklist_ctrl_expr J_out hp tick_lim g_len ha.scratch_buf false ht_off occ_bkt
      bkt_off inq_off q_off ctrl_off ht_sz) ma := by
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
    (fun J7 _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vsa.scratch_buf, Nat.zero_le _, har_d0, fun _ _ => rfl,
            fun _ ht => by simp at ht, hm_scr⟩)
    fun J7 (k, ()) m7 ⟨scr7, hk_le, hlen7, hpref7, hclr7, hm7⟩ _ih7 => by
      by_cases hk_lt : k.toNat < ht_sz.toNat
      · have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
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
      · have hbd := cg_ctrl_bundle (maxA := congAndArityMax) (F_cur := F_cur)
          (cv := ha.cur_vars.toNat) hlen7 hsc31 hpref7 hclr7 hk_lt (Nat.le_refl g_len.toNat) hgl67
          hp4 hp21 hvp hmax_o h3_o hpos hle_sz hmax_sz hht_o hbkt_o hinq_o hq_o hctrl_o
        let scr_c :=
          (((((((scr7.set ctrl_off.toNat (BitVec.setWidth 32 occ_bkt)).set
            (ctrl_off.toNat + 1) (BitVec.setWidth 32 bkt_off)).set
            (ctrl_off.toNat + 2) (BitVec.setWidth 32 inq_off)).set
            (ctrl_off.toNat + 3) (BitVec.setWidth 32 q_off)).set
            (ctrl_off.toNat + 4) 0#32).set (ctrl_off.toNat + 5) 0#32).set
            (ctrl_off.toNat + 6) (BitVec.setWidth 32 ht_off)).set
            (ctrl_off.toNat + 7) (BitVec.setWidth 32 ht_sz)
        let vs_r := vsa.set .scratch_buf scr_c
        let h_r := ha.set_res_sz 0#64
        have hst_r0 := cg_coreState_with_ant_res hsta ha.ant_sz 0#64
        have hhdr_r : h_r = (ha.set_ant_sz ha.ant_sz).set_res_sz 0#64 := by cases ha; rfl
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
        have h_step_wkl : ∀ m_pre,
            (Eq (h_r.At hp) ⋆ ArrSet h_r congAllArrs vs_r ⋆ R) m_pre →
            wp Γ Q X (.group (sig := [[.bool]])
              (fun _Js8 => .cons (fun q => .jump J_out (.var k, (.var q.1, ()))) .nil) fun Js8 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "kissat_congruence_worklist"
                (.var hp, (.var g_len, (.var ctrl_off, (.var tick_lim, ())))) fun wr =>
              .let_ ⟨.cmp .eq i64 .bool rfl, (.var wr.1, (.imm 20, ()))⟩ fun wc =>
              .jnz (.var wc.1) (.jump Js8.1 (.imm true, ())) (.jump Js8.1 (.imm false, ())))
              m_pre := by
          intro m_pre hm_pre
          have hm_wkl : (Eq (h_r.At hp) ⋆ ArrSet h_r congEvalGateArrs vs_r ⋆
              (ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r ⋆ R)) m_pre := by
            rw [cg_carve_worklist] at hm_pre; framecalc using hm_pre
          refine wp_join_group (ts := [.bool])
            (fun (e', ()) mb => ∃ hb vsb, CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb ∧
              CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧ (e' = true → F0.Unsat) ∧
              (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb)
            (fun _ (e', ()) mb ⟨hb, vsb, hstb, hlmb, hunsb, hmb⟩ => by
              sym => fsteps_nogrp; ftactic => exact hJ_out k e' hb vsb mb hstb hlmb hunsb hmb)
            fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    c0_hcall hWork
                    refine ⟨F0, F_cur, h_r, vs_r, vsa.scratch_buf, occ_bkt.toNat, bkt_off.toNat,
                      inq_off.toNat, q_off.toNat, ht_off.toNat, ht_sz.toNat,
                      ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r ⋆ R,
                      (fun _ ha => hst_r.arr_lens _
                        (congEvalGateArrs_sub_all ha)), hst_r.core, hlma,
                      hst_r.repr_inv, hgl0, hmax_sz, hbd.2.1, hgates, hbd.2.2.1, hbd.2.2.2,
                      by simpa only [FullHdr.At] using hm_wkl,
                      fun r hw vs_w mw hcfgw hlenw hcorew hlmw hcvw hflw halw htmpw hmcw hextw
                        hdelw hdw hrefsw hreprw hrw hunsw hmw => ?_⟩
                    let vs_m := cgOverlay congEvalGateArrs vs_w vs_r
                    have hst_m := cg_coreState_of_sub_cong hst_r
                      ⟨hcfgw, hcvw, hflw, halw, htmpw, hmcw, hextw, hdelw, hdw⟩
                      hlenw hcorew hrefsw hreprw (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    have hlm_m : CongLitMarksClear hw.max_vars.toNat vs_m.lit_mark := by
                      change CongLitMarksClear hw.max_vars.toNat (vs_m.get .lit_mark)
                      rw [cgOverlay_mem (a := .lit_mark) (by decide)]; exact hlmw
                    have hm_all : (Eq (hw.At hp) ⋆ ArrSet hw congAllArrs vs_m ⋆ R) mw := by
                      rw [cgOverlay_arrSet congEvalGateArrs_sub_all congAllArrs_nodup (by decide)]
                      have hre : ArrSet hw (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r =
                          ArrSet h_r (congAllArrs.filter (· ∉ congEvalGateArrs)) vs_r :=
                        (ArrSet.congr_hdr hcfgw).symm
                      rw [hre]; framecalc
                    by_cases hr20 : r = 20#64
                    · sym =>
                        fsteps_nogrp
                        ftactic => exact ⟨hw, vs_m, hst_m, hlm_m, fun _ => hunsw hr20, hm_all⟩
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨hw, vs_m, hst_m, hlm_m, (fun h => absurd h (by decide)), hm_all⟩
        have hco1 : (ctrl_off + 1#64).toNat = ctrl_off.toNat + 1 := by bv_omega
        have hco2 : (ctrl_off + 2#64).toNat = ctrl_off.toNat + 2 := by bv_omega
        have hco3 : (ctrl_off + 3#64).toNat = ctrl_off.toNat + 3 := by bv_omega
        have hco4 : (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4 := by bv_omega
        have hco5 : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5 := by bv_omega
        have hco6 : (ctrl_off + 6#64).toNat = ctrl_off.toNat + 6 := by bv_omega
        have hco7 : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 := by bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            apply h_step_wkl
            rw [h_eq_arr]
            dsimp only [h_r, vs_r, scr_c, ArrVals.set]
            rw [← hco1, ← hco2, ← hco3, ← hco4, ← hco5, ← hco6, ← hco7]
            framecalc

private theorem cg_ht_sz_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len ht_max ht_off occ_bkt bkt_off inq_off q_off ctrl_off : BitVec 64}
    {p : Nat} {J_out : Cont [i64, .bool]}
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hge : 64 ≤ ht_max.toNat) (hle : ht_max.toNat ≤ 8388608)
    (hp4 : 4 ≤ p) (hp21 : p ≤ 21) (hvp : occ_bkt.toNat = 2 ^ p)
    (hmax_o : occ_bkt.toNat ≤ congOccBktMax)
    (h3_o : 3 * occ_bkt.toNat + 8 ≤ ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hbkt_o : bkt_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat)
    (hinq_o : inq_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat)
    (hq_o : q_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat)
    (hctrl_o : ctrl_off.toNat = ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - 8)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', ()) mb) :
    wp Γ Q X (cg_ht_sz_expr J_out hp tick_lim g_len ha.scratch_buf false ht_max ht_off occ_bkt
      bkt_off inq_off q_off ctrl_off) ma := by
  unfold cg_ht_sz_expr
  refine wp_loop_inv (ts := [i64])
    (fun (ht_sz, ()) m5 => m5 = ma ∧ 0 < ht_sz.toNat ∧ ht_sz.toNat ≤ ht_max.toNat ∧
      ht_sz.toNat ≤ 8388608)
    (fun (ht_sz, ()) _ => ht_max.toNat - ht_sz.toNat)
    (fun J5 _ => by
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, by decide, hge, by decide⟩)
    fun J5 (ht_sz, ()) m5 ⟨hm5, hpos, hle_sz, hmax_sz⟩ _ih5 => by
      refine wp_join_group (ts := []) (fun _ m6 => m6 = ma)
        (fun _ _ m6 hm6 => by
          subst m6
          sym =>
            fsteps_nogrp
            ftactic =>
              exact cg_worklist_ctrl_wp Γ hWork hgl0 hgl67 hp4 hp21 hvp hmax_o h3_o
                hpos hle_sz hmax_sz hht_o hbkt_o hinq_o hq_o hctrl_o hsta hlma hgates hma hJ_out)
        fun J6 _ => by
          by_cases hlt_g : ht_sz.toNat < g_len.toNat
          · by_cases hsh_le : (ht_sz <<< 1#64).toNat ≤ ht_max.toNat
            · have hsh_se : (ht_sz <<< BitVec.signExtend 64 1#32).toNat ≤ ht_max.toNat := by
                rw [cg_bv64_sext_one]; exact hsh_le
              have hsh_n : (ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat := by
                rw [cg_bv64_shl_nat1]; exact hsh_le
              have hs := cg_ht_sz_step hpos hlt_g hle_sz hle hsh_se
              sym =>
                fsteps_nogrp
                · ftactic => rw [cg_bv64_shl_nat1]; exact hs.1
                · ftactic =>
                    simp only [cg_bv64_shl_nat1]; exact ⟨hm5, hs.2.1, hs.2.2.1, hs.2.2.2⟩
            · have hsh_n : ¬(ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat := by
                rw [cg_bv64_shl_nat1]; exact hsh_le
              sym => fsteps_nogrp; ftactic => exact hm5
          · sym => fsteps_nogrp; ftactic => exact hm5

private theorem cg_occ_bkt_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len nlits ht_max ht_off rem_occ : BitVec 64}
    {J_out : Cont [i64, .bool]}
    (hgl0 : 0 < g_len.toNat) (hgl67 : g_len.toNat ≤ 67108863)
    (hge : 64 ≤ ht_max.toNat) (hle : ht_max.toNat ≤ 8388608)
    (hht_o : ht_off.toNat = ha.scratch_cap.toNat - ht_max.toNat)
    (hrem : rem_occ.toNat = ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (h3_16 : 3 * 16 + 8 ≤ ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', ()) mb) :
    wp Γ Q X (cg_occ_bkt_expr J_out hp tick_lim g_len ha.scratch_buf nlits false ht_max ht_off
      rem_occ) ma := by
  have hsc_64 : ha.scratch_cap.toNat < 2 ^ 64 := ha.scratch_cap.isLt
  unfold cg_occ_bkt_expr
  refine wp_loop_inv (ts := [i64])
    (fun (occ_bkt, ()) m3 => m3 = ma ∧ (∃ p : Nat, 4 ≤ p ∧ p ≤ 21 ∧ occ_bkt.toNat = 2 ^ p) ∧
      16 ≤ occ_bkt.toNat ∧ occ_bkt.toNat ≤ congOccBktMax ∧
      3 * occ_bkt.toNat + 8 ≤ ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat)
    (fun (occ_bkt, ()) _ => 2097152 - occ_bkt.toNat)
    (fun J3 _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, ⟨4, Nat.le_refl _, by omega, rfl⟩, by decide, by decide, h3_16⟩)
    fun J3 (occ_bkt, ()) m3 ⟨hm3, ⟨p, hp4, hp21, hvp⟩, hge_o, hmax_o, h3_o⟩ _ih3 => by
      refine wp_join_group (ts := []) (fun _ m4 => m4 = ma)
        (fun _ _ m4 hm4 => by
          have hbkt : (ht_off - occ_bkt).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - occ_bkt.toNat := by
            rw [cg_bv64_sub_toNat (by rw [hht_o]; omega), hht_o]
          have hinq : (ht_off - occ_bkt - occ_bkt).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 2 * occ_bkt.toNat := by
            rw [cg_bv64_sub_toNat (by rw [hbkt]; omega), hbkt]; omega
          have hq : (ht_off - occ_bkt - occ_bkt - occ_bkt).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat := by
            rw [cg_bv64_sub_toNat (by rw [hinq]; omega), hinq]; omega
          have hctrl : (ht_off - occ_bkt - occ_bkt - occ_bkt - 8#64).toNat =
              ha.scratch_cap.toNat - ht_max.toNat - 3 * occ_bkt.toNat - 8 := by
            rw [cg_bv64_sub_toNat (by rw [hq, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega),
              hq]; rfl
          subst m4
          sym =>
            fsteps_nogrp
            ftactic =>
              exact cg_ht_sz_wp Γ hWork hgl0 hgl67 hge hle hp4 hp21 hvp hmax_o h3_o hht_o hbkt
                hinq hq hctrl hsta hlma hgates hma hJ_out)
        fun J4 _ => by
          by_cases hsh1 : (occ_bkt <<< 1#64).toNat ≤ 2097152
          · have hsh1_n : (occ_bkt <<< (1 : Nat)).toNat ≤ 2097152 := by
              rw [cg_bv64_shl_nat1]; exact hsh1
            have hsh_mul_eq : ((occ_bkt <<< (1 : Nat)) * 16#64).toNat =
                (occ_bkt <<< 1#64).toNat * 16 := by
              rw [cg_bv64_shl_nat1]; bv_omega
            by_cases hsh2 : (occ_bkt <<< 1#64).toNat < nlits.toNat
            · have hsh2_n : (occ_bkt <<< (1 : Nat)).toNat < nlits.toNat := by
                rw [cg_bv64_shl_nat1]; exact hsh2
              have hsh1_se : (occ_bkt <<< BitVec.signExtend 64 1#32).toNat ≤ 2097152 := by
                rw [cg_bv64_sext_one]; exact hsh1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hc_le : 2 * occ_bkt.toNat * 16 ≤ rem_occ.toNat := by assumption
                    rw [cg_bv64_shl_nat1]
                    exact (cg_occ_step hp4 hp21 hvp hge_o hmax_o hsc_64 h3_o hsh1_se
                      (by rw [cg_bv64_sext_one, cg_bv64_shl1_lt (by omega), ← hrem]
                          exact hc_le)).1
                · ftactic =>
                    have hc_le : 2 * occ_bkt.toNat * 16 ≤ rem_occ.toNat := by assumption
                    simp only [cg_bv64_shl_nat1]
                    exact ⟨hm3, (cg_occ_step hp4 hp21 hvp hge_o hmax_o hsc_64 h3_o hsh1_se
                      (by rw [cg_bv64_sext_one, cg_bv64_shl1_lt (by omega), ← hrem]
                          exact hc_le)).2⟩
                · ftactic => exact hm3
            · have hsh2_n : ¬(occ_bkt <<< (1 : Nat)).toNat < nlits.toNat := by
                rw [cg_bv64_shl_nat1]; exact hsh2
              sym => fsteps_nogrp; ftactic => exact hm3
          · have hsh1_n : ¬(occ_bkt <<< (1 : Nat)).toNat ≤ 2097152 := by
              rw [cg_bv64_shl_nat1]; exact hsh1
            sym => fsteps_nogrp; ftactic => exact hm3

public theorem cg_worklist_setup_wp (Γ : Env)
    (hWork : Γ.Has "kissat_congruence_worklist" congWorklistSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ma : Mem 64}
    {hp tick_lim g_len g_cap nlits d0 : BitVec 64} {early20 : Bool}
    {J_out : Cont [i64, .bool]}
    (hscr_ge : 256 ≤ ha.scratch_cap.toNat)
    (hg_cap : g_cap.toNat ≤ 3 * ha.scratch_cap.toNat / 8)
    (hg_cap67 : g_cap.toNat ≤ 67108863)
    (_hnlits : nlits.toNat = 2 * ha.cur_vars.toNat)
    (hsta : CongCoreState F0 F_cur congAllArrs h0 ha vs0 vsa)
    (hlma : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hgates : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      g_len.toNat 0)
    (huns_e : early20 = true → F0.Unsat)
    (hma : (Eq (ha.At hp) ⋆ ArrSet ha congAllArrs vsa ⋆ R) ma)
    (hJ_out : ∀ (d : Val i64) (early20' : Bool) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      CongCoreState F0 F_cur congAllArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      (early20' = true → F0.Unsat) →
      (Eq (hb.At hp) ⋆ ArrSet hb congAllArrs vsb ⋆ R) mb →
      J_out (d, early20', ()) mb) :
    wp Γ Q X (cg_worklist_setup_expr J_out hp tick_lim g_len g_cap ha.scratch_buf nlits d0 early20)
      ma := by
  have hsc_64 : ha.scratch_cap.toNat < 2 ^ 64 := ha.scratch_cap.isLt
  unfold cg_worklist_setup_expr
  by_cases he : early20 = true
  · subst he; sym => fsteps_nogrp; ftactic => exact hJ_out d0 true ha vsa ma hsta hlma huns_e hma
  · have he_f : early20 = false := Bool.eq_false_iff.mpr he
    subst he_f
    by_cases hgl0 : 0 < g_len.toNat
    · by_cases hgl_c : g_len.toNat ≤ g_cap.toNat
      · have hgl_le_38 : g_len.toNat ≤ 3 * ha.scratch_cap.toNat / 8 := by omega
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
                    have h3_16 :
                        3 * 16 + 8 ≤ ha.scratch_cap.toNat - ht_max.toNat - g_len.toNat := by
                      omega
                    subst m2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact cg_occ_bkt_wp Γ hWork hgl0 hgl67 hge hle hht_o hrem h3_16 hsta hlma
                          hgates hma hJ_out)
                  fun J2 _ => by
                    have hm4_eq : (ht_max * 4#64).toNat = 4 * ht_max.toNat := by bv_omega
                    by_cases h4 : 4 * ht_max.toNat ≤ (ha.scratch_cap - g_len).toNat
                    · have h4' : 4 * ht_max.toNat ≤ ha.scratch_cap.toNat - g_len.toNat := by
                        rw [← hfree_n]; exact h4
                      by_cases hlt : ht_max.toNat < 8388608
                      · have hstep := cg_ht_step hp6 hp23 hvp hv_ge hv_le hsc_64 hgl_le_sc hlt h4'
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [cg_bv64_shl_nat1]; exact hstep.1
                          · ftactic => simp only [cg_bv64_shl_nat1]; exact ⟨hm1, hstep.2⟩
                      · sym => fsteps_nogrp; ftactic => exact ⟨hm1, hv_top, hv_ge, hv_le⟩
                    · sym => fsteps_nogrp; ftactic => exact ⟨hm1, hv_top, hv_ge, hv_le⟩
      · sym =>
          fsteps_nogrp
          ftactic => exact hJ_out d0 false ha vsa ma hsta hlma huns_e hma
    · sym =>
        fsteps_nogrp
        ftactic => exact hJ_out d0 false ha vsa ma hsta hlma huns_e hma
