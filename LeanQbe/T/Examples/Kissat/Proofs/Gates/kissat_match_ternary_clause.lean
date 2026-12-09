/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Soundness Proof for `kissat_match_ternary_clause`
(`Proofs.Gates.kissat_match_ternary_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Common

private def matchRestArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

private theorem arrSet_bveElim_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveElimClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h matchRestArrs vs) := by
  rw [bveElimClauseArrs, matchRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem matchRestArrs_congr_set_scr (h : FullHdr) (vs : ArrVals)
    (scr' : List (BitVec 32)) :
    ArrSet h matchRestArrs (vs.set .scratch_buf scr') = ArrSet h matchRestArrs vs := by
  refine ArrSet.congr_vals fun a ha => ?_
  have hne : a ≠ .scratch_buf := fun heq => by subst heq; simp [matchRestArrs] at ha
  exact ArrVals.get_set_ne vs hne scr'

private theorem scrFrame_4132_4134_trans_elim {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4132 4134) (hlen2 : scr2.length = scr1.length)
    (h12 : ∀ k < scr1.length, k ≠ 4133 → scr2[k]? = scr1[k]?) :
    ScrFrame scr0 scr2 4132 4134 := by
  refine ⟨hlen2.trans h01.1, fun k hk hor => ?_⟩
  have hk1 : k < scr1.length := h01.1 ▸ hk
  have hne : k ≠ 4133 := by omega
  exact (h12 k hk1 hne).trans (h01.2 k hk hor)

private theorem gatesBveHdrRel_fields {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.arena_cap = h.arena_cap ∧ h'.scratch_cap = h.scratch_cap ∧
    h'.wlen = h.wlen ∧
    h'.arena = h.arena ∧ h'.values = h.values ∧ h'.scratch_buf = h.scratch_buf := by
  rcases hr with ⟨ag, ni, nr, rfl⟩
  rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
    a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53,
    a54, a55, a56, a57, a58⟩
  cases d
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private structure MatchLoopInv (h : FullHdr) (hp : BitVec 64) (opp_off opp_n : BitVec 32)
    (vs : ArrVals) (R : Mem 64 → Prop) (j : BitVec 32)
    (hj : FullHdr) (vsj : ArrVals) (mj : Mem 64) : Prop where
  j_le : j.toNat ≤ opp_n.toNat
  hdr_rel : GatesBveHdrRel h hj
  lens : ArrLensOk hj bveElimClauseArrs vsj
  vals_eq : vsj.values = vs.values
  wv_eq : vsj.watch_vec = vs.watch_vec
  ws_eq : vsj.watch_stk = vs.watch_stk
  qs_eq : vsj.q_stamp = vs.q_stamp
  sc_eq : vsj.score = vs.score
  fl_rel : BveFlagsRel vs.values vs.flags vsj.flags
  garb : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
    vs.arena vsj.arena
  scr_fr : ScrFrame vs.scratch_buf vsj.scratch_buf 4132 4134
  hidx_le : (vsj.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  mem_ok : (Eq (hj.At hp) ⋆ array (t := i32) hj.arena vsj.arena ⋆
    array (t := i8) hj.values vs.values ⋆ array (t := i32) hj.scratch_buf vsj.scratch_buf ⋆
    ArrSet hj matchRestArrs vsj ⋆ R) mj

private def matchClauseExpr (hp pAr pVals : BitVec 64) (w oppLit x y j sz cv : BitVec 32)
    (kNext : Cont []) : Expr Val Cont [i32] :=
  Expr.group (sig := [[.bool, .bool, .bool, .bool, i32]]) (fun _Js =>
    Blocks.cons (fun p =>
      Expr.group (sig := [[]]) (fun _Js2 =>
        Blocks.cons (fun _ =>
          Expr.jnz (Arg.var p.fst)
            (Expr.group (sig := [[]]) (fun _Js3 =>
              Blocks.cons (fun _ =>
                Expr.let_ ⟨OpCode.or i32, (Arg.var j, Arg.imm 2147483648, ())⟩ fun p_r =>
                Expr.ret (Arg.var p_r.fst, ())) Blocks.nil) fun Js3 =>
              Expr.jnz (Arg.var p.snd.snd.fst)
                (Expr.jnz (Arg.var p.snd.snd.snd.fst) (Expr.ret (Arg.var j, ()))
                  (Expr.jump Js3.1 ()))
                (Expr.jump Js3.1 ()))
            (Expr.jump kNext ())) Blocks.nil) fun Js2 =>
        Expr.jnz (Arg.var p.snd.fst)
          (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_bve_elim_clause"
            (Arg.var hp, Arg.var w, Arg.imm 4294967295, ()) fun _ => Expr.jump Js2.1 ())
          (Expr.jump Js2.1 ())) Blocks.nil) fun Js =>
    Expr.group (sig := [[.bool, .bool, .bool, .bool, i32]]) (fun Js_1 =>
      Blocks.cons (fun p =>
        Expr.let_ ⟨OpCode.ult i32, (Arg.var p.snd.snd.snd.snd.fst, Arg.var sz, ())⟩ fun p_3 =>
        Expr.jnz (Arg.var p_3.fst)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var w, ())⟩ fun p_4 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p_4.fst, Arg.imm 3, ())⟩ fun p_5 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.snd.snd.snd.snd.fst, ())⟩ fun p_6 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p_5.fst, Arg.var p_6.fst, ())⟩ fun p_7 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, ())⟩ fun p_8 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_8.fst, ())⟩ fun p_9 =>
           Expr.load i32 (Arg.var p_9.fst) fun ld =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_10 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cv, ())⟩ fun p_11 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.imm 2, Arg.var p_11.fst, ())⟩ fun p_12 =>
           Expr.let_ ⟨OpCode.uge i64, (Arg.var p_10.fst, Arg.var p_12.fst, ())⟩ fun p_13 =>
           Expr.jnz (Arg.var p_13.fst)
             (Expr.jump Js.1 (Arg.imm false, Arg.imm false, Arg.var p.snd.snd.fst,
               Arg.var p.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst, ()))
             (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_14 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var p_14.fst, ())⟩ fun p_15 =>
              Expr.load i8 (Arg.var p_15.fst) fun ld_1 =>
              Expr.group (sig := [[.bool, .bool, .bool, .bool]]) (fun _Js_u =>
                Blocks.cons (fun p_16 =>
                  Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.snd.snd.snd.fst, Arg.imm 1, ())⟩
                    fun p_k1 =>
                  Expr.jump Js_1.1 (Arg.var p_16.fst, Arg.var p_16.snd.fst,
                    Arg.var p_16.snd.snd.fst, Arg.var p_16.snd.snd.snd.fst, Arg.var p_k1.fst,
                    ())) Blocks.nil) fun Js_u =>
                Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_z =>
                Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_1, ())⟩ fun p_s1 =>
                Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_z.fst, ())⟩ fun p_s0 =>
                Expr.let_ ⟨OpCode.sgt i32, (Arg.var p_s1.fst, Arg.var p_s0.fst, ())⟩ fun p_gt =>
                Expr.jnz (Arg.var p_gt.fst)
                  (Expr.jump Js_u.1 (Arg.imm false, Arg.imm true, Arg.var p.snd.snd.fst,
                    Arg.var p.snd.snd.snd.fst, ()))
                  (Expr.group (sig := [[.bool, .bool, .bool]]) (fun _Js_v =>
                    Blocks.cons (fun pv =>
                      Expr.jump Js_u.1 (Arg.var pv.fst, Arg.var p.snd.fst, Arg.var pv.snd.fst,
                        Arg.var pv.snd.snd.fst, ())) Blocks.nil) fun Js_v =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_z2 =>
                       Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_1, ())⟩ fun p_v1 =>
                       Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_z2.fst, ())⟩ fun p_v0 =>
                       Expr.let_ ⟨OpCode.eq i32, (Arg.var p_v1.fst, Arg.var p_v0.fst, ())⟩
                         fun p_eq =>
                       Expr.jnz (Arg.var p_eq.fst)
                         (Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var oppLit, ())⟩ fun p_ne =>
                          Expr.jnz (Arg.var p_ne.fst)
                            (Expr.group (sig := [[.bool, .bool, .bool]]) (fun _Js_w =>
                              Blocks.cons (fun pw =>
                                Expr.jump Js_v.1 (Arg.var pw.fst, Arg.var pw.snd.fst,
                                  Arg.var pw.snd.snd.fst, ())) Blocks.nil) fun Js_w =>
                              Expr.let_ ⟨OpCode.eq i32, (Arg.var ld, Arg.var x, ())⟩ fun p_ex =>
                              Expr.jnz (Arg.var p_ex.fst)
                                (Expr.jump Js_w.1 (Arg.var p.fst, Arg.imm true,
                                  Arg.var p.snd.snd.snd.fst, ()))
                                (Expr.group (sig := [[.bool, .bool]]) (fun _Js_y =>
                                  Blocks.cons (fun py =>
                                    Expr.jump Js_w.1 (Arg.var py.fst, Arg.var p.snd.snd.fst,
                                      Arg.var py.snd.fst, ())) Blocks.nil) fun Js_y =>
                                  Expr.let_ ⟨OpCode.eq i32, (Arg.var ld, Arg.var y, ())⟩ fun p_ey =>
                                  Expr.jnz (Arg.var p_ey.fst)
                                    (Expr.jump Js_y.1 (Arg.var p.fst, Arg.imm true, ()))
                                    (Expr.jump Js_y.1 (Arg.imm false, Arg.var p.snd.snd.snd.fst,
                                      ()))))
                            (Expr.jump Js_v.1 (Arg.var p.fst, Arg.var p.snd.snd.fst,
                              Arg.var p.snd.snd.snd.fst, ())))
                         (Expr.jump Js_v.1 (Arg.var p.fst, Arg.var p.snd.snd.fst,
                           Arg.var p.snd.snd.snd.fst, ())))
                      (Expr.jump Js_v.1 (Arg.var p.fst, Arg.var p.snd.snd.fst,
                        Arg.var p.snd.snd.snd.fst, ())))))
          (Expr.jump Js.1 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
            Arg.var p.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst, ()))) Blocks.nil)
    fun Js_1 => Expr.jump Js_1.1 (Arg.imm true, Arg.imm false, Arg.imm false, Arg.imm false,
      Arg.imm 0, ())

private theorem match_clause_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    (h hj : FullHdr) (hp : BitVec 64) (opp_lit x y opp_off opp_n j w sz : BitVec 32)
    (vs vsj : ArrVals) (scr_s : List (BitVec 32)) (R : Mem 64 → Prop) (m_s : Mem 64)
    (Q : Post [i32]) (X : XPost) (kNext : Cont [])
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (_hooff_le : opp_off.toNat + opp_n.toNat ≤ 4002) (hon_le : opp_n.toNat ≤ 2001)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hrel_j : GatesBveHdrRel h hj) (hlen_j : ArrLensOk hj bveElimClauseArrs vsj)
    (hv_j : vsj.values = vs.values) (hwv_j : vsj.watch_vec = vs.watch_vec)
    (hws_j : vsj.watch_stk = vs.watch_stk) (hqs_j : vsj.q_stamp = vs.q_stamp)
    (hsc_j : vsj.score = vs.score) (hfl_j : BveFlagsRel vs.values vs.flags vsj.flags)
    (hgarb_j : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
      vs.arena vsj.arena)
    (_hfr_j : ScrFrame vs.scratch_buf vsj.scratch_buf 4132 4134)
    (hj_lt : j.toNat < opp_n.toNat) (_hw_nb : (w &&& 0x80000000#32) = 0#32)
    (hw_mask : ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat w.toNat)
    (hw2_lt : w.toNat + 2 < vsj.arena.length)
    (hsz_eq : sz = vsj.arena[w.toNat + 2]'hw2_lt)
    (hw_sz : w.toNat + 3 + sz.toNat ≤ vsj.arena.length)
    (hscr_s_len : scr_s.length = h.scratch_cap.toNat)
    (hfr_s : ScrFrame vs.scratch_buf scr_s 4132 4134)
    (hhidx_s : (scr_s[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm_s : (Eq (hj.At hp) ⋆ array (t := i32) hj.arena vsj.arena ⋆
      array (t := i8) hj.values vs.values ⋆ array (t := i32) hj.scratch_buf scr_s ⋆
      ArrSet hj matchRestArrs vsj ⋆ R) m_s)
    (hQ : ∀ (r : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      GatesBveHdrRel h h' → ArrLensOk h' bveElimClauseArrs vs' →
      vs'.values = vs.values → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
      BveFlagsRel vs.values vs.flags vs'.flags →
      GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
        vs.arena vs'.arena →
      ScrFrame vs.scratch_buf vs'.scratch_buf 4132 4134 →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
      Q (r, ()) m')
    (hkNext : ∀ m1, (∃ hj1 vs1, MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 m1) →
      kNext () m1) :
    wp Γ Q X (matchClauseExpr hp h.arena h.values w opp_lit x y j sz
      (BitVec.setWidth 32 h.cur_vars) kNext) m_s := by
  have hmx := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  unfold dimacsBound at hmx
  have hflds_j := gatesBveHdrRel_fields hrel_j
  have hb_j : GatesBveBounds hj := gatesBveHdrRel_bounds hb hrel_j
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  let vs_s := vsj.set .scratch_buf scr_s
  have hlen_s : ArrLensOk hj bveElimClauseArrs vs_s :=
    arrLensOk_set hlen_j .scratch_buf scr_s
      (hscr_s_len.trans (by rw [expectedArrLen_scratch_buf, hflds_j.2.2.2.1]))
  have hrest_s : ArrSet hj matchRestArrs vs_s = ArrSet hj matchRestArrs vsj :=
    matchRestArrs_congr_set_scr hj vsj scr_s
  have hinv_s : MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj vs_s m_s := by
    refine ⟨by grind, hrel_j, hlen_s, hv_j, hwv_j, hws_j, hqs_j, hsc_j, hfl_j,
      hgarb_j, hfr_s, hhidx_s, ?_⟩
    rw [hrest_s]; simp only [vs_s, arrset_simp]; exact hm_s
  unfold matchClauseExpr
  refine wp_join_group (ts := [.bool, .bool, .bool, .bool, i32])
    (fun (ok_f, sat_f, sx_f, sy_f, k_f, _) mk =>
      mk = m_s ∧ (sat_f = true → ∀ k' < sz.toNat,
        (vsj.arena[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat)) ?_ ?_
  · rintro _ ⟨ok_f, sat_f, sx_f, sy_f, k_f, ⟨⟩⟩ mk ⟨hmk_eq, hsat_f⟩
    rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun m1 => ∃ (hj1 : FullHdr) (vs1 : ArrVals),
      MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 m1) ?_ ?_
    · rintro _ m1 ⟨hj1, vs1, inv1⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join0 (fun mb' =>
              (Eq (hj1.At hp) ⋆ array (t := i32) hj1.arena vs1.arena ⋆
                array (t := i8) hj1.values vs.values ⋆
                array (t := i32) hj1.scratch_buf vs1.scratch_buf ⋆
                ArrSet hj1 matchRestArrs vs1 ⋆ R) mb') ?_ ?_
            · rintro _ mb' hmb'
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hQ (j ||| 0x80000000#32) hj1 vs1 mb' inv1.hdr_rel inv1.lens
                    inv1.vals_eq inv1.wv_eq inv1.ws_eq inv1.qs_eq inv1.sc_eq inv1.fl_rel
                    inv1.garb inv1.scr_fr inv1.hidx_le
                    (Or.inr (by rw [u32_and7fff_or8000_toNat j (by omega)]; exact hj_lt)) ?_
                  rw [arrSet_bveElim_split, inv1.vals_eq]; framecalc
            · intro Js_m hJs_m
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine hQ j hj1 vs1 _ inv1.hdr_rel inv1.lens inv1.vals_eq inv1.wv_eq
                      inv1.ws_eq inv1.qs_eq inv1.sc_eq inv1.fl_rel inv1.garb inv1.scr_fr
                      inv1.hidx_le (Or.inr (by rw [u32_and7fff_self j (by omega)]; exact hj_lt))
                      ?_
                    rw [arrSet_bveElim_split, inv1.vals_eq]
                    have := inv1.mem_ok; framecalc
                · ftactic => exact inv1.mem_ok
                · ftactic => exact inv1.mem_ok
        · ftactic => exact ⟨hj1, vs1, inv1⟩
    · intro Jsat hJsat
      rw [hmk_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hw_ok_j : GateClauseOk vsj.arena hj.cur_vars.toNat w.toNat := by
              rw [hflds_j.1]
              refine ⟨?_, ?_⟩
              · rw [List.getElem?_eq_getElem hw2_lt, Option.getD_some, ← hsz_eq]; exact hw_sz
              · intro k' hk'
                rw [List.getElem?_eq_getElem hw2_lt, Option.getD_some, ← hsz_eq] at hk'
                exact hsat_f (by assumption) k' hk'
            have hlay_j : WatchStackLayout hj.cur_vars.toNat hj.wlen.toNat
                vs_s.watch_vec vs_s.watch_stk := by
              rw [hflds_j.1, hflds_j.2.2.2.2.1]
              simp only [vs_s, arrset_simp]
              rw [hwv_j, hws_j]; exact hlay
            have hhidx_sj : (vs_s.scratch_buf[bveHeapIdx hj]?.getD 0#32).toNat ≤
                hj.cur_vars.toNat := by
              rw [bveHeapIdx_eq_of_hdrRel hrel_j, hflds_j.1]; exact hhidx_s
            refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
            dsimp only [bveElimClauseSpec, vals, Arg.val]
            refine ⟨hj, vs_s, R, hb_j, hlen_s, hw_ok_j, hlay_j, hhidx_sj, ?_,
              fun h' vs' m' hrel' hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb' hfr' hhidx'
                hm' => ?_⟩
            · rw [arrSet_bveElim_split, hrest_s]; simp only [vs_s, arrset_simp]; framecalc
            · have hfr_f := scrFrame_4132_4134_trans_elim hfr_s hfr'.1 (fun k' hk' hne =>
                hfr'.2 k' hk' (by
                  rw [bveHeapIdx_eq_of_hdrRel hrel_j, hhidx_eq]
                  if hlt : k' < 4133 then exact Or.inl hlt else exact Or.inr (by omega)))
              have hgarb_f : GateClausesMarkedGarb
                  (ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat)
                  vs.arena vs'.arena :=
                gateClausesMarkedGarb_trans hgarb_j
                  (gateClausesMarkedGarb_mono hgarb' fun _ heq => heq ▸ hw_mask)
              have hhidx_f : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                  h.cur_vars.toNat := by
                rw [← bveHeapIdx_eq_of_hdrRel hrel_j, ← hflds_j.1]; exact hhidx'
              have hv'_orig : vs'.values = vs.values := hv'.trans hv_j
              have hfl'_j : BveFlagsRel vs.values vsj.flags vs'.flags := by
                simp only [vs_s, arrset_simp] at hfl'
                simpa only [hv_j] using hfl'
              have hj1_le : (j + 1#32).toNat ≤ opp_n.toNat := by
                have := hj_lt; grind
              rw [arrSet_bveElim_split] at hm'
              refine hJsat m' ⟨h', vs', hj1_le, gatesBveHdrRel_trans hrel_j hrel', hlen',
                hv'_orig, hwv'.trans hwv_j, hws'.trans hws_j, hqs'.trans hqs_j,
                hsc'.trans hsc_j, bveFlagsRel_trans hfl_j hfl'_j, hgarb_f, hfr_f, hhidx_f, ?_⟩
              rw [hv'_orig] at hm'; framecalc
        · ftactic => exact ⟨hj, vs_s, hinv_s⟩
  · intro Jx hJx
    refine wp_loop_group (ts := [.bool, .bool, .bool, .bool, i32])
      (fun rem (ok_k, sat_k, sx_k, sy_k, k, _) mk =>
        mk = m_s ∧ k.toNat ≤ sz.toNat ∧ rem = sz.toNat - k.toNat ∧
        ∀ k' < k.toNat, (vsj.arena[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
      ?_ ?_
    · rintro Jk remk ⟨ok_k, sat_k, sx_k, sy_k, k, ⟨⟩⟩ mk hLk ⟨hmk_eq, hk_le, rfl, hok_lits⟩
      rw [hmk_eq] at *; clear hmk_eq mk
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, fun h => absurd h (by decide)⟩
        · ftactic =>
            refine wp_join_group (ts := [.bool, .bool, .bool, .bool])
              (fun _ mk => mk = m_s) ?_ ?_
            · rintro _ ⟨ok', sat', sx', sy', ⟨⟩⟩ mk hmk_eq
              rw [hmk_eq]
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hLk (sz.toNat - (k + 1#32).toNat)
                    (ok', sat', sx', sy', k + 1#32, ()) m_s (by grind)
                    ⟨rfl, by grind, rfl, fun k' hk' => by
                      have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
                      rw [hk1] at hk'
                      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | rfl
                      · exact hok_lits k' hlt
                      · have hw3k : w.toNat + 3 + k.toNat < vsj.arena.length := by grind
                        rw [List.getElem?_eq_getElem hw3k, Option.getD_some]
                        grind⟩
            · intro Jk_up hJk_up
              sym =>
                fsteps_nogrp
                · ftactic => exact rfl
                · ftactic =>
                    refine wp_join_group (ts := [.bool, .bool, .bool])
                      (fun _ mk => mk = m_s) ?_ ?_
                    · rintro _ ⟨ok', sx', sy', ⟨⟩⟩ mk hmk_eq
                      rw [hmk_eq, Blocks.get_here]; dsimp only
                      exact hJk_up (ok', sat_k, sx', sy', ()) m_s rfl
                    · intro Jk1 hJk1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join_group (ts := [.bool, .bool, .bool])
                              (fun _ mk => mk = m_s) ?_ ?_
                            · rintro _ ⟨ok', sx', sy', ⟨⟩⟩ mk hmk_eq
                              rw [hmk_eq, Blocks.get_here]; dsimp only
                              exact hJk1 (ok', sx', sy', ()) m_s rfl
                            · intro Jk2 hJk2
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact rfl
                                · ftactic =>
                                    refine wp_join_group (ts := [.bool, .bool])
                                      (fun _ mk => mk = m_s) ?_ ?_
                                    · rintro _ ⟨ok', sy', ⟨⟩⟩ mk hmk_eq
                                      rw [hmk_eq, Blocks.get_here]; dsimp only
                                      exact hJk2 (ok', sx_k, sy', ()) m_s rfl
                                    · intro Jk3 hJk3
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact rfl
                                        · ftactic => exact rfl
                        · ftactic => exact rfl
                        · ftactic => exact rfl
                        · ftactic => exact rfl
        · ftactic =>
            have hk_eq : k.toNat = sz.toNat := by omega
            exact ⟨rfl, fun _ k' hk' => hok_lits k' (hk_eq ▸ hk')⟩
    · intro Jk hJk
      simp only [wp_jump]
      exact hJk sz.toNat (true, false, false, false, 0#32, ()) m_s
        ⟨rfl, Nat.zero_le _, rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩

/-- Canonical FrameCalc WP proof for `kissat_match_ternary_clause`. -/
public theorem kissat_match_ternary_clause_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, matchTernaryClauseSpec a m Q X →
      Func.wp Γ kissat_match_ternary_clause_body a m Q X := by
  rintro ⟨hp, opp_lit, x, y, opp_off, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap16, hlen, hlay, hooff, hon, _hent_n, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  have hwc := hb.wcap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv := hb.cur_vars_le
  have hscr_ge : 16384 ≤ h.scratch_cap.toNat := hcap16
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  have hooff_le : opp_off.toNat + opp_n.toNat ≤ 4002 := hooff
  have hon_le : opp_n.toNat ≤ 2001 := hon
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  rw [arrSet_bveElim_split] at hm0
  unfold Func.wp kissat_match_ternary_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i32])
        (fun rem (j, _) mj => ∃ (hj : FullHdr) (vsj : ArrVals),
          rem = opp_n.toNat - j.toNat ∧
          MatchLoopInv h hp opp_off opp_n vs R j hj vsj mj)
        ?_ ?_
      · rintro J rem ⟨j, ⟨⟩⟩ mj hL ⟨hj, vsj, rfl, inv⟩
        rcases inv with ⟨hj_le, hrel_j, hlen_j, hv_j, hwv_j, hws_j, hqs_j, hsc_j,
          hfl_j, hgarb_j, hfr_j, hhidx_j, hmj⟩
        have hflds_j := gatesBveHdrRel_fields hrel_j
        have hb_j : GatesBveBounds hj := gatesBveHdrRel_bounds hb hrel_j
        have har_j_len : vsj.arena.length = h.arena_cap.toNat :=
          (hlen_j .arena (by decide)).trans (by rw [expectedArrLen_arena, hflds_j.2.2.1])
        have hscr_j_len : vsj.scratch_buf.length = h.scratch_cap.toNat :=
          (hlen_j .scratch_buf (by decide)).trans
            (by rw [expectedArrLen_scratch_buf, hflds_j.2.2.2.1])
        have h4132_lt : 4132 < vsj.scratch_buf.length := by omega
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < opp_n.toNat := by grind
              have hoj_lt : opp_off.toNat + j.toNat < vsj.scratch_buf.length := by omega
              let scr_s := vsj.scratch_buf.set 4132 (vsj.scratch_buf[4132] + 1#32)
              let vs_s := vsj.set .scratch_buf scr_s
              have hlen_s : ArrLensOk hj bveElimClauseArrs vs_s :=
                arrLensOk_set hlen_j .scratch_buf scr_s
                  ((List.length_set.trans hscr_j_len).trans
                    (by rw [expectedArrLen_scratch_buf, hflds_j.2.2.2.1]))
              have hfr_s : ScrFrame vs.scratch_buf scr_s 4132 4134 :=
                scrFrame_trans hfr_j (scrFrame_set (by decide) (by decide))
              have hhidx_s : (scr_s[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat := by
                dsimp only [scr_s]
                rw [hhidx_eq, List.getElem?_set_ne (by decide)]
                rwa [hhidx_eq] at hhidx_j
              have hrest_s : ArrSet hj matchRestArrs vs_s = ArrSet hj matchRestArrs vsj :=
                matchRestArrs_congr_set_scr hj vsj scr_s
              have hret_r : ∀ (r : BitVec 32),
                  (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
                  ∀ m_r,
                    (Eq (hj.At hp) ⋆ array (t := i32) hj.arena vsj.arena ⋆
                      array (t := i8) hj.values vs.values ⋆
                      array (t := i32) hj.scratch_buf scr_s ⋆
                      ArrSet hj matchRestArrs vsj ⋆ R) m_r →
                    Q (r, ()) m_r := by
                intro r hr m_r hm_r
                refine hQ r hj vs_s m_r hrel_j hlen_s hv_j hwv_j hws_j hqs_j
                  hsc_j hfl_j hgarb_j hfr_s hhidx_s hr ?_
                rw [arrSet_bveElim_split, hrest_s]
                simp only [vs_s, arrset_simp]
                rw [hv_j]
                framecalc
              rename_i m_s pk_s pk_hs _ hm_s
              have hinv_s : MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj vs_s m_s := by
                refine ⟨by grind, hrel_j, hlen_s, hv_j, hwv_j, hws_j, hqs_j, hsc_j, hfl_j,
                  hgarb_j, hfr_s, hhidx_s, ?_⟩
                rw [hrest_s]; simp only [vs_s, arrset_simp]; framecalc
              refine wp_join0 (fun mj' => ∃ (hj1 : FullHdr) (vs1 : ArrVals),
                MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 mj') ?_ ?_
              · rintro _ mj' ⟨hj1, vs1, hinv1⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hL (opp_n.toNat - (j + 1#32).toNat) (j + 1#32, ()) mj' (by grind)
                      ⟨hj1, vs1, rfl, hinv1⟩
              · intro Jj hJj
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join0 (fun mb' =>
                        (Eq (hj.At hp) ⋆ array (t := i32) hj.arena vsj.arena ⋆
                          array (t := i8) hj.values vs.values ⋆
                          array (t := i32) hj.scratch_buf scr_s ⋆
                          ArrSet hj matchRestArrs vsj ⋆ R) mb') ?_ ?_
                      · rintro _ mb' hmb'
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hret_r (j ||| 0x80000000#32)
                              (Or.inr (by rw [u32_and7fff_or8000_toNat j (by omega)]; exact hj_lt))
                              mb' hmb'
                      · intro Js_1 hJs_1
                        sym =>
                          fsteps_nogrp
                          · ftactic => framecalc
                          · ftactic => framecalc
                          · ftactic => exact ⟨hj, vs_s, hinv_s⟩
                  · ftactic =>
                      have hoj_s : opp_off.toNat + j.toNat < scr_s.length := by
                        dsimp only [scr_s]; rw [List.length_set]; omega
                      let w := scr_s[opp_off.toNat + j.toNat]'hoj_s
                      have hw_nb : (w &&& 0x80000000#32) = 0#32 := by grind
                      have hw_eq : vs.scratch_buf[opp_off.toNat + j.toNat]?.getD 0#32 = w := by
                        have := hfr_s.2 (opp_off.toNat + j.toNat) (by omega) (Or.inl (by omega))
                        rw [← this, List.getElem?_eq_getElem hoj_s, Option.getD_some]
                      have hw_mask : ScrMaskNonBinAt vs.scratch_buf opp_off.toNat opp_n.toNat
                          w.toNat :=
                        ⟨j.toNat, hj_lt, by rw [hw_eq]; exact hw_nb, by rw [hw_eq]⟩
                      refine wp_join0 (fun mj' => ∃ (hj1 : FullHdr) (vs1 : ArrVals),
                        MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 mj') ?_ ?_
                      · rintro _ mj' hmj'
                        rw [Blocks.get_here]
                        exact hJj mj' hmj'
                      · intro Jj2 hJj2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hw_bd : w.toNat < vsj.arena.length := by grind
                              have hw2_lt : w.toNat + 2 < vsj.arena.length := by grind
                              let sz := vsj.arena[w.toNat + 2]'hw2_lt
                              refine wp_join0 (fun mj' => ∃ (hj1 : FullHdr) (vs1 : ArrVals),
                                MatchLoopInv h hp opp_off opp_n vs R (j + 1#32) hj1 vs1 mj')
                                ?_ ?_
                              · rintro _ mj' hmj'
                                rw [Blocks.get_here]
                                exact hJj2 mj' hmj'
                              · intro Jj3 hJj3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hw_sz : w.toNat + 3 + sz.toNat ≤ vsj.arena.length := by
                                        grind
                                      exact match_clause_wp Γ hElim h hj hp opp_lit x y opp_off
                                        opp_n j w sz vs vsj scr_s R m_s Q X Jj3 hb hcap16 hlay
                                        hooff_le hon_le hvals_len hrel_j hlen_j hv_j hwv_j hws_j
                                        hqs_j hsc_j hfl_j hgarb_j hfr_j hj_lt hw_nb hw_mask hw2_lt
                                        rfl hw_sz (List.length_set.trans hscr_j_len) hfr_s
                                        hhidx_s (by framecalc) hQ hJj3
                                  · ftactic => exact ⟨hj, vs_s, hinv_s⟩
                          · ftactic => exact ⟨hj, vs_s, hinv_s⟩
                          · ftactic => exact ⟨hj, vs_s, hinv_s⟩
          · ftactic =>
              refine hQ 0xFFFFFFFF#32 hj vsj mj hrel_j hlen_j hv_j hwv_j hws_j
                hqs_j hsc_j hfl_j hgarb_j hfr_j hhidx_j (Or.inl rfl) ?_
              rw [arrSet_bveElim_split, hv_j]
              framecalc
      · intro J hJ
        simp only [wp_jump]
        exact hJ opp_n.toNat (0#32, ()) m0
          ⟨h, vs, rfl, Nat.zero_le _, gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
            bveFlagsRel_refl vs.values vs.flags, gateClausesMarkedGarb_refl _ vs.arena,
            scrFrame_refl vs.scratch_buf _ _, hhidx, by framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
