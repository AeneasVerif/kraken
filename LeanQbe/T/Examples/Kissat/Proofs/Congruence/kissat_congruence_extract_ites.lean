/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_copy_condbin
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge_condeq
import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase3
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase4
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_congruence_extract_ites`
(`Proofs.Congruence.kissat_congruence_extract_ites`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase2
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase3
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase4
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private noncomputable abbrev phase0Ast (hp : BitVec 64) (g_len g_cap : BitVec 32)
    (tick_lim : BitVec 64)
    (cont0 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  qBin64 (.add i64) (.var hp) (.imm 776) fun p_cv =>
  Expr.load i64 p_cv fun cv =>
  qBin64 (.add i64) (.var hp) (.imm 768) fun p_mv =>
  Expr.load i64 p_mv fun mv =>
  qC32 .ugt (.var g_len) (.var g_cap) fun c0 =>
  Expr.jnz c0 (Expr.ret (.var g_len, ()))
    (qZ32 (.var g_cap) fun gc64 =>
     qBin64 (.add i64) (.var hp) (.imm 928) fun p_sc =>
     Expr.load i64 p_sc fun sc =>
     qC64 .ugt gc64 (.var sc) fun c1 =>
     Expr.jnz c1 (Expr.ret (.var g_len, ()))
       (qC64 .ult (.var cv) (.imm 3) fun c2 =>
        Expr.jnz c2 (Expr.ret (.var g_len, ()))
          (qC64 .ugt (.var cv) (.var mv) fun c3 =>
           Expr.jnz c3 (Expr.ret (.var g_len, ()))
             (qC64 .eq (.var tick_lim) (.imm 0) fun c4 =>
              Expr.jnz c4 (Expr.ret (.var g_len, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                             args := (.var cv, .imm 1, ()) } fun p_nl =>
                 qBin64 (.add i64) (.var hp) (.imm 800) fun p_fl =>
                 Expr.load i64 p_fl fun flPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 64) fun p_val =>
                 Expr.load i64 p_val fun valPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 112) fun p_ar =>
                 Expr.load i64 p_ar fun arPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 920) fun p_scr =>
                 Expr.load i64 p_scr fun scrPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 872) fun p_tr =>
                 Expr.load i64 p_tr fun trPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 104) fun p_wv =>
                 Expr.load i64 p_wv fun wvPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 408) fun p_ws =>
                 Expr.load i64 p_ws fun wsortPtr =>
                 qBin64 (.add i64) (.var hp) (.imm 848) fun p_k1 =>
                 Expr.load i64 p_k1 fun wk1Ptr =>
                 qBin64 (.add i64) (.var hp) (.imm 856) fun p_k2 =>
                 Expr.load i64 p_k2 fun wk2Ptr =>
                 Expr.group (sig := [[i64]])
                   (fun Js =>
                     Blocks.cons
                       (fun p =>
                         qC64 .ult (.var p.1) (.var p_nl.1) fun c_li =>
                         Expr.jnz c_li
                           (qBin64 (.mul i64) (.var p.1) (.imm 4) fun off =>
                            qBin64 (.add i64) (.var trPtr) off fun ptr =>
                            Expr.store (t := i32) (.imm 0) ptr
                              (qBin64 (.add i64) (.var p.1) (.imm 1) fun li1 =>
                               Expr.jump Js.1 (li1, ())))
                           (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                        args := (.var g_cap, ()) } fun p_toff =>
                            qBin64 (.add i64) (.var hp) (.imm 928) fun p_sc2 =>
                            Expr.load i64 p_sc2 fun sc2 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                         args := (.var sc2, .var p_toff.1, ()) } fun p_tmax =>
                            cont0 cv mv p_nl.1 flPtr valPtr arPtr scrPtr trPtr wvPtr
                              wsortPtr wk1Ptr wk2Ptr p_toff.1 p_tmax.1))
                       Blocks.nil)
                   fun Js => Expr.jump Js.1 (.imm 0, ()))))))

private theorem phase12_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {cont2 : Tup Val [i64, .bool, i64] → Expr Val Cont [i32]}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {g_len g_cap : BitVec 32} (hp tick_lim : BitVec 64)
    {tr1 : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hdb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractItesArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hmws : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hdm : ¬h.dense_mode = 0#64)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat)
    (htr1 : tr1.length = 2 * h.max_vars.toNat)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hm1 : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i32) h.tarjan_reach tr1 ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 32) (wlen' wu' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
      DenseHdrBounds h' → ArrLensOk h' congExtractItesArrs vs' →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs'.arena vs'.watch_vec vs'.watch_stk →
      vs'.flags = vs.flags → vs'.values = vs.values → vs'.arena = vs.arena →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m' → Q (ret, ()) m')
    (hCont : ∀ (tk' i' wl' wu' om' : BitVec 64) (vs' : ArrVals)
        (scr1 : List (BitVec 32)) (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om') →
      CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om') →
      ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk →
      vs'.flags = vs.flags → vs'.values = vs.values → vs'.arena = vs.arena →
      vs'.scratch_buf = scr1 →
      (∀ idx < g_len.toNat, scr1[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr1 g_len.toNat 0 →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m' →
      wp Γ Q X (cont2 (tk', true, i', ())) m') :
    wp Γ Q X
      (phase1Ast
        (fun p => phase2Ast cont2 hp h.arena h.values h.tarjan_reach h.scratch_buf tick_lim
          (BitVec.setWidth 64 g_cap) g_len p.1 p.2.1)
        hp h.arena h.values h.tarjan_reach h.scratch_buf tick_lim
        (BitVec.setWidth 64 g_cap) (h.scratch_cap - BitVec.setWidth 64 g_cap)) m1 := by
  refine phase1_wp hNext hp tick_lim hdb hcb hlen har hgcap_le hglen_le htr1 hseq0
    (R := array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R)
    (by framecalc) ?_
  intro nc tk _cr tr2 scr1 m2 htr2 hscr2 hnc_le hcand hpref hseq hm2
  dsimp only
  let vs1 := (vs.set .scratch_buf scr1).set .tarjan_reach tr2
  have hlen1 : ArrLensOk h congExtractItesArrs vs1 :=
    ite_arrLensOk_set_scr_tr hlen hscr2 htr2
  have hdw1 := ite_modeWatchesInv_of_dense hdm hmws
  have hfl1 : vs1.flags = vs.flags := rfl
  have hva1 : vs1.values = vs.values := rfl
  have har1 : vs1.arena = vs.arena := rfl
  have hsc1 : vs1.scratch_buf = scr1 := rfl
  have htr1' : vs1.tarjan_reach = tr2 := rfl
  have hwv1 : vs1.watch_vec = vs.watch_vec := rfl
  have hws1 : vs1.watch_stk = vs.watch_stk := rfl
  have hwr1 : vs1.wsort = vs.wsort := rfl
  have hk1_1 : vs1.work_stk1 = vs.work_stk1 := rfl
  have hk2_1 : vs1.work_stk2 = vs.work_stk2 := rfl
  have hm2_as : (Eq (h.toBytes.At hp) ⋆ ArrSet h congExtractItesArrs vs1 ⋆ R) m2 := by
    rw [ite_arrSet_unfold, hfl1, hva1, har1, hsc1, htr1', hwv1, hws1,
      hwr1, hk1_1, hk2_1]
    framecalc
  refine phase2_wp hPush hp tick_lim nc tk
    hdb hcb hlen1 har hdw1 hgcap_le hnc_le hcand hm2_as ?_ ?_
  · intro wl' wu' om' vs' m' hdb' _ hlen' hdw' e1 e2 e3 e4 _ _ _ hm'
    have hdm' : (((h.set_wlen wl').set_wusable wu').set_oom om').dense_mode ≠ 0#64 := hdm
    have hmws' := ite_denseWatchesInv_to_mode hdm' hdw'
    refine hQ g_len wl' wu' om' vs' m' hdb' hlen' hmws' (e1.trans hfl1) (e2.trans hva1)
      (e3.trans har1) (Nat.le_refl _) hglen_le
      (fun idx hidx => by rw [e4, hsc1]; exact hpref idx hidx)
      (by rw [e4, hsc1]; exact hseq) hm'
  · intro tk' i' wl' wu' om' vs' m' hdb' hcb' hlen' hdw' e1 e2 e3 e4 _ _ _ hm'
    exact hCont tk' i' wl' wu' om' vs' scr1 m' hdb' hcb' hlen' hdw'
      (e1.trans hfl1) (e2.trans hva1) (e3.trans har1) (e4.trans hsc1) hpref hseq hm'

private noncomputable def phase34Ast (hp flPtr valPtr trPtr wvPtr wsortPtr wk1Ptr wk2Ptr
    mv tick_lim cv nlits tk' : BitVec 64) (g_cap g_len : BitVec 32) : Expr Val Cont [i32] :=
  phase3Ast
    (fun p => phase4Ast hp trPtr wvPtr nlits p.2.2.1)
    flPtr valPtr trPtr wvPtr tick_lim cv g_cap tk' g_len
    (fun Js_step _Js_tk1 p p_l0 p_l1 sz0 sz1 =>
      phase3PairAst Js_step hp wsortPtr wk1Ptr wk2Ptr mv g_cap
        p_l0.1 p_l1.1 sz0 sz1 p.1 p.2.2.1 p_l0)

private theorem extract_ites_ast_eq (Γ : Env) (hp : BitVec 64) (g_len g_cap : BitVec 32)
    (tick_lim : BitVec 64) (m0 : Mem 64) (Q : Post [i32]) (X : XPost) :
    Func.wp Γ kissat_congruence_extract_ites_body (hp, g_len, g_cap, tick_lim, ()) m0 Q X =
      wp Γ Q X
        (phase0Ast hp g_len g_cap tick_lim
          (fun cv mv nlits flPtr valPtr arPtr scrPtr trPtr wvPtr wsortPtr wk1Ptr wk2Ptr
              gCap64 remCap =>
            phase1Ast
              (fun p =>
                phase2Ast
                  (fun p2 =>
                    phase34Ast hp flPtr valPtr trPtr wvPtr wsortPtr wk1Ptr wk2Ptr
                      mv tick_lim cv nlits p2.1 g_cap g_len)
                  hp arPtr valPtr trPtr scrPtr tick_lim gCap64 g_len p.1 p.2.1)
              hp arPtr valPtr trPtr scrPtr tick_lim gCap64 remCap))
        m0 := by
  unfold Func.wp kissat_congruence_extract_ites_body
  rfl

private theorem phase34_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs' : ArrVals}
    {scr1 : List (BitVec 32)} {hp tick_lim tk' wl' wu' om' : BitVec 64}
    {g_len g_cap : BitVec 32} {R : Mem 64 → Prop} {m' : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv_ge3 : 3 ≤ h.cur_vars.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (e1 : vs'.flags = vs.flags) (e2 : vs'.values = vs.values)
    (e3 : vs'.arena = vs.arena) (e4 : vs'.scratch_buf = scr1)
    (hpref : ∀ idx < g_len.toNat, scr1[idx]? = vs.scratch_buf[idx]?)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr1 g_len.toNat 0)
    (hm' : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m')
    (hQ : ∀ (ret : BitVec 32) (wlen' wu' oom' : BitVec 64) (vs3 : ArrVals) (m3 : Mem 64),
      let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
      DenseHdrBounds h' → ArrLensOk h' congExtractItesArrs vs3 →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs3.arena vs3.watch_vec vs3.watch_stk →
      vs3.flags = vs.flags → vs3.values = vs.values → vs3.arena = vs.arena →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs3.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs3.scratch_buf ret.toNat 0 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' congExtractItesArrs vs3 ⋆ R) m3 → Q (ret, ()) m3) :
    wp Γ Q X (phase34Ast hp h.flags h.values h.tarjan_reach h.watch_vec h.wsort h.work_stk1
      h.work_stk2 h.max_vars tick_lim h.cur_vars (h.cur_vars <<< 1) tk' g_cap g_len) m' := by
  have har' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena := by
    rw [e3]; exact har
  have hvs' : CongValsSound F_cur h.cur_vars.toNat vs'.values := by
    rw [e2]; exact hvs
  dsimp only [phase34Ast]
  refine phase3_wp (scr0 := vs.scratch_buf) (R := R)
    (afterCont := fun p =>
      phase4Ast hp h.tarjan_reach h.watch_vec (h.cur_vars <<< 1) p.2.2.1)
    hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen' har' hdw' hvs' hcl0
    hdm hcv_ge3 hglen_le hgcap_le
    (fun idx hidx => by rw [e4]; exact hpref idx hidx)
    (by rw [e4]; exact hseq) hm' ?_
  intro tk3 v3 gl' vs3 m3 hlen3 hfl3 hva3 har3 _ hws3' hws3'' hgl_lo hgl_hi
    hpf3 hsq3 hm3
  refine phase4_wp hdb' hlen3 ?_ hdm ?_ ?_ ?_ hgl_lo hgl_hi hpf3 hsq3 hm3 hQ
  · rw [har3, hws3', hws3'']; exact hdw'
  · rw [hfl3, e1]
  · rw [hva3, e2]
  · rw [har3, e3]

private theorem phase0_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {cont0 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {hp tick_lim : BitVec 64} {g_len g_cap : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hdb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractItesArrs vs)
    (hmws : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hglen_le : g_len.toNat ≤ g_cap.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h congExtractItesArrs vs ⋆ R) m0)
    (hQ : ∀ (ret : BitVec 32) (wlen' wu' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
      DenseHdrBounds h' → ArrLensOk h' congExtractItesArrs vs' →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs'.arena vs'.watch_vec vs'.watch_stk →
      vs'.flags = vs.flags → vs'.values = vs.values → vs'.arena = vs.arena →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m' → Q (ret, ()) m')
    (hcont0 : ∀ (tr : List (BitVec 32)) (m1 : Mem 64),
      3 ≤ h.cur_vars.toNat → tick_lim ≠ 0#64 → tr.length = 2 * h.max_vars.toNat →
      (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.tarjan_reach tr ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        R) m1 →
      wp Γ Q X (cont0 h.cur_vars h.max_vars (h.cur_vars <<< 1) h.flags h.values h.arena
        h.scratch_buf h.tarjan_reach h.watch_vec h.wsort h.work_stk1 h.work_stk2
        (BitVec.setWidth 64 g_cap) (h.scratch_cap - BitVec.setWidth 64 g_cap)) m1) :
    wp Γ Q X (phase0Ast hp g_len g_cap tick_lim cont0) m0 := by
  have ⟨hmv29, hcv29, h2cv30, h2mv30, h4mv31, hac29, hwc29, hsc28⟩ :=
    ite_dimacs_bounds hdb hcb
  have hcv_le := hdb.cur_vars_le
  have hal_le := hdb.arena_len_le
  have hwl_le := hdb.wlen_le
  have ⟨hfl_len, hva_len, har_len, hsc_len, htr_len, hwv_len, hws_len,
      hwr_len, hk1_len, hk2_len⟩ := ite_arrLensOk_gets hlen
  rw [ite_arrSet_unfold] at hm0
  dsimp only [phase0Ast]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ g_len h.wlen h.wusable h.oom vs m0
          (by rw [ite_hdr_set_noop]; exact hdb)
          (by rw [ite_hdr_set_noop]; exact hlen)
          hmws rfl rfl rfl (Nat.le_refl _) hglen_le (fun _ _ => rfl) hseq0
          (by rw [ite_hdr_set_noop, ite_arrSet_unfold]; exact hm0)
    · ftactic =>
        exact hQ g_len h.wlen h.wusable h.oom vs m0
          (by rw [ite_hdr_set_noop]; exact hdb)
          (by rw [ite_hdr_set_noop]; exact hlen)
          hmws rfl rfl rfl (Nat.le_refl _) hglen_le (fun _ _ => rfl) hseq0
          (by rw [ite_hdr_set_noop, ite_arrSet_unfold]; exact hm0)
    · ftactic =>
        have hm0' :
            (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
              array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
              array (t := i32) h.scratch_buf vs.scratch_buf ⋆
              array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
              array (t := i32) h.watch_vec vs.watch_vec ⋆
              array (t := i32) h.watch_stk vs.watch_stk ⋆
              array (t := i32) h.wsort vs.wsort ⋆
              array (t := i32) h.work_stk1 vs.work_stk1 ⋆
              array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m0 := by
          framecalc
        have hcv_ge3 : 3 ≤ h.cur_vars.toNat := by
          have hnot : ¬ h.cur_vars.toNat < 3 := by assumption
          omega
        have htick_ne0 : tick_lim ≠ 0#64 := by
          have hnot : ¬ tick_lim = 0#64 := by assumption
          exact hnot
        have hlim2cv : (h.cur_vars <<< 1).toNat = 2 * h.cur_vars.toNat :=
          LeanQbe.T.bv64_shl1_toNat (by omega)
        refine wp_while_state (ts := [i64])
          (α := BitVec 64 × List (BitVec 32))
          (fun (i, _) => (i, ()))
          (fun (i, _) => 2 * h.cur_vars.toNat - i.toNat)
          (fun (i, tr) m1 =>
            i.toNat ≤ 2 * h.cur_vars.toNat ∧ tr.length = 2 * h.max_vars.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
              array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
              array (t := i32) h.scratch_buf vs.scratch_buf ⋆
              array (t := i32) h.tarjan_reach tr ⋆
              array (t := i32) h.watch_vec vs.watch_vec ⋆
              array (t := i32) h.watch_stk vs.watch_stk ⋆
              array (t := i32) h.wsort vs.wsort ⋆
              array (t := i32) h.work_stk1 vs.work_stk1 ⋆
              array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m1)
          ?_ ?_
        · intro Jw hJw
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJw (0#64, vs.tarjan_reach) m0 ⟨Nat.zero_le _, htr_len, hm0'⟩
        · rintro Jw ⟨i, tr⟩ m1 ⟨hi_le, htr1, hm1⟩ ihw
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < 2 * h.cur_vars.toNat := by assumption
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by bv_alg
                exact ihw (i + 1#64, tr.set i.toNat 0#32) _
                  (by dsimp only; rw [hi1]; omega)
                  ⟨by rw [hi1]; omega, by simp [htr1], by framecalc⟩
            · ftactic =>
                have hi_ge : ¬ i.toNat < 2 * h.cur_vars.toNat := by omega
                sym =>
                  fsteps_nogrp
                  ftactic => exact hcont0 tr m1 hcv_ge3 htick_ne0 htr1 hm1

public theorem kissat_congruence_extract_ites_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec) :
    ∀ a m Q X, congExtractItesSpec a m Q X →
      Func.wp Γ kissat_congruence_extract_ites_body a m Q X := by
  rintro ⟨hp, g_len, g_cap, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, h, vs, R, hmaxA_lo, hmaxA_hi, hdb, hcb, hlen, har, hmws, hvs,
      hcl0, hdm, hglen_le, hgcap_le, hseq0, hm0, hQ⟩
  rw [extract_ites_ast_eq]
  refine phase0_wp hdb hcb hlen hmws hglen_le hgcap_le hseq0 hm0 hQ ?_
  intro tr1 m1 hcv_ge3 _ htr1 hm1
  refine phase12_wp hNext hPush hp tick_lim hdb hcb hlen har hmws hdm
    hgcap_le hglen_le htr1 hseq0 hm1 hQ ?_
  intro tk' _ wl' wu' om' vs' scr1 m' hdb' hcb' hlen' hdw'
    e1 e2 e3 e4 hpref hseq hm'
  exact phase34_wp (X := X) (tick_lim := tick_lim) (tk' := tk')
    hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen' har hdw' hvs hcl0
    hdm hcv_ge3 hglen_le hgcap_le e1 e2 e3 e4 hpref hseq hm' hQ

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
