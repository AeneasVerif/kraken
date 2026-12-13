/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Phase 2 AST and WP Helpers for `kissat_congruence_extract_ites`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase2

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
open LeanQbe.T.Examples.Kissat.Proofs.Dense

public noncomputable abbrev phase2PushOneAst (Js_p2 : Cont [i64, .bool, i64])
    (hp : BitVec 64) (u szAnd cr32 : BitVec 32) (tk2 : BitVec 64)
    (pshOom : Arg Val .bool) (i2 : BitVec 64) (contOk : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  @Expr.call Val Cont [i32] "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool]
    (.var hp, .var u, .var szAnd, .var cr32, .imm 2, ()) (fun p_ok =>
  Expr.jnz (.var p_ok.1)
    contOk
    (qBin64 (.add i64) (.var hp) (.imm 760) fun p_oom =>
     @Expr.store Val Cont [i32] i64 (.imm 1#64) p_oom
       (Expr.jump Js_p2 (.var tk2, pshOom, .var i2, ())))) .auto

private theorem ite_arrLensOk_watchPush_of_cong {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h congExtractItesArrs vs) : ArrLensOk h watchPushArrs vs := by
  intro tag htag
  simp [watchPushArrs] at htag
  rcases htag with rfl | rfl | rfl <;> exact hl _ (by simp [congExtractItesArrs])

private theorem ite_arrLensOk_set_oom {h : FullHdr} {vs : ArrVals} (om : BitVec 64)
    (hl : ArrLensOk h congExtractItesArrs vs) :
    ArrLensOk (h.set_oom om) congExtractItesArrs vs := by
  intro tag htag; exact hl tag htag

private def Phase2StepPost (F_cur : List (List Nat)) (h : FullHdr) (vs1 : ArrVals)
    (hp om wl2 wu2 : BitVec 64) (vs2 : ArrVals) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  DenseHdrBounds (((h.set_wlen wl2).set_wusable wu2).set_oom om) ∧
  CongCapBounds (((h.set_wlen wl2).set_wusable wu2).set_oom om) ∧
  ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom om) congExtractItesArrs vs2 ∧
  DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
    vs2.arena vs2.watch_vec vs2.watch_stk ∧
  vs2.flags = vs1.flags ∧ vs2.values = vs1.values ∧ vs2.arena = vs1.arena ∧
  vs2.scratch_buf = vs1.scratch_buf ∧ vs2.tarjan_reach = vs1.tarjan_reach ∧
  vs2.work_stk1 = vs1.work_stk1 ∧ vs2.work_stk2 = vs1.work_stk2 ∧
  (Eq ((((h.set_wlen wl2).set_wusable wu2).set_oom om).toBytes.At hp) ⋆
    ArrSet (((h.set_wlen wl2).set_wusable wu2).set_oom om) congExtractItesArrs vs2 ⋆ R) m'

private theorem phase2PushOne_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Js_p2 : Cont [i64, .bool, i64]} {contOk : Expr Val Cont [i32]}
    {F_cur : List (List Nat)} {h : FullHdr} {vs1 : ArrVals}
    {hp wl1 wu1 om1 tk2 i2 : BitVec 64} {u szAnd cr32 : BitVec 32}
    {pshOut : Bool} {pshOom : Arg Val .bool} {R : Mem 64 → Prop} {m : Mem 64}
    (hpsh_eq : pshOom = .var pshOut ∨ (pshOom = .imm true ∧ pshOut = true))
    (hdb1 : DenseHdrBounds (((h.set_wlen wl1).set_wusable wu1).set_oom om1))
    (hcb1 : CongCapBounds (((h.set_wlen wl1).set_wusable wu1).set_oom om1))
    (hl1 : ArrLensOk (((h.set_wlen wl1).set_wusable wu1).set_oom om1) congExtractItesArrs vs1)
    (hdw1 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl1.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk)
    (hu_lt : u.toNat < 2 * h.cur_vars.toNat)
    (hsz_lo : 3 ≤ szAnd.toNat) (hsz_mask : szAnd &&& 2147483648#32 = 0#32)
    (hcr_lt31 : cr32.toNat < 2 ^ 31)
    (hcr_mem : cr32.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat)
    (hm : (Eq ((((h.set_wlen wl1).set_wusable wu1).set_oom om1).toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl1).set_wusable wu1).set_oom om1) congExtractItesArrs vs1 ⋆ R) m)
    (hOk : ∀ (wl2 wu2 : BitVec 64) (vs2 : ArrVals) (m' : Mem 64),
      Phase2StepPost F_cur h vs1 hp om1 wl2 wu2 vs2 R m' → wp Γ Q X contOk m')
    (hOom : ∀ (wl2 wu2 : BitVec 64) (vs2 : ArrVals) (m' : Mem 64),
      Phase2StepPost F_cur h vs1 hp 1#64 wl2 wu2 vs2 R m' → Js_p2 (tk2, pshOut, i2, ()) m') :
    wp Γ Q X (phase2PushOneAst Js_p2 hp u szAnd cr32 tk2 pshOom i2 contOk) m := by
  let h1 := ((h.set_wlen wl1).set_wusable wu1).set_oom om1
  have hwb1 : WatchHdrBounds h1 := ite_watchHdrBounds_of_dense hdb1
  have hl1_wp : ArrLensOk h1 watchPushArrs vs1 := ite_arrLensOk_watchPush_of_cong hl1
  have hm_split : (Eq (h1.toBytes.At hp) ⋆ ArrSet h1 watchPushArrs vs1 ⋆
      ((array (t := i32) h1.flags vs1.flags ⋆ array (t := i8) h1.values vs1.values ⋆
        array (t := i32) h1.arena vs1.arena ⋆ array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
        array (t := i32) h1.tarjan_reach vs1.tarjan_reach ⋆
        array (t := i32) h1.work_stk1 vs1.work_stk1 ⋆
        array (t := i32) h1.work_stk2 vs1.work_stk2) ⋆ R)) m := by
    rw [ite_arrSet_push_split] at hm; framecalc
  have hsz_ne : szAnd ≠ 4294967295#32 := by
    intro heq; rw [heq] at hsz_mask; revert hsz_mask; decide
  have hcr_ne : cr32 ≠ 4294967295#32 := by
    intro heq; rw [heq] at hcr_lt31; revert hcr_lt31; decide
  dsimp only [phase2PushOneAst]
  refine wp_call_of_spec _ _
    (hPush (hp, u, szAnd, cr32, 2#32, ()) m _ X
      ⟨h1, vs1, _, hwb1, hl1_wp, hdw1.1, fun h_ => False.elim (by simp at h_),
        fun _ => ⟨hsz_ne, hcr_ne⟩, hm_split, fun ok wv2 ws2 wr2 wl2 wu2 m' => ?_⟩)
  intro h'_p vs'_p hwbp hlp hslp hoth hok hoom hm'
  dsimp only [h'_p, vs'_p, h1] at hwbp hlp hslp hm'
  rw [ite_hdr_set_push] at hwbp hlp hslp hm'
  let h2 := ((h.set_wlen wl2).set_wusable wu2).set_oom om1
  let vs2 := ((vs1.set .watch_vec wv2).set .watch_stk ws2).set .wsort wr2
  have hdb2 : DenseHdrBounds h2 := by
    have := ite_denseHdrBounds_of_push hdb1 (wl := wl2) (wu := wu2)
    rw [ite_hdr_set_push] at this; exact this hwbp
  have hcb2 : CongCapBounds h2 :=
    ite_congCapBounds_set wl2 wu2 om1 ⟨hcb1.scratch_cap_lt, hcb1.red_cap_lt⟩
  have hl2 : ArrLensOk h2 congExtractItesArrs vs2 := by
    have := ite_arrLensOk_set_push hl1 (wl := wl2) (wu := wu2) (wv := wv2) (ws := ws2) (wr := wr2)
    rw [ite_hdr_set_push] at this; exact this hlp
  have hrest_eq :
      array (t := i32) h1.flags vs1.flags ⋆ array (t := i8) h1.values vs1.values ⋆
        array (t := i32) h1.arena vs1.arena ⋆ array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
        array (t := i32) h1.tarjan_reach vs1.tarjan_reach ⋆
        array (t := i32) h1.work_stk1 vs1.work_stk1 ⋆
        array (t := i32) h1.work_stk2 vs1.work_stk2 =
      array (t := i32) h2.flags vs2.flags ⋆ array (t := i8) h2.values vs2.values ⋆
        array (t := i32) h2.arena vs2.arena ⋆ array (t := i32) h2.scratch_buf vs2.scratch_buf ⋆
        array (t := i32) h2.tarjan_reach vs2.tarjan_reach ⋆
        array (t := i32) h2.work_stk1 vs2.work_stk1 ⋆
        array (t := i32) h2.work_stk2 vs2.work_stk2 := by
    have hc1 := ite_push_rest_congr (ite_hdr_cfgEq_set h wl1 wu1 om1) vs1
    have hc2 := ite_push_rest_congr (ite_hdr_cfgEq_set h wl2 wu2 om1) vs1
    exact hc1.trans hc2.symm
  have hm2 : (Eq (h2.toBytes.At hp) ⋆ ArrSet h2 congExtractItesArrs vs2 ⋆ R) m' := by
    change (Eq (h2.toBytes.At hp) ⋆ ArrSet h2 watchPushArrs vs2 ⋆
      ((array (t := i32) h1.flags vs1.flags ⋆ array (t := i8) h1.values vs1.values ⋆
        array (t := i32) h1.arena vs1.arena ⋆ array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
        array (t := i32) h1.tarjan_reach vs1.tarjan_reach ⋆
        array (t := i32) h1.work_stk1 vs1.work_stk1 ⋆
        array (t := i32) h1.work_stk2 vs1.work_stk2) ⋆ R)) m' at hm'
    rw [hrest_eq] at hm'
    rw [ite_arrSet_push_split]
    framecalc
  cases ok
  · have ⟨hf_l, _⟩ := hoom rfl
    have hdw2 := ite_denseWatchesInv_push_false hdw1 hslp hoth (fun _ => hf_l hu_lt)
    rcases hpsh_eq with rfl | ⟨rfl, rfl⟩
    · sym =>
        fsteps_nogrp
        ftactic =>
          refine hOom wl2 wu2 vs2 _
            ⟨ite_denseHdrBounds_set_oom
                (h := ((h.set_wlen wl2).set_wusable wu2).set_oom om1) 1#64 hdb2,
              ite_congCapBounds_set wl2 wu2 1#64 ⟨hcb1.scratch_cap_lt, hcb1.red_cap_lt⟩,
              ite_arrLensOk_set_oom 1#64
                (show ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom om1)
                  congExtractItesArrs vs2 from hl2),
              hdw2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          change (Eq ((h2.set_oom 1#64).toBytes.At hp) ⋆ ArrSet h2 congExtractItesArrs vs2 ⋆ R) _
          framecalc
    · sym =>
        fsteps_nogrp
        ftactic =>
          refine hOom wl2 wu2 vs2 _
            ⟨ite_denseHdrBounds_set_oom
                (h := ((h.set_wlen wl2).set_wusable wu2).set_oom om1) 1#64 hdb2,
              ite_congCapBounds_set wl2 wu2 1#64 ⟨hcb1.scratch_cap_lt, hcb1.red_cap_lt⟩,
              ite_arrLensOk_set_oom 1#64
                (show ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom om1)
                  congExtractItesArrs vs2 from hl2),
              hdw2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          change (Eq ((h2.set_oom 1#64).toBytes.At hp) ⋆ ArrSet h2 congExtractItesArrs vs2 ⋆ R) _
          framecalc
  · have ⟨_, _, hsz2, hpref2, hw0, hw1⟩ := hok rfl
    have hdw2 := ite_denseWatchesInv_push_true hdw1 hslp hoth hu_lt hsz2 hpref2
      hw0 (hw1 rfl) hsz_mask hsz_lo hcr_lt31 hcr_mem
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hOk wl2 wu2 vs2 m'
          ⟨hdb2, hcb2, hl2, hdw2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm2⟩

public noncomputable abbrev phase2ThreshAst (trPtr : BitVec 64) (u : BitVec 32)
    (acc : Arg Val i32)
    (cont : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun _Js => Blocks.cons (fun p => cont p.1) Blocks.nil)
    fun Js =>
    qZ32 (.var u) fun p1 => qBin64 (.mul i64) p1 (.imm 4) fun p2 =>
    qBin64 (.add i64) (.var trPtr) p2 fun p3 =>
    Expr.load i32 p3 fun ld =>
    qC32 .ugt (.var ld) (.imm 1) fun c1 =>
    Expr.jnz c1
      (qBin32 (.xor i32) (.var u) (.imm 1) fun ux =>
       qZ32 ux fun p5 => qBin64 (.mul i64) p5 (.imm 4) fun p6 =>
       qBin64 (.add i64) (.var trPtr) p6 fun p7 =>
       Expr.load i32 p7 fun ld2 =>
       qC32 .ugt (.var ld2) (.imm 1) fun c2 =>
       Expr.jnz c2
         (qBin32 (.add i32) acc (.imm 1) fun p9 => Expr.jump Js.1 (p9, ()))
         (Expr.jump Js.1 (acc, ())))
      (Expr.jump Js.1 (acc, ()))

private theorem phase2Thresh_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {cont : BitVec 32 → Expr Val Cont [i32]}
    {cv mv : Nat} {trPtr : BitVec 64} {u accVal : BitVec 32} {acc : Arg Val i32}
    {tr1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hacc : acc = .var accVal ∨ (acc = .imm 0 ∧ accVal = 0#32))
    (hcv_mv : cv ≤ mv) (_h2mv30 : 2 * mv < 2 ^ 30) (hu_lt : u.toNat < 2 * cv)
    (htr_len : tr1.length = 2 * mv) (hm : (array (t := i32) trPtr tr1 ⋆ R) m)
    (hcont : ∀ t : BitVec 32, wp Γ Q X (cont t) m) :
    wp Γ Q X (phase2ThreshAst trPtr u acc cont) m := by
  have hu1_lt : (u ^^^ 1#32).toNat < 2 * cv := by
    rw [cg_bv32_xor1_eq_litNeg]; exact litNeg_lt hu_lt
  have hu_len : u.toNat < tr1.length := by omega
  have hu1_len : (u ^^^ 1#32).toNat < tr1.length := by omega
  dsimp only [phase2ThreshAst]
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun t => (t, ()))
    (fun _ m' => m' = m)
    (fun _ t m' hm' => by subst hm'; rw [Blocks.get_here]; exact hcont t) ?_
  intro Js hJs
  rcases hacc with rfl | ⟨rfl, rfl⟩
  · sym =>
      fsteps_nogrp
      all_goals ftactic => rfl
  · sym =>
      fsteps_nogrp
      all_goals ftactic => rfl

public noncomputable abbrev phase2PushAst (Jstep : Cont [i64, .bool])
    (Js_p2 : Cont [i64, .bool, i64])
    (hp trPtr : BitVec 64) (u0 u1 u2 sz cr32 : BitVec 32)
    (tk2 : BitVec 64) (psh2 : Bool) (i2 : BitVec 64) : Expr Val Cont [i32] :=
  phase2ThreshAst trPtr u0 (.imm 0) fun t1 =>
  phase2ThreshAst trPtr u1 (.var t1) fun t2 =>
  phase2ThreshAst trPtr u2 (.var t2) fun t3 =>
  Expr.group (sig := [[i64, .bool]])
    (fun _Js => Blocks.cons (fun p => Expr.jump Jstep (.var p.1, .var p.2.1, ())) Blocks.nil)
    fun Js =>
    qC32 .uge (.var t3) (.imm 2) fun c_ge2 =>
    Expr.jnz c_ge2
      (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                   args := (.var sz, .imm 2147483647, ()) } fun p_sz =>
       phase2PushOneAst Js_p2 hp u0 p_sz.1 cr32 tk2 (.var psh2) i2
         (phase2PushOneAst Js_p2 hp u1 p_sz.1 cr32 tk2 (.imm true) i2
           (phase2PushOneAst Js_p2 hp u2 p_sz.1 cr32 tk2 (.imm true) i2
             (qBin64 (.add i64) (.var tk2) (.imm 3) fun tk3 =>
              Expr.jump Js.1 (tk3, .imm true, ())))))
      (Expr.jump Js.1 (.var tk2, .var psh2, ()))

private theorem phase2Push_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jstep : Cont [i64, .bool]} {Js_p2 : Cont [i64, .bool, i64]}
    {F_cur : List (List Nat)} {h : FullHdr} {vs1 : ArrVals}
    {hp wl1 wu1 om1 tk2 i2 : BitVec 64} {u0 u1 u2 sz cr32 : BitVec 32} {psh2 : Bool}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdb1 : DenseHdrBounds (((h.set_wlen wl1).set_wusable wu1).set_oom om1))
    (hcb1 : CongCapBounds (((h.set_wlen wl1).set_wusable wu1).set_oom om1))
    (hl1 : ArrLensOk (((h.set_wlen wl1).set_wusable wu1).set_oom om1) congExtractItesArrs vs1)
    (hdw1 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl1.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena)
    (hcr_mem : cr32.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs1.arena cr32.toNat = false)
    (hsz_eq : sz = vs1.arena[cr32.toNat + 2]?.getD 0#32)
    (hu0 : u0.toNat < 2 * h.cur_vars.toNat)
    (hu1 : u1.toNat < 2 * h.cur_vars.toNat)
    (hu2 : u2.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq ((((h.set_wlen wl1).set_wusable wu1).set_oom om1).toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl1).set_wusable wu1).set_oom om1) congExtractItesArrs vs1 ⋆ R) m)
    (hJstep : ∀ (wl2 wu2 : BitVec 64) (vs2 : ArrVals) (tk' : BitVec 64) (psh' : Bool)
        (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl2).set_wusable wu2).set_oom om1) →
      CongCapBounds (((h.set_wlen wl2).set_wusable wu2).set_oom om1) →
      ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom om1) congExtractItesArrs vs2 →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
        vs2.arena vs2.watch_vec vs2.watch_stk →
      vs2.flags = vs1.flags → vs2.values = vs1.values → vs2.arena = vs1.arena →
      vs2.scratch_buf = vs1.scratch_buf → vs2.tarjan_reach = vs1.tarjan_reach →
      vs2.work_stk1 = vs1.work_stk1 → vs2.work_stk2 = vs1.work_stk2 →
      (Eq ((((h.set_wlen wl2).set_wusable wu2).set_oom om1).toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl2).set_wusable wu2).set_oom om1) congExtractItesArrs vs2 ⋆ R) m' →
      Jstep (tk', psh', ()) m')
    (hOom : ∀ (wl2 wu2 : BitVec 64) (vs2 : ArrVals) (psh' : Bool) (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) →
      CongCapBounds (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) →
      ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) congExtractItesArrs vs2 →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
        vs2.arena vs2.watch_vec vs2.watch_stk →
      vs2.flags = vs1.flags → vs2.values = vs1.values → vs2.arena = vs1.arena →
      vs2.scratch_buf = vs1.scratch_buf → vs2.tarjan_reach = vs1.tarjan_reach →
      vs2.work_stk1 = vs1.work_stk1 → vs2.work_stk2 = vs1.work_stk2 →
      (Eq ((((h.set_wlen wl2).set_wusable wu2).set_oom 1#64).toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) congExtractItesArrs vs2 ⋆ R) m' →
      Js_p2 (tk2, psh', i2, ()) m') :
    wp Γ Q X (phase2PushAst Jstep Js_p2 hp h.tarjan_reach u0 u1 u2 sz cr32 tk2 psh2 i2) m := by
  let h1 := ((h.set_wlen wl1).set_wusable wu1).set_oom om1
  have ⟨_, _, _, h2mv30, _, hac29, _, _⟩ := ite_dimacs_bounds hdb1 hcb1
  have ⟨_, _, _, hcv_le, hal_le, _, _, _⟩ := hdb1
  have ⟨_, _, har_len, _, htr_len, _, _, _, _, _⟩ := ite_arrLensOk_gets hl1
  have hac29' : h.arena_cap.toNat < 2 ^ 29 := hac29
  have hal_le' : h.arena_len.toNat ≤ h.arena_cap.toNat := hal_le
  have har_len' : vs1.arena.length = h.arena_cap.toNat := har_len
  have har_facts := ite_arena_ref_facts har (by omega) (by omega) hcr_mem hng
  rcases har_facts with ⟨_, hsz3, _, _, hcr_lt31, _, hsz_cs, _, hsz_and, hsz_mask, _, _⟩
  have hsz_lo : 3 ≤ sz.toNat := by rw [hsz_eq, hsz_cs]; exact hsz3
  have hsz_and_eq : (sz &&& 2147483647#32) = sz := by rw [hsz_eq]; exact hsz_and
  have hsz_mask' : sz &&& 2147483648#32 = 0#32 := by rw [hsz_eq]; exact hsz_mask
  dsimp only [phase2PushAst]
  have hm_tr : (array (t := i32) h.tarjan_reach vs1.tarjan_reach ⋆
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h1.flags vs1.flags ⋆
        array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.arena vs1.arena ⋆
        array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
        array (t := i32) h1.watch_vec vs1.watch_vec ⋆
        array (t := i32) h1.watch_stk vs1.watch_stk ⋆
        array (t := i32) h1.wsort vs1.wsort ⋆
        array (t := i32) h1.work_stk1 vs1.work_stk1 ⋆
        array (t := i32) h1.work_stk2 vs1.work_stk2 ⋆ R)) m := by
    rw [ite_arrSet_unfold] at hm; change (Eq (h1.toBytes.At hp) ⋆ _ ⋆ R) m at hm
    change (array (t := i32) h1.tarjan_reach vs1.tarjan_reach ⋆ _) m
    framecalc
  refine phase2Thresh_wp (.inr ⟨rfl, rfl⟩) hcv_le h2mv30 hu0 htr_len hm_tr ?_
  intro t1
  refine phase2Thresh_wp (.inl rfl) hcv_le h2mv30 hu1 htr_len hm_tr ?_
  intro t2
  refine phase2Thresh_wp (.inl rfl) hcv_le h2mv30 hu2 htr_len hm_tr ?_
  intro t3
  refine wp_join_state (ts := [i64, .bool])
    (α := BitVec 64 × Bool × BitVec 64 × BitVec 64 × ArrVals)
    (fun (tk', psh', _, _, _) => (tk', psh', ()))
    (fun (tk', psh', wl2, wu2, vs2) m' =>
      let h2 := ((h.set_wlen wl2).set_wusable wu2).set_oom om1
      DenseHdrBounds h2 ∧ CongCapBounds h2 ∧ ArrLensOk h2 congExtractItesArrs vs2 ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
        vs2.arena vs2.watch_vec vs2.watch_stk ∧
      vs2.flags = vs1.flags ∧ vs2.values = vs1.values ∧ vs2.arena = vs1.arena ∧
      vs2.scratch_buf = vs1.scratch_buf ∧ vs2.tarjan_reach = vs1.tarjan_reach ∧
      vs2.work_stk1 = vs1.work_stk1 ∧ vs2.work_stk2 = vs1.work_stk2 ∧
      (Eq (h2.toBytes.At hp) ⋆ ArrSet h2 congExtractItesArrs vs2 ⋆ R) m')
    (fun _ ⟨tk', psh', wl2, wu2, vs2⟩ m' ⟨d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩ => by
      rw [Blocks.get_here]; dsimp only
      exact hJstep wl2 wu2 vs2 tk' psh' m' d1 d2 d3 d4 e1 e2 e3 e4 e5 e6 e7 dm')
    ?_
  intro Js hJs
  sym =>
    fsteps_nogrp
    · ftactic =>
        dsimp only
        rw [show (sz &&& 2147483647 : BitVec 32) = sz from hsz_and_eq]
        change wp Γ Q X (phase2PushOneAst Js_p2 hp u0 sz cr32 tk2 (.var psh2) i2 _) m
        refine phase2PushOne_wp hPush (.inl rfl) hdb1 hcb1 hl1 hdw1 hu0
          hsz_lo hsz_mask' hcr_lt31 hcr_mem hm ?_ ?_
        · rintro wl2 wu2 vs2 m2
            ⟨hdb2, hcb2, hl2, hdw2, f2_1, f2_2, f2_3, f2_4, f2_5, f2_6, f2_7, hm2⟩
          change wp Γ Q X (phase2PushOneAst Js_p2 hp u1 sz cr32 tk2 (.imm true) i2 _) m2
          refine phase2PushOne_wp hPush (.inr ⟨rfl, rfl⟩) hdb2 hcb2 hl2 hdw2 hu1
            hsz_lo hsz_mask' hcr_lt31 (by rw [f2_3]; exact hcr_mem) hm2 ?_ ?_
          · rintro wl3 wu3 vs3 m3
              ⟨hdb3, hcb3, hl3, hdw3, f3_1, f3_2, f3_3, f3_4, f3_5, f3_6, f3_7, hm3⟩
            change wp Γ Q X (phase2PushOneAst Js_p2 hp u2 sz cr32 tk2 (.imm true) i2 _) m3
            refine phase2PushOne_wp hPush (.inr ⟨rfl, rfl⟩) hdb3 hcb3 hl3 hdw3 hu2
              hsz_lo hsz_mask' hcr_lt31 (by rw [f3_3, f2_3]; exact hcr_mem) hm3 ?_ ?_
            · rintro wl4 wu4 vs4 m4
                ⟨hdb4, hcb4, hl4, hdw4, f4_1, f4_2, f4_3, f4_4, f4_5, f4_6, f4_7, hm4⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hJs (tk2 + 3#64, true, wl4, wu4, vs4) m4
                    ⟨hdb4, hcb4, hl4, hdw4, f4_1.trans (f3_1.trans f2_1),
                      f4_2.trans (f3_2.trans f2_2), f4_3.trans (f3_3.trans f2_3),
                      f4_4.trans (f3_4.trans f2_4), f4_5.trans (f3_5.trans f2_5),
                      f4_6.trans (f3_6.trans f2_6), f4_7.trans (f3_7.trans f2_7), hm4⟩
            · rintro wl4 wu4 vs4 m4
                ⟨hdb4, hcb4, hl4, hdw4, f4_1, f4_2, f4_3, f4_4, f4_5, f4_6, f4_7, hm4⟩
              exact hOom wl4 wu4 vs4 true m4 hdb4 hcb4 hl4 hdw4
                (f4_1.trans (f3_1.trans f2_1)) (f4_2.trans (f3_2.trans f2_2))
                (f4_3.trans (f3_3.trans f2_3)) (f4_4.trans (f3_4.trans f2_4))
                (f4_5.trans (f3_5.trans f2_5)) (f4_6.trans (f3_6.trans f2_6))
                (f4_7.trans (f3_7.trans f2_7)) hm4
          · rintro wl3 wu3 vs3 m3
              ⟨hdb3, hcb3, hl3, hdw3, f3_1, f3_2, f3_3, f3_4, f3_5, f3_6, f3_7, hm3⟩
            exact hOom wl3 wu3 vs3 true m3 hdb3 hcb3 hl3 hdw3
              (f3_1.trans f2_1) (f3_2.trans f2_2) (f3_3.trans f2_3)
              (f3_4.trans f2_4) (f3_5.trans f2_5) (f3_6.trans f2_6)
              (f3_7.trans f2_7) hm3
        · rintro wl2 wu2 vs2 m2
            ⟨hdb2, hcb2, hl2, hdw2, f2_1, f2_2, f2_3, f2_4, f2_5, f2_6, f2_7, hm2⟩
          exact hOom wl2 wu2 vs2 psh2 m2 hdb2 hcb2 hl2 hdw2
            f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 hm2
    · ftactic =>
        exact hJs (tk2, psh2, wl1, wu1, vs1) m
          ⟨hdb1, hcb1, hl1, hdw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

public noncomputable abbrev phase2CheckTrXorAst (trPtr : BitVec 64) (u : BitVec 32)
    (kTrue kFalse : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  qBin32 (.xor i32) (.var u) (.imm 1) fun ux =>
  qZ32 ux fun p1 => qBin64 (.mul i64) p1 (.imm 4) fun p2 =>
  qBin64 (.add i64) (.var trPtr) p2 fun p3 =>
  Expr.load i32 p3 fun ld =>
  qC32 .ugt (.var ld) (.imm 0) fun c =>
  Expr.jnz c kTrue kFalse

public noncomputable abbrev phase2DoneAst (Jp2 : Cont [i64, .bool, i64])
    (Js_p2 : Cont [i64, .bool, i64])
    (hp trPtr : BitVec 64) (u0 u1 u2 cnt sz cr32 : BitVec 32)
    (tk2 : BitVec 64) (psh2 : Bool) (i2 : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, .bool]])
    (fun _Js =>
      Blocks.cons
        (fun p =>
          qBin64 (.add i64) (.var i2) (.imm 1) fun i1 =>
          Expr.jump Jp2 (.var p.1, .var p.2.1, i1, ()))
        Blocks.nil)
    fun Js =>
    qC32 .eq (.var cnt) (.imm 3) fun c_uc =>
    Expr.jnz c_uc
      (phase2CheckTrXorAst trPtr u0
        (phase2CheckTrXorAst trPtr u1
          (phase2CheckTrXorAst trPtr u2
            (phase2PushAst Js.1 Js_p2 hp trPtr u0 u1 u2 sz cr32 tk2 psh2 i2)
            (Expr.jump Js.1 (.var tk2, .var psh2, ())))
          (Expr.jump Js.1 (.var tk2, .var psh2, ())))
        (Expr.jump Js.1 (.var tk2, .var psh2, ())))
      (Expr.jump Js.1 (.var tk2, .var psh2, ()))

private theorem phase2Done_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jp2 : Cont [i64, .bool, i64]} {Js_p2 : Cont [i64, .bool, i64]}
    {F_cur : List (List Nat)} {h : FullHdr} {vs1 : ArrVals}
    {hp wl1 wu1 om1 tk2 i2 : BitVec 64} {u0 u1 u2 cnt sz cr32 : BitVec 32} {psh2 : Bool}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdb1 : DenseHdrBounds (((h.set_wlen wl1).set_wusable wu1).set_oom om1))
    (hcb1 : CongCapBounds (((h.set_wlen wl1).set_wusable wu1).set_oom om1))
    (hl1 : ArrLensOk (((h.set_wlen wl1).set_wusable wu1).set_oom om1) congExtractItesArrs vs1)
    (hdw1 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl1.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena)
    (hcr_mem : cr32.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs1.arena cr32.toNat = false)
    (hsz_eq : sz = vs1.arena[cr32.toNat + 2]?.getD 0#32)
    (hu0 : 1 ≤ cnt.toNat → u0.toNat < 2 * h.cur_vars.toNat)
    (hu1 : 2 ≤ cnt.toNat → u1.toNat < 2 * h.cur_vars.toNat)
    (hu2 : 3 ≤ cnt.toNat → u2.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq ((((h.set_wlen wl1).set_wusable wu1).set_oom om1).toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl1).set_wusable wu1).set_oom om1) congExtractItesArrs vs1 ⋆ R) m)
    (hJp2 : ∀ (wl2 wu2 : BitVec 64) (vs2 : ArrVals) (tk' : BitVec 64) (psh' : Bool)
        (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl2).set_wusable wu2).set_oom om1) →
      CongCapBounds (((h.set_wlen wl2).set_wusable wu2).set_oom om1) →
      ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom om1) congExtractItesArrs vs2 →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
        vs2.arena vs2.watch_vec vs2.watch_stk →
      vs2.flags = vs1.flags → vs2.values = vs1.values → vs2.arena = vs1.arena →
      vs2.scratch_buf = vs1.scratch_buf → vs2.tarjan_reach = vs1.tarjan_reach →
      vs2.work_stk1 = vs1.work_stk1 → vs2.work_stk2 = vs1.work_stk2 →
      (Eq ((((h.set_wlen wl2).set_wusable wu2).set_oom om1).toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl2).set_wusable wu2).set_oom om1) congExtractItesArrs vs2 ⋆ R) m' →
      Jp2 (tk', psh', i2 + 1#64, ()) m')
    (hOom : ∀ (wl2 wu2 : BitVec 64) (vs2 : ArrVals) (psh' : Bool) (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) →
      CongCapBounds (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) →
      ArrLensOk (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) congExtractItesArrs vs2 →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
        vs2.arena vs2.watch_vec vs2.watch_stk →
      vs2.flags = vs1.flags → vs2.values = vs1.values → vs2.arena = vs1.arena →
      vs2.scratch_buf = vs1.scratch_buf → vs2.tarjan_reach = vs1.tarjan_reach →
      vs2.work_stk1 = vs1.work_stk1 → vs2.work_stk2 = vs1.work_stk2 →
      (Eq ((((h.set_wlen wl2).set_wusable wu2).set_oom 1#64).toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl2).set_wusable wu2).set_oom 1#64) congExtractItesArrs vs2 ⋆ R) m' →
      Js_p2 (tk2, psh', i2, ()) m') :
    wp Γ Q X (phase2DoneAst Jp2 Js_p2 hp h.tarjan_reach u0 u1 u2 cnt sz cr32 tk2 psh2 i2) m := by
  let h1 := ((h.set_wlen wl1).set_wusable wu1).set_oom om1
  have ⟨_, _, _, h2mv30, _, _, _, _⟩ := ite_dimacs_bounds hdb1 hcb1
  have ⟨_, _, _, hcv_le, _, _, _, _⟩ := hdb1
  have ⟨_, _, _, _, htr_len, _, _, _, _, _⟩ := ite_arrLensOk_gets hl1
  have hm_tr : (array (t := i32) h.tarjan_reach vs1.tarjan_reach ⋆
      (Eq (h1.toBytes.At hp) ⋆ array (t := i32) h1.flags vs1.flags ⋆
        array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.arena vs1.arena ⋆
        array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
        array (t := i32) h1.watch_vec vs1.watch_vec ⋆
        array (t := i32) h1.watch_stk vs1.watch_stk ⋆
        array (t := i32) h1.wsort vs1.wsort ⋆
        array (t := i32) h1.work_stk1 vs1.work_stk1 ⋆
        array (t := i32) h1.work_stk2 vs1.work_stk2 ⋆ R)) m := by
    rw [ite_arrSet_unfold] at hm; change (Eq (h1.toBytes.At hp) ⋆ _ ⋆ R) m at hm
    change (array (t := i32) h1.tarjan_reach vs1.tarjan_reach ⋆ _) m
    framecalc
  dsimp only [phase2DoneAst]
  refine wp_join_state (ts := [i64, .bool])
    (α := BitVec 64 × Bool × BitVec 64 × BitVec 64 × ArrVals)
    (fun (tk', psh', _, _, _) => (tk', psh', ()))
    (fun (tk', psh', wl2, wu2, vs2) m' =>
      let h2 := ((h.set_wlen wl2).set_wusable wu2).set_oom om1
      DenseHdrBounds h2 ∧ CongCapBounds h2 ∧ ArrLensOk h2 congExtractItesArrs vs2 ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat
        vs2.arena vs2.watch_vec vs2.watch_stk ∧
      vs2.flags = vs1.flags ∧ vs2.values = vs1.values ∧ vs2.arena = vs1.arena ∧
      vs2.scratch_buf = vs1.scratch_buf ∧ vs2.tarjan_reach = vs1.tarjan_reach ∧
      vs2.work_stk1 = vs1.work_stk1 ∧ vs2.work_stk2 = vs1.work_stk2 ∧
      (Eq (h2.toBytes.At hp) ⋆ ArrSet h2 congExtractItesArrs vs2 ⋆ R) m')
    (fun _ ⟨tk', psh', wl2, wu2, vs2⟩ m' ⟨d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩ => by
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJp2 wl2 wu2 vs2 tk' psh' m' d1 d2 d3 d4 e1 e2 e3 e4 e5 e6 e7 dm')
    ?_
  intro Jstep hJstep
  by_cases hcnt3 : cnt = 3#32
  · have hu0_lt : u0.toNat < 2 * h.cur_vars.toNat := hu0 (by rw [hcnt3]; decide)
    have hu1_lt : u1.toNat < 2 * h.cur_vars.toNat := hu1 (by rw [hcnt3]; decide)
    have hu2_lt : u2.toNat < 2 * h.cur_vars.toNat := hu2 (by rw [hcnt3]; decide)
    have hu0_x : (u0 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
      rw [cg_bv32_xor1_eq_litNeg]; exact litNeg_lt hu0_lt
    have hu1_x : (u1 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
      rw [cg_bv32_xor1_eq_litNeg]; exact litNeg_lt hu1_lt
    have hu2_x : (u2 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
      rw [cg_bv32_xor1_eq_litNeg]; exact litNeg_lt hu2_lt
    have hcv_le' : h.cur_vars.toNat ≤ h.max_vars.toNat := hcv_le
    have htr_len' : vs1.tarjan_reach.length = 2 * h.max_vars.toNat := htr_len
    have hu0x : (u0 ^^^ 1#32).toNat < vs1.tarjan_reach.length := by omega
    have hu1x : (u1 ^^^ 1#32).toNat < vs1.tarjan_reach.length := by omega
    have hu2x : (u2 ^^^ 1#32).toNat < vs1.tarjan_reach.length := by omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine phase2Push_wp hPush hdb1 hcb1 hl1 hdw1 har hcr_mem hng hsz_eq
            hu0_lt hu1_lt hu2_lt hm ?_ hOom
          intro wl2 wu2 vs2 tk' psh' m' d1 d2 d3 d4 e1 e2 e3 e4 e5 e6 e7 dm'
          exact hJstep (tk', psh', wl2, wu2, vs2) m'
            ⟨d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩
      · ftactic =>
          exact hJstep (tk2, psh2, wl1, wu1, vs1) m
            ⟨hdb1, hcb1, hl1, hdw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩
      · ftactic =>
          exact hJstep (tk2, psh2, wl1, wu1, vs1) m
            ⟨hdb1, hcb1, hl1, hdw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩
      · ftactic =>
          exact hJstep (tk2, psh2, wl1, wu1, vs1) m
            ⟨hdb1, hcb1, hl1, hdw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        exact hJstep (tk2, psh2, wl1, wu1, vs1) m
          ⟨hdb1, hcb1, hl1, hdw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

public noncomputable abbrev phase2ScanAst
    (doneCont : Tup Val [i32, i32, i32, i32, i32] → Expr Val Cont [i32])
    (arPtr valPtr : BitVec 64) (cr32 sz : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32, i32, i32]])
    (fun Jps =>
      Blocks.cons
        (fun p =>
          qC32 .ult (.var p.2.2.2.2.1) (.var sz) fun c_k =>
          Expr.jnz c_k
            (qZ32 (.var cr32) fun p1 => qBin64 (.add i64) p1 (.imm 3) fun p2 =>
             qZ32 (.var p.2.2.2.2.1) fun p3 => qBin64 (.add i64) p2 p3 fun p4 =>
             qBin64 (.mul i64) p4 (.imm 4) fun p5 =>
             qBin64 (.add i64) (.var arPtr) p5 fun p6 =>
             Expr.load i32 p6 fun ld =>
             Expr.group (sig := [[i32, i32, i32, i32]])
               (fun _Js =>
                 Blocks.cons
                   (fun p_n =>
                     qBin32 (.add i32) (.var p.2.2.2.2.1) (.imm 1) fun k1 =>
                     Expr.jump Jps.1 (.var p_n.1, .var p_n.2.1, .var p_n.2.2.1,
                       .var p_n.2.2.2.1, k1, ()))
                   Blocks.nil)
               fun Js =>
               qZ32 (.var ld) fun pv => qBin64 (.add i64) (.var valPtr) pv fun pva =>
               Expr.load i8 pva fun ld1 =>
               Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (.imm 0, ()) }
                 fun pz =>
                 qSext8 (.var ld1) fun s1 => qSext8 (.var pz.1) fun s2 =>
                 qC32 .eq s1 s2 fun c0 =>
                 Expr.jnz c0
                   (Expr.group (sig := [[i32, i32, i32]])
                     (fun _Js_1 =>
                       Blocks.cons
                         (fun p_u =>
                           qBin32 (.add i32) (.var p.2.2.2.1) (.imm 1) fun cnt1 =>
                           Expr.jump Js.1 (.var p_u.1, .var p_u.2.1, .var p_u.2.2.1, cnt1, ()))
                         Blocks.nil)
                     fun Js =>
                     qC32 .eq (.var p.2.2.2.1) (.imm 0) fun cc0 =>
                     Expr.jnz cc0
                       (Expr.jump Js.1 (.var ld, .var p.2.1, .var p.2.2.1, ()))
                       (Expr.group (sig := [[i32, i32]])
                         (fun _Js_1 =>
                           Blocks.cons
                             (fun p_u2 =>
                               Expr.jump Js.1 (.var p.1, .var p_u2.1, .var p_u2.2.1, ()))
                             Blocks.nil)
                         fun Js =>
                         qC32 .eq (.var p.2.2.2.1) (.imm 1) fun cc1 =>
                         Expr.jnz cc1
                           (Expr.jump Js.1 (.var ld, .var p.2.2.1, ()))
                           (Expr.jump Js.1 (.var p.2.1, .var ld, ()))))
                   (Expr.jump Js.1 (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1, ())))
            (doneCont p))
        Blocks.nil)
    fun Jps => Expr.jump Jps.1 (.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, ())

private theorem phase2Scan_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {doneCont : Tup Val [i32, i32, i32, i32, i32] → Expr Val Cont [i32]}
    {F_cur : List (List Nat)} {cv alen : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {arPtr valPtr : BitVec 64} {cr32 sz : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (_hcv_lt : 2 * cv < 2 ^ 30) (hsz : arenaClauseSize ar cr32.toNat = sz.toNat)
    (hal_len : alen ≤ ar.length) (har29 : ar.length < 2 ^ 29) (hva_len : 2 * cv ≤ vals.length)
    (har : ArenaClausesInv F_cur cv alen ar)
    (hcr_mem : cr32.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr32.toNat = false)
    (hm : (array (t := i32) arPtr ar ⋆ array (t := i8) valPtr vals ⋆ R) m)
    (hdone : ∀ (u0 u1 u2 cnt k : BitVec 32),
      (1 ≤ cnt.toNat → u0.toNat < 2 * cv) ∧
      (2 ≤ cnt.toNat → u1.toNat < 2 * cv) ∧
      (3 ≤ cnt.toNat → u2.toNat < 2 * cv) →
      wp Γ Q X (doneCont (u0, u1, u2, cnt, k, ())) m) :
    wp Γ Q X (phase2ScanAst doneCont arPtr valPtr cr32 sz) m := by
  have ⟨_, _, _, har_bd, _, _, hsz_cs, hsz_lt31, _, _, _, hlits⟩ :=
    ite_arena_ref_facts har hal_len har29 hcr_mem hng
  have hsz_bd : sz.toNat < 2 ^ 31 := by rw [← hsz, ← hsz_cs]; exact hsz_lt31
  dsimp only [phase2ScanAst]
  refine wp_while_state (ts := [i32, i32, i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (fun (u0, u1, u2, cnt, k) => (u0, u1, u2, cnt, k, ()))
    (fun (_, _, _, _, k) => sz.toNat - k.toNat)
    (fun (u0, u1, u2, cnt, k) m' =>
      m' = m ∧ k.toNat ≤ sz.toNat ∧ cnt.toNat ≤ k.toNat ∧
      (1 ≤ cnt.toNat → u0.toNat < 2 * cv) ∧
      (2 ≤ cnt.toNat → u1.toNat < 2 * cv) ∧
      (3 ≤ cnt.toNat → u2.toNat < 2 * cv))
    ?_ ?_
  · intro Jps hJps
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJps (0#32, 0#32, 0#32, 0#32, 0#32) m ⟨rfl, Nat.zero_le _, Nat.le_refl _,
          fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  · rintro Jps ⟨u0, u1, u2, cnt, k⟩ m' ⟨hm_eq, hk_le, hcnt_le, hu0, hu1, hu2⟩ ihps
    subst m'
    rw [Blocks.get_here]; dsimp only
    by_cases hk_lt : k.toNat < sz.toNat
    · have hk_sz : k.toNat < arenaClauseSize ar cr32.toNat := by rw [hsz]; exact hk_lt
      have hidx_ar : cr32.toNat + 3 + k.toNat < ar.length := by omega
      have hlit_lt : (ar[cr32.toNat + 3 + k.toNat]'hidx_ar).toNat < 2 * cv := by
        have h := hlits k.toNat hk_sz
        rwa [List.getElem?_eq_getElem (i := cr32.toNat + 3 + k.toNat) hidx_ar,
          Option.getD_some] at h
      have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_alg
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state (ts := [i32, i32, i32, i32])
            (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
            (fun (u0', u1', u2', cnt') => (u0', u1', u2', cnt', ()))
            (fun (u0', u1', u2', cnt') m'' =>
              m'' = m ∧ cnt'.toNat ≤ k.toNat + 1 ∧
              (1 ≤ cnt'.toNat → u0'.toNat < 2 * cv) ∧
              (2 ≤ cnt'.toNat → u1'.toNat < 2 * cv) ∧
              (3 ≤ cnt'.toNat → u2'.toNat < 2 * cv))
            ?_ ?_
          · rintro _ ⟨u0', u1', u2', cnt'⟩ m'' ⟨hm'', hcnt', ha, hb, hc⟩
            subst m''
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ihps (u0', u1', u2', cnt', k + 1#32) m (by dsimp only; rw [hk1]; omega)
                  ⟨rfl, by rw [hk1]; omega, by rw [hk1]; exact hcnt', ha, hb, hc⟩
          · intro Js hJs
            have hidx_v : (ar[cr32.toNat + 3 + k.toNat]'hidx_ar).toNat < vals.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state (ts := [i32, i32, i32])
                    (α := BitVec 32 × BitVec 32 × BitVec 32)
                    (fun (u0', u1', u2') => (u0', u1', u2', ()))
                    (fun (u0', u1', u2') m'' =>
                      m'' = m ∧
                      (0 ≤ cnt.toNat → u0'.toNat < 2 * cv) ∧
                      (1 ≤ cnt.toNat → u1'.toNat < 2 * cv) ∧
                      (2 ≤ cnt.toNat → u2'.toNat < 2 * cv))
                    ?_ ?_
                  · rintro _ ⟨u0', u1', u2'⟩ m'' ⟨hm'', ha, hb, hc⟩
                    subst m''
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := by bv_alg
                        exact hJs (u0', u1', u2', cnt + 1#32) m
                          ⟨rfl, by rw [hcnt1]; omega,
                            fun _ => ha (Nat.zero_le _),
                            fun h => hb (by rw [hcnt1] at h; omega),
                            fun h => hc (by rw [hcnt1] at h; omega)⟩
                  · intro Js2 hJs2
                    have har_eq :
                        ar[cr32.toNat + k.toNat + 3]'(by omega) =
                          ar[cr32.toNat + 3 + k.toNat]'hidx_ar := by
                      congr 1; omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc0 : cnt = 0#32 := by assumption
                          rw [har_eq]
                          exact hJs2 (ar[cr32.toNat + 3 + k.toNat]'hidx_ar, u1, u2) m
                            ⟨rfl, fun _ => hlit_lt,
                              fun h => by rw [hc0] at h; simp at h,
                              fun h => by rw [hc0] at h; simp at h⟩
                      · ftactic =>
                          refine wp_join_state (ts := [i32, i32])
                            (α := BitVec 32 × BitVec 32)
                            (fun (u1', u2') => (u1', u2', ()))
                            (fun (u1', u2') m'' =>
                              m'' = m ∧
                              (1 ≤ cnt.toNat → u1'.toNat < 2 * cv) ∧
                              (2 ≤ cnt.toNat → u2'.toNat < 2 * cv))
                            ?_ ?_
                          · rintro _ ⟨u1', u2'⟩ m'' ⟨hm'', hb, hc⟩
                            subst m''
                            rw [Blocks.get_here]; dsimp only
                            have hne0 : cnt ≠ 0#32 := by assumption
                            exact hJs2 (u0, u1', u2') m
                              ⟨rfl, fun _ => hu0 (by bv_alg), hb, hc⟩
                          · intro Js3 hJs3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hc1 : cnt = 1#32 := by assumption
                                  rw [har_eq]
                                  exact hJs3 (ar[cr32.toNat + 3 + k.toNat]'hidx_ar, u2) m
                                    ⟨rfl, fun _ => hlit_lt,
                                      fun h => by rw [hc1] at h; simp at h⟩
                              · ftactic =>
                                  have hne0 : cnt ≠ 0#32 := by assumption
                                  have hne1 : cnt ≠ 1#32 := by assumption
                                  rw [har_eq]
                                  exact hJs3 (u1, ar[cr32.toNat + 3 + k.toNat]'hidx_ar) m
                                    ⟨rfl, fun _ => hu1 (by bv_alg), fun _ => hlit_lt⟩
              · ftactic => exact hJs (u0, u1, u2, cnt) m ⟨rfl, by omega, hu0, hu1, hu2⟩
    · sym =>
        fsteps_nogrp
        ftactic => exact hdone u0 u1 u2 cnt k ⟨hu0, hu1, hu2⟩

public noncomputable abbrev phase2Ast
    (cont2 : Tup Val [i64, .bool, i64] → Expr Val Cont [i32])
    (hp arPtr valPtr trPtr scrPtr tick_lim gCap64 : BitVec 64)
    (g_len : BitVec 32) (nc tk : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, .bool, i64]])
    (fun _Js =>
      Blocks.cons
        (fun p => Expr.jnz (.var p.2.1) (cont2 p) (Expr.ret (.var g_len, ())))
        Blocks.nil)
    fun Js_p2 =>
    Expr.group (sig := [[i64, .bool, i64]])
      (fun Jp2 =>
        Blocks.cons
          (fun p2 =>
            qC64 .ult (.var p2.2.2.1) (.var nc) fun c_i =>
            Expr.jnz c_i
              (qC64 .ult (.var p2.1) (.var tick_lim) fun c_tk =>
               Expr.jnz c_tk
                 (qBin64 (.add i64) (.var gCap64) (.var p2.2.2.1) fun idx64 =>
                  qBin64 (.mul i64) idx64 (.imm 4) fun off =>
                  qBin64 (.add i64) (.var scrPtr) off fun ptr =>
                  Expr.load i32 ptr fun cr32 =>
                  qZ32 (.var cr32) fun cr64 =>
                  qBin64 (.add i64) cr64 (.imm 2) fun cr2 =>
                  qBin64 (.mul i64) cr2 (.imm 4) fun off2 =>
                  qBin64 (.add i64) (.var arPtr) off2 fun ptr2 =>
                  Expr.load i32 ptr2 fun sz =>
                  phase2ScanAst
                    (fun p =>
                      phase2DoneAst Jp2.1 Js_p2.1 hp trPtr p.1 p.2.1 p.2.2.1 p.2.2.2.1
                        sz cr32 p2.1 p2.2.1 p2.2.2.1)
                    arPtr valPtr cr32 sz)
                 (Expr.jump Js_p2.1 (.var p2.1, .var p2.2.1, .var p2.2.2.1, ())))
              (Expr.jump Js_p2.1 (.var p2.1, .var p2.2.1, .var p2.2.2.1, ())))
          Blocks.nil)
      fun Jp2 => Expr.jump Jp2.1 (.var tk, .imm false, .imm 0, ())

public theorem phase2_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {cont2 : Tup Val [i64, .bool, i64] → Expr Val Cont [i32]}
    {F_cur : List (List Nat)} {h : FullHdr} {vs0 : ArrVals}
    {g_len g_cap : BitVec 32} (hp tick_lim nc tk : BitVec 64)
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hdb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractItesArrs vs0)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena)
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hnc_le : nc.toNat ≤ h.scratch_cap.toNat - g_cap.toNat)
    (hcand : CandListOk vs0.arena h.arena_len.toNat vs0.scratch_buf g_cap.toNat nc.toNat)
    (hm2 : (Eq (h.toBytes.At hp) ⋆ ArrSet h congExtractItesArrs vs0 ⋆ R) m2)
    (hRet : ∀ (wl' wu' om' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om') →
      CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om') →
      ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk →
      vs'.flags = vs0.flags → vs'.values = vs0.values → vs'.arena = vs0.arena →
      vs'.scratch_buf = vs0.scratch_buf → vs'.tarjan_reach = vs0.tarjan_reach →
      vs'.work_stk1 = vs0.work_stk1 → vs'.work_stk2 = vs0.work_stk2 →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m' →
      Q (g_len, ()) m')
    (hcont2 : ∀ (tk' i' wl' wu' om' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om') →
      CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om') →
      ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk →
      vs'.flags = vs0.flags → vs'.values = vs0.values → vs'.arena = vs0.arena →
      vs'.scratch_buf = vs0.scratch_buf → vs'.tarjan_reach = vs0.tarjan_reach →
      vs'.work_stk1 = vs0.work_stk1 → vs'.work_stk2 = vs0.work_stk2 →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m' →
      wp Γ Q X (cont2 (tk', true, i', ())) m') :
    wp Γ Q X (phase2Ast cont2 hp h.arena h.values h.tarjan_reach h.scratch_buf tick_lim
      (BitVec.setWidth 64 g_cap) g_len nc tk) m2 := by
  dsimp only [phase2Ast]
  refine wp_join_state (ts := [i64, .bool, i64])
    (α := BitVec 64 × Bool × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × ArrVals)
    (fun (tk', psh', i', _, _, _, _) => (tk', psh', i', ()))
    (fun (tk', psh', i', wl', wu', om', vs') m' =>
      let h' := ((h.set_wlen wl').set_wusable wu').set_oom om'
      DenseHdrBounds h' ∧ CongCapBounds h' ∧ ArrLensOk h' congExtractItesArrs vs' ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk ∧
      vs'.flags = vs0.flags ∧ vs'.values = vs0.values ∧ vs'.arena = vs0.arena ∧
      vs'.scratch_buf = vs0.scratch_buf ∧ vs'.tarjan_reach = vs0.tarjan_reach ∧
      vs'.work_stk1 = vs0.work_stk1 ∧ vs'.work_stk2 = vs0.work_stk2 ∧
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m')
    ?_ ?_
  · rintro _ ⟨tk', psh', i', wl', wu', om', vs'⟩ m'
      ⟨d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩
    rw [Blocks.get_here]; dsimp only
    cases psh'
    · sym =>
        fsteps_nogrp
        ftactic => exact hRet wl' wu' om' vs' m' d1 d2 d3 d4 e1 e2 e3 e4 e5 e6 e7 dm'
    · sym =>
        fsteps_nogrp
        ftactic => exact hcont2 tk' i' wl' wu' om' vs' m' d1 d2 d3 d4 e1 e2 e3 e4 e5 e6 e7 dm'
  · intro Js_p2 hJs_p2
    refine wp_while_state (ts := [i64, .bool, i64])
      (α := BitVec 64 × Bool × BitVec 64 × BitVec 64 × BitVec 64 × ArrVals)
      (fun (tk', psh', i', _, _, _) => (tk', psh', i', ()))
      (fun (_, _, i', _, _, _) => nc.toNat - i'.toNat)
      (fun (tk', psh', i', wl', wu', vs') m' =>
        let h' := ((h.set_wlen wl').set_wusable wu').set_oom h.oom
        i'.toNat ≤ nc.toNat ∧ DenseHdrBounds h' ∧ CongCapBounds h' ∧
        ArrLensOk h' congExtractItesArrs vs' ∧
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
          vs'.arena vs'.watch_vec vs'.watch_stk ∧
        vs'.flags = vs0.flags ∧ vs'.values = vs0.values ∧ vs'.arena = vs0.arena ∧
        vs'.scratch_buf = vs0.scratch_buf ∧ vs'.tarjan_reach = vs0.tarjan_reach ∧
        vs'.work_stk1 = vs0.work_stk1 ∧ vs'.work_stk2 = vs0.work_stk2 ∧
        (Eq (h'.toBytes.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m')
      ?_ ?_
    · intro Jp2 hJp2
      sym =>
        fsteps_nogrp
        ftactic =>
          have hset0 := ite_hdr_set_noop h
          refine hJp2 (tk, false, 0#64, h.wlen, h.wusable, vs0) m2
            ⟨Nat.zero_le _, ?_, ?_, ?_, hdw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
            simp only [hset0, hdb, hcb, hlen, hm2]
    · rintro Jp2 ⟨tk2, psh2, i2, wl2, wu2, vs2⟩ m'
        ⟨hi2_le, d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩ ihp2
      rw [Blocks.get_here]; dsimp only
      let h2 := ((h.set_wlen wl2).set_wusable wu2).set_oom h.oom
      have ⟨_, _, h2cv30, _, _, hac29, _, hsc28⟩ := ite_dimacs_bounds d1 d2
      have ⟨_, _, _, _, hal_le, _, _, _⟩ := d1
      have ⟨_, hva_len, har_len, hscr_len, _, _, _, _, _, _⟩ := ite_arrLensOk_gets d3
      have hm'_unfold : (Eq (h2.toBytes.At hp) ⋆ array (t := i32) h2.flags vs2.flags ⋆
          array (t := i8) h2.values vs2.values ⋆ array (t := i32) h2.arena vs2.arena ⋆
          array (t := i32) h2.scratch_buf vs2.scratch_buf ⋆
          array (t := i32) h2.tarjan_reach vs2.tarjan_reach ⋆
          array (t := i32) h2.watch_vec vs2.watch_vec ⋆
          array (t := i32) h2.watch_stk vs2.watch_stk ⋆
          array (t := i32) h2.wsort vs2.wsort ⋆
          array (t := i32) h2.work_stk1 vs2.work_stk1 ⋆
          array (t := i32) h2.work_stk2 vs2.work_stk2 ⋆ R) m' := by
        rw [ite_arrSet_unfold] at dm'; framecalc
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi2_lt : i2.toNat < nc.toNat := by assumption
            have hidx_nat : (BitVec.setWidth 64 g_cap + i2).toNat =
                g_cap.toNat + i2.toNat := by bv_alg
            have hscr_len' : vs2.scratch_buf.length = h.scratch_cap.toNat := hscr_len
            have hidx_len : (BitVec.setWidth 64 g_cap + i2).toNat < vs2.scratch_buf.length := by
              omega
            obtain ⟨cr32, hcr_scr, hcr_mem, hng⟩ := hcand i2.toNat hi2_lt
            have hcr_scr2 : vs2.scratch_buf[g_cap.toNat + i2.toNat]? = some cr32 := by
              rw [e4]; exact hcr_scr
            have hcr_eq : vs2.scratch_buf[g_cap.toNat + i2.toNat]'(by omega) = cr32 :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hcr_scr2)
            have har_vs2 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs2.arena := by
              rw [e3]; exact har
            have hcr_mem' : cr32.toNat ∈ arenaClauseRefs vs2.arena h.arena_len.toNat := by
              rw [e3]; exact hcr_mem
            have hng' : arenaClauseGarb vs2.arena cr32.toNat = false := by
              rw [e3]; exact hng
            have hwf := har_vs2.refs_wf cr32.toNat hcr_mem'
            have har_len' : vs2.arena.length = h.arena_cap.toNat := har_len
            have hal_le' : h.arena_len.toNat ≤ h.arena_cap.toNat := hal_le
            have hac29' : h.arena_cap.toNat < 2 ^ 29 := hac29
            have hcr2 : cr32.toNat + 2 < vs2.arena.length := by omega
            have hm'_scr : (array (t := i32) h.scratch_buf vs2.scratch_buf ⋆
                array (t := i32) h.arena vs2.arena ⋆
                array (t := i8) h.values vs2.values ⋆
                (Eq (h2.toBytes.At hp) ⋆ array (t := i32) h2.flags vs2.flags ⋆
                  array (t := i32) h2.tarjan_reach vs2.tarjan_reach ⋆
                  array (t := i32) h2.watch_vec vs2.watch_vec ⋆
                  array (t := i32) h2.watch_stk vs2.watch_stk ⋆
                  array (t := i32) h2.wsort vs2.wsort ⋆
                  array (t := i32) h2.work_stk1 vs2.work_stk1 ⋆
                  array (t := i32) h2.work_stk2 vs2.work_stk2 ⋆ R)) m' := by
              framecalc
            clear hm'_unfold
            sym =>
              fsteps_nogrp
              ftactic =>
                have hcr_eq' : vs2.scratch_buf[i2.toNat + g_cap.toNat]'(by omega) = cr32 := by
                  rw [← hcr_eq]
                  congr 1
                  omega
                simp only [hcr_eq']
                have hsz_eq : vs2.arena[cr32.toNat + 2]'hcr2 =
                    vs2.arena[cr32.toNat + 2]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem (i := cr32.toNat + 2) hcr2,
                    Option.getD_some]
                have hcv_le' : h.cur_vars.toNat ≤ h.max_vars.toNat := d1.cur_vars_le
                have hva_len' : vs2.values.length = 2 * h.max_vars.toNat := hva_len
                have hal_vs2 : h.arena_len.toNat ≤ vs2.arena.length := by omega
                have har29_vs2 : vs2.arena.length < 2 ^ 29 := by omega
                have hva_vs2 : 2 * h.cur_vars.toNat ≤ vs2.values.length := by omega
                refine phase2Scan_wp (ar := vs2.arena) (vals := vs2.values) h2cv30 ?_
                  hal_vs2 har29_vs2 hva_vs2 har_vs2 hcr_mem' hng' (by framecalc) ?_
                · rw [arenaClauseSize, hsz_eq]
                · intro u0 u1 u2 cnt k ⟨hu0, hu1, hu2⟩
                  refine phase2Done_wp hPush d1 d2 d3 d4 har_vs2 hcr_mem' hng' hsz_eq
                    hu0 hu1 hu2 dm' ?_ ?_
                  · intro wl3 wu3 vs3 tk' psh' m3 dd1 dd2 dd3 dd4 f1 f2 f3 f4 f5 f6 f7 dm3
                    have hi1 : (i2 + 1#64).toNat = i2.toNat + 1 := by bv_alg
                    exact ihp2 (tk', psh', i2 + 1#64, wl3, wu3, vs3) m3
                      (by dsimp only; rw [hi1]; omega)
                      ⟨by rw [hi1]; omega, dd1, dd2, dd3, dd4, f1.trans e1, f2.trans e2,
                        f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7, dm3⟩
                  · intro wl3 wu3 vs3 psh' m3 dd1 dd2 dd3 dd4 f1 f2 f3 f4 f5 f6 f7 dm3
                    exact hJs_p2 (tk2, psh', i2, wl3, wu3, 1#64, vs3) m3
                      ⟨dd1, dd2, dd3, dd4, f1.trans e1, f2.trans e2, f3.trans e3,
                        f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7, dm3⟩
        · ftactic =>
            exact hJs_p2 (tk2, psh2, i2, wl2, wu2, h.oom, vs2) m'
              ⟨d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩
        · ftactic =>
            exact hJs_p2 (tk2, psh2, i2, wl2, wu2, h.oom, vs2) m'
              ⟨d1, d2, d3, d4, e1, e2, e3, e4, e5, e6, e7, dm'⟩

public theorem ite_arrLensOk_set_scr_tr {h : FullHdr} {vs : ArrVals} {scr tr : List (BitVec 32)}
    (hl : ArrLensOk h congExtractItesArrs vs)
    (hscr : scr.length = h.scratch_cap.toNat) (htr : tr.length = 2 * h.max_vars.toNat) :
    ArrLensOk h congExtractItesArrs ((vs.set .scratch_buf scr).set .tarjan_reach tr) := by
  intro tag htag
  simp [congExtractItesArrs] at htag
  rcases htag with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hl .flags (by simp [congExtractItesArrs])
  · exact hl .values (by simp [congExtractItesArrs])
  · exact hl .arena (by simp [congExtractItesArrs])
  · exact hscr
  · exact htr
  · exact hl .watch_vec (by simp [congExtractItesArrs])
  · exact hl .watch_stk (by simp [congExtractItesArrs])
  · exact hl .wsort (by simp [congExtractItesArrs])
  · exact hl .work_stk1 (by simp [congExtractItesArrs])
  · exact hl .work_stk2 (by simp [congExtractItesArrs])
end LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase2
