/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `kissat_find_ite_gate_side`
(`Proofs.Gates.kissat_find_ite_gate_side`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

/-! ## Pure Arithmetic & Abstract Frame Helpers -/

private theorem bv32_zext64_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_add1_eq {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hx

private theorem bv32_ite_add_toNat (off idx : BitVec 32)
    (hoff : off = 0#32 ∨ off = 2001#32) (hi : idx.toNat < 2001) :
    (off + idx).toNat = off.toNat + idx.toNat := by
  have hlt : off.toNat + idx.toNat < 2 ^ 32 := by
    rcases hoff with rfl | rfl
    · exact Nat.lt_trans (by show 0 + idx.toNat < 2001; omega) (by decide)
    · exact Nat.lt_trans (Nat.add_lt_add_left hi 2001) (by decide)
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

private theorem bv32_succ_of_lt {x n : BitVec 32} (hx : x.toNat < n.toNat) (hn : n.toNat ≤ 2001) :
    (x + 1#32).toNat = x.toNat + 1 ∧ (x + 1#32).toNat ≤ n.toNat ∧
    n.toNat - (x + 1#32).toNat < n.toNat - x.toNat := by
  have hx2001 : x.toNat < 2001 := Nat.lt_of_lt_of_le hx hn
  have h1 : (x + 1#32).toNat = x.toNat + 1 :=
    bv32_add1_eq (Nat.lt_trans (Nat.add_lt_add_right hx2001 1) (by decide))
  exact ⟨h1, h1.symm ▸ Nat.succ_le_of_lt hx,
    h1.symm ▸ Nat.sub_lt_sub_left hx (Nat.lt_succ_self _)⟩

private theorem bv32_of_succ_lt {x n : BitVec 32} (hle : x.toNat ≤ n.toNat)
    (hx : (x + 1#32).toNat < n.toNat) (hn : n.toNat ≤ 2001) :
    x.toNat < n.toNat ∧ (x + 1#32).toNat = x.toNat + 1 ∧ (x + 1#32).toNat ≤ n.toNat ∧
    n.toNat - (x + 1#32).toNat < n.toNat - x.toNat := by
  have hle2001 : x.toNat ≤ 2001 := Nat.le_trans hle hn
  have h1 : (x + 1#32).toNat = x.toNat + 1 :=
    bv32_add1_eq (Nat.lt_of_le_of_lt (Nat.add_le_add_right hle2001 1) (by decide))
  have hlt : x.toNat < n.toNat := by rw [h1] at hx; exact Nat.lt_trans (Nat.lt_succ_self _) hx
  exact ⟨hlt, h1, Nat.le_of_lt hx, h1.symm ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)⟩

private theorem ite_hdr_front {Hd Ar R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Ar ⋆ R) m) : (Hd ⋆ (Ar ⋆ R)) m := by framecalc

private theorem ite_box_in {Hd Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Sc ⋆ Rest) ⋆ R) m) : (Sc ⋆ (Hd ⋆ Rest ⋆ R)) m := by framecalc

private theorem ite_box_out {Hd Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sc ⋆ (Hd ⋆ Rest ⋆ R)) m) : (Hd ⋆ (Sc ⋆ Rest) ⋆ R) m := by framecalc

private def iteRestArrs : List ArrayFieldTag :=
  [.arena, .values, .flags, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

private theorem arrSet_bveElim_ite_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveElimClauseArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h iteRestArrs vs) := by
  rw [bveElimClauseArrs, iteRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem gatesBveHdrRel_scr {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h'.scratch_buf = h.scratch_buf ∧ h'.cur_vars = h.cur_vars ∧
    h'.wlen = h.wlen ∧ h'.scratch_cap = h.scratch_cap := by
  rcases hr with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

private def IteTailBox (hp : BitVec 64) (hc : FullHdr) (vsc : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hc.At hp) ⋆ ArrSet hc iteRestArrs vsc ⋆ R

private def IteState (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (np nn : BitVec 32)
    (R : Mem 64 → Prop) (hc : FullHdr) (vsc : ArrVals) (mc : Mem 64) : Prop :=
  GatesBveHdrRel h hc ∧
  ArrLensOk hc bveElimClauseArrs vsc ∧
  vsc.values = vs.values ∧
  vsc.watch_vec = vs.watch_vec ∧
  vsc.watch_stk = vs.watch_stk ∧
  vsc.q_stamp = vs.q_stamp ∧
  vsc.score = vs.score ∧
  BveFlagsRel vs.values vs.flags vsc.flags ∧
  GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
    vs.arena vsc.arena ∧
  ScrFrame vs.scratch_buf vsc.scratch_buf 4002 4138 ∧
  (vsc.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
  (array (t := i32) h.scratch_buf vsc.scratch_buf ⋆ IteTailBox hp hc vsc R) mc

private theorem iteState_scr_fr {h hc : FullHdr} {hp : BitVec 64} {vs vsc : ArrVals}
    {np nn : BitVec 32} {R : Mem 64 → Prop} {mc : Mem 64}
    (hs : IteState h hp vs np nn R hc vsc mc) :
    ScrFrame vs.scratch_buf vsc.scratch_buf 4002 4138 :=
  hs.2.2.2.2.2.2.2.2.2.1

private theorem iteState_hidx {h hc : FullHdr} {hp : BitVec 64} {vs vsc : ArrVals}
    {np nn : BitVec 32} {R : Mem 64 → Prop} {mc : Mem 64}
    (hs : IteState h hp vs np nn R hc vsc mc) :
    (vsc.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat :=
  hs.2.2.2.2.2.2.2.2.2.2.1

private theorem iteState_mem {h hc : FullHdr} {hp : BitVec 64} {vs vsc : ArrVals}
    {np nn : BitVec 32} {R : Mem 64 → Prop} {mc : Mem 64}
    (hs : IteState h hp vs np nn R hc vsc mc) :
    (array (t := i32) h.scratch_buf vsc.scratch_buf ⋆ IteTailBox hp hc vsc R) mc :=
  hs.2.2.2.2.2.2.2.2.2.2.2

private theorem iteState_unbox {h hc : FullHdr} {hp : BitVec 64} {vs vsc : ArrVals}
    {np nn : BitVec 32} {R : Mem 64 → Prop} {mc : Mem 64}
    (hs : IteState h hp vs np nn R hc vsc mc) :
    (Eq (hc.At hp) ⋆ ArrSet hc bveElimClauseArrs vsc ⋆ R) mc := by
  rw [arrSet_bveElim_ite_split, (gatesBveHdrRel_scr hs.1).1]
  exact ite_box_out (iteState_mem hs)

private theorem iteState_set_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {hc : FullHdr} {vsc : ArrVals} {mc : Mem 64}
    (hs : IteState h hp vs np nn R hc vsc mc)
    (scr' : List (BitVec 32)) (hfr' : ScrFrame vs.scratch_buf scr' 4002 4138)
    (hidx' : (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (mc' : Mem 64)
    (hm' : (array (t := i32) h.scratch_buf scr' ⋆ IteTailBox hp hc vsc R) mc') :
    IteState h hp vs np nn R hc (vsc.set .scratch_buf scr') mc' := by
  rcases hs with ⟨hrel, hlens, hv, hwv, hws, hqs, hsc, hfl, hgb, hfr, _, _⟩
  have hscr_len : vsc.scratch_buf.length = hc.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hlen' : scr'.length = hc.scratch_cap.toNat := (hfr'.1.trans hfr.1.symm).trans hscr_len
  have hrest : IteTailBox hp hc (vsc.set .scratch_buf scr') R = IteTailBox hp hc vsc R := by
    have harr : ArrSet hc iteRestArrs (vsc.set .scratch_buf scr') = ArrSet hc iteRestArrs vsc := by
      refine ArrSet.congr_vals fun a ha => ?_
      have hne : a ≠ .scratch_buf := fun heq => by subst heq; exact absurd ha (by decide)
      exact ArrVals.get_set_ne vsc hne scr'
    dsimp only [IteTailBox]; rw [harr]
  refine ⟨hrel, fun a ha => ?_, hv, hwv, hws, hqs, hsc, hfl, hgb, hfr', hidx', ?_⟩
  · cases a <;> first | exact hlen' | exact hlens _ ha
  · rw [hrest]; exact hm'

private theorem scrFrame_get_lo {scr0 scr1 : List (BitVec 32)} {i : Nat}
    (hfr : ScrFrame scr0 scr1 4002 4138) (hi_lt : i < scr0.length) (hi : i < 4002) :
    scr1[i]?.getD 0#32 = scr0[i]?.getD 0#32 := by
  rw [hfr.2 i hi_lt (Or.inl hi)]

/-! ## Subexpression Slices -/

private c0_subexpr_slice! iteLoadHdr from kissat_find_ite_gate_side_body at []
  cut [kSel at [to_group]]
private c0_subexpr iteFromSel from kissat_find_ite_gate_side_body at [to_group]
private c0_subexpr_slice! iteSel7 from iteFromSel at []
  cut [kMain at [body 0, to_group, body 0, to_group, body 0, to_group, body 0,
    to_group, body 0, to_group, body 0, to_group, body 0]]
private c0_subexpr iteMain from iteFromSel
  at [body 0, to_group, body 0, to_group, body 0, to_group, body 0,
    to_group, body 0, to_group, body 0, to_group, body 0]
private c0_subexpr_slice! iteGuard2 from iteMain at []
  cut [kCnt at [to_jnz, jnzF, to_jnz, jnzF]]
private c0_subexpr iteCountGroup from iteMain at [to_jnz, jnzF, to_jnz, jnzF]
private c0_subexpr iteCountBody from iteCountGroup at [body 0]
private c0_subexpr_slice! iteCountHead from iteCountBody at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr iteCountIn from iteCountBody at [to_jnz, jnzT]
private c0_subexpr iteCountOut from iteCountBody at [to_jnz, jnzF]
private c0_subexpr_slice! iteCountPost from iteCountOut at []
  cut [kI0 at [to_jnz, jnzF, to_jnz, jnzF, to_store, storeSkip]]
private c0_subexpr iteI0Group from iteCountOut
  at [to_jnz, jnzF, to_jnz, jnzF, to_store, storeSkip]
private c0_subexpr iteI0Body from iteI0Group at [body 0]
private c0_subexpr_slice! iteI0Head from iteI0Body at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr iteI0In from iteI0Body at [to_jnz, jnzT]
private c0_subexpr_slice! iteI0LoadCr from iteI0In at []
  cut [kDisp0 at [to_jnz, jnzT, to_group], kAbort0 at [to_jnz, jnzF]]
private c0_subexpr iteI0Disp from iteI0In at [to_jnz, jnzT, to_group]
private c0_subexpr_slice! iteI0Step from iteI0Disp at []
  cut [kAfter0 at [entry, to_jnz, jnzT, to_call, callSkip, to_jnz, jnzT]]
private c0_subexpr iteI0AfterCall from iteI0Disp
  at [entry, to_jnz, jnzT, to_call, callSkip, to_jnz, jnzT]
private c0_subexpr_slice! iteI0LoadPair from iteI0AfterCall at []
  cut [kI1 at [to_group]]
private c0_subexpr iteI1Group from iteI0AfterCall at [to_group]
private c0_subexpr iteI1Body from iteI1Group at [body 0]
private c0_subexpr iteI1In from iteI1Body at [to_jnz, jnzT]
private c0_subexpr iteI1Disp from iteI1In at [to_jnz, jnzT, to_group]
private c0_subexpr_slice! iteI1Step from iteI1Disp at []
  cut [kAfter1 at [entry, to_jnz, jnzT, to_call, callSkip, to_jnz, jnzT]]
private c0_subexpr iteI1AfterCall from iteI1Disp
  at [entry, to_jnz, jnzT, to_call, callSkip, to_jnz, jnzT]
private c0_subexpr_slice! iteI1LoadPair from iteI1AfterCall at []
  cut [kSwap at [to_group]]
private c0_subexpr iteSwapGroup from iteI1AfterCall at [to_group]
private c0_subexpr_slice! iteSwap from iteSwapGroup at []
  cut [kMatch at [body 0]]
private c0_subexpr iteMatchGroup from iteSwapGroup at [body 0]
private c0_subexpr_slice! iteMatch from iteMatchGroup at []
  cut [kHit at [entry, to_jnz, jnzT, to_jnz, jnzT, to_call, callSkip, to_group, entry,
    to_jnz, jnzT, to_call, callSkip, to_group, entry, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr iteHit from iteMatchGroup
  at [entry, to_jnz, jnzT, to_jnz, jnzT, to_call, callSkip, to_group, entry,
    to_jnz, jnzT, to_call, callSkip, to_group, entry, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! iteSetMask1 from iteHit at []
  cut [kM2 at [to_store, storeSkip]]
private c0_subexpr iteFinish from iteHit at [to_store 4, storeSkip]

/-! ## Pure 0/2-Atom Building-Block Lemmas (Zero `FullHdr` / `IteState`!) -/

private theorem iteLoadHdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {v : BitVec 32} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kSel : BitVec 64 → BitVec 32 → Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kSel h.scratch_buf (v <<< (1#32 : BitVec 32))) m) :
    wp Γ Q X (iteLoadHdr hp v kSel) m := by
  unfold iteLoadHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem wp_sel_arg {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {neg : Bool} {at_ af_ : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (if neg then at_.val else af_.val, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil)
      (fun Js => Expr.jnz (Arg.var neg)
        (Expr.jump Js.1 (at_, ()))
        (Expr.jump Js.1 (af_, ())))) m := by
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
    (fun x => x = if neg then at_.val else af_.val)
    (fun _ _ hx => by subst hx; rw [Blocks.get_here]; exact hk)
    (fun _ hJ => by
      rw [wp_jnz, wp_jump, wp_jump]
      cases neg
      · exact ⟨fun h => Bool.noConfusion h, fun _ => hJ _ rfl⟩
      · exact ⟨fun _ => hJ _ rfl, fun h => Bool.noConfusion h⟩)

private theorem iteSel7_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {np nn : BitVec 32} {neg : Bool} {v2 : BitVec 32}
    {kMain : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (kMain
      (v2 ||| if neg then 1#32 else 0#32)
      ((v2 ||| if neg then 1#32 else 0#32) ^^^ 1#32)
      (if neg then 2001#32 else 0#32) (if neg then nn else np)
      (if neg then 0#32 else 2001#32) (if neg then np else nn)
      (if neg then 4066#32 else 4002#32) (if neg then 4002#32 else 4066#32)) m) :
    wp Γ Q X (iteSel7 np nn neg v2 kMain) m := by
  unfold iteSel7
  refine wp_sel_arg ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
  exact wp_sel_arg (wp_sel_arg (wp_sel_arg (wp_sel_arg (wp_sel_arg (wp_sel_arg hk)))))

private theorem iteGuard2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {lit_n opp_n : BitVec 32} {kCnt : Expr Val Cont [.bool]}
    (hFail : Q (false, ()) m)
    (hk : wp Γ Q X kCnt m) :
    wp Γ Q X (iteGuard2 lit_n opp_n kCnt) m := by
  unfold iteGuard2
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem iteCountHead_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {n idx : BitVec 32} {kIn kOut : Expr Val Cont [.bool]}
    (hIn : idx.toNat < n.toNat → wp Γ Q X kIn m)
    (hOut : n.toNat ≤ idx.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (iteCountHead n idx kIn kOut) m := by
  unfold iteCountHead
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem iteCountIn_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {lit_off : BitVec 32} {lc : BitVec 64} {idx : BitVec 32}
    {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kLoop : Cont [i64, i32]}
    (hoff : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hidx_2001 : idx.toNat < 2001)
    (hbd : lit_off.toNat + idx.toNat < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hLoop : ∀ lc' : BitVec 64, kLoop (lc', idx + 1#32, ()) m) :
    wp Γ Q X (iteCountIn pScr lit_off (kLoop, ()) lc idx) m := by
  have hadd := bv32_ite_add_toNat lit_off idx hoff hidx_2001
  have hz_bd : (BitVec.setWidth 64 (lit_off + idx)).toNat < scr.length := by
    rw [bv32_zext64_eq, hadd]; exact hbd
  have _ := hz_bd
  unfold iteCountIn
  refine wp_join_state_pure (ts := [i64]) (fun x => (x, ())) (fun _ => True)
    (fun _ lc' _ => by
      rw [Blocks.get_here]
      sym => fsteps_nogrp) ?_
  intro Jl _
  sym =>
    fsteps_nogrp <;> ftactic => exact trivial

private theorem iteCountPost_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {lc : BitVec 64} {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kI0 : Expr Val Cont [.bool]}
    (h4132 : 4132 < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hFail : Q (false, ()) m)
    (hkI0 : ∀ m_s : Mem 64,
      (array (t := i32) pScr (scr.set 4132 0#32) ⋆ R_scr) m_s →
      wp Γ Q X kI0 m_s) :
    wp Γ Q X (iteCountPost pScr lc kI0) m := by
  have _ := h4132
  unfold iteCountPost
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_s pk_s hpk_s _ hm_s
        subst pk_s
        exact hkI0 m_s hm_s

private theorem iteCount_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    {pScr : BitVec 64} {lit_off lit_n : BitVec 32}
    {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {after : Expr Val Cont [.bool]}
    (hscr_ge : 16384 ≤ scr.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hoff : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hm0 : (array (t := i32) pScr scr ⋆ R_scr) m0)
    (hFail : Q (false, ()) m0)
    (hAfter : ∀ (scr_init : List (BitVec 32)) (m_s : Mem 64),
      ScrFrame scr scr_init 4002 4138 → scr_init[4133]? = scr[4133]? →
      (array (t := i32) pScr scr_init ⋆ R_scr) m_s →
      wp Γ Q X after m_s) :
    wp Γ Q X (Expr.group (sig := [[i64, i32]]) (fun Js =>
      Blocks.cons (fun (p : Tup Val [i64, i32]) => iteCountHead lit_n p.2.1
        (iteCountIn pScr lit_off Js p.1 p.2.1)
        (iteCountPost pScr p.1 after)) Blocks.nil)
      (fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ()))) m0 := by
  refine wp_while_state_pure (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun st => (st.1, st.2, ())) (fun st => lit_n.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ lit_n.toNat) ?_ ?_
  · intro Ll hLl; exact hLl (0#64, 0#32) (Nat.zero_le _)
  · intro Ll st hidx_le hRec
    let lc := st.1; let idx := st.2
    fsplit_wp (iteCountHead_wp
      (kIn := iteCountIn pScr lit_off (Ll, ()) lc idx)
      (kOut := iteCountPost pScr lc after) ?_ ?_)
    · intro hidx_lt
      have hidx_2001 : idx.toNat < 2001 := Nat.lt_of_lt_of_le hidx_lt hlit_n_le
      have hbd : lit_off.toNat + idx.toNat < scr.length := by
        have hlo : lit_off.toNat ≤ 2001 := by rcases hoff with rfl | rfl <;> decide
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hlo hidx_2001)
          (Nat.le_trans (by decide : 4002 ≤ 16384) hscr_ge)
      have hinc := bv32_succ_of_lt hidx_lt hlit_n_le
      exact iteCountIn_wp hoff hidx_2001 hbd hm0 fun lc' =>
        hRec (lc', idx + 1#32) hinc.2.2 hinc.2.1
    · intro _
      have h4132 : 4132 < scr.length :=
        Nat.lt_of_lt_of_le (by decide : 4132 < 16384) hscr_ge
      refine iteCountPost_wp h4132 hm0 hFail fun m_s hm_s => ?_
      exact hAfter (scr.set 4132 0#32) m_s
        (scrFrame_set (by decide) (by decide))
        (List.getElem?_set_ne (by decide))
        hm_s

private theorem iteI0Head_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {lit_n i0 : BitVec 32} {kIn kOut : Expr Val Cont [.bool]}
    (hIn : (i0 + 1#32).toNat < lit_n.toNat → wp Γ Q X kIn m)
    (hOut : lit_n.toNat ≤ (i0 + 1#32).toNat → wp Γ Q X kOut m) :
    wp Γ Q X (iteI0Head lit_n i0 kIn kOut) m := by
  unfold iteI0Head
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem iteLoadCr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {lit_off idx : BitVec 32}
    {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kDisp : BitVec 32 → Expr Val Cont [.bool]}
    {kAbort : Expr Val Cont [.bool]}
    (h4132 : 4132 < scr.length)
    (hoff : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hidx_2001 : idx.toNat < 2001)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hkDisp : ∀ (hbd : lit_off.toNat + idx.toNat < scr.length),
      wp Γ Q X (kDisp (scr[lit_off.toNat + idx.toNat]'hbd)) m)
    (hkAbort : wp Γ Q X kAbort m) :
    wp Γ Q X (iteI0LoadCr pScr lit_off idx kDisp kAbort) m := by
  have hadd := bv32_ite_add_toNat lit_off idx hoff hidx_2001
  have hlo : lit_off.toNat ≤ 2001 := by rcases hoff with rfl | rfl <;> decide
  have hsum_lt : lit_off.toNat + idx.toNat < 4132 :=
    Nat.lt_trans (Nat.add_lt_add_of_le_of_lt hlo hidx_2001) (by decide : 4002 < 4132)
  have hbd : lit_off.toNat + idx.toNat < scr.length := Nat.lt_trans hsum_lt h4132
  have hz_bd : (BitVec.setWidth 64 (lit_off + idx)).toNat < scr.length := by
    rw [bv32_zext64_eq, hadd]; exact hbd
  have _ := h4132; have _ := hz_bd
  unfold iteI0LoadCr
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic =>
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsp := hkDisp hbd
              try rw [getElem_congr hadd _ hbd]
              try rw [getElem_congr (Nat.mod_eq_of_lt
                (Nat.lt_trans hsum_lt (by decide : 4132 < 2 ^ 32))) _ hbd]
              exact hsp
    · ftactic => exact hkAbort

private theorem iteI0LoadPair_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {i0 : BitVec 32} {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kI1 : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (h4135 : 4135 < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hkI1 : ∀ a0 a1 : BitVec 32, wp Γ Q X (kI1 a0 a1 (i0 + 1#32)) m) :
    wp Γ Q X (iteI0LoadPair pScr i0 kI1) m := by
  have h4134 : 4134 < scr.length := Nat.lt_trans (Nat.lt_succ_self _) h4135
  have _ := h4134; have _ := h4135
  unfold iteI0LoadPair
  sym =>
    fsteps_nogrp
    · ftactic => exact hkI1 _ _

private theorem iteI1LoadPair_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kSwap : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (h4137 : 4137 < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hkSwap : ∀ b0 b1 : BitVec 32, wp Γ Q X (kSwap b0 b1) m) :
    wp Γ Q X (iteI1LoadPair pScr kSwap) m := by
  have h4136 : 4136 < scr.length := Nat.lt_trans (Nat.lt_succ_self _) h4137
  have _ := h4136; have _ := h4137
  unfold iteI1LoadPair
  sym =>
    fsteps_nogrp
    · ftactic => exact hkSwap _ _

private theorem iteSwap_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {a0 b0 b1 : BitVec 32} {kMatch : BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hBody : ∀ ib2 ic2 : BitVec 32, wp Γ Q X (kMatch ib2 ic2) m) :
    wp Γ Q X (iteSwap a0 b0 b1 kMatch) m := by
  unfold iteSwap
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun p => (p.1, p.2, ())) (fun _ => True)
    (fun _ p _ => by rw [Blocks.get_here]; exact hBody p.1 p.2) ?_
  intro J hJ
  sym =>
    fsteps_nogrp <;> ftactic => exact hJ (_, _) trivial

private theorem iteSetMask1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {base idx : BitVec 32}
    {scr0 scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kM2 : Expr Val Cont [.bool]}
    (hfr0 : ScrFrame scr0 scr 4002 4132) (hsc16 : 16384 ≤ scr0.length)
    (hbase : base = 4002#32 ∨ base = 4066#32) (hidx_lt : idx.toNat < 2001)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      wp Γ Q X kM2 m') :
    wp Γ Q X (iteSetMask1 pScr base idx kM2) m := by
  have hm_idx := m8_mask_idx_lo base idx hbase hidx_lt
  have hoff_lt : (base + (idx >>> (5 : Nat))).toNat < scr.length :=
    hfr0.1.symm ▸ Nat.lt_trans hm_idx.2.2 (Nat.lt_of_lt_of_le (by decide) hsc16)
  have hz_bd : (BitVec.setWidth 64 (base + (idx >>> (5 : Nat)))).toNat < scr.length := by
    rw [bv32_zext64_eq]; exact hoff_lt
  have _ := hz_bd
  unfold iteSetMask1
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m' scr' hscr' _ hm'
        try rw [bv32_zext64_eq] at hscr'
        have hlo : 4002 ≤ base.toNat + idx.toNat / 32 := hm_idx.1 ▸ hm_idx.2.1
        have hhi : base.toNat + idx.toNat / 32 < 4132 :=
          Nat.lt_trans (hm_idx.1 ▸ hm_idx.2.2) (by decide : 4130 < 4132)
        try rw [hm_idx.1] at hscr'
        exact hk scr' m' (scrFrame_trans hfr0 (hscr' ▸ scrFrame_set hlo hhi)) hm'

private theorem iteFinish_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {r0 r1 : BitVec 32}
    {scr0 scr4 : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    (hsc16 : 16384 ≤ scr0.length)
    (hfr4 : ScrFrame scr0 scr4 4002 4132)
    (hm4 : (array (t := i32) pScr scr4 ⋆ R_scr) m)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4132 → scr'[4133]? = scr0[4133]? →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      Q (true, ()) m') :
    wp Γ Q X (iteFinish pScr r0 r1) m := by
  have h4130_lt : 4130 < scr4.length :=
    hfr4.1.symm ▸ Nat.lt_of_lt_of_le (by decide) hsc16
  have _ := h4130_lt
  unfold iteFinish
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_p pk_p hpk_p _ hm_p
        have hfr_p : ScrFrame scr0 pk_p 4002 4132 :=
          scrFrame_trans hfr4 (hpk_p ▸ scrFrame_set (by decide) (by decide))
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
          (fun x => (x, ())) (fun _ => True) ?_ ?_
        · intro _ tag _; rw [Blocks.get_here]
          have h4131_lt : 4131 < pk_p.length :=
            hfr_p.1.symm ▸ Nat.lt_of_lt_of_le (by decide) hsc16
          have _ := h4131_lt
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m_f pk_f hpk_f _ hm_f
                have hfr_f : ScrFrame scr0 pk_f 4002 4132 :=
                  scrFrame_trans hfr_p (hpk_f ▸ scrFrame_set (by decide) (by decide))
                have h4133_eq : pk_f[4133]? = scr0[4133]? :=
                  hfr_f.2 4133 (Nat.lt_of_lt_of_le (by decide) hsc16) (Or.inr (by decide))
                exact hQ pk_f m_f hfr_f h4133_eq hm_f
        · intro _ _
          sym => fsteps_nogrp <;> ftactic => exact trivial

private theorem iteHit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    {pScr : BitVec 64} {litMask oppMask i0 i1 r0 r1 j0 j1 : BitVec 32}
    {scr scr0 : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    (hfr0 : ScrFrame scr scr0 4002 4138) (hsc16 : 16384 ≤ scr.length)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hi0_lt : i0.toNat < 2001) (hi1_lt : i1.toNat < 2001)
    (hj0_lt : j0.toNat < 2001) (hj1_lt : j1.toNat < 2001)
    (hm0 : (array (t := i32) pScr scr0 ⋆ R_scr) m0)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 4002 4138 → scr'[4133]? = scr0[4133]? →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      Q (true, ()) m') :
    wp Γ Q X (iteHit pScr litMask oppMask i0 i1 r0 r1 j0 j1) m0 := by
  have hsc0 : 16384 ≤ scr0.length := hfr0.1.symm ▸ hsc16
  refine iteSetMask1_wp
    (kM2 := iteSetMask1 pScr litMask i1
      (iteSetMask1 pScr oppMask j0
        (iteSetMask1 pScr oppMask j1 (iteFinish pScr r0 r1))))
    (scrFrame_refl scr0 4002 4132) hsc0 hlm_k hi0_lt hm0 fun scr1 m1 hfr1 hm1 => ?_
  refine iteSetMask1_wp
    (kM2 := iteSetMask1 pScr oppMask j0
      (iteSetMask1 pScr oppMask j1 (iteFinish pScr r0 r1)))
    hfr1 hsc0 hlm_k hi1_lt hm1 fun scr2 m2 hfr2 hm2 => ?_
  refine iteSetMask1_wp
    (kM2 := iteSetMask1 pScr oppMask j1 (iteFinish pScr r0 r1))
    hfr2 hsc0 hom_k hj0_lt hm2 fun scr3 m3 hfr3 hm3 => ?_
  refine iteSetMask1_wp
    (kM2 := iteFinish pScr r0 r1)
    hfr3 hsc0 hom_k hj1_lt hm3 fun scr4 m4 hfr4 hm4 => ?_
  exact iteFinish_wp hsc0 hfr4 hm4 fun scr' m' hfr_f h4133_eq hm' =>
    hQ scr' m' (scrFrame_trans_sub hfr0 hfr_f (by decide) (by decide)) h4133_eq hm'

/-! ## Loop & Call Orchestration Theorems -/

private theorem iteI0Step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {lit i0 cr0 : BitVec 32} {P_st : Mem 64 → Prop}
    {L0 : Cont [i32]}
    {kAfter0 : Tup Cont [[]] → Expr Val Cont [.bool]}
    (hP0 : P_st m)
    (hRec : ∀ m', P_st m' → L0 (i0 + 1#32, ()) m')
    (hCall : (cr0 &&& 0x80000000#32) = 0#32 →
      ∀ (Qc : Post [.bool]),
        (∀ (ok : Bool) (m1 : Mem 64), P_st m1 → Qc (ok, ()) m1) →
        Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
          (hp, lit, cr0, 4134#32, ()) m Qc X)
    (hkAfter : ∀ (J0 : Cont []) (m1 : Mem 64),
      P_st m1 → (∀ m', P_st m' → J0 () m') → wp Γ Q X (kAfter0 (J0, ())) m1) :
    wp Γ Q X (iteI0Step hp lit (L0, ()) i0 cr0 kAfter0) m := by
  unfold iteI0Step
  refine wp_join0 P_st
    (fun _ m' hm' => by
      rw [Blocks.get_here, wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      rw [wp_jump]; exact hRec m' hm') ?_
  intro J0 hJ0
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ (hCall (by assumption) _ fun ok m1 hm1 => ?_)
        rw [wp_jnz]
        exact ⟨fun _ => hkAfter J0 m1 hm1 hJ0, fun _ => by rw [wp_jump]; exact hJ0 m1 hm1⟩

private theorem iteI1Step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {lit i1 cr1 : BitVec 32} {P_st : Mem 64 → Prop}
    {L1 : Cont [i32]}
    {kAfter1 : Tup Cont [[]] → Expr Val Cont [.bool]}
    (hP0 : P_st m)
    (hRec : ∀ m', P_st m' → L1 (i1 + 1#32, ()) m')
    (hCall : (cr1 &&& 0x80000000#32) = 0#32 →
      ∀ (Qc : Post [.bool]),
        (∀ (ok : Bool) (m3 : Mem 64), P_st m3 → Qc (ok, ()) m3) →
        Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
          (hp, lit, cr1, 4136#32, ()) m Qc X)
    (hkAfter : ∀ (J1 : Cont []) (m3 : Mem 64),
      P_st m3 → (∀ m', P_st m' → J1 () m') → wp Γ Q X (kAfter1 (J1, ())) m3) :
    wp Γ Q X (iteI1Step hp lit (L1, ()) i1 cr1 kAfter1) m := by
  unfold iteI1Step
  refine wp_join0 P_st
    (fun _ m' hm' => by
      rw [Blocks.get_here, wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      rw [wp_jump]; exact hRec m' hm') ?_
  intro J1 hJ1
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ (hCall (by assumption) _ fun ok m3 hm3 => ?_)
        rw [wp_jnz]
        exact ⟨fun _ => hkAfter J1 m3 hm3 hJ1, fun _ => by rw [wp_jump]; exact hJ1 m3 hm3⟩

private theorem iteMatch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m3 : Mem 64}
    {hp : BitVec 64} {opp opp_off opp_n a0 a1 ib2 ic2 : BitVec 32}
    {P_st : Mem 64 → Prop} {J1 : Cont []}
    {kHit : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hMatchCall : ∀ (x y : BitVec 32) (mc : Mem 64) (Qc : Post [i32]),
      P_st mc →
      (∀ (r : BitVec 32) (mc' : Mem 64),
        P_st mc' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        Qc (r, ()) mc') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) mc Qc X)
    (hP3 : P_st m3)
    (hJ1 : ∀ m', P_st m' → J1 () m')
    (hHit : ∀ (r0 r1 : BitVec 32) (m5 : Mem 64),
      P_st m5 →
      (r0 &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (r1 &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      wp Γ Q X (kHit r0 r1 (r0 &&& 0x7FFFFFFF#32) (r1 &&& 0x7FFFFFFF#32)) m5) :
    wp Γ Q X (iteMatch hp opp opp_off opp_n a0 a1 (J1, ()) ib2 ic2 kHit) m3 := by
  unfold iteMatch
  refine wp_join0 P_st
    (fun _ m_no hno => by rw [Blocks.get_here, wp_jump]; exact hJ1 m_no hno) ?_
  intro J_no hJ_no
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ (hMatchCall _ _ m3 _ hP3 ?_)
        intro r0 m4 hP4 hr0_bd
        refine wp_join0 P_st
          (fun _ m_no hno => by rw [Blocks.get_here, wp_jump]; exact hJ_no m_no hno) ?_
        intro J_m0 hJ_m0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hr0_lt : (r0 &&& 0x7FFFFFFF#32).toNat < opp_n.toNat :=
                hr0_bd.resolve_left (by assumption)
              refine wp_call_of_spec _ _ (hMatchCall _ _ m4 _ hP4 ?_)
              intro r1 m5 hP5 hr1_bd
              refine wp_join0 P_st
                (fun _ m_no hno => by rw [Blocks.get_here, wp_jump]; exact hJ_m0 m_no hno) ?_
              intro J_m1 hJ_m1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr1_lt : (r1 &&& 0x7FFFFFFF#32).toNat < opp_n.toNat :=
                      hr1_bd.resolve_left (by assumption)
                    exact hHit r0 r1 m5 hP5 hr0_lt hr1_lt
                all_goals ftactic => assumption
          all_goals ftactic => assumption

private abbrev IteLoopSt : Type := BitVec 32 × FullHdr × ArrVals

private theorem iteI1Group_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m1 : Mem 64}
    {h hc1 : FullHdr} {hp : BitVec 64} {vs vsc1 : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop}
    {lit opp lit_off lit_n opp_off opp_n lit_mask opp_mask i0 a0 a1 : BitVec 32}
    {J0 : Cont []}
    (hscr_ge : 16384 ≤ vs.scratch_buf.length) (hb_idx : bveHeapIdx h = 4133)
    (hlit_n_le : lit_n.toNat ≤ 2001) (hopp_n_le : opp_n.toNat ≤ 2001)
    (hlit_off : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hlit_mask : lit_mask = 4002#32 ∨ lit_mask = 4066#32)
    (hopp_mask : opp_mask = 4002#32 ∨ opp_mask = 4066#32)
    (hi0_lt : i0.toNat < lit_n.toNat) (hi0_1_lt : (i0 + 1#32).toNat < lit_n.toNat)
    (hGetLit : ∀ (cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, vs.scratch_buf[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' → Qc (ok, ()) m') →
      Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit, cr, out_off, ()) m_c Qc Xc)
    (hMatchOpp : ∀ (x y : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (mc : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      IteState h hp vs np nn R hc_c vsc_c mc →
      (∀ (r : BitVec 32) (hc' : FullHdr) (vsc' : ArrVals) (mc' : Mem 64),
        IteState h hp vs np nn R hc' vsc' mc' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        Qc (r, ()) mc') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) mc Qc Xc)
    (hst1 : IteState h hp vs np nn R hc1 vsc1 m1)
    (hJ0 : ∀ m', (∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m') → J0 () m')
    (hQ : ∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
      IteState h hp vs np nn R hc' vsc' m' → Q (ok, ()) m') :
    wp Γ Q X (iteI1Group hp h.scratch_buf lit opp lit_off lit_n opp_off opp_n
      lit_mask opp_mask i0 (J0, ()) a0 a1 (i0 + 1#32)) m1 := by
  unfold iteI1Group
  refine wp_while_state (ts := [i32]) (α := IteLoopSt)
    (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
    (fun st m_i1 => st.1.toNat ≤ lit_n.toNat ∧ IteState h hp vs np nn R st.2.1 st.2.2 m_i1)
    ?_ ?_
  · intro L1 hL1
    exact hL1 (i0 + 1#32, hc1, vsc1) m1 ⟨Nat.le_of_lt hi0_1_lt, hst1⟩
  · intro L1 st m_i1 ⟨hi1_le, hst2⟩ hRec1
    let i1 := st.1; let hc2 := st.2.1; let vsc2 := st.2.2
    have hfr2 := iteState_scr_fr hst2
    have hm2 := iteState_mem hst2
    fsplit_wp (iteCountHead_wp
      (kIn := iteI1In hp h.scratch_buf lit opp lit_off opp_off opp_n lit_mask opp_mask
        i0 (J0, ()) a0 a1 (L1, ()) i1)
      (kOut := Expr.jump J0 ()) ?_ ?_)
    · intro hi1_lt
      have hi1_2001 : i1.toNat < 2001 := Nat.lt_of_lt_of_le hi1_lt hlit_n_le
      have h4132 : 4132 < vsc2.scratch_buf.length :=
        hfr2.1.symm ▸ Nat.lt_of_lt_of_le (by decide : 4132 < 16384) hscr_ge
      have hi1_inc := bv32_succ_of_lt hi1_lt hlit_n_le
      refine iteLoadCr_wp
        (kDisp := iteI1Disp hp h.scratch_buf lit opp opp_off opp_n lit_mask opp_mask
          i0 a0 a1 (L1, ()) i1)
        (kAbort := Expr.jump J0 ())
        h4132 hlit_off hi1_2001 hm2 ?_
        (by rw [wp_jump]; exact hJ0 m_i1 ⟨hc2, vsc2, hst2⟩)
      intro hi1_sc
      let cr1 := vsc2.scratch_buf[lit_off.toNat + i1.toNat]'hi1_sc
      have hi1_vs : lit_off.toNat + i1.toNat < vs.scratch_buf.length := hfr2.1 ▸ hi1_sc
      have hlo_ub1 : lit_off.toNat + i1.toNat < 4002 := by
        have hlo : lit_off.toNat ≤ 2001 := by rcases hlit_off with rfl | rfl <;> decide
        exact Nat.add_lt_add_of_le_of_lt hlo hi1_2001
      have hw1_eq : vs.scratch_buf[lit_off.toNat + i1.toNat]?.getD 0#32 = cr1 := by
        rw [← scrFrame_get_lo hfr2 hi1_vs hlo_ub1,
          getElem?_getD_eq vsc2.scratch_buf hi1_sc 0#32]
      refine iteI1Step_wp
        (P_st := fun m' => ∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m')
        (kAfter1 := iteI1AfterCall hp h.scratch_buf opp opp_off opp_n
          lit_mask opp_mask i0 a0 a1 i1)
        ⟨hc2, vsc2, hst2⟩
        (fun m_j1 ⟨hc_j1, vsc_j1, hst_j1⟩ =>
          hRec1 (i1 + 1#32, hc_j1, vsc_j1) m_j1 hi1_inc.2.2 ⟨hi1_inc.2.1, hst_j1⟩)
        (fun hw1_nb Qc hQc =>
          hGetLit cr1 4136#32 hc2 vsc2 m_i1 Qc X ⟨i1.toNat, hi1_lt, hw1_eq⟩
            hw1_nb (Or.inr rfl) hst2 fun ok hc' vsc' m' hst' =>
              hQc ok m' ⟨hc', vsc', hst'⟩)
        fun J1 m3 ⟨hc3, vsc3, hst3⟩ hJ1 => ?_
      have h4137 : 4137 < vsc3.scratch_buf.length :=
        (iteState_scr_fr hst3).1.symm ▸ Nat.lt_of_lt_of_le (by decide : 4137 < 16384) hscr_ge
      refine iteI1LoadPair_wp
        (kSwap := iteSwapGroup hp h.scratch_buf opp opp_off opp_n
          lit_mask opp_mask i0 a0 a1 i1 (J1, ()))
        h4137 (iteState_mem hst3) fun b0 b1 => ?_
      refine iteSwap_wp
        (kMatch := iteMatchGroup hp h.scratch_buf opp opp_off opp_n
          lit_mask opp_mask i0 a0 a1 i1 (J1, ()))
        fun ib2 ic2 => ?_
      exact iteMatch_wp
        (P_st := fun m' => ∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m')
        (kHit := iteHit h.scratch_buf lit_mask opp_mask i0 i1)
        (fun x y mc Qc ⟨hc_c, vsc_c, hst_c⟩ hQc =>
          hMatchOpp x y hc_c vsc_c mc Qc X hst_c fun r hc' vsc' mc' hst' hr =>
            hQc r mc' ⟨hc', vsc', hst'⟩ hr)
        ⟨hc3, vsc3, hst3⟩ hJ1
        fun r0 r1 m5 ⟨hc5, vsc5, hst5⟩ hr0_lt hr1_lt =>
          iteHit_wp (iteState_scr_fr hst5) hscr_ge hlit_mask hopp_mask
            (Nat.lt_of_lt_of_le hi0_lt hlit_n_le) hi1_2001
            (Nat.lt_of_lt_of_le hr0_lt hopp_n_le)
            (Nat.lt_of_lt_of_le hr1_lt hopp_n_le) (iteState_mem hst5)
            fun scr' m' hfr' h4133' hm' =>
              hQ true hc5 (vsc5.set .scratch_buf scr') m'
                (iteState_set_scr hst5 scr' hfr'
                  (by rw [hb_idx, h4133', ← hb_idx]; exact iteState_hidx hst5) m' hm')
    · intro _; rw [wp_jump]; exact hJ0 m_i1 ⟨hc2, vsc2, hst2⟩

private theorem iteI0Group_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m_s : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {vs vs_init : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop}
    {lit opp lit_off lit_n opp_off opp_n lit_mask opp_mask : BitVec 32}
    (hscr_ge : 16384 ≤ vs.scratch_buf.length) (hb_idx : bveHeapIdx h = 4133)
    (hlit_n_le : lit_n.toNat ≤ 2001) (hopp_n_le : opp_n.toNat ≤ 2001)
    (hlit_off : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hlit_mask : lit_mask = 4002#32 ∨ lit_mask = 4066#32)
    (hopp_mask : opp_mask = 4002#32 ∨ opp_mask = 4066#32)
    (hGetLit : ∀ (cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, vs.scratch_buf[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' → Qc (ok, ()) m') →
      Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit, cr, out_off, ()) m_c Qc Xc)
    (hMatchOpp : ∀ (x y : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (mc : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      IteState h hp vs np nn R hc_c vsc_c mc →
      (∀ (r : BitVec 32) (hc' : FullHdr) (vsc' : ArrVals) (mc' : Mem 64),
        IteState h hp vs np nn R hc' vsc' mc' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        Qc (r, ()) mc') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) mc Qc Xc)
    (hst_init : IteState h hp vs np nn R h vs_init m_s)
    (hQ : ∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
      IteState h hp vs np nn R hc' vsc' m' → Q (ok, ()) m') :
    wp Γ Q X (iteI0Group hp h.scratch_buf lit opp lit_off lit_n opp_off opp_n
      lit_mask opp_mask) m_s := by
  unfold iteI0Group
  refine wp_while_state (ts := [i32]) (α := IteLoopSt)
    (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
    (fun st m_i0 => st.1.toNat ≤ lit_n.toNat ∧ IteState h hp vs np nn R st.2.1 st.2.2 m_i0)
    ?_ ?_
  · intro L0 hL0
    exact hL0 (0#32, h, vs_init) m_s ⟨Nat.zero_le _, hst_init⟩
  · intro L0 st m_i0 ⟨hi0_le, hst0⟩ hRec0
    let i0 := st.1; let hc0 := st.2.1; let vsc0 := st.2.2
    have hfr0 := iteState_scr_fr hst0
    have hm0 := iteState_mem hst0
    fsplit_wp (iteI0Head_wp
      (kIn := iteI0In hp h.scratch_buf lit opp lit_off lit_n opp_off opp_n
        lit_mask opp_mask (L0, ()) i0)
      (kOut := Expr.ret (Arg.imm false, ())) ?_ ?_)
    · intro hi0_1_lt
      have hi0_inc := bv32_of_succ_lt hi0_le hi0_1_lt hlit_n_le
      have hi0_lt : i0.toNat < lit_n.toNat := hi0_inc.1
      have hi0_2001 : i0.toNat < 2001 := Nat.lt_of_lt_of_le hi0_lt hlit_n_le
      have h4132 : 4132 < vsc0.scratch_buf.length :=
        hfr0.1.symm ▸ Nat.lt_of_lt_of_le (by decide : 4132 < 16384) hscr_ge
      refine iteLoadCr_wp
        (kDisp := iteI0Disp hp h.scratch_buf lit opp lit_off lit_n opp_off opp_n
          lit_mask opp_mask (L0, ()) i0)
        (kAbort := Expr.ret (Arg.imm false, ()))
        h4132 hlit_off hi0_2001 hm0 ?_
        (hQ false hc0 vsc0 m_i0 hst0)
      intro hi0_sc
      let cr0 := vsc0.scratch_buf[lit_off.toNat + i0.toNat]'hi0_sc
      have hi0_vs : lit_off.toNat + i0.toNat < vs.scratch_buf.length := hfr0.1 ▸ hi0_sc
      have hlo_ub0 : lit_off.toNat + i0.toNat < 4002 := by
        have hlo : lit_off.toNat ≤ 2001 := by rcases hlit_off with rfl | rfl <;> decide
        exact Nat.add_lt_add_of_le_of_lt hlo hi0_2001
      have hw0_eq : vs.scratch_buf[lit_off.toNat + i0.toNat]?.getD 0#32 = cr0 := by
        rw [← scrFrame_get_lo hfr0 hi0_vs hlo_ub0,
          getElem?_getD_eq vsc0.scratch_buf hi0_sc 0#32]
      refine iteI0Step_wp
        (P_st := fun m' => ∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m')
        (kAfter0 := iteI0AfterCall hp h.scratch_buf lit opp lit_off lit_n opp_off opp_n
          lit_mask opp_mask i0)
        ⟨hc0, vsc0, hst0⟩
        (fun m_j0 ⟨hc_j0, vsc_j0, hst_j0⟩ =>
          hRec0 (i0 + 1#32, hc_j0, vsc_j0) m_j0 hi0_inc.2.2.2 ⟨hi0_inc.2.2.1, hst_j0⟩)
        (fun hw0_nb Qc hQc =>
          hGetLit cr0 4134#32 hc0 vsc0 m_i0 Qc X ⟨i0.toNat, hi0_lt, hw0_eq⟩
            hw0_nb (Or.inl rfl) hst0 fun ok hc' vsc' m' hst' =>
              hQc ok m' ⟨hc', vsc', hst'⟩)
        fun J0 m1 ⟨hc1, vsc1, hst1⟩ hJ0 => ?_
      have h4135 : 4135 < vsc1.scratch_buf.length :=
        (iteState_scr_fr hst1).1.symm ▸ Nat.lt_of_lt_of_le (by decide : 4135 < 16384) hscr_ge
      refine iteI0LoadPair_wp
        (kI1 := iteI1Group hp h.scratch_buf lit opp lit_off lit_n opp_off opp_n
          lit_mask opp_mask i0 (J0, ()))
        h4135 (iteState_mem hst1) fun a0 a1 => ?_
      exact iteI1Group_wp hscr_ge hb_idx hlit_n_le hopp_n_le hlit_off
        hlit_mask hopp_mask hi0_lt hi0_1_lt hGetLit hMatchOpp hst1 hJ0 hQ
    · intro _; exact hQ false hc0 vsc0 m_i0 hst0

/-- Canonical FrameCalc WP proof for `kissat_find_ite_gate_side`. -/
public theorem kissat_find_ite_gate_side_wp (Γ : Env)
    (hGet : Γ.Has "kissat_bve_get_ternary_clause" bveGetTernaryClauseSpec)
    (hMatch : Γ.Has "kissat_match_ternary_clause" matchTernaryClauseSpec) :
    ∀ a m Q X, findIteGateSideSpec a m Q X →
      Func.wp Γ kissat_find_ite_gate_side_body a m Q X := by
  rintro ⟨hp, v, np, nn, neg, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap, hlen, hlay, _hv, hnp, hnn, hp_ok, hn_ok, hhidx, hm0, hQ⟩
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_ge : 16384 ≤ vs.scratch_buf.length := hscr_len.symm ▸ hcap
  have hb_idx : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap
  let lit_c : BitVec 32 := (v <<< (1#32 : BitVec 32)) ||| if neg then 1#32 else 0#32
  let opp_c : BitVec 32 := lit_c ^^^ 1#32
  let lit_off : BitVec 32 := if neg then 2001#32 else 0#32
  let lit_n : BitVec 32 := if neg then nn else np
  let opp_off : BitVec 32 := if neg then 0#32 else 2001#32
  let opp_n : BitVec 32 := if neg then np else nn
  let lit_mask : BitVec 32 := if neg then 4066#32 else 4002#32
  let opp_mask : BitVec 32 := if neg then 4002#32 else 4066#32
  have hlit_n_le : lit_n.toNat ≤ 2001 := by cases neg; exact hnp; exact hnn
  have hopp_n_le : opp_n.toNat ≤ 2001 := by cases neg; exact hnn; exact hnp
  have hlit_off : lit_off = 0#32 ∨ lit_off = 2001#32 := by
    cases neg; exact Or.inl rfl; exact Or.inr rfl
  have hlit_mask : lit_mask = 4002#32 ∨ lit_mask = 4066#32 := by
    cases neg; exact Or.inl rfl; exact Or.inr rfl
  have hopp_mask : opp_mask = 4002#32 ∨ opp_mask = 4066#32 := by
    cases neg; exact Or.inr rfl; exact Or.inl rfl
  have hopp_win : opp_off.toNat + opp_n.toNat ≤ 4002 := by
    cases neg
    · exact Nat.add_le_add_left hnn 2001
    · show 0 + np.toNat ≤ 4002; rw [Nat.zero_add]; exact Nat.le_trans hnp (by decide)
  have hopp_ok : ∀ j < opp_n.toNat,
      GateHdrEntryOk vs.arena (vs.scratch_buf[opp_off.toNat + j]?.getD 0#32) := by
    intro j hj; dsimp only [gatesM8Ite] at hp_ok hn_ok; cases neg
    · exact hn_ok j hj
    · change GateHdrEntryOk vs.arena (vs.scratch_buf[0 + j]?.getD 0#32)
      rw [Nat.zero_add]; exact hp_ok j hj
  have hQ_st : ∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
      IteState h hp vs np nn R hc' vsc' m' → Q (ok, ()) m' :=
    fun ok hc' vsc' m' s =>
      hQ ok hc' vsc' m' s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
        s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.1
        s.2.2.2.2.2.2.2.2.2.2.1 (iteState_unbox s)
  have hm0_split : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ IteTailBox hp h vs R) m0 := by
    rw [arrSet_bveElim_ite_split] at hm0; exact ite_box_in hm0
  have hst0 : IteState h hp vs np nn R h vs m0 :=
    ⟨gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl, bveFlagsRel_refl _ _,
      gateClausesMarkedGarb_refl _ _, scrFrame_refl _ _ _, hhidx, hm0_split⟩
  have hGetLit : ∀ (cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, vs.scratch_buf[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 → out_off = 4134#32 ∨ out_off = 4136#32 →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' → Qc (ok, ()) m') →
      Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit_c, cr, out_off, ()) m_c Qc Xc := by
    intro cr out_off hc_c vsc_c m_c Qc Xc ⟨i, hi, hcr⟩ hnb hoo hst_c hQc
    have hm_c_out := iteState_unbox hst_c
    rcases hst_c with ⟨hrel_c, hlen_c, hv_c, hwv_c, hws_c, hqs_c, hsc_c,
      hfl_c, hgb_c, hfr_c, hhidx_c, _⟩
    have hflds := gatesBveHdrRel_scr hrel_c
    have hbhc : bveHeapIdx hc_c = 4133 := bveHeapIdx_eq_of_hdrRel hrel_c ▸ hb_idx
    have hlay_c : WatchStackLayout hc_c.cur_vars.toNat hc_c.wlen.toNat
        vsc_c.watch_vec vsc_c.watch_stk := by
      rw [hflds.2.1, hflds.2.2.1, hwv_c, hws_c]; exact hlay
    refine hGet (hp, lit_c, cr, out_off, ()) m_c Qc Xc
      ⟨hc_c, vsc_c, R, gatesBveHdrRel_bounds hb hrel_c, hlen_c, hlay_c,
        by rw [hflds.2.2.2]; rcases hoo with rfl | rfl <;> exact Nat.le_trans (by decide) hcap,
        by rcases hoo with rfl | rfl <;> decide,
        by rw [hbhc]; rcases hoo with rfl | rfl <;> decide,
        by rw [hbhc]; rcases hoo with rfl | rfl <;> decide,
        by rw [bveHeapIdx_eq_of_hdrRel hrel_c, hflds.2.1]; exact hhidx_c,
        hm_c_out, ?_⟩
    intro ok h' vs' m' hrel' hlen' hval' hwv' hws' hqs' hsc' hfl' hgarb' hslen' hscr_fr'
      hhidx' hm'
    have hgb_cr : ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat cr.toNat := by
      cases neg
      · exact Or.inl ⟨i, hi, hcr ▸ hnb, hcr ▸ rfl⟩
      · exact Or.inr ⟨i, hi, hcr ▸ hnb, hcr ▸ rfl⟩
    have hfr' : ScrFrame vs.scratch_buf vs'.scratch_buf 4002 4138 := by
      refine ⟨hslen'.trans hfr_c.1, fun k hk hor => ?_⟩
      have hk_c : k < vsc_c.scratch_buf.length := hfr_c.1 ▸ hk
      have hne_out : k < out_off.toNat ∨ out_off.toNat + 2 ≤ k := by
        rcases hoo with rfl | rfl
        · rcases hor with hlt | hge
          · exact Or.inl (Nat.lt_trans hlt (by decide : 4002 < 4134))
          · exact Or.inr (Nat.le_trans (by decide : 4136 ≤ 4138) hge)
        · rcases hor with hlt | hge
          · exact Or.inl (Nat.lt_trans hlt (by decide : 4002 < 4136))
          · exact Or.inr hge
      have hne_idx : k ≠ bveHeapIdx hc_c := by
        rw [hbhc]
        rcases hor with hlt | hge
        · exact Nat.ne_of_lt (Nat.lt_trans hlt (by decide : 4002 < 4133))
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4133 < 4138) hge)
      exact (hscr_fr' k hk_c hne_out hne_idx).trans (hfr_c.2 k hk hor)
    have hflds' := gatesBveHdrRel_scr hrel'
    have hm'_box :
        (array (t := i32) h.scratch_buf vs'.scratch_buf ⋆ IteTailBox hp h' vs' R) m' := by
      rw [arrSet_bveElim_ite_split, hflds'.1, hflds.1] at hm'
      exact ite_box_in hm'
    exact hQc ok h' vs' m'
      ⟨gatesBveHdrRel_trans hrel_c hrel', hlen',
        hval'.trans hv_c, hwv'.trans hwv_c, hws'.trans hws_c,
        hqs'.trans hqs_c, hsc'.trans hsc_c,
        bveFlagsRel_trans hfl_c (hv_c ▸ hfl'),
        gateClausesMarkedGarb_trans hgb_c
          (gateClausesMarkedGarb_mono hgarb' (fun x hx => hx ▸ hgb_cr)),
        hfr', by rw [← bveHeapIdx_eq_of_hdrRel hrel_c, ← hflds.2.1]; exact hhidx',
        hm'_box⟩
  have hMatchOpp : ∀ (x y : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (mc : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      IteState h hp vs np nn R hc_c vsc_c mc →
      (∀ (r : BitVec 32) (hc' : FullHdr) (vsc' : ArrVals) (mc' : Mem 64),
        IteState h hp vs np nn R hc' vsc' mc' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        Qc (r, ()) mc') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp_c, x, y, opp_off, opp_n, ()) mc Qc Xc := by
    intro x y hc_c vsc_c m_c Qc Xc hst_c hQc
    have hm_c_out := iteState_unbox hst_c
    rcases hst_c with ⟨hrel_c, hlen_c, hv_c, hwv_c, hws_c, hqs_c, hsc_c,
      hfl_c, hgb_c, hfr_c, hhidx_c, _⟩
    have hflds := gatesBveHdrRel_scr hrel_c
    have hlay_c : WatchStackLayout hc_c.cur_vars.toNat hc_c.wlen.toNat
        vsc_c.watch_vec vsc_c.watch_stk := by
      rw [hflds.2.1, hflds.2.2.1, hwv_c, hws_c]; exact hlay
    have hopp_ok_c : ∀ j < opp_n.toNat,
        GateHdrEntryOk vsc_c.arena (vsc_c.scratch_buf[opp_off.toNat + j]?.getD 0#32) := by
      intro j hj
      have hj4 : opp_off.toNat + j < 4002 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hopp_win
      have hj_len : opp_off.toNat + j < vs.scratch_buf.length :=
        Nat.lt_of_lt_of_le (Nat.lt_trans hj4 (by decide : 4002 < 16384)) hscr_ge
      rw [scrFrame_get_lo hfr_c hj_len hj4]
      exact gateHdrEntryOk_garb hgb_c (hopp_ok j hj)
    refine hMatch (hp, opp_c, x, y, opp_off, opp_n, ()) m_c Qc Xc
      ⟨hc_c, vsc_c, R, gatesBveHdrRel_bounds hb hrel_c,
        by rw [hflds.2.2.2]; exact hcap,
        hlen_c, hlay_c, hopp_win, hopp_n_le, hopp_ok_c,
        by rw [bveHeapIdx_eq_of_hdrRel hrel_c, hflds.2.1]; exact hhidx_c,
        hm_c_out, ?_⟩
    intro r h' vs' m' hrel' hlen' hval' hwv' hws' hqs' hsc' hfl' hgarb' hscr_fr'
      hhidx' hr_bd hm'
    have hgarb_mono : GateClausesMarkedGarb
        (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat) vsc_c.arena vs'.arena := by
      refine gateClausesMarkedGarb_mono hgarb' fun z ⟨j, hj, hnbj, hzj⟩ => ?_
      have hj4 : opp_off.toNat + j < 4002 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hopp_win
      have hj_len : opp_off.toNat + j < vs.scratch_buf.length :=
        Nat.lt_of_lt_of_le (Nat.lt_trans hj4 (by decide : 4002 < 16384)) hscr_ge
      rw [scrFrame_get_lo hfr_c hj_len hj4] at hnbj hzj
      cases neg
      · exact Or.inr ⟨j, hj, hnbj, hzj⟩
      · exact Or.inl ⟨j, hj, hnbj, hzj⟩
    have hflds' := gatesBveHdrRel_scr hrel'
    have hm'_box :
        (array (t := i32) h.scratch_buf vs'.scratch_buf ⋆ IteTailBox hp h' vs' R) m' := by
      rw [arrSet_bveElim_ite_split, hflds'.1, hflds.1] at hm'
      exact ite_box_in hm'
    exact hQc r h' vs' m'
      ⟨gatesBveHdrRel_trans hrel_c hrel', hlen',
        hval'.trans hv_c, hwv'.trans hwv_c, hws'.trans hws_c,
        hqs'.trans hqs_c, hsc'.trans hsc_c,
        bveFlagsRel_trans hfl_c (hv_c ▸ hfl'),
        gateClausesMarkedGarb_trans hgb_c hgarb_mono,
        scrFrame_trans_sub hfr_c hscr_fr' (by decide) (by decide),
        by rw [← bveHeapIdx_eq_of_hdrRel hrel_c, ← hflds.2.1]; exact hhidx',
        hm'_box⟩ hr_bd
  refine wp_congr_expr (iteLoadHdr_eq hp v np nn neg) ?_
  refine iteLoadHdr_wp (kSel := iteFromSel hp np nn neg) (ite_hdr_front hm0) ?_
  refine iteSel7_wp (kMain := iteMain hp h.scratch_buf) ?_
  refine iteGuard2_wp
    (kCnt := iteCountGroup hp h.scratch_buf lit_c opp_c lit_off lit_n opp_off opp_n
      lit_mask opp_mask)
    (hQ_st false h vs m0 hst0) ?_
  refine iteCount_wp hscr_ge hlit_n_le hlit_off hm0_split
    (hQ_st false h vs m0 hst0) ?_
  intro scr_init m_s hfr_init h4133_init hm_init
  have hst_init := iteState_set_scr hst0 scr_init hfr_init
    (by rw [hb_idx, h4133_init, ← hb_idx]; exact hhidx) m_s hm_init
  exact iteI0Group_wp hscr_ge hb_idx hlit_n_le hopp_n_le hlit_off
    hlit_mask hopp_mask hGetLit hMatchOpp hst_init hQ_st

end LeanQbe.T.Examples.Kissat.Proofs.Gates
