/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_bve_elim_clause`
(`Proofs.Gates.kissat_bve_elim_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv8_eq_zero_of_sext32 {x : BitVec 8} (h : x.signExtend 32 = 0#32) : x = 0#8 :=
  BitVec.eq_of_toInt_eq (by rw [← BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 32), h]; rfl)

private theorem decClauseCountHdr_rel (h : FullHdr) (hdr : BitVec 32) :
    GatesBveHdrRel h (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  split
  · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩
  · split
    · split
      · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant - 1#64, by cases h; rfl⟩
      · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩
    · split
      · exact ⟨h.arena_garbage, h.num_irred - 1#64, h.num_redundant, by cases h; rfl⟩
      · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩

private theorem gatesBveHdrRel_cfgEq {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h.CfgEq h' := by
  rcases hr with ⟨_, _, _, rfl⟩; rfl

private theorem set_arena_garbage_of_hdrRel {h h1 : FullHdr} (hr : GatesBveHdrRel h h1)
    (ag : BitVec 64) : GatesBveHdrRel h (h1.set_arena_garbage ag) := by
  rcases hr with ⟨_, ni1, nr1, rfl⟩
  refine ⟨ag, ni1, nr1, ?_⟩
  rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
    a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53,
    a54, a55, a56, a57, a58⟩
  cases d; rfl

@[simp] private theorem decClauseCountHdr_cur_vars (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).cur_vars = h.cur_vars := by
  rcases decClauseCountHdr_rel h hdr with ⟨_, _, _, heq⟩; rw [heq]; rfl

@[simp] private theorem decClauseCountHdr_scratch_cap (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).scratch_cap = h.scratch_cap := by
  rcases decClauseCountHdr_rel h hdr with ⟨_, _, _, heq⟩; rw [heq]; rfl

@[simp] private theorem decClauseCountHdr_flags (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).flags = h.flags := by
  rcases decClauseCountHdr_rel h hdr with ⟨_, _, _, heq⟩; rw [heq]; rfl

@[simp] private theorem decClauseCountHdr_values (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).values = h.values := by
  rcases decClauseCountHdr_rel h hdr with ⟨_, _, _, heq⟩; rw [heq]; rfl

@[simp] private theorem decClauseCountHdr_scratch_buf (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).scratch_buf = h.scratch_buf := by
  rcases decClauseCountHdr_rel h hdr with ⟨_, _, _, heq⟩; rw [heq]; rfl

private theorem bveFlagsRel_set {vals : List (BitVec 8)} {fl0 fl : List (BitVec 32)}
    {uv : BitVec 32} (hrel : BveFlagsRel vals fl0 fl) (huv : uv.toNat < fl0.length)
    (hval' : vals[2 * uv.toNat]?.getD 0#8 = 0#8) :
    BveFlagsRel vals fl0 (fl.set uv.toNat ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32)) := by
  refine ⟨by rw [List.length_set, hrel.1], fun j hj => ?_⟩
  by_cases hjv : j = uv.toNat
  · subst hjv
    have hfl_j : (fl.set uv.toNat ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32))[uv.toNat]? =
        some ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32) := by
      rw [List.getElem?_set_self (hrel.1.symm ▸ huv)]
    have hfl_eq : fl[uv.toNat]'(hrel.1.symm ▸ huv) = fl[uv.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (hrel.1.symm ▸ huv), Option.getD_some]
    rcases hrel.2 uv.toNat huv with heq | ⟨_, hset⟩
    · right; refine ⟨hval', ?_⟩; rw [hfl_j, hfl_eq, heq]
    · right; refine ⟨hval', ?_⟩
      rw [hfl_j, hfl_eq, hset, Option.getD_some, BitVec.or_assoc,
        show (16#32 ||| 16#32) = 16#32 from rfl]
  · rw [List.getElem?_set_ne (by omega)]; exact hrel.2 j hj

private theorem bve_elim_scr_upd {scr0 scri : List (BitVec 32)} {hidx : Nat}
    {hidxv : BitVec 32} {hlen' cv : BitVec 64}
    (hhidxv_eq : hidxv.toNat = hidx)
    (hidx_lt_scr : hidxv.toNat < scri.length)
    (hscr_fr : ScrFrame scr0 scri hidx (hidx + 1))
    (hhidx_le : (scri[hidx]?.getD 0#32).toNat ≤ cv.toNat)
    (hhlen' : (BitVec.setWidth 64 (scri[hidxv.toNat]'hidx_lt_scr)).toNat ≤ cv.toNat →
      hlen'.toNat ≤ cv.toNat) :
    ScrFrame scr0 (scri.set hidxv.toNat (hlen'.setWidth 32)) hidx (hidx + 1) ∧
    ((scri.set hidxv.toNat (hlen'.setWidth 32))[hidx]?.getD 0#32).toNat ≤ cv.toNat := by
  have hhidx_in : (BitVec.setWidth 64 (scri[hidxv.toNat]'hidx_lt_scr)).toNat ≤ cv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    rw [← hhidxv_eq, List.getElem?_eq_getElem hidx_lt_scr, Option.getD_some] at hhidx_le
    exact hhidx_le
  have hhlen_lt := hhlen' hhidx_in
  refine ⟨?_, ?_⟩
  · rw [← hhidxv_eq] at hscr_fr ⊢
    exact scrFrame_trans_sub hscr_fr
      ⟨List.length_set, fun k _ hne => List.getElem?_set_ne (by omega)⟩
      (Nat.le_refl _) (Nat.le_refl _)
  · rw [← hhidxv_eq, List.getElem?_set_self hidx_lt_scr, Option.getD_some]
    exact Nat.le_trans (by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _) hhlen_lt

private abbrev bveClauseMem (hp : BitVec 64) (h h2 : FullHdr) (vs : ArrVals)
    (ar1 fl scr ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h2.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar1 ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
    array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
    array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆
    array (t := i32) h.scratch_buf scr ⋆ R

private def bveLoopInv (hp : BitVec 64) (h h2 : FullHdr) (vs : ArrVals)
    (ar1 : List (BitVec 32)) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ (fl' scr' ws1' : List (BitVec 32)) (ss' : List (BitVec 64)),
    BveFlagsRel vs.values vs.flags fl' ∧
    ScrFrame vs.scratch_buf scr' (bveHeapIdx h) (bveHeapIdx h + 1) ∧
    (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
    ws1'.length = 2 * h.max_vars.toNat ∧ ss'.length = h.max_vars.toNat ∧
    bveClauseMem hp h h2 vs ar1 fl' scr' ws1' ss' R m'

private theorem bve_elim_exit_finish {hp : BitVec 64} {cr : BitVec 32}
    {h h2 : FullHdr} {vs : ArrVals} {ar1 fli scri ws1i : List (BitVec 32)}
    {ssi : List (BitVec 64)} {R : Mem 64 → Prop} {Q : Post []} {mOut : Mem 64}
    (hrel02 : GatesBveHdrRel (h.set_ant_sz 0#64) h2)
    (hlen : ArrLensOk h bveElimClauseArrs vs)
    (har1_len : ar1.length = h.arena_cap.toNat)
    (hfl_len : vs.flags.length = h.max_vars.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hfl_rel : BveFlagsRel vs.values vs.flags fli)
    (hgarb : GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena ar1)
    (hscr_fr : ScrFrame vs.scratch_buf scri (bveHeapIdx h) (bveHeapIdx h + 1))
    (hhidx_le : (scri[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hws1i : ws1i.length = 2 * h.max_vars.toNat)
    (hssi : ssi.length = h.max_vars.toNat)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      GatesBveHdrRel h h' →
      ArrLensOk h' bveElimClauseArrs vs' →
      vs'.values = vs.values → vs'.watch_vec = vs.watch_vec →
      vs'.watch_stk = vs.watch_stk → vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
      BveFlagsRel vs.values vs.flags vs'.flags →
      GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena vs'.arena →
      ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
      Q () m')
    (hmOut : bveClauseMem hp h (h2.set_ant_sz h.ant_sz) vs ar1 fli scri ws1i ssi R mOut) :
    Q () mOut := by
  let vsf := ((((vs.set .arena ar1).set .flags fli).set .scratch_buf scri).set
    .work_stk1 ws1i).set .sim_sig ssi
  have hrel02_rest : GatesBveHdrRel h (h2.set_ant_sz h.ant_sz) := by
    rcases hrel02 with ⟨ag2, ni2, nr2, e⟩
    exact ⟨ag2, ni2, nr2, by rw [e]; cases h; rfl⟩
  have hcfg : h.CfgEq (h2.set_ant_sz h.ant_sz) := gatesBveHdrRel_cfgEq hrel02_rest
  rcases hrel02_rest with ⟨ag2, ni2, nr2, h2f_eq⟩
  have hlenf : ArrLensOk (h2.set_ant_sz h.ant_sz) bveElimClauseArrs vsf :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set
      (arrLensOk_subset_congr_hdr hcfg (fun _ hx => hx) hlen)
      .arena ar1 (by change ar1.length = (h2.set_ant_sz h.ant_sz).arena_cap.toNat
                     rw [h2f_eq]; exact har1_len))
      .flags fli (by change fli.length = (h2.set_ant_sz h.ant_sz).max_vars.toNat
                     rw [h2f_eq]; exact hfl_rel.1.trans hfl_len))
      .scratch_buf scri (by change scri.length = (h2.set_ant_sz h.ant_sz).scratch_cap.toNat
                            rw [h2f_eq]; exact hscr_fr.1.trans hscr_len))
      .work_stk1 ws1i (by change ws1i.length = 2 * (h2.set_ant_sz h.ant_sz).max_vars.toNat
                          rw [h2f_eq]; exact hws1i))
      .sim_sig ssi (by change ssi.length = (h2.set_ant_sz h.ant_sz).max_vars.toNat
                       rw [h2f_eq]; exact hssi)
  refine hQ (h2.set_ant_sz h.ant_sz) vsf mOut ⟨ag2, ni2, nr2, h2f_eq⟩ hlenf rfl rfl rfl rfl rfl
    hfl_rel hgarb hscr_fr hhidx_le ?_
  rw [bveElimClauseArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, Std.ExtHashMap.sep_emp]
  dsimp only [vsf, ArrVals.set, bveClauseMem] at hmOut ⊢
  rw [show (h2.set_ant_sz h.ant_sz).values = h.values by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).flags = h.flags by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).arena = h.arena by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).watch_vec = h.watch_vec by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).watch_stk = h.watch_stk by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).q_stamp = h.q_stamp by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).score = h.score by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).work_stk1 = h.work_stk1 by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).sim_sig = h.sim_sig by rw [h2f_eq]; rfl,
    show (h2.set_ant_sz h.ant_sz).scratch_buf = h.scratch_buf by rw [h2f_eq]; rfl]
  exact sep_cast hmOut (by ac_rfl)

private theorem bve_elim_push_pre {hp hlen_in : BitVec 64} {uv : BitVec 32}
    {h h2 : FullHdr} {vs : ArrVals} {fl' ar1 ws1i scri : List (BitVec 32)}
    {ssi : List (BitVec 64)} {R : Mem 64 → Prop} {Q0 : Post [i64]} {X : XPost} {m3 : Mem 64}
    (hb : GatesBveBounds h) (hrel02 : GatesBveHdrRel (h.set_ant_sz 0#64) h2)
    (hlen : ArrLensOk h bveElimClauseArrs vs)
    (hws1i : ws1i.length = 2 * h.max_vars.toNat)
    (hssi : ssi.length = h.max_vars.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hm3 : bveClauseMem hp h h2 vs ar1 fl' scri ws1i ssi R m3)
    (hPost : ∀ (hlen' : BitVec 64) (ws1' : List (BitVec 32)) (ss' : List (BitVec 64))
        (m4 : Mem 64),
      ws1'.length = 2 * h.max_vars.toNat →
      ss'.length = h.max_vars.toNat →
      (hlen_in.toNat ≤ h.cur_vars.toNat → hlen'.toNat ≤ h.cur_vars.toNat) →
      (Eq (h2.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 ws1' ⋆
        array64 h.sim_sig ss' ⋆ Std.ExtHashMap.emp ⋆
        (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.arena ar1 ⋆ array (t := i32) h.scratch_buf scri ⋆ R)) m4 →
      Q0 (hlen', ()) m4) :
    elimHeapPushSpec (hp, hlen_in, uv, ()) m3 Q0 X := by
  have hb0 : GatesBveBounds (h.set_ant_sz 0#64) :=
    ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8⟩
  have hb2 : GatesBveBounds h2 := gatesBveHdrRel_bounds hb0 hrel02
  rcases hrel02 with ⟨_, _, _, he⟩
  have h2_mv : h2.max_vars = h.max_vars := by rw [he]; rfl
  have h2_wc : h2.wcap = h.wcap := by rw [he]; rfl
  have h2_cv : h2.cur_vars = h.cur_vars := by rw [he]; rfl
  have h2_wl : h2.wlen = h.wlen := by rw [he]; rfl
  have h2_wv : h2.watch_vec = h.watch_vec := by rw [he]; rfl
  have h2_ws : h2.watch_stk = h.watch_stk := by rw [he]; rfl
  have h2_qs : h2.q_stamp = h.q_stamp := by rw [he]; rfl
  have h2_sc : h2.score = h.score := by rw [he]; rfl
  have h2_ws1 : h2.work_stk1 = h.work_stk1 := by rw [he]; rfl
  have h2_ss : h2.sim_sig = h.sim_sig := by rw [he]; rfl
  refine ⟨h2, vs.watch_vec, vs.watch_stk, vs.q_stamp, ws1i, vs.score, ssi, none,
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena ar1 ⋆ array (t := i32) h.scratch_buf scri ⋆ R,
    ⟨⟨hb2.max_vars_lt, hb2.wcap_lt, hb2.cur_vars_le, hb2.wlen_le,
      by rw [h2_mv]; exact hlen .watch_vec (by decide),
      by rw [h2_wc]; exact hlen .watch_stk (by decide),
      by rw [h2_mv]; exact hlen .q_stamp (by decide),
      by rw [h2_mv]; exact hlen .score (by decide)⟩,
     ⟨hb2.max_vars_lt, hb2.cur_vars_le,
      by rw [h2_mv]; exact hws1i, by rw [h2_mv]; exact hssi⟩⟩,
    by dsimp only [BveOccOk]; rw [show h2.ant_sz = 0#64 by rw [he]; rfl]; decide,
    by rw [h2_cv, h2_wl]; exact hlay,
    by dsimp only [bveOccFrame, bveClauseMem] at hm3 ⊢
       rw [h2_wv, h2_ws, h2_qs, h2_sc, h2_ws1, h2_ss]; framecalc,
    fun hlen' ws1' ss' m4 hws1' hss' hhlen' hm4 => ?_⟩
  rw [h2_mv] at hws1' hss'; rw [h2_cv] at hhlen'
  dsimp only [bveOccFrame] at hm4
  rw [h2_wv, h2_ws, h2_qs, h2_sc, h2_ws1, h2_ss] at hm4
  exact hPost hlen' ws1' ss' m4 hws1' hss' hhlen' hm4

/-- Canonical FrameCalc WP proof for `kissat_bve_elim_clause`. -/
public theorem kissat_bve_elim_clause_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveElimClauseSpec a m Q X →
      Func.wp Γ kissat_bve_elim_clause_body a m Q X := by
  rintro ⟨hp, cr, except_lit, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hcr, hlay, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt; have hac := hb.arena_cap_lt
  have hwc := hb.wcap_lt; have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv := hb.cur_vars_le; have hal := hb.arena_len_le
  have hwl := hb.wlen_le; have hscr := hb.scr_min
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hcr2_lt : cr.toNat + 2 < vs.arena.length := by have := hcr.1; wnf_omega
  let sz := vs.arena[cr.toNat + 2]'hcr2_lt
  have hsz_eq : (vs.arena[cr.toNat + 2]?.getD 0#32).toNat = sz.toNat := by
    rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
  have hcr_sz_le : cr.toNat + 3 + sz.toNat ≤ vs.arena.length := hsz_eq ▸ hcr.1
  have hcr_bd : cr.toNat < vs.arena.length := by wnf_omega
  have hsz_bd : sz.toNat < 2 ^ 31 := by wnf_omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hss_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  rw [bveElimClauseArrs] at hm0
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm0
  unfold Func.wp kissat_bve_elim_clause_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ h vs m0 (gatesBveHdrRel_refl h) hlen rfl rfl rfl rfl rfl
          (bveFlagsRel_refl vs.values vs.flags) (gateClausesMarkedGarb_refl _ vs.arena)
          ⟨rfl, fun _ _ _ => rfl⟩ hhidx ?_
        rw [bveElimClauseArrs]
        simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
        exact hm0
    · ftactic =>
        let hdr := vs.arena[cr.toNat]'hcr_bd
        let h0 := h.set_ant_sz 0#64
        refine wp_call_of_spec _ _ (hDec _ _ _ X ?_)
        dsimp only [decClauseCountSpec, vals, Arg.val]
        refine ⟨h0,
          array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
            array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
            array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
            array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
            array64 h.sim_sig vs.sim_sig ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R,
          by framecalc, fun m1 hm1 => ?_⟩
        clear hm0
        let h1 := decClauseCountHdr h0 hdr
        have hrel02_0 : GatesBveHdrRel h0
            ((decClauseCountHdr h0 (vs.arena[cr.toNat]'hcr_bd)).set_arena_garbage
              ((decClauseCountHdr h0 (vs.arena[cr.toNat]'hcr_bd)).arena_garbage + 3#64 +
                (vs.arena[cr.toNat + 2]'hcr2_lt).setWidth 64)) :=
          set_arena_garbage_of_hdrRel (decClauseCountHdr_rel h0 _) _
        let ar1 := vs.arena.set cr.toNat (hdr ||| 0x00080000#32)
        have har1_len : ar1.length = h.arena_cap.toNat := by
          dsimp only [ar1]; rw [List.length_set]; exact har_len
        have hgarb : GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena ar1 := by
          refine ⟨List.length_set, fun i hi => ?_⟩
          by_cases hicr : i = cr.toNat
          · subst hicr; right; refine ⟨rfl, ?_⟩
            rw [List.getElem?_set_self hcr_bd, List.getElem?_eq_getElem hcr_bd, Option.getD_some]
          · left; exact List.getElem?_set_ne (by wnf_omega)
        have hhidx_scr : bveHeapIdx h < vs.scratch_buf.length := by
          rw [hscr_len]; unfold bveHeapIdx
          by_cases h16 : 16384 ≤ h.scratch_cap.toNat
          · rw [ite_eq_left h16]; wnf_omega
          · rw [ite_eq_right h16]; wnf_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pk_ar hpk_ar hpk_len hm_mid m_post hm_post
            clear hm1 hm_mid
            generalize hh2 :
              (decClauseCountHdr h0 (vs.arena[cr.toNat]'hcr_bd)).set_arena_garbage
                ((decClauseCountHdr h0 (vs.arena[cr.toNat]'hcr_bd)).arena_garbage + 3#64 +
                  (vs.arena[cr.toNat + 2]'hcr2_lt).setWidth 64) = h2 at hrel02_0 hm_post ⊢
            clear hh2
            refine wp_join_group (ts := [i32])
              (fun ph m2 => ph.1.toNat = bveHeapIdx h ∧
                bveClauseMem hp h h2 vs ar1 vs.flags vs.scratch_buf vs.work_stk1 vs.sim_sig R m2)
              ?_ ?_
            · rintro _ ⟨hidxv, ⟨⟩⟩ m2 ⟨hhidxv_eq, hm2⟩
              clear hm_post hpk_ar hpk_len pk_ar
              rw [Blocks.get_here]; dsimp only at hhidxv_eq ⊢
              refine wp_loop_group (ts := [i32])
                (fun rem pi mi => pi.1.toNat ≤ sz.toNat ∧ rem = sz.toNat - pi.1.toNat ∧
                  bveLoopInv hp h h2 vs ar1 R mi)
                ?_ ?_
              · rintro J rem ⟨ii, ⟨⟩⟩ mi hL
                  ⟨hii_le, hrem, fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le, hws1i, hssi,
                    hmi⟩
                clear hm2
                rw [Blocks.get_here]; dsimp only at hii_le hrem ⊢
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      clear hQ
                      have hii_lt : ii.toNat < sz.toNat := by wnf_omega
                      have hii1 : (ii + 1#32).toNat = ii.toNat + 1 := by wnf_omega
                      have hidx_lt_scr : hidxv.toNat < scri.length := by
                        rw [hscr_fr.1, hhidxv_eq]; exact hhidx_scr
                      refine wp_join0 (bveLoopInv hp h h2 vs ar1 R) ?_ ?_
                      · intro _ m_end hm_end
                        rw [Blocks.get_here]
                        sym => fsteps; ftactic =>
                          exact hL (sz.toNat - (ii + 1#32).toNat) (ii + 1#32, ()) m_end
                            (by rw [hrem, hii1]; wnf_omega)
                            ⟨by dsimp only; rw [hii1]; wnf_omega, rfl, hm_end⟩
                      · intro J0 hJ0; clear hL
                        have har_idx : cr.toNat + ii.toNat + 3 < ar1.length := by
                          dsimp only [ar1]; rw [List.length_set]; wnf_omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join0 (bveLoopInv hp h h2 vs ar1 R) (fun _ m' hm' => by
                                rw [Blocks.get_here, wp_jump]; exact hJ0 m' hm') ?_
                              intro J1 hJ1; clear hJ0
                              let l := ar1[cr.toNat + ii.toNat + 3]'har_idx
                              let uv := l >>> 1#32
                              have hfli_len : fli.length = h.max_vars.toNat :=
                                hfl_rel.1.trans hfl_len
                              have h1_fl : h1.flags = h.flags := decClauseCountHdr_flags h0 hdr
                              have h1_val : h1.values = h.values := decClauseCountHdr_values h0 hdr
                              have h1_sb : h1.scratch_buf = h.scratch_buf :=
                                decClauseCountHdr_scratch_buf h0 hdr
                              have h1_cv : h1.cur_vars = h.cur_vars :=
                                decClauseCountHdr_cur_vars h0 hdr
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rw [h1_cv] at *
                                    have huv_lt : uv.toNat < h.cur_vars.toNat := by
                                      dsimp only [uv, l]; wnf_omega
                                    have huv_div : uv.toNat =
                                        (ar1[cr.toNat + ii.toNat + 3]'har_idx).toNat / 2 := by
                                      dsimp only [uv, l]; wnf_omega
                                    have huv_val : 2 * uv.toNat < vs.values.length := by wnf_omega
                                    refine wp_join0
                                      (fun m' => ∃ fl' : List (BitVec 32),
                                        BveFlagsRel vs.values vs.flags fl' ∧
                                        bveClauseMem hp h h2 vs ar1 fl' scri ws1i ssi R m')
                                      ?_ ?_
                                    · rintro _ m3 ⟨fl', hfl', hm3⟩
                                      clear hmi
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_call_of_spec _ _ (hPush _ _ _ X ?_)
                                          dsimp only [vals, Arg.val]
                                          refine bve_elim_push_pre hb hrel02_0 hlen hws1i hssi
                                            hlay hm3
                                            fun hlen' ws1' ss' m4 hws1' hss' hhlen' hm4 => ?_
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              have hsu := bve_elim_scr_upd hhidxv_eq hidx_lt_scr
                                                hscr_fr hhidx_le hhlen'
                                              exact ⟨fl', scri.set hidxv.toNat (hlen'.setWidth 32),
                                                ws1', ss', hfl', hsu.1, hsu.2, hws1', hss',
                                                by dsimp only [bveClauseMem]; framecalc⟩
                                    · intro J2 hJ2
                                      clear hJ1 hPush
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hval0 :
                                                vs.values[2 * uv.toNat]?.getD 0#8 = 0#8 := by
                                              rw [List.getElem?_eq_getElem huv_val,
                                                Option.getD_some]
                                              apply bv8_eq_zero_of_sext32
                                              simpa only [huv_div] using
                                                (‹_› : BitVec.signExtend 32 vs.values[_] = _)
                                            refine ⟨_, bveFlagsRel_set (uv := uv) hfl_rel
                                              (by wnf_omega) hval0, ?_⟩
                                            simp only [huv_div]; framecalc
                                        · ftactic => exact ⟨fli, hfl_rel, hmi⟩
                                all_goals ftactic =>
                                  exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le,
                                    hws1i, hssi, hmi⟩
                          · ftactic =>
                              exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le, hws1i, hssi,
                                hmi⟩
                  · ftactic =>
                      clear hL
                      sym => fsteps; ftactic =>
                        exact bve_elim_exit_finish hrel02_0 hlen har1_len hfl_len hscr_len
                          hfl_rel hgarb hscr_fr hhidx_le hws1i hssi hQ
                          (by dsimp only [bveClauseMem]; framecalc)
              · intro J hJ
                rw [wp_jump]
                exact hJ sz.toNat (0#32, ()) m2 ⟨Nat.zero_le _, Nat.sub_zero _,
                  vs.flags, vs.scratch_buf, vs.work_stk1, vs.sim_sig,
                  bveFlagsRel_refl vs.values vs.flags, ⟨rfl, fun _ _ _ => rfl⟩, hhidx,
                  hws1_len, hss_len, hm2⟩
            · intro J hJ
              have h2_sc : h2.scratch_cap = h.scratch_cap := by
                rcases hrel02_0 with ⟨_, _, _, e⟩; rw [e]; rfl
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hc; rw [h2_sc] at hc
                    have h16 : 16384 ≤ h.scratch_cap.toNat := hc
                    exact ⟨by dsimp only [bveHeapIdx]; rw [ite_eq_left h16]; rfl,
                      by dsimp only [ar1, bveClauseMem]; rw [← hpk_ar]
                         simpa only [Std.ExtHashMap.sep_assoc] using hm_post⟩
                · ftactic =>
                    rename_i hc; rw [h2_sc] at hc
                    have h16 : ¬ 16384 ≤ h.scratch_cap.toNat := hc
                    exact ⟨by dsimp only [bveHeapIdx]; rw [ite_eq_right h16]; rfl,
                      by dsimp only [ar1, bveClauseMem]; rw [← hpk_ar]
                         simpa only [Std.ExtHashMap.sep_assoc] using hm_post⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
