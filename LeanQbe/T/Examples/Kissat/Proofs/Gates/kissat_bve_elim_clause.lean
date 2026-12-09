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
  rcases hr with ⟨ag', ni', nr', rfl⟩
  rfl

private theorem set_arena_garbage_of_hdrRel {h h1 : FullHdr} (hr : GatesBveHdrRel h h1)
    (ag : BitVec 64) : GatesBveHdrRel h (h1.set_arena_garbage ag) := by
  rcases hr with ⟨ag1, ni1, nr1, rfl⟩
  refine ⟨ag, ni1, nr1, ?_⟩
  rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
    a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53,
    a54, a55, a56, a57, a58⟩
  cases d; rfl

@[simp] private theorem decClauseCountHdr_cur_vars (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).cur_vars = h.cur_vars := by
  rcases decClauseCountHdr_rel h hdr with ⟨_, _, _, heq⟩; rw [heq]; rfl

@[simp] private theorem decClauseCountHdr_max_vars (h : FullHdr) (hdr : BitVec 32) :
    (decClauseCountHdr h hdr).max_vars = h.max_vars := by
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
    (hval : vals[((uv.setWidth 64) <<< (1 : Nat)).toNat]?.getD 0#8 = 0#8) :
    BveFlagsRel vals fl0 (fl.set uv.toNat ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32)) := by
  refine ⟨by rw [List.length_set, hrel.1], fun j hj => ?_⟩
  by_cases hjv : j = uv.toNat
  · subst hjv
    have hfl_j : (fl.set uv.toNat ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32))[uv.toNat]? =
        some ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32) := by
      rw [List.getElem?_set_self (hrel.1.symm ▸ huv)]
    have hfl_eq : fl[uv.toNat]'(hrel.1.symm ▸ huv) = fl[uv.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (hrel.1.symm ▸ huv), Option.getD_some]
    have hval' : vals[2 * uv.toNat]?.getD 0#8 = 0#8 := by
      simpa [show ((uv.setWidth 64) <<< (1 : Nat)).toNat = 2 * uv.toNat from by grind] using hval
    rcases hrel.2 uv.toNat huv with heq | ⟨_, hset⟩
    · right; refine ⟨hval', ?_⟩
      rw [hfl_j, hfl_eq, heq]
    · right; refine ⟨hval', ?_⟩
      rw [hfl_j, hfl_eq, hset, Option.getD_some, BitVec.or_assoc,
        show (16#32 ||| 16#32) = 16#32 from rfl]
  · rw [List.getElem?_set_ne (by omega)]
    exact hrel.2 j hj

/-- Canonical FrameCalc WP proof for `kissat_bve_elim_clause`. -/
public theorem kissat_bve_elim_clause_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveElimClauseSpec a m Q X →
      Func.wp Γ kissat_bve_elim_clause_body a m Q X := by
  rintro ⟨hp, cr, except_lit, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hcr, hlay, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  have hwc := hb.wcap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv := hb.cur_vars_le
  have hal := hb.arena_len_le
  have hwl := hb.wlen_le
  have hscr := hb.scr_min
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hcr_sz_le0 : cr.toNat + 3 + (vs.arena[cr.toNat + 2]?.getD 0#32).toNat ≤
      vs.arena.length := hcr.1
  have hcr2_lt : cr.toNat + 2 < vs.arena.length := by omega
  let sz := vs.arena[cr.toNat + 2]'hcr2_lt
  have hsz_eq : (vs.arena[cr.toNat + 2]?.getD 0#32).toNat = sz.toNat := by
    rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
  have hcr_sz_le : cr.toNat + 3 + sz.toNat ≤ vs.arena.length := hsz_eq ▸ hcr_sz_le0
  have hcr_bd : cr.toNat < vs.arena.length := by omega
  have hsz_bd : sz.toNat < 2 ^ 31 := by omega
  let vals0 := vs.values
  let fl0 := vs.flags
  let ar0 := vs.arena
  let wv0 := vs.watch_vec
  let ws0 := vs.watch_stk
  let qs0 := vs.q_stamp
  let sc0 := vs.score
  let ws10 := vs.work_stk1
  let ss0 := vs.sim_sig
  let scr0 := vs.scratch_buf
  have hvals_len : vals0.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : fl0.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwv_len : wv0.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : ws0.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hqs_len : qs0.length = h.max_vars.toNat := hlen .q_stamp (by decide)
  have hsc_len : sc0.length = h.max_vars.toNat := hlen .score (by decide)
  have hws1_len : ws10.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hss_len : ss0.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hscr_len : scr0.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  rw [bveElimClauseArrs] at hm0
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm0
  unfold Func.wp kissat_bve_elim_clause_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ h vs m0 (gatesBveHdrRel_refl h) hlen rfl rfl rfl rfl rfl
          (bveFlagsRel_refl vals0 fl0) (gateClausesMarkedGarb_refl _ ar0)
          ⟨rfl, fun _ _ _ => rfl⟩ hhidx ?_
        rw [bveElimClauseArrs]
        simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
        framecalc
    · ftactic =>
        let hdr := ar0[cr.toNat]'(by omega)
        let h0 := h.set_ant_sz 0#64
        refine wp_call_of_spec _ _ (hDec _ _ _ X ?_)
        dsimp only [decClauseCountSpec, vals, Arg.val]
        refine ⟨h0,
          array (t := i8) h.values vals0 ⋆ array (t := i32) h.flags fl0 ⋆
            array (t := i32) h.arena ar0 ⋆ array (t := i32) h.watch_vec wv0 ⋆
            array (t := i32) h.watch_stk ws0 ⋆ array (t := i32) h.q_stamp qs0 ⋆
            array64 h.score sc0 ⋆ array (t := i32) h.work_stk1 ws10 ⋆
            array64 h.sim_sig ss0 ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R,
          by framecalc, fun m1 hm1 => ?_⟩
        let h1 := decClauseCountHdr h0 hdr
        have hrel01 : GatesBveHdrRel h0 h1 := decClauseCountHdr_rel h0 hdr
        rcases hrel01 with ⟨ag1, ni1, nr1, h1_eq⟩
        have hrel01' : GatesBveHdrRel h0 h1 := ⟨ag1, ni1, nr1, h1_eq⟩
        let h2 := h1.set_arena_garbage (h1.arena_garbage + 3#64 + sz.setWidth 64)
        have hrel02_0 : GatesBveHdrRel h0 h2 :=
          set_arena_garbage_of_hdrRel hrel01' _
        have h2_ant : h2.ant_sz = 0#64 := by
          rcases hrel02_0 with ⟨ag2, ni2, nr2, h2_eq⟩
          rw [h2_eq]; rfl
        have hrel02_rest : GatesBveHdrRel h (h2.set_ant_sz h.ant_sz) := by
          rcases hrel02_0 with ⟨ag2, ni2, nr2, h2_eq⟩
          refine ⟨ag2, ni2, nr2, ?_⟩
          rw [h2_eq]
          cases h; rfl
        have hcfg02_rest : h.CfgEq (h2.set_ant_sz h.ant_sz) :=
          gatesBveHdrRel_cfgEq hrel02_rest
        have hb0 : GatesBveBounds h0 :=
          ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8⟩
        have hb2 : GatesBveBounds h2 := gatesBveHdrRel_bounds hb0 hrel02_0
        have h2_ptr : h2.values = h.values ∧ h2.flags = h.flags ∧ h2.arena = h.arena ∧
            h2.watch_vec = h.watch_vec ∧ h2.watch_stk = h.watch_stk ∧ h2.q_stamp = h.q_stamp ∧
            h2.score = h.score ∧ h2.work_stk1 = h.work_stk1 ∧ h2.sim_sig = h.sim_sig ∧
            h2.scratch_buf = h.scratch_buf ∧ h2.cur_vars = h.cur_vars ∧
            h2.max_vars = h.max_vars ∧ h2.wcap = h.wcap ∧ h2.wlen = h.wlen ∧
            h2.arena_cap = h.arena_cap ∧ h2.arena_len = h.arena_len ∧
            h2.scratch_cap = h.scratch_cap := by
          rcases hrel02_0 with ⟨ag2, ni2, nr2, h2_eq⟩
          rw [h2_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl⟩
        let ar1 := ar0.set cr.toNat (hdr ||| 0x00080000#32)
        have har1_len : ar1.length = h.arena_cap.toNat := by simp [ar1, ar0, har_len]
        have hgarb : GateClausesMarkedGarb (fun i => i = cr.toNat) ar0 ar1 := by
          refine ⟨by simp [ar1], fun i hi => ?_⟩
          by_cases hicr : i = cr.toNat
          · subst hicr; right; refine ⟨rfl, ?_⟩
            rw [List.getElem?_set_self (by omega)]
            simp [hdr, List.getElem?_eq_getElem (by omega : cr.toNat < ar0.length)]
          · left; exact List.getElem?_set_ne (by omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pk_ar hpk_ar _ _ m_post hm_post
            have hpk_ar_eq : pk_ar = ar1 := hpk_ar
            rw [← h2_ptr.1, ← h2_ptr.2.1, ← h2_ptr.2.2.1, ← h2_ptr.2.2.2.1,
              ← h2_ptr.2.2.2.2.1, ← h2_ptr.2.2.2.2.2.1, ← h2_ptr.2.2.2.2.2.2.1,
              ← h2_ptr.2.2.2.2.2.2.2.1, ← h2_ptr.2.2.2.2.2.2.2.2.1,
              ← h2_ptr.2.2.2.2.2.2.2.2.2.1] at hm_post
            refine wp_join_group (ts := [i32])
              (fun (hidxv, _) m2 => hidxv.toNat = bveHeapIdx h ∧
                (Eq (h2.At hp) ⋆ array (t := i8) h2.values vals0 ⋆
                  array (t := i32) h2.flags fl0 ⋆ array (t := i32) h2.arena ar1 ⋆
                  array (t := i32) h2.watch_vec wv0 ⋆ array (t := i32) h2.watch_stk ws0 ⋆
                  array (t := i32) h2.q_stamp qs0 ⋆ array64 h2.score sc0 ⋆
                  array (t := i32) h2.work_stk1 ws10 ⋆ array64 h2.sim_sig ss0 ⋆
                  array (t := i32) h2.scratch_buf scr0 ⋆ R) m2)
              ?_ ?_
            · rintro _ ⟨hidxv, ⟨⟩⟩ m2 ⟨hhidxv_eq, hm2⟩
              rw [Blocks.get_here]; dsimp only
              refine wp_loop_group (ts := [i32])
                (fun rem (ii, _) mi => ii.toNat ≤ sz.toNat ∧ rem = sz.toNat - ii.toNat ∧
                  ∃ (fli scri ws1i : List (BitVec 32)) (ssi : List (BitVec 64)),
                    BveFlagsRel vals0 fl0 fli ∧
                    ScrFrame scr0 scri (bveHeapIdx h) (bveHeapIdx h + 1) ∧
                    (scri[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
                    ws1i.length = 2 * h.max_vars.toNat ∧ ssi.length = h.max_vars.toNat ∧
                    (Eq (h2.At hp) ⋆ array (t := i8) h2.values vals0 ⋆
                      array (t := i32) h2.flags fli ⋆ array (t := i32) h2.arena ar1 ⋆
                      array (t := i32) h2.watch_vec wv0 ⋆ array (t := i32) h2.watch_stk ws0 ⋆
                      array (t := i32) h2.q_stamp qs0 ⋆ array64 h2.score sc0 ⋆
                      array (t := i32) h2.work_stk1 ws1i ⋆ array64 h2.sim_sig ssi ⋆
                      array (t := i32) h2.scratch_buf scri ⋆ R) mi)
                ?_ ?_
              · rintro J rem ⟨ii, ⟨⟩⟩ mi hL ⟨hii_le, rfl, fli, scri, ws1i, ssi, hfl_rel, hscr_fr,
                    hhidx_le, hws1i, hssi, hmi⟩
                rw [Blocks.get_here]; dsimp only
                let LoopInv : Mem 64 → Prop := fun m' =>
                  ∃ (fl' scr' ws1' : List (BitVec 32)) (ss' : List (BitVec 64)),
                    BveFlagsRel vals0 fl0 fl' ∧
                    ScrFrame scr0 scr' (bveHeapIdx h) (bveHeapIdx h + 1) ∧
                    (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
                    ws1'.length = 2 * h.max_vars.toNat ∧ ss'.length = h.max_vars.toNat ∧
                    (Eq (h2.At hp) ⋆ array (t := i8) h2.values vals0 ⋆
                      array (t := i32) h2.flags fl' ⋆ array (t := i32) h2.arena ar1 ⋆
                      array (t := i32) h2.watch_vec wv0 ⋆ array (t := i32) h2.watch_stk ws0 ⋆
                      array (t := i32) h2.q_stamp qs0 ⋆ array64 h2.score sc0 ⋆
                      array (t := i32) h2.work_stk1 ws1' ⋆ array64 h2.sim_sig ss' ⋆
                      array (t := i32) h2.scratch_buf scr' ⋆ R) m'
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hii_lt' : ii.toNat < sz.toNat := by grind
                      have hidx_lt_scr : hidxv.toNat < scri.length := by
                        rw [hscr_fr.1, hscr_len, hhidxv_eq]; unfold bveHeapIdx
                        by_cases h16 : 16384 ≤ h.scratch_cap.toNat <;> simp [h16] <;> omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join0 LoopInv ?_ ?_
                          · rintro _ m_end ⟨fl', scr', ws1', ss', hfl', hscr', hhidx', hws1',
                              hss', hm_end⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hL (sz.toNat - (ii + 1#32).toNat) (ii + 1#32, ()) m_end
                                  (by grind) ⟨by grind, rfl, fl', scr', ws1', ss', hfl', hscr',
                                    hhidx', hws1', hss', hm_end⟩
                          · intro J0 hJ0
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join0 LoopInv (fun _ m' hm' => by
                                    rw [Blocks.get_here, wp_jump]; exact hJ0 m' hm') ?_
                                  intro J1 hJ1
                                  have har_idx : cr.toNat + ii.toNat + 3 < ar1.length := by omega
                                  let l := ar1[cr.toNat + ii.toNat + 3]'har_idx
                                  let uv := l >>> 1#32
                                  have hfli_len : fli.length = h.max_vars.toNat :=
                                    hfl_rel.1.trans hfl_len
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have huv_lt : uv.toNat < h.cur_vars.toNat := by
                                          have h0_cv : h0.cur_vars = h.cur_vars := rfl
                                          simp only [decClauseCountHdr_cur_vars, h0_cv] at *
                                          grind
                                        have huv_fl : uv.toNat < fli.length := by omega
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have huv_shl : (uv.setWidth 64 <<< (1 : Nat)).toNat =
                                                  2 * uv.toNat := by grind
                                              have huv_val : (uv.setWidth 64 <<< (1 : Nat)).toNat <
                                                  vals0.length := by omega
                                              refine wp_join0
                                                (fun m' => ∃ fl' : List (BitVec 32),
                                                  BveFlagsRel vals0 fl0 fl' ∧
                                                  (Eq (h2.At hp) ⋆
                                                    array (t := i8) h2.values vals0 ⋆
                                                    array (t := i32) h2.flags fl' ⋆
                                                    array (t := i32) h2.arena ar1 ⋆
                                                    array (t := i32) h2.watch_vec wv0 ⋆
                                                    array (t := i32) h2.watch_stk ws0 ⋆
                                                    array (t := i32) h2.q_stamp qs0 ⋆
                                                    array64 h2.score sc0 ⋆
                                                    array (t := i32) h2.work_stk1 ws1i ⋆
                                                    array64 h2.sim_sig ssi ⋆
                                                    array (t := i32) h2.scratch_buf scri ⋆
                                                    R) m')
                                                ?_ ?_
                                              · rintro _ m3 ⟨fl', hfl', hm3⟩
                                                rw [Blocks.get_here]; dsimp only
                                                have hlay2 : WatchStackLayout h2.cur_vars.toNat
                                                    h2.wlen.toNat wv0 ws0 := by
                                                  rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.1,
                                                    h2_ptr.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                                  exact hlay
                                                have hb2_mv : h2.max_vars = h.max_vars :=
                                                  h2_ptr.2.2.2.2.2.2.2.2.2.2.2.1
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine wp_call_of_spec _ _
                                                      (hPush _ _ _ X ?_)
                                                    dsimp only [elimHeapPushSpec, vals, Arg.val]
                                                    refine ⟨h2, wv0, ws0, qs0, ws1i, sc0, ssi, none,
                                                      array (t := i8) h2.values vals0 ⋆
                                                        array (t := i32) h2.flags fl' ⋆
                                                        array (t := i32) h2.arena ar1 ⋆
                                                        array (t := i32) h2.scratch_buf scri ⋆ R,
                                                      ?_, by simp [BveOccOk, h2_ant], hlay2,
                                                      by dsimp only [bveOccFrame]; framecalc,
                                                      fun hlen' ws1' ss' m4 hws1' hss' hhlen'
                                                        hm4 => ?_⟩
                                                    · refine ⟨⟨hb2.max_vars_lt, hb2.wcap_lt,
                                                        hb2.cur_vars_le, hb2.wlen_le, ?_, ?_, ?_,
                                                        ?_⟩, ⟨hb2.max_vars_lt, hb2.cur_vars_le,
                                                        ?_, ?_⟩⟩
                                                      · rw [hb2_mv]; exact hwv_len
                                                      · rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                                        exact hws_len
                                                      · rw [hb2_mv]; exact hqs_len
                                                      · rw [hb2_mv]; exact hsc_len
                                                      · rw [hb2_mv]; exact hws1i
                                                      · rw [hb2_mv]; exact hssi
                                                    · rw [hb2_mv] at hws1' hss'
                                                      dsimp only [bveOccFrame] at hm4
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          rename_i scr1 hscr1_eq _ hm5
                                                          have hhidx_in : (BitVec.setWidth 64
                                                              scri[hidxv.toNat]).toNat ≤
                                                              h2.cur_vars.toNat := by
                                                            rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.1]
                                                            rw [← hhidxv_eq,
                                                              List.getElem?_eq_getElem hidx_lt_scr,
                                                              Option.getD_some] at hhidx_le
                                                            grind
                                                          have hhlen_lt := hhlen' hhidx_in
                                                          refine ⟨fl', scr1, ws1', ss', hfl', ?_,
                                                            ?_, hws1', hss', by framecalc⟩
                                                          · rw [hscr1_eq, ← hhidxv_eq]
                                                            have hscr_fr' := hscr_fr
                                                            rw [← hhidxv_eq] at hscr_fr'
                                                            exact scrFrame_trans_sub hscr_fr'
                                                              ⟨by rw [List.length_set],
                                                                fun k hk hne => by
                                                                  rw [List.getElem?_set_ne
                                                                    (by omega)]⟩
                                                              (Nat.le_refl _) (Nat.le_refl _)
                                                          · rw [hscr1_eq, ← hhidxv_eq,
                                                              List.getElem?_set_self hidx_lt_scr,
                                                              Option.getD_some]
                                                            have hhlen_lt' := hhlen_lt
                                                            have h2_cv :=
                                                              h2_ptr.2.2.2.2.2.2.2.2.2.2.1
                                                            rw [h2_cv] at hhlen_lt'
                                                            grind
                                              · intro J2 hJ2
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hval0 : vals0[(uv.setWidth 64 <<<
                                                          (1 : Nat)).toNat]?.getD 0#8 = 0#8 := by
                                                        rw [List.getElem?_eq_getElem huv_val,
                                                          Option.getD_some]
                                                        grind
                                                      exact ⟨_, bveFlagsRel_set (uv := uv) hfl_rel
                                                        (by omega) hval0, by framecalc⟩
                                                  · ftactic => exact ⟨fli, hfl_rel, by framecalc⟩
                                          · ftactic =>
                                              exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr,
                                                hhidx_le, hws1i, hssi, hmi⟩
                                          · ftactic =>
                                              exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr,
                                                hhidx_le, hws1i, hssi, hmi⟩
                                          · ftactic =>
                                              exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr,
                                                hhidx_le, hws1i, hssi, hmi⟩
                                    · ftactic =>
                                        exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le,
                                          hws1i, hssi, hmi⟩
                              · ftactic =>
                                  exact ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le,
                                    hws1i, hssi, hmi⟩
                  · ftactic =>
                      let vsf := ((((vs.set .arena ar1).set .flags fli).set .scratch_buf scri).set
                        .work_stk1 ws1i).set .sim_sig ssi
                      let h2f := h2.set_ant_sz h.ant_sz
                      have hfli_len : fli.length = h.max_vars.toNat := hfl_rel.1.trans hfl_len
                      have hscri_len : scri.length = h.scratch_cap.toNat :=
                        hscr_fr.1.trans hscr_len
                      have hlenf : ArrLensOk h2f bveElimClauseArrs vsf := by
                        refine arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set
                          (arrLensOk_set
                            (arrLensOk_subset_congr_hdr hcfg02_rest (fun _ hx => hx) hlen)
                            .arena ar1 ?_)
                          .flags fli ?_)
                          .scratch_buf scri ?_)
                          .work_stk1 ws1i ?_)
                          .sim_sig ssi ?_
                        · change ar1.length = h2.arena_cap.toNat
                          rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact har1_len
                        · change fli.length = h2.max_vars.toNat
                          rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfli_len
                        · change scri.length = h2.scratch_cap.toNat
                          rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hscri_len
                        · change ws1i.length = 2 * h2.max_vars.toNat
                          rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.2.1]; exact hws1i
                        · change ssi.length = h2.max_vars.toNat
                          rw [h2_ptr.2.2.2.2.2.2.2.2.2.2.2.1]; exact hssi
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hQ h2f vsf _ hrel02_rest hlenf rfl rfl rfl rfl rfl hfl_rel hgarb
                            hscr_fr hhidx_le ?_
                          rw [bveElimClauseArrs]
                          simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
                          dsimp only [vsf, ArrVals.set, h2f]
                          framecalc
              · intro J hJ
                simp only [wp_jump]
                exact hJ sz.toNat (0#32, ()) m2 ⟨by simp, rfl, fl0, scr0, ws10, ss0,
                  bveFlagsRel_refl vals0 fl0, ⟨rfl, fun _ _ _ => rfl⟩, hhidx, hws1_len, hss_len,
                  hm2⟩
            · intro J hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hc
                    rw [decClauseCountHdr_scratch_cap] at hc
                    have h16 : 16384 ≤ h.scratch_cap.toNat := hc
                    exact ⟨by simp [bveHeapIdx, h16],
                      by rw [← hpk_ar_eq]; simpa only [Std.ExtHashMap.sep_assoc] using hm_post⟩
                · ftactic =>
                    rename_i hc
                    rw [decClauseCountHdr_scratch_cap] at hc
                    have h16 : ¬ 16384 ≤ h.scratch_cap.toNat := hc
                    exact ⟨by simp [bveHeapIdx, h16],
                      by rw [← hpk_ar_eq]; simpa only [Std.ExtHashMap.sep_assoc] using hm_post⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
