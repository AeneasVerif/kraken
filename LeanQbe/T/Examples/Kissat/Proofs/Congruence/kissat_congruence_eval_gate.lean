/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHash
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag0
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation WP Proof (`Proofs.Congruence.kissat_congruence_eval_gate`)

Canonical `Func.wp` proof for `kissat_congruence_eval_gate` against `congEvalGateSpec`.
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

private theorem ev_carve_repr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (array (t := i32) h.repr vs.repr ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m := by
  have hc := ev_carve_single_heap (a := .repr) (by decide) hm
  change (Eq (h.At hp) ⋆ array (t := i32) h.repr vs.repr ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m at hc
  framecalc using hc

private theorem ev_pack_set_repr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.repr repr' ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .repr repr') R m := by
  refine ev_set_single_heap (a := .repr) (by decide) rfl (v := repr') ?_
  change (Eq (h.At hp) ⋆ array (t := i32) h.repr ((vs.set .repr repr').get .repr) ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m
  rw [show (vs.set .repr repr').get .repr = repr' from ArrVals.get_set_self vs .repr repr']
  framecalc using hm

private theorem ev_carve_scr_tl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
  have hm' := ev_carve_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm'
  rw [Std.ExtHashMap.sep_emp] at hm'
  framecalc using hm'

private theorem ev_pack_set_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits tmp' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits tmp') R m := by
  have hsub := ev_overlay_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs.set .tmp_lits tmp') (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      have hsc : (vs.set .tmp_lits tmp') .scratch_buf = vs.scratch_buf :=
        ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs (by decide) tmp'
      have htl : (vs.set .tmp_lits tmp') .tmp_lits = tmp' := ArrVals.get_set_self vs _ _
      change (Eq (h.At hp) ⋆
        (array (t := i32) h.scratch_buf ((vs.set .tmp_lits tmp') .scratch_buf) ⋆
          array (t := i32) h.tmp_lits ((vs.set .tmp_lits tmp') .tmp_lits)) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m
      rw [hsc, htl]
      framecalc using hm)
  have hov : cgOverlay [.scratch_buf, .tmp_lits] (vs.set .tmp_lits tmp') vs =
      vs.set .tmp_lits tmp' := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.scratch_buf, .tmp_lits] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · rw [cgOverlay_not_mem hmem]
      have hne : a ≠ .tmp_lits := fun heq => hmem (heq ▸ List.mem_cons_of_mem _ (by simp))
      exact (ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs hne tmp').symm
  rwa [hov] at hsub

private theorem ev_scr_buf_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hc

private theorem ev_repr_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.repr = h0.repr := congrArg FullHdrCfg.repr hc

private theorem ev_tmp_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hc

private theorem ev_vals_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.values = h0.values := congrArg FullHdrCfg.values hc

private theorem ev_trail_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.trail = h0.trail := congrArg FullHdrCfg.trail hc

private theorem ev_scr_g_lt {scr : List (BitVec 32)} {g : BitVec 64} {g_len k : Nat}
    (hk : g.toNat + k < g_len) (hg : g_len ≤ scr.length) (_hbd : scr.length < 2 ^ 30) :
    (g + BitVec.ofNat 64 k).toNat < scr.length := by bv_omega

private theorem ev_scr_g_get {scr scr0 : List (BitVec 32)} {g : BitVec 64} {g_len k : Nat}
    {v : BitVec 32} (hk : g.toNat + k < g_len) (hg : g_len ≤ scr.length)
    (hbd : scr.length < 2 ^ 30) (hpref : ∀ idx < g_len, scr[idx]? = scr0[idx]?)
    (hget : scr0[g.toNat + k]? = some v) (harr : (g + BitVec.ofNat 64 k).toNat < scr.length) :
    scr[(g + BitVec.ofNat 64 k).toNat]'harr = v := by
  have heq : (g + BitVec.ofNat 64 k).toNat = g.toNat + k := by bv_omega
  have h1 := (hpref (g.toNat + k) hk).trans hget
  rw [← heq, List.getElem?_eq_getElem harr] at h1
  exact Option.some.inj h1

private theorem ev_scr_g2i_lt {scr : List (BitVec 32)} {g : BitVec 64} {i : BitVec 32}
    {g_len : Nat} (hk : g.toNat + 2 + i.toNat < g_len) (hg : g_len ≤ scr.length)
    (_hbd : scr.length < 2 ^ 30) :
    (g + 2#64 + i.setWidth 64).toNat < scr.length := by bv_omega

private theorem ev_scr_g2i_get {scr scr0 : List (BitVec 32)} {g : BitVec 64} {i : BitVec 32}
    {g_len : Nat} {v : BitVec 32} (hk : g.toNat + 2 + i.toNat < g_len) (hg : g_len ≤ scr.length)
    (hpref : ∀ idx < g_len, scr[idx]? = scr0[idx]?)
    (hget : scr0[g.toNat + 2 + i.toNat]? = some v)
    (harr : (g + 2#64 + i.setWidth 64).toNat < scr.length) (hbd : scr.length < 2 ^ 30) :
    scr[(g + 2#64 + i.setWidth 64).toNat]'harr = v := by
  have heq : (g + 2#64 + i.setWidth 64).toNat = g.toNat + 2 + i.toNat := by bv_omega
  have h1 := (hpref (g.toNat + 2 + i.toNat) hk).trans hget
  rw [← heq, List.getElem?_eq_getElem harr] at h1
  exact Option.some.inj h1

/-- Canonical WP proof for `kissat_congruence_eval_gate` (`congEvalGateSpec`). -/
public theorem kissat_congruence_eval_gate_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, congEvalGateSpec args m Q X →
      Func.wp Γ kissat_congruence_eval_gate_body args m Q X := by
  rintro ⟨hp, g, ht_off, ht_sz, next_ep, ctrl_off, ⟨⟩⟩ m Q X
    ⟨maxA, F0, F_cur, h0, vs0, scr0, g_len, R, hmaxA, hlen0, hd0, hclr0, hrepr0,
     hht_pos, hht_bd, hg_lt, hg_ht, hht_le, hpref0, hgat0, hseq0, hin0, hht0, hqctx0,
     hm, hQ⟩
  have hsc := hd0.caps.scratch_cap_lt
  have hmx := hd0.bounds.max_vars_lt
  unfold dimacsBound at hsc hmx
  have hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat :=
    hlen0 .scratch_buf (by decide)
  have hrl0 : vs0.repr.length = 2 * h0.max_vars.toNat := hlen0 .repr (by decide)
  have htl0 : vs0.tmp_lits.length = h0.max_vars.toNat := hlen0 .tmp_lits (by decide)
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hd0.bounds.cur_vars_le
  have ⟨raw_lhs, mword, hg0, hg1, hraw_lt, hbd_g, _, har_cv0, har_max0, _, hrhs_g, hsem0⟩ :=
    hgat0
  have hg0_arr : g.toNat < vs0.scratch_buf.length := by omega
  have hg1_arr : (g + 1#64).toNat < vs0.scratch_buf.length :=
    ev_scr_g_lt (g_len := g_len) (k := 1) (by omega) (by omega) (by omega)
  have hst_g0 : vs0.scratch_buf[g.toNat]'hg0_arr = raw_lhs := by
    have h := (hpref0 g.toNat hg_lt).trans hg0
    rw [List.getElem?_eq_getElem hg0_arr] at h; exact Option.some.inj h
  have hst_g1 : vs0.scratch_buf[g.toNat + 1]'(by omega) = mword := by
    have h := (hpref0 (g.toNat + 1) (by have := (congGateAt_min_step hgat0).2; omega)).trans hg1
    rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hst0 : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs0 :=
    ⟨hlen0, hd0, UnitHdrFrame.refl h0, rfl, hrepr0⟩
  have hok_init : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off.toNat ht_sz.toNat
      scr0 vs0.scratch_buf h0 h0 vs0 vs0 :=
    ⟨hst0, hclr0, (fun idx hi _ => hpref0 idx hi),
      congGateSeqOk_frame_slice (fun idx _ hi => hpref0 idx hi) hseq0,
      congGateInSeq_frame hpref0 hin0,
      (by rw [hpref0 (g.toNat + 1) (by have := (congGateAt_min_step hgat0).2; omega)]),
      (fun _ => hpref0), evCongHtInv_frame_g hht0 hpref0 (fun _ _ => rfl), hqctx0,
      fun _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩⟩
  have hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off.toNat ht_sz.toNat
        scr0 vs0.scratch_buf h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m' := fun r h' vs' m' hok _ huns hm' =>
    hQ r h' vs' m' hok.1.hdr.cfg hok.1.arr_lens hok.1.core hok.2.1 hok.1.hdr.cur_vars
      hok.1.hdr.fuel hok.1.hdr.arena_len hok.1.hdr.tmp_len hok.1.hdr.min_clr_len
      hok.1.hdr.extend_len hok.1.hdr.delayed_len hok.1.hdr.d_eq hok.1.arena_refs hok.1.repr_inv
      hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.1
      hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 (fun _ => hok.2.2.2.2.2.2.2.2.2) huns hm'
  have hQ2 : ∀ h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off.toNat ht_sz.toNat
        scr0 vs0.scratch_buf h0 h' vs0 vs' →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' := fun h' vs' m' hok huns hm' =>
    hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  have hQ0 : Q (0#64, ()) m :=
    hQ_all 0#64 h0 vs0 m hok_init (fun _ => trivial) (fun h => absurd rfl h) hm
  have hm_init := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
  clear hm
  dsimp only [arrAtom] at hm_init
  unfold Func.wp kissat_congruence_eval_gate_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_p0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
        (by simpa only [arrAtom] using hm_init)
      clear hm_init
      refine wp_join_group (ts := [i32])
        (fun (arity, ()) ma => ma = m ∧
          arity = if mword >>> 28 = 3#32 then mword &&& 0x0FFFFFFF#32 else mword &&& 0xFF#32) ?_ ?_
      · rintro _ ⟨arity, ⟨⟩⟩ ma ⟨rfl, har_eq⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i32])
              (fun (gtype, ()) mg => mg = ma ∧
                gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28) ?_ ?_
            · rintro _ ⟨gtype, ⟨⟩⟩ mg ⟨rfl, hgt_eq⟩
              obtain ⟨har_n, har_ge2, hand_g, hxor_g, hite_g⟩ := ev_gate_decode hgat0 hg0 hg1
              rw [← har_eq] at har_n har_ge2 hand_g hxor_g hite_g
              rw [← hgt_eq] at hand_g hxor_g hite_g
              have hscr_ge : g.toNat + 2 + arity.toNat ≤ scr0.length := by
                obtain ⟨r, hr, _⟩ := hrhs_g (arity.toNat - 1) (by omega)
                have hlt := (List.getElem?_eq_some_iff.mp hr).1; omega
              sym =>
                fsteps_nogrp
                · ftactic => exact hQ0
                · ftactic =>
                    c0_hcall hFind
                    refine ⟨F_cur, 2 * h0.cur_vars.toNat, vs0.repr, _, hrepr0,
                      by rw [hst_g0]; exact hraw_lt, ev_carve_repr hm_p0,
                      fun lhs repr1 m1 hrl1 hrepr1 _ hlhs_lt hlhs_eqv hm1 => ?_⟩
                    let vs1 := vs0.set .repr repr1
                    have hm1' : EvHeap h0 hp vs1 R m1 := ev_pack_set_repr hm1
                    have hok1 := evCoreOk_repr hok_init (hrl1.trans hrl0) hrepr1
                    have hlhs_eqv' : LitEquiv (cnfOfClauses F_cur) raw_lhs.toNat lhs.toNat := by
                      rw [← hst_g0]; exact hlhs_eqv
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_loop_inv (ts := [i32])
                          (fun (i, ()) mi => ∃ hi vsi, i.toNat ≤ arity.toNat ∧
                            vsi.scratch_buf = vs0.scratch_buf ∧
                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off.toNat
                              ht_sz.toNat scr0 vs0.scratch_buf h0 hi vs0 vsi ∧
                            (∀ k < i.toNat,
                              (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
                              LitEquiv (cnfOfClauses F_cur)
                                (scr0[g.toNat + 2 + k]?.getD 0#32).toNat
                                (vsi.tmp_lits[k]?.getD 0#32).toNat) ∧
                            EvHeap hi hp vsi R mi)
                          (fun (i, ()) _ => arity.toNat - i.toNat)
                          (fun _ hJi => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨h0, vs1, Nat.zero_le _, rfl, hok1,
                                  fun _ h => absurd h (Nat.not_lt_zero _), hm1'⟩)
                          (fun _ ⟨i, ⟨⟩⟩ mi ⟨hi, vsi, hi_le, hscr_i, hoki, htmp_i, hmi⟩ ihi => by
                            have hsc_i := ev_scr_buf_congr hoki.1.hdr.cfg
                            have hrp_i := ev_repr_congr hoki.1.hdr.cfg
                            have htl_i := ev_tmp_congr hoki.1.hdr.cfg
                            have hsl_i : vsi.scratch_buf.length = hi.scratch_cap.toNat :=
                              hoki.1.arr_lens .scratch_buf (by decide)
                            have hscp_i : hi.scratch_cap = h0.scratch_cap :=
                              congrArg FullHdrCfg.scratch_cap hoki.1.hdr.cfg
                            have hrl_i : vsi.repr.length = 2 * hi.max_vars.toNat :=
                              hoki.1.arr_lens .repr (by decide)
                            have htl_len : vsi.tmp_lits.length = hi.max_vars.toNat :=
                              hoki.1.arr_lens .tmp_lits (by decide)
                            have hmv_i : hi.max_vars = h0.max_vars :=
                              congrArg FullHdrCfg.max_vars hoki.1.hdr.cfg
                            have hcv_i : hi.cur_vars = h0.cur_vars := hoki.1.hdr.cur_vars
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hi_lt : i.toNat < arity.toNat := by omega
                                  have hgi_arr : (g + 2#64 + i.setWidth 64).toNat <
                                      vsi.scratch_buf.length :=
                                    ev_scr_g2i_lt (g_len := g_len) (by omega)
                                      (by rw [hsl_i, hscp_i]; omega) (by rw [hsl_i, hscp_i]; omega)
                                  obtain ⟨rk, hrk_get, hrk_lt⟩ := hrhs_g i.toNat (by omega)
                                  have hgi_norm : (g + 2#64 + i.setWidth 64).toNat =
                                      g.toNat + i.toNat + 2 := by bv_omega
                                  have hgi_arr' : g.toNat + i.toNat + 2 <
                                      vsi.scratch_buf.length := by rw [← hgi_norm]; exact hgi_arr
                                  have hst_gi : vsi.scratch_buf[g.toNat + i.toNat + 2]'hgi_arr' =
                                      rk := by
                                    have h1 := ev_scr_g2i_get (g_len := g_len) (by omega)
                                      (by rw [hsl_i, hscp_i]; omega)
                                      (fun idx hi' => by rw [hscr_i]; exact hpref0 idx hi')
                                      hrk_get hgi_arr (by rw [hsl_i, hscp_i]; omega)
                                    rw [← h1]; congr 1; exact hgi_norm.symm
                                  have hi_zext : (i.setWidth 64).toNat = i.toNat := by bv_omega
                                  have hi_tmp : (i.setWidth 64).toNat < vsi.tmp_lits.length := by
                                    rw [hi_zext, htl_len, hmv_i]; omega
                                  have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
                                  have hmi_sc := ev_carve_single_heap (a := .scratch_buf)
                                    (by decide) hmi
                                  change (Eq (hi.At hp) ⋆
                                    array (t := i32) hi.scratch_buf vsi.scratch_buf ⋆
                                    (ArrSet hi (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsi ⋆
                                      R)) mi at hmi_sc
                                  rw [hsc_i] at hmi_sc
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [← hsc_i] at hmi_sc
                                      have hmi_p := ev_pack_single_heap (a := .scratch_buf)
                                        (by decide) (by simpa only [arrAtom] using hmi_sc)
                                      clear hmi_sc
                                      have hmi_rp := ev_carve_repr hmi_p
                                      rw [hrp_i] at hmi_rp
                                      c0_hcall hFind
                                      refine ⟨F_cur, 2 * h0.cur_vars.toNat, vsi.repr, _,
                                        hcv_i ▸ hoki.1.repr_inv, by rw [hst_gi]; exact hrk_lt,
                                        hmi_rp, fun rj reprj mj hrlj hreprj _ hrj_lt hrj_eqv hmj =>
                                        ?_⟩
                                      rw [← hrp_i] at hmj
                                      let vsj := vsi.set .repr reprj
                                      have hmj' : EvHeap hi hp vsj R mj := ev_pack_set_repr hmj
                                      have hi_tmp_j : (i.setWidth 64).toNat < vsj.tmp_lits.length :=
                                        hi_tmp
                                      have hokj := evCoreOk_repr hoki (hrlj.trans hrl_i)
                                        (congrArg BitVec.toNat hcv_i ▸ hreprj)
                                      have hmj_st := ev_carve_scr_tl hmj'
                                      rw [hsc_i, htl_i] at hmj_st
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rw [show (i + 1 : BitVec 32).toNat = i.toNat + 1
                                              from hi1]
                                            omega
                                        · ftactic =>
                                            rename_i m_new pk' hpk_eq _ hm_new
                                            rw [hpk_eq, ← hsc_i, ← htl_i] at hm_new
                                            let vsk := vsj.set .tmp_lits
                                              (vsj.tmp_lits.set (i.setWidth 64).toNat rj)
                                            have hm_k : EvHeap hi hp vsk R m_new :=
                                              ev_pack_set_tmp (by
                                              have : vsj.scratch_buf = vsi.scratch_buf :=
                                                ArrVals.get_set_ne (a := .repr) (b := .scratch_buf)
                                                  vsi (by decide) reprj
                                              rw [this]
                                              framecalc using hm_new)
                                            have hokk := evCoreOk_tmp hokj (by
                                              change (vsj.tmp_lits.set
                                                (i.setWidth 64).toNat rj).length =
                                                hi.max_vars.toNat
                                              rw [List.length_set]; exact htl_len)
                                            refine ⟨hi, vsk, by
                                              rw [show (i + 1 : BitVec 32).toNat = i.toNat + 1
                                                from hi1]
                                              omega, hscr_i, hokk, fun k hk => ?_, hm_k⟩
                                            rw [show (i + 1 : BitVec 32).toNat = i.toNat + 1
                                              from hi1] at hk
                                            by_cases hki : k = i.toNat
                                            · subst hki
                                              have ht_set : vsk.tmp_lits[i.toNat]?.getD 0#32 = rj :=
                                                by
                                                  change (vsi.tmp_lits.set
                                                    (i.setWidth 64).toNat rj)[
                                                    i.toNat]?.getD 0#32 = rj
                                                  rw [hi_zext, List.getElem?_set_self (by omega),
                                                    Option.getD_some]
                                              rw [ht_set, hrk_get, Option.getD_some]
                                              exact ⟨hrj_lt, by
                                                change LitEquiv (cnfOfClauses F_cur)
                                                  rk.toNat rj.toNat
                                                rw [← hst_gi]; exact hrj_eqv⟩
                                            · have ht_ne : vsk.tmp_lits[k]? = vsi.tmp_lits[k]? := by
                                                change (vsi.tmp_lits.set
                                                  (i.setWidth 64).toNat rj)[k]? =
                                                  vsi.tmp_lits[k]?
                                                rw [hi_zext]
                                                exact List.getElem?_set_ne (Ne.symm hki)
                                              rw [ht_ne]; exact htmp_i k (by omega)
                              · ftactic =>
                                  have hi_eq : i.toNat = arity.toNat := by omega
                                  rw [hi_eq] at htmp_i
                                  let P_post : Tup Val [i32, i32, i32, i32, .bool, .bool] →
                                      Mem 64 → Prop :=
                                    fun (lhs', _iw, htag', har', nh', _ch', ()) mp => ∃ hp' vsp,
                                      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat
                                        ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 hp' vs0
                                        vsp ∧
                                      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype
                                        htag' har' lhs' vsp.tmp_lits) ∧
                                      EvHeap hp' hp vsp R mp
                                  refine wp_join_group P_post ?_ ?_
                                  · rintro _ ⟨lhs', iw, htag', har', nh', ch', ⟨⟩⟩ mp
                                      ⟨hp', vsp, hokp, hgatep, hmp⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group (ts := [i32, .bool, .bool])
                                          (fun (_, _, _, ()) mt => ∃ ht' vst,
                                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat
                                              ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 ht'
                                              vs0 vst ∧
                                            EvHeap ht' hp vst R mt)
                                          (fun _ ⟨_, ch_t, keep_t, ⟨⟩⟩ mt
                                              ⟨ht', vst, hokt, hmt⟩ => by
                                            rw [Blocks.get_here, ← ev_repr_congr hokt.1.hdr.cfg,
                                              ← ev_trail_congr hokt.1.hdr.cfg]
                                            exact ev_trail_wp_any Γ hFind hEnq hg_ht rfl hokt
                                              hmt hQ_all) ?_
                                        intro Jtrail hJtrail
                                        rw [← ev_scr_buf_congr hokp.1.hdr.cfg,
                                          ← ev_repr_congr hokp.1.hdr.cfg,
                                          ← ev_tmp_congr hokp.1.hdr.cfg]
                                        have hscp_p : hp'.scratch_cap = h0.scratch_cap :=
                                          congrArg FullHdrCfg.scratch_cap hokp.1.hdr.cfg
                                        exact ev_hash_wp Γ hFind hEquiv hAndMatch hXorMatch hEnq
                                          (p21 := arity) hmaxA hht_pos hg_lt hg_ht
                                          (hscp_p ▸ hht_le) rfl rfl rfl hokp hgatep hmp hQ2
                                          fun iw_o ch_o keep_o h' vs' m' hok' hm' =>
                                            hJtrail (iw_o, ch_o, keep_o, ()) m' ⟨h', vs', hok', hm'⟩
                                  · intro Jpost hJpost
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rw [← ev_tmp_congr hoki.1.hdr.cfg,
                                            ← ev_vals_congr hoki.1.hdr.cfg]
                                          exact ev_tag0_wp Γ hSort hUnit hEquiv hEnq hg_ht rfl hc
                                            (har_n ▸ har_cv0) (har_n ▸ har_max0) hscr_ge hlhs_lt
                                            (by rwa [hst_g0]) (by rw [hst_g0]; exact hand_g hc)
                                            htmp_i hoki hmi hQ2
                                            fun iw_o har' nh' ch' h' vs' m' hok' hgp' hm' =>
                                              hJpost (lhs, iw_o, gtype, har', nh', ch', ()) m'
                                                ⟨h', vs', hok', hgp', hm'⟩
                                      · ftactic =>
                                          refine wp_join_group P_post
                                            (fun _ ⟨l', iw', ht', ha', nh', ch', ⟨⟩⟩ mj h => by
                                              dsimp only [Blocks.get]
                                              exact hJpost (l', iw', ht', ha', nh', ch', ()) mj h)
                                            ?_
                                          intro J39 hJ39
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_group (ts := [])
                                                (fun () m2 => m2 = mi)
                                                (fun _ ⟨⟩ m2 hm2 => by
                                                  subst hm2
                                                  dsimp only [Blocks.get]
                                                  have ht2 : gtype = 2#32 →
                                                      scr0[g.toNat + 1]?.getD 0#32 >>> 28 = 2#32 :=
                                                    fun hg2 => by
                                                      by_cases h3 : mword >>> 28 = 3#32
                                                      · simp [h3] at hgt_eq
                                                        rw [hg2] at hgt_eq; cases hgt_eq
                                                      · rw [ite_eq_right_of_eq_false _ _
                                                            (eq_false h3)] at hgt_eq
                                                        rw [hg1, Option.getD_some, ← hgt_eq, hg2]
                                                  have hstr0 : gtype = 2#32 →
                                                      congGateStride
                                                        (scr0[g.toNat + 1]?.getD 0#32) = 3 :=
                                                    fun hg2 => by
                                                      have hm2' : (mword >>> 28).toNat = 2 := by
                                                        have := ht2 hg2
                                                        rw [hg1, Option.getD_some] at this
                                                        rw [this]; decide
                                                      have har3 : congGateArity mword = 3 := by
                                                        rcases hsem0 with
                                                          ⟨⟨h0', _⟩ | ⟨h3, _⟩, _⟩ |
                                                          ⟨h1', _, _, _⟩ | ⟨_, ha3, _⟩ <;>
                                                          first | exact absurd hm2' (by omega) |
                                                            exact ha3
                                                      rw [hg1, Option.getD_some]
                                                      unfold congGateStride
                                                      split <;> first | rfl | exact har3
                                                  exact ev_tag2_wp Γ hUnit hEquiv hEnq hAddBin
                                                    hDenseProp rfl hg_ht ht2 hstr0 (by omega)
                                                    (by omega) hlhs_lt hlhs_eqv' hite_g htmp_i hoki
                                                    hmi hQ2
                                                    fun lhs' htag' har' nh' ch' h' vs' m' hok' hgp'
                                                      hm' =>
                                                    hJ39 (lhs', i, htag', har', nh', ch', ()) m'
                                                      ⟨h', vs', hok', hgp', hm'⟩)
                                                (fun J40 hJ40 => by
                                                  rw [← ev_tmp_congr hoki.1.hdr.cfg,
                                                    ← ev_vals_congr hoki.1.hdr.cfg]
                                                  exact ev_tag1_wp Γ hSort hUnit hEquiv hEnq hg_ht
                                                    rfl (har_n ▸ har_cv0) (har_n ▸ har_max0)
                                                    hscr_ge hlhs_lt hlhs_eqv' hxor_g htmp_i hoki hmi
                                                    hQ2
                                                    (fun lhs' iw' htag' har' nh' ch' h' vs' m' hok'
                                                      hgp' hm' =>
                                                      hJ39 (lhs', iw', htag', har', nh', ch', ())
                                                        m' ⟨h', vs', hok', hgp', hm'⟩)
                                                    (hJ40 () mi rfl)))
            · intro Jg hJg
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have h3 : mword >>> 28 = 3#32 := by simpa [hst_g1] using hc
                    exact ⟨rfl, by simp [h3]⟩
                · ftactic =>
                    have hn3 : mword >>> 28 ≠ 3#32 := by simpa [hst_g1] using hc
                    rw [hst_g1]; exact ⟨rfl, by simp [hn3]⟩
      · intro Ja hJa
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h3 : mword >>> 28 = 3#32 := by simpa [hst_g1] using hc
              rw [hst_g1]; exact ⟨rfl, by simp [h3]⟩
          · ftactic =>
              have hn3 : mword >>> 28 ≠ 3#32 := by simpa [hst_g1] using hc
              rw [hst_g1]; exact ⟨rfl, by simp [hn3]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
