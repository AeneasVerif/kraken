/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_merge
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Congruence Worklist Helpers & Invariants (`Proofs.Congruence.WorklistHelpers`)

Disjoint acyclic FIFO occurrence-bucket invariants (`CongOccListsOk`, `WlMergeBktOk`),
FrameCalc V2 `WlStOk` / `EvHeap` framing helpers, control-block arithmetic, and state-transition
lemmas shared by `WorklistInit`, `WorklistPhases`, `kissat_congruence_worklist_extract`, and
`kissat_congruence_worklist_merge`.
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
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Small BitVec / List / Gate Sequence Utilities -/

public theorem wl_getElem_congr {α : Type _} {xs : List α} {i j : Nat}
    (heq : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

public theorem wl_bv64_shl1_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  change (x <<< (1#64 : BitVec 64).toNat).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem wl_bv32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  bv_alg

public theorem wl_zext32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  bv_alg

public theorem wl_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

public theorem wl_scap_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.scratch_cap = h0.scratch_cap :=
  congrArg FullHdrCfg.scratch_cap hcfg

public theorem wl_scr_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.scratch_buf = h0.scratch_buf :=
  congrArg FullHdrCfg.scratch_buf hcfg

private theorem wl_repr_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.repr = h0.repr :=
  congrArg FullHdrCfg.repr hcfg

public theorem wl_vals_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.values = h0.values :=
  congrArg FullHdrCfg.values hcfg

private theorem wl_trl_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.trail = h0.trail :=
  congrArg FullHdrCfg.trail hcfg

private theorem wl_nd_read {scr : List (BitVec 32)} {k : BitVec 64} {n : Nat} (d : BitVec 32)
    (hk : k.toNat = n) (hlt : n < scr.length) :
    scr[k.toNat]'(hk ▸ hlt) = scr[n]?.getD d := by
  rw [wl_getElem_congr hk (hk ▸ hlt) hlt, List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem wl_bv32_and_sub1_lt {occ_bkt : Nat} (ho_pos : 0 < occ_bkt)
    (hpow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p) (x : BitVec 32) :
    (x &&& (BitVec.ofNat 32 occ_bkt - 1#32)).toNat < occ_bkt := by
  rw [cong_and_sub1_u32_eq_mod hpow]; exact Nat.mod_lt _ ho_pos

private theorem wl_bv32_ofNat_ne_sent {n : Nat} (hn : n < 2 ^ 32 - 1) :
    BitVec.ofNat 32 n ≠ 0xFFFFFFFF#32 := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1; omega

private theorem congGateInSeq_le {scr : List (BitVec 32)} {g_len t k : Nat}
    (hin : CongGateInSeq scr g_len t k) : k ≤ t := by
  induction hin with
  | here _ => exact Nat.le_refl _
  | step _ _ ih => omega

public theorem congGateInSeq_step_next {scr : List (BitVec 32)} {g_len g k : Nat}
    (hin : CongGateInSeq scr g_len g k)
    (hlt : g + 2 + congGateStride (scr[g + 1]?.getD 0#32) < g_len) :
    CongGateInSeq scr g_len (g + 2 + congGateStride (scr[g + 1]?.getD 0#32)) k := by
  induction hin with
  | here hg => exact .step (by omega) (.here hlt)
  | step h1 _ ih => exact .step h1 ih

private theorem congGateInSeq_step_le_stop {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len k g stop : Nat} {scr : List (BitVec 32)}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len k)
    (hg : CongGateInSeq scr g_len g k)
    (hstop : stop = g_len ∨ CongGateInSeq scr g_len stop k)
    (hlt : g < stop) :
    g + 2 + congGateStride (scr[g + 1]?.getD 0#32) ≤ stop := by
  induction hg with
  | here _ =>
      rcases hstop with rfl | hs
      · exact congGateAt_end_le (congGateSeqOk_at_of_inSeq hseq (.here hlt))
      · cases hs with
        | here _ => omega
        | step _ hs' => exact congGateInSeq_le hs'
  | step h1 hg' ih =>
      cases hseq with
      | done => omega
      | step _ hseq' =>
          apply ih hseq'
          rcases hstop with rfl | hs
          · exact Or.inl rfl
          · cases hs with
            | here _ => have := congGateInSeq_le hg'; omega
            | step _ hs' => exact Or.inr hs'

/-! ## 2. Disjoint Acyclic FIFO Occurrence-List Theory (`CongOccListsOk`, `WlMergeBktOk`) -/

private theorem congOccNext_frame {scr scr' : List (BitVec 32)} {head : BitVec 32} {xs : List Nat}
    (hfr : ∀ u ∈ xs, scr'[u + 2]? = scr[u + 2]?) (h : CongOccNext scr head xs) :
    CongOccNext scr' head xs := by
  induction xs generalizing head with
  | nil => exact h
  | cons u rest ih =>
      rcases h with ⟨hh, hrest⟩
      refine ⟨hh, ?_⟩
      rw [hfr u (List.mem_cons_self ..)]
      exact ih (fun v hv => hfr v (List.mem_cons_of_mem u hv)) hrest

private theorem congOccTail_mem {tail : BitVec 32} {xs : List Nat}
    (hne : xs ≠ []) (ht : CongOccTail tail xs) :
    ∃ t ∈ xs, tail = BitVec.ofNat 32 t := by
  match xs with
  | [] => exact absurd rfl hne
  | [u] => exact ⟨u, List.mem_cons_self .., ht⟩
  | u :: v :: rest =>
      obtain ⟨t, ht_m, ht_eq⟩ := congOccTail_mem (List.cons_ne_nil v rest) ht
      exact ⟨t, List.mem_cons_of_mem u ht_m, ht_eq⟩

private theorem congOccTail_eq_sent_iff {tail : BitVec 32} {xs : List Nat}
    (hlt : ∀ u ∈ xs, u < 2 ^ 32 - 1) (ht : CongOccTail tail xs) :
    tail = 0xFFFFFFFF#32 ↔ xs = [] := by
  constructor
  · intro hsent
    cases xs with
    | nil => rfl
    | cons u rest =>
        obtain ⟨t, htm, hteq⟩ := congOccTail_mem (List.cons_ne_nil u rest) ht
        exact absurd (hteq.symm.trans hsent) (wl_bv32_ofNat_ne_sent (hlt t htm))
  · rintro rfl; exact ht

private theorem congOccNext_append {scr scr' : List (BitVec 32)} {head head' tail : BitVec 32}
    {xs : List Nat} {w : Nat}
    (hnd : xs.Nodup) (hlt : ∀ u ∈ xs, u < 2 ^ 32 - 1)
    (hnxt : CongOccNext scr head xs) (htail : CongOccTail tail xs)
    (hw2 : scr'[w + 2]? = some 0xFFFFFFFF#32)
    (hhead_nil : xs = [] → head' = BitVec.ofNat 32 w)
    (hhead_cons : xs ≠ [] → head' = head)
    (htail_set : xs ≠ [] → scr'[tail.toNat + 2]? = some (BitVec.ofNat 32 w))
    (hother : ∀ u ∈ xs, BitVec.ofNat 32 u ≠ tail → scr'[u + 2]? = scr[u + 2]?) :
    CongOccNext scr' head' (xs ++ [w]) ∧ CongOccTail (BitVec.ofNat 32 w) (xs ++ [w]) := by
  match xs with
  | [] =>
      refine ⟨⟨hhead_nil rfl, ?_⟩, rfl⟩
      rw [hw2]; rfl
  | [u] =>
      have hne : ([u] : List Nat) ≠ [] := List.cons_ne_nil u []
      have htu : tail = BitVec.ofNat 32 u := htail
      have htn : tail.toNat = u := by
        rw [htu]; exact wl_bv32_ofNat_toNat_lt (by have := hlt u (List.mem_cons_self ..); omega)
      have hu2 : scr'[u + 2]? = some (BitVec.ofNat 32 w) := by
        have := htail_set hne; rwa [htn] at this
      refine ⟨⟨(hhead_cons hne).trans hnxt.1, ?_⟩, rfl⟩
      rw [hu2, Option.getD_some]
      exact ⟨rfl, by rw [hw2]; rfl⟩
  | u :: v :: rest =>
      have hne : (u :: v :: rest) ≠ [] := List.cons_ne_nil u _
      have hne' : (v :: rest) ≠ [] := List.cons_ne_nil v rest
      have hnd_u : u ∉ v :: rest ∧ (v :: rest).Nodup := List.nodup_cons.mp hnd
      obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne' htail
      have hut : u ≠ t := fun h => hnd_u.1 (h ▸ htm)
      have hu_lt := hlt u (List.mem_cons_self ..)
      have ht_lt := hlt t (List.mem_cons_of_mem u htm)
      have hu_ne_t : BitVec.ofNat 32 u ≠ tail := fun h => by
        have h1 := congrArg BitVec.toNat (h.trans hteq)
        rw [wl_bv32_ofNat_toNat_lt (by omega), wl_bv32_ofNat_toNat_lt (by omega)] at h1
        exact hut h1
      have hu2_eq : scr'[u + 2]? = scr[u + 2]? := hother u (List.mem_cons_self ..) hu_ne_t
      have ih := congOccNext_append hnd_u.2 (fun z hz => hlt z (List.mem_cons_of_mem u hz))
        hnxt.2 htail hw2 (fun h => absurd h hne') (fun _ => rfl)
        (fun _ => htail_set hne) (fun z hz hzt => hother z (List.mem_cons_of_mem u hz) hzt)
      refine ⟨⟨(hhead_cons hne).trans hnxt.1, ?_⟩, ih.2⟩
      rw [hu2_eq]; exact ih.1

public theorem congOccListsOk_empty {g_len ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)}
    (hgc : g_len ≤ ctrl_off)
    (hbkt : ∀ b < occ_bkt, scr[bkt_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (htail : ∀ b < occ_bkt, scr[tail_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    CongOccListsOk g_len g_len ctrl_off occ_bkt bkt_off tail_off scr :=
  ⟨Nat.le_refl _, hgc, by simp, fun _ h => by rcases h with ⟨h1, h2, _⟩; omega,
    fun _ => [],
    fun b hb => ⟨fun _ hu => False.elim (List.not_mem_nil hu), List.nodup_nil, hbkt b hb,
      htail b hb⟩,
    fun _ _ _ _ _ _ hu => False.elim (List.not_mem_nil hu)⟩

public theorem congOccListsOk_frame {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr scr' : List (BitVec 32)}
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hpre : ∀ idx < occ_end, scr'[idx]? = scr[idx]?)
    (hbkt : ∀ b < occ_bkt, scr'[bkt_off + b]? = scr[bkt_off + b]?)
    (htail : ∀ b < occ_bkt, scr'[tail_off + b]? = scr[tail_off + b]?) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi => hpre idx (by omega)
  refine ⟨h1, h2, h3, fun nd hnd => ?_, chains, fun b hb => ?_, hdisj⟩
  · rw [hpre nd (by rcases hnd with ⟨_, _, _⟩; omega)]
    obtain ⟨hgn, hin⟩ := hnd_ok nd hnd
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · obtain ⟨hoff, hnd_b, hnxt, htl⟩ := hch b hb
    refine ⟨hoff, hnd_b, ?_, ?_⟩
    · rw [hbkt b hb]
      exact congOccNext_frame (fun u hu => hpre (u + 2) (by have := (hoff u hu).2.1; omega)) hnxt
    · rw [htail b hb]; exact htl

public theorem congOccListsOk_of_ev_frame {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len g_ev occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)}
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hin_ev : CongGateInSeq scr g_len g_ev 0)
    (hpref : ∀ idx < g_len,
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstr : congGateStride (scr'[g_ev + 1]?.getD 0#32) =
      congGateStride (scr[g_ev + 1]?.getD 0#32))
    (hfr : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  have hgev_bd := congGateAt_end_le (congGateSeqOk_at_of_inSeq hseq hin_ev)
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  have hkeep : ∀ idx, (g_len ≤ idx ∧ idx < occ_end) ∨ (tail_off ≤ idx ∧ idx < tail_off + occ_bkt) ∨
      (bkt_off ≤ idx ∧ idx < bkt_off + occ_bkt) → scr'[idx]? = scr[idx]? := fun idx hi => by
    apply hfr idx <;> (rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  refine ⟨h1, h2, h3, fun nd hnd => ?_, chains, fun b hb => ?_, hdisj⟩
  · rw [hkeep nd (Or.inl ⟨hnd.1, by have := hnd.2.1; omega⟩)]
    obtain ⟨hgn, hin⟩ := hnd_ok nd hnd
    exact ⟨hgn, congGateInSeq_replace_gate hseq hin_ev hpref hstr hin⟩
  · obtain ⟨hoff, hnd_b, hnxt, htl⟩ := hch b hb
    refine ⟨hoff, hnd_b, ?_, ?_⟩
    · rw [hkeep (bkt_off + b) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
      exact congOccNext_frame
        (fun u hu => hkeep (u + 2) (Or.inl ⟨by have := (hoff u hu).1; omega,
          by have := (hoff u hu).2.1; omega⟩)) hnxt
    · rw [hkeep (tail_off + b) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact htl

/-- Active bucket traversal invariant for `kissat_congruence_worklist_merge`'s inner loop. -/
@[expose] public def WlMergeBktOk (g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat)
    (scr : List (BitVec 32)) (nd : BitVec 32) (rem : List Nat) : Prop :=
  g_len ≤ occ_end ∧ occ_end ≤ ctrl_off ∧ (occ_end - g_len) % 3 = 0 ∧
  (∀ u, CongOccNodeOff g_len occ_end u →
    let gn := scr[u]?.getD 0#32
    gn.toNat < g_len ∧ CongGateInSeq scr g_len gn.toNat 0) ∧
  (∀ u ∈ rem, CongOccNodeOff g_len occ_end u) ∧
  rem.Nodup ∧
  CongOccNext scr nd rem ∧
  ∃ chains : Nat → List Nat,
    (∀ b < occ_bkt,
      (∀ u ∈ chains b, CongOccNodeOff g_len occ_end u) ∧
      (chains b).Nodup ∧
      CongOccNext scr (scr[bkt_off + b]?.getD 0xFFFFFFFF#32) (chains b) ∧
      CongOccTail (scr[tail_off + b]?.getD 0xFFFFFFFF#32) (chains b)) ∧
    (∀ b1 < occ_bkt, ∀ b2 < occ_bkt, b1 ≠ b2 → ∀ u ∈ chains b1, u ∉ chains b2) ∧
    (∀ b < occ_bkt, ∀ u ∈ chains b, u ∉ rem)

public theorem wlMergeBktOk_to_lists {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)} {nd : BitVec 32} {rem : List Nat}
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, _, _, _, chains, hch, hdisj, _⟩
  exact ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩

public theorem wlMergeBktOk_pop_bkt {h : FullHdr}
    {g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz b : Nat}
    {scr : List (BitVec 32)}
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hb : b < occ_bkt) :
    let nd := scr[bkt_off + b]?.getD 0xFFFFFFFF#32
    let scr' := (scr.set (bkt_off + b) 0xFFFFFFFF#32).set (tail_off + b) 0xFFFFFFFF#32
    ∃ rem : List Nat, WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' nd rem := by
  intro nd scr'
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  have hne : ∀ idx, idx < tail_off → scr'[idx]? = scr[idx]? := fun idx hi => by
    dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi => hne idx (by omega)
  obtain ⟨hoff_b, hnd_b, hnxt_b, _⟩ := hch b hb
  refine ⟨chains b, h1, h2, h3, ?_, hoff_b, hnd_b, ?_,
    fun k => if k = b then [] else chains k, ?_, ?_, ?_⟩
  · intro u hu
    rw [hne u (by have := hu.2.1; omega)]
    obtain ⟨hgn, hin⟩ := hnd_ok u hu
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · exact congOccNext_frame (fun u hu => hne (u + 2) (by have := (hoff_b u hu).2.1; omega)) hnxt_b
  · intro k hk
    by_cases hkb : k = b
    · subst k; simp only [↓reduceIte]
      refine ⟨fun _ hu => False.elim (List.not_mem_nil hu), List.nodup_nil, ?_, ?_⟩
      · dsimp only [CongOccNext, scr']
        rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [hscrl]; omega), Option.getD_some]
      · dsimp only [CongOccTail, scr']
        rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
    · simp only [hkb, ↓reduceIte]
      obtain ⟨hoff_k, hnd_k, hnxt_k, htl_k⟩ := hch k hk
      refine ⟨hoff_k, hnd_k, ?_, ?_⟩
      · have hbk : scr'[bkt_off + k]? = scr[bkt_off + k]? := by
          dsimp only [scr']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        rw [hbk]
        exact congOccNext_frame
          (fun u hu => hne (u + 2) (by have := (hoff_k u hu).2.1; omega)) hnxt_k
      · have htk : scr'[tail_off + k]? = scr[tail_off + k]? := by
          dsimp only [scr']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        rw [htk]; exact htl_k
  · intro b1 hb1 b2 hb2 hne12 u hu1
    by_cases h1b : b1 = b
    · subst b1; simp only [↓reduceIte] at hu1; exact False.elim (List.not_mem_nil hu1)
    · simp only [h1b, ↓reduceIte] at hu1
      by_cases h2b : b2 = b
      · subst b2; simp only [↓reduceIte]; exact List.not_mem_nil
      · simp only [h2b, ↓reduceIte]; exact hdisj b1 hb1 b2 hb2 hne12 u hu1
  · intro k hk u huk
    by_cases hkb : k = b
    · subst k; simp only [↓reduceIte] at huk; exact False.elim (List.not_mem_nil huk)
    · simp only [hkb, ↓reduceIte] at huk; exact hdisj k hk b hb hkb u huk

public theorem wlMergeBktOk_pop_head {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)} {nd : BitVec 32} {rem : List Nat}
    (hctrl_lt : ctrl_off < 2 ^ 32 - 1)
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem)
    (hne : nd ≠ 0xFFFFFFFF#32) :
    ∃ rest : List Nat,
      rem = nd.toNat :: rest ∧
      CongOccNodeOff g_len occ_end nd.toNat ∧
      nd.toNat ∉ rest ∧
      rest.Nodup ∧
      CongOccNext scr (scr[nd.toNat + 2]?.getD 0xFFFFFFFF#32) rest := by
  rcases hb with ⟨_, h2, _, _, hoff, hnd_r, hnxt, _⟩
  cases rem with
  | nil => exact absurd hnxt hne
  | cons u rest =>
      have hu_off := hoff u (List.mem_cons_self ..)
      have hu_n : nd.toNat = u := by
        rw [hnxt.1]; exact wl_bv32_ofNat_toNat_lt (by have := hu_off.2.1; omega)
      subst hu_n
      have hnd_c := List.nodup_cons.mp hnd_r
      exact ⟨rest, rfl, hu_off, hnd_c.1, hnd_c.2, hnxt.2⟩

public theorem wlMergeBktOk_step_skip {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)} {nd : BitVec 32} {u : Nat} {rest : List Nat}
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd (u :: rest)) :
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr
      (scr[u + 2]?.getD 0xFFFFFFFF#32) rest := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt, chains, hch, hdisj, hdisj_r⟩
  exact ⟨h1, h2, h3, hnd_ok, fun v hv => hoff v (List.mem_cons_of_mem u hv),
    (List.nodup_cons.mp hnd_r).2, hnxt.2, chains, hch, hdisj,
    fun b hb v hv hvr => hdisj_r b hb v hv (List.mem_cons_of_mem u hvr)⟩

public theorem wlMergeBktOk_of_ev_frame {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len g_ev occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)} {nd : BitVec 32} {rem : List Nat}
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hin_ev : CongGateInSeq scr g_len g_ev 0)
    (hpref : ∀ idx < g_len,
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstr : congGateStride (scr'[g_ev + 1]?.getD 0#32) =
      congGateStride (scr[g_ev + 1]?.getD 0#32))
    (hfr : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' nd rem := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt, chains, hch, hdisj, hdisj_r⟩
  have hgev_bd := congGateAt_end_le (congGateSeqOk_at_of_inSeq hseq hin_ev)
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  have hkeep : ∀ idx, (g_len ≤ idx ∧ idx < occ_end) ∨ (tail_off ≤ idx ∧ idx < tail_off + occ_bkt) ∨
      (bkt_off ≤ idx ∧ idx < bkt_off + occ_bkt) → scr'[idx]? = scr[idx]? := fun idx hi => by
    apply hfr idx <;> (rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  refine ⟨h1, h2, h3, fun u hu => ?_, hoff, hnd_r, ?_, chains, fun b hb => ?_, hdisj, hdisj_r⟩
  · rw [hkeep u (Or.inl ⟨hu.1, by have := hu.2.1; omega⟩)]
    obtain ⟨hgn, hin⟩ := hnd_ok u hu
    exact ⟨hgn, congGateInSeq_replace_gate hseq hin_ev hpref hstr hin⟩
  · exact congOccNext_frame
      (fun u hu => hkeep (u + 2) (Or.inl ⟨by have := (hoff u hu).1; omega,
        by have := (hoff u hu).2.1; omega⟩)) hnxt
  · obtain ⟨hoff_b, hnd_b, hnxt_b, htl_b⟩ := hch b hb
    refine ⟨hoff_b, hnd_b, ?_, ?_⟩
    · rw [hkeep (bkt_off + b) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
      exact congOccNext_frame
        (fun u hu => hkeep (u + 2) (Or.inl ⟨by have := (hoff_b u hu).1; omega,
          by have := (hoff_b u hu).2.1; omega⟩)) hnxt_b
    · rw [hkeep (tail_off + b) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact htl_b

public theorem wlMergeBktOk_set_nlit {g_len occ_end ctrl_off occ_bkt bkt_off tail_off u : Nat}
    {scr : List (BitVec 32)} {nd nraw : BitVec 32} {rem : List Nat}
    (hu : CongOccNodeOff g_len occ_end u)
    (hgl_t : occ_end ≤ tail_off) (htb : tail_off + occ_bkt ≤ bkt_off)
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem) :
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off (scr.set (u + 1) nraw) nd rem := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt, chains, hch, hdisj, hdisj_r⟩
  have hpre_g : ∀ idx < g_len, (scr.set (u + 1) nraw)[idx]? = scr[idx]? :=
    fun idx hi => List.getElem?_set_ne (by have := hu.1; omega)
  have hne0 : ∀ v, CongOccNodeOff g_len occ_end v → (scr.set (u + 1) nraw)[v]? = scr[v]? :=
    fun v hv => List.getElem?_set_ne (by
      have := hu.1; have := hu.2.2; have := hv.1; have := hv.2.2; omega)
  have hne2 : ∀ v, CongOccNodeOff g_len occ_end v →
      (scr.set (u + 1) nraw)[v + 2]? = scr[v + 2]? :=
    fun v hv => List.getElem?_set_ne (by
      have := hu.1; have := hu.2.2; have := hv.1; have := hv.2.2; omega)
  refine ⟨h1, h2, h3, fun v hv => ?_, hoff, hnd_r, ?_, chains, fun b hb => ?_, hdisj, hdisj_r⟩
  · rw [hne0 v hv]; obtain ⟨hgn, hin⟩ := hnd_ok v hv
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · exact congOccNext_frame (fun v hv => hne2 v (hoff v hv)) hnxt
  · obtain ⟨hoff_b, hnd_b, hnxt_b, htl_b⟩ := hch b hb
    refine ⟨hoff_b, hnd_b, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by have := hu.2.1; omega)]
      exact congOccNext_frame (fun v hv => hne2 v (hoff_b v hv)) hnxt_b
    · rw [List.getElem?_set_ne (by have := hu.2.1; omega)]; exact htl_b

/-- Re-append detached aligned node `u` (`u ∉ rest`, `∀ b, u ∉ chains b`) onto bucket `bdst`. -/
public theorem wlMergeBktOk_reappend {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz u bdst : Nat}
    {scr : List (BitVec 32)} {nxt : BitVec 32} {rest : List Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr
      (BitVec.ofNat 32 u) (u :: rest))
    (hbdst : bdst < occ_bkt)
    (hnxt_eq : nxt = scr[u + 2]?.getD 0xFFFFFFFF#32) :
    let pt := scr[tail_off + bdst]?.getD 0xFFFFFFFF#32
    let scr1 := scr.set (u + 2) 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bdst) (BitVec.ofNat 32 u)
      else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 u)
    let scr' := scr2.set (tail_off + bdst) (BitVec.ofNat 32 u)
    (pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat) ∧
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' nxt rest := by
  intro pt scr1 scr2 scr'
  unfold dimacsBound at hsc_lt
  have hlay' := hlay
  rcases hlay with ⟨_, hc12, _, _, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, hql_le, hqok⟩
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt_u, chains, hch, hdisj, hdisj_r⟩
  have hu_off := hoff u (List.mem_cons_self ..)
  have hu_nd := List.nodup_cons.mp hnd_r
  obtain ⟨hoff_d, hnd_d, hnxt_d, htl_d⟩ := hch bdst hbdst
  have hlt_d : ∀ z ∈ chains bdst, z < 2 ^ 32 - 1 := fun z hz => by
    have := (hoff_d z hz).2.1; omega
  have hpt_off : pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat := fun hpt_ne => by
    have hne_c : chains bdst ≠ [] := fun hnil =>
      hpt_ne ((congOccTail_eq_sent_iff hlt_d htl_d).mpr hnil)
    obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl_d
    have ht_off := hoff_d t htm
    have htn : pt.toNat = t := by
      change (scr[tail_off + bdst]?.getD 0xFFFFFFFF#32).toNat = t
      rw [hteq]; exact wl_bv32_ofNat_toNat_lt (by have := ht_off.2.1; omega)
    rw [htn]; exact ht_off
  have hpt_mem : pt ≠ 0xFFFFFFFF#32 → pt.toNat ∈ chains bdst := fun hpt_ne => by
    have hne_c : chains bdst ≠ [] := fun hnil =>
      hpt_ne ((congOccTail_eq_sent_iff hlt_d htl_d).mpr hnil)
    obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl_d
    have ht_off := hoff_d t htm
    have htn : pt.toNat = t := by
      change (scr[tail_off + bdst]?.getD 0xFFFFFFFF#32).toNat = t
      rw [hteq]; exact wl_bv32_ofNat_toNat_lt (by have := ht_off.2.1; omega)
    rwa [htn]
  have hlen1 : scr1.length = h.scratch_cap.toNat := by simp [scr1, hscrl]
  have hlen2 : scr2.length = h.scratch_cap.toNat := by dsimp only [scr2]; split <;> simp [hlen1]
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen2]
  have hno_out : ∀ idx, idx < g_len ∨ (ctrl_off ≤ idx ∧ idx < tail_off) ∨ ht_off ≤ idx →
      scr'[idx]? = scr[idx]? := fun idx hidx => by
    have hne_u : u + 2 ≠ idx := by
      have := hu_off.1; have := hu_off.2.1; rcases hidx with _ | ⟨_, _⟩ | _ <;> omega
    have hne_t : tail_off + bdst ≠ idx := by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne hne_t]
    split
    · rw [List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega),
        List.getElem?_set_ne hne_u]
    · rename_i hne_pt
      have hpo := hpt_off hne_pt
      have hne_p : pt.toNat + 2 ≠ idx := by
        have := hpo.1; have := hpo.2.1; rcases hidx with _ | ⟨_, _⟩ | _ <;> omega
      rw [List.getElem?_set_ne hne_p, List.getElem?_set_ne hne_u]
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? :=
    fun idx hi => hno_out idx (Or.inl hi)
  have hlay_out : CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    congCtrlLayout_same_tail hlay' (by rw [hlen', hscrl])
      (by rw [hno_out (ctrl_off + 5) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hql_le)
      (fun j hj _ => hno_out (ctrl_off + j) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (fun k hk => by
        rw [hno_out (ctrl_off + 5) (Or.inr (Or.inl ⟨by omega, by omega⟩))] at hk
        have hmd := Nat.mod_lt ((scr[ctrl_off + 4]?.getD 0#32).toNat + k) ho_pos
        rw [hno_out (ctrl_off + 4) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
          hno_out (q_off + ((scr[ctrl_off + 4]?.getD 0#32).toNat + k) % occ_bkt)
            (Or.inr (Or.inl ⟨by omega, by omega⟩))]
        exact hqok k hk)
  have hne_v0 : ∀ v, CongOccNodeOff g_len occ_end v → scr'[v]? = scr[v]? := fun v hv => by
    have hne_u2 : u + 2 ≠ v := by
      have := hu_off.1; have := hu_off.2.2; have := hv.1; have := hv.2.2; omega
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne (by have := hv.2.1; omega)]
    split
    · rw [List.getElem?_set_ne (by have := hv.2.1; omega), List.getElem?_set_ne hne_u2]
    · rename_i hne_pt
      have hpo := hpt_off hne_pt
      have hne_p2 : pt.toNat + 2 ≠ v := by
        have := hpo.1; have := hpo.2.2; have := hv.1; have := hv.2.2; omega
      rw [List.getElem?_set_ne hne_p2, List.getElem?_set_ne hne_u2]
  have hne_v2 : ∀ v, CongOccNodeOff g_len occ_end v → v ≠ u →
      (pt ≠ 0xFFFFFFFF#32 → v ≠ pt.toNat) → scr'[v + 2]? = scr[v + 2]? := fun v hv hvu hvpt => by
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne (by have := hv.2.1; omega)]
    split
    · rw [List.getElem?_set_ne (by have := hv.2.1; omega),
        List.getElem?_set_ne (by omega)]
    · rename_i hne_pt
      rw [List.getElem?_set_ne (by have := hvpt hne_pt; omega),
        List.getElem?_set_ne (by omega)]
  have hu_not_ch : ∀ k < occ_bkt, u ∉ chains k := fun k hk hu_k =>
    hdisj_r k hk u hu_k (List.mem_cons_self ..)
  have hu2_set : scr'[u + 2]? = some 0xFFFFFFFF#32 := by
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne (by have := hu_off.2.1; omega)]
    split
    · rw [List.getElem?_set_ne (by have := hu_off.2.1; omega),
        List.getElem?_set_self (by rw [hscrl]; have := hu_off.2.1; omega)]
    · rename_i hne_pt
      have hpm := hpt_mem hne_pt
      have hne_up : u ≠ pt.toNat := fun h => hu_not_ch bdst hbdst (h ▸ hpm)
      rw [List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by rw [hscrl]; have := hu_off.2.1; omega)]
  refine ⟨hpt_off, hlen', hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre_g idx hi) hseq,
    fun k hk => by
      rw [hno_out (ht_off + k) (Or.inr (Or.inr (by omega)))]
      rcases hht k hk with he | ht | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_g hg, congGateInSeq_frame hpre_g hin⟩),
    ⟨h1, h2, h3, fun v hv => ?_, fun v hv => hoff v (List.mem_cons_of_mem u hv), hu_nd.2, ?_,
      fun k => if k = bdst then chains bdst ++ [u] else chains k, ?_, ?_, ?_⟩⟩
  · rw [hne_v0 v hv]; obtain ⟨hgn, hin⟩ := hnd_ok v hv
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · rw [hnxt_eq]
    refine congOccNext_frame (fun v hv => hne_v2 v (hoff v (List.mem_cons_of_mem u hv))
      (fun heq => hu_nd.1 (heq ▸ hv))
      (fun hpt_ne heq => hdisj_r bdst hbdst pt.toNat (hpt_mem hpt_ne)
        (List.mem_cons_of_mem u (heq ▸ hv)))) hnxt_u.2
  · intro k hk
    by_cases hkd : k = bdst
    · subst k; simp only [↓reduceIte]
      have htail_d' : scr'[tail_off + bdst]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 u := by
        dsimp only [scr']
        rw [List.getElem?_set_self (by rw [hlen2]; omega), Option.getD_some]
      have hnodup' : (chains bdst ++ [u]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd_d, by simp, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hu_not_ch bdst hbdst (h ▸ ha)⟩
      have hnxt_tl := congOccNext_append (head' := scr'[bkt_off + bdst]?.getD 0xFFFFFFFF#32)
        hnd_d hlt_d hnxt_d htl_d hu2_set
        (fun hnil => by
          have hpt_s := (congOccTail_eq_sent_iff hlt_d htl_d).mpr hnil
          dsimp only [scr', scr2]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hpt_s), List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by rw [hlen1]; omega), Option.getD_some])
        (fun hne_c => by
          have hpt_ns : pt ≠ 0xFFFFFFFF#32 := fun hs =>
            hne_c ((congOccTail_eq_sent_iff hlt_d htl_d).mp hs)
          dsimp only [scr', scr2, scr1]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpt_ns), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_ne (by have := hu_off.2.1; omega)])
        (fun hne_c => by
          have hpt_ns : pt ≠ 0xFFFFFFFF#32 := fun hs =>
            hne_c ((congOccTail_eq_sent_iff hlt_d htl_d).mp hs)
          have hpt_d : scr[tail_off + bdst]?.getD 0xFFFFFFFF#32 = pt := rfl
          dsimp only [scr', scr2]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpt_ns), hpt_d,
            List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_self (by rw [hlen1]; have := (hpt_off hpt_ns).2.1; omega)])
        (fun v hv hv_ne => hne_v2 v (hoff_d v hv)
          (fun heq => hu_not_ch bdst hbdst (heq ▸ hv))
          (fun hpt_ns heq => by
            apply hv_ne; rw [heq]
            have hpm := hpt_mem hpt_ns
            have hne_c : chains bdst ≠ [] := fun hnil => by
              rw [hnil] at hpm; exact List.not_mem_nil hpm
            obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl_d
            have htn : pt.toNat = t := by
              change (scr[tail_off + bdst]?.getD 0xFFFFFFFF#32).toNat = t
              rw [hteq]; exact wl_bv32_ofNat_toNat_lt (by have := (hoff_d t htm).2.1; omega)
            rw [htn]; exact hteq.symm))
      refine ⟨fun z hz => by
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hoff_d z hz1
        · rw [List.mem_singleton.mp hz2]; exact hu_off,
        hnodup', hnxt_tl.1, by rw [htail_d']; exact hnxt_tl.2⟩
    · simp only [hkd, ↓reduceIte]
      obtain ⟨hoff_k, hnd_k, hnxt_k, htl_k⟩ := hch k hk
      have hbkt_k : scr'[bkt_off + k]? = scr[bkt_off + k]? := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (by omega)]
        split
        · rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by have := hu_off.2.1; omega)]
        · rename_i hpt_ns
          rw [List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_ne (by have := hu_off.2.1; omega)]
      have htl_k_eq : scr'[tail_off + k]? = scr[tail_off + k]? := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (by omega)]
        split
        · rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by have := hu_off.2.1; omega)]
        · rename_i hpt_ns
          rw [List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_ne (by have := hu_off.2.1; omega)]
      refine ⟨hoff_k, hnd_k, ?_, by rw [htl_k_eq]; exact htl_k⟩
      rw [hbkt_k]
      exact congOccNext_frame (fun v hv => hne_v2 v (hoff_k v hv)
        (fun heq => hu_not_ch k hk (heq ▸ hv))
        (fun hpt_ns heq => hdisj k hk bdst hbdst hkd v hv (heq ▸ hpt_mem hpt_ns))) hnxt_k
  · intro b1 hb1 b2 hb2 hne12 v hv1 hv2
    by_cases h1d : b1 = bdst
    · subst b1; simp only [↓reduceIte] at hv1
      have h2d : b2 ≠ bdst := Ne.symm hne12
      simp only [h2d, ↓reduceIte] at hv2
      rcases List.mem_append.mp hv1 with hv1' | hv1'
      · exact hdisj bdst hb1 b2 hb2 hne12 v hv1' hv2
      · rw [List.mem_singleton.mp hv1'] at hv2; exact hu_not_ch b2 hb2 hv2
    · simp only [h1d, ↓reduceIte] at hv1
      by_cases h2d : b2 = bdst
      · subst b2; simp only [↓reduceIte] at hv2
        rcases List.mem_append.mp hv2 with hv2' | hv2'
        · exact hdisj b1 hb1 bdst hb2 hne12 v hv1 hv2'
        · rw [List.mem_singleton.mp hv2'] at hv1; exact hu_not_ch b1 hb1 hv1
      · simp only [h2d, ↓reduceIte] at hv2; exact hdisj b1 hb1 b2 hb2 hne12 v hv1 hv2
  · intro k hk v hvk hvr
    by_cases hkd : k = bdst
    · subst k; simp only [↓reduceIte] at hvk
      rcases List.mem_append.mp hvk with hvk' | hvk'
      · exact hdisj_r bdst hbdst v hvk' (List.mem_cons_of_mem u hvr)
      · rw [List.mem_singleton.mp hvk'] at hvr; exact hu_nd.1 hvr
    · simp only [hkd, ↓reduceIte] at hvk
      exact hdisj_r k hk v hvk (List.mem_cons_of_mem u hvr)

/-- Append fresh node at `occ_end` to bucket `bs` in `worklist_extract`, advancing `occ_end + 3`. -/
public theorem wl_push_fresh_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end bs : Nat}
    {scr : List (BitVec 32)} {gn raw_r : BitVec 32}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr)
    (hocc3 : occ_end + 3 ≤ co) (hbs : bs < occ_bkt) (hgn : gn.toNat < g_len)
    (hin_gn : CongGateInSeq scr g_len gn.toNat 0) :
    let pt := scr[tail_off + bs]?.getD 0xFFFFFFFF#32
    let scr1 := ((scr.set occ_end gn).set (occ_end + 1) raw_r).set (occ_end + 2) 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bs) (BitVec.ofNat 32 occ_end)
      else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 occ_end)
    let scr' := scr2.set (tail_off + bs) (BitVec.ofNat 32 occ_end)
    (pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat) ∧
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    CongOccListsOk g_len (occ_end + 3) co occ_bkt bkt_off tail_off scr' := by
  intro pt scr1 scr2 scr'
  unfold dimacsBound at hsc_lt
  have hlay' := hlay
  rcases hlay with ⟨_, hc12, _, _, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, hql_le, hqok⟩
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  obtain ⟨hoff_b, hnd_b, hnxt_b, htl_b⟩ := hch bs hbs
  have hlt_b : ∀ z ∈ chains bs, z < 2 ^ 32 - 1 := fun z hz => by
    have := (hoff_b z hz).2.1; omega
  have hpt_off : pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat := fun hpt_ne => by
    have hne_c : chains bs ≠ [] := fun hnil =>
      hpt_ne ((congOccTail_eq_sent_iff hlt_b htl_b).mpr hnil)
    obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl_b
    have ht_off := hoff_b t htm
    have htn : pt.toNat = t := by
      change (scr[tail_off + bs]?.getD 0xFFFFFFFF#32).toNat = t
      rw [hteq]; exact wl_bv32_ofNat_toNat_lt (by have := ht_off.2.1; omega)
    rwa [htn]
  have hpt_mem : pt ≠ 0xFFFFFFFF#32 → pt.toNat ∈ chains bs := fun hpt_ne => by
    have hne_c : chains bs ≠ [] := fun hnil =>
      hpt_ne ((congOccTail_eq_sent_iff hlt_b htl_b).mpr hnil)
    obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl_b
    have htn : pt.toNat = t := by
      change (scr[tail_off + bs]?.getD 0xFFFFFFFF#32).toNat = t
      rw [hteq]; exact wl_bv32_ofNat_toNat_lt (by have := (hoff_b t htm).2.1; omega)
    rwa [htn]
  have hlen1 : scr1.length = h.scratch_cap.toNat := by simp [scr1, hscrl]
  have hlen2 : scr2.length = h.scratch_cap.toNat := by dsimp only [scr2]; split <;> simp [hlen1]
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hlen2]
  have hno_out : ∀ idx, idx < g_len ∨ (co ≤ idx ∧ idx < tail_off) ∨ ht_off ≤ idx →
      scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega)]
    split
    · rw [List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega),
        List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega),
        List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega),
        List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega)]
    · rename_i hne_pt
      have hpo := hpt_off hne_pt
      have hne_p : pt.toNat + 2 ≠ idx := by
        have := hpo.1; have := hpo.2.1; rcases hidx with _ | ⟨_, _⟩ | _ <;> omega
      rw [List.getElem?_set_ne hne_p,
        List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega),
        List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega),
        List.getElem?_set_ne (by rcases hidx with _ | ⟨_, _⟩ | _ <;> omega)]
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi => hno_out idx (Or.inl hi)
  have hlay_out : CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    congCtrlLayout_same_tail hlay' (by rw [hlen', hscrl])
      (by rw [hno_out (co + 5) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hql_le)
      (fun j hj _ => hno_out (co + j) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (fun k hk => by
        rw [hno_out (co + 5) (Or.inr (Or.inl ⟨by omega, by omega⟩))] at hk
        have hmd := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
        rw [hno_out (co + 4) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
          hno_out (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt)
            (Or.inr (Or.inl ⟨by omega, by omega⟩))]
        exact hqok k hk)
  have hnew_off : CongOccNodeOff g_len (occ_end + 3) occ_end := ⟨h1, by omega, h3⟩
  have hoe_not_ch : ∀ k < occ_bkt, occ_end ∉ chains k := fun k hk hmem => by
    have := (hch k hk).1 occ_end hmem; have := this.2.1; omega
  have hne_v2 : ∀ v, CongOccNodeOff g_len occ_end v →
      (pt ≠ 0xFFFFFFFF#32 → v ≠ pt.toNat) → scr'[v + 2]? = scr[v + 2]? := fun v hv hvpt => by
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne (by have := hv.2.1; omega)]
    split
    · rw [List.getElem?_set_ne (by have := hv.2.1; omega),
        List.getElem?_set_ne (by have := hv.2.1; omega),
        List.getElem?_set_ne (by have := hv.2.1; omega),
        List.getElem?_set_ne (by have := hv.2.1; omega)]
    · rename_i hne_pt
      rw [List.getElem?_set_ne (by have := hvpt hne_pt; omega),
        List.getElem?_set_ne (by have := hv.2.1; omega),
        List.getElem?_set_ne (by have := hv.2.1; omega),
        List.getElem?_set_ne (by have := hv.2.1; omega)]
  have hoe2_set : scr'[occ_end + 2]? = some 0xFFFFFFFF#32 := by
    dsimp only [scr', scr2, scr1]
    rw [List.getElem?_set_ne (by omega)]
    split
    · rw [List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp [hscrl]; omega)]
    · rename_i hne_pt
      have hpo := hpt_off hne_pt
      rw [List.getElem?_set_ne (by have := hpo.2.1; omega),
        List.getElem?_set_self (by simp [hscrl]; omega)]
  refine ⟨hpt_off, hlen', hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre_g idx hi) hseq,
    fun k hk => by
      rw [hno_out (ht_off + k) (Or.inr (Or.inr (by omega)))]
      rcases hht k hk with he | ht | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_g hg, congGateInSeq_frame hpre_g hin⟩),
    ⟨by omega, hocc3, by omega, fun v hv => ?_,
      fun k => if k = bs then chains bs ++ [occ_end] else chains k, ?_, ?_⟩⟩
  · by_cases hvo : v = occ_end
    · subst v
      have hv0 : scr'[occ_end]? = some gn := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (by omega)]
        split
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hscrl]; omega)]
        · rename_i hne_pt
          have hpo := hpt_off hne_pt
          rw [List.getElem?_set_ne (by have := hpo.2.1; omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by rw [hscrl]; omega)]
      rw [hv0, Option.getD_some]
      exact ⟨hgn, congGateInSeq_frame hpre_g hin_gn⟩
    · have hv_old : CongOccNodeOff g_len occ_end v :=
        ⟨hv.1, by have := hv.1; have := hv.2.1; have := hv.2.2; omega, hv.2.2⟩
      have hv0 : scr'[v]? = scr[v]? := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (by have := hv_old.2.1; omega)]
        split
        · rw [List.getElem?_set_ne (by have := hv_old.2.1; omega),
            List.getElem?_set_ne (by have := hv_old.2.1; omega),
            List.getElem?_set_ne (by have := hv_old.2.1; omega),
            List.getElem?_set_ne (by have := hv_old.2.1; omega)]
        · rename_i hne_pt
          have hpo := hpt_off hne_pt
          have hne_p : pt.toNat + 2 ≠ v := by
            have := hpo.1; have := hpo.2.2; have := hv_old.1; have := hv_old.2.2; omega
          rw [List.getElem?_set_ne hne_p,
            List.getElem?_set_ne (by have := hv_old.2.1; omega),
            List.getElem?_set_ne (by have := hv_old.2.1; omega),
            List.getElem?_set_ne (by have := hv_old.2.1; omega)]
      rw [hv0]; obtain ⟨hgn_v, hin_v⟩ := hnd_ok v hv_old
      exact ⟨hgn_v, congGateInSeq_frame hpre_g hin_v⟩
  · intro k hk
    by_cases hkb : k = bs
    · subst k; simp only [↓reduceIte]
      have htl_b' : scr'[tail_off + bs]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 occ_end := by
        dsimp only [scr']; rw [List.getElem?_set_self (by rw [hlen2]; omega), Option.getD_some]
      have hnodup' : (chains bs ++ [occ_end]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd_b, by simp, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hoe_not_ch bs hbs (h ▸ ha)⟩
      have hnxt_tl := congOccNext_append (head' := scr'[bkt_off + bs]?.getD 0xFFFFFFFF#32)
        hnd_b hlt_b hnxt_b htl_b hoe2_set
        (fun hnil => by
          have hpt_s := (congOccTail_eq_sent_iff hlt_b htl_b).mpr hnil
          dsimp only [scr', scr2]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hpt_s), List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by rw [hlen1]; omega), Option.getD_some])
        (fun hne_c => by
          have hpt_ns : pt ≠ 0xFFFFFFFF#32 := fun hs =>
            hne_c ((congOccTail_eq_sent_iff hlt_b htl_b).mp hs)
          dsimp only [scr', scr2, scr1]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpt_ns), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)])
        (fun hne_c => by
          have hpt_ns : pt ≠ 0xFFFFFFFF#32 := fun hs =>
            hne_c ((congOccTail_eq_sent_iff hlt_b htl_b).mp hs)
          have hpt_d : scr[tail_off + bs]?.getD 0xFFFFFFFF#32 = pt := rfl
          dsimp only [scr', scr2]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpt_ns), hpt_d,
            List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_self (by rw [hlen1]; have := (hpt_off hpt_ns).2.1; omega)])
        (fun v hv hv_ne => hne_v2 v (hoff_b v hv) fun hpt_ns heq => by
          apply hv_ne; rw [heq]
          have hpm := hpt_mem hpt_ns
          have hne_c : chains bs ≠ [] := fun hnil => by
            rw [hnil] at hpm; exact List.not_mem_nil hpm
          obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl_b
          have htn : pt.toNat = t := by
            change (scr[tail_off + bs]?.getD 0xFFFFFFFF#32).toNat = t
            rw [hteq]; exact wl_bv32_ofNat_toNat_lt (by have := (hoff_b t htm).2.1; omega)
          rw [htn]; exact hteq.symm)
      refine ⟨fun z hz => by
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz_o := hoff_b z hz1; exact ⟨hz_o.1, by have := hz_o.2.1; omega, hz_o.2.2⟩
        · rw [List.mem_singleton.mp hz2]; exact hnew_off,
        hnodup', hnxt_tl.1, by rw [htl_b']; exact hnxt_tl.2⟩
    · simp only [hkb, ↓reduceIte]
      obtain ⟨hoff_k, hnd_k, hnxt_k, htl_k⟩ := hch k hk
      have hbkt_k : scr'[bkt_off + k]? = scr[bkt_off + k]? := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (by omega)]
        split
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · rename_i hpt_ns
          rw [List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]
      have htl_k_eq : scr'[tail_off + k]? = scr[tail_off + k]? := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (by omega)]
        split
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · rename_i hpt_ns
          rw [List.getElem?_set_ne (by have := (hpt_off hpt_ns).2.1; omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]
      refine ⟨fun z hz => by
        have hz_o := hoff_k z hz; exact ⟨hz_o.1, by have := hz_o.2.1; omega, hz_o.2.2⟩,
        hnd_k, ?_, by rw [htl_k_eq]; exact htl_k⟩
      rw [hbkt_k]
      exact congOccNext_frame (fun v hv => hne_v2 v (hoff_k v hv) fun hpt_ns heq =>
        hdisj k hk bs hbs hkb v hv (heq ▸ hpt_mem hpt_ns)) hnxt_k
  · intro b1 hb1 b2 hb2 hne12 v hv1 hv2
    by_cases h1b : b1 = bs
    · subst b1; simp only [↓reduceIte] at hv1
      have h2b : b2 ≠ bs := Ne.symm hne12
      simp only [h2b, ↓reduceIte] at hv2
      rcases List.mem_append.mp hv1 with hv1' | hv1'
      · exact hdisj bs hb1 b2 hb2 hne12 v hv1' hv2
      · rw [List.mem_singleton.mp hv1'] at hv2; exact hoe_not_ch b2 hb2 hv2
    · simp only [h1b, ↓reduceIte] at hv1
      by_cases h2b : b2 = bs
      · subst b2; simp only [↓reduceIte] at hv2
        rcases List.mem_append.mp hv2 with hv2' | hv2'
        · exact hdisj b1 hb1 bs hb2 hne12 v hv1 hv2'
        · rw [List.mem_singleton.mp hv2'] at hv1; exact hoe_not_ch b1 hb1 hv1
      · simp only [h2b, ↓reduceIte] at hv2; exact hdisj b1 hb1 b2 hb2 hne12 v hv1 hv2

/-! ## 3. `WlStOk` & `EvHeap` Carving / Packing Helpers -/

@[expose] public def WlStOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat)
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
    ht_off ht_sz ∧
  CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
    g_len ht_off ht_sz ∧
  CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off vs.scratch_buf

public theorem wl_carve_repr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (array (t := i32) h.repr vs.repr ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m := by
  have hc := ev_carve_single_heap (a := .repr) (by decide) hm
  dsimp only [arrAtom] at hc
  framecalc using hc

public theorem wl_pack_set_repr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.repr repr' ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .repr repr') R m := by
  refine ev_set_single_heap (a := .repr) (by decide) rfl (v := repr') ?_
  dsimp only [arrAtom]
  rw [show (vs.set .repr repr').repr = repr' from ArrVals.get_set_self vs .repr repr']
  framecalc using hm

public theorem wl_carve_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m := by
  have hc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
  dsimp only [arrAtom] at hc
  exact hc

public theorem wl_pack_set_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {rs' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_res_sz rs').At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m) :
    EvHeap (h.set_res_sz rs') hp (vs.set .scratch_buf scr') R m := by
  refine ev_set_single_heap (a := .scratch_buf) (by decide) rfl (v := scr') ?_
  dsimp only [arrAtom]
  rw [show (vs.set .scratch_buf scr').scratch_buf = scr' from
    ArrVals.get_set_self vs .scratch_buf scr']
  exact hm

public theorem wl_carve_scr_vals_trl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail vs.trail ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs ⋆ R)) m := by
  have hc := ev_carve_heap (sub := [.scratch_buf, .values, .trail]) (by decide) (by decide) hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hc
  rw [Std.ExtHashMap.sep_emp] at hc
  framecalc using hc

public theorem wl_pack_scr_vals_trl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail vs.trail ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  let vs' := vs.set .scratch_buf scr'
  have hrem : ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs' =
      ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs :=
    ArrSet.congr_vals fun a ha => by
      have hns : a ≠ .scratch_buf := fun heq => by
        have := (List.mem_filter.mp ha).2; simp [heq] at this
      exact ArrVals.get_set_ne vs hns scr'
  dsimp only [EvHeap]
  rw [ArrSet.carve [.scratch_buf, .values, .trail] (by decide) congEvalGateArrs_nodup (by decide)]
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
  rw [Std.ExtHashMap.sep_emp, hrem,
    show vs'.scratch_buf = scr' from ArrVals.get_set_self vs .scratch_buf scr',
    show vs'.values = vs.values from
      ArrVals.get_set_ne (a := .scratch_buf) (b := .values) vs (by decide) scr',
    show vs'.trail = vs.trail from
      ArrVals.get_set_ne (a := .scratch_buf) (b := .trail) vs (by decide) scr']
  framecalc using hm

/-! ## 4. `WlStOk` State Transitions -/

private theorem wlStOk_with_repr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {repr' : List (BitVec 32)}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 (vs.set .repr repr') := by
  rcases hok with ⟨hst, hmk, hlay, hseq, hht, hocc⟩
  let vs' := vs.set .repr repr'
  have hun : ∀ a, a ≠ .repr → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha repr'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hre : a = .repr
    · subst hre
      rw [show (vs.set .repr repr').get .repr = repr' from
        ArrVals.get_set_self vs .repr repr']
      exact hr
    · rw [hun a hre]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = repr' from ArrVals.get_set_self vs .repr repr']; exact hrepr
  have hmk' : CongLitMarksClear h.max_vars.toNat vs'.lit_mark := by
    rw [show vs'.lit_mark = vs.lit_mark from hun .lit_mark (by decide)]; exact hmk
  have hsb : vs'.scratch_buf = vs.scratch_buf := hun .scratch_buf (by decide)
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  exact ⟨⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩, hmk', hsb ▸ hlay, hsb ▸ hseq,
    hsb ▸ hht, hsb ▸ hocc⟩

public theorem wlStOk_with_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ht_sz'
      occ_end occ_end' : Nat} {scr' : List (BitVec 32)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hl : scr'.length = h.scratch_cap.toNat)
    (hlay' : CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz')
    (hseq' : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr' g_len 0)
    (hht' : CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz')
    (hocc' : CongOccListsOk g_len occ_end' ctrl_off occ_bkt bkt_off tail_off scr')
    (rs' : BitVec 64 := h.res_sz) :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz'
      occ_end' h0 (h.set_res_sz rs') vs0 (vs.set .scratch_buf scr') := by
  rcases hok with ⟨hst, hmk, _, _, _, _⟩
  let h' := h.set_res_sz rs'
  let vs' := vs.set .scratch_buf scr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen' : ArrLensOk h' congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs
      rw [show vs'.get .scratch_buf = scr' from ArrVals.get_set_self vs .scratch_buf scr']
      exact hl
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  have hmk' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark := by
    rw [show vs'.lit_mark = vs.lit_mark from hun .lit_mark (by decide)]; exact hmk
  have hsb : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  exact ⟨⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩, hmk',
    hsb ▸ hlay', hsb ▸ hseq', hsb ▸ hht', hsb ▸ hocc'⟩

public theorem wlStOk_of_eval {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_ev ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hin_ev : CongGateInSeq vs.scratch_buf g_len g_ev 0)
    (hcfg' : h.CfgEq h') (hlen' : ArrLensOk h' congEvalGateArrs vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hclr' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hcv' : h'.cur_vars = h.cur_vars) (hfl' : h'.fuel = h.fuel)
    (har' : h'.arena_len = h.arena_len) (htp' : h'.tmp_len = h.tmp_len)
    (hmc' : h'.min_clr_len = h.min_clr_len) (hex' : h'.extend_len = h.extend_len)
    (hdl' : h'.delayed_len = h.delayed_len) (hd' : h'.d = h.d)
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (hpref' : ∀ idx < g_len,
      (idx < g_ev ∨ g_ev + 2 + congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32) ≤ idx) →
      vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hseq' : CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0)
    (hstr' : congGateStride (vs'.scratch_buf[g_ev + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32))
    (hht' : CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
      g_len ht_off ht_sz)
    (hlay' : CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz)
    (hfr' : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hgu' : vs'.glue_used[23]? = vs.glue_used[23]?) :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h' vs0 vs' := by
  have ⟨hst, _, hlays, hseqs, _, hoccs⟩ := hok
  have hhdr : UnitHdrFrame h h' := ⟨hcfg', hcv', hfl', har', htp', hmc', hex', hdl', hd'⟩
  have hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' :=
    ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs'.trans hst.arena_refs, hrepr',
      hgu'.trans hst.glue_used23_eq⟩
  have hocc' := congOccListsOk_of_ev_frame hoccs hlays hseqs hin_ev hpref' hstr' hfr'
  exact ⟨hst', hclr', hlay', hseq', hht', hocc'⟩

/-! ## 5. Control Arithmetic, Growth, Rehash Clear & Measure Helpers -/

public theorem wl_ctrl_same_of_agree {h : FullHdr} {g_len co occ_bkt bkt_off tail_off inq_off
    q_off ht_off ht_sz : Nat} {scr scr' : List (BitVec 32)}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scr'.length = scr.length)
    (hag : ∀ idx, (co ≤ idx ∧ idx < q_off + occ_bkt) → scr'[idx]? = scr[idx]?) :
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hcq, _, _, _, _, _, _, hql, hqok⟩
  refine congCtrlLayout_same_tail hlay' hlen
    (by rw [hag (co + 5) ⟨by omega, by omega⟩]; exact hql)
    (fun j hj _ => hag (co + j) ⟨by omega, by omega⟩)
    (fun k hk => by
      rw [hag (co + 5) ⟨by omega, by omega⟩] at hk; rw [hag (co + 4) ⟨by omega, by omega⟩]
      have hslot := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
      rw [hag (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt) ⟨by omega, by omega⟩]
      exact hqok k hk)

public theorem wl_ctrl_eqs {h : FullHdr} {scr : List (BitVec 32)} {g_len : Nat}
    {ctrl_off : BitVec 64} {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound) (hscrl : scr.length = h.scratch_cap.toNat)
    (hlay : CongCtrlLayout h scr g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz) :
    (∀ k : Nat, k ≤ 11 → (ctrl_off + BitVec.ofNat 64 k).toNat = ctrl_off.toNat + k) ∧
    (BitVec.ofNat 64 ht_off).toNat = ht_off ∧ (BitVec.ofNat 64 ht_sz).toNat = ht_sz ∧
    (BitVec.ofNat 64 bkt_off).toNat = bkt_off ∧ (BitVec.ofNat 64 tail_off).toNat = tail_off ∧
    (BitVec.ofNat 64 inq_off).toNat = inq_off ∧ (BitVec.ofNat 64 q_off).toNat = q_off ∧
    scr[ctrl_off.toNat]?.getD 0#32 = BitVec.ofNat 32 occ_bkt ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 1]?.getD 0#32) = BitVec.ofNat 64 bkt_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 2]?.getD 0#32) = BitVec.ofNat 64 inq_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 3]?.getD 0#32) = BitVec.ofNat 64 q_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 6]?.getD 0#32) = BitVec.ofNat 64 ht_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 7]?.getD 0#32) = BitVec.ofNat 64 ht_sz ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 9]?.getD 0#32) = BitVec.ofNat 64 tail_off := by
  unfold dimacsBound at hsc_lt
  rcases hlay with ⟨_, hc_cap, hc12, _, _, hs0, hs1, hs2, hs3, hs6, hs7, hs9,
    _, ho_max, _, _, hcq, hqi, hit, htb, hbh, hht_cap, _, _, _⟩
  unfold congOccBktMax at ho_max
  have hadd : ∀ k : Nat, k ≤ 11 → (ctrl_off + BitVec.ofNat 64 k).toNat = ctrl_off.toNat + k :=
    fun k hk => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hof : ∀ n, n < 2 ^ 32 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hzw : ∀ n, n < 2 ^ 32 → BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n :=
    fun n hn => by
      apply BitVec.eq_of_toNat_eq
      rw [wl_zext32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
  have _ := hscrl
  exact ⟨hadd, hof ht_off (by omega), hof ht_sz (by omega), hof bkt_off (by omega),
    hof tail_off (by omega), hof inq_off (by omega), hof q_off (by omega),
    hs0, by rw [hs1]; exact hzw bkt_off (by omega),
    by rw [hs2]; exact hzw inq_off (by omega), by rw [hs3]; exact hzw q_off (by omega),
    by rw [hs6]; exact hzw ht_off (by omega), by rw [hs7]; exact hzw ht_sz (by omega),
    by rw [hs9]; exact hzw tail_off (by omega)⟩

public theorem wl_do_grow_ctrl {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off : Nat} {ht_sz : BitVec 64}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz.toNat)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hpre : ht_sz.toNat < 8388608 ∧ ht_off + (ht_sz <<< 1#64).toNat ≤ h.scratch_cap.toNat) :
    let ht_sz2 := ht_sz <<< 1#64
    let scr' := scr.set (co + 7) (BitVec.setWidth 32 ht_sz2)
    0 < ht_sz2.toNat ∧ ht_sz2.toNat < 2 ^ 30 ∧ ht_off + ht_sz2.toNat ≤ h.scratch_cap.toNat ∧
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz2.toNat := by
  intro ht_sz2 scr'
  have hsh : ht_sz2.toNat = 2 * ht_sz.toNat := wl_bv64_shl1_lt (by omega)
  rcases hlay with ⟨hc0, hc1, hc12, hgc, hgm, s0, s1, s2, s3, s6, _, s9, ho_pos, ho_max, hpow,
    hht_pos, hcq, hqi, hit, htb, hbh, hht_cap, hqh, hql, hqok⟩
  have hno : ∀ idx, idx ≠ co + 7 → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have h7 : scr'[co + 7]?.getD 0#32 = BitVec.ofNat 32 ht_sz2.toNat := by
    dsimp only [scr']
    rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]; bv_alg
  refine ⟨by omega, by omega, hpre.2, by simp [scr', hscrl],
    ⟨hc0, hc1, hc12, hgc, hgm, by rw [hno co (by omega)]; exact s0,
     by rw [hno (co + 1) (by omega)]; exact s1, by rw [hno (co + 2) (by omega)]; exact s2,
     by rw [hno (co + 3) (by omega)]; exact s3, by rw [hno (co + 6) (by omega)]; exact s6, h7,
     by rw [hno (co + 9) (by omega)]; exact s9, ho_pos, ho_max, hpow, by omega,
     hcq, hqi, hit, htb, hbh, hpre.2,
     by rw [hno (co + 4) (by omega)]; exact hqh, by rw [hno (co + 5) (by omega)]; exact hql,
     fun k hk => by
       rw [hno (co + 5) (by omega)] at hk; rw [hno (co + 4) (by omega)]
       have hslot := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
       rw [hno (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt) (by omega)]
       exact hqok k hk⟩⟩

public theorem wl_set_mode_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {scr : List (BitVec 32)} {mval : BitVec 32} (j : Nat) (hj : j = 10 ∨ j = 11)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr) :
    let scr' := scr.set (co + j) mval
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr' := by
  intro scr'
  rcases hlay with ⟨hc0, hc1, hc12, hgl, hgm, s0, s1, s2, s3, s6, s7, s9, ho_pos, ho_max, hpow,
    hht_pos, hcq, hqi, hit, htb, hbh, hhc, hqh, hql, hqok⟩
  have hj10 : j = 10 ∨ j = 11 := hj
  have hne : ∀ idx, idx ≠ co + j → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi => hne idx (by omega)
  have hocc_c := hocc.2.1
  have hlay_out : CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    ⟨hc0, hc1, hc12, hgl, hgm,
      by rw [hne co (by omega)]; exact s0,
      by rw [hne (co + 1) (by omega)]; exact s1,
      by rw [hne (co + 2) (by omega)]; exact s2,
      by rw [hne (co + 3) (by omega)]; exact s3,
      by rw [hne (co + 6) (by omega)]; exact s6,
      by rw [hne (co + 7) (by omega)]; exact s7,
      by rw [hne (co + 9) (by omega)]; exact s9,
      ho_pos, ho_max, hpow, hht_pos, hcq, hqi, hit, htb, hbh, hhc,
      by rw [hne (co + 4) (by omega)]; exact hqh,
      by rw [hne (co + 5) (by omega)]; exact hql,
      fun k hk => by
        rw [hne (co + 5) (by omega)] at hk; rw [hne (co + 4) (by omega)]
        have hmd := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
        rw [hne (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt) (by omega)]
        exact hqok k hk⟩
  refine ⟨by simp [scr', hscrl], hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hne (ht_off + k) (by omega)]
      rcases hht k hk with he | ht | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩),
    congOccListsOk_frame hocc (fun idx hi => hne idx (by omega))
      (fun b _ => hne (bkt_off + b) (by omega)) (fun b _ => hne (tail_off + b) (by omega))⟩

public theorem wl_rehash_clear_step {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {scrh : List (BitVec 32)} {ih : BitVec 64}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scrh g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scrh.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scrh g_len 0)
    (hht : ∀ k < ih.toNat, scrh[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hocc : CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh)
    (hih_lt : ih.toNat < ht_sz) :
    let scrh' := scrh.set (ht_off + ih.toNat) 0xFFFFFFFF#32
    (BitVec.ofNat 64 ht_off + ih).toNat = ht_off + ih.toNat ∧
    (BitVec.ofNat 64 ht_off + ih).toNat < scrh.length ∧
    (ih + 1#64).toNat = ih.toNat + 1 ∧ scrh'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scrh' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scrh' g_len 0 ∧
    (∀ k < ih.toNat + 1, scrh'[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh' := by
  intro scrh'; unfold dimacsBound at hsc_lt; have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcq, hqi, hit, htb, hbh, hht_cap, _, _, _⟩
  have hhti_n : (BitVec.ofNat 64 ht_off + ih).toNat = ht_off + ih.toNat := by bv_alg
  have hlen' : scrh'.length = h.scratch_cap.toNat := by simp [scrh', hscrl]
  have hno : ∀ idx, idx < ht_off → scrh'[idx]? = scrh[idx]? :=
    fun idx hidx => List.getElem?_set_ne (by omega)
  have hpre : ∀ idx < g_len, scrh'[idx]? = scrh[idx]? := fun idx hi => hno idx (by omega)
  have hocc_c := hocc.2.1
  refine ⟨hhti_n, by rw [hhti_n]; omega, by bv_alg, hlen',
    wl_ctrl_same_of_agree hlay' (by rw [hlen', hscrl]) fun idx hk => hno idx (by omega),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq, fun k hk => ?_,
    congOccListsOk_frame hocc (fun idx hi => hno idx (by omega))
      (fun b hb => hno (bkt_off + b) (by omega)) (fun b hb => hno (tail_off + b) (by omega))⟩
  by_cases hki : k = ih.toNat
  · subst hki; dsimp only [scrh']
    rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
  · dsimp only [scrh']; rw [List.getElem?_set_ne (by omega)]; exact hht k (by omega)

private theorem wl_load_c5 {h : FullHdr} {hp ctrl_off : BitVec 64} {vs : ArrVals} {mo : Mem 64}
    {R : Mem 64 → Prop} (hc5_n : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5)
    (hco5_o : (ctrl_off + 5#64).toNat < vs.scratch_buf.length)
    (hmo : EvHeap h hp vs R mo) :
    (loadVal mo i32 (h.scratch_buf + ctrl_off * 4 + 20)).getD 0#32 =
      vs.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32 := by
  have hm_scr := wl_carve_scr hmo
  have hm_arr : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) mo := by
    framecalc using hm_scr
  have ha_c5 : h.scratch_buf + ctrl_off * 4 + 20 =
      h.scratch_buf + BitVec.ofNat 64 ((i32).bytes * (ctrl_off + 5#64).toNat) := by
    rw [hc5_n]
    change h.scratch_buf + ctrl_off * 4 + 20 =
      h.scratch_buf + BitVec.ofNat 64 (4 * (ctrl_off.toNat + 5))
    bv_alg
  rw [ha_c5, loadVal_array (t := i32) (by decide) hco5_o hm_arr, Option.getD_some,
    wl_getElem_congr hc5_n hco5_o (by rw [← hc5_n]; exact hco5_o),
    List.getElem?_eq_getElem (by rw [← hc5_n]; exact hco5_o), Option.getD_some]

private theorem wl_load_te {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {mo : Mem 64}
    {R : Mem 64 → Prop} (hmo : EvHeap h hp vs R mo) :
    (loadVal mo i64 (hp + 144#64)).getD 0#64 = h.trail_end := by
  have hwp : wp (Γ := fun _ _ _ _ _ _ _ => False) (rs := [i64])
      (fun (v, ()) _ => v = h.trail_end) (fun _ _ _ _ => False)
      (.let_ ⟨.add i64, (.var hp, (.imm 144, ()))⟩ fun p =>
        .load i64 (.var p.fst) fun ld => .ret (.var ld, ())) mo := by
    sym => fsteps_nogrp; ftactic => rfl
  rcases hwp with ⟨v, hv, heq⟩
  dsimp only [Arg.val, lift2, wp] at hv heq
  rw [show hp + (144 : BitVec 64) = hp + 144#64 from rfl] at hv
  rw [hv, Option.getD_some]; exact heq

/-- Weighted lexicographic measure decrease for `kissat_congruence_worklist_merge`'s outer loop. -/
private theorem wl_merge_measure_dec {ho hb : FullHdr}
    {hp ctrl_off tlim ticks_o ticks_b u_o u_b : BitVec 64}
    {occ_bkt : Nat} {vs_o vs_b : ArrVals} {mo mb : Mem 64} {R : Mem 64 → Prop}
    (hcfg : ho.CfgEq hb)
    (hc5_n : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5)
    (hco5_o : (ctrl_off + 5#64).toNat < vs_o.scratch_buf.length)
    (hco5_b : (ctrl_off + 5#64).toNat < vs_b.scratch_buf.length)
    (hmo : EvHeap ho hp vs_o R mo) (hmb : EvHeap hb hp vs_b R mb)
    (hto_lt : ticks_o.toNat < tlim.toNat) (htb_lo : ticks_o.toNat ≤ ticks_b.toNat)
    (hte_b : hb.trail_end.toNat ≤ ho.max_vars.toNat)
    (hq_b : (vs_b.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat ≤ occ_bkt)
    (hstep : ticks_o.toNat < ticks_b.toNat ∨
      (hb.trail_end.toNat - u_b.toNat) + (vs_b.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat <
      (ho.trail_end.toNat - u_o.toNat) + (vs_o.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat) :
    let W := ho.max_vars.toNat + occ_bkt + 1
    (tlim.toNat - ticks_b.toNat) * W +
      (((loadVal mb i64 (hp + 144#64)).getD 0#64).toNat - u_b.toNat) +
      ((loadVal mb i32 (ho.scratch_buf + ctrl_off * 4 + 20)).getD 0#32).toNat <
    (tlim.toNat - ticks_o.toNat) * W +
      (((loadVal mo i64 (hp + 144#64)).getD 0#64).toNat - u_o.toNat) +
      ((loadVal mo i32 (ho.scratch_buf + ctrl_off * 4 + 20)).getD 0#32).toNat := by
  intro W
  have hsc_eq : hb.scratch_buf = ho.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  have hld_b : (loadVal mb i32 (ho.scratch_buf + ctrl_off * 4 + 20)).getD 0#32 =
      vs_b.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32 :=
    hsc_eq ▸ wl_load_c5 hc5_n hco5_b hmb
  rw [wl_load_te hmo, wl_load_te hmb, wl_load_c5 hc5_n hco5_o hmo, hld_b]
  rcases Nat.lt_or_eq_of_le htb_lo with hlt | heq
  · have h1 : tlim.toNat - ticks_b.toNat + 1 ≤ tlim.toNat - ticks_o.toNat := by omega
    have h2 := Nat.mul_le_mul_right W h1
    have h3 : (tlim.toNat - ticks_b.toNat) * W + (ho.max_vars.toNat + occ_bkt) <
        (tlim.toNat - ticks_b.toNat + 1) * W := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [W]; omega
    omega
  · have hs := hstep.resolve_left (by omega); rw [← heq]; omega

public theorem wl_exit_ret_wp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 sout_h : FullHdr} {vs0 sout_vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Γ : Env} {mout : Mem 64}
    (hst : CongCoreState F0 F_cur congEvalGateArrs h0 sout_h vs0 sout_vs)
    (hclr : CongLitMarksClear sout_h.max_vars.toNat sout_vs.lit_mark)
    (hmout : EvHeap sout_h hp sout_vs R mout)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
      CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun _Js => .cons (fun p => .ret (.var p.fst, ())) .nil)
      fun Js => .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p =>
        .load i64 (.var p.fst) fun ld =>
        .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p =>
        .jnz (.var p.fst) (.jump Js.fst (.imm 20, ())) (.jump Js.fst (.imm 1, ()))) mout := by
  refine wp_join_group
    (fun (r, ()) mret => mret = mout ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
    (fun _ ⟨r, ⟨⟩⟩ mret ⟨hmret, hr, huns⟩ => by
      subst hmret
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hQ r sout_h sout_vs mret hst.hdr.cfg hst.arr_lens hst.core hclr
            hst.hdr.cur_vars hst.hdr.fuel hst.hdr.arena_len hst.hdr.tmp_len
            hst.hdr.min_clr_len hst.hdr.extend_len hst.hdr.delayed_len hst.hdr.d_eq
            hst.arena_refs hst.repr_inv hr huns hst.glue_used23_eq hmout)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨rfl, Or.inr rfl, fun _ => cg_unsat_of_inconsistent hst.core.witness hc⟩
        · ftactic =>
            exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
