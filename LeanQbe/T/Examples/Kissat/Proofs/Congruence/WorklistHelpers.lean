/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist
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
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Worklist Helpers & Invariants (`Proofs.Congruence.WorklistHelpers`)

3-word occurrence node invariants, FrameCalc V2 `WlStOk` / `EvHeap` framing helpers,
control-block layout preservation, measure-decrease, and phase/push/pop/rehash preservation
lemmas shared with `WorklistPhases` and `kissat_congruence_worklist`.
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

/-! ## 1. Small BitVec / List Utilities -/

public theorem wl_getElem_congr {α : Type _} {xs : List α} {i j : Nat}
    (heq : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

public theorem wl_bv64_shl1_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  change (x <<< (1#64 : BitVec 64).toNat).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

public theorem wl_bv32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  bv_omega

public theorem wl_zext32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  bv_omega

/-! ## 2. 3-Word Occurrence Node Invariants & `WlStOk` -/

@[expose] public def WlNodePtrOk (g_len occ_end : Nat) (p : BitVec 32) : Prop :=
  p = 0xFFFFFFFF#32 ∨
    (g_len ≤ p.toNat ∧ p.toNat + 2 < occ_end ∧ (p.toNat - g_len) % 3 = 0)

@[expose] public def CongOccNodesOk (F_cur : List (List Nat))
    (cv g_len occ_end ctrl_off bkt_off occ_bkt : Nat) (scr : List (BitVec 32)) : Prop :=
  g_len ≤ occ_end ∧ occ_end ≤ ctrl_off ∧ (occ_end - g_len) % 3 = 0 ∧
  (∀ b < occ_bkt, WlNodePtrOk g_len occ_end (scr[bkt_off + b]?.getD 0xFFFFFFFF#32)) ∧
  ∀ nd, g_len ≤ nd → nd + 2 < occ_end → (nd - g_len) % 3 = 0 →
    let gn := scr[nd]?.getD 0#32
    let raw_lit := scr[nd + 1]?.getD 0#32
    let nxt := scr[nd + 2]?.getD 0xFFFFFFFF#32
    gn.toNat < g_len ∧ CongGateAt congAndArityMax F_cur cv scr g_len gn.toNat ∧
    CongGateInSeq scr g_len gn.toNat 0 ∧ raw_lit.toNat < 2 * cv ∧
    WlNodePtrOk g_len occ_end nxt

@[expose] public def WlStOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat)
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
  CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
    g_len ht_off ht_sz ∧
  CongOccNodesOk F_cur h.cur_vars.toNat g_len occ_end ctrl_off bkt_off occ_bkt vs.scratch_buf

/-! ## 3. `EvHeap` Carving & Packing Helpers -/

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

/-! ## 4. `WlStOk` State Transitions -/

public theorem wlStOk_with_repr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {repr' : List (BitVec 32)}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz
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
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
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
  exact ⟨⟨hlen', hcore', hst.hdr, hrefs', hrepr'⟩, hmk', hsb ▸ hlay, hsb ▸ hseq,
    hsb ▸ hht, hsb ▸ hocc⟩

public theorem wlStOk_with_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz ht_sz'
      occ_end occ_end' : Nat} {scr' : List (BitVec 32)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hl : scr'.length = h.scratch_cap.toNat)
    (hlay' : CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz')
    (hseq' : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr' g_len 0)
    (hht' : CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz')
    (hocc' : CongOccNodesOk F_cur h.cur_vars.toNat g_len occ_end' ctrl_off bkt_off occ_bkt scr')
    (rs' : BitVec 64 := h.res_sz) :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz'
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
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl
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
  exact ⟨⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr'⟩, hmk',
    hsb ▸ hlay', hsb ▸ hseq', hsb ▸ hht', hsb ▸ hocc'⟩

public theorem wl_ctrl_same_of_agree {h : FullHdr} {g_len co occ_bkt bkt_off inq_off q_off
    ht_off ht_sz : Nat} {scr scr' : List (BitVec 32)}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hlen : scr'.length = scr.length)
    (hag : ∀ idx, (co ≤ idx ∧ idx < q_off + occ_bkt) → scr'[idx]? = scr[idx]?) :
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz := by
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, ho_pos, _, _, _, hcq, hqi, _, _, _, _, hql, hqok⟩
  refine congCtrlLayout_same_tail hlay' hlen (by rw [hag (co + 5) ⟨by omega, by omega⟩]; exact hql)
    (fun j hj _ => hag (co + j) ⟨by omega, by omega⟩) (fun k hk => by
      rw [hag (co + 5) ⟨by omega, by omega⟩] at hk; rw [hag (co + 4) ⟨by omega, by omega⟩]
      have hslot := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
      rw [hag (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt) ⟨by omega, by omega⟩]
      exact hqok k hk)

public theorem congOccNodesOk_of_ev_frame {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len g_ev occ_end ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)}
    (hocc : CongOccNodesOk F_cur cv g_len occ_end ctrl_off bkt_off occ_bkt scr)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hin_ev : CongGateInSeq scr g_len g_ev 0)
    (hpref : ∀ idx < g_len, (idx < g_ev ∨ g_ev + 4 ≤ idx) → scr'[idx]? = scr[idx]?)
    (hseq' : CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0)
    (hstr : congGateStride (scr'[g_ev + 1]?.getD 0#32) =
      congGateStride (scr[g_ev + 1]?.getD 0#32))
    (hfr : ∀ idx < h.scratch_cap.toNat, idx < ht_off → (idx < g_ev ∨ g_ev + 4 ≤ idx) →
      (ctrl_off = h.scratch_cap.toNat → scr'[idx]? = scr[idx]?) ∧
      (∀ o b i q, CongCtrlLayout h scr g_len ctrl_off o b i q ht_off ht_sz →
        idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) → ¬ (i ≤ idx ∧ idx < i + o) →
        scr'[idx]? = scr[idx]?)) :
    CongOccNodesOk F_cur cv g_len occ_end ctrl_off bkt_off occ_bkt scr' := by
  have hlay' := hlay; have h_occ1 := hocc.1; have h_occ2 := hocc.2.1
  have hgat_ev := congGateSeqOk_at_of_inSeq hseq hin_ev
  have hgev_bd : g_ev + 4 ≤ g_len := by
    have h2 := (congGateAt_min_step hgat_ev).1; have hb := (congGateAt_min_step hgat_ev).2; omega
  rcases hlay with ⟨_, _, hgc, _, _, _, _, _, _, _, _, _, _, _, hcq, hqi, hib, hbh, hhc, _⟩
  have hkeep : ∀ idx, (g_len ≤ idx ∧ idx < occ_end) ∨ (bkt_off ≤ idx ∧ idx < bkt_off + occ_bkt) →
      scr'[idx]? = scr[idx]? := fun idx hi => by
    have ha : idx < h.scratch_cap.toNat ∧ idx < ht_off ∧ (idx < g_ev ∨ g_ev + 4 ≤ idx) ∧
        idx ≠ ctrl_off + 5 ∧ ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) ∧
        ¬ (inq_off ≤ idx ∧ idx < inq_off + occ_bkt) := by
      rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;>
        refine ⟨by omega, by omega, Or.inr (by omega), by omega, by omega, by omega⟩
    exact (hfr idx ha.1 ha.2.1 ha.2.2.1).2 occ_bkt bkt_off inq_off q_off hlay'
      ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
  refine ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun b hb => ?_, fun nd hn1 hn2 hm3 => ?_⟩
  · rw [hkeep (bkt_off + b) (Or.inr ⟨by omega, by omega⟩)]; exact hocc.2.2.2.1 b hb
  · rw [hkeep nd (Or.inl ⟨hn1, by omega⟩), hkeep (nd + 1) (Or.inl ⟨by omega, by omega⟩),
      hkeep (nd + 2) (Or.inl ⟨by omega, by omega⟩)]
    obtain ⟨hgn_lt, _, hin_gn, hrl_lt, hnxt⟩ := hocc.2.2.2.2 nd hn1 hn2 hm3
    have hin_gn' := congGateInSeq_replace_gate hseq hin_ev hpref hstr hin_gn
    exact ⟨hgn_lt, congGateSeqOk_at_of_inSeq hseq' hin_gn', hin_gn', hrl_lt, hnxt⟩

public theorem wlStOk_of_eval {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_ev ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hc_cap : ctrl_off < h.scratch_cap.toNat)
    (hin_ev : CongGateInSeq vs.scratch_buf g_len g_ev 0)
    (hcfg' : h.CfgEq h')
    (hlen' : ArrLensOk h' congEvalGateArrs vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hclr' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hcv' : h'.cur_vars = h.cur_vars) (hfl' : h'.fuel = h.fuel)
    (har' : h'.arena_len = h.arena_len) (htp' : h'.tmp_len = h.tmp_len)
    (hmc' : h'.min_clr_len = h.min_clr_len) (hex' : h'.extend_len = h.extend_len)
    (hdl' : h'.delayed_len = h.delayed_len) (hd' : h'.d = h.d)
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (hpref' : ∀ idx < g_len, (idx < g_ev ∨ g_ev + 4 ≤ idx) →
      vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hseq' : CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0)
    (hstr' : congGateStride (vs'.scratch_buf[g_ev + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32))
    (hht' : CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
      g_len ht_off ht_sz)
    (hq' : CongQueueCtx h' vs'.scratch_buf g_len ctrl_off ht_off ht_sz)
    (hfr' : ∀ idx < h.scratch_cap.toNat, idx < ht_off → (idx < g_ev ∨ g_ev + 4 ≤ idx) →
      (ctrl_off = h.scratch_cap.toNat → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) ∧
      (∀ o b i q, CongCtrlLayout h vs.scratch_buf g_len ctrl_off o b i q ht_off ht_sz →
        idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) → ¬ (i ≤ idx ∧ idx < i + o) →
        vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)) :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz
      occ_end h0 h' vs0 vs' := by
  have ⟨hst, _, hlays, hseqs, _, hoccs⟩ := hok
  have hgat_ev := congGateSeqOk_at_of_inSeq hseqs hin_ev
  have hgev_bd : g_ev + 4 ≤ g_len := by
    have h2 := (congGateAt_min_step hgat_ev).1; have hb := (congGateAt_min_step hgat_ev).2; omega
  have hsc_cap_eq : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg'
  have hlay' : CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off occ_bkt bkt_off
      inq_off q_off ht_off ht_sz := by
    rcases hq' with hcap | ⟨o', b', i', q', hlo⟩
    · rw [hsc_cap_eq] at hcap; exact absurd hcap (Nat.ne_of_lt hc_cap)
    · have hkeep : ∀ j < 4, vs'.scratch_buf[ctrl_off + j]? = vs.scratch_buf[ctrl_off + j]? :=
        fun j hj => (hfr' (ctrl_off + j) (by have := hlays.2.1; omega)
          (by rcases hlays with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, _⟩
              omega) (Or.inr (by have := hlays.2.2.1; omega))).2
          occ_bkt bkt_off inq_off q_off hlays (by omega)
          (by have := hlays.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
          (by rcases hlays with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩; omega)
      have heq : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 →
          BitVec.ofNat 32 a = BitVec.ofNat 32 b → a = b := fun a b ha hb he => by
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
          congrArg BitVec.toNat he
      have hsc := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
      have h0e := hkeep 0 (by omega); simp only [Nat.add_zero] at h0e
      rcases hlo with ⟨hc1, hc8, hgc, hgm, hlo0, hlo1, hlo2, hlo3, hlo_rest⟩
      rcases hlays with ⟨_, _, _, _, hls0, hls1, hls2, hls3, _, _, _, hls_max, _, _, _, hlsqi,
        hlsib, hlsbh, hlsht⟩
      unfold congOccBktMax at hlo_rest hls_max
      have h0_eq : o' = occ_bkt := heq _ _ (by omega) (by omega) (by rw [← hlo0, h0e, hls0])
      have h1_eq : b' = bkt_off :=
        heq _ _ (by omega) (by omega) (by rw [← hlo1, hkeep 1 (by omega), hls1])
      have h2_eq : i' = inq_off :=
        heq _ _ (by omega) (by omega) (by rw [← hlo2, hkeep 2 (by omega), hls2])
      have h3_eq : q' = q_off :=
        heq _ _ (by omega) (by omega) (by rw [← hlo3, hkeep 3 (by omega), hls3])
      subst h0_eq h1_eq h2_eq h3_eq; exact ⟨hc1, hc8, hgc, hgm, hlo0, hlo1, hlo2, hlo3, hlo_rest⟩
  have hhdr : UnitHdrFrame h h' :=
    ⟨hcfg', hcv', hfl', har', htp', hmc', hex', hdl', hd'⟩
  have hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' :=
    ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs'.trans hst.arena_refs, hrepr'⟩
  have hocc' := congOccNodesOk_of_ev_frame (h := h) hoccs hlays hseqs hin_ev hpref'
    (hcv' ▸ hseq') hstr' hfr'
  exact ⟨hst', hclr', hlay', hseq', hht', hcv' ▸ hocc'⟩

/-! ## 5. Control Arithmetic, Phase 0, Push/Relink/Pop/Rehash Preservation -/

public theorem wl_ctrl_arith {h : FullHdr} {scr : List (BitVec 32)} {g_len : Nat}
    {ctrl_off : BitVec 64} {occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hht_bnd : ht_sz < 2 ^ 30) (hscrl : scr.length = h.scratch_cap.toNat)
    (hlay : CongCtrlLayout h scr g_len ctrl_off.toNat occ_bkt bkt_off inq_off q_off ht_off ht_sz) :
    (ctrl_off + 1#64).toNat = ctrl_off.toNat + 1 ∧
    (ctrl_off + 2#64).toNat = ctrl_off.toNat + 2 ∧
    (ctrl_off + 3#64).toNat = ctrl_off.toNat + 3 ∧
    (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4 ∧
    (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5 ∧
    (ctrl_off + 6#64).toNat = ctrl_off.toNat + 6 ∧
    (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 ∧
    scr[ctrl_off.toNat]?.getD 0#32 = BitVec.ofNat 32 occ_bkt ∧
    scr[(ctrl_off + 1#64).toNat]?.getD 0#32 = BitVec.ofNat 32 bkt_off ∧
    scr[(ctrl_off + 2#64).toNat]?.getD 0#32 = BitVec.ofNat 32 inq_off ∧
    scr[(ctrl_off + 3#64).toNat]?.getD 0#32 = BitVec.ofNat 32 q_off ∧
    scr[(ctrl_off + 6#64).toNat]?.getD 0#32 = BitVec.ofNat 32 ht_off ∧
    scr[(ctrl_off + 7#64).toNat]?.getD 0#32 = BitVec.ofNat 32 ht_sz ∧
    (BitVec.ofNat 32 bkt_off).setWidth 64 = BitVec.ofNat 64 bkt_off ∧
    (BitVec.ofNat 32 inq_off).setWidth 64 = BitVec.ofNat 64 inq_off ∧
    (BitVec.ofNat 32 q_off).setWidth 64 = BitVec.ofNat 64 q_off ∧
    (BitVec.ofNat 32 ht_off).setWidth 64 = BitVec.ofNat 64 ht_off ∧
    (BitVec.ofNat 32 ht_sz).setWidth 64 = BitVec.ofNat 64 ht_sz ∧
    (BitVec.ofNat 64 ht_off).toNat = ht_off ∧ (BitVec.ofNat 64 ht_sz).toNat = ht_sz ∧
    (BitVec.ofNat 64 bkt_off).toNat = bkt_off ∧ (BitVec.ofNat 64 inq_off).toNat = inq_off ∧
    (BitVec.ofNat 64 q_off).toNat = q_off := by
  unfold dimacsBound at hsc_lt
  rcases hlay with ⟨hc_cap, hc_8, _, _, hs0, hs1, hs2, hs3, hs6, hs7,
    _, ho_max, _, _, hcq, hqi, hib, hbh, hht_cap, _⟩
  unfold congOccBktMax at ho_max
  have h1 : (ctrl_off + 1#64).toNat = ctrl_off.toNat + 1 := by bv_omega
  have h2 : (ctrl_off + 2#64).toNat = ctrl_off.toNat + 2 := by bv_omega
  have h3 : (ctrl_off + 3#64).toNat = ctrl_off.toNat + 3 := by bv_omega
  have h4 : (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4 := by bv_omega
  have h5 : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5 := by bv_omega
  have h6 : (ctrl_off + 6#64).toNat = ctrl_off.toNat + 6 := by bv_omega
  have h7 : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 := by bv_omega
  refine ⟨h1, h2, h3, h4, h5, h6, h7, hs0, h1 ▸ hs1, h2 ▸ hs2, h3 ▸ hs3, h6 ▸ hs6, h7 ▸ hs7,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

public theorem wl_phase0_clear_step {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    {scri : List (BitVec 32)} {i : BitVec 64}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scri g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hscrl : scri.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scri g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scri scri g_len ht_off ht_sz)
    (hbkt : ∀ b < i.toNat, scri[bkt_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hi_lt : i.toNat < occ_bkt) :
    let scri' := (scri.set (bkt_off + i.toNat) 0xFFFFFFFF#32).set (inq_off + i.toNat) 0#32
    (BitVec.ofNat 64 bkt_off + i).toNat = bkt_off + i.toNat ∧
    (BitVec.ofNat 64 inq_off + i).toNat = inq_off + i.toNat ∧
    (i + 1#64).toNat = i.toNat + 1 ∧ scri'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scri' g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scri' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scri' scri' g_len ht_off ht_sz ∧
    (∀ b < i.toNat + 1, scri'[bkt_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) := by
  intro scri'; unfold dimacsBound at hsc_lt; have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, ho_max, _, _, hcq, hqi, hib, hbh, hht_cap, _⟩
  unfold congOccBktMax at ho_max
  have hlen' : scri'.length = h.scratch_cap.toNat := by simp [scri', hscrl]
  have hno : ∀ idx, (co ≤ idx ∧ idx < q_off + occ_bkt) ∨ idx < g_len ∨ ht_off ≤ idx →
      scri'[idx]? = scri[idx]? := fun idx hidx => by
    dsimp only [scri']
    rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega)]
  have hpre : ∀ idx < g_len, scri'[idx]? = scri[idx]? := fun idx hi => hno idx (Or.inr (Or.inl hi))
  refine ⟨by bv_omega, by bv_omega, by bv_omega, hlen',
    wl_ctrl_same_of_agree hlay' (by rw [hlen', hscrl]) fun idx hk => hno idx (Or.inl hk),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hno (ht_off + k) (Or.inr (Or.inr (by omega)))]
      rcases hht k hk with he | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩,
    fun b hb => ?_⟩
  by_cases hbi : b = i.toNat
  · subst hbi; dsimp only [scri']; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
  · dsimp only [scri']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hbkt b (by omega)

public theorem wl_phase0_finalize {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat} {scri : List (BitVec 32)}
    (hlay : CongCtrlLayout h scri g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hscrl : scri.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scri g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scri scri g_len ht_off ht_sz)
    (hbkt : ∀ b < occ_bkt, scri[bkt_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    let scr_f := (scri.set (co + 4) 0#32).set (co + 5) 0#32
    scr_f.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr_f g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr_f g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr_f scr_f g_len ht_off ht_sz ∧
    CongOccNodesOk F_cur cv g_len g_len co bkt_off occ_bkt scr_f := by
  intro scr_f; have hlay' := hlay
  rcases hlay with ⟨hc1, hc8, hgc, _, _, _, _, _, _, _, ho_pos, _, _, _, hcq, hqi, hib, hbh, hhc, _⟩
  have hq4 : scr_f[co + 4]?.getD 0#32 = 0#32 := by
    dsimp only [scr_f]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hscrl]; omega),
      Option.getD_some]
  have hq5 : scr_f[co + 5]?.getD 0#32 = 0#32 := by
    dsimp only [scr_f]; rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
  have hno : ∀ idx, idx < co ∨ co + 8 ≤ idx → scr_f[idx]? = scri[idx]? := fun idx hidx => by
    dsimp only [scr_f]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hpre : ∀ idx < g_len, scr_f[idx]? = scri[idx]? :=
    fun idx hi => hno idx (Or.inl (by omega))
  refine ⟨by simp [scr_f, hscrl], congCtrlLayout_set_q hlay' (by simp [scr_f])
      (fun i _ h4 h5 => by
        dsimp only [scr_f]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
      (by rw [hq4]; exact ho_pos) (by rw [hq5]; exact Nat.zero_le _)
      (fun k hk => by rw [hq5] at hk; cases hk),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hno (ht_off + k) (Or.inr (by omega))]
      rcases hht k hk with he | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩,
    ⟨Nat.le_refl _, hgc, by simp, fun b hb =>
      Or.inl (by rw [hno (bkt_off + b) (Or.inr (by omega))]; exact hbkt b hb), fun _ => by omega⟩⟩

public theorem wl_push3_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end b : Nat}
    {scr : List (BitVec 32)} {gn raw_lit : BitVec 32}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scr)
    (hocc3 : occ_end + 3 ≤ co) (hb : b < occ_bkt) (hgn : gn.toNat < g_len)
    (hgat : CongGateAt congAndArityMax F_cur cv scr g_len gn.toNat)
    (hin_gn : CongGateInSeq scr g_len gn.toNat 0)
    (hlit : raw_lit.toNat < 2 * cv) :
    let head := scr[bkt_off + b]?.getD 0xFFFFFFFF#32
    let scr' := (((scr.set occ_end gn).set (occ_end + 1) raw_lit).set
      (occ_end + 2) head).set (bkt_off + b) (BitVec.ofNat 32 occ_end)
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    CongOccNodesOk F_cur cv g_len (occ_end + 3) co bkt_off occ_bkt scr' := by
  intro head scr'; have hlay' := hlay; unfold dimacsBound at hsc_lt
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcq, hqi, hib, hbh, hhc, _⟩
  have hge := hocc.1; have hev := hocc.2.2.1
  have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hscrl]
  have hno : ∀ idx, (co ≤ idx ∧ idx < inq_off) ∨ idx < g_len ∨ ht_off ≤ idx →
      scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega)]
  have hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]? :=
    fun idx hi => hno idx (Or.inr (Or.inl hi))
  have hptr_w : ∀ {p : BitVec 32},
      WlNodePtrOk g_len occ_end p → WlNodePtrOk g_len (occ_end + 3) p := fun hp => by
    rcases hp with rfl | ⟨h1, h2, h3⟩; exact Or.inl rfl; exact Or.inr ⟨h1, by omega, h3⟩
  have hkeep : ∀ idx, g_len ≤ idx → idx < occ_end → scr'[idx]? = scr[idx]? := fun idx h1 h2 => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  refine ⟨hlen', wl_ctrl_same_of_agree hlay' (by rw [hlen', hscrl])
      fun idx hk => hno idx (Or.inl ⟨hk.1, by omega⟩),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hno (ht_off + k) (Or.inr (Or.inr (by omega)))]
      rcases hht k hk with he | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩,
    ⟨by omega, by omega, by omega, fun b' hb' => ?_, fun nd hn1 hn2 hm3 => ?_⟩⟩
  · by_cases hbb : b' = b
    · subst hbb; dsimp only [scr']
      have hoe_32 : (BitVec.ofNat 32 occ_end).toNat = occ_end := by bv_omega
      rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
      exact Or.inr ⟨by rw [hoe_32]; exact hge, by rw [hoe_32]; omega, by rw [hoe_32]; exact hev⟩
    · dsimp only [scr']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hptr_w (hocc.2.2.2.1 b' hb')
  · by_cases hnd : nd = occ_end
    · subst nd
      have hg0 : scr'[occ_end]? = some gn := by
        dsimp only [scr']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hscrl]; omega)]
      have hg1 : scr'[occ_end + 1]? = some raw_lit := by
        dsimp only [scr']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by simp [hscrl]; omega)]
      have hg2 : scr'[occ_end + 2]? = some head := by
        dsimp only [scr']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hscrl]; omega)]
      rw [hg0, hg1, hg2, Option.getD_some, Option.getD_some, Option.getD_some]
      exact ⟨hgn, congGateAt_frame hpre hgat, congGateInSeq_frame hpre hin_gn, hlit,
        hptr_w (hocc.2.2.2.1 b hb)⟩
    · have hnd_lt : nd + 2 < occ_end := by omega
      rw [hkeep nd hn1 (by omega), hkeep (nd + 1) (by omega) (by omega),
        hkeep (nd + 2) (by omega) hnd_lt]
      obtain ⟨g1, g2, g3, g4, g5⟩ := hocc.2.2.2.2 nd hn1 hnd_lt hm3
      exact ⟨g1, congGateAt_frame hpre g2, congGateInSeq_frame hpre g3, g4, hptr_w g5⟩

public theorem wl_relink_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end nd b_dst : Nat}
    {scr : List (BitVec 32)}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scr)
    (hge : g_len ≤ nd) (hnd2 : nd + 2 < occ_end) (hm3 : (nd - g_len) % 3 = 0)
    (hb : b_dst < occ_bkt) :
    let scr' := (scr.set (nd + 2) (scr[bkt_off + b_dst]?.getD 0xFFFFFFFF#32)).set
      (bkt_off + b_dst) (BitVec.ofNat 32 nd)
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scr' := by
  intro scr'; have hlay' := hlay; unfold dimacsBound at hsc_lt
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcq, hqi, hib, hbh, hhc, _⟩
  have hocc_c := hocc.2.1; have hlen' : scr'.length = h.scratch_cap.toNat := by simp [scr', hscrl]
  have hno : ∀ idx, (co ≤ idx ∧ idx < inq_off) ∨ idx < g_len ∨ ht_off ≤ idx →
      scr'[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | _ | _ <;> omega)]
  have hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]? :=
    fun idx hi => hno idx (Or.inr (Or.inl hi))
  refine ⟨hlen', wl_ctrl_same_of_agree hlay' (by rw [hlen', hscrl])
      fun idx hk => hno idx (Or.inl ⟨hk.1, by omega⟩),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hno (ht_off + k) (Or.inr (Or.inr (by omega)))]
      rcases hht k hk with he | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩,
    ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun b' hb' => ?_, fun nd' hn1 hn2 hm3' => ?_⟩⟩
  · by_cases hbb : b' = b_dst
    · subst hbb; dsimp only [scr']
      have hnd_32 : (BitVec.ofNat 32 nd).toNat = nd := by bv_omega
      rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
      exact Or.inr ⟨by rw [hnd_32]; exact hge,
        by rw [hnd_32]; exact hnd2, by rw [hnd_32]; exact hm3⟩
    · dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hocc.2.2.2.1 b' hb'
  · have e0 : scr'[nd']? = scr[nd']? := by
      dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have e1 : scr'[nd' + 1]? = scr[nd' + 1]? := by
      dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have e2 : scr'[nd' + 2]? = if nd' = nd then
        some (scr[bkt_off + b_dst]?.getD 0xFFFFFFFF#32) else scr[nd' + 2]? := by
      dsimp only [scr']; split
      · rename_i heq; subst heq
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hscrl]; omega)]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    obtain ⟨g1, g2, g3, g4, g5⟩ := hocc.2.2.2.2 nd' hn1 hn2 hm3'
    rw [e0, e1]; refine ⟨g1, congGateAt_frame hpre g2, congGateInSeq_frame hpre g3, g4, ?_⟩
    rw [e2]; split
    · rw [Option.getD_some]; exact hocc.2.2.2.1 b_dst hb
    · exact g5

public theorem wl_pop_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {scr : List (BitVec 32)}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scr)
    (hpos : 0 < (scr[co + 5]?.getD 0#32).toNat) :
    let qh := scr[co + 4]?.getD 0#32; let ql := scr[co + 5]?.getD 0#32
    let b := scr[q_off + qh.toNat]?.getD 0#32
    let nqh := (qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32)
    let scr1 := (((scr.set (co + 4) nqh).set (co + 5) (ql - 1#32)).set
      (inq_off + b.toNat) 0#32).set (bkt_off + b.toNat) 0xFFFFFFFF#32
    b.toNat < occ_bkt ∧ nqh.toNat < occ_bkt ∧ scr1.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr1 g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr1 g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr1 scr1 g_len ht_off ht_sz ∧
    WlNodePtrOk g_len occ_end (scr[bkt_off + b.toNat]?.getD 0xFFFFFFFF#32) ∧
    CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scr1 ∧
    (scr1[co + 5]?.getD 0#32).toNat < ql.toNat := by
  intro qh ql b nqh scr1
  have ⟨hb_lt, hnqh_lt, hlay_pop⟩ := congCtrlLayout_pop_q hlay hscrl hpos
  change b.toNat < occ_bkt at hb_lt
  let scr_pop := ((scr.set (co + 4) nqh).set (co + 5) (ql - 1#32)).set (inq_off + b.toNat) 0#32
  have hscrl_pop : scr_pop.length = h.scratch_cap.toNat := by simp [scr_pop, hscrl]
  have hlay_pop' := hlay_pop
  rcases hlay_pop with ⟨hc1, hc8, _, _, _, _, _, _, _, _, _, _, _, _, hcq, hqi, hib, hbh, hhc, _⟩
  have hlen1 : scr1.length = h.scratch_cap.toNat := by simp [scr1, hscrl]
  have hdisj : ∀ idx, idx < co ∨ ht_off ≤ idx → scr1[idx]? = scr[idx]? := fun idx hidx => by
    dsimp only [scr1]
    rw [List.getElem?_set_ne (by rcases hidx with _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with _ | _ <;> omega),
      List.getElem?_set_ne (by rcases hidx with _ | _ <;> omega)]
  have hpre : ∀ idx < g_len, scr1[idx]? = scr[idx]? :=
    fun idx hi => hdisj idx (Or.inl (by omega))
  have hql_dec : (scr1[co + 5]?.getD 0#32).toNat < ql.toNat := by
    dsimp only [scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
    change 0 < ql.toNat at hpos; bv_omega
  refine ⟨hb_lt, hnqh_lt, hlen1, wl_ctrl_same_of_agree hlay_pop' (by rw [hlen1, hscrl_pop])
      fun idx _ => by dsimp only [scr1]; exact List.getElem?_set_ne (by omega),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hdisj (ht_off + k) (Or.inr (by omega))]
      rcases hht k hk with he | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩,
    hocc.2.2.2.1 b.toNat hb_lt,
    ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun b' hb' => ?_, fun nd hn1 hn2 hm3 => ?_⟩, hql_dec⟩
  · by_cases hbb : b' = b.toNat
    · subst hbb; dsimp only [scr1]
      rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]; exact Or.inl rfl
    · dsimp only [scr1]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hocc.2.2.2.1 b' hb'
  · have hocc_c := hocc.2.1
    rw [hdisj nd (Or.inl (by omega)), hdisj (nd + 1) (Or.inl (by omega)),
      hdisj (nd + 2) (Or.inl (by omega))]
    obtain ⟨g1, g2, g3, g4, g5⟩ := hocc.2.2.2.2 nd hn1 hn2 hm3
    exact ⟨g1, congGateAt_frame hpre g2, congGateInSeq_frame hpre g3, g4, g5⟩

public theorem wl_rehash_clear_step {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {scrh : List (BitVec 32)} {ih : BitVec 64}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scrh g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz)
    (hscrl : scrh.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scrh g_len 0)
    (hht : ∀ k < ih.toNat, scrh[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hocc : CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scrh)
    (hih_lt : ih.toNat < ht_sz) :
    let scrh' := scrh.set (ht_off + ih.toNat) 0xFFFFFFFF#32
    (BitVec.ofNat 64 ht_off + ih).toNat = ht_off + ih.toNat ∧
    (BitVec.ofNat 64 ht_off + ih).toNat < scrh.length ∧
    (ih + 1#64).toNat = ih.toNat + 1 ∧ scrh'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scrh' g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scrh' g_len 0 ∧
    (∀ k < ih.toNat + 1, scrh'[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    CongOccNodesOk F_cur cv g_len occ_end co bkt_off occ_bkt scrh' := by
  intro scrh'; unfold dimacsBound at hsc_lt; have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcq, hqi, hib, hbh, hht_cap, _⟩
  have hhti_n : (BitVec.ofNat 64 ht_off + ih).toNat = ht_off + ih.toNat := by bv_omega
  have hlen' : scrh'.length = h.scratch_cap.toNat := by simp [scrh', hscrl]
  have hno : ∀ idx, idx < ht_off → scrh'[idx]? = scrh[idx]? :=
    fun idx hidx => List.getElem?_set_ne (by omega)
  have hpre : ∀ idx < g_len, scrh'[idx]? = scrh[idx]? := fun idx hi => hno idx (by omega)
  refine ⟨hhti_n, by rw [hhti_n]; omega, by bv_omega, hlen',
    wl_ctrl_same_of_agree hlay' (by rw [hlen', hscrl]) fun idx hk => hno idx (by omega),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq, fun k hk => ?_,
    ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun b' hb' => by
       rw [hno (bkt_off + b') (by omega)]; exact hocc.2.2.2.1 b' hb',
     fun nd hn1 hn2 hm3 => by
       have hocc_c := hocc.2.1
       rw [hno nd (by omega), hno (nd + 1) (by omega), hno (nd + 2) (by omega)]
       obtain ⟨g1, g2, g3, g4, g5⟩ := hocc.2.2.2.2 nd hn1 hn2 hm3
       exact ⟨g1, congGateAt_frame hpre g2, congGateInSeq_frame hpre g3, g4, g5⟩⟩⟩
  by_cases hki : k = ih.toNat
  · subst hki; dsimp only [scrh']
    rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]
  · dsimp only [scrh']; rw [List.getElem?_set_ne (by omega)]; exact hht k (by omega)

public theorem wl_do_grow_ctrl {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off inq_off q_off ht_off : Nat} {ht_sz : BitVec 64}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz.toNat)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hpre : ht_sz.toNat < 8388608 ∧ ht_off + (ht_sz <<< 1#64).toNat ≤ h.scratch_cap.toNat) :
    let ht_sz2 := ht_sz <<< 1#64
    let scr' := scr.set (co + 7) (BitVec.setWidth 32 ht_sz2)
    0 < ht_sz2.toNat ∧ ht_sz2.toNat ≤ 2 * congHashMaxSz ∧ ht_sz2.toNat < 2 ^ 30 ∧
    ht_off + ht_sz2.toNat ≤ h.scratch_cap.toNat ∧ scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off inq_off q_off ht_off ht_sz2.toNat := by
  intro ht_sz2 scr'; unfold congHashMaxSz
  have hsh : ht_sz2.toNat = 2 * ht_sz.toNat := wl_bv64_shl1_lt (by omega); have hlay' := hlay
  rcases hlay with ⟨hc1, hc8, hgc, hgm, s0, s1, s2, s3, s6, _, ho_pos, ho_max, hpow, hht_pos,
    hcq, hqi, hib, hbh, hht_cap, hqh, hql, hqok⟩
  have hno : ∀ idx, idx ≠ co + 7 → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have h7 : scr'[co + 7]?.getD 0#32 = BitVec.ofNat 32 ht_sz2.toNat := by
    dsimp only [scr']
    rw [List.getElem?_set_self (by simp [hscrl]; omega), Option.getD_some]; bv_omega
  refine ⟨by omega, by omega, by omega, hpre.2, by simp [scr', hscrl],
    ⟨hc1, hc8, hgc, hgm, by rw [hno co (by omega)]; exact s0,
     by rw [hno (co + 1) (by omega)]; exact s1, by rw [hno (co + 2) (by omega)]; exact s2,
     by rw [hno (co + 3) (by omega)]; exact s3, by rw [hno (co + 6) (by omega)]; exact s6, h7,
     ho_pos, ho_max, hpow, by omega, hcq, hqi, hib, hbh, hpre.2,
     by rw [hno (co + 4) (by omega)]; exact hqh, by rw [hno (co + 5) (by omega)]; exact hql,
     fun k hk => by
       rw [hno (co + 5) (by omega)] at hk; rw [hno (co + 4) (by omega)]
       have hslot := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
       rw [hno (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt) (by omega)]
       exact hqok k hk⟩⟩

/-! ## 6. Control Loads, Measure Decrease & Exit Helper -/

public theorem wl_load_c5 {h : FullHdr} {hp ctrl_off : BitVec 64} {vs : ArrVals} {mo : Mem 64}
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
    bv_omega
  rw [ha_c5, loadVal_array (t := i32) (by decide) hco5_o hm_arr, Option.getD_some,
    wl_getElem_congr hc5_n hco5_o (by rw [← hc5_n]; exact hco5_o),
    List.getElem?_eq_getElem (by rw [← hc5_n]; exact hco5_o), Option.getD_some]

public theorem wl_measure_dec {ho hb : FullHdr} {hp ctrl_off tlim ticks_o ticks_b : BitVec 64}
    {occ_bkt : Nat} {ql : BitVec 32} {vsb : ArrVals} {mo mb : Mem 64}
    {R : Mem 64 → Prop}
    (hcfg : ho.CfgEq hb)
    (hc5_n : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5)
    (hco5_b : (ctrl_off + 5#64).toNat < vsb.scratch_buf.length)
    (hld_o : (loadVal mo i32 (ho.scratch_buf + ctrl_off * 4 + 20)).getD 0#32 = ql)
    (hmb : EvHeap hb hp vsb R mb)
    (hto_lt : ticks_o.toNat < tlim.toNat)
    (hq_lt : (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat ≤ occ_bkt)
    (hstep_b : ticks_o.toNat < ticks_b.toNat ∨ (hb.inconsistent = 0#64 ∧
      (vsb.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat < ql.toNat))
    (htb_lo : ticks_o.toNat ≤ ticks_b.toNat) :
    (tlim.toNat - ticks_b.toNat) * (occ_bkt + 1) +
      ((loadVal mb i32 (ho.scratch_buf + ctrl_off * 4 + 20)).getD 0#32).toNat <
    (tlim.toNat - ticks_o.toNat) * (occ_bkt + 1) +
      ((loadVal mo i32 (ho.scratch_buf + ctrl_off * 4 + 20)).getD 0#32).toNat := by
  have hsc_eq : hb.scratch_buf = ho.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  have hld_b := hsc_eq ▸ wl_load_c5 hc5_n hco5_b hmb
  rw [hld_b, hld_o]; rcases Nat.lt_or_eq_of_le htb_lo with hlt | heq
  · have h1 : tlim.toNat - ticks_b.toNat + 1 ≤ tlim.toNat - ticks_o.toNat := by omega
    have h2 := Nat.mul_le_mul_right (occ_bkt + 1) h1
    have h3 : (tlim.toNat - ticks_b.toNat) * (occ_bkt + 1) + occ_bkt <
        (tlim.toNat - ticks_b.toNat + 1) * (occ_bkt + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  · have hql_lt := (hstep_b.resolve_left (by omega)).2; rw [← heq]; omega

public theorem wl_ctrl_eqs {h : FullHdr} {scr : List (BitVec 32)} {g_len : Nat}
    {ctrl_off : BitVec 64} {occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hht_bnd : ht_sz < 2 ^ 30) (hscrl : scr.length = h.scratch_cap.toNat)
    (hlay : CongCtrlLayout h scr g_len ctrl_off.toNat occ_bkt bkt_off inq_off q_off ht_off ht_sz) :
    ∃ (hc0 : ctrl_off.toNat < scr.length) (hc1 : (ctrl_off + 1#64).toNat < scr.length)
      (hc2 : (ctrl_off + 2#64).toNat < scr.length) (hc3 : (ctrl_off + 3#64).toNat < scr.length)
      (hc6 : (ctrl_off + 6#64).toNat < scr.length) (hc7 : (ctrl_off + 7#64).toNat < scr.length),
      (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4 ∧
      (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5 ∧
      (BitVec.ofNat 64 ht_off).toNat = ht_off ∧ (BitVec.ofNat 64 ht_sz).toNat = ht_sz ∧
      (BitVec.ofNat 64 bkt_off).toNat = bkt_off ∧ (BitVec.ofNat 64 inq_off).toNat = inq_off ∧
      (BitVec.ofNat 64 q_off).toNat = q_off ∧ scr[ctrl_off.toNat]'hc0 = BitVec.ofNat 32 occ_bkt ∧
      BitVec.setWidth 64 (scr[(ctrl_off + 1#64).toNat]'hc1) = BitVec.ofNat 64 bkt_off ∧
      BitVec.setWidth 64 (scr[(ctrl_off + 2#64).toNat]'hc2) = BitVec.ofNat 64 inq_off ∧
      BitVec.setWidth 64 (scr[(ctrl_off + 3#64).toNat]'hc3) = BitVec.ofNat 64 q_off ∧
      BitVec.setWidth 64 (scr[(ctrl_off + 6#64).toNat]'hc6) = BitVec.ofNat 64 ht_off ∧
      BitVec.setWidth 64 (scr[(ctrl_off + 7#64).toNat]'hc7) = BitVec.ofNat 64 ht_sz := by
  have ⟨hc1_n, hc2_n, hc3_n, hc4_n, hc5_n, hc6_n, hc7_n, hs0_c, hs1_c, hs2_c, hs3_c, hs6_c, hs7_c,
    hb32, hi32, hq32, hho32, hhs32, hho_n, hhs_n, hb64, hi64, hq64⟩ :=
    wl_ctrl_arith hsc_lt hht_bnd hscrl hlay
  have hc_cap := hlay.1; have hc_8 := hlay.2.1
  have hc0 : ctrl_off.toNat < scr.length := by rw [hscrl]; exact hc_cap
  have hc1 : (ctrl_off + 1#64).toNat < scr.length := by rw [hscrl, hc1_n]; omega
  have hc2 : (ctrl_off + 2#64).toNat < scr.length := by rw [hscrl, hc2_n]; omega
  have hc3 : (ctrl_off + 3#64).toNat < scr.length := by rw [hscrl, hc3_n]; omega
  have hc6 : (ctrl_off + 6#64).toNat < scr.length := by rw [hscrl, hc6_n]; omega
  have hc7 : (ctrl_off + 7#64).toNat < scr.length := by rw [hscrl, hc7_n]; omega
  rw [List.getElem?_eq_getElem hc0, Option.getD_some] at hs0_c
  rw [List.getElem?_eq_getElem hc1, Option.getD_some] at hs1_c
  rw [List.getElem?_eq_getElem hc2, Option.getD_some] at hs2_c
  rw [List.getElem?_eq_getElem hc3, Option.getD_some] at hs3_c
  rw [List.getElem?_eq_getElem hc6, Option.getD_some] at hs6_c
  rw [List.getElem?_eq_getElem hc7, Option.getD_some] at hs7_c
  exact ⟨hc0, hc1, hc2, hc3, hc6, hc7, hc4_n, hc5_n, hho_n, hhs_n, hb64, hi64, hq64, hs0_c,
    hs1_c ▸ hb32, hs2_c ▸ hi32, hs3_c ▸ hq32, hs6_c ▸ hho32, hs7_c ▸ hhs32⟩

public theorem wl_pop_bounds {h : FullHdr} {scr : List (BitVec 32)} {ctrl_off : BitVec 64}
    {g_len occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len ctrl_off.toNat occ_bkt bkt_off
      inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hc4_n : (ctrl_off + 4#64).toNat = ctrl_off.toNat + 4)
    (hc5_n : (ctrl_off + 5#64).toNat = ctrl_off.toNat + 5)
    (hql_pos : 0 < (scr[ctrl_off.toNat + 5]?.getD 0#32).toNat) :
    ∃ (hc4 : (ctrl_off + 4).toNat < scr.length)
      (hq_arr : (BitVec.ofNat 64 q_off + BitVec.setWidth 64
        (scr[(ctrl_off + 4).toNat]'hc4)).toNat < scr.length),
      (scr[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
        (scr[(ctrl_off + 4).toNat]'hc4)).toNat]'hq_arr).toNat < occ_bkt ∧
      (let qh := scr[ctrl_off.toNat + 4]?.getD 0#32
       let ql := scr[ctrl_off.toNat + 5]?.getD 0#32
       let b := scr[q_off + qh.toNat]?.getD 0#32
       let qidx := (BitVec.ofNat 64 q_off +
         BitVec.setWidth 64 (scr[(ctrl_off + 4).toNat]'hc4)).toNat
       let bv := scr[qidx]'hq_arr
       let scr3 := ((scr.set (ctrl_off + 4).toNat
           (scr[(ctrl_off + 4).toNat]'hc4 + 1 &&& BitVec.ofNat 32 occ_bkt - 1)).set
           (ctrl_off + 5).toNat (scr[(ctrl_off + 5).toNat]'(by
             rw [show (ctrl_off + 5).toNat = ctrl_off.toNat + 5 from hc5_n, hscrl]
             have := hlay.2.1; omega) - 1)).set
           (BitVec.ofNat 64 inq_off + BitVec.setWidth 64 bv).toNat 0
       scr3.set (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 bv).toNat 4294967295 =
       (((scr.set (ctrl_off.toNat + 4)
           ((qh + 1#32) &&& (BitVec.ofNat 32 occ_bkt - 1#32))).set
           (ctrl_off.toNat + 5) (ql - 1#32)).set (inq_off + b.toNat) 0#32).set
           (bkt_off + b.toNat) 0xFFFFFFFF#32 ∧
       (∀ h3 : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 bv).toNat < scr3.length,
         scr3[(BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 bv).toNat]'h3 =
           scr[bkt_off + b.toNat]?.getD 0xFFFFFFFF#32)) := by
  unfold dimacsBound at hsc_lt
  have ⟨_, hc8, _, _, _, _, _, _, _, _, _, _, _, _, hcq, hqi, hib, hbh, hhc, hqh_lt, hqok⟩ :=
    hlay
  let qh := scr[ctrl_off.toNat + 4]?.getD 0#32
  let ql := scr[ctrl_off.toNat + 5]?.getD 0#32
  let b := scr[q_off + qh.toNat]?.getD 0#32
  have hc4_n' : (ctrl_off + 4).toNat = ctrl_off.toNat + 4 := hc4_n
  have hc5_n' : (ctrl_off + 5).toNat = ctrl_off.toNat + 5 := hc5_n
  have hc4 : (ctrl_off + 4).toNat < scr.length := by rw [hc4_n', hscrl]; omega
  have hc4' : ctrl_off.toNat + 4 < scr.length := by rw [hscrl]; omega
  have hc5' : ctrl_off.toNat + 5 < scr.length := by rw [hscrl]; omega
  have hqhe : scr[(ctrl_off + 4).toNat]'hc4 = qh := by
    dsimp only [qh]
    rw [wl_getElem_congr hc4_n' hc4 hc4', List.getElem?_eq_getElem hc4', Option.getD_some]
  have hqle : scr[(ctrl_off + 5).toNat]'(by rw [hc5_n']; exact hc5') = ql := by
    dsimp only [ql]
    rw [wl_getElem_congr hc5_n' _ hc5', List.getElem?_eq_getElem hc5', Option.getD_some]
  have hqh_v : qh.toNat < occ_bkt := by
    simpa [qh, List.getElem?_eq_getElem hc4'] using hqh_lt
  have hidx : (BitVec.ofNat 64 q_off + BitVec.setWidth 64
      (scr[(ctrl_off + 4).toNat]'hc4)).toNat = q_off + qh.toNat := by
    rw [hqhe]; bv_omega
  have hq_arr : (BitVec.ofNat 64 q_off + BitVec.setWidth 64
      (scr[(ctrl_off + 4).toNat]'hc4)).toNat < scr.length := by rw [hidx, hscrl]; omega
  have hql0 := hqok.2 0 hql_pos
  rw [Nat.add_zero, Nat.mod_eq_of_lt hqh_v] at hql0
  have hq_arr' : q_off + qh.toNat < scr.length := by rw [← hidx]; exact hq_arr
  have hb_v : (scr[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
      (scr[(ctrl_off + 4).toNat]'hc4)).toNat]'hq_arr).toNat < occ_bkt := by
    rw [wl_getElem_congr hidx hq_arr hq_arr']
    simpa [List.getElem?_eq_getElem hq_arr'] using hql0
  have hbe : scr[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
      (scr[(ctrl_off + 4).toNat]'hc4)).toNat]'hq_arr = b := by
    dsimp only [b]; rw [wl_getElem_congr hidx hq_arr hq_arr', List.getElem?_eq_getElem hq_arr',
      Option.getD_some]
  have hinqb_n : (BitVec.ofNat 64 inq_off + BitVec.setWidth 64 b).toNat = inq_off + b.toNat := by
    rw [hbe] at hb_v; bv_omega
  have hbktb_n : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64 b).toNat = bkt_off + b.toNat := by
    rw [hbe] at hb_v; bv_omega
  refine ⟨hc4, hq_arr, hb_v, ?_, fun h3 => ?_⟩
  · rw [hbe, hqhe, hqle, hc4_n', hc5_n', hinqb_n, hbktb_n]; rfl
  · have hb_lt : b.toNat < occ_bkt := hbe ▸ hb_v
    have hb_arr : bkt_off + b.toNat < scr.length := by rw [hscrl]; omega
    have hidx2 : (BitVec.ofNat 64 bkt_off + BitVec.setWidth 64
        (scr[(BitVec.ofNat 64 q_off + BitVec.setWidth 64
          (scr[(ctrl_off + 4).toNat]'hc4)).toNat]'hq_arr)).toNat =
        bkt_off + b.toNat := by rw [hbe, hbktb_n]
    rw [wl_getElem_congr hidx2 h3 (by simp [hscrl]; omega)]
    rw [List.getElem_set_ne (by rw [hbe, hinqb_n]; omega),
      List.getElem_set_ne (by rw [hc5_n']; omega), List.getElem_set_ne (by rw [hc4_n']; omega),
      List.getElem?_eq_getElem hb_arr, Option.getD_some]

public theorem wl_nd_read {scr : List (BitVec 32)} {k : BitVec 64} {n : Nat} (d : BitVec 32)
    (hk : k.toNat = n) (hlt : n < scr.length) :
    scr[k.toNat]'(hk ▸ hlt) = scr[n]?.getD d := by
  rw [wl_getElem_congr hk (hk ▸ hlt) hlt, List.getElem?_eq_getElem hlt, Option.getD_some]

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
            hst.arena_refs hst.repr_inv hr huns hmout)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨rfl, Or.inr rfl, fun _ => cg_unsat_of_inconsistent hst.core.witness hc⟩
        · ftactic =>
            exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
