/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation Helpers (`Proofs.Congruence.EvalGateHelpers`)

FrameCalc V2 `EvHeap` / `EvCoreOk` / `EvHashGateOk` invariants, state-preservation lemmas, and
shared sub-block WP proofs (`ev_unit_wp`, `ev_equiv_enq2b_wp`, `ev_equiv_enq2_wp`, `ev_trail_wp`,
`ev_trail_wp_any`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Heap & Core State Invariants -/

public abbrev EvHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R

public theorem ev_carve_heap {sub : List ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ congEvalGateArrs) (hnd : sub.Nodup) (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  dsimp only [EvHeap] at hm
  rw [ArrSet.carve sub hsub congEvalGateArrs_nodup hnd] at hm
  framecalc

public theorem ev_overlay_heap {sub : List ArrayFieldTag} {h h' : FullHdr} {hp : BitVec 64}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ congEvalGateArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ sub)) vs ⋆ R)) m) :
    EvHeap h' hp (cgOverlay sub vs' vs) R m := by
  dsimp only [EvHeap]
  rw [cgOverlay_arrSet hsub congEvalGateArrs_nodup hnd,
    ← ArrSet.congr_hdr (as := congEvalGateArrs.filter (· ∉ sub)) (vs := vs) hcfg]
  framecalc

public theorem ev_carve_single_heap {a : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs) (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ arrAtom h a vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m := by
  dsimp only [EvHeap] at hm
  rw [ArrSet.extract_filter ha congEvalGateArrs_nodup] at hm
  framecalc

public theorem ev_pack_single_heap {a : ArrayFieldTag} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs)
    (hm : (Eq (h.At hp) ⋆ arrAtom h a vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m) :
    EvHeap h hp vs R m := by
  dsimp only [EvHeap]
  rw [ArrSet.extract_filter ha congEvalGateArrs_nodup]
  framecalc

public theorem ev_set_single_heap {a : ArrayFieldTag} {h h' : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {v : List (Val a.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : a ∈ congEvalGateArrs) (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ arrAtom h' a (vs.set a v) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs ⋆ R)) m) :
    EvHeap h' hp (vs.set a v) R m := by
  dsimp only [EvHeap]
  have hrem : ArrSet h (congEvalGateArrs.filter (· ≠ a)) vs =
      ArrSet h' (congEvalGateArrs.filter (· ≠ a)) (vs.set a v) :=
    (ArrSet.congr_hdr hcfg).trans (ArrSet.congr_vals fun b hb => by
      have hne : b ≠ a := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hb).2
      exact (ArrVals.get_set_ne vs hne v).symm)
  rw [ArrSet.extract_filter ha congEvalGateArrs_nodup, ← hrem]
  framecalc

@[expose] public def EvCoreOk (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  (∀ idx < g_len, (idx < g_n ∨ g_n + 4 ≤ idx) → vs.scratch_buf[idx]? = scr0[idx]?) ∧
  CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongGateInSeq vs.scratch_buf g_len g_n 0 ∧
  congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) =
    congGateStride (scr0[g_n + 1]?.getD 0#32) ∧
  ((scr0[g_n + 1]?.getD 0#32 >>> 28) ≠ 2#32 →
    ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?) ∧
  CongHtInv maxA F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf g_len ht_off ht_sz ∧
  CongQueueCtx h vs.scratch_buf g_len ctrl_off ht_off ht_sz ∧
  (∀ idx < h0.scratch_cap.toNat, idx < ht_off → (idx < g_n ∨ g_n + 4 ≤ idx) →
    (ctrl_off = h0.scratch_cap.toNat → vs.scratch_buf[idx]? = scr_in[idx]?) ∧
    (∀ o b i q, CongCtrlLayout h0 scr_in g_len ctrl_off o b i q ht_off ht_sz →
      idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) → ¬ (i ≤ idx ∧ idx < i + o) →
      vs.scratch_buf[idx]? = scr_in[idx]?))

@[expose] public def EvHashGateOk (maxA : Nat) (F_cur : List (List Nat)) (cv : Nat)
    (gtype htag harity lhs : BitVec 32) (tmp : List (BitVec 32)) : Prop :=
  lhs.toNat < 2 * cv ∧ harity.toNat ≤ cv ∧ harity.toNat ≤ maxA ∧ 2 ≤ harity.toNat ∧
  (∀ k < harity.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv) ∧
  (htag = gtype ∨ htag = 0#32 ∨ htag = 1#32) ∧
  (htag = 0#32 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    evalLitVal α lhs.toNat =
      (List.range harity.toNat).all fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) ∧
  (htag = 1#32 → harity.toNat ≤ 4 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    evalLitVal α lhs.toNat = xorEvalList α ((tmp.take harity.toNat).map BitVec.toNat)) ∧
  (htag = 2#32 → harity = 3#32 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    evalLitVal α lhs.toNat =
      if evalLitVal α (tmp[0]?.getD 0#32).toNat
      then evalLitVal α (tmp[1]?.getD 0#32).toNat
      else evalLitVal α (tmp[2]?.getD 0#32).toNat) ∧
  (htag = 0#32 ∨ htag = 1#32 ∨ htag = 2#32)

public theorem evCongHtInv_frame_g {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len ht_off ht_sz : Nat} {scr scr' scr_ht scr_ht' : List (BitVec 32)}
    (hht : CongHtInv maxA F_cur cv scr scr_ht g_len ht_off ht_sz)
    (hpref : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (hslots : ∀ k < ht_sz, scr_ht'[ht_off + k]? = scr_ht[ht_off + k]?) :
    CongHtInv maxA F_cur cv scr' scr_ht' g_len ht_off ht_sz := fun k hk => by
  rw [hslots k hk]
  rcases hht k hk with he | ⟨hg_e, hin_e⟩
  · exact Or.inl he
  · exact Or.inr ⟨congGateAt_frame hpref hg_e, congGateInSeq_frame hpref hin_e⟩

private theorem ev_congCtrlLayout_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off o b i q ht_off ht_sz : Nat} (hcfg : h.CfgEq h')
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b i q ht_off ht_sz) :
    CongCtrlLayout h' scr g_len ctrl_off o b i q ht_off ht_sz := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22⟩
  exact ⟨hsc ▸ h1, hsc ▸ h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, hsc ▸ h19, h20, h21, h22⟩

public theorem evCoreOk_of_coreState {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs')
    (hlm' : vs'.lit_mark = vs.lit_mark) (hsb' : vs'.scratch_buf = vs.scratch_buf) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hne2, hht, hq, hkeep⟩
  have hcfg : h.CfgEq h' := hst.hdr.cfg.symm.trans hst'.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hcv : h'.cur_vars = h.cur_vars := hst'.hdr.cur_vars.trans hst.hdr.cur_vars.symm
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  refine ⟨hst', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmv, hlm']; exact hmk
  · intro idx hi hdis; rw [hsb']; exact hpref idx hi hdis
  · rw [hcv, hsb']; exact hseq
  · rw [hsb']; exact hin
  · rw [hsb']; exact hstr
  · intro hne idx hi; rw [hsb']; exact hne2 hne idx hi
  · rw [hcv, hsb']; exact hht
  · rw [hsb']
    rcases hq with hc | ⟨o, b, i, q, hlay⟩
    · exact Or.inl (by rw [hsc]; exact hc)
    · exact Or.inr ⟨o, b, i, q, ev_congCtrlLayout_hdr hcfg hlay⟩
  · intro idx hi1 hi2 hdis; rw [hsb']; exact hkeep idx hi1 hi2 hdis

public theorem evCoreOk_repr {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in repr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen : repr'.length = 2 * h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .repr repr') := by
  have hst := hok.1
  let vs' := vs.set .repr repr'
  have hun : ∀ a, a ≠ .repr → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha repr'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hr : a = .repr
    · subst hr; exact hlen
    · rw [hun a hr]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr, hrefs', hrepr⟩ rfl rfl

public theorem evCoreOk_tmp {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in tmp' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen : tmp'.length = h.max_vars.toNat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .tmp_lits tmp') := by
  have hst := hok.1
  let vs' := vs.set .tmp_lits tmp'
  have hun : ∀ a, a ≠ .tmp_lits → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha tmp'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases ht : a = .tmp_lits
    · subst ht; exact hlen
    · rw [hun a ht]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr, hrefs', hrepr'⟩ rfl rfl

public theorem evCoreOk_inc {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (huns : (cnfOfClauses F_cur).Unsat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 (h.set_inconsistent 1#64) vs0 vs := by
  have hst := hok.1
  let h' := h.set_inconsistent 1#64
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl (fun _ => huns) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact evCoreOk_of_coreState hok
    ⟨hst.arr_lens, hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv⟩ rfl rfl

public theorem evCoreOk_and_match {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in repr' : List (BitVec 32)}
    {lm' : List (BitVec 8)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat) (hlm : lm'.length = 2 * h.max_vars.toNat)
    (hmk : CongLitMarksClear h.max_vars.toNat lm')
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h vs0 ((vs.set .repr repr').set .lit_mark lm') := by
  rcases hok with ⟨hst, _, hpref, hseq, hin, hstr, hne2, hht, hq, hkeep⟩
  let vs' := (vs.set .repr repr').set .lit_mark lm'
  have hun : ∀ a, a ≠ .repr → a ≠ .lit_mark → vs' a = vs a := fun a hr hl => by
    dsimp only [vs']; rw [ArrVals.get_set_ne _ hl lm', ArrVals.get_set_ne _ hr repr']
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hre : a = .repr
    · subst hre; exact hr
    · by_cases hle : a = .lit_mark
      · subst hle; exact hlm
      · rw [hun a hre hle]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide) (by decide)) (hun .level (by decide) (by decide))
    (hun .reason (by decide) (by decide)) (hun .trail (by decide) (by decide))
    (hun .trail_pos (by decide) (by decide)) (hun .frame_trail (by decide) (by decide))
    (hun .arena (by decide) (by decide)) (hun .watch_vec (by decide) (by decide))
    (hun .watch_stk (by decide) (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide) (by decide)]; exact hst.arena_refs
  have hsb : vs'.scratch_buf = vs.scratch_buf := hun .scratch_buf (by decide) (by decide)
  exact ⟨⟨hlen', hcore', hst.hdr, hrefs', hrepr⟩, hmk,
    fun idx hi hd => by rw [hsb]; exact hpref idx hi hd,
    by rw [hsb]; exact hseq, by rw [hsb]; exact hin, by rw [hsb]; exact hstr,
    fun hne idx hi => by rw [hsb]; exact hne2 hne idx hi,
    by rw [hsb]; exact hht, by rw [hsb]; exact hq,
    fun idx h1 h2 hd => by rw [hsb]; exact hkeep idx h1 h2 hd⟩

public theorem evCoreOk_xor_match {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in repr' mclr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat) (hmc : mclr'.length = h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h vs0 ((vs.set .repr repr').set .min_clr mclr') := by
  have hst := hok.1
  let vs' := (vs.set .repr repr').set .min_clr mclr'
  have hun : ∀ a, a ≠ .repr → a ≠ .min_clr → vs' a = vs a := fun a hr hm => by
    dsimp only [vs']; rw [ArrVals.get_set_ne _ hm mclr', ArrVals.get_set_ne _ hr repr']
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hre : a = .repr
    · subst hre; exact hr
    · by_cases hme : a = .min_clr
      · subst hme; exact hmc
      · rw [hun a hre hme]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide) (by decide)) (hun .level (by decide) (by decide))
    (hun .reason (by decide) (by decide)) (hun .trail (by decide) (by decide))
    (hun .trail_pos (by decide) (by decide)) (hun .frame_trail (by decide) (by decide))
    (hun .arena (by decide) (by decide)) (hun .watch_vec (by decide) (by decide))
    (hun .watch_stk (by decide) (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide) (by decide)]; exact hst.arena_refs
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr, hrefs', hrepr⟩
    (hun .lit_mark (by decide) (by decide)) (hun .scratch_buf (by decide) (by decide))

public theorem evCoreOk_equivFold {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs_ef : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_ef : ArrLensOk h' congEquivFoldArrs vs_ef)
    (hcore' : CongDenseCore F0 F_cur h' vs_ef)
    (hrefs_ef : arenaClauseRefs vs_ef.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_ef.repr) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h' vs0 (cgOverlay congEquivFoldArrs vs_ef vs) := by
  let vs_m := cgOverlay congEquivFoldArrs vs_ef vs
  have heq : ∀ a ∈ congEquivFoldArrs, vs_m a = vs_ef a := fun _ ha => cgOverlay_mem ha
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq .values (by decide)) (heq .level (by decide)) (heq .reason (by decide))
    (heq .trail (by decide)) (heq .trail_pos (by decide)) (heq .frame_trail (by decide))
    (heq .arena (by decide)) (heq .watch_vec (by decide)) (heq .watch_stk (by decide))
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_ef hok.1.arr_lens
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs_m.arena = vs_ef.arena from heq .arena (by decide), hrefs_ef]
    exact hok.1.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [show vs_m.repr = vs_ef.repr from heq .repr (by decide)]; exact hrepr'
  exact evCoreOk_of_coreState hok
    ⟨hlen_m, hcore_m, hok.1.hdr.trans hhdr, hrefs_m, hrepr_m⟩
    (cgOverlay_not_mem (a := .lit_mark) (by decide))
    (cgOverlay_not_mem (a := .scratch_buf) (by decide))

public theorem evCoreOk_enq {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (hg_ht : g_len ≤ ht_off)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen : scr'.length = h.scratch_cap.toNat)
    (hq' : CongQueueCtx h scr' g_len ctrl_off ht_off ht_sz)
    (hcap : ctrl_off = h.scratch_cap.toNat → scr' = vs.scratch_buf)
    (hlay_eq : ∀ o b i q,
      CongCtrlLayout h vs.scratch_buf g_len ctrl_off o b i q ht_off ht_sz →
      scr'[ctrl_off]? = some (BitVec.ofNat 32 o) ∧
      scr'[ctrl_off + 1]? = some (BitVec.ofNat 32 b) ∧
      scr'[ctrl_off + 2]? = some (BitVec.ofNat 32 i) ∧
      scr'[ctrl_off + 3]? = some (BitVec.ofNat 32 q) ∧
      scr'[ctrl_off + 4]? = vs.scratch_buf[ctrl_off + 4]? ∧
      scr'[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off) ∧
      scr'[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
      (∀ idx, idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) →
        ¬ (i ≤ idx ∧ idx < i + o) → scr'[idx]? = vs.scratch_buf[idx]?)) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf scr') := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hne2, hht, hq_old, hkeep_old⟩
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd : g_n + 4 ≤ g_len := by
    have h2 := (congGateAt_min_step hgat_n).1
    have hbd := (congGateAt_min_step hgat_n).2; omega
  have hsc0 : h.scratch_cap = h0.scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hst.hdr.cfg
  have hkeep : ∀ idx, idx < ht_off →
      (ctrl_off = h0.scratch_cap.toNat → scr'[idx]? = vs.scratch_buf[idx]?) ∧
      (∀ o b i q, CongCtrlLayout h0 scr_in g_len ctrl_off o b i q ht_off ht_sz →
        idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) → ¬ (i ≤ idx ∧ idx < i + o) →
        scr'[idx]? = vs.scratch_buf[idx]?) := by
    intro idx hht_i; constructor
    · intro hc; rw [hcap (hsc0 ▸ hc)]
    · intro o b i q hlin hn5 hnq hni
      rcases hq_old with hc | ⟨o', b', i', q', hlo⟩
      · rw [hsc0] at hc; have := hlin.2.1; omega
      · have hctrl : ∀ j < 4, vs.scratch_buf[ctrl_off + j]? = scr_in[ctrl_off + j]? :=
          fun j hj => (hkeep_old (ctrl_off + j) (by have := hlin.2.1; omega)
            (by rcases hlin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, _⟩
                omega)
            (by rcases hlin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩
                exact Or.inr (by omega))).2 o b i q hlin (by omega)
            (by have := hlin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
            (by rcases hlin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩; omega)
        have hkeep_eq : ∀ a1 a2 : Nat, a1 < 2 ^ 32 → a2 < 2 ^ 32 →
            BitVec.ofNat 32 a1 = BitVec.ofNat 32 a2 → a1 = a2 := fun _ _ h1 h2 he => by
          have := congrArg BitVec.toNat he; bv_omega
        have hlo' := hlo
        rcases hlin with ⟨_, _, _, _, l0, _, l2, l3, _, _, _, ho_lt, _, _, l_1, l_2, l_3, l_4, _⟩
        rcases hlo with ⟨_, _, _, _, o0, _, o2, o3, _, _, _, ho'_lt, _, _, o_1, o_2, o_3, o_4, _⟩
        have hsc_bd := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hsc_bd
        unfold congOccBktMax at ho_lt ho'_lt
        have ho_eq : o' = o := by
          have h0_eq := hctrl 0 (by omega); rw [Nat.add_zero] at h0_eq
          have heq := (congrArg (Option.getD · 0#32) h0_eq).trans l0
          exact hkeep_eq _ _ (by omega) (by omega) (o0.symm.trans (by simpa using heq))
        have hq_eq : q' = q := by
          have heq := (congrArg (Option.getD · 0#32) (hctrl 3 (by omega))).trans l3
          exact hkeep_eq _ _ (by omega) (by omega) (o3.symm.trans heq)
        have hi_eq : i' = i := by
          have heq := (congrArg (Option.getD · 0#32) (hctrl 2 (by omega))).trans l2
          exact hkeep_eq _ _ (by omega) (by omega) (o2.symm.trans heq)
        subst ho_eq hq_eq hi_eq
        exact (hlay_eq o' b' i' q' hlo').2.2.2.2.2.2.2 idx hn5 hnq hni
  have hpre : ∀ idx < g_len, scr'[idx]? = vs.scratch_buf[idx]? := fun idx hidx => by
    rcases hq_old with hc | ⟨o, b, i, q, hlo⟩
    · exact (hkeep idx (by omega)).1 (hsc0 ▸ hc)
    · have hlo' := hlo
      rcases hlo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩
      exact (hlay_eq o b i q hlo').2.2.2.2.2.2.2 idx (by omega) (by omega) (by omega)
  have hslots : ∀ k < ht_sz, scr'[ht_off + k]? = vs.scratch_buf[ht_off + k]? := fun k hk => by
    rcases hq_old with hc | ⟨o, b, i, q, hlo⟩
    · rw [hcap hc]
    · have hlo' := hlo
      rcases hlo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, _⟩
      exact (hlay_eq o b i q hlo').2.2.2.2.2.2.2 (ht_off + k) (by omega) (by omega) (by omega)
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs; exact hlen
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  have hmk' : CongLitMarksClear h.max_vars.toNat vs'.lit_mark := by
    rw [show vs'.lit_mark = vs.lit_mark from hun .lit_mark (by decide)]; exact hmk
  have hsb_vs' : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  refine ⟨⟨hlen', hcore', hst.hdr, hrefs', hrepr'⟩, hmk',
    (fun idx hidx hdis => by rw [hsb_vs', hpre idx hidx]; exact hpref idx hidx hdis),
    congGateSeqOk_frame_slice (fun idx _ hidx => by rw [hsb_vs']; exact hpre idx hidx)
      hseq,
    congGateInSeq_frame (fun idx hi => by rw [hsb_vs']; exact hpre idx hi) hin,
    (by rw [hsb_vs', hpre (g_n + 1) (by omega)]; exact hstr),
    (fun hne idx hidx => by rw [hsb_vs', hpre idx hidx]; exact hne2 hne idx hidx),
    evCongHtInv_frame_g hht hpre hslots, hq',
    fun idx hcap_i hht_i hdis => ⟨fun hc => ?_, fun o b i q hl hn5 hnq hni => ?_⟩⟩
  · rw [hsb_vs', (hkeep idx hht_i).1 hc]; exact (hkeep_old idx hcap_i hht_i hdis).1 hc
  · rw [hsb_vs', (hkeep idx hht_i).2 o b i q hl hn5 hnq hni]
    exact (hkeep_old idx hcap_i hht_i hdis).2 o b i q hl hn5 hnq hni

public theorem evCoreOk_set_ht {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat} {gv : BitVec 32}
    (hg_ht : g_len ≤ ht_off) (hslot : slot < ht_sz)
    (hht_cap : ht_off + ht_sz ≤ h.scratch_cap.toNat)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hgat : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len gv.toNat)
    (hin_gv : CongGateInSeq vs.scratch_buf g_len gv.toNat 0) (rsz' : BitVec 64) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 (h.set_res_sz rsz') vs0
      (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) gv)) := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hne2, hht, hq_old, hkeep⟩
  have hlen := hst.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hne : ∀ idx, idx < ht_off →
      (vs.scratch_buf.set (ht_off + slot) gv)[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => List.getElem?_set_ne (by omega)
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd : g_n + 2 ≤ g_len := by
    have h2 := (congGateAt_min_step hgat_n).1
    have hbd := (congGateAt_min_step hgat_n).2; omega
  let h' := h.set_res_sz rsz'
  let scr' := vs.scratch_buf.set (ht_off + slot) gv
  let vs' := vs.set .scratch_buf scr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hq' : CongQueueCtx h' scr' g_len ctrl_off ht_off ht_sz := by
    rcases hq_old with hc | ⟨o, b, i, q, hlo⟩
    · exact Or.inl hc
    · right; refine ⟨o, b, i, q, ?_⟩
      have hlay_l := hlo
      rcases hlo with ⟨_, _, _, _, _, _, _, _, _, _, h5, _, _, _, h1, h2, h3, h4, _, _, hql, hqok⟩
      exact congCtrlLayout_same_tail hlay_l (by simp [scr', hlen])
        (by rw [hne (ctrl_off + 5) (by omega)]; exact hql)
        (fun j hj _ => hne (ctrl_off + j) (by omega))
        (fun k hk => by
          rw [hne (ctrl_off + 5) (by omega)] at hk
          have hmd := Nat.mod_lt ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) h5
          rw [hne (ctrl_off + 4) (by omega),
            hne (q + ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) % o) (by omega)]
          exact hqok k hk)
  have hpre : ∀ idx < g_len, scr'[idx]? = vs.scratch_buf[idx]? := fun idx hi => hne idx (by omega)
  have hht1 := congHtInv_set_gate hht hslot (by rw [hlen]; omega) hgat hin_gv
  have hht2 : CongHtInv maxA F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz :=
    evCongHtInv_frame_g hht1 hpre (fun _ _ => rfl)
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen' : ArrLensOk h' congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs
      rw [show (vs.set .scratch_buf scr').get .scratch_buf = scr' from
        ArrVals.get_set_self vs .scratch_buf scr']
      exact show scr'.length = h.scratch_cap.toNat by simp [scr', hlen]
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
  have hsc0 : h.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hst.hdr.cfg
  have hsb_vs' : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  refine ⟨⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr'⟩, hmk',
    (fun idx hi hdis => by rw [hsb_vs', hne idx (by omega)]; exact hpref idx hi hdis),
    congGateSeqOk_frame_slice (fun idx _ hi => by rw [hsb_vs']; exact hpre idx hi) hseq,
    congGateInSeq_frame (fun idx hi => by rw [hsb_vs']; exact hpre idx hi) hin,
    (by rw [hsb_vs', hne (g_n + 1) (by omega)]; exact hstr),
    (fun hne_t idx hi => by rw [hsb_vs', hne idx (by omega)]; exact hne2 hne_t idx hi),
    hht2, hq', fun idx hi1 hi2 hdis => by
      rw [hsb_vs', hne idx hi2]; exact hkeep idx hi1 hi2 hdis⟩

public theorem evCoreOk_rewrite_g {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (hg_ht : g_len ≤ ht_off)
    (ht2 : scr0[g_n + 1]?.getD 0#32 >>> 28 = 2#32)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hfr : ∀ idx, (idx < g_n ∨ g_n + 4 ≤ idx) → scr'[idx]? = vs.scratch_buf[idx]?)
    (hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32))
    (hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf scr') := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, _, hht, hq_old, hkeep⟩
  have hlen := hst.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd : g_n + 4 ≤ g_len := by
    have hbd := (congGateAt_min_step hgat_n).2
    have h2 : 2 ≤ congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) :=
      (congGateAt_min_step hgat_n).1
    have h4 : g_n + 4 ≤ g_n + 2 + congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) := by
      have hm := (congGateAt_min_step hgat').1
      have hst2 : 2 ≤ congGateStride (scr'[g_n + 1]?.getD 0#32) := hm
      omega
    omega
  have hseq' := congGateSeqOk_replace_gate hseq hin (fun idx _ hdis => hfr idx hdis) hstr' hgat'
  have hin' := congGateInSeq_replace_gate hseq hin (fun idx _ hdis => hfr idx hdis) hstr' hin
  have hht1 := congHtInv_replace_gate hht hseq hin (fun idx _ hdis => hfr idx hdis) hstr' hseq'
  have hht' : CongHtInv maxA F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz := fun k hk => by
    rw [hfr (ht_off + k) (Or.inr (by omega))]
    exact hht1 k hk
  have hq' : CongQueueCtx h scr' g_len ctrl_off ht_off ht_sz := by
    rcases hq_old with hc | ⟨o, b, i, q, hlo⟩
    · exact Or.inl hc
    · right; refine ⟨o, b, i, q, ?_⟩
      have hlay_l := hlo
      rcases hlo with ⟨_, _, _, _, _, _, _, _, _, _, h5, _, _, _, h1, h2, h3, h4, _, _, hql, hqok⟩
      exact congCtrlLayout_same_tail hlay_l (hlen'.trans hlen.symm)
        (by rw [hfr (ctrl_off + 5) (Or.inr (by omega))]; exact hql)
        (fun j hj _ => hfr (ctrl_off + j) (Or.inr (by omega)))
        (fun k hk => by
          rw [hfr (ctrl_off + 5) (by omega)] at hk
          have hmd := Nat.mod_lt ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) h5
          rw [hfr (ctrl_off + 4) (Or.inr (by omega)),
            hfr (q + ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) % o) (Or.inr (by omega))]
          exact hqok k hk)
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen_all : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs; exact hlen'
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  have hmk' : CongLitMarksClear h.max_vars.toNat vs'.lit_mark := by
    rw [show vs'.lit_mark = vs.lit_mark from hun .lit_mark (by decide)]; exact hmk
  have hsb_vs' : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  refine ⟨⟨hlen_all, hcore', hst.hdr, hrefs', hrepr'⟩, hmk',
    (fun idx hi hdis => by rw [hsb_vs', hfr idx hdis]; exact hpref idx hi hdis),
    hseq', hin', hstr'.trans hstr, (fun hne => absurd ht2 hne), hht', hq',
    fun idx hi1 hi2 hdis => by rw [hsb_vs', hfr idx hdis]; exact hkeep idx hi1 hi2 hdis⟩

private theorem ev_clauseTrailOk_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (htr : ClauseTrailOk F0 F_cur h vs)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htl : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) :
    ClauseTrailOk F0 F_cur h vs' :=
  { ext_sound := htr.ext_sound, inconsistent_sound := htr.inconsistent_sound,
    cur_level_le := htr.cur_level_le,
    trail_lits_lt := by simpa only [htl] using htr.trail_lits_lt,
    trail_vars_nodup := by simpa only [htl] using htr.trail_vars_nodup,
    vals_domain := by simpa only [hva] using htr.vals_domain,
    vals_true_iff := by simpa only [hva, htl] using htr.vals_true_iff,
    vals_false_iff := by simpa only [hva, htl] using htr.vals_false_iff,
    lvl_le := by simpa only [hlv, htl] using htr.lvl_le,
    dec_earliest := by simpa only [hlv, htl, hrs] using htr.dec_earliest,
    levels_inhabited := by simpa only [hlv, htl] using htr.levels_inhabited,
    level0_sound := by simpa only [hlv, htl] using htr.level0_sound,
    trail_pos_inv := by simpa only [htp, htl] using htr.trail_pos_inv,
    level0_rsn_none := by simpa only [hrs, hlv, htl] using htr.level0_rsn_none,
    frame_trail_lt := by simpa only [hft] using htr.frame_trail_lt,
    frame_trail_mono := by simpa only [hft] using htr.frame_trail_mono,
    frame_trail_before_lt := by simpa only [hft, hlv, htl] using htr.frame_trail_before_lt }

public theorem evCoreOk_add_bin {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs vs_ab : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' : BitVec 64}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hpost : AddBinPost F0 F_cur h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc') vs vs_ab r) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc') vs0
      (cgOverlay addBinArrs vs_ab vs) := by
  have hst := hok.1
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc'
  let vs' := cgOverlay addBinArrs vs_ab vs
  have hcfg : h.CfgEq h' := rfl
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heq_ab : ∀ a ∈ addBinArrs, vs' a = vs_ab a := fun _ ha => cgOverlay_mem ha
  have hne_ab : ∀ a, a ∉ addBinArrs → vs' a = vs a := fun _ ha => cgOverlay_not_mem ha
  have har' : vs'.arena = vs.arena := hne_ab .arena (by decide)
  have hft' : vs'.frame_trail = vs_ab.frame_trail :=
    (hne_ab .frame_trail (by decide)).trans (hpost.unowned_eq .frame_trail (by decide)).symm
  have hrp' : vs'.repr = vs.repr := hne_ab .repr (by decide)
  have hwv' : vs'.watch_vec = vs_ab.watch_vec := heq_ab .watch_vec (by decide)
  have hws' : vs'.watch_stk = vs_ab.watch_stk := heq_ab .watch_stk (by decide)
  have hwl' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk := by
    rcases hpost.ok with ⟨_, _, _, _, _, _, _, _, _, hwl⟩
    rw [hwv', hws']; exact hwl
  have hmw' := cg_modeWatchesInv_of_watchBinExtend (h := h) (h' := h')
    (vs := vs) (vs' := vs') rfl rfl rfl har' hst.core.witness.watches hwl'
    (by
      intro l hl
      have hwe := hpost.watch_ext l hl
      simpa only [hwv', hws'] using hwe)
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := hpost.ok.max_vars_lt
      arena_cap_lt := hst.core.bounds.arena_cap_lt
      wcap_lt := hpost.ok.wcap_lt
      cur_vars_le := hpost.ok.cur_vars_le
      arena_len_le := hst.core.bounds.arena_len_le
      wlen_le := hpost.ok.wlen_le
      trail_end_le := hpost.ok.trail_end_le
      propagated_le := hpost.ok.propagated_le }
  have htr' := ev_clauseTrailOk_congr hpost.ok.trail_ok
    (heq_ab .values (by decide)) (heq_ab .level (by decide)) (heq_ab .reason (by decide))
    (heq_ab .trail (by decide)) (heq_ab .trail_pos (by decide)) hft'
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    { bounds := hdb'
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hcfg
      witness := coreWitnessInv_of_clauseTrailOk_lvl0 htr' hpost.ok.cur_level_zero
        (by rw [har']; exact hst.core.witness.arena) hmw'
        (by rw [har']; exact hst.core.witness.srch_ok)
      nodup := by rw [har']; exact hst.core.nodup
      cur_level_zero := hpost.ok.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hlen' := cgOverlay_arrLensOk hcfg hpost.ok.arr_lens hst.arr_lens
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp']; exact hst.repr_inv
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr'⟩
    (hne_ab .lit_mark (by decide)) (hne_ab .scratch_buf (by decide))

public theorem evCoreOk_oom_antsz {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 ((h.set_oom 0#64).set_ant_sz 1#64) vs0 vs := by
  have hst := hok.1
  let h' := (h.set_oom 0#64).set_ant_sz 1#64
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact evCoreOk_of_coreState hok
    ⟨hst.arr_lens, hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv⟩ rfl rfl

public theorem evCoreOk_dense_prop {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs_dp : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hd : DensePropFrame h h' vs vs_dp)
    (hdb' : DenseHdrBounds h')
    (hlen_dp : ArrLensOk h' densePropArrs vs_dp)
    (hlw' : Level0WitnessInv F0 F_cur h' vs_dp)
    (hnodup' : ArenaVarsNodup h'.arena_len.toNat vs_dp.arena)
    (hte_le : h.trail_end.toNat ≤ h'.trail_end.toNat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in
      h0 h' vs0 (cgOverlay densePropArrs vs_dp vs) := by
  have hst' := cg_coreState_of_denseProp hok.1 hd hdb' hlen_dp hlw' hnodup' hte_le
  exact evCoreOk_of_coreState hok hst'
    (cgOverlay_not_mem (a := .lit_mark) (by decide))
    (cgOverlay_not_mem (a := .scratch_buf) (by decide))

public theorem ev_carve_enq {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h congEnqVarArrs vs ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congEnqVarArrs)) vs ⋆ R)) m :=
  ev_carve_heap congEnqVarArrs_sub_evalGate congEnqVarArrs_nodup hm

public theorem ev_pack_enq {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congEnqVarArrs (vs.set .scratch_buf scr') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congEnqVarArrs)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  rw [show congEvalGateArrs.filter (· ∉ congEnqVarArrs) =
    congEvalGateArrs.filter (· ≠ .scratch_buf) from rfl] at hm
  simp only [congEnqVarArrs, ArrSet.cons, ArrSet.nil, sep_emp] at hm
  exact ev_set_single_heap (a := .scratch_buf) (by decide) rfl hm

/-! ## 2. Shared Sub-Block WP Lemmas (`ev_unit_wp`, `ev_equiv_enq2_wp`, `ev_trail_wp`) -/

public theorem ev_unit_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {lit next_ep : BitVec 32} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evUnitExpr hp lit next_ep chgVal k) m := by
  unfold evUnitExpr
  have hm_sub := ev_carve_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hm
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hUnit
      refine ⟨F0, F_cur, h, vs, _,
        arrLensOk_mono congUnitFoldArrs_sub_evalGate hok.1.arr_lens, hok.1.core, hok.1.repr_inv,
        Or.inr ⟨hok.1.hdr.cur_vars ▸ hlit, hent⟩, hm_sub, ?_⟩
      intro r h' vs_uf m' hcfg hlen_uf hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
        hrepr' _ hr2 hm'
      have hhdr : UnitHdrFrame h h' :=
        ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
      have hst' := cg_coreState_of_unitFold hok.1 hhdr hlen_uf hdc' hrefs' hrepr'
      have hok' := evCoreOk_of_coreState hok hst'
        (cgOverlay_not_mem (a := .lit_mark) (by decide))
        (cgOverlay_not_mem (a := .scratch_buf) (by decide))
      have hm_pack := ev_overlay_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup
        hcfg hm'
      have htmp_eq : (cgOverlay congUnitFoldArrs vs_uf vs).tmp_lits = vs.tmp_lits :=
        cgOverlay_not_mem (a := .tmp_lits) (by decide)
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ2 h' _ m' hok' (hr2 hc).2 hm_pack
        · ftactic =>
            refine wp_join_group (ts := [.bool])
              (fun (p, ()) m'' => (p = true ∨ p = chgVal.val) ∧ m'' = m')
              (fun _ ⟨p, _⟩ m'' ⟨hp', hm''⟩ => by
                subst m''; exact hk p h' _ m' hp' htmp_eq hok' hm_pack)
              (fun J hJ => by
                sym =>
                  fsteps
                  · ftactic => exact ⟨Or.inl rfl, rfl⟩
                  · ftactic => exact ⟨Or.inr rfl, rfl⟩)

public theorem ev_equiv_enq2b_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {a b b_enq next_ep : BitVec 32} {ctrl64 : BitVec 64} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (ha : a.toNat < 2 * h0.cur_vars.toNat) (hb : b.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evEquivEnq2bExpr hp ctrl64 a b b_enq next_ep chgVal k) m := by
  subst hctrl; unfold evEquivEnq2bExpr
  have hm_sub := ev_carve_heap congEquivFoldArrs_sub_evalGate congEquivFoldArrs_nodup hm
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hEquiv
      refine ⟨F0, F_cur, h, vs, _,
        arrLensOk_mono congEquivFoldArrs_sub_evalGate hok.1.arr_lens, hok.1.core, hok.1.repr_inv,
        hok.1.hdr.cur_vars ▸ ha, hok.1.hdr.cur_vars ▸ hb, heqv, hm_sub, ?_⟩
      intro r h' vs_ef m' hcfg hlen_ef hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
        hrepr' _ hr2 hm'
      have hhdr : UnitHdrFrame h h' :=
        ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
      have hok' := evCoreOk_equivFold hok hhdr hlen_ef hdc' hrefs' hrepr'
      let vs' := cgOverlay congEquivFoldArrs vs_ef vs
      have hm_pack := ev_overlay_heap congEquivFoldArrs_sub_evalGate congEquivFoldArrs_nodup
        hcfg hm'
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ2 h' vs' m' hok' (hr2 hc) hm_pack
        · ftactic =>
            refine wp_join_group (ts := [.bool])
              (fun (p, ()) m'' => (p = true ∨ p = chgVal.val) ∧
                ∃ vsf, EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz
                  scr0 scr_in h0 h' vs0 vsf ∧ EvHeap h' hp vsf R m'')
              (fun _ ⟨p, _⟩ m'' ⟨hp', vsf, hokf, hmf⟩ => hk p h' vsf m'' hp' hokf hmf)
              (fun J hJ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hme1 := ev_carve_enq hm_pack
                      c0_hcall hEnq
                      refine ⟨h', vs', g_len, ht_off, ht_sz, _,
                        hok'.1.core.caps.scratch_cap_lt,
                        arrLensOk_mono congEnqVarArrs_sub_evalGate hok'.1.arr_lens,
                        hok'.2.2.2.2.2.2.2.2.1, hme1, ?_⟩
                      intro scr1 m1 hl1 hq1 hcap1 hlay1 hm1
                      have hok1 := evCoreOk_enq hg_ht hok' hl1 hq1 hcap1 hlay1
                      have hm1_pack : EvHeap h' hp (vs'.set .scratch_buf scr1) R m1 :=
                        ev_pack_enq hm1
                      have hme2 := ev_carve_enq hm1_pack
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          c0_hcall hEnq
                          refine ⟨h', vs'.set .scratch_buf scr1, g_len, ht_off, ht_sz, _,
                            hok1.1.core.caps.scratch_cap_lt,
                            arrLensOk_mono congEnqVarArrs_sub_evalGate hok1.1.arr_lens,
                            hok1.2.2.2.2.2.2.2.2.1, hme2, ?_⟩
                          intro scr2 m2 hl2 hq2 hcap2 hlay2 hm2
                          have hok2 := evCoreOk_enq hg_ht hok1 hl2 hq2 hcap2 hlay2
                          have hm2_pack : EvHeap h' hp
                              ((vs'.set .scratch_buf scr1).set .scratch_buf scr2) R m2 :=
                            ev_pack_enq hm2
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨Or.inl rfl, _, hok2, hm2_pack⟩
                  · ftactic => exact ⟨Or.inr rfl, vs', hok', hm_pack⟩)

public theorem ev_equiv_enq2_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {a b next_ep : BitVec 32} {ctrl64 : BitVec 64} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (ha : a.toNat < 2 * h0.cur_vars.toNat) (hb : b.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evEquivEnq2Expr hp ctrl64 a b next_ep chgVal k) m :=
  ev_equiv_enq2b_wp Γ hEquiv hEnq hg_ht hctrl hok ha hb heqv hm hQ2 hk

public theorem ev_trail_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 te0 : BitVec 64} {m0 : Mem 64}
    {chg keep : Bool} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hte0 : te0.toNat ≤ hi0.trail_end.toNat) (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ : ∀ (r : BitVec 64) h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 →
        r = (if chg then 1#64 else 0#64) ||| (if keep then 4#64 else 0#64)) →
      ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evTrailExpr hp ctrl64 (hi0.repr) (hi0.trail) te0 chg keep) m0 := by
  subst hctrl; unfold evTrailExpr
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (te, ()) mi => ∃ vsi, te.toNat ≤ hi0.trail_end.toNat ∧
      EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi ∧
      EvHeap hi0 hp vsi R mi)
    (μ := fun (te, ()) _ => hi0.max_vars.toNat - te.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨vsi0, hte0, hok0, hm0⟩)
    (fun _ ⟨te, _⟩ mi ⟨vsi, hte_i, hoki, hmi⟩ ihi => by
      have hte_le : hi0.trail_end.toNat ≤ hi0.max_vars.toNat :=
        Nat.le_trans hoki.1.core.bounds.trail_end_le hoki.1.core.bounds.cur_vars_le
      have hmx := hoki.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
      have htl_len : vsi.trail.length = hi0.max_vars.toNat := hoki.1.arr_lens .trail (by decide)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : te.toNat < hi0.trail_end.toNat := by bv_omega
            have hte_arr : te.toNat < vsi.trail.length := by omega
            have htl_lt : vsi.trail[te.toNat].toNat < 2 * hi0.cur_vars.toNat := by
              have hl := hoki.1.core.witness.trail_lits_lt te.toNat hlt
              simpa [List.getElem?_eq_getElem hte_arr] using hl
            have hm_tr := ev_carve_single_heap (a := .trail) (by decide) hmi
            clear hmi
            change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.trail vsi.trail ⋆
              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .trail)) vsi ⋆ R)) mi at hm_tr
            sym =>
              fsteps_nogrp
              ftactic =>
                have hm_pack0 := ev_pack_single_heap (a := .trail) (by decide)
                  (by simpa only [arrAtom] using hm_tr)
                clear hm_tr
                have hm_enq1 := ev_carve_enq hm_pack0
                c0_hcall hEnq
                refine ⟨hi0, vsi, g_len, ht_off, ht_sz, _, hoki.1.core.caps.scratch_cap_lt,
                  arrLensOk_mono congEnqVarArrs_sub_evalGate hoki.1.arr_lens,
                  hoki.2.2.2.2.2.2.2.2.1, hm_enq1, ?_⟩
                intro scr1 m1 hl1 hq1 hcap1 hlay1 hm1
                let vs1 := vsi.set .scratch_buf scr1
                have hok1 := evCoreOk_enq hg_ht hoki hl1 hq1 hcap1 hlay1
                have hm1_pack : EvHeap hi0 hp vs1 R m1 := ev_pack_enq hm1
                have hm1_rp := ev_carve_single_heap (a := .repr) (by decide) hm1_pack
                clear hm1_pack
                have hm1_rp' : (array (t := i32) hi0.repr vs1.repr ⋆
                    (Eq (hi0.At hp) ⋆ ArrSet hi0 (congEvalGateArrs.filter (· ≠ .repr)) vs1 ⋆ R))
                    m1 := by
                  change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.repr vs1.repr ⋆
                    (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .repr)) vs1 ⋆ R)) m1 at hm1_rp
                  framecalc
                clear hm1_rp
                c0_hcall hFind
                refine ⟨F_cur, 2 * hi0.cur_vars.toNat, vs1.repr, _, hok1.1.repr_inv,
                  htl_lt, hm1_rp', ?_⟩
                intro r repr2 m2 hrl2 hrepr2 _ _ _ hm2
                let vs2 := vs1.set .repr repr2
                have hok2 := evCoreOk_repr hok1
                  (hrl2.trans (hok1.1.arr_lens .repr (by decide))) hrepr2
                have hm2_pack : EvHeap hi0 hp vs2 R m2 := ev_set_single_heap (a := .repr)
                  (by decide) rfl (v := repr2) (by
                    change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.repr (vs2.get .repr) ⋆
                      (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .repr)) vs1 ⋆ R)) m2
                    have hgt : vs2.get .repr = repr2 := ArrVals.get_set_self vs1 .repr repr2
                    rw [hgt]; framecalc)
                have hm2_enq := ev_carve_enq hm2_pack
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    c0_hcall hEnq
                    refine ⟨hi0, vs2, g_len, ht_off, ht_sz, _,
                      hok2.1.core.caps.scratch_cap_lt,
                      arrLensOk_mono congEnqVarArrs_sub_evalGate hok2.1.arr_lens,
                      hok2.2.2.2.2.2.2.2.2.1, hm2_enq, ?_⟩
                    intro scr3 m3 hl3 hq3 hcap3 hlay3 hm3
                    let vs3 := vs2.set .scratch_buf scr3
                    have hok3 := evCoreOk_enq hg_ht hok2 hl3 hq3 hcap3 hlay3
                    have hm3_pack : EvHeap hi0 hp vs3 R m3 := ev_pack_enq hm3
                    clear hm3
                    c0_hsteps!
                    exact ihi (te + 1#64, ()) m3 (by dsimp only; bv_omega)
                      ⟨vs3, by bv_omega, hok3, hm3_pack⟩
        · ftactic =>
            have huns : F0.Unsat := cg_unsat_of_inconsistent hoki.1.core.witness hc
            exact hQ 2#64 hi0 vsi mi hoki (fun h => absurd h (by decide)) (fun _ => huns) hmi
        · ftactic =>
            refine wp_join_group (ts := [i64])
              (fun (b1, ()) mc => b1 = (if chg then 1#64 else 0#64) ∧ mc = mi)
              (fun _ ⟨b1, _⟩ mc ⟨hb1, hmc⟩ => by
                subst hb1 hmc
                refine wp_join_group (ts := [i64])
                  (fun (b4, ()) md => b4 = (if keep then 4#64 else 0#64) ∧ md = mc)
                  (fun _ ⟨b4, _⟩ md ⟨hb4, hmd⟩ => by
                    subst hb4 hmd
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have h0 : (((if chg then 1#64 else 0#64) |||
                            (if keep then 4#64 else 0#64)) &&& 2#64) = 0#64 := by
                          cases chg <;> cases keep <;> decide
                        exact hQ _ hi0 vsi md hoki (fun _ => rfl) (fun h => absurd h0 h) hmi)
                  (fun _ _ => by
                    cases keep <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)))
              (fun _ _ => by
                cases chg <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)))

public theorem ev_trail_wp_any (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 te0 : BitVec 64} {m0 : Mem 64}
    {chg keep : Bool} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ : ∀ (r : BitVec 64) h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evTrailExpr hp ctrl64 hi0.repr hi0.trail te0 chg keep) m0 := by
  by_cases hle : te0.toNat ≤ hi0.trail_end.toNat
  · exact ev_trail_wp Γ hFind hEnq hg_ht hctrl hok0 hle hm0
      fun r h' vs' m' hok _ huns hm' => hQ r h' vs' m' hok (fun _ => trivial) huns hm'
  · subst hctrl; unfold evTrailExpr
    refine wp_loop_inv (ts := [i64])
      (fun (te, ()) m => m = m0 ∧ ¬ te.toNat < hi0.trail_end.toNat)
      (fun _ _ => 0)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨rfl, fun hlt => absurd (Nat.le_of_lt hlt) hle⟩)
      (fun _ ⟨te, _⟩ m ⟨hm_eq, _⟩ _ => by
        subst m
        sym =>
          fsteps_nogrp
          · ftactic =>
              have huns : F0.Unsat := cg_unsat_of_inconsistent hok0.1.core.witness hc
              exact hQ 2#64 hi0 vsi0 m0 hok0 (fun _ => trivial) (fun _ => huns) hm0
          · ftactic =>
              refine wp_join_group (ts := [i64])
                (fun (b1, ()) mc => b1 = (if chg then 1#64 else 0#64) ∧ mc = m0)
                (fun _ ⟨b1, _⟩ mc ⟨hb1, hmc⟩ => by
                  subst hb1 hmc
                  refine wp_join_group (ts := [i64])
                    (fun (b4, ()) md => b4 = (if keep then 4#64 else 0#64) ∧ md = mc)
                    (fun _ ⟨b4, _⟩ md ⟨hb4, hmd⟩ => by
                      subst hb4 hmd
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have h0 : (((if chg then 1#64 else 0#64) |||
                              (if keep then 4#64 else 0#64)) &&& 2#64) = 0#64 := by
                            cases chg <;> cases keep <;> decide
                          exact hQ _ hi0 vsi0 md hok0 (fun _ => trivial) (fun h => absurd h0 h)
                            hm0)
                    (fun _ _ => by
                      cases keep <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)))
                (fun _ _ => by
                  cases chg <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)))

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
