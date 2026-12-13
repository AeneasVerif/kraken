/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_ht_remove
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Congruence Gate Re-Evaluation Helpers (`Proofs.Congruence.EvalGateHelpers`)

FrameCalc V2 `EvHeap` / `EvCoreOk` / `EvHashGateOk` invariants, state-preservation lemmas, and
shared sub-block WP proofs (`ev_unit_wp`, `ev_equiv_wp`, `ev_ht_remove_wp`, `ev_add_bin_step_wp`,
`ev_finish_wp`).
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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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
    (g_len g_n ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat)
    (scr0 scr_in : List (BitVec 32)) (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  (∀ idx < g_len,
    (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
    vs.scratch_buf[idx]? = scr0[idx]?) ∧
  CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongGateInSeq vs.scratch_buf g_len g_n 0 ∧
  congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) =
    congGateStride (scr0[g_n + 1]?.getD 0#32) ∧
  CongHtInv maxA F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf g_len ht_off ht_sz ∧
  CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off
    ht_sz ∧
  vs.scratch_buf[ctrl_off + 4]? = scr_in[ctrl_off + 4]? ∧
  vs.scratch_buf[ctrl_off + 8]? = scr_in[ctrl_off + 8]? ∧
  vs.scratch_buf[ctrl_off + 10]? = scr_in[ctrl_off + 10]? ∧
  vs.scratch_buf[ctrl_off + 11]? = scr_in[ctrl_off + 11]? ∧
  (∀ idx < h0.scratch_cap.toNat, idx < ht_off →
    (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
    idx ≠ ctrl_off + 5 →
    ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
    ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h0.cur_vars.toNat) →
    vs.scratch_buf[idx]? = scr_in[idx]?) ∧
  congGateArity (vs.scratch_buf[g_n + 1]?.getD 0#32) ≤
    congGateArity (scr0[g_n + 1]?.getD 0#32)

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
  rcases hht k hk with he | ht | ⟨hg_e, hin_e⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨congGateAt_frame hpref hg_e, congGateInSeq_frame hpref hin_e⟩)

private theorem ev_congCtrlLayout_hdr {h h' : FullHdr} {scr : List (BitVec 32)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat}
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hlay : CongCtrlLayout h scr g_len ctrl_off o b t i q ht_off ht_sz) :
    CongCtrlLayout h' scr g_len ctrl_off o b t i q ht_off ht_sz := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩
  exact ⟨h1, hsc ▸ h2, hsc ▸ h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, by simpa [hcv] using h19, h20, h21, hsc ▸ h22, h23, h24,
    fun k hk => by simpa [hcv] using h25 k hk⟩

public theorem evCoreOk_of_coreState {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs')
    (hlm' : vs'.lit_mark = vs.lit_mark) (hsb' : vs'.scratch_buf = vs.scratch_buf) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hht, hlay, h4, h8, h10, h11, hkeep, har⟩
  have hcfg : h.CfgEq h' := hst.hdr.cfg.symm.trans hst'.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hcv : h'.cur_vars = h.cur_vars := hst'.hdr.cur_vars.trans hst.hdr.cur_vars.symm
  refine ⟨hst', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmv, hlm']; exact hmk
  · intro idx hi hdis; rw [hsb']; exact hpref idx hi hdis
  · rw [hcv, hsb']; exact hseq
  · rw [hsb']; exact hin
  · rw [hsb']; exact hstr
  · rw [hcv, hsb']; exact hht
  · rw [hsb']; exact ev_congCtrlLayout_hdr hcfg hcv hlay
  · rw [hsb']; exact h4
  · rw [hsb']; exact h8
  · rw [hsb']; exact h10
  · rw [hsb']; exact h11
  · intro idx h1 h2 h3 h4' h5 h6; rw [hsb']; exact hkeep idx h1 h2 h3 h4' h5 h6
  · rw [hsb']; exact har

private theorem evCoreOk_repr {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in repr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen : repr'.length = 2 * h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .repr repr') := by
  have hst := hok.1
  let vs' := vs.set .repr repr'
  have hun : ∀ a, a ≠ .repr → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha repr'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hr : a = .repr
    · subst hr; exact hlen
    · rw [hun a hr]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr, hrefs', hrepr, hgu'⟩ rfl rfl

public theorem evCoreOk_tmp {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in tmp' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen : tmp'.length = h.max_vars.toNat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .tmp_lits tmp') := by
  have hst := hok.1
  let vs' := vs.set .tmp_lits tmp'
  have hun : ∀ a, a ≠ .tmp_lits → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha tmp'
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases ht : a = .tmp_lits
    · subst ht; exact hlen
    · rw [hun a ht]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩ rfl rfl

private theorem evCoreOk_inc {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (huns : (cnfOfClauses F_cur).Unsat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 (h.set_inconsistent 1#64) vs0 vs := by
  have hst := hok.1
  let h' := h.set_inconsistent 1#64
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl (fun _ => huns) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact evCoreOk_of_coreState hok
    ⟨hst.arr_lens, hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv,
      hst.glue_used23_eq⟩ rfl rfl

public theorem evCoreOk_and_match {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in repr' : List (BitVec 32)}
    {lm' : List (BitVec 8)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat) (hlm : lm'.length = 2 * h.max_vars.toNat)
    (hmk : CongLitMarksClear h.max_vars.toNat lm')
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 ((vs.set .repr repr').set .lit_mark lm') := by
  rcases hok with ⟨hst, _, hpref, hseq, hin, hstr, hht, hlay, h4, h8, h10, h11, hkeep, har⟩
  let vs' := (vs.set .repr repr').set .lit_mark lm'
  have hun : ∀ a, a ≠ .repr → a ≠ .lit_mark → vs' a = vs a := fun a hr hl => by
    dsimp only [vs']; rw [ArrVals.get_set_ne _ hl lm', ArrVals.get_set_ne _ hr repr']
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hre : a = .repr
    · subst hre; exact hr
    · by_cases hle : a = .lit_mark
      · subst hle; exact hlm
      · rw [hun a hre hle]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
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
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide) (by decide)]
    exact hst.glue_used23_eq
  exact ⟨⟨hlen', hcore', hst.hdr, hrefs', hrepr, hgu'⟩, hmk,
    fun idx hi hd => by rw [hsb]; exact hpref idx hi hd,
    by rw [hsb]; exact hseq, by rw [hsb]; exact hin, by rw [hsb]; exact hstr,
    by rw [hsb]; exact hht, by rw [hsb]; exact hlay,
    by rw [hsb]; exact h4, by rw [hsb]; exact h8,
    by rw [hsb]; exact h10, by rw [hsb]; exact h11,
    fun idx h1 h2 hd hn5 hnq hni => by rw [hsb]; exact hkeep idx h1 h2 hd hn5 hnq hni,
    by rw [hsb]; exact har⟩

public theorem evCoreOk_xor_match {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat}
    {scr0 scr_in repr' mclr' : List (BitVec 32)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hr : repr'.length = 2 * h.max_vars.toNat) (hmc : mclr'.length = h.max_vars.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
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
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide) (by decide)) (hun .level (by decide) (by decide))
    (hun .reason (by decide) (by decide)) (hun .trail (by decide) (by decide))
    (hun .trail_pos (by decide) (by decide)) (hun .frame_trail (by decide) (by decide))
    (hun .arena (by decide) (by decide)) (hun .watch_vec (by decide) (by decide))
    (hun .watch_stk (by decide) (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (by decide) (by decide)]; exact hst.arena_refs
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide) (by decide)]
    exact hst.glue_used23_eq
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr, hrefs', hrepr, hgu'⟩
    (hun .lit_mark (by decide) (by decide)) (hun .scratch_buf (by decide) (by decide))

public theorem evCoreOk_evalEquiv {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs_ee : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hhdr : UnitHdrFrame h h')
    (hlen_ee : ArrLensOk h' congEvalEquivArrs vs_ee)
    (hcore' : CongDenseCore F0 F_cur h' vs_ee)
    (hrefs_ee : arenaClauseRefs vs_ee.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_ee.repr)
    (hq' : CongQueueCtx h' vs_ee.scratch_buf g_len ctrl_off ht_off ht_sz)
    (hlay_eq : vs_ee.scratch_buf[ctrl_off]? = some (BitVec.ofNat 32 o) ∧
      vs_ee.scratch_buf[ctrl_off + 1]? = some (BitVec.ofNat 32 b) ∧
      vs_ee.scratch_buf[ctrl_off + 2]? = some (BitVec.ofNat 32 i) ∧
      vs_ee.scratch_buf[ctrl_off + 3]? = some (BitVec.ofNat 32 q) ∧
      vs_ee.scratch_buf[ctrl_off + 4]? = vs.scratch_buf[ctrl_off + 4]? ∧
      vs_ee.scratch_buf[ctrl_off + 6]? = some (BitVec.ofNat 32 ht_off) ∧
      vs_ee.scratch_buf[ctrl_off + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
      vs_ee.scratch_buf[ctrl_off + 8]? = vs.scratch_buf[ctrl_off + 8]? ∧
      vs_ee.scratch_buf[ctrl_off + 9]? = some (BitVec.ofNat 32 t) ∧
      vs_ee.scratch_buf[ctrl_off + 10]? = vs.scratch_buf[ctrl_off + 10]? ∧
      vs_ee.scratch_buf[ctrl_off + 11]? = vs.scratch_buf[ctrl_off + 11]? ∧
      (∀ idx, idx ≠ ctrl_off + 5 → ¬ (q ≤ idx ∧ idx < q + o) →
        ¬ (i ≤ idx ∧ idx < i + congInqWords h.cur_vars.toNat) →
        vs_ee.scratch_buf[idx]? = vs.scratch_buf[idx]?))
    (hgu_ee : vs_ee.glue_used[23]? = vs.glue_used[23]?) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h' vs0 (cgOverlay congEvalEquivArrs vs_ee vs) := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hht, hlay, h4, h8, h10, h11, hkeep, har⟩
  let vs_m := cgOverlay congEvalEquivArrs vs_ee vs
  have heq : ∀ a ∈ congEvalEquivArrs, vs_m a = vs_ee a := fun _ ha => cgOverlay_mem ha
  have hsb : vs_m.scratch_buf = vs_ee.scratch_buf := heq .scratch_buf (by decide)
  have hlm : vs_m.lit_mark = vs.lit_mark := cgOverlay_not_mem (a := .lit_mark) (by decide)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hhdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hhdr.cfg
  have hcv : h'.cur_vars = h.cur_vars := hhdr.cur_vars
  have hcv0 : h.cur_vars = h0.cur_vars := hst.hdr.cur_vars
  have hcore_m := cg_congDenseCore_congr hcore' rfl rfl rfl rfl rfl rfl hcore'.cur_level_zero
    rfl rfl hcore'.witness.inconsistent_sound
    (heq .values (by decide)) (heq .level (by decide)) (heq .reason (by decide))
    (heq .trail (by decide)) (heq .trail_pos (by decide)) (heq .frame_trail (by decide))
    (heq .arena (by decide)) (heq .watch_vec (by decide)) (heq .watch_stk (by decide))
  have hlen_m := cgOverlay_arrLensOk hhdr.cfg hlen_ee hst.arr_lens
  have hrefs_m : arenaClauseRefs vs_m.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs_m.arena = vs_ee.arena from heq .arena (by decide), hrefs_ee]; exact hst.arena_refs
  have hrepr_m : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs_m.repr := by
    rw [show vs_m.repr = vs_ee.repr from heq .repr (by decide)]; exact hrepr'
  have hgu_m : vs_m.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs_m.glue_used = vs_ee.glue_used from heq .glue_used (by decide), hgu_ee]
    exact hst.glue_used23_eq
  have hst_m : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs_m :=
    ⟨hlen_m, hcore_m, hst.hdr.trans hhdr, hrefs_m, hrepr_m, hgu_m⟩
  rcases hlay_eq with ⟨h0_eq, h1_eq, h2_eq, h3_eq, h4', _, _, h8', h9_eq, h10', h11', hfr⟩
  have hlay' := hlay
  rcases hlay with ⟨hc0, hc1, hc2, hgl, _, _, _, _, _, _, _, _, _, _, _, _,
    hqo, hoi, hit, htb, hbh, hhs, _, _, _⟩
  have hpre : ∀ idx < g_len, vs_ee.scratch_buf[idx]? = vs.scratch_buf[idx]? :=
    fun idx hidx => hfr idx (by omega) (by omega) (by omega)
  have hslots : ∀ k < ht_sz, vs_ee.scratch_buf[ht_off + k]? = vs.scratch_buf[ht_off + k]? :=
    fun k hk => hfr (ht_off + k) (by omega) (by omega) (by omega)
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd : g_n + 2 ≤ g_len := by
    have hbd := (congGateAt_end_le hgat_n); omega
  have hlay_out : CongCtrlLayout h' vs_ee.scratch_buf g_len ctrl_off o b t i q ht_off ht_sz := by
    rcases hq' with hc0' | hc_cap' | ⟨o2, b2, t2, i2, q2, hlay2⟩
    · exact absurd hc0' (by omega)
    · rw [hsc] at hc_cap'; omega
    · have hlay2_0 := ev_congCtrlLayout_hdr hhdr.cfg.symm hcv.symm hlay2
      have heqc : ∀ {a1 a2 : Nat}, a1 < 2 ^ 32 → a2 < 2 ^ 32 →
          BitVec.ofNat 32 a1 = BitVec.ofNat 32 a2 → a1 = a2 := fun h1 h2 hv => by
        have hv' := congrArg BitVec.toNat hv
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h2] at hv'
      have hb_lt := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hb_lt
      have ho_le := hlay'.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold congOccBktMax at ho_le
      have ho2_le := hlay2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold congOccBktMax at ho2_le
      rcases hlay2_0 with ⟨_, hc1_2, _, _, _, e2_0, e2_1, e2_2, e2_3, _, _, e2_9, _, _, _, _,
        _, _, _, _, hbh2, hhs2, _, _, _⟩
      have ho_eq : o = o2 := heqc (by omega) (by omega)
        ((congrArg (Option.getD · 0#32) h0_eq).symm.trans e2_0)
      have hb_eq : b = b2 := heqc (by omega) (by omega)
        ((congrArg (Option.getD · 0#32) h1_eq).symm.trans e2_1)
      have hi_eq : i = i2 := heqc (by omega) (by omega)
        ((congrArg (Option.getD · 0#32) h2_eq).symm.trans e2_2)
      have hq_eq : q = q2 := heqc (by omega) (by omega)
        ((congrArg (Option.getD · 0#32) h3_eq).symm.trans e2_3)
      have ht_eq : t = t2 := heqc (by omega) (by omega)
        ((congrArg (Option.getD · 0#32) h9_eq).symm.trans e2_9)
      subst ho_eq hb_eq hi_eq hq_eq ht_eq
      exact hlay2
  refine ⟨hst_m, by rw [hmv, hlm]; exact hmk,
    fun idx hi hdis => by rw [hsb, hpre idx hi]; exact hpref idx hi hdis,
    by rw [hcv, hsb]; exact congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    by rw [hsb]; exact congGateInSeq_frame hpre hin,
    by rw [hsb, hpre (g_n + 1) (by omega)]; exact hstr,
    by rw [hcv, hsb]; exact evCongHtInv_frame_g hht hpre hslots,
    by rw [hsb]; exact hlay_out,
    by rw [hsb, h4']; exact h4, by rw [hsb, h8']; exact h8,
    by rw [hsb, h10']; exact h10, by rw [hsb, h11']; exact h11,
    fun idx hcap_i hht_i hdis hn5 hnq hni => by
      rw [hsb, hfr idx hn5 hnq (by rwa [← hcv0] at hni)]
      exact hkeep idx hcap_i hht_i hdis hn5 hnq hni,
    by rw [hsb, hpre (g_n + 1) (by omega)]; exact har⟩

public theorem evCoreOk_htRemove {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hfr : ∀ idx, idx < ht_off ∨ ht_off + ht_sz ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?)
    (hslots : ∀ k < ht_sz,
      scr'[ht_off + k]? = vs.scratch_buf[ht_off + k]? ∨ scr'[ht_off + k]? = some 0xFFFFFFFE#32) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf scr') := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hht, hlay, h4, h8, h10, h11, hkeep, har⟩
  have hlen := hst.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hlay' := hlay
  rcases hlay with ⟨_, _, h12, hgl, _, _, _, _, _, _, _, _, _, _, _, _,
    hqo, hoi, hit, htb, hbh, hhs, hqh_lt, hql_le, hqok⟩
  have hlt_ht : ∀ idx, idx < ht_off → scr'[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => hfr idx (Or.inl hi)
  have hpre : ∀ idx < g_len, scr'[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => hlt_ht idx (by omega)
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd : g_n + 2 ≤ g_len := by
    have := congGateAt_end_le hgat_n; omega
  have hht' : CongHtInv maxA F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz := fun k hk => by
    rcases hslots k hk with hsame | htomb
    · have h0 := hht k hk
      rw [hsame]
      rcases h0 with he | ht | ⟨hg_e, hin_e⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre hg_e, congGateInSeq_frame hpre hin_e⟩)
    · exact Or.inr (Or.inl (by rw [htomb]; rfl))
  have hlay_out : CongCtrlLayout h scr' g_len ctrl_off o b t i q ht_off ht_sz :=
    congCtrlLayout_same_tail hlay' (hlen'.trans hlen.symm)
      (by rw [hlt_ht (ctrl_off + 5) (by omega)]; exact hql_le)
      (fun j hj _ => hlt_ht (ctrl_off + j) (by omega))
      (fun k hk => by
        rw [hlt_ht (ctrl_off + 5) (by omega)] at hk
        have hmd := Nat.mod_lt ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k)
          hlay'.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hlt_ht (ctrl_off + 4) (by omega),
          hlt_ht (q + ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) % o) (by omega)]
        exact hqok k hk)
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen_all : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs; exact hlen'
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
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
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  refine ⟨⟨hlen_all, hcore', hst.hdr, hrefs', hrepr', hgu'⟩, hmk',
    (fun idx hi hdis => by rw [hsb_vs', hpre idx hi]; exact hpref idx hi hdis),
    (by rw [hsb_vs']; exact congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq),
    (by rw [hsb_vs']; exact congGateInSeq_frame hpre hin),
    (by rw [hsb_vs', hpre (g_n + 1) (by omega)]; exact hstr),
    (by rw [hsb_vs']; exact hht'), (by rw [hsb_vs']; exact hlay_out),
    (by rw [hsb_vs', hlt_ht (ctrl_off + 4) (by omega)]; exact h4),
    (by rw [hsb_vs', hlt_ht (ctrl_off + 8) (by omega)]; exact h8),
    (by rw [hsb_vs', hlt_ht (ctrl_off + 10) (by omega)]; exact h10),
    (by rw [hsb_vs', hlt_ht (ctrl_off + 11) (by omega)]; exact h11),
    fun idx h1 h2 h3 h4' h5 h6 => by
      rw [hsb_vs', hlt_ht idx h2]; exact hkeep idx h1 h2 h3 h4' h5 h6,
    by rw [hsb_vs', hpre (g_n + 1) (by omega)]; exact har⟩

public theorem evCoreOk_set_ht {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat} {gv : BitVec 32}
    (hslot : slot < ht_sz)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hgat : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len gv.toNat)
    (hin_gv : CongGateInSeq vs.scratch_buf g_len gv.toNat 0) (rsz' : BitVec 64) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 (h.set_res_sz rsz') vs0
      (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) gv)) := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hht, hlay, h4, h8, h10, h11, hkeep, har⟩
  have hlen := hst.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, hgl, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hqo, hoi, hit, htb, hbh, hhs, _, hql_le, hqok⟩
  have hne : ∀ idx, idx < ht_off →
      (vs.scratch_buf.set (ht_off + slot) gv)[idx]? = vs.scratch_buf[idx]? :=
    fun idx hi => List.getElem?_set_ne (by omega)
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd : g_n + 2 ≤ g_len := by
    have := congGateAt_end_le hgat_n; omega
  let h' := h.set_res_sz rsz'
  let scr' := vs.scratch_buf.set (ht_off + slot) gv
  let vs' := vs.set .scratch_buf scr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlay_out : CongCtrlLayout h' scr' g_len ctrl_off o b t i q ht_off ht_sz :=
    congCtrlLayout_same_tail hlay' (by simp [scr', hlen])
      (by rw [hne (ctrl_off + 5) (by omega)]; exact hql_le)
      (fun j hj _ => hne (ctrl_off + j) (by omega))
      (fun k hk => by
        rw [hne (ctrl_off + 5) (by omega)] at hk
        have hmd := Nat.mod_lt ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) ho_pos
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
  have hsb_vs' : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  refine ⟨⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩, hmk',
    (fun idx hi hdis => by rw [hsb_vs', hne idx (by omega)]; exact hpref idx hi hdis),
    congGateSeqOk_frame_slice (fun idx _ hi => by rw [hsb_vs']; exact hpre idx hi) hseq,
    congGateInSeq_frame (fun idx hi => by rw [hsb_vs']; exact hpre idx hi) hin,
    (by rw [hsb_vs', hne (g_n + 1) (by omega)]; exact hstr),
    hht2, hlay_out,
    (by rw [hsb_vs', hne (ctrl_off + 4) (by omega)]; exact h4),
    (by rw [hsb_vs', hne (ctrl_off + 8) (by omega)]; exact h8),
    (by rw [hsb_vs', hne (ctrl_off + 10) (by omega)]; exact h10),
    (by rw [hsb_vs', hne (ctrl_off + 11) (by omega)]; exact h11),
    fun idx hi1 hi2 hdis hn5 hnq hni => by
      rw [hsb_vs', hne idx hi2]; exact hkeep idx hi1 hi2 hdis hn5 hnq hni,
    by rw [hsb_vs', hne (g_n + 1) (by omega)]; exact har⟩

public theorem evCoreOk_set_ht_tomb {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat}
    (hslot : slot < ht_sz)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h vs0 vs) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) 0xFFFFFFFE#32)) := by
  have hlen := hok.1.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  rcases hok.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hhs, _, _, _⟩
  exact evCoreOk_htRemove hok (by simp [hlen])
    (fun idx hi => List.getElem?_set_ne (by omega))
    (fun k hk => by
      by_cases hks : k = slot
      · subst hks; right; exact List.getElem?_set_self (by omega)
      · left; exact List.getElem?_set_ne (by omega))

public theorem evCoreOk_rewrite_g {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in scr' : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hfr : ∀ idx, (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]?)
    (hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32))
    (har' : congGateArity (scr'[g_n + 1]?.getD 0#32) ≤
      congGateArity (scr0[g_n + 1]?.getD 0#32))
    (hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf scr') := by
  rcases hok with ⟨hst, hmk, hpref, hseq, hin, hstr, hht, hlay, h4, h8, h10, h11, hkeep, _⟩
  have hlen := hst.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, hgl, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hqo, hoi, hit, htb, hbh, hhs, _, hql_le, hqok⟩
  have hgat_n := congGateSeqOk_at_of_inSeq hseq hin
  have hgn_bd := congGateAt_end_le hgat_n
  have hfr_g : ∀ idx < g_len,
      (idx < g_n ∨ g_n + 2 + congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? := by
    intro idx _ hdis; rw [hstr] at hdis; exact hfr idx hdis
  have hseq' := congGateSeqOk_replace_gate hseq hin hfr_g hstr' hgat'
  have hin' := congGateInSeq_replace_gate hseq hin hfr_g hstr' hin
  have hht1 := congHtInv_replace_gate hht hseq hin hfr_g hstr' hseq'
  have hht' : CongHtInv maxA F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz := fun k hk => by
    rw [hfr (ht_off + k) (Or.inr (by omega))]; exact hht1 k hk
  have hlay_out : CongCtrlLayout h scr' g_len ctrl_off o b t i q ht_off ht_sz :=
    congCtrlLayout_same_tail hlay' (hlen'.trans hlen.symm)
      (by rw [hfr (ctrl_off + 5) (Or.inr (by omega))]; exact hql_le)
      (fun j hj _ => hfr (ctrl_off + j) (Or.inr (by omega)))
      (fun k hk => by
        rw [hfr (ctrl_off + 5) (Or.inr (by omega))] at hk
        have hmd := Nat.mod_lt ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) ho_pos
        rw [hfr (ctrl_off + 4) (Or.inr (by omega)),
          hfr (q + ((vs.scratch_buf[ctrl_off + 4]?.getD 0#32).toNat + k) % o) (Or.inr (by omega))]
        exact hqok k hk)
  let vs' := vs.set .scratch_buf scr'
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen_all : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs; exact hlen'
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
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
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hst.glue_used23_eq
  refine ⟨⟨hlen_all, hcore', hst.hdr, hrefs', hrepr', hgu'⟩, hmk',
    (fun idx hi hdis => by rw [hsb_vs', hfr idx hdis]; exact hpref idx hi hdis),
    hseq', hin', hstr'.trans hstr, hht', hlay_out,
    (by rw [hsb_vs', hfr (ctrl_off + 4) (Or.inr (by omega))]; exact h4),
    (by rw [hsb_vs', hfr (ctrl_off + 8) (Or.inr (by omega))]; exact h8),
    (by rw [hsb_vs', hfr (ctrl_off + 10) (Or.inr (by omega))]; exact h10),
    (by rw [hsb_vs', hfr (ctrl_off + 11) (Or.inr (by omega))]; exact h11),
    fun idx hi1 hi2 hdis hn5 hnq hni => by
      rw [hsb_vs', hfr idx hdis]; exact hkeep idx hi1 hi2 hdis hn5 hnq hni,
    by rw [hsb_vs']; exact har'⟩

private theorem ev_congGarbFlag_fields (m : BitVec 32) :
    ((m ||| congGarbFlag) >>> 28 = m >>> 28) ∧
    ((m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32) ∧
    congGateArity (m ||| congGarbFlag) = congGateArity m ∧
    congGateStride (m ||| congGarbFlag) = congGateStride m ∧
    ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
  have h28 : (m ||| congGarbFlag) >>> 28 = m >>> 28 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, congGarbFlag, Nat.shiftRight_or_distrib]
    change m.toNat >>> 28 ||| 0 = m.toNat >>> 28
    simp
  have h27 : (m ||| congGarbFlag) &&& 0x08000000#32 = m &&& 0x08000000#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0x08000000#32) = 0#32 from by decide, BitVec.or_zero]
  have h26m : (m ||| congGarbFlag) &&& 0x03FFFFFF#32 = m &&& 0x03FFFFFF#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0x03FFFFFF#32) = 0#32 from by decide, BitVec.or_zero]
  have hff : (m ||| congGarbFlag) &&& 0xFF#32 = m &&& 0xFF#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& 0xFF#32) = 0#32 from by decide, BitVec.or_zero]
  have har : congGateArity (m ||| congGarbFlag) = congGateArity m := by
    unfold congGateArity; rw [h28, h26m, hff]
  have hst : congGateStride (m ||| congGarbFlag) = congGateStride m := by
    unfold congGateStride; rw [h27, har]
  have hnz : ((m ||| congGarbFlag) &&& congGarbFlag) ≠ 0#32 := by
    rw [BitVec.and_or_distrib_right,
      show (congGarbFlag &&& congGarbFlag) = 0x04000000#32 from by decide]
    intro h0
    have := congrArg (fun v : BitVec 32 => v.getLsbD 26) h0
    simp at this
  exact ⟨h28, h27, har, hst, hnz⟩

public theorem evCoreOk_set_garb {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {mword : BitVec 32}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hmw : vs.scratch_buf[g_n + 1]? = some mword) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set (g_n + 1) (mword ||| congGarbFlag))) := by
  have hlen := hok.1.arr_lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat with ⟨lhs, m', eff_a, h0_g, h1_g, hlhs, hbd, hst_m, hcv, ha, heff, hfl, hsent,
    hrhs, _⟩
  rcases Option.some.inj (h1_g.symm.trans hmw) with rfl
  obtain ⟨h28, h27, har, hstr, hnz⟩ := ev_congGarbFlag_fields m'
  let scr' := vs.scratch_buf.set (g_n + 1) (m' ||| congGarbFlag)
  have hfr : ∀ idx, (idx < g_n ∨ g_n + 2 + congGateStride (scr0[g_n + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = vs.scratch_buf[idx]? :=
    fun idx hdis => List.getElem?_set_ne (by omega)
  have hgat' : CongGateAt maxA F_cur h.cur_vars.toNat scr' g_len g_n := by
    have hm1 : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp h1_g).1
    refine ⟨lhs, m' ||| congGarbFlag, eff_a, ?_, ?_, hlhs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun hng => absurd hng hnz⟩
    · exact (List.getElem?_set_ne (by omega)).trans h0_g
    · exact List.getElem?_set_self hm1
    · rw [hstr]; exact hbd
    · rw [har, hstr]; exact hst_m
    · rw [har]; exact hcv
    · rw [har]; exact ha
    · rw [har]; exact heff
    · rw [h27, h28, har]; exact hfl
    · rw [har]; intro hlt; exact (List.getElem?_set_ne (by omega)).trans (hsent hlt)
    · intro k hk; obtain ⟨r, hr, hne, hlt⟩ := hrhs k hk
      exact ⟨r, (List.getElem?_set_ne (by omega)).trans hr, hne, hlt⟩
  have hstr' : congGateStride (scr'[g_n + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_n + 1]?.getD 0#32) := by
    have hm1 : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp h1_g).1
    rw [List.getElem?_set_self hm1, h1_g, Option.getD_some, Option.getD_some]; exact hstr
  have har' : congGateArity (scr'[g_n + 1]?.getD 0#32) ≤
      congGateArity (scr0[g_n + 1]?.getD 0#32) := by
    have hm1 : g_n + 1 < vs.scratch_buf.length := (List.getElem?_eq_some_iff.mp h1_g).1
    rw [List.getElem?_set_self hm1, Option.getD_some, har]
    have h := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
    rwa [h1_g, Option.getD_some] at h
  exact evCoreOk_rewrite_g hok (by simp [hlen]) hfr hstr' har' hgat'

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
    vals_neg_iff := by simpa only [hva] using htr.vals_neg_iff,
    trail_vals_true := by simpa only [hva, htl] using htr.trail_vals_true,
    vals_pos_on_trail := by simpa only [hva, hlv, htl] using htr.vals_pos_on_trail,
    vals_lvl_le := by simpa only [hva, hlv] using htr.vals_lvl_le,
    dec_earliest := by simpa only [hlv, htl, hrs] using htr.dec_earliest,
    levels_inhabited := by simpa only [hlv, htl] using htr.levels_inhabited,
    vals_level0_sound := by simpa only [hva, hlv] using htr.vals_level0_sound,
    trail_pos_inv := by simpa only [htp, htl] using htr.trail_pos_inv,
    vals_level0_rsn_none := by simpa only [hrs, hlv, hva] using htr.vals_level0_rsn_none,
    frame_trail_lt := by simpa only [hft] using htr.frame_trail_lt,
    frame_trail_mono := by simpa only [hft] using htr.frame_trail_mono,
    frame_trail_before_lt := by simpa only [hft, hlv, htl] using htr.frame_trail_before_lt }

private theorem evCoreOk_add_bin {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs vs_ab : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hpost : AddBinPost F0 F_cur h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vs vs_ab r) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vs0
      (cgOverlay addBinArrs vs_ab vs) := by
  have hst := hok.1
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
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
      first_red_ok := by rw [har']; exact hst.core.first_red_ok
      cur_level_zero := hpost.ok.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hlen' := cgOverlay_arrLensOk hcfg hpost.ok.arr_lens hst.arr_lens
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp']; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs_ab.glue_used from heq_ab .glue_used (by decide),
      hpost.glue_used_23_eq]
    exact hst.glue_used23_eq
  exact evCoreOk_of_coreState hok ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩
    (hne_ab .lit_mark (by decide)) (hne_ab .scratch_buf (by decide))

private theorem evCoreOk_oom_antsz {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h vs0 vs) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 ((h.set_oom 1#64).set_ant_sz 1#64) vs0 vs := by
  have hst := hok.1
  let h' := (h.set_oom 1#64).set_ant_sz 1#64
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact evCoreOk_of_coreState hok
    ⟨hst.arr_lens, hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv,
      hst.glue_used23_eq⟩ rfl rfl

private theorem evCoreOk_dense_prop {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h h' : FullHdr} {vs0 vs vs_dp : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hd : DensePropFrame h h' vs vs_dp)
    (hdb' : DenseHdrBounds h')
    (hlen_dp : ArrLensOk h' densePropArrs vs_dp)
    (hlw' : Level0WitnessInv F0 F_cur h' vs_dp)
    (hnodup' : ArenaVarsNodup h'.arena_len.toNat vs_dp.arena)
    (hte_le : h.trail_end.toNat ≤ h'.trail_end.toNat) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h' vs0 (cgOverlay densePropArrs vs_dp vs) := by
  have hst' := cg_coreState_of_denseProp hok.1 hd hdb' hlen_dp hlw' hnodup' hte_le
  exact evCoreOk_of_coreState hok hst'
    (cgOverlay_not_mem (a := .lit_mark) (by decide))
    (cgOverlay_not_mem (a := .scratch_buf) (by decide))

/-! ## 2. Shared Sub-Block WP Lemmas (`ev_unit_wp`, `ev_equiv_wp`, `ev_ht_remove_wp`) -/

public theorem ev_unit_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {lit next_ep : BitVec 32} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evUnitExpr hp lit next_ep chgVal k) m := by
  unfold evUnitExpr
  have hm_sub := ev_carve_heap congUnitFoldArrs_sub_evalGate congUnitFoldArrs_nodup hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hUnit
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

public theorem ev_equiv_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {a b_lit next_ep : BitVec 32} {ctrl64 : BitVec 64} {chgVal : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (ha : a.toNat < 2 * h0.cur_vars.toNat) (hb : b_lit.toNat < 2 * h0.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) a.toNat b_lit.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = chgVal.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evEquivExpr hp ctrl64 a b_lit next_ep chgVal k) m := by
  subst hctrl; unfold evEquivExpr
  have hm_sub := ev_carve_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEquiv
      refine ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, _,
        arrLensOk_mono congEvalEquivArrs_sub_evalGate hok.1.arr_lens, hok.1.core, hok.1.repr_inv,
        hok.1.hdr.cur_vars ▸ ha, hok.1.hdr.cur_vars ▸ hb, heqv,
        Or.inr (Or.inr ⟨o, b, t, i, q, hok.2.2.2.2.2.2.2.1⟩), hm_sub, ?_⟩
      intro r h' vs_ee m' hcfg hlen_ee hdc' hcv' hfl' hal' htl' hmcl' hexl' hdll' hdeq' hrefs'
        hrepr' hq' _ hlay_eq _ hr2 hgu' hm'
      have hhdr : UnitHdrFrame h h' :=
        ⟨hcfg, hcv', hfl', hal', htl', hmcl', hexl', hdll', hdeq'⟩
      have hok' := evCoreOk_evalEquiv hok hhdr hlen_ee hdc' hrefs' hrepr' hq'
        (hlay_eq o b t i q hok.2.2.2.2.2.2.2.1) hgu'
      let vs' := cgOverlay congEvalEquivArrs vs_ee vs
      have hm_pack := ev_overlay_heap congEvalEquivArrs_sub_evalGate congEvalEquivArrs_nodup
        hcfg hm'
      have htmp_eq : vs'.tmp_lits = vs.tmp_lits :=
        cgOverlay_not_mem (a := .tmp_lits) (by decide)
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ2 h' vs' m' hok' (hr2 hc).2 hm_pack
        · ftactic =>
            refine wp_join_group (ts := [.bool])
              (fun (p, ()) m'' => (p = true ∨ p = chgVal.val) ∧ m'' = m')
              (fun _ ⟨p, _⟩ m'' ⟨hp', hm''⟩ => by
                subst m''; exact hk p h' vs' m' hp' htmp_eq hok' hm_pack)
              (fun J hJ => by
                sym =>
                  fsteps
                  · ftactic => exact ⟨Or.inl rfl, rfl⟩
                  · ftactic => exact ⟨Or.inr rfl, rfl⟩)

private theorem ev_ht_remove_wp (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g ht64 sz64 tag_arity : BitVec 64} {m : Mem 64}
    {k : Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz)
    (har_mv : (tag_arity &&& 0xFFFFFFFF#64).toNat ≤ h.max_vars.toNat)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hm : EvHeap h hp vs R m)
    (hk : ∀ vs' m', vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs' →
      EvHeap h hp vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (.call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var hp, (.var ht64, (.var sz64, (.var g, (.var tag_arity, ()))))) fun () => k) m := by
  subst hht_o hht_s
  have hm_sub := ev_carve_heap congHtRemoveArrs_sub_evalGate congHtRemoveArrs_nodup hm
  have hlay := hok.2.2.2.2.2.2.2.1
  have hmv := hok.1.core.bounds.max_vars_lt
  have hsc := hok.1.core.caps.scratch_cap_lt
  have ht_pos := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht_cap := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHtRemove
      refine ⟨h, vs, _, hmv, hsc, arrLensOk_mono congHtRemoveArrs_sub_evalGate hok.1.arr_lens,
        har_mv, ht_pos, ht_cap, hm_sub, ?_⟩
      intro scr' m' hlen' hfr hslots hm'
      have hok' := evCoreOk_htRemove hok hlen' hfr hslots
      have hm_pack := ev_overlay_heap congHtRemoveArrs_sub_evalGate congHtRemoveArrs_nodup
        (rfl : h.CfgEq h) hm'
      have hov : cgOverlay congHtRemoveArrs (vs.set .scratch_buf scr') vs =
          vs.set .scratch_buf scr' := by
        apply ArrVals.ext; intro a
        by_cases ha : a ∈ congHtRemoveArrs
        · exact cgOverlay_mem ha
        · rw [cgOverlay_not_mem ha]
          have hne : a ≠ .scratch_buf := fun h => ha (h ▸ by decide)
          exact (ArrVals.get_set_ne (a := .scratch_buf) (b := a) vs hne scr').symm
      rw [hov] at hm_pack
      have htmp_eq : (vs.set .scratch_buf scr').tmp_lits = vs.tmp_lits :=
        ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) scr'
      exact hk _ m' htmp_eq hok' hm_pack

private theorem ev_add_bin_tail_wp (Γ : Env)
    {hp : BitVec 64} {h1 : FullHdr} {r1 : BitVec 64} {ch_in : Arg Val .bool}
    {R_tail : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jg1 : Cont [.bool]}
    (hm : (Eq (h1.At hp) ⋆ R_tail) m1)
    (h_oom : ∀ m', (Eq (((h1.set_oom 1#64).set_ant_sz 1#64).At hp) ⋆ R_tail) m' →
      Jg1 (ch_in.val, ()) m')
    (h_dp : ∀ Jg2 : Cont [.bool], (∀ ch'' mj, Jg1 (ch'', ()) mj → Jg2 (ch'', ()) mj) →
      wp Γ Q X (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool])
        (.var hp, ()) fun (rp, ()) =>
        .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ()))) m1)
    (h_else : Jg1 (ch_in.val, ()) m1) :
    wp Γ Q X (evCmp64 .eq (.var r1) (.imm 2) fun v2 => .jnz (.var v2) (
      evL2 (.add i64) (.var hp) (.imm 760) fun vo => .store (t := i64) (.imm 1) (.var vo) (
      evL2 (.add i64) (.var hp) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
      .jump Jg1 (ch_in, ()) )) ) (
      .group (sig := [[.bool]]) (fun (_Jg2, ()) =>
        .cons (fun (ch'', ()) => .jump Jg1 (.var ch'', ())) .nil) fun (Jg2, ()) =>
      evCmp64 .eq (.var r1) (.imm 1) fun v1 => .jnz (.var v1) (
      .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var hp, ()) fun (rp, ()) =>
      .jnz (.var rp) (.jump Jg2 (.imm true, ())) (.ret (.imm 2, ())) ) (
      .jump Jg2 (ch_in, ()) ) )) m1 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_new hm_new
        exact h_oom m_new hm_new
    · ftactic =>
        refine wp_join_group (ts := [.bool]) (fun (ch'', ()) mj => Jg1 (ch'', ()) mj) ?_ ?_
        · rintro _ ⟨ch'', ⟨⟩⟩ mj h
          dsimp only [Blocks.get]; exact h
        · intro Jg2 hJg2
          sym =>
            fsteps_nogrp
            · ftactic => exact h_dp Jg2 (fun ch'' mj h => hJg2 (ch'', ()) mj h)
            · ftactic => exact h_else

private theorem ev_add_bin_step_wp (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {imm : BitVec 32} {ch_in : Arg Val .bool}
    {k : Bool → Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (himm_lt : imm.toNat < vs.tmp_lits.length)
    (_hlhs : lhs.toNat < 2 * h0.cur_vars.toNat)
    (_hbi : (vs.tmp_lits[imm.toNat]'himm_lt).toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[imm.toNat]'himm_lt).toNat]))
    (himm_bv : (BitVec.signExtend 64 imm).toNat = imm.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ chg' h' vs' m', (chg' = true ∨ chg' = ch_in.val) →
      vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X (k chg') m') :
    wp Γ Q X (evAddBinStepExpr hp h.tmp_lits lhs imm ch_in k) m := by
  unfold evAddBinStepExpr
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have himm_lt' : (BitVec.signExtend 64 imm).toNat < vs.tmp_lits.length := by
    rw [himm_bv]; exact himm_lt
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm
  clear hm
  change (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) vs ⋆ R)) m at hm_tl
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_p0 := ev_pack_single_heap (a := .tmp_lits) (by decide)
        (by simpa only [arrset_simp] using hm_tl)
      clear hm_tl
      have hm_ab := ev_carve_heap addBinArrs_sub_evalGate addBinArrs_nodup hm_p0
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddBin
      refine ⟨F0, F_cur, h, vs, _, cg_addBinOk_of_core hok.1.core.bounds
        (arrLensOk_mono addBinArrs_sub_evalGate hok.1.arr_lens) hok.1.core.witness
        hok.1.core.cur_level_zero,
        ⟨F_cur, h.arena_len.toNat, vs.arena, hok.1.core.witness.watches⟩,
        fun _ _ => by simpa [himm_bv] using hent, hm_ab, ?_⟩
      intro r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs_ab m_ab h_ab
        hpost hm_ab'
      have hok_ab := evCoreOk_add_bin hok hpost
      let vs_m := cgOverlay addBinArrs vs_ab vs
      have hm_m : EvHeap h_ab hp vs_m R m_ab :=
        ev_overlay_heap addBinArrs_sub_evalGate addBinArrs_nodup rfl hm_ab'
      have htmp_m : vs_m.tmp_lits = vs.tmp_lits := cgOverlay_not_mem (a := .tmp_lits) (by decide)
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ2 h_ab vs_m m_ab hok_ab (hpost.on_20 hc).1 hm_m
        · ftactic =>
            refine wp_join_group (ts := [.bool])
              (fun (chg', ()) m_g => (chg' = true ∨ chg' = ch_in.val) ∧
                ∃ h_g vs_g, vs_g.tmp_lits = vs.tmp_lits ∧
                  EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
                    h0 h_g vs0 vs_g ∧ EvHeap h_g hp vs_g R m_g)
              (fun _ ⟨chg', _⟩ m_g ⟨hc', h_g, vs_g, htm_g, hok_g, hm_g⟩ =>
                hk chg' h_g vs_g m_g hc' htm_g hok_g hm_g) ?_
            intro Jg1 hJg1
            dsimp only
            refine ev_add_bin_tail_wp Γ (R_tail := ArrSet h_ab congEvalGateArrs vs_m ⋆ R)
              (by framecalc using hm_m) ?_ ?_ ?_
            · intro m' hm'
              have hm_oom : EvHeap ((h_ab.set_oom 1#64).set_ant_sz 1#64) hp vs_m R m' := by
                dsimp only [EvHeap]
                rw [← ArrSet.congr_hdr (as := congEvalGateArrs) (vs := vs_m)
                  (rfl : h_ab.CfgEq ((h_ab.set_oom 1#64).set_ant_sz 1#64))]
                framecalc using hm'
              exact hJg1 (ch_in.val, ()) m' ⟨Or.inr rfl, _, vs_m, htmp_m,
                evCoreOk_oom_antsz hok_ab, hm_oom⟩
            · intro Jg2 hJg2
              have hm_dp := ev_carve_heap densePropArrs_sub_evalGate densePropArrs_nodup hm_m
              refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hDenseProp
              refine ⟨h_ab, F0, F_cur, vs_m, _, hok_ab.1.core.bounds,
                arrLensOk_mono densePropArrs_sub_evalGate hok_ab.1.arr_lens,
                hok_ab.1.core.witness.toLevel0 hok_ab.1.core.cur_level_zero,
                hok_ab.1.core.nodup, hok_ab.1.core.dense_nonzero, hm_dp, ?_⟩
              intro ok_dp h_dp vs_dp m_dp hd_dp hdb_dp hlen_dp hlw_dp hnd_dp hte_dp _ hno hm_dp'
              have hok_dp := evCoreOk_dense_prop hok_ab hd_dp hdb_dp hlen_dp hlw_dp hnd_dp hte_dp
              let vs_dp_m := cgOverlay densePropArrs vs_dp vs_m
              have hm_dp_pack := ev_overlay_heap densePropArrs_sub_evalGate
                densePropArrs_nodup hd_dp.hdr.cfg hm_dp'
              have htmp_dp : vs_dp_m.tmp_lits = vs.tmp_lits :=
                (cgOverlay_not_mem (a := .tmp_lits) (by decide)).trans htmp_m
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨Or.inl rfl, h_dp, vs_dp_m, htmp_dp, hok_dp, hm_dp_pack⟩
                · ftactic => exact hQ2 h_dp vs_dp_m m_dp hok_dp (hno hc).1 hm_dp_pack
            · exact hJg1 (ch_in.val, ()) m_ab ⟨Or.inr rfl, h_ab, vs_m, htmp_m, hok_ab, hm_m⟩

private theorem ev_add_bin_tail_void_wp (Γ : Env)
    {hp : BitVec 64} {h1 : FullHdr} {r1 : BitVec 64}
    {R_tail : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jg1 : Cont []}
    (hm : (Eq (h1.At hp) ⋆ R_tail) m1)
    (h_oom : ∀ m', (Eq (((h1.set_oom 1#64).set_ant_sz 1#64).At hp) ⋆ R_tail) m' → Jg1 () m')
    (h_dp : wp Γ Q X (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool])
      (.var hp, ()) fun (rp, ()) => .jnz (.var rp) (.jump Jg1 ()) (.ret (.imm 2, ()))) m1)
    (h_else : Jg1 () m1) :
    wp Γ Q X (evCmp64 .eq (.var r1) (.imm 2) fun v2 => .jnz (.var v2) (
      evL2 (.add i64) (.var hp) (.imm 760) fun vo => .store (t := i64) (.imm 1) (.var vo) (
      evL2 (.add i64) (.var hp) (.imm 1136) fun va => .store (t := i64) (.imm 1) (.var va) (
      .jump Jg1 () )) ) (
      evCmp64 .eq (.var r1) (.imm 1) fun v1 => .jnz (.var v1) (
      .call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (.var hp, ()) fun (rp, ()) =>
      .jnz (.var rp) (.jump Jg1 ()) (.ret (.imm 2, ())) ) (
      .jump Jg1 () ) )) m1 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_new hm_new
        exact h_oom m_new hm_new
    · ftactic => exact h_dp
    · ftactic => exact h_else

private theorem ev_add_bin_step_void_wp (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {imm : BitVec 32}
    {k : Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (himm_lt : imm.toNat < vs.tmp_lits.length)
    (_hlhs : lhs.toNat < 2 * h0.cur_vars.toNat)
    (_hbi : (vs.tmp_lits[imm.toNat]'himm_lt).toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[imm.toNat]'himm_lt).toNat]))
    (himm_bv : (BitVec.signExtend 64 imm).toNat = imm.toNat)
    (hm : EvHeap h hp vs R m)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hk : ∀ h' vs' m', vs'.tmp_lits = vs.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (evAddBinStepVoidExpr hp h.tmp_lits lhs imm k) m := by
  unfold evAddBinStepVoidExpr
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have himm_lt' : (BitVec.signExtend 64 imm).toNat < vs.tmp_lits.length := by
    rw [himm_bv]; exact himm_lt
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm
  clear hm
  change (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    (ArrSet h (congEvalGateArrs.filter (· ≠ .tmp_lits)) vs ⋆ R)) m at hm_tl
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_p0 := ev_pack_single_heap (a := .tmp_lits) (by decide)
        (by simpa only [arrset_simp] using hm_tl)
      clear hm_tl
      have hm_ab := ev_carve_heap addBinArrs_sub_evalGate addBinArrs_nodup hm_p0
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddBin
      refine ⟨F0, F_cur, h, vs, _, cg_addBinOk_of_core hok.1.core.bounds
        (arrLensOk_mono addBinArrs_sub_evalGate hok.1.arr_lens) hok.1.core.witness
        hok.1.core.cur_level_zero,
        ⟨F_cur, h.arena_len.toNat, vs.arena, hok.1.core.witness.watches⟩,
        fun _ _ => by simpa [himm_bv] using hent, hm_ab, ?_⟩
      intro r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs_ab m_ab h_ab
        hpost hm_ab'
      have hok_ab := evCoreOk_add_bin hok hpost
      let vs_m := cgOverlay addBinArrs vs_ab vs
      have hm_m : EvHeap h_ab hp vs_m R m_ab :=
        ev_overlay_heap addBinArrs_sub_evalGate addBinArrs_nodup rfl hm_ab'
      have htmp_m : vs_m.tmp_lits = vs.tmp_lits := cgOverlay_not_mem (a := .tmp_lits) (by decide)
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ2 h_ab vs_m m_ab hok_ab (hpost.on_20 hc).1 hm_m
        · ftactic =>
            refine wp_join_group (ts := [])
              (fun () m_g => ∃ h_g vs_g, vs_g.tmp_lits = vs.tmp_lits ∧
                EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
                  h0 h_g vs0 vs_g ∧ EvHeap h_g hp vs_g R m_g)
              (fun _ () m_g ⟨h_g, vs_g, htm_g, hok_g, hm_g⟩ => by
                simp only [Blocks.get]; exact hk h_g vs_g m_g htm_g hok_g hm_g) ?_
            intro Jg1 hJg1
            dsimp only
            refine ev_add_bin_tail_void_wp Γ (R_tail := ArrSet h_ab congEvalGateArrs vs_m ⋆ R)
              (by framecalc using hm_m) ?_ ?_ ?_
            · intro m' hm'
              have hm_oom : EvHeap ((h_ab.set_oom 1#64).set_ant_sz 1#64) hp vs_m R m' := by
                dsimp only [EvHeap]
                rw [← ArrSet.congr_hdr (as := congEvalGateArrs) (vs := vs_m)
                  (rfl : h_ab.CfgEq ((h_ab.set_oom 1#64).set_ant_sz 1#64))]
                framecalc using hm'
              exact hJg1 () m' ⟨_, vs_m, htmp_m, evCoreOk_oom_antsz hok_ab, hm_oom⟩
            · have hm_dp := ev_carve_heap densePropArrs_sub_evalGate densePropArrs_nodup hm_m
              refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hDenseProp
              refine ⟨h_ab, F0, F_cur, vs_m, _, hok_ab.1.core.bounds,
                arrLensOk_mono densePropArrs_sub_evalGate hok_ab.1.arr_lens,
                hok_ab.1.core.witness.toLevel0 hok_ab.1.core.cur_level_zero,
                hok_ab.1.core.nodup, hok_ab.1.core.dense_nonzero, hm_dp, ?_⟩
              intro ok_dp h_dp vs_dp m_dp hd_dp hdb_dp hlen_dp hlw_dp hnd_dp hte_dp _ hno hm_dp'
              have hok_dp := evCoreOk_dense_prop hok_ab hd_dp hdb_dp hlen_dp hlw_dp hnd_dp hte_dp
              let vs_dp_m := cgOverlay densePropArrs vs_dp vs_m
              have hm_dp_pack := ev_overlay_heap densePropArrs_sub_evalGate
                densePropArrs_nodup hd_dp.hdr.cfg hm_dp'
              have htmp_dp : vs_dp_m.tmp_lits = vs.tmp_lits :=
                (cgOverlay_not_mem (a := .tmp_lits) (by decide)).trans htmp_m
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨h_dp, vs_dp_m, htmp_dp, hok_dp, hm_dp_pack⟩
                · ftactic => exact hQ2 h_dp vs_dp_m m_dp hok_dp (hno hc).1 hm_dp_pack
            · exact hJg1 () m_ab ⟨h_ab, vs_m, htmp_m, hok_ab, hm_m⟩

public theorem ev_finish_wp (Γ : Env)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g : BitVec 64} {m : Mem 64}
    {lhs : BitVec 32} {is_rehash ite_rw_and chg keep : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hgn : g.toNat = g_n)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hbin : keep = true → ite_rw_and = true → is_rehash = false →
      lhs.toNat < 2 * h0.cur_vars.toNat ∧ 2 ≤ h.max_vars.toNat ∧
      (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[0]?.getD 0#32).toNat]) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[1]?.getD 0#32).toNat]))
    (hm : EvHeap h hp vs R m)
    (hQ : ∀ (r : BitVec 64) h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evFinishExpr hp g h.scratch_buf h.tmp_lits lhs is_rehash ite_rw_and chg keep) m := by
  subst hgn
  unfold evFinishExpr
  have hsc_lt := hok.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc_lt
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  have hgat := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat with ⟨_, m', _, _, hm1_g, _, hbd_g, _, _, _, _, _, _, _, _⟩
  have hctrl_lt : ctrl_off < h.scratch_cap.toNat := hok.2.2.2.2.2.2.2.1.2.1
  have hgl_cap : g_len ≤ ctrl_off := hok.2.2.2.2.2.2.2.1.2.2.2.1
  have hbd_2 : g.toNat + 2 ≤ g_len := by
    have := congGateAt_end_le (congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1); omega
  let P537 : Tup Val [.bool] → Mem 64 → Prop :=
    fun (p537, ()) mf => ∃ hf vsf,
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hf vs0 vsf ∧ EvHeap hf hp vsf R mf
  refine wp_join_group (ts := [.bool]) P537 (fun _ ⟨p537, _⟩ mf ⟨hf, vsf, hokf, hmf⟩ => by
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have huns := cg_unsat_of_inconsistent hokf.1.core.witness hc
          exact hQ 2#64 hf vsf mf hokf (fun _ => trivial) (fun _ => huns) hmf
      · ftactic =>
          refine wp_join_group (ts := [i64])
            (fun (b1, ()) mc => b1 = (if p537 then 1#64 else 0#64) ∧ mc = mf)
            (fun _ ⟨b1, _⟩ mc ⟨hb1, hmc⟩ => by
              subst hb1 hmc
              dsimp only [Blocks.get]
              refine wp_join_group (ts := [i64])
                (fun (b4, ()) md => b4 = (if keep then 4#64 else 0#64) ∧ md = mc)
                (fun _ ⟨b4, _⟩ md ⟨hb4, hmd⟩ => by
                  subst hb4 hmd
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have h0_and : (((if p537 then 1#64 else 0#64) |||
                          (if keep then 4#64 else 0#64)) &&& 2#64) = 0#64 := by
                        cases p537 <;> cases keep <;> decide
                      exact hQ _ hf vsf md hokf (fun _ => trivial) (fun h => absurd h0_and h)
                        hmf)
                (fun _ _ => by
                  cases keep <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)))
            (fun _ _ => by
              cases p537 <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩))) ?_
  intro J537 hJ537
  have hQ2_f : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' :=
    fun h' vs' m' hok' huns hm' =>
      hQ 2#64 h' vs' m' hok' (fun _ => trivial) (fun _ => huns) hm'
  cases keep
  · sym =>
      fsteps_nogrp
      ftactic =>
        have hscr_arr : (g + 1#64).toNat < vs.scratch_buf.length := by bv_alg
        have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
        clear hm
        change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m at hm_sc
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_new _ _ _ hm_new
            have hidx_eq : (g + 1#64).toNat = g.toNat + 1 := by bv_alg
            have hidx_lt : g.toNat + 1 < vs.scratch_buf.length := by omega
            have hm_w : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
                (vs.scratch_buf.set (g.toNat + 1)
                  (vs.scratch_buf[(g + 1#64).toNat]'hscr_arr ||| 67108864#32)) ⋆
                (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m_new := by
              rw [← hidx_eq]; framecalc using hm_new
            let mv := vs.scratch_buf[(g + 1#64).toNat]'hscr_arr
            have hmv_get : vs.scratch_buf[g.toNat + 1]? = some mv := by
              change vs.scratch_buf[g.toNat + 1]? = some (vs.scratch_buf[(g + 1#64).toNat]'hscr_arr)
              rw [← hidx_eq, List.getElem?_eq_getElem hscr_arr]
            let scr' := vs.scratch_buf.set (g.toNat + 1) (mv ||| 67108864#32)
            have hm_pack : EvHeap h hp (vs.set .scratch_buf scr') R m_new :=
              ev_set_single_heap (a := .scratch_buf) (by decide) rfl (v := scr') (by
                change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
                  ((vs.set .scratch_buf scr').get .scratch_buf) ⋆
                  (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m_new
                rw [ArrVals.get_set_self vs .scratch_buf scr']; exact hm_w)
            have hok' := evCoreOk_set_garb (mword := mv) hok hmv_get
            exact ⟨h, vs.set .scratch_buf scr', hok', hm_pack⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [.bool]) P537
          (fun _ ⟨p538, _⟩ mf hm_f => by dsimp only [Blocks.get]; exact hJ537 (p538, ()) mf hm_f)
          fun J538 hJ538 => by
            cases ite_rw_and
            · sym =>
                fsteps_nogrp
                ftactic => exact ⟨h, vs, hok, hm⟩
            · cases is_rehash
              · obtain ⟨hlhs, hmv2, hb0, hb1, he0, he1⟩ := hbin rfl rfl rfl
                have htl_len : vs.tmp_lits.length = h.max_vars.toNat :=
                  hok.1.arr_lens .tmp_lits (by decide)
                have h0_tl : 0 < vs.tmp_lits.length := by omega
                have h1_tl : 1 < vs.tmp_lits.length := by omega
                have hb0' : (vs.tmp_lits[0]'h0_tl).toNat < 2 * h0.cur_vars.toNat := by
                  simpa [List.getElem?_eq_getElem h0_tl] using hb0
                have hb1' : (vs.tmp_lits[1]'h1_tl).toNat < 2 * h0.cur_vars.toNat := by
                  simpa [List.getElem?_eq_getElem h1_tl] using hb1
                have he0' : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[0]'h0_tl).toNat]) := by
                  simpa [List.getElem?_eq_getElem h0_tl] using he0
                have he1' : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [(lhs ^^^ 1#32).toNat, (vs.tmp_lits[1]'h1_tl).toNat]) := by
                  simpa [List.getElem?_eq_getElem h1_tl] using he1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ev_add_bin_step_wp Γ hAddBin hDenseProp hok h0_tl hlhs hb0' he0'
                      rfl hm hQ2_f fun chg1 h1 vs1 m1 _ htm1 hok1 hm1 => ?_
                    have htl1 : vs1.tmp_lits = vs.tmp_lits := htm1
                    have h1_tl1 : 1 < vs1.tmp_lits.length := by rw [htl1]; exact h1_tl
                    have hb1_1 : (vs1.tmp_lits[1]'h1_tl1).toNat < 2 * h0.cur_vars.toNat := by
                      simpa [htl1] using hb1'
                    have he1_1 : (cnfOfClauses F_cur).EntailsClause (cnfClause
                        [(lhs ^^^ 1#32).toNat, (vs1.tmp_lits[1]'h1_tl1).toNat]) := by
                      simpa [htl1] using he1'
                    have htm_eq : h1.tmp_lits = h.tmp_lits :=
                      (congrArg FullHdrCfg.tmp_lits hok1.1.hdr.cfg).trans
                        (congrArg FullHdrCfg.tmp_lits hok.1.hdr.cfg).symm
                    rw [← htm_eq]
                    refine ev_add_bin_step_wp Γ hAddBin hDenseProp hok1 h1_tl1 hlhs hb1_1 he1_1
                      rfl hm1 hQ2_f fun chg2 h2 vs2 m2 _ _ hok2 hm2 => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨h2, vs2, hok2, hm2⟩
              · sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨h, vs, hok, hm⟩

public theorem ev_subst_else_if_wp (Γ : Env) {m : Mem 64} {r mode dst : BitVec 32}
    {J : Cont [i32]} {Q : Post [i64]} {X : XPost}
    (hJ : J ((if r = mode then dst else if r = mode ^^^ 1#32 then dst ^^^ 1#32 else r), ()) m) :
    wp Γ Q X (evSubstElseIfExpr r mode dst J) m := by
  unfold evSubstElseIfExpr
  sym =>
    fsteps_nogrp
    · ftactic => rwa [ite_eq_left hc] at hJ
    · ftactic =>
        have hne1 : r ≠ mode := hc
        refine wp_join_group (ts := [i32])
          (fun (x, ()) mj => mj = m ∧ x = if r = mode ^^^ 1#32 then dst ^^^ 1#32 else r)
          (fun _ ⟨x, _⟩ mj ⟨rfl, hx⟩ => by
            rw [Blocks.get_here]; subst hx; dsimp only [wp, vals]
            rwa [ite_eq_right hne1] at hJ) ?_
        intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc' : r = mode ^^^ 1#32 := hc
              exact ⟨rfl, by rw [ite_eq_left hc']; rfl⟩
          · ftactic =>
              have hc' : r ≠ mode ^^^ 1#32 := hc
              exact ⟨rfl, by rw [ite_eq_right hc']⟩

public theorem ev_subst_is_simp_wp (Γ : Env) {m : Mem 64} {is_simp : Bool}
    {r mode dst : BitVec 32} {J : Cont [i32]} {Q : Post [i64]} {X : XPost}
    (hJ : J ((if is_simp = false ∧ r = mode then dst
              else if is_simp = false ∧ r = mode ^^^ 1#32 then dst ^^^ 1#32 else r), ()) m) :
    wp Γ Q X (evSubstIsSimpExpr is_simp r mode dst J) m := by
  unfold evSubstIsSimpExpr
  cases is_simp
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i32])
          (fun (x, ()) mj => mj = m ∧
            x = if r = mode then dst else if r = mode ^^^ 1#32 then dst ^^^ 1#32 else r)
          (fun _ ⟨x, _⟩ mj ⟨rfl, hx⟩ => by
            rw [Blocks.get_here]; subst hx; dsimp only [wp, vals]; simpa using hJ) ?_
        intro J1 hJ1
        exact ev_subst_else_if_wp Γ (hJ1 _ m ⟨rfl, rfl⟩)
  · sym =>
      fsteps_nogrp

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
