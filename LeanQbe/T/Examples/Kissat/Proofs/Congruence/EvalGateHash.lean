/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# Congruence Hash-Table Probe, Match & Equivalence-Fold WP (`EvalGateHash`)

Proves `ev_hash_wp` for `evHashExpr` (the `ht_sz`-probe hash-table lookup, lazy-tombstone
cleanup on `CONG_GARB_FLAG`, AND/XOR/ITE structural matching, `ite_rw_and` binary clause
emission, `eval_equiv` folding, and hash-slot insertion block of
`kissat_congruence_eval_gate`). Zero `FullMem`, zero `Proof.*`, zero `public section`.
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

private theorem ev_pack_match_and {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congMatchAndArrs)) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .repr repr').set .lit_mark lm') R m := by
  have h1 := ev_overlay_heap congMatchAndArrs_sub_evalGate congMatchAndArrs_nodup rfl hm
  dsimp only [EvHeap] at h1 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') vs) =
      ArrSet h congEvalGateArrs ((vs.set .repr repr').set .lit_mark lm') :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ congMatchAndArrs
      · exact cgOverlay_mem ha
      · have hnr : a ≠ .repr := fun he => ha (he ▸ by decide)
        have hnl : a ≠ .lit_mark := fun he => ha (he ▸ by decide)
        rw [cgOverlay_not_mem ha, ArrVals.get_set_ne _ hnl lm', ArrVals.get_set_ne _ hnr repr']
  rwa [heq] at h1

private theorem ev_pack_match_xor {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' mclr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congMatchXorArrs)) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .repr repr').set .min_clr mclr') R m := by
  have h1 := ev_overlay_heap congMatchXorArrs_sub_evalGate congMatchXorArrs_nodup rfl hm
  dsimp only [EvHeap] at h1 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') vs) =
      ArrSet h congEvalGateArrs ((vs.set .repr repr').set .min_clr mclr') :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ congMatchXorArrs
      · exact cgOverlay_mem ha
      · have hnr : a ≠ .repr := fun he => ha (he ▸ by decide)
        have hnm : a ≠ .min_clr := fun he => ha (he ▸ by decide)
        rw [cgOverlay_not_mem ha, ArrVals.get_set_ne _ hnm mclr', ArrVals.get_set_ne _ hnr repr']
  rwa [heq] at h1

private theorem ev_and2_entails_bin {F_cur : List (List Nat)} {lhs' a0 a1 b : BitVec 32}
    (hand : ∀ α, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat = (evalLitVal α a0.toNat && evalLitVal α a1.toNat))
    (hb : b = a0 ∨ b = a1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs' ^^^ 1#32).toNat, b.toNat]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have h := hand α hα
  cases hl : evalLitVal α lhs'.toNat
  · exact ⟨(lhs' ^^^ 1#32).toNat, List.mem_cons_self .., by
      rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hl]; rfl⟩
  · cases h0 : evalLitVal α a0.toNat <;> cases h1 : evalLitVal α a1.toNat <;>
      rw [hl, h0, h1] at h
    · cases h
    · cases h
    · cases h
    · rcases hb with rfl | rfl
      · exact ⟨b.toNat, by simp, h0⟩
      · exact ⟨b.toNat, by simp, h1⟩

private theorem evCoreOk_set_ht_keep {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat} {gv : BitVec 32}
    (hslot : slot < ht_sz)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hgat : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len gv.toNat)
    (hin_gv : CongGateInSeq vs.scratch_buf g_len gv.toNat 0) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) gv)) := by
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
  have hgn_bd : g_n + 2 ≤ g_len := by have := congGateAt_end_le hgat_n; omega
  let scr' := vs.scratch_buf.set (ht_off + slot) gv
  let vs' := vs.set .scratch_buf scr'
  have hlay_out : CongCtrlLayout h scr' g_len ctrl_off o b t i q ht_off ht_sz :=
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
  have hlen' : ArrLensOk h congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs
      rw [show (vs.set .scratch_buf scr').get .scratch_buf = scr' from
        ArrVals.get_set_self vs .scratch_buf scr']
      exact show scr'.length = h.scratch_cap.toNat by simp [scr', hlen]
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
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
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]
    exact hst.glue_used23_eq
  have hsb_vs' : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  refine ⟨⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩, hmk',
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

private theorem ev_hash_matched_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hm0 hm_m : FullHdr} {vs0 vs_m : ArrVals} {hp ctrl64 : BitVec 64} {mm : Mem 64}
    {next_ep htag' harity lhs' mlhs : BitVec 32} {tmp0 : List (BitVec 32)}
    {chg_in ite_rw_and : Bool}
    {J548 : Cont [.bool, .bool, i64, i64, .bool, i64]}
    {slot probes tomb : BitVec 64} {seen_self : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat)
    (hml_lt : mlhs.toNat < 2 * h0.cur_vars.toNat)
    (hl_eqv : LitEquiv (cnfOfClauses F_cur) lhs'.toNat mlhs.toNat)
    (hhar_cv : harity.toNat ≤ h0.cur_vars.toNat)
    (htmp_lt : ∀ k < harity.toNat, (tmp0[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hgat0 : htag' = 0#32 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        (List.range harity.toNat).all fun k => evalLitVal α (tmp0[k]?.getD 0#32).toNat)
    (hite_bin : ite_rw_and = true → htag' = 0#32 ∧ harity = 2#32)
    (hcfgm : hm_m.CfgEq hm0) (htm_m : vs_m.tmp_lits = tmp0)
    (hokm : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hm_m vs0 vs_m)
    (hmm : EvHeap hm_m hp vs_m R mm)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ548 : ∀ ch_o h' vs' m', vs'.tmp_lits = tmp0 →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J548 (ch_o, false, slot, probes, seen_self, tomb, ()) m') :
    wp Γ Q X (
      .group (sig := [[]]) (fun (_J872, ()) => .cons (fun () =>
      evEquivExpr hp ctrl64 lhs' mlhs next_ep (.var chg_in) fun p974_0 =>
      .jump J548 (.var p974_0, (.imm false, (.var slot, (.var probes, (.var seen_self,
        (.var tomb, ()))))))) .nil) fun (J872, ()) =>
      .jnz (.var ite_rw_and) (
      evAddBinStepVoidExpr hp (hm0.tmp_lits) lhs' 0 (
      evAddBinStepVoidExpr hp (hm0.tmp_lits) lhs' 1 (.jump J872 ()) ) ) (
      .jump J872 () )) mm := by
  refine wp_join_group (ts := []) (fun () mj => ∃ hj vsj,
      vsj.tmp_lits = tmp0 ∧
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
        scr0 scr_in h0 hj vs0 vsj ∧ EvHeap hj hp vsj R mj)
    (fun _ () mj ⟨hj, vsj, htm_j, hokj, hmj⟩ => by
      simp only [Blocks.get]
      refine ev_equiv_wp Γ hEquiv hctrl hokj hlhs'_lt hml_lt hl_eqv hmj hQ2 ?_
      intro ch' h' vs' m' _ htm' hok' hm'
      sym =>
        fsteps_nogrp
        ftactic => exact hJ548 ch' h' vs' m' (htm'.trans htm_j) hok' hm')
    (fun _ _ => by
      cases ite_rw_and
      · sym =>
          fsteps_nogrp
          ftactic => exact ⟨hm_m, vs_m, htm_m, hokm, hmm⟩
      · obtain ⟨rfl, rfl⟩ := hite_bin rfl
        have htm0_eq : hm0.tmp_lits = hm_m.tmp_lits :=
          congrArg FullHdrCfg.tmp_lits hcfgm
        change hm0.tmp_lits = hm_m.tmp_lits at htm0_eq
        have htl_m : vs_m.tmp_lits.length = hm_m.max_vars.toNat :=
          hokm.1.arr_lens .tmp_lits (by decide)
        have h2_cv : 2 ≤ h0.cur_vars.toNat := hhar_cv
        have hcv_mn : hm_m.cur_vars.toNat = h0.cur_vars.toNat :=
          congrArg BitVec.toNat hokm.1.hdr.cur_vars
        have hle_m := hokm.1.core.bounds.cur_vars_le
        have h2_tl : 2 ≤ vs_m.tmp_lits.length := by rw [htl_m]; omega
        have h0_tl : (0#32 : BitVec 32).toNat < vs_m.tmp_lits.length := by
          rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega
        have h1_tl : (1#32 : BitVec 32).toNat < vs_m.tmp_lits.length := by
          rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
        have hb0_lt : (vs_m.tmp_lits[(0#32 : BitVec 32).toNat]'h0_tl).toNat <
            2 * h0.cur_vars.toNat := by
          have h := htmp_lt 0 (by decide)
          have h0' : 0 < tmp0.length := by rw [← htm_m]; exact h0_tl
          rw [List.getElem?_eq_getElem h0', Option.getD_some] at h
          simpa only [htm_m, show (0#32 : BitVec 32).toNat = 0 from rfl] using h
        have hb1_lt : (vs_m.tmp_lits[(1#32 : BitVec 32).toNat]'h1_tl).toNat <
            2 * h0.cur_vars.toNat := by
          have h := htmp_lt 1 (by decide)
          have h1' : 1 < tmp0.length := by rw [← htm_m]; exact h1_tl
          rw [List.getElem?_eq_getElem h1', Option.getD_some] at h
          simpa only [htm_m, show (1#32 : BitVec 32).toNat = 1 from rfl] using h
        have hand2 : ∀ α, (cnfOfClauses F_cur).Sat α →
            evalLitVal α lhs'.toNat =
              (evalLitVal α (tmp0[0]?.getD 0#32).toNat &&
               evalLitVal α (tmp0[1]?.getD 0#32).toNat) := by
          intro α hα; have h := hgat0 rfl α hα
          rw [show List.range (2#32 : BitVec 32).toNat = [0, 1] from rfl] at h
          simpa using h
        have h0_eq : vs_m.tmp_lits[(0#32 : BitVec 32).toNat]'h0_tl = tmp0[0]?.getD 0#32 := by
          have h0' : 0 < tmp0.length := by rw [← htm_m]; exact h0_tl
          rw [List.getElem?_eq_getElem h0', Option.getD_some]
          simp only [htm_m]; rfl
        have h1_eq : vs_m.tmp_lits[(1#32 : BitVec 32).toNat]'h1_tl = tmp0[1]?.getD 0#32 := by
          have h1' : 1 < tmp0.length := by rw [← htm_m]; exact h1_tl
          rw [List.getElem?_eq_getElem h1', Option.getD_some]
          simp only [htm_m]; rfl
        have hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause
            [(lhs' ^^^ 1#32).toNat, (vs_m.tmp_lits[(0#32 : BitVec 32).toNat]'h0_tl).toNat]) := by
          rw [h0_eq]; exact ev_and2_entails_bin hand2 (Or.inl rfl)
        have hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause
            [(lhs' ^^^ 1#32).toNat, (vs_m.tmp_lits[(1#32 : BitVec 32).toNat]'h1_tl).toNat]) := by
          rw [h1_eq]; exact ev_and2_entails_bin hand2 (Or.inr rfl)
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [htm0_eq]
            refine ev_add_bin_step_void_wp Γ hAddBin hDenseProp hokm h0_tl hlhs'_lt hb0_lt hent0 rfl
              hmm hQ2 fun h1 vs1 m1 htm1 hok1 hm1_mem => ?_
            have h1_tl1 : (1#32 : BitVec 32).toNat < vs1.tmp_lits.length := by
              rw [htm1]; exact h1_tl
            have hb1_1 : (vs1.tmp_lits[(1#32 : BitVec 32).toNat]'h1_tl1).toNat <
                2 * h0.cur_vars.toNat := by
              simpa only [htm1] using hb1_lt
            have hent1_1 : (cnfOfClauses F_cur).EntailsClause (cnfClause
                [(lhs' ^^^ 1#32).toNat,
                  (vs1.tmp_lits[(1#32 : BitVec 32).toNat]'h1_tl1).toNat]) := by
              simpa only [htm1] using hent1
            have htm1_eq : hm_m.tmp_lits = h1.tmp_lits :=
              (congrArg FullHdrCfg.tmp_lits hokm.1.hdr.cfg).trans
                (congrArg FullHdrCfg.tmp_lits hok1.1.hdr.cfg).symm
            change hm_m.tmp_lits = h1.tmp_lits at htm1_eq
            rw [htm1_eq]
            refine ev_add_bin_step_void_wp Γ hAddBin hDenseProp hok1 h1_tl1 hlhs'_lt hb1_1 hent1_1
              rfl hm1_mem hQ2 fun h2 vs2 m2 htm2 hok2 hm2_mem => ?_
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨h2, vs2, htm2.trans (htm1.trans htm_m), hok2, hm2_mem⟩)

private theorem ev_hash_match_body_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hm0 : FullHdr} {vs0 vsm0 : ArrVals} {hp ctrl64 ht_sz64 : BitVec 64} {m0 : Mem 64}
    {next_ep ent htag' harity lhs' emword elhs : BitVec 32} {tmp0 : List (BitVec 32)}
    {chg_in ite_rw_and : Bool}
    {J548 : Cont [.bool, .bool, i64, i64, .bool, i64]}
    {J549 : Cont [i64, i64, .bool, i64]}
    {slot probes tomb : BitVec 64} {seen_self : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hctrl : ctrl64.toNat = ctrl_off)
    (hg_sc : g_len ≤ hm0.scratch_cap.toNat)
    (he0 : vsm0.scratch_buf[ent.toNat]? = some elhs)
    (he1 : vsm0.scratch_buf[ent.toNat + 1]? = some emword)
    (hng : (emword &&& congGarbFlag) = 0#32)
    (hent_gate : CongGateAt maxA F_cur h0.cur_vars.toNat vsm0.scratch_buf g_len ent.toNat)
    (hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat)
    (hhar_cv : harity.toNat ≤ h0.cur_vars.toNat)
    (htmp_lt : ∀ k < harity.toNat, (tmp0[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hgat0 : htag' = 0#32 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        (List.range harity.toNat).all fun k => evalLitVal α (tmp0[k]?.getD 0#32).toNat)
    (hgat1 : htag' = 1#32 → harity.toNat ≤ 4 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat = xorEvalList α ((tmp0.take harity.toNat).map BitVec.toNat))
    (hgat2 : htag' = 2#32 → harity = 3#32 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        if evalLitVal α (tmp0[0]?.getD 0#32).toNat
        then evalLitVal α (tmp0[1]?.getD 0#32).toNat
        else evalLitVal α (tmp0[2]?.getD 0#32).toNat)
    (hite_bin : ite_rw_and = true → htag' = 0#32 ∧ harity = 2#32)
    (htmp_0 : vsm0.tmp_lits = tmp0)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hm0 vs0 vsm0)
    (hm0_mem : EvHeap hm0 hp vsm0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ548 : ∀ ch_o h' vs' m', vs'.tmp_lits = tmp0 →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J548 (ch_o, false, slot, probes, seen_self, tomb, ()) m')
    (hJ549 : ∀ h' vs' m', vs'.tmp_lits = tmp0 →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' →
      J549 ((slot + 1#64) &&& (ht_sz64 - 1#64), probes + 1#64, seen_self, tomb, ()) m') :
    wp Γ Q X (
      .group (sig := [[i32]]) (fun (_J666, ()) => .cons (fun (p666_0, ()) =>
      .group (sig := [[.bool, .bool]]) (fun (_J766, ()) => .cons (fun (_p0, (_p1, ())) =>
      evL2 (.add i64) (.var slot) (.imm 1) fun v866 =>
      evL2 (.sub i64) (.var ht_sz64) (.imm 1) fun v867 =>
      evL2 (.and i64) (.var v866) (.var v867) fun v868 =>
      evL2 (.add i64) (.var probes) (.imm 1) fun v869 =>
      .jump J549 (.var v868, (.var v869, (.var seen_self, (.var tomb, ())))) ) .nil)
        fun (J766, ()) =>
      evCmp32 .eq (.var p666_0) (.var htag') fun v767 => .jnz (.var v767) (
      evLd32 (hm0.scratch_buf) ent fun ld771 =>
      .group (sig := [[.bool, i32]]) (fun (_J772, ()) => .cons (fun (p772_0, (p772_1, ())) =>
      .jnz (.var p772_0) (
      .group (sig := [[]]) (fun (_J872, ()) => .cons (fun () =>
      evEquivExpr hp ctrl64 lhs' p772_1 next_ep (.var chg_in) fun p974_0 =>
      .jump J548 (.var p974_0, (.imm false, (.var slot, (.var probes, (.var seen_self,
        (.var tomb, ()))))))) .nil) fun (J872, ()) =>
      .jnz (.var ite_rw_and) (
      evAddBinStepVoidExpr hp (hm0.tmp_lits) lhs' 0 (
      evAddBinStepVoidExpr hp (hm0.tmp_lits) lhs' 1 (.jump J872 ()) ) ) (
      .jump J872 () ) ) ( .jump J766 (.var chg_in, (.imm true, ())) ) ) .nil)
        fun (J772, ()) =>
      evCmp32 .eq (.var htag') (.imm 0) fun v773 => .jnz (.var v773) (
      .call "kissat_congruence_match_and" (as := [i64, i32, i32, .bool]) (bs := [.bool])
        (.var hp, (.var ent, (.var harity, (.imm true, ())))) fun (r774, ()) =>
      .jump J772 (.var r774, (.var ld771, ())) ) (
      .group (sig := [[.bool, i32]]) (fun (_J774, ()) => .cons (fun (p774_0, (p774_1, ())) =>
      .jump J772 (.var p774_0, (.var p774_1, ())) ) .nil) fun (J774, ()) =>
      evCmp32 .eq (.var htag') (.imm 1) fun v775 => .jnz (.var v775) (
      .call "kissat_congruence_match_xor" (as := [i64, i32, i32, .bool]) (bs := [i32])
        (.var hp, (.var ent, (.var harity, (.imm true, ())))) fun (r776, ()) =>
      .group (sig := [[.bool, i32]]) (fun (_J777, ()) => .cons (fun (p777_0, (p777_1, ())) =>
      .jump J774 (.var p777_0, (.var p777_1, ())) ) .nil) fun (J777, ()) =>
      evCmp32 .ne (.var r776) (.imm 4294967295) fun v778 =>
      .jnz (.var v778) (.jump J777 (.imm true, (.var r776, ())))
        (.jump J777 (.imm false, (.var ld771, ()))) ) (
      .group (sig := [[.bool]]) (fun (_J776, ()) => .cons (fun (p776_0, ()) =>
      .jump J774 (.var p776_0, (.var ld771, ())) ) .nil) fun (J776, ()) =>
      evCmp32 .eq (.var htag') (.imm 2) fun v777 => .jnz (.var v777) (
      evL2 (.and i32) (.var emword) (.imm 255) fun v778 =>
      evCmp32 .eq (.var v778) (.imm 3) fun v779 => .jnz (.var v779) (
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (v780, ()) =>
      evL2 (.add i64) (.var v780) (.imm 2) fun v781 =>
      evL2 (.mul i64) (.var v781) (.imm 4) fun v782 =>
      evL2 (.add i64) (.var (hm0.scratch_buf)) (.var v782) fun v783 =>
      .load i32 (.var v783) fun ld784 =>
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (v785, ()) =>
      evL2 (.add i64) (.var v785) (.imm 3) fun v786 =>
      evL2 (.mul i64) (.var v786) (.imm 4) fun v787 =>
      evL2 (.add i64) (.var (hm0.scratch_buf)) (.var v787) fun v788 =>
      .load i32 (.var v788) fun ld789 =>
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (v790, ()) =>
      evL2 (.add i64) (.var v790) (.imm 4) fun v791 =>
      evL2 (.mul i64) (.var v791) (.imm 4) fun v792 =>
      evL2 (.add i64) (.var (hm0.scratch_buf)) (.var v792) fun v793 =>
      .load i32 (.var v793) fun ld794 =>
      .group (sig := [[.bool]]) (fun (_J795, ()) => .cons (fun (p795_0, ()) =>
      .jump J776 (.var p795_0, ())) .nil) fun (J795, ()) =>
      evLdK32 (hm0.tmp_lits) 0 fun ld799 => evCmp32 .eq (.var ld784) (.var ld799) fun v800 =>
      .jnz (.var v800) (
      evLdK32 (hm0.tmp_lits) 1 fun ld804 => evCmp32 .eq (.var ld789) (.var ld804) fun v805 =>
      .jnz (.var v805) (
      evLdK32 (hm0.tmp_lits) 2 fun ld809 => evCmp32 .eq (.var ld794) (.var ld809) fun v810 =>
      .jnz (.var v810) (.jump J795 (.imm true, ())) (.jump J795 (.imm false, ())) )
        (.jump J795 (.imm false, ())) ) (.jump J795 (.imm false, ())) )
        (.jump J776 (.imm false, ())) ) (.jump J776 (.imm false, ())) ) ) )
      ( .jump J766 (.var chg_in, (.imm true, ())) ) ) .nil) fun (J666, ()) =>
      evCmp32 .eq (.var (emword >>> 28#32)) (.imm 3) fun v667 =>
      .jnz (.var v667) (.jump J666 (.imm 0, ()))
        (.jump J666 (.var (emword >>> 28#32), ()))) m0 := by
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok0.1.hdr.cur_vars
  have hcv_le : hm0.cur_vars.toNat ≤ hm0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have hsc_len : vsm0.scratch_buf.length = hm0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htmp_len : vsm0.tmp_lits.length = hm0.max_vars.toNat :=
    hok0.1.arr_lens .tmp_lits (by decide)
  have hvals := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have ⟨elhs', mw, eff_a, hl0, hm1, helhs_lt, hbd, _, _, _, _, _, _, _, _⟩ := hent_gate
  have _hmw_eq : mw = emword := Option.some.inj (hm1.symm.trans he1)
  have _hel_eq : elhs' = elhs := Option.some.inj (hl0.symm.trans he0)
  rw [_hel_eq] at helhs_lt
  have he0_arr_n : ent.toNat < vsm0.scratch_buf.length :=
    (List.getElem?_eq_some_iff.mp he0).1
  have he0_idx : vsm0.scratch_buf[ent.toNat]'he0_arr_n = elhs :=
    Option.some.inj ((List.getElem?_eq_getElem he0_arr_n).symm.trans he0)
  let MatchP : Tup Val [.bool, i32] → Mem 64 → Prop :=
    fun (matched, mlhs, ()) mm => ∃ hm vs_m,
      hm.CfgEq hm0 ∧ vs_m.tmp_lits = tmp0 ∧
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hm vs0
        vs_m ∧
      (matched = true → mlhs.toNat < 2 * h0.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) lhs'.toNat mlhs.toNat) ∧
      EvHeap hm hp vs_m R mm
  refine wp_join_group (ts := [i32]) (fun (eg, ()) meg =>
      meg = m0 ∧ eg = if emword >>> 28 = 3#32 then 0#32 else emword >>> 28) ?_ ?_
  · rintro _ ⟨eg, _⟩ meg ⟨rfl, heg_eq⟩
    dsimp only [Blocks.get]
    refine wp_join_group (ts := [.bool, .bool])
      (fun _ mnxt => ∃ hn vsn, vsn.tmp_lits = tmp0 ∧
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hn vs0
          vsn ∧
        EvHeap hn hp vsn R mnxt)
      (fun _ ⟨_, _, _⟩ mnxt ⟨hn, vsn, htn, hokn, hmn⟩ => by
        sym =>
          fsteps_nogrp
          ftactic => exact hJ549 hn vsn mnxt htn hokn hmn)
      (fun J766 hJ766 => by
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hem_cases := ev_egtype_cases (heg_eq.symm.trans hc)
          have hm_scr := ev_carve_single_heap (a := .scratch_buf) (by decide) hm0_mem
          clear hm0_mem
          change (Eq (hm0.At hp) ⋆ array (t := i32) hm0.scratch_buf vsm0.scratch_buf ⋆
            (ArrSet hm0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsm0 ⋆ R)) meg at hm_scr
          sym =>
            fsteps_nogrp
            ftactic =>
              have hm_p0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
                (by simpa only [arrset_simp] using hm_scr)
              clear hm_scr
              refine wp_join_group MatchP ?_ ?_
              · rintro _ ⟨matched, mlhs, _⟩ mm ⟨hm_m, vs_m, hcfgm, htm_m, hokm, heqvm, hmm⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      obtain ⟨hml_lt, hl_eqv⟩ := heqvm hc
                      exact ev_hash_matched_wp Γ hEquiv hAddBin hDenseProp hctrl hlhs'_lt hml_lt
                        hl_eqv hhar_cv htmp_lt hgat0 hite_bin hcfgm htm_m hokm hmm hQ2 hJ548
                  · ftactic => exact ⟨hm_m, vs_m, htm_m, hokm, hmm⟩
              · intro J772 hJ772
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have htag0 : htag' = 0#32 := hc
                      have hm_sub := ev_carve_heap congMatchAndArrs_sub_evalGate
                        congMatchAndArrs_nodup hm_p0
                      clear hm_p0
                      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAndMatch
                      refine ⟨maxA, F_cur, hm0, vsm0, vsm0.scratch_buf, g_len, _, hmaxA,
                        hok0.1.core.bounds.max_vars_lt, hok0.1.core.bounds.cur_vars_le, hsc,
                        arrLensOk_mono congMatchAndArrs_sub_evalGate hok0.1.arr_lens, hvals,
                        hok0.2.1, hok0.1.repr_inv, hg_sc, (fun _ _ => rfl), hcv ▸ hent_gate,
                        (by rw [he1, Option.getD_some]; exact hem_cases.1 htag0),
                        (fun h => absurd h (by decide)),
                        (fun _ k hk => by rw [htmp_0, hcv]; exact htmp_lt k hk),
                        hcv ▸ hhar_cv, hm_sub, ?_⟩
                      intro ok_m repr_m lm_m mm vsm hrl hlm hmk hrepr hok_and hmm
                      have hm_pack := ev_pack_match_and hmm
                      have hokm := evCoreOk_and_match hok0 (by simpa using hrl)
                        (by simpa using hlm) hmk hrepr
                      clear hmm
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rw [he0_idx]
                          refine ⟨hm0, vsm, rfl, htmp_0, hokm, fun h => ⟨helhs_lt, ?_⟩, hm_pack⟩
                          exact ev_match_and_equiv (htmp_0 ▸ hgat0 htag0) he0 (hok_and h).2.2
                  · ftactic =>
                      refine wp_join_group MatchP
                        (fun _ ⟨b, l, _⟩ mf h => by
                          sym => fsteps_nogrp)
                        (fun _ hJ774 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have htag1 : htag' = 1#32 := hc
                                obtain ⟨_, hxor_s⟩ := hgat1 htag1
                                have hcv2 : 2 ≤ hm0.cur_vars.toNat := by
                                  obtain ⟨_, mw', _, _, hm1', _, _, _, _, _, _, _, _, _, hsem⟩ :=
                                    hent_gate
                                  have hmwe : mw' = emword := Option.some.inj (hm1'.symm.trans he1)
                                  rcases (hsem (by rw [hmwe]; exact hng)).2 with
                                    ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ | ⟨_, ha2, _⟩ | ⟨_, ha3, _⟩ <;>
                                    (rw [hcv]; omega)
                                have hm_sub := ev_carve_heap congMatchXorArrs_sub_evalGate
                                  congMatchXorArrs_nodup hm_p0
                                clear hm_p0
                                refine wp_call_of_spec _ _ ?_
                                dsimp only [vals, Arg.val]; apply hXorMatch
                                refine ⟨maxA, F_cur, hm0, vsm0, vsm0.scratch_buf, g_len, _, hmaxA,
                                  hok0.1.core.bounds.max_vars_lt, hok0.1.core.bounds.cur_vars_le,
                                  hsc, arrLensOk_mono congMatchXorArrs_sub_evalGate hok0.1.arr_lens,
                                  hvals, hok0.1.repr_inv, hcv2, hg_sc, (fun _ _ => rfl),
                                  hcv ▸ hent_gate,
                                  (by rw [he1, Option.getD_some]; exact hem_cases.2.1 htag1),
                                  (fun h => absurd h (by decide)), hcv ▸ hhar_cv,
                                  (fun k hk => by rw [htmp_0, hcv]; exact htmp_lt k hk), hm_sub, ?_⟩
                                intro ml repr_m mclr_m mm vsm hrl hmc hrepr hok_xor hmm
                                have hm_pack := ev_pack_match_xor hmm
                                have hokm := evCoreOk_xor_match hok0 (by simpa using hrl)
                                  (by simpa using hmc) hrepr
                                clear hmm
                                refine wp_join_group MatchP
                                  (fun _ ⟨b, l, _⟩ mf h => by
                                    sym => fsteps_nogrp)
                                  (fun _ _ => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          obtain ⟨_, _, hml_lt, hml_ev⟩ := hok_xor hc
                                          refine ⟨hm0, vsm, rfl, htmp_0, hokm,
                                            fun _ => ⟨hcv ▸ hml_lt, ?_⟩, hm_pack⟩
                                          exact ev_litEquiv_of_eval fun α hα => by
                                            rw [hxor_s α hα, hml_ev α hα, htmp_0]
                                      · ftactic =>
                                          rw [he0_idx]
                                          exact ⟨hm0, vsm, rfl, htmp_0, hokm,
                                            (fun h => by cases h), hm_pack⟩)
                            · ftactic =>
                                refine wp_join_group (ts := [.bool])
                                  (fun (b, ()) mf => MatchP (b, elhs, ()) mf)
                                  (fun _ ⟨b, _⟩ mf h => by
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => rw [he0_idx]; exact h)
                                  (fun _ hJ776 => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have htag2 : htag' = 2#32 := by assumption
                                          have hm_sc_t := ev_carve_heap
                                            (sub := [.scratch_buf, .tmp_lits]) (by decide)
                                            (by decide) hm_p0
                                          dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_sc_t
                                          rw [Std.ExtHashMap.sep_emp] at hm_sc_t
                                          obtain ⟨_, hite_s⟩ := hgat2 htag2
                                          have hite_e := ev_gate_tag2_ite (hcv ▸ hent_gate) he0 he1
                                            hng (hem_cases.2.2 htag2)
                                          have hbd5 : ent.toNat + 5 ≤ g_len := by
                                            obtain ⟨_, mw', _, _, hm1', _, hbd', hst', _⟩ :=
                                              hent_gate
                                            have hmwe : mw' = emword :=
                                              Option.some.inj (hm1'.symm.trans he1)
                                            rw [hmwe, hite_e.1] at hst'
                                            rw [hmwe] at hbd'
                                            omega
                                          have h2_sc : ent.toNat + 2 < vsm0.scratch_buf.length := by
                                            omega
                                          have h3_sc : ent.toNat + 3 < vsm0.scratch_buf.length := by
                                            omega
                                          have h4_sc : ent.toNat + 4 < vsm0.scratch_buf.length := by
                                            omega
                                          have h3_tmp : 3 ≤ tmp0.length := by
                                            have := hgat2 htag2
                                            have : harity.toNat = 3 := by rw [this.1]; decide
                                            rw [← htmp_0, htmp_len]; rw [hcv] at hcv_le; omega
                                          have h0_tl : (0#64 : BitVec 64).toNat <
                                              vsm0.tmp_lits.length := by
                                            rw [htmp_0, show (0#64 : BitVec 64).toNat = 0 from rfl]
                                            omega
                                          have h1_tl : (1#64 : BitVec 64).toNat <
                                              vsm0.tmp_lits.length := by
                                            rw [htmp_0, show (1#64 : BitVec 64).toNat = 1 from rfl]
                                            omega
                                          have h2_tl : (2#64 : BitVec 64).toNat <
                                              vsm0.tmp_lits.length := by
                                            rw [htmp_0, show (2#64 : BitVec 64).toNat = 2 from rfl]
                                            omega
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_group (ts := [.bool])
                                                (fun (mb, ()) mj => mj = meg ∧ (mb = true →
                                                  vsm0.scratch_buf[ent.toNat + 2]'h2_sc =
                                                    tmp0[0]'(by omega) ∧
                                                  vsm0.scratch_buf[ent.toNat + 3]'h3_sc =
                                                    tmp0[1]'(by omega) ∧
                                                  vsm0.scratch_buf[ent.toNat + 4]'h4_sc =
                                                    tmp0[2]'(by omega)))
                                                (fun _ ⟨mb, _⟩ mj ⟨hmj, hmb⟩ => by
                                                  subst mj
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine ⟨hm0, vsm0, rfl, htmp_0, hok0,
                                                        fun hbt => ⟨helhs_lt, ?_⟩, hm_p0⟩
                                                      obtain ⟨hc0, hc1, hc2⟩ := hmb hbt
                                                      have hs2 :
                                                          vsm0.scratch_buf[ent.toNat + 2]? =
                                                          some (tmp0[0]'(by omega)) := by
                                                        rw [List.getElem?_eq_getElem h2_sc]
                                                        exact congrArg some hc0
                                                      have hs3 :
                                                          vsm0.scratch_buf[ent.toNat + 3]? =
                                                          some (tmp0[1]'(by omega)) := by
                                                        rw [List.getElem?_eq_getElem h3_sc]
                                                        exact congrArg some hc1
                                                      have hs4 :
                                                          vsm0.scratch_buf[ent.toNat + 4]? =
                                                          some (tmp0[2]'(by omega)) := by
                                                        rw [List.getElem?_eq_getElem h4_sc]
                                                        exact congrArg some hc2
                                                      have hite_f' :
                                                          IteGateDef (cnfOfClauses F_cur)
                                                            elhs.toNat (tmp0[0]'(by omega)).toNat
                                                            (tmp0[1]'(by omega)).toNat
                                                            (tmp0[2]'(by omega)).toNat := by
                                                        have hi := hite_e.2
                                                        rwa [hs2, hs3, hs4, Option.getD_some,
                                                          Option.getD_some, Option.getD_some] at hi
                                                      exact ev_hash_ite_equiv h3_tmp hite_s
                                                        hite_f' rfl rfl rfl)
                                                (fun _ _ => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        rename_i hc0 hc1
                                                        exact ⟨rfl, fun _ =>
                                                          ⟨by simpa [htmp_0] using hc0,
                                                           by simpa [htmp_0] using hc1,
                                                           by simpa [htmp_0] using hc⟩⟩
                                                    · ftactic => exact ⟨rfl, fun h => by cases h⟩
                                                    · ftactic => exact ⟨rfl, fun h => by cases h⟩
                                                    · ftactic => exact ⟨rfl, fun h => by cases h⟩)
                                      · ftactic =>
                                          exact ⟨hm0, vsm0, rfl, htmp_0, hok0,
                                            (fun h => by cases h), hm_p0⟩
                                      · ftactic =>
                                          exact ⟨hm0, vsm0, rfl, htmp_0, hok0,
                                            (fun h => by cases h), hm_p0⟩))
      · ftactic => exact ⟨hm0, vsm0, htmp_0, hok0, hm0_mem⟩)
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h : emword >>> 28 = 3#32 := hc
          refine ⟨rfl, ?_⟩; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
      · ftactic =>
          have h : emword >>> 28 ≠ 3#32 := hc
          refine ⟨rfl, ?_⟩; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl

public theorem ev_hash_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals}
    {hp g ht_off64 ht_sz64 ctrl64 v436 : BitVec 64} {m0 : Mem 64}
    {next_ep lhs' htag' harity : BitVec 32}
    {need_hash changed' ite_rw_and : Bool} {J437 : Cont [.bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hht_pos : 0 < ht_sz) (hg_lt : g.toNat < g_len)
    (hg_ht : g_len ≤ ht_off) (hht_le : ht_off + ht_sz ≤ hi0.scratch_cap.toNat)
    (hht_o : ht_off64.toNat = ht_off) (hht_s : ht_sz64.toNat = ht_sz)
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hgate0 : need_hash = true →
      EvHashGateOk maxA F_cur h0.cur_vars.toNat htag' htag' harity lhs' vsi0.tmp_lits)
    (hite_bin : need_hash = true → ite_rw_and = true → htag' = 0#32 ∧ harity = 2#32)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ437 : ∀ ch_o keep_o h' vs' m', vs'.tmp_lits = vsi0.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J437 (ch_o, keep_o, ()) m') :
    wp Γ Q X (evHashExpr hp g ht_off64 ht_sz64 ctrl64 (hi0.scratch_buf) (hi0.tmp_lits)
      v436 next_ep lhs' htag' harity need_hash changed' ite_rw_and J437) m0 := by
  subst hht_o hht_s hctrl
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok0.1.hdr.cur_vars
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have htmp_len0 : vsi0.tmp_lits.length = hi0.max_vars.toNat :=
    hok0.1.arr_lens .tmp_lits (by decide)
  unfold evHashExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnh : need_hash = true := hc
        clear hc
        obtain ⟨hlhs'_lt, hhar_cv, _, _, htmp_lt, _, hgat0, hgat1, hgat2, _⟩ := hgate0 hnh
        have hhar_tmp : harity.toNat ≤ vsi0.tmp_lits.length := by
          rw [htmp_len0]; exact Nat.le_trans (hcv ▸ hhar_cv) hcv_le
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hc
              refine wp_loop_inv (ts := [i64, i32])
                (fun (_hv, ih_v, ()) mhv => mhv = m0 ∧ ih_v.toNat ≤ harity.toNat)
                (fun (_hv, ih_v, ()) _ => harity.toNat - ih_v.toNat)
                (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩)
                (fun _ ⟨hv, ih_v, ⟨⟩⟩ mhv ⟨hmhv, hih_le⟩ ih_hv => by
                  subst mhv
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hih_lt : ih_v.toNat < harity.toNat := by
                          simpa only [BitVec.ult] using hc
                        have hih_arr : (BitVec.setWidth 64 ih_v).toNat <
                            vsi0.tmp_lits.length := by bv_omega
                        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
                        change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi0.tmp_lits ⋆
                          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R))
                          m0 at hm_tl
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨rfl, by bv_omega⟩
                    · ftactic =>
                        refine wp_loop_break_group
                          (brkTs := [.bool, .bool, i64, i64, .bool, i64])
                          (lpTs := [i64, i64, .bool, i64])
                          (fun (ch_p, keep_p, _, _, _, _, ()) mp => ∃ hp' vsp,
                            vsp.tmp_lits = vsi0.tmp_lits ∧
                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
                              ht_off64.toNat ht_sz64.toNat scr0 scr_in h0 hp' vs0 vsp ∧
                            EvHeap hp' hp vsp R mp)
                          (fun remp (slot, probes, _, tomb, ()) mp => ∃ hp' vsp,
                            slot.toNat < ht_sz64.toNat ∧ probes.toNat ≤ ht_sz64.toNat ∧
                            remp = ht_sz64.toNat - probes.toNat ∧
                            (tomb ≠ 0xFFFFFFFFFFFFFFFF#64 → tomb.toNat < ht_sz64.toNat) ∧
                            hp'.CfgEq hi0 ∧ vsp.tmp_lits = vsi0.tmp_lits ∧
                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
                              ht_off64.toNat ht_sz64.toNat scr0 scr_in h0 hp' vs0 vsp ∧
                            EvHeap hp' hp vsp R mp)
                          (fun _ ⟨ch_p, keep_p, _, _, _, _, ⟨⟩⟩ mp ⟨hp', vsp, htm_p, hokp, hmp⟩ =>
                            by
                              sym =>
                                fsteps_nogrp
                                ftactic => exact hJ437 ch_p keep_p hp' vsp mp htm_p hokp hmp)
                          (fun Bp Lp remp ⟨slot, probes, seen_self, tomb, ⟨⟩⟩ mp hBp hLp
                              ⟨hp', vsp, hslot_lt, hpr_le, hrem, htomb_lt, hcfgp, htmp_p, hokp,
                                hmp⟩ => by
                            subst hrem
                            have hscrl_p : vsp.scratch_buf.length = hp'.scratch_cap.toNat :=
                              hokp.1.arr_lens .scratch_buf (by decide)
                            have hscp_eq : hp'.scratch_cap = hi0.scratch_cap :=
                              congrArg FullHdrCfg.scratch_cap hcfgp.symm
                            change hp'.scratch_cap = hi0.scratch_cap at hscp_eq
                            have hsc_p_eq : hp'.scratch_buf = hi0.scratch_buf :=
                              congrArg FullHdrCfg.scratch_buf hcfgp.symm
                            change hp'.scratch_buf = hi0.scratch_buf at hsc_p_eq
                            have htl_p_eq : hp'.tmp_lits = hi0.tmp_lits :=
                              congrArg FullHdrCfg.tmp_lits hcfgp.symm
                            change hp'.tmp_lits = hi0.tmp_lits at htl_p_eq
                            have hcv_p := hokp.1.hdr.cur_vars
                            have hseq_p := hokp.2.2.2.1
                            have hin_p := hokp.2.2.2.2.1
                            have hht_p := hokp.2.2.2.2.2.2.1
                            have hgat_gp := congGateSeqOk_at_of_inSeq hseq_p hin_p
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hpr_lt : probes.toNat < ht_sz64.toNat := by bv_omega
                                  have hhts_n : (ht_off64 + slot).toNat =
                                      ht_off64.toNat + slot.toNat := by bv_omega
                                  have hhts_arr : (ht_off64 + slot).toNat <
                                      vsp.scratch_buf.length := by rw [hscrl_p, hscp_eq]; omega
                                  let ent := vsp.scratch_buf[(ht_off64 + slot).toNat]'hhts_arr
                                  have hent_slot :
                                      vsp.scratch_buf[ht_off64.toNat + slot.toNat]?.getD
                                        0xFFFFFFFF#32 = ent := by
                                    rw [← hhts_n, List.getElem?_eq_getElem hhts_arr,
                                      Option.getD_some]
                                  have hm_scr := ev_carve_single_heap (a := .scratch_buf)
                                    (by decide) hmp
                                  clear hmp
                                  change (Eq (hp'.At hp) ⋆ array (t := i32) hp'.scratch_buf
                                    vsp.scratch_buf ⋆ (ArrSet hp'
                                      (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsp ⋆ R))
                                    mp at hm_scr
                                  rw [hsc_p_eq] at hm_scr
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        let pack0 : Unit → EvHeap hp' hp vsp R mp := fun () =>
                                          ev_pack_single_heap (a := .scratch_buf) (by decide)
                                            (by rw [← hsc_p_eq] at hm_scr
                                                simpa only [arrset_simp] using hm_scr)
                                        let InsP : Tup Val [] → Mem 64 → Prop :=
                                          fun () mins => ∃ h_ins vs_ins,
                                            vs_ins.tmp_lits = vsi0.tmp_lits ∧
                                            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat
                                              o b t i q ht_off64.toNat ht_sz64.toNat scr0 scr_in
                                              h0 h_ins vs0 vs_ins ∧
                                            EvHeap h_ins hp vs_ins R mins
                                        refine wp_join_group (ts := []) InsP
                                          (fun _ () mins h => by
                                            sym => fsteps_nogrp; ftactic => exact h)
                                          (fun _ _ => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨hp', vsp, htmp_p, hokp, pack0 ()⟩
                                              · ftactic =>
                                                  refine wp_join_group (ts := []) InsP
                                                    (fun _ () mins h => by sym => fsteps_nogrp)
                                                    (fun _ _ => by
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have htb_lt := htomb_lt hc
                                                            have htt_n : (ht_off64 + tomb).toNat =
                                                                ht_off64.toNat + tomb.toNat := by
                                                              bv_omega
                                                            have htt_arr : (ht_off64 + tomb).toNat <
                                                                vsp.scratch_buf.length := by
                                                              rw [hscrl_p, hscp_eq]; omega
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                rename_i m_new _pk hpk_eq _hpk_len
                                                                  hm_new
                                                                have htr :
                                                                    (BitVec.setWidth 32 g).toNat =
                                                                    g.toNat := by bv_omega
                                                                let scr_ins := vsp.scratch_buf.set
                                                                  (ht_off64.toNat + tomb.toNat)
                                                                  (BitVec.setWidth 32 g)
                                                                let vs_ins :=
                                                                  vsp.set .scratch_buf scr_ins
                                                                have hok_ins :=
                                                                  evCoreOk_set_ht_keep htb_lt hokp
                                                                    (htr.symm ▸ hgat_gp)
                                                                    (htr.symm ▸ hin_p)
                                                                rw [hpk_eq] at hm_new
                                                                have hm_ins :
                                                                    EvHeap hp' hp vs_ins R m_new :=
                                                                  ev_set_single_heap
                                                                    (a := .scratch_buf) (by decide)
                                                                    rfl (v := scr_ins) (by
                                                                    change (Eq (hp'.At hp) ⋆
                                                                      array (t := i32)
                                                                        hp'.scratch_buf
                                                                        (vs_ins.get .scratch_buf) ⋆
                                                                      (ArrSet hp'
                                                                        (congEvalGateArrs.filter
                                                                          (· ≠ .scratch_buf)) vsp ⋆
                                                                        R)) m_new
                                                                    rw [show vs_ins.get .scratch_buf
                                                                      = scr_ins from
                                                                      ArrVals.get_set_self vsp
                                                                        .scratch_buf scr_ins,
                                                                      hsc_p_eq]
                                                                    framecalc using hm_new)
                                                                exact ⟨hp', vs_ins, htmp_p,
                                                                  hok_ins, hm_ins⟩
                                                        · ftactic =>
                                                            refine wp_join_group (ts := []) InsP
                                                              (fun _ () mins h => by
                                                                sym => fsteps_nogrp)
                                                              (fun _ _ => by
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      rename_i _m1 _pk hpk_eq
                                                                        _hpk_len _hm1 m_new hm_new
                                                                      have htr :
                                                                          (BitVec.setWidth 32
                                                                            g).toNat = g.toNat := by
                                                                        bv_omega
                                                                      let scr_ins :=
                                                                        vsp.scratch_buf.set
                                                                          (ht_off64.toNat +
                                                                            slot.toNat)
                                                                          (BitVec.setWidth 32 g)
                                                                      let vs_ins :=
                                                                        vsp.set .scratch_buf scr_ins
                                                                      let h_ins :=
                                                                        hp'.set_res_sz
                                                                          (hp'.res_sz + 1#64)
                                                                      have hok_ins :=
                                                                        evCoreOk_set_ht hslot_lt
                                                                          hokp (htr.symm ▸ hgat_gp)
                                                                          (htr.symm ▸ hin_p)
                                                                          (hp'.res_sz + 1#64)
                                                                      rw [hpk_eq] at hm_new
                                                                      have hm_ins :
                                                                          EvHeap h_ins hp vs_ins R
                                                                            m_new :=
                                                                        ev_set_single_heap
                                                                          (a := .scratch_buf)
                                                                          (by decide) rfl
                                                                          (v := scr_ins) (by
                                                                          change (Eq (h_ins.At hp) ⋆
                                                                            array (t := i32)
                                                                              h_ins.scratch_buf
                                                                              (vs_ins.get
                                                                                .scratch_buf) ⋆
                                                                            (ArrSet hp'
                                                                              (List.filter
                                                                                (· ≠ .scratch_buf)
                                                                                congEvalGateArrs)
                                                                              vsp ⋆ R)) m_new
                                                                          have hsc_ins :
                                                                              h_ins.scratch_buf =
                                                                              hi0.scratch_buf :=
                                                                            hsc_p_eq
                                                                          rw [show vs_ins.get
                                                                            .scratch_buf = scr_ins
                                                                            from
                                                                            ArrVals.get_set_self vsp
                                                                              .scratch_buf scr_ins,
                                                                            hsc_ins]
                                                                          framecalc using hm_new)
                                                                      exact ⟨h_ins, vs_ins, htmp_p,
                                                                        hok_ins, hm_ins⟩
                                                                  · ftactic =>
                                                                      exact ⟨hp', vsp, htmp_p,
                                                                        hokp, pack0 ()⟩)))
                                    · ftactic =>
                                        have hm_p0 := ev_pack_single_heap (a := .scratch_buf)
                                          (by decide) (by rw [← hsc_p_eq] at hm_scr
                                                          simpa only [arrset_simp] using hm_scr)
                                        have hslot_n : ((slot + 1#64) &&& (ht_sz64 - 1#64)).toNat <
                                            ht_sz64.toNat := ev_ht_slot_lt hht_pos
                                        have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := by
                                          bv_omega
                                        refine wp_join_group (ts := [i64])
                                          (fun (tb', ()) mt => mt = mp ∧
                                            (tb' ≠ 0xFFFFFFFFFFFFFFFF#64 →
                                              tb'.toNat < ht_sz64.toNat))
                                          (fun _ ⟨tb', _⟩ mt ⟨hmt, htblt⟩ => by
                                            subst mt; dsimp only [Blocks.get]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact hLp (ht_sz64.toNat - (probes + 1#64).toNat)
                                                  ((slot + 1#64) &&& (ht_sz64 - 1#64),
                                                    probes + 1#64, seen_self, tb', ()) mp
                                                  (by omega) ⟨hp', vsp, hslot_n, by omega, rfl,
                                                    htblt, hcfgp, htmp_p, hokp, hm_p0⟩)
                                          (fun _ _ => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨rfl, fun _ => hslot_lt⟩
                                              · ftactic => exact ⟨rfl, htomb_lt⟩)
                                    · ftactic =>
                                        have hm_p0 := ev_pack_single_heap (a := .scratch_buf)
                                          (by decide) (by rw [← hsc_p_eq] at hm_scr
                                                          simpa only [arrset_simp] using hm_scr)
                                        have hslot_n : ((slot + 1#64) &&& (ht_sz64 - 1#64)).toNat <
                                            ht_sz64.toNat := ev_ht_slot_lt hht_pos
                                        have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := by
                                          bv_omega
                                        exact hLp (ht_sz64.toNat - (probes + 1#64).toNat)
                                          ((slot + 1#64) &&& (ht_sz64 - 1#64), probes + 1#64, true,
                                            tomb, ()) mp (by omega)
                                          ⟨hp', vsp, hslot_n, by omega, rfl, htomb_lt, hcfgp,
                                            htmp_p, hokp, hm_p0⟩
                                    · ftactic =>
                                        rename_i hne_empty hne_tomb
                                        have hent_ne1 : ent ≠ 0xFFFFFFFF#32 := by
                                          simpa only [ent, hhts_n, show (4294967295 : BitVec 32) =
                                            4294967295#32 from rfl] using hne_empty
                                        have hent_ne2 : ent ≠ 0xFFFFFFFE#32 := by
                                          simpa only [ent, hhts_n, show (4294967294 : BitVec 32) =
                                            4294967294#32 from rfl] using hne_tomb
                                        have hslot_n : ((slot + 1#64) &&& (ht_sz64 - 1#64)).toNat <
                                            ht_sz64.toNat := ev_ht_slot_lt hht_pos
                                        have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := by
                                          bv_omega
                                        have hent_gate : CongGateAt maxA F_cur hp'.cur_vars.toNat
                                            vsp.scratch_buf g_len ent.toNat := by
                                          rcases hht_p slot.toNat hslot_lt with he | ht | ⟨hg_e, _⟩
                                          · rw [hent_slot] at he; exact absurd he hent_ne1
                                          · rw [hent_slot] at ht; exact absurd ht hent_ne2
                                          · rwa [hent_slot] at hg_e
                                        have ⟨elhs, emword, _, he0, he1, _, _, _, _, _, _, _, _,
                                          _, _⟩ := hent_gate
                                        have he1_arr' : ent.toNat + 1 < vsp.scratch_buf.length :=
                                          (List.getElem?_eq_some_iff.mp he1).1
                                        have hst_e1' :
                                            vsp.scratch_buf[ent.toNat + 1]'he1_arr' = emword :=
                                          Option.some.inj
                                            ((List.getElem?_eq_getElem he1_arr').symm.trans he1)
                                        have hslot_ent :
                                            vsp.scratch_buf[ht_off64.toNat + slot.toNat]'(
                                              hhts_n ▸ hhts_arr) = ent := by simp only [ent, hhts_n]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i m_new _pk hpk_eq _hpk_len hm_new
                                              let scr_tb := vsp.scratch_buf.set
                                                (ht_off64.toNat + slot.toNat) 0xFFFFFFFE#32
                                              let vs_tb := vsp.set .scratch_buf scr_tb
                                              have hok_tb := evCoreOk_set_ht_tomb hslot_lt hokp
                                              rw [hpk_eq] at hm_new
                                              have hm_tb : EvHeap hp' hp vs_tb R m_new :=
                                                ev_set_single_heap (a := .scratch_buf) (by decide)
                                                  rfl (v := scr_tb) (by
                                                  change (Eq (hp'.At hp) ⋆ array (t := i32)
                                                    hp'.scratch_buf (vs_tb.get .scratch_buf) ⋆
                                                    (ArrSet hp' (congEvalGateArrs.filter
                                                      (· ≠ .scratch_buf)) vsp ⋆ R)) m_new
                                                  rw [show vs_tb.get .scratch_buf = scr_tb from
                                                    ArrVals.get_set_self vsp .scratch_buf scr_tb,
                                                    hsc_p_eq]
                                                  framecalc using hm_new)
                                              refine wp_join_group (ts := [i64])
                                                (fun (tb', ()) mt => mt = m_new ∧
                                                  (tb' ≠ 0xFFFFFFFFFFFFFFFF#64 →
                                                    tb'.toNat < ht_sz64.toNat))
                                                (fun _ ⟨tb', _⟩ mt ⟨hmt, htblt⟩ => by
                                                  subst mt; dsimp only [Blocks.get]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hLp
                                                        (ht_sz64.toNat - (probes + 1#64).toNat)
                                                        ((slot + 1#64) &&& (ht_sz64 - 1#64),
                                                          probes + 1#64, seen_self, tb', ()) m_new
                                                        (by omega)
                                                        ⟨hp', vs_tb, hslot_n, by omega, rfl,
                                                          htblt, hcfgp, htmp_p, hok_tb, hm_tb⟩)
                                                (fun _ _ => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => exact ⟨rfl, fun _ => hslot_lt⟩
                                                    · ftactic => exact ⟨rfl, htomb_lt⟩)
                                          · ftactic =>
                                              have hm_p0 := ev_pack_single_heap (a := .scratch_buf)
                                                (by decide) (by rw [← hsc_p_eq] at hm_scr
                                                                simpa only [arrset_simp] using
                                                                  hm_scr)
                                              clear hm_scr
                                              have hng : (emword &&& congGarbFlag) = 0#32 := by
                                                have h1 : vsp.scratch_buf[(vsp.scratch_buf[
                                                    ht_off64.toNat + slot.toNat]'(
                                                    hhts_n ▸ hhts_arr)).toNat + 1]'(by
                                                    rw [hslot_ent]; exact he1_arr') = emword := by
                                                  simp only [hslot_ent]; exact hst_e1'
                                                rw [h1] at hc; exact hc
                                              simp only [hslot_ent, hst_e1']
                                              rw [← hsc_p_eq, ← htl_p_eq]
                                              exact ev_hash_match_body_wp Γ hEquiv hAndMatch
                                                hXorMatch hAddBin hDenseProp hmaxA rfl
                                                (hscp_eq ▸ by omega) he0 he1 hng
                                                (hcv_p ▸ hent_gate) hlhs'_lt hhar_cv htmp_lt
                                                hgat0 hgat1 hgat2 (hite_bin hnh) htmp_p hokp
                                                hm_p0 hQ2
                                                (fun ch_o h' vs' m' htm' hok' hm' =>
                                                  hBp (ch_o, false, slot, probes, seen_self,
                                                    tomb, ()) m' ⟨h', vs', htm', hok', hm'⟩)
                                                (fun h' vs' m' htm' hok' hm' =>
                                                  hLp (ht_sz64.toNat - (probes + 1#64).toNat)
                                                    ((slot + 1#64) &&& (ht_sz64 - 1#64),
                                                      probes + 1#64, seen_self, tomb, ()) m'
                                                    (by omega)
                                                    ⟨h', vs', hslot_n, by omega, rfl, htomb_lt,
                                                      hok'.1.hdr.cfg.symm.trans hok0.1.hdr.cfg,
                                                      htm', hok', hm'⟩)
                              · ftactic => exact ⟨hp', vsp, htmp_p, hokp, hmp⟩)
                          ?_
                        · intro _ _ _ hL
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hL (ht_sz64.toNat - (0#64 : BitVec 64).toNat) _ m0
                                ⟨hi0, vsi0, ev_ht_slot_lt hht_pos, Nat.zero_le _,
                                  rfl, (fun h => absurd rfl h), rfl, rfl, hok0, hm0⟩)
          · ftactic => exact hJ437 changed' false hi0 vsi0 m0 rfl hok0 hm0
    · ftactic => exact hJ437 changed' false hi0 vsi0 m0 rfl hok0 hm0

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
