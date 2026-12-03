/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag2Helpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation ITE-Gate WP (`EvalGateTag2`)

Proves `ev_tag2_wp` for `evTag2Expr` (ITE gate simplification, constant/branch/polarity
folding, ITE-to-XOR case 7, and 8-case ITE-to-AND2 normalization in
`kissat_congruence_eval_gate`). Zero `FullMem`, zero `Proof.*`, zero `public section`.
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
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Case-7 ITE-to-XOR WP (`ev_tag2_case7_wp`) -/

private theorem t2_pack_tl_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m) :
    EvHeap h hp vs R m := by
  have hsub := ev_overlay_heap (sub := [.tmp_lits, .values]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs) (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.values vs.values) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m
      framecalc using hm)
  have hov : cgOverlay [.tmp_lits, .values] vs vs = vs := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.tmp_lits, .values] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · exact cgOverlay_not_mem hmem
  rwa [hov] at hsub

set_option framecalc.foldPk false in
private theorem ev_tag2_case7_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl_off : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le : BitVec 32} {vt ve : BitVec 8}
    {J80 : Cont [i32, i32, i32, .bool, .bool, i32, i32, i32]} {J81 : Cont []}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hg_n : g.toNat = g_n)
    (ht2 : scr0[g_n + 1]?.getD 0#32 >>> 28 = 2#32)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (h3_tmp : 3 ≤ vsi0.tmp_lits.length)
    (h2_cv : 2 ≤ h0.cur_vars.toNat) (h2_max : 2 ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 hi0
      vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ80 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J80 xs mj)
    (hJ81 : J81 () m0) :
    wp Γ Q X (evTag2Case7Expr hp g ctrl_off (h0.scratch_buf) (h0.tmp_lits) (h0.values)
      next_ep arity gtype lhs lc lt le vt ve J80 J81) m0 := by
  subst hg_n
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt
  unfold dimacsBound at hsc hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  have hscr_len0 : vsi0.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hsc0 : hi0.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hok0.1.hdr.cfg
  have hvl0 : hi0.values = h0.values := congrArg FullHdrCfg.values hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.scratch_buf = h0.scratch_buf at hsc0
  change hi0.values = h0.values at hvl0
  have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hdom_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0#8 ∨
      vsi0.values[l]?.getD 0#8 = 1#8 ∨ vsi0.values[l]?.getD 0#8 = 0xFF#8 := fun l hl =>
    hvs0.domain l (hcv_eq.symm ▸ hl)
  have hev1_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 1#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = true := fun l hl hv _ hα =>
    cg_entails_eval_true (hvs0.true_sound l (hcv_eq.symm ▸ hl) hv) hα
  have hevff_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0xFF#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = false := fun l hl hv _ hα =>
    cg_entails_neg_eval_false (hvs0.false_sound l (hcv_eq.symm ▸ hl) hv) hα
  unfold evTag2Case7Expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hte_xor : lt = le ^^^ 1#32 := hc
        obtain ⟨hbit01, hlhs_xor⟩ := t2_ite_xor_eval lhs lc lt le hte_xor (cnfOfClauses F_cur) hite
        let lhs' := lhs ^^^ ((1#32 ^^^ lc ^^^ lt) &&& 1#32)
        let r0 := lc &&& ~~~1#32
        let r1 := lt &&& ~~~1#32
        have hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat := ev_xor1_bit01_lt hlhs_lt hbit01
        have hr0_lt : r0.toNat < 2 * h0.cur_vars.toNat := t2_bv32_and_not1_lt hlc_lt
        have hr1_lt : r1.toNat < 2 * h0.cur_vars.toNat := t2_bv32_and_not1_lt hlt_lt
        refine wp_join_group (ts := [i32, i32, .bool, .bool])
          (fun (htag', har', nh', ch', ()) mj => ∃ hj vsj,
            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz
              scr0 scr_in h0 hj vs0 vsj ∧
            (nh' = true →
              EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vsj.tmp_lits) ∧
            EvHeap hj hp vsj R mj) ?_ ?_
        · rintro _ ⟨htag', har', nh', ch', ⟨⟩⟩ mj h
          dsimp only [Blocks.get]
          exact hJ80 (lhs', htag', har', nh', ch', _, _, _, ()) mj h
        · intro J100 hJ100
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hr_eq : r0 = r1 := hc
                have hent : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [(lhs' ^^^ 1#32).toNat]) :=
                  ev_entails_of_eval fun α hα => by
                    have h1 := hlhs_xor α hα
                    change evalLitVal α lhs'.toNat =
                      (evalLitVal α r0.toNat != evalLitVal α r1.toNat) at h1
                    rw [hr_eq] at h1; simp only [bne_self_eq_false] at h1
                    rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, h1]; rfl
                refine ev_unit_wp Γ hUnit hok0 (ev_bv32_xor1_lt_cv hlhs'_lt) hent hm0 hQ2
                  fun ch' h' vs' m' _ _ hok' hm' => ?_
                sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                  (fun h => False.elim (Bool.noConfusion h)), hm'⟩
            · ftactic =>
                refine wp_join_group (ts := [i32, i32, .bool, .bool])
                  (fun (htag', har', nh', ch', ()) mj => ∃ hj vsj,
                    EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz
                      scr0 scr_in h0 hj vs0 vsj ∧
                    (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs'
                      vsj.tmp_lits) ∧
                    EvHeap hj hp vsj R mj) ?_ ?_
                · rintro _ ⟨htag', har', nh', ch', ⟨⟩⟩ mj h
                  dsimp only [Blocks.get]; exact hJ100 (htag', har', nh', ch', ()) mj h
                · intro J102 hJ102
                  have hm_vl := ev_carve_single_heap (a := .values) (by decide) hm0
                  change (Eq (hi0.At hp) ⋆ array (t := i8) hi0.values vsi0.values ⋆
                    (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .values)) vsi0 ⋆ R)) m0 at hm_vl
                  rw [hvl0] at hm_vl
                  have hlhs'_v : lhs'.toNat < vsi0.values.length := by omega
                  have hlhs'_z : (BitVec.setWidth 64 lhs').toNat < vsi0.values.length := by bv_omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [← hvl0] at hm_vl
                        have hm_p := ev_pack_single_heap (a := .values) (by decide)
                          (by simpa only [arrAtom] using hm_vl)
                        clear hm_vl
                        have hv_ne0 : vsi0.values[lhs'.toNat]?.getD 0#8 ≠ 0#8 := by
                          have hdom := hdom_all lhs'.toNat hlhs'_lt
                          rw [List.getElem?_eq_getElem hlhs'_v, Option.getD_some] at hdom ⊢
                          have hc' : (vsi0.values[lhs'.toNat]'hlhs'_v).signExtend 32 ≠ 0#32 := by
                            dsimp only [lhs']; exact hc
                          exact t2_ne0_of_sext hdom hc'
                        refine wp_join_group (ts := [i32])
                          (fun (a0, ()) ma => ma = m0 ∧ a0.toNat < 2 * h0.cur_vars.toNat ∧
                            LitEquiv (cnfOfClauses F_cur) a0.toNat r1.toNat) ?_ ?_
                        · rintro _ ⟨a0, ⟨⟩⟩ ma ⟨rfl, ha0_lt, heqv⟩
                          dsimp only [Blocks.get]
                          refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hok0 ha0_lt hr1_lt heqv
                            hm_p hQ2 fun ch' h' vs' m' _ hok' hm' => ?_
                          sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                            (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                        · intro J110 hJ110
                          have hm_vl2 := ev_carve_single_heap (a := .values) (by decide) hm_p
                          change (Eq (hi0.At hp) ⋆ array (t := i8) hi0.values vsi0.values ⋆
                            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .values)) vsi0 ⋆ R))
                            m0 at hm_vl2
                          rw [hvl0] at hm_vl2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hv1_g : vsi0.values[lhs'.toNat]?.getD 0#8 = 1#8 := by
                                  have hdom := hdom_all lhs'.toNat hlhs'_lt
                                  rw [List.getElem?_eq_getElem hlhs'_v,
                                    Option.getD_some] at hdom ⊢
                                  have hc' : (0#32 : BitVec 32).slt
                                      ((vsi0.values[lhs'.toNat]'hlhs'_v).signExtend 32) = true := by
                                    dsimp only [lhs']; exact hc
                                  exact t2_eq1_of_sgt0 hdom hc'
                                have hv1 := hev1_all lhs'.toNat hlhs'_lt hv1_g
                                refine ⟨rfl, ev_bv32_xor1_lt_cv hr0_lt,
                                  ev_litEquiv_of_eval fun α hα => ?_⟩
                                have h1 := hlhs_xor α hα
                                rw [hv1 α hα] at h1
                                change evalLitVal α (r0 ^^^ 1#32).toNat = _
                                rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
                                cases h0e : evalLitVal α r0.toNat <;>
                                  cases h1e : evalLitVal α r1.toNat <;>
                                  rw [h0e, h1e] at h1 <;>
                                  first | rfl | (exfalso; revert h1; decide)
                            · ftactic =>
                                have hnsgt : ¬ (0#32 : BitVec 32).slt
                                    ((vsi0.values[lhs'.toNat]?.getD 0#8).signExtend 32) =
                                    true := by
                                  intro h; rw [List.getElem?_eq_getElem hlhs'_v, Option.getD_some]
                                    at h
                                  have hc' : (0#32 : BitVec 32).slt
                                      ((vsi0.values[lhs'.toNat]'hlhs'_v).signExtend 32) =
                                      false := by
                                    dsimp only [lhs']; exact hc
                                  rw [h] at hc'; cases hc'
                                have hvff := hevff_all lhs'.toNat hlhs'_lt
                                  (t2_ne0_not_sgt0_eqff (hdom_all lhs'.toNat hlhs'_lt) hv_ne0
                                    hnsgt)
                                refine ⟨rfl, hr0_lt, ev_litEquiv_of_eval fun α hα => ?_⟩
                                have h1 := hlhs_xor α hα
                                rw [hvff α hα] at h1
                                cases h0e : evalLitVal α r0.toNat <;>
                                  cases h1e : evalLitVal α r1.toNat <;>
                                  rw [h0e, h1e] at h1 <;>
                                  first | rfl | (exfalso; revert h1; decide)
                    · ftactic =>
                        rw [← hvl0] at hm_vl
                        have hm_p := ev_pack_single_heap (a := .values) (by decide)
                          (by simpa only [arrAtom] using hm_vl)
                        clear hm_vl
                        refine wp_join_group (ts := [i32]) (fun (m0v, ()) mj => m0 = mj ∧
                            (m0v = r0 ∧ r0.toNat < r1.toNat ∨
                             m0v = r1 ∧ r1.toNat ≤ r0.toNat)) ?_ ?_
                        · rintro _ ⟨m0v, ⟨⟩⟩ mj ⟨rfl, hm0v⟩
                          have h0_sext : (BitVec.signExtend 64
                              (0#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
                            have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by
                              decide
                            omega
                          have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf])
                            (by decide) (by decide) hm_p
                          clear hm_p
                          dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
                          rw [Std.ExtHashMap.sep_emp, htk0, hsc0] at hm_ts
                          dsimp only [Blocks.get]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i32]) (fun (m1v, ()) mk =>
                                  (m0v = r0 ∧ m1v = r1 ∨ m0v = r1 ∧ m1v = r0) ∧
                                  (Eq (hi0.At hp) ⋆
                                    array (t := i32) h0.tmp_lits (vsi0.tmp_lits.set 0 m0v) ⋆
                                    array (t := i32) h0.scratch_buf vsi0.scratch_buf ⋆
                                    (ArrSet hi0 (congEvalGateArrs.filter
                                      (· ∉ [.tmp_lits, .scratch_buf])) vsi0 ⋆ R)) mk) ?_ ?_
                              · rintro _ ⟨m1v, ⟨⟩⟩ mk ⟨hpair, hmk⟩
                                have hm0v_lt : m0v.toNat < 2 * h0.cur_vars.toNat := by
                                  rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                                have hm1v_lt : m1v.toNat < 2 * h0.cur_vars.toNat := by
                                  rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
                                let tmp' := (vsi0.tmp_lits.set 0 m0v).set 1 m1v
                                have htl' : tmp'.length = hi0.max_vars.toNat := by
                                  simp [tmp', htmpl0]
                                have h0_tl : 0 < tmp'.length := by omega
                                have h1_tl : 1 < tmp'.length := by omega
                                have h0_s : tmp'[0]'h0_tl = m0v := by simp [tmp']
                                have h1_s : tmp'[1]'h1_tl = m1v := by simp [tmp']
                                have h0_g : tmp'[0]?.getD 0#32 = m0v := by
                                  rw [List.getElem?_eq_getElem h0_tl, Option.getD_some, h0_s]
                                have h1_g : tmp'[1]?.getD 0#32 = m1v := by
                                  rw [List.getElem?_eq_getElem h1_tl, Option.getD_some, h1_s]
                                have htmp'_lt : ∀ k < 2,
                                    (tmp'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
                                  intro k hk; rcases k with _ | _ | _
                                  · rw [h0_g]; exact hm0v_lt
                                  · rw [h1_g]; exact hm1v_lt
                                  · omega
                                have hev' : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                                    evalLitVal α lhs'.toNat =
                                      xorEvalList α ((tmp'.take 2).map BitVec.toNat) :=
                                  fun α hα => by
                                    rw [t2_take_two tmp' h0_tl h1_tl, h0_s, h1_s, List.map_cons,
                                      List.map_singleton, xorEvalList_pair, hlhs_xor α hα]
                                    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                    · rfl
                                    · cases evalLitVal α r0.toNat <;>
                                        cases evalLitVal α r1.toNat <;> rfl
                                have hcap4 := t2_gn4_le_cap hstr0 hok0
                                have hg0_lt : g.toNat < vsi0.scratch_buf.length := by omega
                                have hg1_lt : (g + 1#64).toNat < vsi0.scratch_buf.length := by
                                  bv_omega
                                have hg2_lt : (g + 2#64).toNat < vsi0.scratch_buf.length := by
                                  bv_omega
                                have hg3_lt : (g + 3#64).toNat < vsi0.scratch_buf.length := by
                                  bv_omega
                                have h0_sext' : (BitVec.signExtend 64
                                    (0#32 : BitVec 32)).toNat < tmp'.length := by
                                  have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 :=
                                    by decide
                                  omega
                                have h1_sext : (BitVec.signExtend 64
                                    (1#32 : BitVec 32)).toNat < tmp'.length := by
                                  have : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 :=
                                    by decide
                                  omega
                                dsimp only [Blocks.get]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i m_new2 _ _ _ hm_new2
                                    rw [← htk0, ← hsc0] at hm_new2
                                    let mw1 : BitVec 32 :=
                                      ((1#32 <<< 28#32) ||| 0x08000000#32) ||| 2#32
                                    let scr' :=
                                      (((vsi0.scratch_buf.set g.toNat lhs').set (g.toNat + 1)
                                        mw1).set (g.toNat + 2) m0v).set (g.toNat + 3) m1v
                                    have hm_pk : EvHeap hi0 hp ((vsi0.set .tmp_lits tmp').set
                                        .scratch_buf scr') R m_new2 :=
                                      t2_pack_tmp_scr (tmp' := tmp') (scr' := scr') (by
                                        simp only [tmp', scr', mw1,
                                          show ((1#32 <<< 28#32) ||| 0x08000000#32) ||| 2#32 =
                                            (1 <<< 28 ||| 0x08000000 ||| 2 : BitVec 32) from
                                            by decide] at hm_new2 ⊢
                                        framecalc using hm_new2)
                                    have hok_t := evCoreOk_tmp hok0 htl'
                                    have hxor_m : XorListGateDef (cnfOfClauses F_cur) lhs'.toNat
                                        [m0v.toNat, m1v.toNat] := fun α hα => by
                                      have h := hev' α hα
                                      rwa [t2_take_two tmp' h0_tl h1_tl, h0_s, h1_s, List.map_cons,
                                        List.map_singleton] at h
                                    have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat scr'
                                        g_len g.toNat :=
                                      t2_congGateAt_bin (by rw [hscr_len0]; exact hcap4.2) hcap4.1
                                        (hcv_eq.symm ▸ h2_cv) h2_max (hcv_eq ▸ hlhs'_lt)
                                        (hcv_eq ▸ hm0v_lt) (hcv_eq ▸ hm1v_lt) (Or.inr (by decide))
                                        (by decide) (by decide) (Or.inr ⟨by decide, hxor_m⟩)
                                    have hok' := t2_evCoreOk_rewrite_4 hg_ht ht2 hstr0 hok_t
                                      hcap4.2 (by decide) hgat'
                                    have htmp_fin : ((vsi0.set .tmp_lits tmp').set
                                        .scratch_buf scr').tmp_lits = tmp' :=
                                      ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits)
                                        (vsi0.set .tmp_lits tmp') (by decide) scr'
                                    have h2_bv : (2 : BitVec 32).toNat = 2 := by decide
                                    exact ⟨hi0, (vsi0.set .tmp_lits tmp').set .scratch_buf scr',
                                      hok', fun _ => by
                                        rw [htmp_fin]
                                        exact ⟨hlhs'_lt, by omega, by omega, by decide, htmp'_lt,
                                          Or.inr (Or.inr rfl), fun h => absurd h (by decide),
                                          fun _ => ⟨by decide, hev'⟩,
                                          fun h => absurd h (by decide), Or.inr (Or.inl rfl)⟩,
                                      hm_pk⟩
                              · intro J118 hJ118
                                rename_i m_new _ _ _ hm_new
                                have h429 : (~~~1#32 : BitVec 32).toNat = 4294967294 := by decide
                                have hr0_and : r0.toNat = lc.toNat &&& 4294967294 := by
                                  dsimp only [r0]; rw [BitVec.toNat_and, h429]
                                have hr1_and : r1.toNat = lt.toNat &&& 4294967294 := by
                                  dsimp only [r1]; rw [BitVec.toNat_and, h429]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hult : r0.toNat < r1.toNat := by
                                        rw [hr0_and, hr1_and]; exact hc
                                      refine ⟨Or.inl ⟨(hm0v.resolve_right
                                        fun h => Nat.not_lt_of_le h.2 hult).1, rfl⟩, ?_⟩
                                      framecalc using hm_new
                                  · ftactic =>
                                      have hge : r1.toNat ≤ r0.toNat := by
                                        rw [hr0_and, hr1_and]; exact hc
                                      refine ⟨Or.inr ⟨(hm0v.resolve_left
                                        fun h => Nat.not_le_of_lt h.2 hge).1, rfl⟩, ?_⟩
                                      framecalc using hm_new
                        · intro J113 hJ113
                          have h429 : (~~~1#32 : BitVec 32).toNat = 4294967294 := by decide
                          have hr0_and : r0.toNat = lc.toNat &&& 4294967294 := by
                            dsimp only [r0]; rw [BitVec.toNat_and, h429]
                          have hr1_and : r1.toNat = lt.toNat &&& 4294967294 := by
                            dsimp only [r1]; rw [BitVec.toNat_and, h429]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨rfl, Or.inl ⟨rfl, by rw [hr0_and, hr1_and]; exact hc⟩⟩
                            · ftactic =>
                                exact ⟨rfl, Or.inr ⟨rfl, by rw [hr0_and, hr1_and]; exact hc⟩⟩

/-! ## 2. Eight-Case ITE-to-AND2 Cascade WP (`ev_tag2_8cases_wp`) -/

private def evTag2CasesExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld5 ld7 : V i64) (next_ep p19 p21 r28 ld47 ld51 ld55 : V i32)
    (ld61 ld64 : V i8) (J80 : L [i32, i32, i32, .bool, .bool, i32, i32, i32]) :
    Expr V L [i64] :=
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J82, ()) => .cons (fun (p83, (p84, (p85, (p86,
    ())))) =>
  evTag2And2NormExpr h g ctrl_off ld1 ld5 ld7 next_ep p19 p21 ld47 ld51 ld55 p83 p85 p86 p84 J80
  ) .nil) fun (J82, ()) =>
  evSgn0 .sgt ld61 fun v86 => .jnz (.var v86) ( evL2 (.xor i32) (.var r28) (.imm 1) fun v87 =>
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v88 => evL2 (.xor i32) (.var ld55) (.imm 1) fun v89 =>
  .jump J82 (.var v87, (.imm true, (.var v88, (.var v89, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J87, ()) => .cons (fun (p88, (p89, (p90, (p91,
    ())))) => .jump J82 (.var p88, (.var p89, (.var p90, (.var p91, ()))))
  ) .nil) fun (J87, ()) => evSgn0 .slt ld61 fun v91 => .jnz (.var v91) (
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v92 =>
  .jump J87 (.var r28, (.imm true, (.var v92, (.var ld55, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J92, ()) => .cons (fun (p93, (p94, (p95, (p96,
    ())))) => .jump J87 (.var p93, (.var p94, (.var p95, (.var p96, ()))))
  ) .nil) fun (J92, ()) => evSgn0 .sgt ld64 fun v96 => .jnz (.var v96) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v97 => evL2 (.xor i32) (.var ld51) (.imm 1) fun v98 =>
  .jump J92 (.var v97, (.imm true, (.var ld47, (.var v98, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J97, ()) => .cons (fun (p98, (p99, (p100,
    (p101, ())))) => .jump J92 (.var p98, (.var p99, (.var p100, (.var p101, ()))))
  ) .nil) fun (J97, ()) => evSgn0 .slt ld64 fun v101 => .jnz (.var v101) (
  .jump J97 (.var r28, (.imm true, (.var ld47, (.var ld51, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J102, ()) => .cons (fun (p103, (p104, (p105,
    (p106, ())))) => .jump J97 (.var p103, (.var p104, (.var p105, (.var p106, ()))))
  ) .nil) fun (J102, ()) => evCmp32 .eq (.var ld47) (.var ld51) fun v103 => .jnz (.var v103) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v104 => evL2 (.xor i32) (.var ld47) (.imm 1) fun v105 =>
  evL2 (.xor i32) (.var ld55) (.imm 1) fun v106 =>
  .jump J102 (.var v104, (.imm true, (.var v105, (.var v106, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J104, ()) => .cons (fun (p105, (p106, (p107,
    (p108, ())))) => .jump J102 (.var p105, (.var p106, (.var p107, (.var p108, ()))))
  ) .nil) fun (J104, ()) => evL2 (.xor i32) (.var ld51) (.imm 1) fun v105 =>
  evCmp32 .eq (.var ld47) (.var v105) fun v106 => .jnz (.var v106) (
  evL2 (.xor i32) (.var ld47) (.imm 1) fun v107 =>
  .jump J104 (.var r28, (.imm true, (.var v107, (.var ld55, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J107, ()) => .cons (fun (p108, (p109, (p110,
    (p111, ())))) => .jump J104 (.var p108, (.var p109, (.var p110, (.var p111, ()))))
  ) .nil) fun (J107, ()) => evL2 (.xor i32) (.var ld55) (.imm 1) fun v108 =>
  evCmp32 .eq (.var ld47) (.var v108) fun v109 => .jnz (.var v109) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v110 => evL2 (.xor i32) (.var ld51) (.imm 1) fun v111 =>
  .jump J107 (.var v110, (.imm true, (.var ld47, (.var v111, ())))) ) (
  .group (sig := [[.bool, i32, i32]]) (fun (_J110, ()) => .cons (fun (p111, (p112, (p113, ()))) =>
  .jump J107 (.var r28, (.var p111, (.var p112, (.var p113, ())))) ) .nil) fun (J110, ()) =>
  evCmp32 .eq (.var ld47) (.var ld55) fun v111 => .jnz (.var v111) (
  .jump J110 (.imm true, (.var ld47, (.var ld51, ()))) ) (
  .jump J110 (.imm false, (.imm 0, (.imm 0, ()))) ) ) ) ) ) ) ) )

private theorem ev_tag2_8cases_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl_off : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le : BitVec 32} {vt ve : BitVec 8}
    {J80 : Cont [i32, i32, i32, .bool, .bool, i32, i32, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hg_n : g.toNat = g_n)
    (ht2 : scr0[g_n + 1]?.getD 0#32 >>> 28 = 2#32)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hgtype : gtype = 2#32) (har3 : arity = 3#32)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hle_lt : le.toNat < 2 * h0.cur_vars.toNat)
    (hvt : vt = vsi0.values[lt.toNat]?.getD 0#8)
    (hve : ve = vsi0.values[le.toNat]?.getD 0#8)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hdom_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0#8 ∨
      vsi0.values[l]?.getD 0#8 = 1#8 ∨ vsi0.values[l]?.getD 0#8 = 0xFF#8)
    (hev1_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 1#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = true)
    (hevff_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0xFF#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = false)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 hi0
      vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ80 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J80 xs mj) :
    wp Γ Q X (evTag2CasesExpr hp g ctrl_off h0.scratch_buf h0.tmp_lits h0.values
      next_ep arity gtype lhs lc lt le vt ve J80) m0 := by
  subst hvt hve hg_n
  have h8 := t2_ite_8cases_ok hdom_all hev1_all hevff_all hlt_lt hle_lt hite
  unfold evTag2CasesExpr
  refine wp_join_group (ts := [i32, .bool, i32, i32])
    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
  · rintro _ ⟨lhs', is_and2, a0, a1, ⟨⟩⟩ m82 ⟨rfl, hlhs_f, hand2⟩
    dsimp only [Blocks.get]
    exact ev_tag2_and2_norm_wp Γ hUnit hEquiv hEnq hAddBin hDenseProp hg_ht rfl ht2 hstr0 hgtype
      har3 har_cv har_max hlhs_lt hlc_lt hlt_lt hle_lt hite hlhs_f hand2 hok0 hm0 hQ2 hJ80
  · intro J82 hJ82
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt, ev_bv32_xor1_lt_cv hlc_lt,
              ev_bv32_xor1_lt_cv hle_lt, h8.1 hc⟩⟩
      · ftactic =>
          refine wp_join_group (ts := [i32, .bool, i32, i32])
            (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
          · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
            dsimp only [Blocks.get]; exact hJ82 (p1, p2, p3, p4, ()) m' h
          · intro J87 hJ87
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                    fun _ => ⟨hlhs_lt, ev_bv32_xor1_lt_cv hlc_lt, hle_lt, h8.2.1 hc⟩⟩
              · ftactic =>
                  refine wp_join_group (ts := [i32, .bool, i32, i32])
                    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                  · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                    dsimp only [Blocks.get]; exact hJ87 (p1, p2, p3, p4, ()) m' h
                  · intro J92 hJ92
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt, hlc_lt,
                              ev_bv32_xor1_lt_cv hlt_lt, h8.2.2.1 hc⟩⟩
                      · ftactic =>
                          refine wp_join_group (ts := [i32, .bool, i32, i32])
                            (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                          · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                            dsimp only [Blocks.get]; exact hJ92 (p1, p2, p3, p4, ()) m' h
                          · intro J97 hJ97
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                                    fun _ => ⟨hlhs_lt, hlc_lt, hlt_lt, h8.2.2.2.1 hc⟩⟩
                              · ftactic =>
                                  refine wp_join_group (ts := [i32, .bool, i32, i32])
                                    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                                  · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                                    dsimp only [Blocks.get]; exact hJ97 (p1, p2, p3, p4, ()) m' h
                                  · intro J102 hJ102
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                                            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt,
                                              ev_bv32_xor1_lt_cv hlc_lt,
                                              ev_bv32_xor1_lt_cv hle_lt, h8.2.2.2.2.1 hc⟩⟩
                                      · ftactic =>
                                          refine wp_join_group (ts := [i32, .bool, i32, i32])
                                            (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                                          · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                                            dsimp only [Blocks.get]
                                            exact hJ102 (p1, p2, p3, p4, ()) m' h
                                          · intro J104 hJ104
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact ⟨rfl,
                                                    fun h => False.elim (Bool.noConfusion h),
                                                    fun _ => ⟨hlhs_lt, ev_bv32_xor1_lt_cv hlc_lt,
                                                      hle_lt, h8.2.2.2.2.2.1 hc⟩⟩
                                              · ftactic =>
                                                  refine wp_join_group
                                                    (ts := [i32, .bool, i32, i32])
                                                    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                                                  · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                                                    dsimp only [Blocks.get]
                                                    exact hJ104 (p1, p2, p3, p4, ()) m' h
                                                  · intro J107 hJ107
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact ⟨rfl,
                                                            fun h =>
                                                              False.elim (Bool.noConfusion h),
                                                            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt,
                                                              hlc_lt, ev_bv32_xor1_lt_cv hlt_lt,
                                                              h8.2.2.2.2.2.2.1 hc⟩⟩
                                                      · ftactic =>
                                                          refine wp_join_group
                                                            (ts := [.bool, i32, i32])
                                                            (fun x m' => T2And2P h0.cur_vars.toNat
                                                              F_cur lhs m0
                                                              (lhs, x.1, x.2.1, x.2.2.1, ()) m')
                                                            ?_ ?_
                                                          · rintro _ ⟨p1, p2, p3, ⟨⟩⟩ m' h
                                                            dsimp only [Blocks.get]
                                                            exact hJ107 (lhs, p1, p2, p3, ()) m' h
                                                          · intro J110 hJ110
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  exact ⟨rfl,
                                                                    fun h => False.elim
                                                                      (Bool.noConfusion h),
                                                                    fun _ => ⟨hlhs_lt, hlc_lt,
                                                                      hlt_lt,
                                                                      h8.2.2.2.2.2.2.2 hc⟩⟩
                                                              · ftactic =>
                                                                  exact ⟨rfl, fun _ => rfl,
                                                                    fun h => False.elim
                                                                      (Bool.noConfusion h)⟩

/-! ## 3. Main ITE-Gate WP Theorem (`ev_tag2_wp`) -/

public theorem ev_tag2_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl_off : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lhs0 iw : BitVec 32}
    {J39 : Cont [i32, i32, i32, i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hg_ht : g_len ≤ ht_off)
    (ht2 : gtype = 2#32 → scr0[g_n + 1]?.getD 0#32 >>> 28 = 2#32)
    (hstr0 : gtype = 2#32 → congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlhs_eqv : LitEquiv (cnfOfClauses F_cur) lhs0.toNat lhs.toNat)
    (hite0 : gtype = 2#32 → arity = 3#32 →
      IteGateDef (cnfOfClauses F_cur) lhs0.toNat
        (scr0[g_n + 2]?.getD 0#32).toNat (scr0[g_n + 3]?.getD 0#32).toNat
        (scr0[g_n + 4]?.getD 0#32).toNat)
    (htmp_i : ∀ k < arity.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) (scr0[g_n + 2 + k]?.getD 0#32).toNat
        (vsi0.tmp_lits[k]?.getD 0#32).toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 hi0
      vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ39 : ∀ lhs' htag' har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true →
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J39 (lhs', iw, htag', har', nh', ch', ()) m') :
    wp Γ Q X (evTag2Expr hp g ctrl_off (h0.scratch_buf) (h0.tmp_lits) (h0.values)
      next_ep arity gtype lhs iw J39) m0 := by
  subst hg_n
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hvl0 : hi0.values = h0.values := congrArg FullHdrCfg.values hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.values = h0.values at hvl0
  let P_out := T2Out maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 vs0
    hp gtype R
  let P_mid := T2Mid maxA F0 F_cur g_len g.toNat ctrl_off.toNat ht_off ht_sz scr0 scr_in h0 vs0
    hp gtype R
  unfold evTag2Expr
  refine wp_join_group P_out ?_ ?_
  · rintro _ ⟨lhs', htag', har', nh', ch', ⟨⟩⟩ mj ⟨h', vs', hok', hhash', hm'⟩
    dsimp only [Blocks.get]; exact hJ39 lhs' htag' har' nh' ch' h' vs' mj hok' hhash' hm'
  · intro J41 hJ41
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hgtype : gtype = 2#32 := by assumption
          have har3 : arity = 3#32 := hc
          have har_n : arity.toNat = 3 := by rw [har3]; decide
          have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
          have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
          have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
          have h2_tmp : 2 < vsi0.tmp_lits.length := by omega
          let lc := vsi0.tmp_lits[0]'h0_tmp
          let lt := vsi0.tmp_lits[1]'h1_tmp
          let le := vsi0.tmp_lits[2]'h2_tmp
          have hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat := by
            simpa [lc, List.getElem?_eq_getElem h0_tmp] using (htmp_i 0 (by omega)).1
          have hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat := by
            simpa [lt, List.getElem?_eq_getElem h1_tmp] using (htmp_i 1 (by omega)).1
          have hle_lt : le.toNat < 2 * h0.cur_vars.toNat := by
            simpa [le, List.getElem?_eq_getElem h2_tmp] using (htmp_i 2 (by omega)).1
          have hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
              evalLitVal α lhs.toNat =
                if evalLitVal α lc.toNat then evalLitVal α lt.toNat
                else evalLitVal α le.toNat := by
            intro α hα
            have h0' := (litEquiv_eval hα hlhs_eqv).symm.trans
              (iteGateDef_eval hα (hite0 hgtype har3))
            have hc_e := litEquiv_eval hα (by simpa using (htmp_i 0 (by omega)).2)
            have ht_e := litEquiv_eval hα (by simpa using (htmp_i 1 (by omega)).2)
            have he_e := litEquiv_eval hα (by simpa using (htmp_i 2 (by omega)).2)
            rw [List.getElem?_eq_getElem h0_tmp, Option.getD_some] at hc_e
            rw [List.getElem?_eq_getElem h1_tmp, Option.getD_some] at ht_e
            rw [List.getElem?_eq_getElem h2_tmp, Option.getD_some] at he_e
            rw [h0', hc_e, ht_e, he_e]
          have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
          have hdom_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0#8 ∨
              vsi0.values[l]?.getD 0#8 = 1#8 ∨ vsi0.values[l]?.getD 0#8 = 0xFF#8 :=
            fun l hl => hvs0.domain l (hcv_eq.symm ▸ hl)
          have hev1_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 1#8 →
              ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = true := fun l hl hv _ hα =>
            cg_entails_eval_true (hvs0.true_sound l (hcv_eq.symm ▸ hl) hv) hα
          have hevff_all : ∀ l < 2 * h0.cur_vars.toNat,
              vsi0.values[l]?.getD 0#8 = 0xFF#8 →
              ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = false := fun l hl hv _ hα =>
            cg_entails_neg_eval_false (hvs0.false_sound l (hcv_eq.symm ▸ hl) hv) hα
          have h0_sext : (BitVec.signExtend 64 (0 : BitVec 32)).toNat <
              vsi0.tmp_lits.length := by
            have : (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 := by decide
            omega
          have h1_sext : (BitVec.signExtend 64 (1 : BitVec 32)).toNat <
              vsi0.tmp_lits.length := by
            have : (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 1 := by decide
            omega
          have h2_sext : (BitVec.signExtend 64 (2 : BitVec 32)).toNat <
              vsi0.tmp_lits.length := by
            have : (BitVec.signExtend 64 (2 : BitVec 32)).toNat = 2 := by decide
            omega
          have hlc_v : lc.toNat < vsi0.values.length := by omega
          have hlt_v : lt.toNat < vsi0.values.length := by omega
          have hle_v : le.toNat < vsi0.values.length := by omega
          have hlc_z : (BitVec.setWidth 64 lc).toNat < vsi0.values.length := by bv_omega
          have hlt_z : (BitVec.setWidth 64 lt).toNat < vsi0.values.length := by bv_omega
          have hle_z : (BitVec.setWidth 64 le).toNat < vsi0.values.length := by bv_omega
          have hm_tv := ev_carve_heap (sub := [.tmp_lits, .values])
            (by decide) (by decide) hm0
          dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_tv
          rw [Std.ExtHashMap.sep_emp, htk0, hvl0] at hm_tv
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← htk0, ← hvl0] at hm_tv
              have hm_p : EvHeap hi0 hp vsi0 R m0 := t2_pack_tl_vals (m := m0) (by
                framecalc using hm_tv)
              clear hm_tv
              refine wp_join_group P_mid ?_ ?_
              · rintro _ ⟨lhs', htag', har', nh', ch', _, _, _, ⟨⟩⟩ mj h
                dsimp only [Blocks.get]; exact hJ41 (lhs', htag', har', nh', ch', ()) mj h
              · intro J65 hJ65
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hvc_ne0 : vsi0.values[lc.toNat]?.getD 0#8 ≠ 0#8 := by
                        have hdom := hdom_all lc.toNat hlc_lt
                        rw [List.getElem?_eq_getElem hlc_v, Option.getD_some] at hdom ⊢
                        exact t2_ne0_of_sext hdom (by simpa using hc)
                      refine wp_join_group (ts := [i32])
                        (fun (br, ()) mbr => mbr = m0 ∧ br.toNat < 2 * h0.cur_vars.toNat ∧
                          LitEquiv (cnfOfClauses F_cur) lhs.toNat br.toNat) ?_ ?_
                      · rintro _ ⟨br, ⟨⟩⟩ mbr ⟨rfl, hbr_lt, heqv⟩
                        dsimp only [Blocks.get]
                        refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hok0 hlhs_lt hbr_lt
                          heqv hm_p hQ2 fun ch' h' vs' m' _ hok' hm' => ?_
                        sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                          (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                      · intro J70 hJ70
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hc1_g : vsi0.values[lc.toNat]?.getD 0#8 = 1#8 := by
                                have hdom := hdom_all lc.toNat hlc_lt
                                rw [List.getElem?_eq_getElem hlc_v,
                                  Option.getD_some] at hdom ⊢
                                exact t2_eq1_of_sgt0 hdom (by simpa using hc)
                              have hc1 := hev1_all lc.toNat hlc_lt hc1_g
                              exact ⟨rfl, hlt_lt, ev_litEquiv_of_eval fun α hα => by
                                rw [hite α hα, hc1 α hα]; rfl⟩
                          · ftactic =>
                              have hnsgt : ¬ (0#32 : BitVec 32).slt
                                  ((vsi0.values[lc.toNat]?.getD 0#8).signExtend 32) =
                                  true := by
                                intro h; rw [List.getElem?_eq_getElem hlc_v,
                                  Option.getD_some] at h
                                have hc' : (0#32 : BitVec 32).slt
                                    ((vsi0.values[lc.toNat]'hlc_v).signExtend 32) =
                                    false := by
                                  simpa using hc
                                rw [h] at hc'; cases hc'
                              have hcff := hevff_all lc.toNat hlc_lt
                                (t2_ne0_not_sgt0_eqff (hdom_all lc.toNat hlc_lt) hvc_ne0
                                  hnsgt)
                              exact ⟨rfl, hle_lt, ev_litEquiv_of_eval fun α hα => by
                                rw [hite α hα, hcff α hα]; rfl⟩
                  · ftactic =>
                      refine wp_join_group P_mid ?_ ?_
                      · rintro _ ⟨lhs', htag', har', nh', ch', p6, p7, p8, ⟨⟩⟩ mj h
                        dsimp only [Blocks.get]
                        exact hJ65 (lhs', htag', har', nh', ch', p6, p7, p8, ()) mj h
                      · intro J70 hJ70
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have heq_te : lt = le := hc
                              have heqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat lt.toNat :=
                                ev_litEquiv_of_eval fun α hα => by
                                  rw [hite α hα, heq_te]; cases evalLitVal α lc.toNat <;> rfl
                              refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hok0 hlhs_lt
                                hlt_lt heqv hm_p hQ2 fun ch' h' vs' m' _ hok' hm' => ?_
                              sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                          · ftactic =>
                              refine wp_join_group P_mid ?_ ?_
                              · rintro _ ⟨lhs', htag', har', nh', ch', p6, p7, p8, ⟨⟩⟩ mj h
                                dsimp only [Blocks.get]
                                exact hJ70 (lhs', htag', har', nh', ch', p6, p7, p8, ()) mj h
                              · intro J72 hJ72
                                refine wp_join_group (ts := []) (fun () m73 => m0 = m73)
                                  ?_ ?_
                                · rintro _ ⟨⟩ m73 rfl
                                  dsimp only [Blocks.get]
                                  refine wp_join_group P_mid ?_ ?_
                                  · rintro _ ⟨lhs', htag', har', nh', ch', p6, p7, p8, ⟨⟩⟩
                                      mj h
                                    exact hJ72 (lhs', htag', har', nh', ch', p6, p7, p8, ())
                                      mj h
                                  · intro J74 hJ74
                                    refine wp_join_group (ts := []) (fun () m75 => m0 = m75)
                                      ?_ ?_
                                    · rintro _ ⟨⟩ m75 rfl
                                      dsimp only [Blocks.get]
                                      refine wp_join_group P_mid ?_ ?_
                                      · rintro _ ⟨lhs', htag', har', nh', ch', p6, p7, p8,
                                          ⟨⟩⟩ mj h
                                        exact hJ74 (lhs', htag', har', nh', ch', p6, p7,
                                          p8, ()) mj h
                                      · intro J76 hJ76
                                        refine wp_join_group (ts := [])
                                          (fun () m77 => m0 = m77) ?_ ?_
                                        · rintro _ ⟨⟩ m77 rfl
                                          dsimp only [Blocks.get]
                                          refine wp_join_group P_mid ?_ ?_
                                          · rintro _ ⟨lhs', htag', har', nh', ch', p6, p7,
                                              p8, ⟨⟩⟩ mj h
                                            exact hJ76 (lhs', htag', har', nh', ch', p6, p7,
                                              p8, ()) mj h
                                          · intro J78 hJ78
                                            refine wp_join_group (ts := [])
                                              (fun () m79 => m0 = m79) ?_ ?_
                                            · rintro _ ⟨⟩ m79 rfl
                                              dsimp only [Blocks.get]
                                              refine wp_join_group P_mid ?_ ?_
                                              · rintro _ ⟨lhs', htag', har', nh', ch', p6, p7,
                                                  p8, ⟨⟩⟩ mj h
                                                exact hJ78 (lhs', htag', har', nh', ch', p6,
                                                  p7, p8, ()) mj h
                                              · intro J80 hJ80
                                                refine wp_join_group (ts := [])
                                                  (fun () m81 => m0 = m81) ?_ ?_
                                                · rintro _ ⟨⟩ m81 rfl
                                                  dsimp only [Blocks.get]
                                                  exact ev_tag2_8cases_wp Γ hUnit hEquiv hEnq
                                                    hAddBin hDenseProp hg_ht rfl (ht2 hgtype)
                                                    (hstr0 hgtype) hgtype har3 har_cv har_max
                                                    hlhs_lt hlc_lt hlt_lt hle_lt
                                                    (by
                                                      rw [List.getElem?_eq_getElem hlt_v,
                                                        Option.getD_some])
                                                    (by
                                                      rw [List.getElem?_eq_getElem hle_v,
                                                        Option.getD_some])
                                                    hite hdom_all hev1_all hevff_all hok0 hm_p
                                                    hQ2 hJ80
                                                · intro J81 hJ81
                                                  exact ev_tag2_case7_wp Γ hUnit hEquiv hEnq
                                                    hg_ht rfl (ht2 hgtype) (hstr0 hgtype)
                                                    h3_tmp (by omega) (by omega) hlhs_lt
                                                    hlc_lt hlt_lt hite hok0 hm_p hQ2 hJ80
                                                    (hJ81 () m0 rfl)
                                            · intro J79 hJ79
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have htf : vsi0.values[lt.toNat]?.getD 0#8
                                                        = 0xFF#8 := by
                                                      rw [List.getElem?_eq_getElem hlt_v,
                                                        Option.getD_some]
                                                      exact t2_eqff_of_slt0 (by
                                                        simpa [List.getElem?_eq_getElem hlt_v]
                                                          using hdom_all lt.toNat hlt_lt)
                                                        (by dsimp only [lt] at *; assumption)
                                                    have hef : vsi0.values[le.toNat]?.getD 0#8
                                                        = 0xFF#8 := by
                                                      rw [List.getElem?_eq_getElem hle_v,
                                                        Option.getD_some]
                                                      exact t2_eqff_of_slt0 (by
                                                        simpa [List.getElem?_eq_getElem hle_v]
                                                          using hdom_all le.toNat hle_lt)
                                                        (by simpa using hc)
                                                    have hent :
                                                        (cnfOfClauses F_cur).EntailsClause
                                                          (cnfClause
                                                            [(lhs ^^^ 1#32).toNat]) :=
                                                      ev_entails_of_eval fun α hα => by
                                                        rw [cg_bv32_xor1_eq_litNeg,
                                                          evalLitVal_litNeg, hite α hα,
                                                          hevff_all lt.toNat hlt_lt htf α hα,
                                                          hevff_all le.toNat hle_lt hef α hα]
                                                        cases evalLitVal α lc.toNat <;> rfl
                                                    refine ev_unit_wp Γ hUnit hok0
                                                      (ev_bv32_xor1_lt_cv hlhs_lt) hent hm_p
                                                      hQ2 fun ch' h' vs' m' _ _ hok' hm' => ?_
                                                    sym => fsteps_nogrp; ftactic =>
                                                      exact ⟨h', vs', hok',
                                                        (fun h => False.elim
                                                          (Bool.noConfusion h)), hm'⟩
                                                · ftactic => exact rfl
                                                · ftactic => exact rfl
                                        · intro J77 hJ77
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have ht1_g : vsi0.values[lt.toNat]?.getD 0#8 =
                                                    1#8 := by
                                                  rw [List.getElem?_eq_getElem hlt_v,
                                                    Option.getD_some]
                                                  exact t2_eq1_of_sgt0 (by
                                                    simpa [List.getElem?_eq_getElem hlt_v]
                                                      using hdom_all lt.toNat hlt_lt)
                                                    (by dsimp only [lt] at *; assumption)
                                                have he1_g : vsi0.values[le.toNat]?.getD 0#8 =
                                                    1#8 := by
                                                  rw [List.getElem?_eq_getElem hle_v,
                                                    Option.getD_some]
                                                  exact t2_eq1_of_sgt0 (by
                                                    simpa [List.getElem?_eq_getElem hle_v]
                                                      using hdom_all le.toNat hle_lt)
                                                    (by simpa using hc)
                                                have hent : (cnfOfClauses F_cur).EntailsClause
                                                    (cnfClause [lhs.toNat]) :=
                                                  ev_entails_of_eval fun α hα => by
                                                    rw [hite α hα,
                                                      hev1_all lt.toNat hlt_lt ht1_g α hα,
                                                      hev1_all le.toNat hle_lt he1_g α hα]
                                                    cases evalLitVal α lc.toNat <;> rfl
                                                refine ev_unit_wp Γ hUnit hok0 hlhs_lt hent
                                                  hm_p hQ2
                                                  fun ch' h' vs' m' _ _ hok' hm' => ?_
                                                sym => fsteps_nogrp; ftactic => exact ⟨h',
                                                  vs', hok', (fun h => False.elim
                                                    (Bool.noConfusion h)), hm'⟩
                                            · ftactic => exact rfl
                                            · ftactic => exact rfl
                                    · intro J75 hJ75
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have htf : vsi0.values[lt.toNat]?.getD 0#8 =
                                                0xFF#8 := by
                                              rw [List.getElem?_eq_getElem hlt_v,
                                                Option.getD_some]
                                              exact t2_eqff_of_slt0 (by
                                                simpa [List.getElem?_eq_getElem hlt_v]
                                                  using hdom_all lt.toNat hlt_lt)
                                                (by dsimp only [lt] at *; assumption)
                                            have he1_g : vsi0.values[le.toNat]?.getD 0#8 =
                                                1#8 := by
                                              rw [List.getElem?_eq_getElem hle_v,
                                                Option.getD_some]
                                              exact t2_eq1_of_sgt0 (by
                                                simpa [List.getElem?_eq_getElem hle_v]
                                                  using hdom_all le.toNat hle_lt)
                                                (by simpa using hc)
                                            have heqv : LitEquiv (cnfOfClauses F_cur)
                                                lhs.toNat (lc ^^^ 1#32).toNat :=
                                              ev_litEquiv_of_eval fun α hα => by
                                                rw [hite α hα,
                                                  hevff_all lt.toNat hlt_lt htf α hα,
                                                  hev1_all le.toNat hle_lt he1_g α hα,
                                                  cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
                                                cases evalLitVal α lc.toNat <;> rfl
                                            refine ev_equiv_enq2b_wp Γ hEquiv hEnq hg_ht rfl
                                              hok0 hlhs_lt (ev_bv32_xor1_lt_cv hlc_lt) heqv
                                              hm_p hQ2 fun ch' h' vs' m' _ hok' hm' => ?_
                                            sym => fsteps_nogrp; ftactic => exact ⟨h', vs',
                                              hok', (fun h => False.elim
                                                (Bool.noConfusion h)), hm'⟩
                                        · ftactic => exact rfl
                                        · ftactic => exact rfl
                                · intro J73 hJ73
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have ht1_g : vsi0.values[lt.toNat]?.getD 0#8 = 1#8 :=
                                          by
                                            rw [List.getElem?_eq_getElem hlt_v,
                                              Option.getD_some]
                                            exact t2_eq1_of_sgt0 (by
                                              simpa [List.getElem?_eq_getElem hlt_v]
                                                using hdom_all lt.toNat hlt_lt)
                                              (by dsimp only [lt] at *; assumption)
                                        have hef : vsi0.values[le.toNat]?.getD 0#8 =
                                            0xFF#8 := by
                                          rw [List.getElem?_eq_getElem hle_v,
                                            Option.getD_some]
                                          exact t2_eqff_of_slt0 (by
                                            simpa [List.getElem?_eq_getElem hle_v]
                                              using hdom_all le.toNat hle_lt)
                                            (by simpa using hc)
                                        have heqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat
                                            lc.toNat :=
                                          ev_litEquiv_of_eval fun α hα => by
                                            rw [hite α hα,
                                              hev1_all lt.toNat hlt_lt ht1_g α hα,
                                              hevff_all le.toNat hle_lt hef α hα]
                                            cases evalLitVal α lc.toNat <;> rfl
                                        refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hok0
                                          hlhs_lt hlc_lt heqv hm_p hQ2
                                          fun ch' h' vs' m' _ hok' hm' => ?_
                                        sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                          (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                                    · ftactic => exact rfl
                                    · ftactic => exact rfl
      · ftactic => exact ⟨hi0, vsi0, hok0, fun h => False.elim (Bool.noConfusion h), hm0⟩
      · ftactic => exact ⟨hi0, vsi0, hok0, fun h => False.elim (Bool.noConfusion h), hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
