/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Modular Phases for `kissat_learn_clause` (`Proofs.Learn.LearnClausePhases`)

FrameCalc (`framecalc.check = true`) proofs for:
1. `learn_unit_wp`: `tmp_len == 1` unit chrono-backtrack, assignment, `iterating = 1`, and eager
   subsumption.
2. `learn_ins_body_wp`: inner insertion-sort loop body moving the maximum-level tail literal to
   slot `1`.
3. `learn_pre_gc_wp`: pre-add headroom check with optional `defrag` and `kissat_reduce(h, true)`.
4. `learn_retry_step_wp`: single step of the 3-step `defrag` / `reduce(true)` / `reduce_purge`
   retry ladder.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, zero hub imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Unit Branch (`tmp_len == 1`: `learn_unit_wp`) -/

private theorem hdr_set_iterating_self (h : FullHdr) : h.set_iterating h.iterating = h := by
  cases h; rfl

private theorem hdr_set_wusable_zero {h : FullHdr} (hz : h.wusable = 0#64) :
    h.set_wusable 0#64 = h := by
  cases h; dsimp only at hz; subst hz; rfl

public theorem learn_unit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {uip : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hDnl : ∀ a m Q X, detNewLevelSpec a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, backtrackAfterConflictSpec a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAsgn : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hEsub : ∀ a m Q X, eagerSubsumeSpec a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X)
    (hinv : LearnClauseOtfsInvW F0 F_cur hp h ext vs)
    (hcur_pos : 0 < h.cur_level.toNat) (htl_is1 : h.tmp_len.toNat = 1)
    (huip_0 : vs.tmp_lits[0]? = some uip) (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take h.tmp_len.toNat).map BitVec.toNat)))
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) (rs := [i64])
        "kissat_determine_new_level" (Arg.var hp, Arg.imm 0, ()) fun nlvl_res =>
      Expr.call (as := [i64, i64]) (bs := []) (rs := [i64])
        "kissat_backtrack_after_conflict" (Arg.var hp, Arg.var nlvl_res.1, ()) fun (_ : Tup Val
          []) =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var uip, ()) } fun p0 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var h.values, Arg.var p0.1, ()) }
        fun p1 =>
      Expr.load i8 (Arg.var p1.1) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p2 =>
      Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p3 =>
      Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p2.1, ()) } fun p4 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var p3.1, Arg.var p4.1, ()) } fun p5 =>
      Expr.jnz (Arg.var p5.1) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i32, i32, i32]) (bs := []) (rs := [i64])
          "kissat_assign_at_level" (Arg.var hp, Arg.var uip, Arg.imm 4294967295, Arg.imm 0, ())
          fun (_ : Tup Val []) =>
        Expr.group (sig := [[]])
          (fun _Jit => Blocks.cons
            (fun _ =>
              Expr.call (as := [i64, i64]) (bs := []) (rs := [i64])
                "kissat_eagerly_subsume_last_learned" (Arg.var hp, Arg.imm 4294967295, ())
                fun (_ : Tup Val []) => Expr.ret (rs := [i64]) (Arg.imm 1, ()))
            Blocks.nil)
          fun Jit =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 520, ()) } fun pp0 =>
          Expr.load i64 (Arg.var pp0.1) fun ldp =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var ldp, Arg.imm 0, ()) } fun cp =>
          Expr.jnz (Arg.var cp.1)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1032, ()) } fun pi0 =>
            Expr.store (Arg.imm (t := i64) 1) (Arg.var pi0.1) (Expr.jump Jit.1 ()))
            (Expr.jump Jit.1 ()))) m := by
  have hlen := hinv.lengths
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hlen.cur_vars_le
  have huip_in : 1 ≤ vs.tmp_lits.length := by
    rw [hlen.tmp_lits_len]; have := hlen.tmp_len_le; omega
  have hent_unit : (cnfOfClauses F_cur).EntailsClause (cnfClause [uip.toNat]) := by
    rwa [htl_is1, list_take1_eq huip_in huip_0] at hent
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hDnl _ _ _ _ ⟨h, _, learnMem_focus_hdr hm, ?_⟩
  let nlvl_u := detNewLevel h.cur_level h.chrono_levels 0#64
  have hnlvl_lt : nlvl_u.toNat < h.cur_level.toNat :=
    (detNewLevel_bounds hcur_pos (by simpa using hcur_pos)).2
  have hbt_in := learnMem_carve_sub backtrackArrays_subset_learn backtrackArrays_nodup hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hBt _ _ _ _ ⟨F0, F_cur, h, vs, _,
    LearnClauseLengthsOk.toBacktrack hlen, hinv.core,
    fun _ => by have := hinv.core.cur_level_le; have := hlen.trail_end_le; omega, hbt_in, ?_⟩
  intro te' prop' cl' unass' ta' ba' hl' qsi' qss' vs_bt m_bt _ hbt hm_bt
  let h_bt := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
  have hbt_sp := learnSparse_of_backtrack hinv hbt hnlvl_lt
  have hcl_lt : h_bt.cur_level.toNat < h.cur_level.toNat := by
    rw [hbt.cur_level_eq]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hnlvl_lt
  have hws1_bt : vs_bt.work_stk1 = vs.work_stk1 := hbt.unowned_eq .work_stk1 (by decide)
  have hws2_bt : vs_bt.work_stk2 = vs.work_stk2 := hbt.unowned_eq .work_stk2 (by decide)
  have htmp_bt : vs_bt.tmp_lits = vs.tmp_lits := hbt.unowned_eq .tmp_lits (by decide)
  have hm_bt' : (LearnClauseMem hp h_bt ext vs_bt ⋆ R) m_bt :=
    learnMem_merge_sub backtrackArrays_subset_learn backtrackArrays_nodup rfl hbt.unowned_eq hm_bt
  have huip_vbd : (uip.setWidth 64).toNat < vs_bt.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip.isLt; omega),
      hbt_sp.lengths.values_len]
    change uip.toNat < 2 * h.max_vars.toNat; omega
  have hbt_vp : h_bt.values = h.values := rfl
  replace hm_bt' := learnMem_extract_values hm_bt'
  rw [hbt_vp] at hm_bt'
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← hbt_vp] at hm_bt'
        exact hQ 0#64 h_bt ext vs_bt m_bt
          ⟨rfl, Or.inl rfl, rfl, Nat.le_refl _, rfl, rfl, hws1_bt, hws2_bt,
            (fun hc => by cases hc), (fun _ => hbt_sp), (fun hc => by cases hc)⟩
          (learnMem_repack_values hm_bt')
    · ftactic =>
        have huip_z : vs_bt.values[uip.toNat]?.getD 0#8 = 0#8 := by
          have hraw : (vs_bt.values[(uip.setWidth 64).toNat]'huip_vbd).signExtend 32 = 0#32 := by
            assumption
          have h0 := (i8_sext32_eq0 _).mp hraw
          have hidx : (uip.setWidth 64).toNat = uip.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip.isLt; omega)]
          rw [List.getElem?_eq_getElem (by rwa [← hidx]), Option.getD_some]
          rwa [getElem_congr_idx hidx] at h0
        rw [← hbt_vp] at hm_bt'
        replace hm_bt' := learnMem_repack_values hm_bt'
        have hte_lt : h_bt.trail_end.toNat < h_bt.cur_vars.toNat :=
          learnOtfs_trail_end_lt_of_unassigned
            (ReduceSparseCoreInvW.toLearnSparse hbt_sp.core).toLearnOtfsCoreInvW huip_lt huip_z
        have hm_as_in := learnMem_carve_sub assignLvlArrays_subset_learn
          assignLvlArrays_nodup hm_bt'
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        refine hAsgn _ _ _ _ ⟨h_bt, vs_bt, _,
          LearnClauseLengthsOk.toAssignLvl hbt_sp.lengths, hm_as_in, ?_⟩
        rw [ite_eq_right (fun hbad => by
          simp only [huip_z, ne_eq, not_true_eq_false, or_false] at hbad
          change h.cur_vars.toNat ≤ uip.toNat / 2 ∨ h.max_vars.toNat ≤ h_bt.trail_end.toNat at hbad
          change h_bt.trail_end.toNat < h.cur_vars.toNat at hte_lt; omega)]
        intro flags' unass' phases' m_f hfl' hph' _ _ hm_f
        let h_fin := assignLvlHdr h_bt 0#32 unass'
        let vs_fin := assignLvlArrVals h_bt vs_bt uip 0xFFFFFFFF#32 0#32 flags' phases'
        have hfin_sp := learnSparse_of_assignLvl hbt_sp (rsn := 0xFFFFFFFF#32) (alvl := 0#32)
          (unass' := unass') hfl' hph' huip_lt huip_z (Nat.zero_le _)
          (fun h0 => by simp at h0) (fun _ => hent_unit)
          (fun h0 _ => by simp at h0) (fun h0 _ _ => by simp at h0)
        have hm_f' : (LearnClauseMem hp h_fin ext vs_fin ⋆ R) m_f :=
          learnMem_merge_sub assignLvlArrays_subset_learn assignLvlArrays_nodup rfl
            (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm_f
        refine wp_join_state0 (fun it_v : BitVec 64 => fun m_it =>
          (LearnClauseMem hp (h_fin.set_iterating it_v) ext vs_fin ⋆ R) m_it) ?_ ?_
        · intro _ it_v m_it hm_it
          rw [Blocks.get_here]
          let h_it := h_fin.set_iterating it_v
          have hit_sp := learnSparse_of_set_iterating hfin_sp it_v
          have htmp_lt : ∀ k < h_it.tmp_len.toNat,
              (vs_fin.tmp_lits[k]?.getD 0#32).toNat < 2 * h_it.max_vars.toNat := fun k hk => by
            have hk0 : k = 0 := by change k < h.tmp_len.toNat at hk; omega
            subst hk0
            change (vs_bt.tmp_lits[0]?.getD 0#32).toNat < 2 * h.max_vars.toNat
            rw [htmp_bt, huip_0, Option.getD_some]; omega
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          refine hEsub _ _ _ _ ⟨h_it, vs_fin.lit_mark, vs_fin.values,
            vs_fin.tmp_lits, vs_fin.arena, vs_fin.last_learned, vs_fin.level, vs_fin.reason, _,
            LearnClauseSparseInvW.toEagerPre hit_sp htmp_lt (fun hlt => absurd hlt (by decide)),
            learnMem_open_eagerSub hm_it, ?_⟩
          intro ag' nr' es' ar' ll' m_sub _ hrel hll_len hll_wf hm_sub
          let h_sub := eagerSubsumeHdr h_it ag' nr' es'
          let vs_sub : ArrVals := { vs_fin with arena := ar', last_learned := ll' }
          have hsub_sp := learnSparse_of_eagerSubsume hit_sp hrel hll_len hll_wf
          have hm_sub' : (LearnClauseMem hp h_sub ext vs_sub ⋆ R) m_sub :=
            learnMem_close_eagerSub rfl hm_sub
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ 1#64 h_sub ext vs_sub m_sub
                ⟨rfl, Or.inr (Or.inl rfl), rfl, Nat.le_refl _, rfl, rfl, hws1_bt, hws2_bt,
                  (fun hc => by cases hc), (fun hc => by cases hc),
                  (fun _ => ⟨hsub_sp, hcl_lt⟩)⟩
                hm_sub'
        · intro Jit hJit
          clear hm_f
          replace hm_f' := learnMem_focus_hdr hm_f'
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hJit 1#64 _ (learnMem_unfocus_hdr ?_)
                change (Eq ((h_fin.set_iterating 1#64).toBytes.At hp) ⋆
                  (array64 (hp - 2304#64) ext ⋆ ArrSet h_fin learnClauseArrays vs_fin ⋆ R)) _
                clear hm_f'; simp only [sep_assoc]; assumption
            · ftactic =>
                exact hJit h_fin.iterating m_f
                  (by rw [hdr_set_iterating_self]; exact learnMem_unfocus_hdr hm_f')

/-! ## 2. Insertion-Sort Inner Loop Body (`learn_ins_body_wp`) -/

private theorem bv64_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 60) :
    (k * 4#64).toNat / 4 = k.toNat := by
  have h4 : (k * 4#64).toNat = 4 * k.toNat := by
    rw [BitVec.toNat_mul]; simp only [BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h4]; omega

private theorem lc_zext_lshr1_mul4_div4 (y : BitVec 32) :
    ((y.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4 = y.toNat / 2 := by
  have hy := y.isLt
  have h1 : (1#32 : BitVec 32).signExtend 64 = 1#64 := by decide
  rw [h1]
  have hsh := bv32_zext64_lshr_1 y
  rw [bv64_mul4_div4 (by rw [hsh]; omega), hsh]

public theorem learn_ins_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R_tl : Mem 64 → Prop}
    {t2 : List (BitVec 32)} {i : BitVec 64} {m2 : Mem 64} (J : Cont [i64])
    (hi : i.toNat < h.tmp_len.toNat) (hi2 : 2 ≤ i.toNat)
    (ht2 : LcTpi vs.tmp_lits t2 h.tmp_len.toNat)
    (hmax2 : ∀ k, 1 ≤ k → k < i.toNat →
      lcLv vs.level (t2[k]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32))
    (hm2 : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2 ⋆
      array (t := i32) h.level vs.level ⋆ R_tl) m2)
    (htl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htmp_len_arr : vs.tmp_lits.length = h.max_vars.toNat)
    (hll : vs.level.length = h.max_vars.toNat)
    (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hlits : ∀ k < h.tmp_len.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (ih : ∀ (i' : BitVec 64) (m' : Mem 64),
      h.tmp_len.toNat - i'.toNat < h.tmp_len.toNat - i.toNat →
      (∃ t2' : List (BitVec 32), 2 ≤ i'.toNat ∧ i'.toNat ≤ h.tmp_len.toNat ∧
        LcTpi vs.tmp_lits t2' h.tmp_len.toNat ∧
        (∀ k, 1 ≤ k → k < i'.toNat →
          lcLv vs.level (t2'[k]?.getD 0#32) ≤ lcLv vs.level (t2'[1]?.getD 0#32)) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2' ⋆
          array (t := i32) h.level vs.level ⋆ R_tl) m') → J (i', ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var i, Arg.imm 4, ()) } fun pm =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.tmp_lits, Arg.var pm.1, ()) } fun pa =>
      Expr.load i32 (Arg.var pa.1) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64, args := (Arg.var p.1,
          Arg.var p_1.1, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.1,
          Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var h.level,
          Arg.var p.1, ()) } fun p =>
      Expr.load i32 (Arg.var p.1) fun ld_1 =>
      Expr.group (sig := [[i64]])
      (fun Js => Blocks.cons
      (fun p =>
      Expr.group (sig := [[]])
      (fun _ => Blocks.cons
      (fun _ =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.tmp_lits, Arg.var p.1, ()) } fun p =>
      Expr.store (Arg.var ld) (Arg.var p.1)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var i, Arg.imm 1, ()) } fun p => Expr.jump J (Arg.var p.1, ())))
      Blocks.nil)
      fun Js_1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
          args := (Arg.var p.1, Arg.imm 1, ()) } fun p_2 =>
      Expr.jnz (Arg.var p_2.1)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var p.1, Arg.imm 1, ()) } fun p_3 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_3.1, Arg.imm 4, ()) } fun p_4 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.tmp_lits, Arg.var p_4.1, ()) } fun p_5 =>
      Expr.load i32 (Arg.var p_5.1) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_6 =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_7 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64,
          args := (Arg.var p_6.1, Arg.var p_7.1, ()) } fun p_8 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_8.1, Arg.imm 4, ()) } fun p_9 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.level, Arg.var p_9.1, ()) } fun p_10 =>
      Expr.load i32 (Arg.var p_10.1) fun ld =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var ld, Arg.var ld_1, ()) } fun p_11 =>
      Expr.jnz (Arg.var p_11.1)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.1, Arg.imm 4, ()) } fun p_12 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.tmp_lits, Arg.var p_12.1, ()) } fun p_13 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var p.1, Arg.imm 1, ()) } fun p_14 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_14.1, Arg.imm 4, ()) } fun p_15 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.tmp_lits, Arg.var p_15.1, ()) } fun p_16 =>
      Expr.load i32 (Arg.var p_16.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p_13.1)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var p.1, Arg.imm 1, ()) } fun p => Expr.jump Js.1 (Arg.var p.1, ())))
      (Expr.jump Js_1.1 ()))
      (Expr.jump Js_1.1 ()))
      Blocks.nil)
      fun Js => Expr.jump Js.1 (Arg.var i, ())) m2 := by
  unfold dimacsBound at hmv
  have ht2l := ht2.1
  have ht2_lt := lcTpi_lt ht2 (by omega) hlits
  have hi_t : i.toNat < t2.length := by omega
  have hi_idx : (i * 4#64).toNat / 4 = i.toNat := bv64_mul4_div4 (by omega)
  have hi_bd : (i * 4#64).toNat / 4 < t2.length := by rwa [hi_idx]
  let x := t2[(i * 4#64).toNat / 4]'hi_bd
  have hx_eq : x = t2[i.toNat]'hi_t := getElem_congr_idx hi_idx
  have hx_lt : x.toNat < 2 * h.cur_vars.toNat := by
    have := ht2_lt i.toNat hi
    rw [List.getElem?_eq_getElem hi_t, Option.getD_some] at this
    rwa [hx_eq]
  have hx_lidx := lc_zext_lshr1_mul4_div4 x
  have hx_lbd : ((x.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4 <
      vs.level.length := by rw [hx_lidx, hll]; omega
  have hlx_val : (vs.level[((x.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) *
      4#64).toNat / 4]'hx_lbd).toNat = lcLv vs.level x := by
    have hx_v : x.toNat / 2 < vs.level.length := by rw [hll]; omega
    rw [getElem_congr_idx (hj := hx_v) hx_lidx]
    unfold lcLv; rw [List.getElem?_eq_getElem hx_v, Option.getD_some]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i64])
        (fun st : BitVec 64 × List (BitVec 32) => (st.1, ()))
        (fun st => st.1.toNat)
        (fun (j, t3) m3 =>
          1 ≤ j.toNat ∧ j.toNat ≤ i.toNat ∧
          t3.length = vs.tmp_lits.length ∧ t3[0]? = vs.tmp_lits[0]? ∧
          ((t3.set j.toNat x).take h.tmp_len.toNat).Perm
            (vs.tmp_lits.take h.tmp_len.toNat) ∧
          (∀ k, 1 ≤ k → k ≤ i.toNat → k ≠ j.toNat →
            lcLv vs.level (t3[k]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) ∧
          (1 < j.toNat →
            lcLv vs.level (t3[1]?.getD 0#32) = lcLv vs.level (t2[1]?.getD 0#32)) ∧
          (j.toNat = 1 →
            lcLv vs.level (t2[1]?.getD 0#32) < lcLv vs.level x) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t3 ⋆
            array (t := i32) h.level vs.level ⋆ R_tl) m3) ?_ ?_
      · intro _ hL2
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hL2 (i, t2) m2 ⟨by omega, Nat.le_refl _, ht2l, ht2.2.1, ?_,
              fun k hk1 hk2 hk3 => hmax2 k hk1 (by omega), fun _ => rfl, fun h0 => by omega, hm2⟩
            rw [hx_eq, List.set_getElem_self]; exact ht2.2.2
      · intro _ ⟨j, t3⟩ m3 ⟨hj1, hji, ht3l, ht30, hp3, hA, hB, hC, hm3⟩ ih2
        dsimp only at ih2; rw [Blocks.get_here]
        have hj_t : j.toNat < t3.length := by omega
        have hj_idx : (j * 4#64).toNat / 4 = j.toNat := bv64_mul4_div4 (by omega)
        have hj_bd : (j * 4#64).toNat / 4 < t3.length := by rwa [hj_idx]
        have hjm1 : (j - 1#64).toNat + 1 = j.toNat := by
          rw [bv64_sub1_toNat (by omega)]; omega
        refine wp_join_state0 (fun _ : Unit => fun m4 =>
          m4 = m3 ∧
          (j.toNat = 1 ∨ lcLv vs.level x ≤ lcLv vs.level (t3[(j - 1#64).toNat]?.getD 0#32)))
          ?_ ?_
        · intro _ _ m4 ⟨hm4, hexit⟩
          rcases hm4.symm with rfl; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                omega
            · ftactic =>
                have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                refine ⟨t3.set j.toNat x, by omega, by omega,
                  ⟨by simp [ht3l], by rw [List.getElem?_set_ne (by omega)]; exact ht30, hp3⟩,
                  ?_, ?_⟩
                · rw [hi1]; exact lc_ins_exit hjm1 hji (by omega) hA hB hC hexit
                · rw [← hj_idx]; framecalc
        · intro Jx hJx
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hj2 : 1 < j.toNat := by
                  have h1 : (1#64 : BitVec 64).toNat < j.toNat := by assumption
                  simpa using h1
                have hb3 : ∀ k < h.tmp_len.toNat,
                    ((t3.set j.toNat x)[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
                  lcTpi_lt ⟨by simp [ht3l], by rw [List.getElem?_set_ne (by omega)]; exact ht30,
                    hp3⟩ (by omega) hlits
                have hjm1_t : (j - 1#64).toNat < t3.length := by omega
                have hjm1_idx : ((j - 1#64) * 4#64).toNat / 4 = (j - 1#64).toNat :=
                  bv64_mul4_div4 (by omega)
                have hjm1_bd : ((j - 1#64) * 4#64).toNat / 4 < t3.length := by rwa [hjm1_idx]
                let prev := t3[((j - 1#64) * 4#64).toNat / 4]'hjm1_bd
                have hprev_eq : prev = t3[(j - 1#64).toNat]'hjm1_t := getElem_congr_idx hjm1_idx
                have hprev_lt : prev.toNat < 2 * h.cur_vars.toNat := by
                  have := hb3 (j - 1#64).toNat (by omega)
                  rw [List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hjm1_t,
                    Option.getD_some] at this
                  rwa [hprev_eq]
                have hp_lidx := lc_zext_lshr1_mul4_div4 prev
                have hp_lbd : ((prev.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) *
                    4#64).toNat / 4 < vs.level.length := by rw [hp_lidx, hll]; omega
                have hplv_val : (vs.level[((prev.setWidth 64 >>>
                    (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hp_lbd).toNat =
                    lcLv vs.level (t3[(j - 1#64).toNat]?.getD 0#32) := by
                  have hpv : prev.toNat / 2 < vs.level.length := by rw [hll]; omega
                  rw [getElem_congr_idx (hj := hpv) hp_lidx]
                  unfold lcLv
                  rw [List.getElem?_eq_getElem hjm1_t, Option.getD_some, ← hprev_eq,
                    List.getElem?_eq_getElem hpv, Option.getD_some]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlt_raw : (vs.level[((prev.setWidth 64 >>>
                          (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hp_lbd).toNat
                          < (vs.level[((x.setWidth 64 >>>
                          (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hx_lbd).toNat
                          := by assumption
                      rw [hplv_val, hlx_val] at hlt_raw
                      have hv : t3[(j - 1#64).toNat]? = some prev := by
                        rw [hprev_eq]; exact List.getElem?_eq_getElem hjm1_t
                      obtain ⟨hA', hB', hC'⟩ :=
                        lc_ins_step hjm1 hj2 hji (by omega) hA hB hlt_raw prev hv
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ih2 (j - 1#64, t3.set j.toNat prev) _
                            (by dsimp only; omega)
                            ⟨by dsimp only; omega, by dsimp only; omega, by simp [ht3l],
                              by rw [List.getElem?_set_ne (by omega)]; exact ht30,
                              lc_shift' hjm1 (by omega) (by omega) (by omega) hv hp3,
                              hA', hB', hC', ?_⟩
                          rw [← hj_idx]; framecalc
                  · ftactic =>
                      have hnot : ¬ (vs.level[((prev.setWidth 64 >>>
                          (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hp_lbd).toNat
                          < (vs.level[((x.setWidth 64 >>>
                          (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hx_lbd).toNat
                          := by assumption
                      rw [hplv_val, hlx_val] at hnot
                      exact hJx () m3 ⟨rfl, Or.inr (by omega)⟩
            · ftactic =>
                have hnot : ¬ (1#64 : BitVec 64).toNat < j.toNat := by assumption
                simp only [BitVec.reduceToNat] at hnot
                exact hJx () m3 ⟨rfl, Or.inl (by omega)⟩

/-! ## 3. Pre-Add Headroom GC (`learn_pre_gc_wp`) -/

/-- Shared post-`reduce`/`reduce_purge` exit-and-guard proof used by both pre-GC and retry loop. -/
private theorem learn_gc_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt rr : BitVec 64}
    {h h_r : FullHdr} {ext_r : List (BitVec 64)} {vs vs_r : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_r : Mem 64} (J_ok : Cont [])
    (hcfg : h.CfgEq h_r) (hr_sp : LearnClauseSparseInvW F0 F_cur hp h_r ext_r vs_r)
    (_hr_dom : rr = 0#64 ∨ rr = 1#64 ∨ rr = 20#64) (hr_20 : rr = 20#64 → F0.Unsat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hr_cl_le : h_r.cur_level.toNat ≤ nlvl.toNat)
    (hr_cv : h_r.cur_vars = h.cur_vars) (hr_fu : h_r.fuel.toNat ≤ h.fuel.toNat)
    (hr_tmp : vs_r.tmp_lits = tmp_sw) (hr_tl : h_r.tmp_len = h.tmp_len)
    (hr_prb : h_r.probing = h.probing) (hr_mcl : h_r.min_clr_len = h.min_clr_len)
    (hr_ws1 : vs_r.work_stk1 = vs.work_stk1) (hr_ws2 : vs_r.work_stk2 = vs.work_stk2)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hr_pos : 0 < h_r.cur_level.toNat →
      h_r.cur_level = nlvl ∧ vs_r.values = vals_bt ∧ vs_r.level = lvl_bt ∧
      vs_r.trail = trl_bt ∧ h_r.trail_end = te_bt)
    (hm_r : (LearnClauseMem hp h_r ext_r vs_r ⋆ R) m_r)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    (hJ_ok : ∀ m', (LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_r ext_r vs_r ∧ (LearnClauseMem hp h_r ext_r vs_r ⋆ R) m') → J_ok () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var rr, Arg.imm 20, ()) } fun c20 =>
      Expr.jnz (Arg.var c20.1) (Expr.ret (Arg.imm 20, ()))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
            args := (Arg.var rr, Arg.imm 1, ()) } fun cn1 =>
        Expr.jnz (Arg.var cn1.1) (Expr.ret (Arg.imm 0, ()))
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 160, ()) } fun pcl =>
          Expr.load i64 (Arg.var pcl.1) fun cl =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (Arg.var cl, Arg.var nlvl, ()) } fun cne =>
          Expr.jnz (Arg.var cne.1) (Expr.ret (Arg.imm 1, ()))
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var uip, ()) } fun pu0 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var h.values, Arg.var pu0.1, ()) } fun pu1 =>
            Expr.load i8 (Arg.var pu1.1) fun ld =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8,
                args := (Arg.imm 0, ()) } fun pz =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32,
                args := (Arg.var ld, ()) } fun ps0 =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32,
                args := (Arg.var pz.1, ()) } fun ps1 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var ps0.1, Arg.var ps1.1, ()) } fun pu_ne =>
            Expr.jnz (Arg.var pu_ne.1) (Expr.ret (Arg.imm 1, ()))
              (Expr.jump J_ok ()))))) m_r := by
  have hcl_lt_h : h_r.cur_level.toNat < h.cur_level.toNat := Nat.lt_of_le_of_lt hr_cl_le hnlvl_lt
  have hvals_ptr : h_r.values = h.values := congrArg FullHdrCfg.values hcfg
  have huip_vbd : (uip.setWidth 64).toNat < vs_r.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip.isLt; omega),
      hr_sp.lengths.values_len]
    have hcv_le := hr_sp.lengths.cur_vars_le; rw [hr_cv] at hcv_le; omega
  replace hm_r := learnMem_focus_hdr hm_r
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h20 : rr = 20#64 := by assumption
        exact hQ 20#64 h_r ext_r vs_r m_r
          ⟨hcfg, Or.inr (Or.inr rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2,
            (fun _ => ⟨hr_20 h20, hr_sp, hcl_lt_h⟩),
            (fun hc => by cases hc), (fun hc => by cases hc)⟩
          (learnMem_unfocus_hdr hm_r)
    · ftactic =>
        exact hQ 0#64 h_r ext_r vs_r m_r
          ⟨hcfg, Or.inl rfl, hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2,
            (fun hc => by cases hc), (fun _ => hr_sp), (fun hc => by cases hc)⟩
          (learnMem_unfocus_hdr hm_r)
    · ftactic =>
        exact hQ 1#64 h_r ext_r vs_r m_r
          ⟨hcfg, Or.inr (Or.inl rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2,
            (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => ⟨hr_sp, hcl_lt_h⟩)⟩
          (learnMem_unfocus_hdr hm_r)
    · ftactic =>
        have hcl_eq : h_r.cur_level = nlvl := by assumption
        replace hm_r := learnMem_extract_values (learnMem_unfocus_hdr hm_r)
        rw [hvals_ptr] at hm_r
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← hvals_ptr] at hm_r
              exact hQ 1#64 h_r ext_r vs_r m_r
                ⟨hcfg, Or.inr (Or.inl rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2,
                  (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => ⟨hr_sp, hcl_lt_h⟩)⟩
                (learnMem_repack_values hm_r)
          · ftactic =>
              rw [← hvals_ptr] at hm_r
              obtain ⟨_, hr_vals, hr_lvl, hr_trl, hr_te⟩ := hr_pos (hcl_eq ▸ hnlvl_pos)
              exact ⟨⟨hcfg, hr_sp, hcl_eq, hr_cv, hr_fu, hr_tmp, hr_tl, hr_vals, hr_lvl, hr_trl,
                hr_te, hr_prb, hr_mcl, hr_ws1, hr_ws2⟩, learnMem_repack_values hm_r⟩

/-- Helper executing `if (h->wusable > 0) kissat_defrag_vectors(h);` and jumping to `Jd`. -/
private theorem learn_opt_defrag_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt : BitVec 64}
    {h h_c : FullHdr} {ext_c : List (BitVec 64)} {vs vs_c : ArrVals}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_c : Mem 64} (Jd : Cont [])
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hpre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_c ext_c vs_c)
    (hm_c : (LearnClauseMem hp h_c ext_c vs_c ⋆ R) m_c)
    (hJd : ∀ h_d vs_d m_d,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_d ext_c vs_d →
      (LearnClauseMem hp h_d ext_c vs_d ⋆ R) m_d → Jd () m_d) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 464, ()) } fun pw =>
      Expr.load i64 (Arg.var pw.1) fun wu =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
          args := (Arg.var wu, Arg.imm 0, ()) } fun cwu =>
      Expr.jnz (Arg.var cwu.1)
        (Expr.call (as := [i64]) (bs := []) (rs := [i64])
          "kissat_defrag_vectors" (Arg.var hp, ()) fun (_ : Tup Val []) => Expr.jump Jd ())
        (Expr.jump Jd ())) m_c := by
  replace hm_c := learnMem_focus_hdr hm_c
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm_d_in := learnMem_carve_sub watchSortArrays_subset_learn watchSortArrays_nodup
          (learnMem_unfocus_hdr hm_c)
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        refine hDefrag _ _ _ _ ⟨h_c, vs_c, _,
          LearnClauseLengthsOk.toWatchSort hpre.sparse.lengths,
          SparseWatchesInv.toLayout hpre.sparse.core.watches, hm_d_in, ?_⟩
        intro wvec' wstk' wsort' wlen' m_d _ _ hwl' hlay' _ hsame' hm_d
        let h_d := defragHdr h_c wlen'
        let vs_d : ArrVals :=
          { vs_c with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        have hm_d' : (LearnClauseMem hp h_d ext_c vs_d ⋆ R) m_d :=
          learnMem_merge_sub watchSortArrays_subset_learn watchSortArrays_nodup rfl
            (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm_d
        have hd_sp := learnSparse_of_defrag hpre.sparse hwl' hlay' hsame'
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJd h_d vs_d m_d
              ⟨hpre.cfg_eq, hd_sp, hpre.cur_level_eq, hpre.cur_vars_eq, hpre.fuel_le, hpre.tmp_eq,
                hpre.tmp_len_eq, hpre.vals_eq, hpre.lvl_eq, hpre.trl_eq, hpre.te_eq,
                hpre.probing_eq, hpre.min_clr_len_eq, hpre.work_stk1_eq, hpre.work_stk2_eq⟩
              hm_d'
    · ftactic => exact hJd h_c vs_c m_c hpre (learnMem_unfocus_hdr hm_c)

public theorem learn_pre_gc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt : BitVec 64}
    {h h_bt : FullHdr} {ext : List (BitVec 64)} {vs vs_bt : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_bt : Mem 64}
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, reduceSpec a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hbt_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_bt ext vs_bt)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hm_bt : (LearnClauseMem hp h_bt ext vs_bt ⋆ R) m_bt)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    {k : Expr Val Cont [i64]}
    (hk : ∀ h_gc ext_gc vs_gc m_gc,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_gc ext_gc vs_gc →
      (LearnClauseMem hp h_gc ext_gc vs_gc ⋆ R) m_gc → wp Γ Q X k m_gc) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _Jgc => Blocks.cons (fun _ => k) Blocks.nil)
        (fun Jgc =>
          Expr.group (sig := [[]])
            (fun _Jin => Blocks.cons
              (fun _ =>
                Expr.group (sig := [[]])
                  (fun _Jdef => Blocks.cons
                    (fun _ =>
                      Expr.group (sig := [[]])
                        (fun _J3 => Blocks.cons (fun _ => Expr.jump Jgc.1 ()) Blocks.nil)
                        (fun J3 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hp, Arg.imm 48, ()) } fun p0 =>
                          Expr.load i64 (Arg.var p0.1) fun alen =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hp, Arg.imm 192, ()) } fun p1 =>
                          Expr.load i64 (Arg.var p1.1) fun tlen =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var alen, Arg.var tlen, ()) } fun p2 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var p2.1, Arg.imm 8, ()) } fun p3 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hp, Arg.imm 32, ()) } fun p4 =>
                          Expr.load i64 (Arg.var p4.1) fun acap =>
                          Expr.let_
                            { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                              args := (Arg.var p3.1, Arg.var acap, ()) } fun p5 =>
                          Expr.jnz (Arg.var p5.1)
                            (Expr.call (as := [i64, .bool]) (bs := [i64]) (rs := [i64])
                              "kissat_reduce" (Arg.var hp, Arg.imm true, ()) fun rr =>
                            Expr.let_
                              { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var rr.1, Arg.imm 20, ()) } fun c20 =>
                            Expr.jnz (Arg.var c20.1) (Expr.ret (Arg.imm 20, ()))
                              (Expr.let_
                                { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                  args := (Arg.var rr.1, Arg.imm 1, ()) } fun cn1 =>
                              Expr.jnz (Arg.var cn1.1) (Expr.ret (Arg.imm 0, ()))
                                (Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var hp, Arg.imm 160, ()) } fun pcl =>
                                Expr.load i64 (Arg.var pcl.1) fun cl =>
                                Expr.let_
                                  { sig := [i64, i64],
                                    code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                    args := (Arg.var cl, Arg.var nlvl, ()) } fun cne =>
                                Expr.jnz (Arg.var cne.1) (Expr.ret (Arg.imm 1, ()))
                                  (Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var uip, ()) } fun pu0 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var h.values, Arg.var pu0.1, ()) } fun pu1 =>
                                  Expr.load i8 (Arg.var pu1.1) fun ld =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.trunc 32 8,
                                      args := (Arg.imm 0, ()) } fun pz =>
                                  Expr.let_
                                    { sig := [i8], code := OpCode.sext 8 32,
                                      args := (Arg.var ld, ()) } fun ps0 =>
                                  Expr.let_
                                    { sig := [i8], code := OpCode.sext 8 32,
                                      args := (Arg.var pz.1, ()) } fun ps1 =>
                                  Expr.let_
                                    { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                      args := (Arg.var ps0.1, Arg.var ps1.1, ()) } fun pu_ne =>
                                  Expr.jnz (Arg.var pu_ne.1) (Expr.ret (Arg.imm 1, ()))
                                    (Expr.jump J3.1 ())))))
                            (Expr.jump J3.1 ())))
                    Blocks.nil)
                  (fun Jdef =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 464, ()) } fun pw =>
                    Expr.load i64 (Arg.var pw.1) fun wu =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var wu, Arg.imm 0, ()) } fun cwu =>
                    Expr.jnz (Arg.var cwu.1)
                      (Expr.call (as := [i64]) (bs := []) (rs := [i64])
                        "kissat_defrag_vectors" (Arg.var hp, ()) fun (_ : Tup Val []) =>
                        Expr.jump Jdef.1 ())
                      (Expr.jump Jdef.1 ())))
              Blocks.nil)
            (fun J_in =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 48, ()) } fun pa =>
              Expr.load i64 (Arg.var pa.1) fun alen =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 192, ()) } fun pt =>
              Expr.load i64 (Arg.var pt.1) fun tlen =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var alen, Arg.var tlen, ()) } fun p1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p1.1, Arg.imm 8, ()) } fun p2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 32, ()) } fun pc =>
              Expr.load i64 (Arg.var pc.1) fun acap =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                  args := (Arg.var p2.1, Arg.var acap, ()) } fun cmp1 =>
              Expr.jnz (Arg.var cmp1.1) (Expr.jump J_in.1 ())
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 40, ()) } fun pwc =>
                Expr.load i64 (Arg.var pwc.1) fun wcap =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 56, ()) } fun pwl =>
                Expr.load i64 (Arg.var pwl.1) fun wlen =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var wcap, Arg.var wlen, ()) } fun pd =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var pd.1, Arg.imm 32, ()) } fun cmp2 =>
                Expr.jnz (Arg.var cmp2.1) (Expr.jump J_in.1 ()) (Expr.jump Jgc.1 ()))))) m_bt := by
  refine wp_join_state0 (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_gc =>
    LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 st.2.1 st.2.2 ∧
    (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆ R) m_gc) ?_ ?_
  · intro _ ⟨h_gc, ext_gc, vs_gc⟩ m_gc ⟨hgc_pre, hm_gc⟩
    dsimp only at hgc_pre hm_gc; rw [Blocks.get_here]
    exact hk h_gc ext_gc vs_gc m_gc hgc_pre hm_gc
  · intro Jgc hJgc
    refine wp_join_state0 (fun _ : Unit => fun m_in => m_in = m_bt) ?_ ?_
    · intro _ _ m_in hmin
      rcases hmin.symm with rfl; rw [Blocks.get_here]
      refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
        LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 ext st.2 ∧
        (LearnClauseMem hp st.1 ext st.2 ⋆ R) m_d) ?_ ?_
      · intro _ ⟨h_d, vs_d⟩ m_d ⟨hd_pre, hm_d⟩
        dsimp only at hd_pre hm_d; rw [Blocks.get_here]
        refine wp_join_state0 (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_3 =>
          LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 st.2.1 st.2.2 ∧
          (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆ R) m_3) ?_ ?_
        · intro _ ⟨h_3, ext_3, vs_3⟩ m_3 ⟨h3_pre, hm_3⟩
          dsimp only at h3_pre hm_3; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hJgc (h_3, ext_3, vs_3) m_3 ⟨h3_pre, hm_3⟩
        · intro J3 hJ3
          replace hm_d := learnMem_focus_hdr hm_d
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hm_r_in := learnMem_carve_ext_sub reduceArrays_subset_learnClause
                  reduceArrays_nodup (learnMem_unfocus_hdr hm_d)
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                refine hRed _ _ _ _ ⟨F0, F_cur, h_d, ext, vs_d, _,
                  hd_pre.sparse.toReduceInvW, hm_r_in, ?_⟩
                intro rr h_r ext_r vs_r m_r _ _ hr_dom _ hr_fu _ _ hr_20 _ hr_force hm_r
                have hf := hr_force rfl
                let vs_p := patchArrs vs_d reduceArrays vs_r
                have hsp_p := learnSparse_of_reduce hd_pre.sparse hf
                have hm_p : (LearnClauseMem hp h_r ext_r vs_p ⋆ R) m_r :=
                  learnMem_merge_patch_ext_sub reduceArrays_subset_learnClause reduceArrays_nodup
                    hf.cfg_eq hm_r
                have hws1_p : vs_p.work_stk1 = vs.work_stk1 :=
                  (patchArrs_mem vs_d reduceArrays vs_r (a := .work_stk1) (by decide)).trans
                    (hf.work_stk1_eq.trans hd_pre.work_stk1_eq)
                have hws2_p : vs_p.work_stk2 = vs.work_stk2 :=
                  (patchArrs_mem vs_d reduceArrays vs_r (a := .work_stk2) (by decide)).trans
                    (hf.work_stk2_eq.trans hd_pre.work_stk2_eq)
                have htmp_p : vs_p.tmp_lits = tmp_sw :=
                  (patchArrs_not_mem vs_d reduceArrays vs_r (a := .tmp_lits) (by decide)).trans
                    hd_pre.tmp_eq
                exact learn_gc_check_wp J3 (hd_pre.cfg_eq.trans hf.cfg_eq) hsp_p hr_dom hr_20
                  hnlvl_pos hnlvl_lt (by rw [← hd_pre.cur_level_eq]; exact hf.cur_level_le)
                  (hf.cur_vars_eq.trans hd_pre.cur_vars_eq) (Nat.le_trans hr_fu hd_pre.fuel_le)
                  htmp_p (hf.tmp_len_eq.trans hd_pre.tmp_len_eq)
                  (hf.probing_eq.trans hd_pre.probing_eq)
                  (hf.min_clr_len_eq.trans hd_pre.min_clr_len_eq) hws1_p hws2_p huip_lt
                  (fun hpos => by
                    obtain ⟨h1, h2, h3, h4, _, h6⟩ := hf.trail_pres hpos
                    exact ⟨h1.trans hd_pre.cur_level_eq,
                      (patchArrs_mem vs_d reduceArrays vs_r (a := .values) (by decide)).trans
                        (h2.trans hd_pre.vals_eq),
                      (patchArrs_mem vs_d reduceArrays vs_r (a := .level) (by decide)).trans
                        (h3.trans hd_pre.lvl_eq),
                      (patchArrs_mem vs_d reduceArrays vs_r (a := .trail) (by decide)).trans
                        (h4.trans hd_pre.trl_eq),
                      h6.trans hd_pre.te_eq⟩)
                  hm_p hQ (fun m' hst => hJ3 (h_r, ext_r, vs_p) m' hst)
            · ftactic => exact hJ3 (h_d, ext, vs_d) m_d ⟨hd_pre, learnMem_unfocus_hdr hm_d⟩
      · intro Jdef hJdef
        exact learn_opt_defrag_wp Jdef hDefrag hbt_pre hm_bt
          (fun h_d vs_d m_d hd hm => hJdef (h_d, vs_d) m_d ⟨hd, hm⟩)
    · intro J_in hJ_in
      have hm_btf := learnMem_focus_hdr hm_bt
      clear hm_bt
      sym =>
        fsteps_nogrp
        · ftactic => exact hJ_in () m_bt rfl
        · ftactic => exact hJ_in () m_bt rfl
        · ftactic =>
            exact hJgc (h_bt, ext, vs_bt) m_bt ⟨hbt_pre, learnMem_unfocus_hdr hm_btf⟩

/-! ## 4. 3-Step Retry Loop Step (`learn_retry_step_wp`) -/

public theorem learn_retry_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl step te_bt : BitVec 64}
    {h h_lp : FullHdr} {ext_lp : List (BitVec 64)} {vs vs_lp : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, reduceSpec a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hRedPurge : ∀ a m Q X, reducePurgeSpec a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X)
    (hlp_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_lp ext_lp vs_lp)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hmL : (LearnClauseMem hp h_lp ext_lp vs_lp ⋆ R) mL)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m')
    (J1 : Cont [])
    (hJ1 : ∀ h_pre ext_pre vs_pre m_pre,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_pre ext_pre vs_pre →
      (LearnClauseMem hp h_pre ext_pre vs_pre ⋆ R) m_pre → J1 () m_pre) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var step, Arg.imm 0, ()) } fun cs0 =>
      Expr.jnz (Arg.var cs0.1)
        (Expr.group (sig := [[]])
          (fun _Jd => Blocks.cons (fun _ => Expr.jump J1 ()) Blocks.nil)
          (fun Jd =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 464, ()) } fun pw =>
            Expr.load i64 (Arg.var pw.1) fun wu =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                args := (Arg.var wu, Arg.imm 0, ()) } fun cwu =>
            Expr.jnz (Arg.var cwu.1)
              (Expr.call (as := [i64]) (bs := []) (rs := [i64])
                "kissat_defrag_vectors" (Arg.var hp, ()) fun (_ : Tup Val []) =>
                Expr.jump Jd.1 ())
              (Expr.jump Jd.1 ())))
        (Expr.group (sig := [[i64]])
          (fun _Jr => Blocks.cons
            (fun gr =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var gr.1, Arg.imm 20, ()) } fun c20 =>
              Expr.jnz (Arg.var c20.1) (Expr.ret (Arg.imm 20, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var gr.1, Arg.imm 1, ()) } fun cn1 =>
                Expr.jnz (Arg.var cn1.1) (Expr.ret (Arg.imm 0, ()))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 160, ()) } fun pcl =>
                  Expr.load i64 (Arg.var pcl.1) fun cl =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var cl, Arg.var nlvl, ()) } fun cne =>
                  Expr.jnz (Arg.var cne.1) (Expr.ret (Arg.imm 1, ()))
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var uip, ()) } fun pu0 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.values, Arg.var pu0.1, ()) } fun pu1 =>
                    Expr.load i8 (Arg.var pu1.1) fun ld =>
                    Expr.let_
                      { sig := [i32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 0, ()) } fun pz =>
                    Expr.let_
                      { sig := [i8], code := OpCode.sext 8 32,
                        args := (Arg.var ld, ()) } fun ps0 =>
                    Expr.let_
                      { sig := [i8], code := OpCode.sext 8 32,
                        args := (Arg.var pz.1, ()) } fun ps1 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var ps0.1, Arg.var ps1.1, ()) } fun pune =>
                    Expr.jnz (Arg.var pune.1) (Expr.ret (Arg.imm 1, ())) (Expr.jump J1 ())))))
            Blocks.nil)
          (fun Jr =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var step, Arg.imm 1, ()) } fun cs1 =>
            Expr.jnz (Arg.var cs1.1)
              (Expr.call (as := [i64, .bool]) (bs := [i64]) (rs := [i64])
                "kissat_reduce" (Arg.var hp, Arg.imm true, ()) fun gr =>
                Expr.jump Jr.1 (Arg.var gr.1, ()))
              (Expr.call (as := [i64]) (bs := [i64]) (rs := [i64])
                "kissat_reduce_purge" (Arg.var hp, ()) fun gr =>
                Expr.jump Jr.1 (Arg.var gr.1, ()))))) mL := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
          LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 ext_lp st.2 ∧
          (LearnClauseMem hp st.1 ext_lp st.2 ⋆ R) m_d) ?_ ?_
        · intro _ ⟨h_d, vs_d⟩ m_d ⟨hd_pre, hm_d⟩
          dsimp only at hd_pre hm_d; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hJ1 h_d ext_lp vs_d m_d hd_pre hm_d
        · intro Jd hJd
          exact learn_opt_defrag_wp Jd hDefrag hlp_pre hmL
            (fun h_d vs_d m_d hd hm => hJd (h_d, vs_d) m_d ⟨hd, hm⟩)
    · ftactic =>
        refine wp_join_state (ts := [i64])
          (fun st : BitVec 64 × FullHdr × List (BitVec 64) × ArrVals => (st.1, ()))
          (fun (gr, h_r, ext_r, vs_r) m_r =>
            h.CfgEq h_r ∧ LearnClauseSparseInvW F0 F_cur hp h_r ext_r vs_r ∧
            (gr = 0#64 ∨ gr = 1#64 ∨ gr = 20#64) ∧ (gr = 20#64 → F0.Unsat) ∧
            h_r.cur_level.toNat ≤ nlvl.toNat ∧ h_r.cur_vars = h.cur_vars ∧
            h_r.fuel.toNat ≤ h.fuel.toNat ∧ vs_r.tmp_lits = tmp_sw ∧ h_r.tmp_len = h.tmp_len ∧
            h_r.probing = h.probing ∧ h_r.min_clr_len = h.min_clr_len ∧
            vs_r.work_stk1 = vs.work_stk1 ∧ vs_r.work_stk2 = vs.work_stk2 ∧
            (0 < h_r.cur_level.toNat →
              h_r.cur_level = nlvl ∧ vs_r.values = vals_bt ∧ vs_r.level = lvl_bt ∧
              vs_r.trail = trl_bt ∧ h_r.trail_end = te_bt) ∧
            (LearnClauseMem hp h_r ext_r vs_r ⋆ R) m_r) ?_ ?_
        · intro _ ⟨gr, h_r, ext_r, vs_r⟩ m_r
            ⟨hcfg, hr_sp, hr_dom, hr_20, hr_cl, hr_cv, hr_fu, hr_tmp, hr_tl, hr_prb, hr_mcl,
              hr_ws1, hr_ws2, hr_pos, hm_r⟩
          rw [Blocks.get_here]
          exact learn_gc_check_wp J1 hcfg hr_sp hr_dom hr_20 hnlvl_pos hnlvl_lt hr_cl hr_cv hr_fu
            hr_tmp hr_tl hr_prb hr_mcl hr_ws1 hr_ws2 huip_lt hr_pos hm_r hQ
            (fun m' ⟨hpre', hm'⟩ => hJ1 h_r ext_r vs_r m' hpre' hm')
        · intro Jr hJr
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hm_r_in := learnMem_carve_ext_sub reduceArrays_subset_learnClause
                  reduceArrays_nodup hmL
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                refine hRed _ _ _ _ ⟨F0, F_cur, h_lp, ext_lp, vs_lp, _,
                  hlp_pre.sparse.toReduceInvW, hm_r_in, ?_⟩
                intro rr h_r ext_r vs_r m_r _ _ hr_dom _ hr_fu _ _ hr_20 _ hr_force hm_r
                have hf := hr_force rfl
                let vs_p := patchArrs vs_lp reduceArrays vs_r
                have hsp_p := learnSparse_of_reduce hlp_pre.sparse hf
                have hm_p : (LearnClauseMem hp h_r ext_r vs_p ⋆ R) m_r :=
                  learnMem_merge_patch_ext_sub reduceArrays_subset_learnClause reduceArrays_nodup
                    hf.cfg_eq hm_r
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJr (rr, h_r, ext_r, vs_p) m_r
                      ⟨hlp_pre.cfg_eq.trans hf.cfg_eq, hsp_p, hr_dom, hr_20,
                        by rw [← hlp_pre.cur_level_eq]; exact hf.cur_level_le,
                        hf.cur_vars_eq.trans hlp_pre.cur_vars_eq,
                        Nat.le_trans hr_fu hlp_pre.fuel_le,
                        (patchArrs_not_mem vs_lp reduceArrays vs_r (a := .tmp_lits)
                          (by decide)).trans hlp_pre.tmp_eq,
                        hf.tmp_len_eq.trans hlp_pre.tmp_len_eq,
                        hf.probing_eq.trans hlp_pre.probing_eq,
                        hf.min_clr_len_eq.trans hlp_pre.min_clr_len_eq,
                        (patchArrs_mem vs_lp reduceArrays vs_r (a := .work_stk1)
                          (by decide)).trans (hf.work_stk1_eq.trans hlp_pre.work_stk1_eq),
                        (patchArrs_mem vs_lp reduceArrays vs_r (a := .work_stk2)
                          (by decide)).trans (hf.work_stk2_eq.trans hlp_pre.work_stk2_eq),
                        fun hpos => by
                          obtain ⟨h1, h2, h3, h4, _, h6⟩ := hf.trail_pres hpos
                          exact ⟨h1.trans hlp_pre.cur_level_eq,
                            (patchArrs_mem vs_lp reduceArrays vs_r (a := .values)
                              (by decide)).trans (h2.trans hlp_pre.vals_eq),
                            (patchArrs_mem vs_lp reduceArrays vs_r (a := .level)
                              (by decide)).trans (h3.trans hlp_pre.lvl_eq),
                            (patchArrs_mem vs_lp reduceArrays vs_r (a := .trail)
                              (by decide)).trans (h4.trans hlp_pre.trl_eq),
                            h6.trans hlp_pre.te_eq⟩,
                        hm_p⟩
            · ftactic =>
                have hm_r_in := learnMem_carve_ext_sub reducePurgeArrays_subset_learn
                  reducePurgeArrays_nodup hmL
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                refine hRedPurge _ _ _ _ ⟨F0, F_cur, h_lp, ext_lp, vs_lp, _,
                  LearnClauseSparseInvW.toReducePurgeInvW hlp_pre.sparse, hm_r_in, ?_⟩
                intro rr h_r ext_r vs_r m_r hpst hm_r
                let vs_p := patchArrs vs_lp reducePurgeArrays vs_r
                have hsp_p := learnSparse_of_reducePurge hlp_pre.sparse hpst
                have hm_p : (LearnClauseMem hp h_r ext_r vs_p ⋆ R) m_r :=
                  learnMem_merge_patch_ext_sub reducePurgeArrays_subset_learn
                    reducePurgeArrays_nodup hpst.cfg_eq hm_r
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJr (rr, h_r, ext_r, vs_p) m_r
                      ⟨hlp_pre.cfg_eq.trans hpst.cfg_eq, hsp_p, hpst.ret_cases, hpst.unsat_of_20,
                        by rw [← hlp_pre.cur_level_eq]; exact hpst.cur_level_le,
                        hpst.cur_vars_eq.trans hlp_pre.cur_vars_eq,
                        Nat.le_trans hpst.fuel_le hlp_pre.fuel_le,
                        (patchArrs_not_mem vs_lp reducePurgeArrays vs_r (a := .tmp_lits)
                          (by decide)).trans hlp_pre.tmp_eq,
                        hpst.tmp_len_eq.trans hlp_pre.tmp_len_eq,
                        hpst.probing_eq.trans hlp_pre.probing_eq,
                        hpst.min_clr_len_eq.trans hlp_pre.min_clr_len_eq,
                        (patchArrs_not_mem vs_lp reducePurgeArrays vs_r (a := .work_stk1)
                          (by decide)).trans hlp_pre.work_stk1_eq,
                        (patchArrs_not_mem vs_lp reducePurgeArrays vs_r (a := .work_stk2)
                          (by decide)).trans hlp_pre.work_stk2_eq,
                        fun hpos => by
                          obtain ⟨h1, h2, h3, h4, _, h6⟩ := hpst.trail_pres hpos
                          exact ⟨h1.trans hlp_pre.cur_level_eq,
                            (patchArrs_mem vs_lp reducePurgeArrays vs_r (a := .values)
                              (by decide)).trans (h2.trans hlp_pre.vals_eq),
                            (patchArrs_mem vs_lp reducePurgeArrays vs_r (a := .level)
                              (by decide)).trans (h3.trans hlp_pre.lvl_eq),
                            (patchArrs_mem vs_lp reducePurgeArrays vs_r (a := .trail)
                              (by decide)).trans (h4.trans hlp_pre.trl_eq),
                            h6.trans hlp_pre.te_eq⟩,
                        hm_p⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
