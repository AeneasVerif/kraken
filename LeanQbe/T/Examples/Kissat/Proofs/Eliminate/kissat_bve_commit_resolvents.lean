/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `kissat_bve_commit_resolvents`
(`Proofs.Eliminate.kissat_bve_commit_resolvents`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Lib

c0_arr_set_lens!

/-! ## 1. State Package & Extracted Sub-Expressions -/

private structure CommitStateOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop where
  frame : BveCommitFrame h0 h
  bounds : DenseHdrBounds h
  arr_lens : ArrLensOk h bveCommitArrs vs
  witness : CoreWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  refs_mono : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
    cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  scr_eq : vs.scratch_buf = vs0.scratch_buf
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?

private abbrev CommitMem (F : ElimExtraFrame) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ F hp h ⋆ R) m

private theorem commitMem_read_scr {F : ElimExtraFrame} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hscr : vs.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem F hp h vs R m) :
    ∃ R_sub, (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆ R_sub) m ∧
      (Unit → CommitMem F hp h vs R m) := by
  have hsave : Unit → CommitMem F hp h vs R m := fun _ => hm
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_eq_wsAt h0 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice .scratch_buf at hm; dsimp only [ArrVals.get] at hm; rw [hscr] at hm
  exact ⟨_, fperm% hm, hsave⟩

private theorem commitMem_read_ar_scr {F : ElimExtraFrame} {hp ar_p : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {arK : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hp_ar : ar_p = h0.arena)
    (har : vs.arena = arK) (hscr : vs.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem F hp h vs R m) :
    ∃ R_sub, (array (t := i32) ar_p arK ⋆
      array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆ R_sub) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_eq_wsAt h0 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice [.arena, .scratch_buf] at hm; dsimp only [ArrVals.get] at hm
  rw [har, hscr, ← hp_ar] at hm
  exact ⟨_, fperm% hm⟩

private theorem commitMem_read_ar {F : ElimExtraFrame} {hp ar_p : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {arK : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp_ar : h.arena = ar_p) (har : vs.arena = arK) (hm : CommitMem F hp h vs R m) :
    ∃ R_sub, (array (t := i32) ar_p arK ⋆ R_sub) m := by
  unfold CommitMem at hm
  rw [arrSet_eq_wsAt h bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice .arena at hm; dsimp only [ArrVals.get] at hm; rw [hp_ar, har] at hm
  exact ⟨_, fperm% hm⟩

private theorem commitMem_read_tmp {F : ElimExtraFrame} {hp : BitVec 64}
    {h0 h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    ∃ R_sub, (array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ R_sub) m := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_eq_wsAt h0 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice .tmp_lits at hm; dsimp only [ArrVals.get] at hm
  exact ⟨_, fperm% hm⟩

private theorem commitMem_read_hdr_tmp_wv {F : ElimExtraFrame} {hp : BitVec 64}
    {h0 h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CommitMem F hp h vs R m) :
    ∃ R_sub, (Eq (h.At hp) ⋆ array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ R_sub) m ∧
      (Unit → CommitMem F hp h vs R m) := by
  have hpwv : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hsave : Unit → CommitMem F hp h vs R m := fun _ => hm
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_eq_wsAt h0 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice [.tmp_lits, .watch_vec] at hm; dsimp only [ArrVals.get] at hm; rw [← hpwv] at hm
  exact ⟨_, fperm% hm, hsave⟩

private theorem commitMem_lens_ws2 {F : ElimExtraFrame} {hp : BitVec 64}
    {h1 : FullHdr} {vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CommitMem F hp h1 vs1 R m) :
    ∃ R_sub, (Eq (h1.At hp) ⋆ array (t := i32) h1.work_stk2 vs1.work_stk2 ⋆ R_sub) m ∧
      ∀ ws2' m', (Eq (h1.At hp) ⋆ array (t := i32) h1.work_stk2 ws2' ⋆ R_sub) m' →
        CommitMem F hp h1 { vs1 with work_stk2 := ws2' } R m' := by
  unfold CommitMem at hm
  rw [arrSet_eq_wsAt h1 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice .work_stk2 at hm; dsimp only [ArrVals.get] at hm
  refine ⟨_, fperm% hm, fun ws2' m' hm' => ?_⟩
  have h1' : (Eq (h1.At hp) ⋆ (array (t := i32) h1.work_stk2 ws2' ⋆
      Ws.Rest (arrSetLens h1 bveCommitArrs bveCommitArrs_nodup).toStateLens vs1 [.work_stk2]) ⋆
      F hp h1 ⋆ R) m' := fperm% hm'
  unfocus_slice at h1'
  rw [wsAt_eq_arrSet h1 bveCommitArrs bveCommitArrs_nodup] at h1'
  dsimp only [SetLens.set, id, ArrVals.set] at h1'
  unfold CommitMem; fperm h1'

private theorem commitMem_lens_wv_ws2 {F : ElimExtraFrame} {hp wv_p : BitVec 64}
    {h1 : FullHdr} {vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hpwv : h1.watch_vec = wv_p) (hm : CommitMem F hp h1 vs1 R m) :
    ∃ R_sub, (Eq (h1.At hp) ⋆ array (t := i32) wv_p vs1.watch_vec ⋆
        array (t := i32) h1.work_stk2 vs1.work_stk2 ⋆ R_sub) m ∧
      ∀ ws2' m', (Eq (h1.At hp) ⋆ array (t := i32) wv_p vs1.watch_vec ⋆
          array (t := i32) h1.work_stk2 ws2' ⋆ R_sub) m' →
        CommitMem F hp h1 { vs1 with work_stk2 := ws2' } R m' := by
  unfold CommitMem at hm
  rw [arrSet_eq_wsAt h1 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice [.watch_vec, .work_stk2] at hm; dsimp only [ArrVals.get] at hm; rw [hpwv] at hm
  refine ⟨_, fperm% hm, fun ws2' m' hm' => ?_⟩
  rw [← hpwv] at hm'
  have h1' : (Eq (h1.At hp) ⋆ (array (t := i32) h1.watch_vec vs1.watch_vec ⋆
      (array (t := i32) h1.work_stk2 ws2' ⋆
        Ws.Rest (arrSetLens h1 bveCommitArrs bveCommitArrs_nodup).toStateLens
          vs1 [.watch_vec, .work_stk2])) ⋆ F hp h1 ⋆ R) m' := fperm% hm'
  unfocus_slice at h1'
  rw [wsAt_eq_arrSet h1 bveCommitArrs bveCommitArrs_nodup] at h1'
  dsimp only [SetLens.set, id, ArrVals.set] at h1'
  unfold CommitMem; fperm h1'

private theorem commitMem_lens_ar_tmp {F : ElimExtraFrame} {hp ar_p : BitVec 64}
    {h0 hA : FullHdr} {vsF : ArrVals} {arK flK guK : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq hA) (hp_ar : ar_p = h0.arena)
    (hm : CommitMem F hp hA { vsF with arena := arK, flags := flK, glue_used := guK } R m) :
    ∃ R_sub, (array (t := i32) ar_p arK ⋆ array (t := i32) h0.tmp_lits vsF.tmp_lits ⋆ R_sub) m ∧
      ∀ arK1 m',
        (array (t := i32) ar_p arK1 ⋆ array (t := i32) h0.tmp_lits vsF.tmp_lits ⋆ R_sub) m' →
        CommitMem F hp hA { vsF with arena := arK1, flags := flK, glue_used := guK } R m' := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_eq_wsAt h0 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice [.arena, .tmp_lits] at hm; dsimp only [ArrVals.get] at hm; rw [← hp_ar] at hm
  refine ⟨_, fperm% hm, fun arK1 m' hm' => ?_⟩
  rw [hp_ar] at hm'
  have h1' : (Eq (hA.At hp) ⋆ (array (t := i32) h0.arena arK1 ⋆
      (array (t := i32) h0.tmp_lits vsF.tmp_lits ⋆
        Ws.Rest (arrSetLens h0 bveCommitArrs bveCommitArrs_nodup).toStateLens
          { vsF with arena := arK, flags := flK, glue_used := guK } [.arena, .tmp_lits])) ⋆
      F hp hA ⋆ R) m' := fperm% hm'
  unfocus_slice at h1'
  rw [wsAt_eq_arrSet h0 bveCommitArrs bveCommitArrs_nodup, ArrSet.congr_hdr hcfg] at h1'
  dsimp only [SetLens.set, id, ArrVals.set] at h1'
  unfold CommitMem; fperm h1'

private theorem commitMem_lens_ar_hdr {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {hp ar_p : BitVec 64} {h1 : FullHdr} {vs1 : ArrVals} {arK : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp_ar : h1.arena = ar_p) (har : vs1.arena = arK) (hm : CommitMem F hp h1 vs1 R m) :
    ∃ R_sub, (Eq (h1.At hp) ⋆ array (t := i32) ar_p arK ⋆ R_sub) m ∧
      ∀ h2 ar' m', h1.CfgEq h2 → (Eq (h2.At hp) ⋆ array (t := i32) ar_p ar' ⋆ R_sub) m' →
        CommitMem F hp h2 { vs1 with arena := ar' } R m' := by
  unfold CommitMem at hm
  rw [arrSet_eq_wsAt h1 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice .arena at hm; dsimp only [ArrVals.get] at hm; rw [hp_ar, har] at hm
  refine ⟨_, fperm% hm, fun h2 ar' m' hcfg hm' => ?_⟩
  rw [← hp_ar] at hm'
  have h1' : (Eq (h2.At hp) ⋆ (array (t := i32) h1.arena ar' ⋆
      Ws.Rest (arrSetLens h1 bveCommitArrs bveCommitArrs_nodup).toStateLens vs1 [.arena]) ⋆
      F hp h1 ⋆ R) m' := fperm% hm'
  unfocus_slice at h1'
  rw [wsAt_eq_arrSet h1 bveCommitArrs bveCommitArrs_nodup,
      ArrSet.congr_hdr hcfg, hF hp h1 h2 hcfg] at h1'
  dsimp only [SetLens.set, id, ArrVals.set] at h1'
  unfold CommitMem; fperm h1'

private theorem commitMem_lens_flt {F : ElimExtraFrame} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq hL) (hscr : vsL.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem F hp hL vsL R m) :
    ∃ R_flt, (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
        array (t := i32) h0.tmp_lits vsL.tmp_lits ⋆
        array (t := i8) h0.values vsL.values ⋆ R_flt) m ∧
      ∀ tmpF m', (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
          array (t := i32) h0.tmp_lits tmpF ⋆
          array (t := i8) h0.values vsL.values ⋆ R_flt) m' →
        CommitMem F hp hL { vsL with tmp_lits := tmpF } R m' := by
  unfold CommitMem at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_eq_wsAt h0 bveCommitArrs bveCommitArrs_nodup] at hm
  focus_slice [.scratch_buf, .tmp_lits, .values] at hm; dsimp only [ArrVals.get] at hm
  rw [hscr] at hm
  refine ⟨_, fperm% hm, fun tmpF m' hm' => ?_⟩
  rw [← hscr] at hm'
  have h1' : (Eq (hL.At hp) ⋆ (array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆
      (array (t := i32) h0.tmp_lits tmpF ⋆
        (array (t := i8) h0.values vsL.values ⋆
          Ws.Rest (arrSetLens h0 bveCommitArrs bveCommitArrs_nodup).toStateLens
            vsL [.scratch_buf, .tmp_lits, .values]))) ⋆ F hp hL ⋆ R) m' := fperm% hm'
  unfocus_slice at h1'
  rw [wsAt_eq_arrSet h0 bveCommitArrs bveCommitArrs_nodup, ArrSet.congr_hdr hcfg] at h1'
  dsimp only [SetLens.set, id, ArrVals.set] at h1'
  unfold CommitMem; fperm h1'

private c0_subexpr_slice! commitHdrLoadsSlice from kissat_bve_commit_resolvents_body at
  []
  cut [kAfter at [to_group]]
private c0_subexpr! commitOuterIterSub from kissat_bve_commit_resolvents_body at
  [to_group, body 0, to_group, body 0]
private c0_subexpr! commitFltGrpSub from kissat_bve_commit_resolvents_body at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT, to_group]
private c0_subexpr! commitFltBodySub from commitFltGrpSub at [entry, body 0]
private c0_subexpr! commitPostFltElse1Sub from commitFltGrpSub at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]
private c0_subexpr! commitPostFltBinSub from commitPostFltElse1Sub at
  [entry, to_jnz, jnzT]
private c0_subexpr! commitBinUpdSub from commitPostFltBinSub at
  [to_call, callSkip, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]
private c0_subexpr! commitBinOccSub from commitPostFltBinSub at
  [to_call, callSkip, to_jnz, jnzF, to_jnz, jnzF, to_group, entry]
private c0_subexpr! commitPostFltLargeSub from commitPostFltElse1Sub at
  [entry, to_jnz, jnzF]
private c0_subexpr! commitCpLoopSub from commitPostFltElse1Sub at
  [entry, to_jnz, jnzF, to_jnz, jnzF, to_group]
private c0_subexpr_slice! commitCpLoopSlice from commitCpLoopSub at
  []
  cut [kPs at [body 0, to_jnz, jnzF]]
private c0_subexpr! commitPsLoopSub from commitCpLoopSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! commitPsLoopSlice from commitPsLoopSub at
  []
  cut [kAfterPs at [body 0, to_jnz, jnzF]]
private c0_subexpr! commitUpLoopSub from commitPsLoopSub at [body 0, to_jnz, jnzF, to_group]
private c0_subexpr! commitPostFltSub from commitFltGrpSub at [body 0]
private c0_subexpr! commitPostFltUnitSub from commitFltGrpSub at
  [body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

/-! ## 2. Pure Filter & State Transition Helpers -/

private theorem commit_nodup_len_le :
    ∀ {xs : List Nat} {B : Nat}, xs.Nodup → (∀ x ∈ xs, x < B) → xs.length ≤ B
  | xs, 0, _, hlt => by
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (hlt x (by simp)) (by omega)
  | xs, n + 1, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hne_er : n ∉ xs.erase n := List.Nodup.not_mem_erase hnd
      have hlt' : ∀ x ∈ xs.erase n, x < n := fun x hx => by
        have hmemx := List.mem_of_mem_erase hx
        have hne : x ≠ n := fun h => hne_er (h ▸ hx)
        have := hlt x hmemx; omega
      have hlen := commit_nodup_len_le hnd' hlt'
      have her := List.length_erase_of_mem hmem
      omega
    · exact Nat.le_trans (commit_nodup_len_le hnd fun x hx => by
        have h1 := hlt x hx; have hne : x ≠ n := fun h => hmem (h ▸ hx); omega) (Nat.le_succ _)

private theorem commit_filter_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {orig : List Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hlt : ∀ l ∈ orig, l < 2 * h.cur_vars.toNat)
    (hnsat : ∀ l ∈ orig, vs.values[l]?.getD 0#8 ≠ 1#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause orig)) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (orig.filter fun l => vs.values[l]?.getD 0#8 == 0#8)) := by
  rw [CNF.entails_clause_def]; intro α hα
  have hsat := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hent α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at hsat ⊢
  obtain ⟨l, hl_mem, hl_tr⟩ := hsat
  have hl_lt := hlt l hl_mem
  rcases hw.vals_domain l hl_lt with hv0 | hv1 | hvf
  · exact ⟨l, List.mem_filter.mpr ⟨hl_mem, by simp [hv0]⟩, hl_tr⟩
  · exact absurd hv1 (hnsat l hl_mem)
  · exfalso
    have hneg_lt : l ^^^ 1 < 2 * h.cur_vars.toNat := elim_nat_xor1_lt_two_mul hl_lt
    have hneg1 : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw.vals_neg_iff l hl_lt).mp hvf
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
      have hle := hw.vals_lvl_le (l ^^^ 1) hneg_lt hneg1
      rw [hl0] at hle; simp at hle; omega
    have hent_neg := hw.vals_level0_sound (l ^^^ 1) hneg_lt hneg1 hlvl0
    have sn := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hent_neg α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
      simpa [litNeg] using evalLitVal_litNeg α l
    rw [hnl, hl_tr] at sn; simp at sn

private theorem commit_bveHeapIdx_lt {h : FullHdr}
    (hmin : 1060 ≤ h.scratch_cap.toNat) : bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx; split <;> omega

private theorem commit_after_empty {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [])) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_inconsistent 1#64) vsL ∧ F0.Unsat := by
  have hunsF : (cnfOfClauses F_cur).Unsat := fwd_entails_empty_unsat hent
  have hfr : BveCommitFrame h0 (hL.set_inconsistent 1#64) :=
    hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩
  exact ⟨⟨hfr, denseHdrBounds_set_inconsistent hst.bounds 1#64, hst.arr_lens,
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl (fun _ => hunsF)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩, hst.witness.ext_sound.2 hunsF⟩

private theorem commit_after_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_oom 1#64) vsL :=
  ⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
   { hst.bounds with max_vars_lt := hst.bounds.max_vars_lt }, hst.arr_lens,
   coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

private theorem commit_after_num_irred {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (ni : BitVec 64) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_num_irred ni) vsL :=
  ⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
   { hst.bounds with max_vars_lt := hst.bounds.max_vars_lt }, hst.arr_lens,
   coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

private theorem commit_after_tmp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {tmp' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (htmp' : tmp'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmp' } :=
  ⟨hst.frame, hst.bounds, arrLensOk_set hst.arr_lens .tmp_lits tmp' htmp',
   coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

private theorem commit_after_heap_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {ws1' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with work_stk1 := ws1', sim_sig := ss' } :=
  ⟨hst.frame, hst.bounds,
   arrLensOk_set (arrLensOk_set hst.arr_lens .work_stk1 ws1' hws1') .sim_sig ss' hss',
   coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

private theorem commit_after_assignUnit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AssignUnitPost F0 F_cur hL
      (assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vsL vs' lit ok) :
    let h' := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have hfrStep : BveCommitFrame hL h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hpost.cur_level_zero, Nat.le_refl _, rfl⟩
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hwv' : vs'.watch_vec = vsL.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws' : vs'.watch_stk = vsL.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hgu' : vs'.glue_used = vsL.glue_used := hpost.unowned_eq .glue_used (by decide)
  have hb' : DenseHdrBounds h' :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, hst.bounds.arena_len_le, hst.bounds.wlen_le,
     hpost.ok_post.trail_end_le, hpost.ok_post.propagated_le⟩
  have hlen' : ArrLensOk h' bveCommitArrs vs' := fun a ha => by
    by_cases hmem : a ∈ assignUnitArrs
    · exact hpost.ok_post.arr_lens a hmem
    · rw [expectedArrLen_congr_hdr (h := hL) (h' := h') rfl, ← hst.arr_lens a ha,
        hpost.unowned_eq a hmem]
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok_post.trail_ok hpost.cur_level_zero
      (har' ▸ hst.witness.arena)
      (by rw [har', hwv', hws']; exact hst.witness.watches)
      (har' ▸ hst.witness.srch_ok)
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', har' ▸ hst.nodup,
    fun cr hcr => har' ▸ hst.refs_mono cr hcr, hscr'.trans hst.scr_eq, hgu' ▸ hst.gu23⟩

private theorem commit_after_addBin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL vs' : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AddBinPost F0 F_cur hL
      (addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vsL vs' r) :
    let h' := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have hfrStep : BveCommitFrame hL h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _,
     rfl⟩
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hb' : DenseHdrBounds h' :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, hst.bounds.arena_len_le, hpost.ok.wlen_le,
     hpost.ok.trail_end_le, hpost.ok.propagated_le⟩
  have hlen' : ArrLensOk h' bveCommitArrs vs' := fun a ha => by
    by_cases hmem : a ∈ addBinArrs
    · exact hpost.ok.arr_lens a hmem
    · rw [expectedArrLen_congr_hdr (h := hL) (h' := h') rfl, ← hst.arr_lens a ha,
        hpost.unowned_eq a hmem]
  have hmw' := modeWatchesInv_of_bin_extend hst.witness.watches hpost.ok.layout hpost.watch_ext
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok.trail_ok hst.frame.cur_level_zero
      (har' ▸ hst.witness.arena) (har' ▸ hmw') (har' ▸ hst.witness.srch_ok)
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', har' ▸ hst.nodup,
    fun cr hcr => har' ▸ hst.refs_mono cr hcr, hscr'.trans hst.scr_eq,
    hpost.glue_used_23_eq.trans hst.gu23⟩

private theorem commit_after_copy {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {arK flK guK tmp : List (BitVec 32)}
    {nsz : Nat} {nsz_bv : BitVec 32}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hdm : h0.dense_mode ≠ 0#64) (hsz_eq : nsz_bv.toNat = nsz) (hge3 : 3 ≤ nsz)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz ≤ hL.arena_cap.toNat)
    (htmp_le : nsz ≤ tmp.length)
    (hlits_lt : ∀ k < nsz, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range nsz).map fun k => (tmp[k]?.getD 0#32).toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz).map fun k => (tmp[k]?.getD 0#32).toNat)))
    (harK_len : arK.length = hL.arena_cap.toNat)
    (hflK_len : flK.length = hL.max_vars.toNat)
    (hguK_len : guK.length = 64)
    (hgu23 : guK[23]? = vsL.glue_used[23]?)
    (hhold : ∀ i < hL.arena_len.toNat, arK[i]? = vsL.arena[i]?)
    (hhdr : arK[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (hsrch_slot : arK[hL.arena_len.toNat + 1]? = some 2#32)
    (hsz_slot : arK[hL.arena_len.toNat + 2]? = some nsz_bv)
    (hlits_eq : ∀ i < nsz, arK[hL.arena_len.toNat + 3 + i]? = tmp[i]?) :
    let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz_bv.setWidth 64)
    let vsA := { vsL with arena := arK, flags := flK, glue_used := guK }
    CommitStateOk F0 F_cur h0 vs0 hA vsA ∧
    hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat := by
  intro hA vsA
  have hac := hst.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_eq : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
  have halA_n : hA.arena_len.toNat = hL.arena_len.toNat + 3 + nsz := by
    change (hL.arena_len + 3#64 + nsz_bv.setWidth 64).toNat = _
    rw [← hsz_eq]; wnf_omega
  have hbits := elim_arenaHdrWord_bits 0#32 false
  have hnoshrk : (arK[hL.arena_len.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hbits.1
  have hnogarb : (arK[hL.arena_len.toNat]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hbits.2
  have hsz_get : (arK[hL.arena_len.toNat + 2]?.getD 0#32).toNat = nsz := by
    rw [hsz_slot, Option.getD_some, hsz_eq]
  have harL_len : vsL.arena.length = hL.arena_cap.toNat := hst.arr_lens .arena (by decide)
  obtain ⟨hrefs_eq, haA, hndA_fn⟩ := arenaClausesInv_append_slice
    (p := 0) (scr := tmp)
    (hcv_eq ▸ hst.witness.arena) (by omega) hge3 (by omega) (by omega)
    (by simpa using hlits_lt) (by simpa using hnd_lits) (by simpa using hent)
    hhold hnoshrk hnogarb hsz_get (by simpa using hlits_eq)
  have hhrefs : arenaClauseRefs arK hA.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat ++ [hL.arena_len.toNat] := by
    rw [halA_n]; exact hrefs_eq
  have hmonoStep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat,
      r ∈ arenaClauseRefs arK hA.arena_len.toNat := fun r hr => by
    rw [hhrefs]; exact List.mem_append.mpr (Or.inl hr)
  have hdmL : hL.dense_mode ≠ 0#64 := hst.frame.dense_mode ▸ hdm
  have hmwL := hst.witness.watches
  simp only [ModeWatchesInv, hdmL, ↓reduceIte] at hmwL
  have hentId : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hdwA : DenseWatchesInv F_cur hL.cur_vars.toNat hA.arena_len.toNat hL.wlen.toNat
      arK vsL.watch_vec vsL.watch_stk :=
    ⟨hmwL.layout, fun l hl =>
      denseWatchSliceOk_mono hentId (Nat.le_refl _) hmonoStep (fun _ _ => rfl) (hmwL.slices l hl)⟩
  have hmwA : ModeWatchesInv F_cur hA.cur_vars.toNat hA.arena_len.toNat hA.wlen.toNat
      hA.dense_mode vsA.arena vsA.watch_vec vsA.watch_stk := by
    simp only [ModeWatchesInv, show hA.dense_mode ≠ 0#64 from hdmL, ↓reduceIte]; exact hdwA
  have hfrStep : BveCommitFrame hL hA :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, by omega, rfl⟩
  have hbA : DenseHdrBounds hA :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, by rw [halA_n]; exact hcap_ok, hst.bounds.wlen_le,
     hst.bounds.trail_end_le, hst.bounds.propagated_le⟩
  have hlenA : ArrLensOk hA bveCommitArrs vsA :=
    arrLensOk_subset_congr_hdr (rfl : hL.CfgEq hA) (fun _ x => x)
      (arrLensOk_set (arrLensOk_set (arrLensOk_set hst.arr_lens .arena arK harK_len)
        .flags flK hflK_len) .glue_used guK hguK_len)
  have hwA : CoreWitnessInv F0 F_cur hA vsA :=
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl
      (by change ArenaClausesInv F_cur hL.cur_vars.toNat hA.arena_len.toNat arK
          rw [halA_n, hcv_eq]; exact haA) hmwA
      (by
        change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arK hA.arena_len.toNat) arK
        rw [halA_n]
        exact arenaLargeSrchOk_append hst.witness.srch_ok
          (fun r hr => (hst.witness.arena.refs_wf r hr).1) hrefs_eq hhold
          (by rw [hsrch_slot, Option.getD_some]; rfl) (by rw [hsz_get]; exact hge3))
  refine ⟨⟨hst.frame.trans hfrStep, hbA, hlenA, hwA, halA_n ▸ hndA_fn hst.nodup,
    fun cr hcr => hmonoStep cr (hst.refs_mono cr hcr), hst.scr_eq, hgu23.trans hst.gu23⟩, ?_⟩
  rw [hhrefs]; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

private theorem commit_after_push {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hP : FullHdr} {vs0 vsP : ArrVals}
    {wlen' wusable' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    {lit sz_bv cref : BitVec 32} {ok : Bool}
    (hst : CommitStateOk F0 F_cur h0 vs0 hP vsP)
    (hdm : h0.dense_mode ≠ 0#64) (hsz3 : 3 ≤ sz_bv.toNat) (hsz_lt : sz_bv.toNat < 2 ^ 31)
    (hcr_lt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs vsP.arena hP.arena_len.toNat)
    (hpost : PushWatchPost hP vsP.watch_vec vsP.watch_stk lit (sz_bv &&& 0x7FFFFFFF#32)
      cref 2#32 ok wlen' wvec' wstk' wsort') :
    let h' := (hP.set_wlen wlen').set_wusable wusable'
    let vs' := { vsP with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h' vs'
  obtain ⟨hwl', hwv', hws', hso', hlay', hoth, htrue, hfalse⟩ := hpost
  have hdmP : hP.dense_mode ≠ 0#64 := hst.frame.dense_mode ▸ hdm
  have hmwP := hst.witness.watches
  simp only [ModeWatchesInv, hdmP, ↓reduceIte] at hmwP
  have hmask : (sz_bv &&& 0x7FFFFFFF#32) = sz_bv := fwd_bv32_mask_7fffffff_eq hsz_lt
  have hnb : ((sz_bv &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide]; simp
  have hdw' : DenseWatchesInv F_cur hP.cur_vars.toNat hP.arena_len.toNat wlen'.toNat
      vsP.arena wvec' wstk' :=
    denseWatchesInv_of_push_occ hmwP hlay' hoth
      (fun ht => by
        obtain ⟨hl, _, hsz', hcpy, hw0, hw1⟩ := htrue ht
        exact ⟨hl, hsz', hcpy, hw0, hw1 (by decide)⟩)
      hfalse hnb (by rw [hmask]; exact hsz3) hcr_lt href
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    simp only [ModeWatchesInv, show h'.dense_mode ≠ 0#64 from hdmP, ↓reduceIte]; exact hdw'
  have hfrStep : BveCommitFrame hP h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _,
     rfl⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt,
     hst.bounds.cur_vars_le, hst.bounds.arena_len_le, hwl',
     hst.bounds.trail_end_le, hst.bounds.propagated_le⟩
  have hlen' : ArrLensOk h' bveCommitArrs vs' :=
    arrLensOk_subset_congr_hdr (rfl : hP.CfgEq h') (fun _ x => x)
      (arrLensOk_set (arrLensOk_set (arrLensOk_set hst.arr_lens .watch_vec wvec' hwv')
        .watch_stk wstk' hws') .wsort wsort' hso')
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl hst.witness.arena hmw' hst.witness.srch_ok
  exact ⟨hst.frame.trans hfrStep, hb', hlen', hw', hst.nodup, hst.refs_mono, hst.scr_eq,
    hst.gu23⟩

private theorem commit_after_push_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hP : FullHdr} {vs0 vsP : ArrVals} {cr : Nat} {ag : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hP vsP)
    (href : cr ∈ arenaClauseRefs vsP.arena hP.arena_len.toNat) (hcr_lt : cr < vsP.arena.length) :
    let arG := vsP.arena.set cr (vsP.arena[cr] ||| 0x00080000#32)
    let hG := (hP.set_arena_garbage ag).set_oom 1#64
    CommitStateOk F0 F_cur h0 vs0 hG { vsP with arena := arG } := by
  intro arG hG
  have harL : vsP.arena.length = hP.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hal_le : hP.arena_len.toNat ≤ vsP.arena.length := by rw [harL]; exact hst.bounds.arena_len_le
  have hhdr_eq : vsP.arena[cr] = arenaHdr vsP.arena cr := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  have hmg := arenaClausesInv_markGarb hal_le hst.witness.arena href
  have harG_eq : arG = vsP.arena.set cr (arenaHdr vsP.arena cr ||| 0x00080000#32) := by
    simp only [arG, hhdr_eq]
  have hrefsG : arenaClauseRefs arG hP.arena_len.toNat =
      arenaClauseRefs vsP.arena hP.arena_len.toNat := harG_eq ▸ hmg.1
  have haG : ArenaClausesInv F_cur hP.cur_vars.toNat hP.arena_len.toNat arG := harG_eq ▸ hmg.2.1
  have hndG : ArenaVarsNodup hP.arena_len.toNat arG := harG_eq ▸ hmg.2.2.1 hst.nodup
  have hmwG := modeWatchesInv_with_refs hst.witness.watches (fun r hr => hrefsG ▸ hr)
  have hfrStep : BveCommitFrame hP hG :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hst.frame.cur_level_zero, Nat.le_refl _,
     rfl⟩
  have hbG : DenseHdrBounds hG :=
    { denseHdrBounds_set_arena_garbage hst.bounds ag with max_vars_lt := hst.bounds.max_vars_lt }
  have harG_len : arG.length = hP.arena_cap.toNat := by simp only [arG, List.length_set, harL]
  have hlenG : ArrLensOk hG bveCommitArrs { vsP with arena := arG } :=
    arrLensOk_subset_congr_hdr (rfl : hP.CfgEq hG) (fun _ x => x)
      (arrLensOk_set hst.arr_lens .arena arG harG_len)
  have hwG : CoreWitnessInv F0 F_cur hG { vsP with arena := arG } :=
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl haG hmwG
      (by
        change arenaLargeSrchOk (arenaClauseRefs arG hP.arena_len.toNat) arG
        simpa only [harG_eq] using
          arenaLargeSrchOk_markGarb hal_le hst.witness.arena href hst.witness.srch_ok)
  exact ⟨hst.frame.trans hfrStep, hbG, hlenG, hwG, hndG,
    fun r hr => hrefsG ▸ hst.refs_mono r hr, hst.scr_eq, hst.gu23⟩

/-! ## 3. Compact Call Wrappers -/

private theorem commit_call_assignUnit {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {lit : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {k : Tup Val [Ty.bool] → Expr Val Cont [i64]}
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hmL : CommitMem F hp hL vsL R mL)
    (hlit_lt : lit.toNat < 2 * hL.cur_vars.toNat)
    (hlit_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hk : ∀ ok h1 vs1 m1, CommitStateOk F0 F_cur h0 vs0 h1 vs1 →
      (ok = false → F0.Unsat) → CommitMem F hp h1 vs1 R m1 → wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var lit, PUnit.unit) k) mL := by
  have _ := hst.arr_lens
  refine wp_call_of_spec _ _ (hUnit _ mL _ X ?_)
  dsimp only [assignUnitSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, hL, vsL, ArrSet hL (bveCommitArrs.filter (· ∉ assignUnitArrs)) vsL ⋆ R,
    ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le, hst.bounds.trail_end_le,
     hst.bounds.propagated_le, by rw [hst.frame.cur_level_zero]; simp,
     by arr_lens_sub, coreWitnessInv_to_clauseTrailOk hst.witness⟩,
    fun _ => hlit_ent,
    by unfold CommitMem at hmL
       rw [ArrSet.carve assignUnitArrs (by decide) (by decide) (by decide)] at hmL
       fperm hmL,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 hpost hm1 => ?_⟩
  let h1 := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hcfg1 : hL.CfgEq h1 := rfl
  have hrem : ArrSet h1 (bveCommitArrs.filter (· ∉ assignUnitArrs)) vs1 =
      ArrSet hL (bveCommitArrs.filter (· ∉ assignUnitArrs)) vsL :=
    arrSet_congr_hdr_vals hcfg1 fun a ha =>
      hpost.unowned_eq a (by
        simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2)
  exact hk ok h1 vs1 m1 (commit_after_assignUnit hst hpost)
    (fun hf => (hpost.on_false_lt hlit_lt hf).1)
    (by unfold CommitMem
        rw [ArrSet.carve assignUnitArrs (by decide) (by decide) (by decide), hrem]; fperm)

private theorem commit_call_addBin {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {l0 l1 : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hmL : CommitMem F hp hL vsL R mL)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hk : ∀ br h1 vs1 m1, CommitStateOk F0 F_cur h0 vs0 h1 vs1 →
      (br = 20#64 → F0.Unsat) → CommitMem F hp h1 vs1 R m1 → wp Γ Q X (k (br, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
      (Arg.var hp, Arg.var l0, Arg.var l1, PUnit.unit) k) mL := by
  have _ := hst.arr_lens
  refine wp_call_of_spec _ _ (hBin _ mL _ X ?_)
  dsimp only [addBinTopSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, hL, vsL, ArrSet hL (bveCommitArrs.filter (· ∉ addBinArrs)) vsL ⋆ R,
    ⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le, hst.bounds.wlen_le,
     hst.bounds.trail_end_le, hst.bounds.propagated_le, hst.frame.cur_level_zero,
     by arr_lens_sub, coreWitnessInv_to_clauseTrailOk hst.witness,
     modeWatchesInv_layout hst.witness.watches⟩,
    ⟨F_cur, hL.arena_len.toNat, vsL.arena, hst.witness.watches⟩,
    fun _ _ => hent,
    by unfold CommitMem at hmL
       rw [ArrSet.carve addBinArrs (by decide) (by decide) (by decide)] at hmL
       fperm hmL,
    fun br te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs1 m1 hpost hm1 => ?_⟩
  let h1 := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  have hcfg1 : hL.CfgEq h1 := rfl
  have hrem : ArrSet h1 (bveCommitArrs.filter (· ∉ addBinArrs)) vs1 =
      ArrSet hL (bveCommitArrs.filter (· ∉ addBinArrs)) vsL :=
    arrSet_congr_hdr_vals hcfg1 fun a ha =>
      hpost.unowned_eq a (by
        simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2)
  exact hk br h1 vs1 m1 (commit_after_addBin hst hpost)
    (fun h20 => (hpost.on_20 h20).1)
    (by unfold CommitMem
        rw [ArrSet.carve addBinArrs (by decide) (by decide) (by decide), hrem]; fperm)

private theorem commit_after_ws2 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {ws2' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hws2' : ws2'.length = 2 * hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL { vsL with work_stk2 := ws2' } :=
  ⟨hst.frame, hst.bounds,
   arrLensOk_set hst.arr_lens .work_stk2 ws2' hws2',
   coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hst.nodup, hst.refs_mono, hst.scr_eq, hst.gu23⟩

private theorem commit_call_heapUpd {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp hlen : BitVec 64} {v : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mL : Mem 64} {k : Tup Val [] → Expr Val Cont [i64]}
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hmL : CommitMem F hp hL vsL R mL)
    (hk : ∀ vs1 m1, vs1.arena = vsL.arena →
      CommitStateOk F0 F_cur h0 vs0 hL vs1 → CommitMem F hp hL vs1 R m1 →
      wp Γ Q X (k ()) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) (bs := []) "kissat_elim_heap_update"
      (Arg.var hp, Arg.var hlen, Arg.var v, PUnit.unit) k) mL := by
  refine wp_call_of_spec _ _ (hUpd _ mL _ X ?_)
  dsimp only [elimHeapUpdateSpecWith, vals, Arg.val]
  refine ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.work_stk2,
    vsL.score, vsL.sim_sig,
    ArrSet hL (bveCommitArrs.filter (· ∉
      ([.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig] :
        List ArrayFieldTag))) vsL ⋆ R,
    ⟨⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le, hst.bounds.wlen_le,
      hst.arr_lens .watch_vec (by decide), hst.arr_lens .watch_stk (by decide),
      hst.arr_lens .q_stamp (by decide), hst.arr_lens .score (by decide)⟩,
     ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le,
      hst.arr_lens .work_stk1 (by decide), hst.arr_lens .sim_sig (by decide)⟩⟩,
    hst.arr_lens .work_stk2 (by decide),
    modeWatchesInv_layout hst.witness.watches,
    by unfold CommitMem at hmL
       fcarve [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig]
         at hmL
       simp only [ArrSet.cons, ArrSet.nil,
         arrset_simp] at hmL
       fperm hmL, fun ws1' ss' m1 hws1' hss' hm1 => ?_⟩
  let vs1 := { vsL with work_stk1 := ws1', sim_sig := ss' }
  exact hk vs1 m1 rfl (commit_after_heap_upd hst hws1' hss')
    (by unfold CommitMem
        fcarve [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig]
        simp only [vs1, ArrSet.cons, ArrSet.nil, arrset_simp]; sep_perm)

private theorem commit_call_mark {Γ : Env} {F : ElimExtraFrame} {hp : BitVec 64}
    {lk : BitVec 32} {hA : FullHdr} {vsF : ArrVals} {arK flK guK : List (BitVec 32)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mK : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hcv_lt : hA.cur_vars.toNat < 2 ^ 32)
    (hcv_le : hA.cur_vars.toNat ≤ flK.length) (hgu_len : guK.length = 64)
    (hmK : CommitMem F hp hA { vsF with arena := arK, flags := flK, glue_used := guK } R mK)
    (hk : ∀ fl' gu' m', fl'.length = flK.length → gu'.length = 64 →
      gu'[23]? = guK[23]? →
      CommitMem F hp hA { vsF with arena := arK, flags := fl', glue_used := gu' } R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var lk, PUnit.unit) k) mK := by
  let vsK := { vsF with arena := arK, flags := flK, glue_used := guK }
  refine wp_call_of_spec _ _ (hMark _ mK _ X ?_)
  dsimp only [markAddedLiteralSpecWith, vals, Arg.val]
  refine ⟨hA, flK, guK,
    ArrSet hA (bveCommitArrs.filter (· ∉ ([.flags, .glue_used] : List ArrayFieldTag))) vsK ⋆ R,
    hcv_lt, hcv_le, hgu_len,
    by unfold CommitMem at hmK; fcarve [.flags, .glue_used] at hmK
       dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hmK; fperm hmK, ?_⟩
  split
  · exact hk flK guK mK rfl hgu_len rfl hmK
  · intro m' hm'
    let v := lk.toNat / 2
    let fv := flK[v]?.getD 0#32
    let fbit := if (lk &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := flK.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32
      then extSet64List guK 24 (extGet64Val guK 24 + 1#64) else guK
    have hgu' : gu'.length = 64 := by dsimp only [gu']; split <;> simp [extSet64List, hgu_len]
    have hgu23' : gu'[23]? = guK[23]? := by
      dsimp only [gu']; split
      · unfold extSet64List
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
      · rfl
    exact hk fl' gu' m' List.length_set hgu' hgu23'
      (by unfold CommitMem
          fcarve [.flags, .glue_used]
          simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
          have hrem : ArrSet hA (bveCommitArrs.filter (· ∉
              ([.flags, .glue_used] : List ArrayFieldTag)))
              { vsF with arena := arK, flags := fl', glue_used := gu' } =
            ArrSet hA (bveCommitArrs.filter (· ∉
              ([.flags, .glue_used] : List ArrayFieldTag))) vsK := by arr_congr
          rw [hrem]; fperm)

private theorem commit_flt_facts
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {p_nat sz nsz_nat : Nat} {tmpF : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hcvL : hL.cur_vars = h0.cur_vars)
    (hcur_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (htmp_len : tmpF.length = h0.max_vars.toNat)
    (hsz_le_cv : sz ≤ h0.cur_vars.toNat)
    (hlits_lt : ∀ j < sz,
      (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range sz).map fun j =>
      (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat / 2).Nodup)
    (hent_lits : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range sz).map fun j =>
        (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat)))
    (hnsz_len : nsz_nat =
      (((List.range sz).map fun j =>
        (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat).filter fun l =>
          vsL.values[l]?.getD 0#8 == 0#8).length)
    (htmp_flt : ∀ j < nsz_nat, (tmpF[j]?.getD 0#32).toNat =
      (((List.range sz).map fun j =>
        (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat).filter fun l =>
          vsL.values[l]?.getD 0#8 == 0#8)[j]?.getD 0)
    (horig_nsat : ∀ l ∈ ((List.range sz).map fun j =>
      (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat), vsL.values[l]?.getD 0#8 ≠ 1#8) :
    nsz_nat ≤ sz ∧ nsz_nat ≤ tmpF.length ∧
    (∀ j < nsz_nat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat)) := by
  have hcvL_n : hL.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hcvL
  let orig := (List.range sz).map fun j => (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat
  let flt := orig.filter fun l => vsL.values[l]?.getD 0#8 == 0#8
  have hflt_sub : List.Sublist flt orig := List.filter_sublist
  have hnsz_le_sz : nsz_nat ≤ sz := by
    rw [hnsz_len]; exact Nat.le_trans hflt_sub.length_le (by simp [orig])
  have horig_lt : ∀ l ∈ orig, l < 2 * hL.cur_vars.toNat := by
    intro l hl
    simp only [orig, List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    rw [hcvL_n]; exact hlits_lt j hj
  have hflt_eq_range : ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat) = flt := by
    apply List.ext_getElem (by simp [hnsz_len]; rfl)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have h1 := htmp_flt j (by simp at hj1; exact hj1)
    rw [List.getElem?_eq_getElem hj2, Option.getD_some] at h1
    exact h1
  refine ⟨hnsz_le_sz, by omega, ?_, ?_, ?_⟩
  · intro j hj
    have hmem : (tmpF[j]?.getD 0#32).toNat ∈ flt := by
      rw [← hflt_eq_range]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have := horig_lt _ (hflt_sub.subset hmem)
    rwa [hcvL_n] at this
  · have hmap : ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2) =
        flt.map (· / 2) := by rw [← hflt_eq_range, List.map_map]; rfl
    rw [hmap]
    exact (hflt_sub.map _).nodup (by dsimp only [orig]; rw [List.map_map]; exact hnd_lits)
  · rw [hflt_eq_range]
    exact commit_filter_entails hst.witness hst.frame.cur_level_zero horig_lt horig_nsat hent_lits

/-! ## 4. Factored Sub-Proofs & Main WP Soundness Proofs -/

private noncomputable def CommitUpInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 hN : FullHdr) (vs0 : ArrVals)
    (nsz : BitVec 32) (arK : List (BitVec 32)) (R : Mem 64 → Prop) :
    (BitVec 32 × ArrVals) → Mem 64 → Prop :=
  fun (kU, vsU) mU =>
    kU.toNat ≤ nsz.toNat ∧ vsU.arena = arK ∧
    CommitStateOk F0 F_cur h0 vs0 hN vsU ∧ CommitMem F hp hN vsU R mU

private theorem commit_up_loop_wp (Γ : Env) (F : ElimExtraFrame)
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL hN : FullHdr} {vs0 vsP : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mN : Mem 64} {nsz hidx : BitVec 32} {arK : List (BitVec 32)}
    {Step2 : BitVec 32 × FullHdr × ArrVals → Mem 64 → Prop} {J : Cont [i32]}
    (hStep2 : ∀ s m, Step2 s m → J (s.1, ()) m)
    (hStep2_ok : ∀ kB vsU mU, CommitStateOk F0 F_cur h0 vs0 hN vsU →
      CommitMem F hp hN vsU R mU → Step2 (kB, hN, vsU) mU)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (harK_len : arK.length = h0.arena_cap.toNat)
    (har0_eq : hL.arena = h0.arena)
    (harP_eq : vsP.arena = arK)
    (hstN : CommitStateOk F0 F_cur h0 vs0 hN vsP)
    (hmN_c : CommitMem F hp hN vsP R mN) :
    wp Γ Q X
      (commitUpLoopSub hp h0.scratch_buf hidx nsz (J, ()) hL.arena_len hL.arena) mN := by
  have _hac0 := hb0.arena_cap_lt; unfold dimacsBound at _hac0
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun s => (s.1, ()))
    (fun s => nsz.toNat - s.1.toNat)
    (CommitUpInv F F0 F_cur hp h0 hN vs0 nsz arK R) ?_ ?_
  · intro _ hUp
    sym =>
      fsteps_nogrp
      ftactic => exact hUp (0#32, vsP) mN ⟨by simp, harP_eq, hstN, hmN_c⟩
  · rintro _ ⟨kU, vsU⟩ mU ⟨hkU_le, harU, hstU, hmU⟩ hUp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkU_lt : kU.toNat < nsz.toNat := by assumption
          have hkU1_n : (kU + 1#32).toNat = kU.toNat + 1 := by wnf_omega
          have harU_idx : hL.arena_len.toNat + kU.toNat + 3 < arK.length := by omega
          obtain ⟨R_as, hmAS⟩ := commitMem_read_ar_scr hstU.frame.hdr.cfg har0_eq harU hstU.scr_eq
            hmU
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hmAS R_as
              refine commit_call_heapUpd hUpd hstU hmU (fun vsU1 mU1 harU1 hstU1 hmU1 => ?_)
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hUp (kU + 1#32, vsU1) mU1 (by dsimp only; omega)
                    ⟨by omega, harU1.trans harU, hstU1, hmU1⟩
      · ftactic =>
          exact hStep2 (kU, hN, vsU) mU (hStep2_ok kU vsU mU hstU hmU)

private noncomputable def CommitPsInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 hA : FullHdr) (vs0 : ArrVals)
    (nsz : BitVec 32) (arK : List (BitVec 32)) (R : Mem 64 → Prop) :
    (BitVec 32 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (kP, hP, vsP) mP =>
    kP.toNat ≤ nsz.toNat ∧ hP.arena_len = hA.arena_len ∧ vsP.arena = arK ∧
    CommitStateOk F0 F_cur h0 vs0 hP vsP ∧ CommitMem F hp hP vsP R mP

private noncomputable def CommitWs2JoinInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h1 : FullHdr) (vs1 : ArrVals) (R : Mem 64 → Prop) :
    List (BitVec 32) → Mem 64 → Prop :=
  fun ws2' m1' => ws2'.length = 2 * h1.max_vars.toNat ∧
    CommitMem F hp h1 { vs1 with work_stk2 := ws2' } R m1'

set_option framecalc.foldPk false in
private theorem commit_ps_loop_slice_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL hA : FullHdr} {vs0 vsA : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} {nsz : BitVec 32} {arK : List (BitVec 32)}
    {kAfterPs : Expr Val Cont [i64]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hsz_lt31 : nsz.toNat < 2 ^ 31)
    (hcr_lt31 : hL.arena_len.toNat < 2 ^ 31) (harK_len : arK.length = h0.arena_cap.toNat)
    (hcr_lt_ar : hL.arena_len.toNat < arK.length)
    (har0_eq : hA.arena = h0.arena) (harA_eq : hL.arena = hA.arena)
    (hvsA_ar : vsA.arena = arK)
    (harK_lits : ∀ j < nsz.toNat,
      (arK[hL.arena_len.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (href_al : hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat)
    (hstA : CommitStateOk F0 F_cur h0 vs0 hA vsA)
    (hmA_c : CommitMem F hp hA vsA R mK)
    (hkAfter : ∀ hP vsP mP, vsP.arena = arK →
      CommitStateOk F0 F_cur h0 vs0 hP vsP → CommitMem F hp hP vsP R mP →
      wp Γ Q X kAfterPs mP) :
    wp Γ Q X (commitPsLoopSlice hp nsz hL.arena_len hL.arena kAfterPs) mK := by
  unfold commitPsLoopSlice
  have hcr32_n : (hL.arena_len.setWidth 32).toNat = hL.arena_len.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsz_mask := fwd_bv32_mask_7fffffff_eq hsz_lt31
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × FullHdr × ArrVals)
    (fun s => (s.1, ())) (fun s => nsz.toNat - s.1.toNat)
    (CommitPsInv F F0 F_cur hp h0 hA vs0 nsz arK R) ?_ ?_
  · intro _ hPs
    sym =>
      fsteps_nogrp
      ftactic => exact hPs (0#32, hA, vsA) mK ⟨by simp, rfl, hvsA_ar, hstA, hmA_c⟩
  · rintro _ ⟨kP, hP, vsP⟩ mP ⟨hkP_le, halP_eq, harP_eq, hstP, hmP⟩ hPs
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkP_lt : kP.toNat < nsz.toNat := by assumption
          have harP_idx : hL.arena_len.toNat + kP.toNat + 3 < arK.length := by omega
          have hkP1_n : (kP + 1#32).toNat = kP.toNat + 1 := by wnf_omega
          have hcfgP := hstP.frame.hdr.cfg
          have harP0 : hP.arena = h0.arena := congrArg FullHdrCfg.arena hcfgP
          have harP_ptr : hP.arena = hL.arena := harP0.trans (har0_eq.symm.trans harA_eq.symm)
          obtain ⟨R_ar, hmAr⟩ := commitMem_read_ar harP_ptr harP_eq hmP
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hmAr R_ar
              refine wp_call_of_spec _ _ (hPush _ mP _ X ?_)
              dsimp only [pushWatchSpecWith, vals, Arg.val]
              refine ⟨hP, vsP.watch_vec, vsP.watch_stk, vsP.wsort,
                ArrSet hP (bveCommitArrs.filter (· ∉
                  ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag))) vsP ⋆ R,
                ⟨hstP.bounds.max_vars_lt, hstP.bounds.wcap_lt, hstP.bounds.cur_vars_le,
                 hstP.bounds.wlen_le, hstP.arr_lens .watch_vec (by decide),
                 hstP.arr_lens .watch_stk (by decide), hstP.arr_lens .wsort (by decide)⟩,
                modeWatchesInv_layout hstP.witness.watches, fun h => by simp at h,
                fun _ => ⟨by simpa [hsz_mask] using fwd_bv32_ne_sent_of_lt hsz_lt31,
                  fwd_bv32_ne_sent_of_lt (by rw [hcr32_n]; exact hcr_lt31)⟩,
                by fcarve [.watch_vec, .watch_stk, .wsort] at hmP
                   dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hmP; fperm hmP,
                fun ok wlen' wusable' wvec' wstk' wsort' mP1 hpost hmP1 => ?_⟩
              let hP1 := (hP.set_wlen wlen').set_wusable wusable'
              let vsP1 := { vsP with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
              have hstP1 := commit_after_push (wusable' := wusable') hstP hdm0 hnsz_ge3
                hsz_lt31 (by rw [hcr32_n]; exact hcr_lt31)
                (by rw [hcr32_n, harP_eq, halP_eq]; exact href_al) hpost
              have hmP1_c : CommitMem F hp hP1 vsP1 R mP1 := by
                unfold CommitMem
                rw [← ArrSet.congr_hdr (rfl : hP.CfgEq hP1)]
                fcarve [.watch_vec, .watch_stk, .wsort]
                simp only [vsP1, ArrSet.cons, ArrSet.nil, arrset_simp]; sep_perm
              clear hmP1 hmP
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlk_lt : (arK[hL.arena_len.toNat + kP.toNat + 3]'harP_idx).toNat <
                        2 * hP1.cur_vars.toNat := by
                      have h1 := harK_lits kP.toNat hkP_lt
                      have hidx_eq : hL.arena_len.toNat + 3 + kP.toNat =
                          hL.arena_len.toNat + kP.toNat + 3 := by omega
                      rw [hidx_eq, List.getElem?_eq_getElem harP_idx, Option.getD_some] at h1
                      rw [hstP1.frame.hdr.cur_vars]; exact h1
                    refine wp_join_state0 (α := List (BitVec 32))
                      (CommitWs2JoinInv F hp hP1 vsP1 R)
                      (fun _ ws2' m2 ⟨hws2', hm2⟩ => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hPs (kP + 1#32, hP1, { vsP1 with work_stk2 := ws2' }) m2
                              (by dsimp only; omega)
                              ⟨by omega, halP_eq, harP_eq, commit_after_ws2 hstP1 hws2', hm2⟩)
                      (fun _ hJo => ?_)
                    have hws2_l : vsP1.work_stk2.length = 2 * hP1.max_vars.toNat :=
                      hstP1.arr_lens .work_stk2 (by decide)
                    have hmxP1 := hstP1.bounds.max_vars_lt; unfold dimacsBound at hmxP1
                    have hcvP1 := hstP1.bounds.cur_vars_le
                    obtain ⟨R_ws2, hmO, hback_ws2⟩ := commitMem_lens_ws2 hmP1_c; clear hmP1_c
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m2 ws2' _ hpk_l hm2
                          exact hJo ws2' m2 ⟨hpk_l.trans hws2_l,
                            hback_ws2 ws2' m2 (by fperm hm2)⟩
                      · ftactic =>
                          exact hJo vsP1.work_stk2 mP1
                            ⟨hws2_l, hback_ws2 vsP1.work_stk2 mP1 hmO⟩
                · ftactic =>
                    have harP1_ptr : hP1.arena = hL.arena := harP_ptr
                    obtain ⟨R_ar1, hmG0, hback_ar1⟩ :=
                      commitMem_lens_ar_hdr hF harP1_ptr (show vsP1.arena = arK from harP_eq) hmP1_c
                    clear hmP1_c
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i arG harG _ _ _ _ mG2 hmG2
                        let ag := hP.arena_garbage + 3#64 + nsz.setWidth 64
                        let hG := (hP1.set_arena_garbage ag).set_oom 1#64
                        have hstG := commit_after_push_oom (cr := hL.arena_len.toNat) (ag := ag)
                          hstP1 (by
                            change hL.arena_len.toNat ∈ arenaClauseRefs vsP.arena
                              hP.arena_len.toNat
                            rw [harP_eq, halP_eq]; exact href_al) (harP_eq ▸ hcr_lt_ar)
                        have harG' : arG = vsP1.arena.set hL.arena_len.toNat
                            (vsP1.arena[hL.arena_len.toNat]'(harP_eq ▸ hcr_lt_ar) |||
                              0x00080000#32) := by
                          simpa only [vsP1, harP_eq] using harG
                        refine hRet 2#64 hG _ mG2 hstG (Or.inr (Or.inl rfl))
                          (fun h => by cases h) ?_
                        rw [← harG']
                        exact hback_ar1 hG arG mG2 rfl (by
                          dsimp only [hG, ag, hP1, FullHdr.set_wlen, FullHdr.set_wusable,
                            FullHdr.set_arena_garbage, FullHdr.set_oom] at hmG2 ⊢
                          fperm hmG2)
      · ftactic => exact hkAfter hP vsP mP harP_eq hstP hmP

private theorem commit_ps_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL hA : FullHdr} {vs0 vsA : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} {nsz hidx : BitVec 32} {arK : List (BitVec 32)}
    {Step2 : BitVec 32 × FullHdr × ArrVals → Mem 64 → Prop} {J : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep2 : ∀ s m, Step2 s m → J (s.1, ()) m)
    (hStep2_ok : ∀ kB hN vsU mU, CommitStateOk F0 F_cur h0 vs0 hN vsU →
      CommitMem F hp hN vsU R mU → Step2 (kB, hN, vsU) mU)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hsz_lt31 : nsz.toNat < 2 ^ 31)
    (hcr_lt31 : hL.arena_len.toNat < 2 ^ 31) (harK_len : arK.length = h0.arena_cap.toNat)
    (hcr_lt_ar : hL.arena_len.toNat < arK.length)
    (har0_eq : hA.arena = h0.arena) (harA_eq : hL.arena = hA.arena)
    (hvsA_ar : vsA.arena = arK)
    (harK_lits : ∀ j < nsz.toNat,
      (arK[hL.arena_len.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (href_al : hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat)
    (hstA : CommitStateOk F0 F_cur h0 vs0 hA vsA)
    (hmA_c : CommitMem F hp hA vsA R mK) :
    wp Γ Q X
      (commitPsLoopSub hp h0.scratch_buf hidx nsz (J, ()) hL.arena_len hL.arena) mK := by
  fsplit_wp (commit_ps_loop_slice_wp Γ F hF hPush hRet hcap_ok hdm0 hnsz_ge3 hsz_lt31 hcr_lt31
    harK_len hcr_lt_ar har0_eq harA_eq hvsA_ar harK_lits href_al hstA hmA_c ?_)
  intro hP vsP mP harP_eq hstP hmP
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mN hmN
      let hN := hP.set_num_irred (hP.num_irred + 1#64)
      have hstN := commit_after_num_irred hstP (hP.num_irred + 1#64)
      have hmN_c : CommitMem F hp hN vsP R mN := by
        unfold CommitMem
        rw [← hF hp hP hN rfl, ← ArrSet.congr_hdr (rfl : hP.CfgEq hN)]; sep_perm
      exact commit_up_loop_wp Γ F hUpd hStep2 (fun kB vsU mU => hStep2_ok kB hN vsU mU)
        hb0 hhidx_lt hcap_ok harK_len (harA_eq.trans har0_eq) harP_eq hstN hmN_c

private def CommitCpSt : Type :=
  BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

private noncomputable def CommitCpInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 hL hA : FullHdr) (vsL vsF : ArrVals) (nsz : BitVec 32)
    (arS0 tmpF : List (BitVec 32)) (R : Mem 64 → Prop) : CommitCpSt → Mem 64 → Prop :=
  fun (k, arK, flK, guK) mK =>
    k.toNat ≤ nsz.toNat ∧ arK.length = h0.arena_cap.toNat ∧
    flK.length = h0.max_vars.toNat ∧ guK.length = 64 ∧
    guK[23]? = vsL.glue_used[23]? ∧
    (∀ i < hL.arena_len.toNat + 3, arK[i]? = arS0[i]?) ∧
    (∀ j < k.toNat, arK[hL.arena_len.toNat + 3 + j]? = tmpF[j]?) ∧
    CommitMem F hp hA { vsF with arena := arK, flags := flK, glue_used := guK } R mK

private noncomputable def CommitMarkJoinInv (F : ElimExtraFrame) (hp : BitVec 64)
    (h0 hA : FullHdr) (vsL vsF : ArrVals) (arK1 : List (BitVec 32))
    (R : Mem 64 → Prop) (m2 : Mem 64) : Prop :=
  ∃ fl2 gu2 : List (BitVec 32),
    fl2.length = h0.max_vars.toNat ∧ gu2.length = 64 ∧
    gu2[23]? = vsL.glue_used[23]? ∧
    CommitMem F hp hA { vsF with arena := arK1, flags := fl2, glue_used := gu2 } R m2

private theorem commit_cp_loop_slice_wp (Γ : Env) (F : ElimExtraFrame)
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {mS0 : Mem 64} {nsz : BitVec 32} {tmpF arS0 : List (BitVec 32)}
    {kPs : Expr Val Cont [i64]}
    (hb0 : DenseHdrBounds h0) (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hacL : hL.arena_cap = h0.arena_cap)
    (hflL_len : vsL.flags.length = h0.max_vars.toNat) (hguL_len : vsL.glue_used.length = 64)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat)
    (hnsz_le_tmp : nsz.toNat ≤ tmpF.length) (harS0_len : arS0.length = h0.arena_cap.toNat)
    (hmS0_c : CommitMem F hp (hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64))
      { vsL with tmp_lits := tmpF, arena := arS0 } R mS0)
    (hkPs : ∀ arK flK guK mK,
      arK.length = h0.arena_cap.toNat → flK.length = h0.max_vars.toNat → guK.length = 64 →
      guK[23]? = vsL.glue_used[23]? →
      (∀ i < hL.arena_len.toNat + 3, arK[i]? = arS0[i]?) →
      (∀ j < nsz.toNat, arK[hL.arena_len.toNat + 3 + j]? = tmpF[j]?) →
      CommitMem F hp (hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64))
        { vsL with tmp_lits := tmpF, arena := arK, flags := flK, glue_used := guK } R mK →
      wp Γ Q X kPs mK) :
    wp Γ Q X (commitCpLoopSlice hp h0.tmp_lits h0.cur_vars nsz hL.arena_len hL.arena kPs) mS0 := by
  unfold commitCpLoopSlice
  have _hmx0 := hb0.max_vars_lt; have _hac0 := hb0.arena_cap_lt
  unfold dimacsBound at _hmx0 _hac0
  have hacL_n : hL.arena_cap.toNat = h0.arena_cap.toNat := congrArg BitVec.toNat hacL
  let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
  let vsF : ArrVals := { vsL with tmp_lits := tmpF }
  have hcfgA : h0.CfgEq hA := hcfgL
  have har0_eq : hA.arena = h0.arena := congrArg FullHdrCfg.arena hcfgA
  have harA_eq : hL.arena = hA.arena := rfl
  refine wp_while_record_mem (ts := [i32]) (α := CommitCpSt) (fun s => (s.1, ()))
    (fun s => nsz.toNat - s.1.toNat)
    (CommitCpInv F hp h0 hL hA vsL vsF nsz arS0 tmpF R) ?_ ?_
  · intro _ hCp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hCp (0#32, arS0, vsL.flags, vsL.glue_used) mS0
          ⟨by simp, harS0_len, hflL_len, hguL_len, rfl, fun _ _ => rfl,
           fun _ hj => by simp at hj, hmS0_c⟩
  · rintro _ ⟨k, arK, flK, guK⟩ mK
      ⟨hk_le, harK_len, hflK_len, hguK_len, hgu23_K, hhold, hlits, hmK⟩ hCp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < nsz.toNat := by assumption
          have hk_tmp : k.toNat < tmpF.length := by omega
          have har_idx : hL.arena_len.toNat + k.toNat + 3 < arK.length := by omega
          have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by wnf_omega
          obtain ⟨R_at, hmAT, hback_at⟩ :=
            commitMem_lens_ar_tmp hcfgA (harA_eq.trans har0_eq) hmK
          clear hmK
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mK1 arK1 harK1 hpk_len hmK1
              have harK1_len : arK1.length = h0.arena_cap.toNat := hpk_len.trans harK_len
              have hmK1_c : CommitMem F hp hA
                  { vsF with arena := arK1, flags := flK, glue_used := guK } R mK1 :=
                hback_at arK1 mK1 (by fperm hmK1)
              clear hmAT hmK1 hback_at R_at
              have hhold1 : ∀ i < hL.arena_len.toNat + 3, arK1[i]? = arS0[i]? := fun i hi => by
                rw [harK1, List.getElem?_set_ne (by omega)]; exact hhold i hi
              have hlits1 : ∀ j < (k + 1#32).toNat,
                  arK1[hL.arena_len.toNat + 3 + j]? = tmpF[j]? := by
                intro j hj; rw [hk1_n] at hj
                by_cases hjk : j = k.toNat
                · subst hjk
                  rw [harK1, show hL.arena_len.toNat + 3 + k.toNat =
                    hL.arena_len.toNat + k.toNat + 3 by omega,
                    List.getElem?_set_self har_idx, List.getElem?_eq_getElem hk_tmp]
                · rw [harK1, List.getElem?_set_ne (by omega)]; exact hlits j (by omega)
              fjoin0! (CommitMarkJoinInv F hp h0 hA vsL vsF arK1 R)
              · rename_i _ m2 hmk_inv
                rcases hmk_inv with ⟨fl2, gu2, hfl2, hgu2, hgu23_2, hm2⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hCp (k + 1#32, arK1, fl2, gu2) m2 (by dsimp only; omega)
                      ⟨by omega, harK1_len, hfl2, hgu2, hgu23_2, hhold1, hlits1, hm2⟩
              · rename_i _ hMk
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine commit_call_mark hMark
                        (by have := hb0.cur_vars_le; change hL.cur_vars.toNat < 2 ^ 32
                            rw [hcvL]; omega)
                        (by change hL.cur_vars.toNat ≤ flK.length
                            rw [hcvL, hflK_len]; exact hb0.cur_vars_le)
                        hguK_len hmK1_c
                        (fun fl2 gu2 m2 hfl2 hgu2 hgu23_mk hm2 =>
                          hMk m2 ⟨fl2, gu2, hfl2.trans hflK_len, hgu2,
                            hgu23_mk.trans hgu23_K, hm2⟩)
                  · ftactic =>
                      exact ⟨flK, guK, hflK_len, hguK_len, hgu23_K, hmK1_c⟩
      · ftactic =>
          have hk_eq : k.toNat = nsz.toNat := by omega
          exact hkPs arK flK guK mK harK_len hflK_len hguK_len hgu23_K hhold (hk_eq ▸ hlits) hmK

private theorem commit_cp_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mS0 : Mem 64} {nsz hidx : BitVec 32} {tmpF arS0 : List (BitVec 32)}
    {Step2 : BitVec 32 × FullHdr × ArrVals → Mem 64 → Prop} {J : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep2 : ∀ s m, Step2 s m → J (s.1, ()) m)
    (hStep2_ok : ∀ kB hN vsU mU, CommitStateOk F0 F_cur h0 vs0 hN vsU →
      CommitMem F hp hN vsU R mU → Step2 (kB, hN, vsU) mU)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hmvL : hL.max_vars = h0.max_vars) (hacL : hL.arena_cap = h0.arena_cap)
    (hflL_len : vsL.flags.length = h0.max_vars.toNat) (hguL_len : vsL.glue_used.length = 64)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat)
    (hnsz_le_tmp : nsz.toNat ≤ tmpF.length) (_htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_nd : ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (harS0_len : arS0.length = h0.arena_cap.toNat)
    (harS0_0 : arS0[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (harS0_1 : arS0[hL.arena_len.toNat + 1]? = some 2#32)
    (harS0_2 : arS0[hL.arena_len.toNat + 2]? = some nsz)
    (harS0_pref : ∀ i < hL.arena_len.toNat, arS0[i]? = vsL.arena[i]?)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hmS0_c : CommitMem F hp (hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64))
      { vsL with tmp_lits := tmpF, arena := arS0 } R mS0) :
    wp Γ Q X
      (commitCpLoopSub hp h0.scratch_buf h0.tmp_lits h0.cur_vars hidx nsz (J, ())
        hL.arena_len hL.arena) mS0 := by
  have _hmx0 := hb0.max_vars_lt; have _hac0 := hb0.arena_cap_lt
  unfold dimacsBound at _hmx0 _hac0
  have hacL_n : hL.arena_cap.toNat = h0.arena_cap.toNat := congrArg BitVec.toNat hacL
  fsplit_wp (commit_cp_loop_slice_wp Γ F hMark hb0 hcfgL hcvL hacL hflL_len hguL_len
    hcap_ok hnsz_le_tmp harS0_len hmS0_c ?_)
  intro arK flK guK mK harK_len hflK_len hguK_len hgu23_K hhold hlits hmK
  have hhold' : ∀ i < hL.arena_len.toNat, arK[i]? = vsL.arena[i]? :=
    fun i hi => (hhold i (by omega)).trans (harS0_pref i hi)
  obtain ⟨hstA, href_al⟩ := commit_after_copy hstF hdm0 rfl hnsz_ge3 hcap_ok
    hnsz_le_tmp hflt_lt hflt_nd hflt_ent (hacL.symm ▸ harK_len)
    (hmvL.symm ▸ hflK_len) hguK_len hgu23_K hhold'
    ((hhold hL.arena_len.toNat (by omega)).trans harS0_0)
    ((hhold (hL.arena_len.toNat + 1) (by omega)).trans harS0_1)
    ((hhold (hL.arena_len.toNat + 2) (by omega)).trans harS0_2) hlits
  have hcr_lt31 : hL.arena_len.toNat < 2 ^ 31 := by have := hstF.bounds.arena_len_le; omega
  have hsz_lt31 : nsz.toNat < 2 ^ 31 := by have := hb0.cur_vars_le; omega
  let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
  exact commit_ps_loop_wp (hA := hA) Γ F hF hPush hUpd hRet hStep2 hStep2_ok hb0 hhidx_lt
    (hacL ▸ hcap_ok) hdm0 hnsz_ge3 hsz_lt31 hcr_lt31 harK_len (by omega)
    (congrArg FullHdrCfg.arena hcfgL) rfl
    rfl (fun j hj => by rw [hlits j hj]; exact hflt_lt j hj) href_al hstA hmK

private noncomputable def CommitStepJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (BitVec 32 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, hS, vsS) mS => CommitStateOk F0 F_cur h0 vs0 hS vsS ∧ CommitMem F hp hS vsS R mS

private noncomputable def CommitBinOccInv (hp wv_p : BitVec 64) (h0 h1 : FullHdr)
    (wv : List (BitVec 32)) (R_occ : Mem 64 → Prop) : List (BitVec 32) → Mem 64 → Prop :=
  fun ws2' m' =>
    ws2'.length = 2 * h0.max_vars.toNat ∧
    (Eq (h1.At hp) ⋆ array (t := i32) wv_p wv ⋆ array (t := i32) h1.work_stk2 ws2' ⋆ R_occ) m'

private theorem commit_bin_upd2_wp {Γ : Env} {F : ElimExtraFrame}
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h1 : FullHdr} {vs0 vs1' : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m1' : Mem 64} {hidx kB l0 l1 : BitVec 32} {Js2 : Cont [i32]}
    (hStep2 : ∀ (s : BitVec 32 × FullHdr × ArrVals) m,
      CommitStepJoinInv F F0 F_cur hp h0 vs0 R s m → Js2 (s.1, ()) m)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hst1' : CommitStateOk F0 F_cur h0 vs0 h1 vs1')
    (hm1' : CommitMem F hp h1 vs1' R m1') :
    wp Γ Q X (commitBinUpdSub hp h0.scratch_buf hidx kB (Js2, ()) l0 l1) m1' := by
  unfold commitBinUpdSub
  obtain ⟨R_s1, hmS1, hback_s1⟩ :=
    commitMem_read_scr hst1'.frame.hdr.cfg hst1'.scr_eq hm1'
  clear hm1'
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm1' := hback_s1 (); clear hmS1 R_s1 hback_s1
      refine commit_call_heapUpd hUpd hst1' hm1' (fun vs2 m2 _ hst2 hm2 => ?_)
      clear hm1'
      obtain ⟨R_s2, hmS2, hback_s2⟩ :=
        commitMem_read_scr hst2.frame.hdr.cfg hst2.scr_eq hm2
      clear hm2
      sym =>
        fsteps_nogrp
        ftactic =>
          have hm2 := hback_s2 (); clear hmS2 R_s2 hback_s2
          refine commit_call_heapUpd hUpd hst2 hm2 (fun vs3 m3 _ hst3 hm3 =>
            hStep2 (kB, h1, vs3) m3 ⟨hst3, hm3⟩)

private theorem commit_bin_occ2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp wv_p : BitVec 64} {h0 h1 : FullHdr} {wv ws2 : List (BitVec 32)}
    {R_occ : Mem 64 → Prop} {m1 : Mem 64} {l0 l1 old0 old1 : BitVec 32} {Jocc : Cont []}
    (hb0 : DenseHdrBounds h0)
    (hl0_lt : l0.toNat < 2 * h0.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h0.cur_vars.toNat)
    (hwv_l : wv.length = 4 * h0.max_vars.toNat) (hws2_l : ws2.length = 2 * h0.max_vars.toNat)
    (hmO : (Eq (h1.At hp) ⋆ array (t := i32) wv_p wv ⋆
      array (t := i32) h1.work_stk2 ws2 ⋆ R_occ) m1)
    (hJocc : ∀ ws2' m', CommitBinOccInv hp wv_p h0 h1 wv R_occ ws2' m' → Jocc () m') :
    wp Γ Q X (commitBinOccSub hp l0 l1 wv_p old0 old1 (Jocc, ())) m1 := by
  unfold commitBinOccSub
  have hmx0 := hb0.max_vars_lt; unfold dimacsBound at hmx0
  have hcv0 := hb0.cur_vars_le
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (α := List (BitVec 32))
          (CommitBinOccInv hp wv_p h0 h1 wv R_occ)
          (fun _ ws2a mA ⟨hws2a, hmA⟩ => ?_)
          (fun _ hJa => ?_)
        · rw [Blocks.get_here]
          clear hmO
          refine wp_join_state0 (α := List (BitVec 32))
            (CommitBinOccInv hp wv_p h0 h1 wv R_occ)
            (fun _ ws2b mB hinvB => by rw [Blocks.get_here]; exact hJocc ws2b mB hinvB)
            (fun _ hJb => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_state0 (α := List (BitVec 32))
                  (CommitBinOccInv hp wv_p h0 h1 wv R_occ)
                  (fun _ ws2b mB hinvB => by rw [Blocks.get_here]; exact hJb ws2b mB hinvB)
                  (fun _ hJb2 => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i mB ws2b _ hpk_l hmB
                      exact hJb2 ws2b mB ⟨hpk_l.trans hws2a, by fperm hmB⟩
                  · ftactic => exact hJb2 ws2a mA ⟨hws2a, hmA⟩
            · ftactic => exact hJb ws2a mA ⟨hws2a, hmA⟩
        · sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i mA ws2a _ hpk_l hmA
                exact hJa ws2a mA ⟨hpk_l.trans hws2_l, by fperm hmA⟩
            · ftactic => exact hJa ws2 m1 ⟨hws2_l, hmO⟩
    · ftactic => exact hJocc ws2 m1 ⟨hws2_l, hmO⟩

private theorem commit_post_flt_bin_wp (Γ : Env) (F : ElimExtraFrame)
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mF : Mem 64} {nsz hidx kB : BitVec 32} {tmpF : List (BitVec 32)} {Js2 : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep2 : ∀ (s : BitVec 32 × FullHdr × ArrVals) m,
      CommitStepJoinInv F F0 F_cur hp h0 vs0 R s m → Js2 (s.1, ()) m)
    (hb0 : DenseHdrBounds h0) (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcfgL : h0.CfgEq hL) (hmvL : hL.max_vars = h0.max_vars)
    (hnsz2 : nsz.toNat = 2) (hnsz_le_tmp : nsz.toNat ≤ tmpF.length)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF) :
    wp Γ Q X (commitPostFltBinSub hp h0.scratch_buf h0.tmp_lits hidx kB (Js2, ())) mF := by
  unfold commitPostFltBinSub
  have h0_lt : 0 < tmpF.length := by omega
  have h1_lt : 1 < tmpF.length := by omega
  obtain ⟨R_twv, hmTmp, hback_twv⟩ := commitMem_read_hdr_tmp_wv hcfgL hmF_c; clear hmF_c
  have hmx0 := hb0.max_vars_lt; unfold dimacsBound at hmx0
  have hcv0 := hb0.cur_vars_le
  have hpwvL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfgL
  have hwvL_l : vsL.watch_vec.length = 4 * h0.max_vars.toNat := by
    rw [← hmvL]; exact hstF.arr_lens .watch_vec (by decide)
  have hl0_lt : (tmpF[0]'h0_lt).toNat < 2 * h0.cur_vars.toNat := by
    have h := hflt_lt 0 (by omega)
    rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some] at h
  have hl1_lt : (tmpF[1]'h1_lt).toNat < 2 * h0.cur_vars.toNat := by
    have h := hflt_lt 1 (by omega)
    rwa [List.getElem?_eq_getElem h1_lt, Option.getD_some] at h
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmF_c := hback_twv ()
      clear hmTmp R_twv hback_twv
      have hbin_ent : (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(tmpF[0]'h0_lt).toNat, (tmpF[1]'h1_lt).toNat]) := by
        rw [hnsz2] at hflt_ent
        simpa [List.range_succ, List.getElem?_eq_getElem h0_lt,
          List.getElem?_eq_getElem h1_lt] using hflt_ent
      refine commit_call_addBin hBin hstF hmF_c hbin_ent
        (fun br h1 vs1 m1 hst1 huns1 hm1 => ?_)
      clear hmF_c
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hRet 20#64 h1 vs1 m1 hst1 (Or.inr (Or.inr rfl))
              (fun _ => huns1 (by assumption)) hm1
        · ftactic =>
            exact hRet 2#64 h1 vs1 m1 hst1 (Or.inr (Or.inl rfl)) (fun h => by cases h) hm1
        · ftactic =>
            have hmv1 : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hst1.frame.hdr.cfg
            have hpwv1 : h1.watch_vec = hL.watch_vec :=
              (congrArg FullHdrCfg.watch_vec hst1.frame.hdr.cfg).trans hpwvL.symm
            have hwv1_l : vs1.watch_vec.length = 4 * h0.max_vars.toNat := by
              rw [← hmv1]; exact hst1.arr_lens .watch_vec (by decide)
            have hws2_1l : vs1.work_stk2.length = 2 * h0.max_vars.toNat := by
              rw [← hmv1]; exact hst1.arr_lens .work_stk2 (by decide)
            obtain ⟨R_occ, hmO, hback_occ⟩ := commitMem_lens_wv_ws2 hpwv1 hm1; clear hm1
            refine wp_join_state0 (α := List (BitVec 32))
              (CommitBinOccInv hp hL.watch_vec h0 h1 vs1.watch_vec R_occ)
              (fun _ ws2' m1' ⟨hws2', hm1'_o⟩ => by
                rw [Blocks.get_here]
                exact commit_bin_upd2_wp hUpd hStep2 hhidx_lt
                  (commit_after_ws2 hst1 (hmv1.symm ▸ hws2')) (hback_occ ws2' m1' hm1'_o))
              (fun _ hJocc =>
                commit_bin_occ2_wp hb0 hl0_lt hl1_lt hwv1_l hws2_1l hmO hJocc)

private theorem commit_post_flt_large_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mF : Mem 64} {nsz hidx : BitVec 32} {tmpF : List (BitVec 32)} {Js2 : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep2 : ∀ (s : BitVec 32 × FullHdr × ArrVals) m,
      CommitStepJoinInv F F0 F_cur hp h0 vs0 R s m → Js2 (s.1, ()) m)
    (hb0 : DenseHdrBounds h0) (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hmvL : hL.max_vars = h0.max_vars) (hacL : hL.arena_cap = h0.arena_cap)
    (hflL_len : vsL.flags.length = h0.max_vars.toNat) (hguL_len : vsL.glue_used.length = 64)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (hnsz_ge3 : 3 ≤ nsz.toNat)
    (hnsz_le_tmp : nsz.toNat ≤ tmpF.length) (htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_nd : ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF) :
    wp Γ Q X
      (commitPostFltLargeSub hp h0.scratch_buf h0.tmp_lits h0.cur_vars hidx nsz (Js2, ())) mF := by
  unfold commitPostFltLargeSub
  have _hac0 := hb0.arena_cap_lt; unfold dimacsBound at _hac0
  have hacL_n : hL.arena_cap.toNat = h0.arena_cap.toNat := congrArg BitVec.toNat hacL
  refine wp_call_of_spec _ _ (hAlloc _ mF _ X ?_)
  dsimp only [allocClauseSpecWith, vals, Arg.val]
  refine ⟨hL, vsL.arena,
    ArrSet hL (bveCommitArrs.filter (· ∉ ([.arena] : List ArrayFieldTag)))
      { vsL with tmp_lits := tmpF } ⋆ R,
    ⟨hstF.bounds.arena_len_le, hstF.arr_lens .arena (by decide), by omega⟩,
    by change (Eq (hL.At hp) ⋆ ArrSet hL bveCommitArrs { vsL with tmp_lits := tmpF } ⋆
         F hp hL ⋆ R) mF at hmF_c
       fcarve [.arena] at hmF_c; dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hmF_c
       fperm hmF_c, ?_⟩
  split
  · sym =>
      fsteps_nogrp
      ftactic =>
        rename_i mOom hmOom
        refine hRet 2#64 (hL.set_oom 1#64) { vsL with tmp_lits := tmpF } mOom
          (commit_after_oom hstF) (Or.inr (Or.inl rfl)) (fun h => by cases h) ?_
        rw [← hF hp hL (hL.set_oom 1#64) rfl,
            ← ArrSet.congr_hdr (rfl : hL.CfgEq (hL.set_oom 1#64))]
        sep_perm
  · intro mA hmA
    let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
    let arA := (((vsL.arena.set hL.arena_len.toNat (arenaHdrWord 0#32 false)).set
      (hL.arena_len.toNat + 1) 2#32).set (hL.arena_len.toNat + 2) nsz)
    have hcfgA : h0.CfgEq hA := hcfgL
    have hal_ne_sent : ¬hL.arena_len = 0xFFFFFFFF#64 := fun heq => by
      have h1 := congrArg BitVec.toNat heq
      have hff : (0xFFFFFFFF#64 : BitVec 64).toNat = 0xFFFFFFFF := rfl
      have := hstF.bounds.arena_len_le; rw [hff] at h1; omega
    have hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat := by
      have := hstF.bounds.arena_len_le; omega
    have harA_len : arA.length = h0.arena_cap.toNat := by
      simp only [arA, List.length_set]; exact harL_len
    have hmA_c : CommitMem F hp hA { vsL with tmp_lits := tmpF, arena := arA } R mA := by
      unfold CommitMem
      rw [← ArrSet.congr_hdr (rfl : hL.CfgEq hA)]
      fcarve [.arena]
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; sep_perm
    have hmAr0 := hmA_c
    clear hmA hmA_c
    unfold CommitMem at hmAr0
    rw [arrSet_eq_wsAt hA bveCommitArrs bveCommitArrs_nodup] at hmAr0
    focus_slice .arena at hmAr0
    dsimp only [ArrVals.get] at hmAr0
    have hal_lt_ar : hL.arena_len.toNat < arA.length := by omega
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i mS0 arS0 harS0 hpk_len hmS0
        unfocus_slice at hmS0
        rw [wsAt_eq_arrSet hA bveCommitArrs bveCommitArrs_nodup] at hmS0
        have harS0_len : arS0.length = h0.arena_cap.toNat := hpk_len.trans harA_len
        have harA_0 : arA[hL.arena_len.toNat] = arenaHdrWord 0#32 false := by simp only [arA]; flist
        have hmS0_c : CommitMem F hp hA
            { vsL with tmp_lits := tmpF, arena := arS0 } R mS0 := by
          unfold CommitMem; dsimp only [ArrVals.set] at hmS0; fperm
        have harS0_0 : arS0[hL.arena_len.toNat]? =
            some (arenaHdrWord 0#32 false ||| 0x01000000#32) := by
          rw [harS0, List.getElem?_set_self (by omega)]
          exact congrArg (fun x => some (x ||| 0x01000000#32)) harA_0
        have harS0_1 : arS0[hL.arena_len.toNat + 1]? = some 2#32 := by
          rw [harS0, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by rw [List.length_set, harL_len]; omega)]
        have harS0_2 : arS0[hL.arena_len.toNat + 2]? = some nsz := by
          rw [harS0, List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by rw [List.length_set, List.length_set, harL_len]; omega)]
        have harS0_pref : ∀ i < hL.arena_len.toNat, arS0[i]? = vsL.arena[i]? :=
          fun i hi => by
            rw [harS0, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact commit_cp_loop_wp Γ F hF hPush hMark hUpd hRet hStep2
          (fun _ hN vsU mU hstU hmU => ⟨hstU, hmU⟩) hb0 hhidx_lt hdm0 hcfgL hcvL
          hmvL hacL hflL_len hguL_len hnsz_ge3 hcap_ok hnsz_le_tmp htmpF_len
          hflt_lt hflt_nd hflt_ent harS0_len harS0_0 harS0_1 harS0_2 harS0_pref hstF hmS0_c

private theorem commit_post_flt_else1_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mF : Mem 64} {nsz hidx kB : BitVec 32} {tmpF : List (BitVec 32)} {J : Cont [i32]}
    (hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL)
    (hStep : ∀ (s : BitVec 32 × FullHdr × ArrVals) m,
      CommitStepJoinInv F F0 F_cur hp h0 vs0 R s m → J (s.1, ()) m)
    (hb0 : DenseHdrBounds h0)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hdm0 : ¬h0.dense_mode = 0#64)
    (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hmvL : hL.max_vars = h0.max_vars) (hacL : hL.arena_cap = h0.arena_cap)
    (hflL_len : vsL.flags.length = h0.max_vars.toNat) (hguL_len : vsL.glue_used.length = 64)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (hne0 : ¬nsz = 0#32) (hne1 : ¬nsz = 1#32)
    (hnsz_le_tmp : nsz.toNat ≤ tmpF.length) (htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_nd : ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF) :
    wp Γ Q X
      (commitPostFltElse1Sub hp h0.scratch_buf h0.tmp_lits h0.cur_vars hidx nsz kB (J, ()))
      mF := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32 × FullHdr × ArrVals) (fun s => (s.1, ()))
    (CommitStepJoinInv F F0 F_cur hp h0 vs0 R)
    (fun _ ⟨kS, hS, vsS⟩ m' hinv => by
      rw [Blocks.get_here]; exact hStep (kS, hS, vsS) m' hinv)
    (fun _ hStep2 => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnsz2 : nsz.toNat = 2 := by
          have h2v : nsz = 2#32 := by assumption
          rw [h2v]; rfl
        fsplit_wp (commit_post_flt_bin_wp Γ F hBin hUpd hRet hStep2 hb0 hhidx_lt hcfgL hmvL
          hnsz2 hnsz_le_tmp hflt_lt hflt_ent hstF hmF_c)
    · ftactic =>
        have hnsz_ge3 : 3 ≤ nsz.toNat := by
          have h2n : ¬nsz = 2#32 := by assumption
          wnf_omega
        fsplit_wp (commit_post_flt_large_wp Γ F hF hAlloc hPush hMark hUpd hRet hStep2 hb0
          hhidx_lt hdm0 hcfgL hcvL hmvL hacL hflL_len hguL_len harL_len hnsz_ge3 hnsz_le_tmp
          htmpF_len hflt_lt hflt_nd hflt_ent hstF hmF_c)

private theorem commit_flt_body_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {p r_end : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} (sz : Nat) {k nsz : BitVec 32} {tmpK : List (BitVec 32)}
    {R_flt : Mem 64 → Prop}
    {JsB : Cont [Ty.bool, i32, i32]} {JsL : Cont [i32, i32]}
    (origLits fltLits : Nat → List Nat)
    (horig_def : ∀ k, origLits k =
      (List.range k).map fun j => (vs0.scratch_buf[p.toNat + 1 + j]?.getD 0#32).toNat)
    (hflt_def : ∀ k, fltLits k = (origLits k).filter fun l => vsL.values[l]?.getD 0#8 == 0#8)
    (hB : ∀ (s : Bool × BitVec 32 × BitVec 32 × List (BitVec 32)) mB,
      (s.2.2.2.length = h0.max_vars.toNat ∧
        (s.1 = false → s.2.1.toNat = (fltLits sz).length ∧
          (∀ j < s.2.1.toNat, (s.2.2.2[j]?.getD 0#32).toNat = (fltLits sz)[j]?.getD 0) ∧
          (∀ l ∈ origLits sz, vsL.values[l]?.getD 0#8 ≠ 1#8)) ∧
        (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
          array (t := i32) h0.tmp_lits s.2.2.2 ⋆
          array (t := i8) h0.values vsL.values ⋆ R_flt) mB) →
      JsB (s.1, s.2.1, s.2.2.1, ()) mB)
    (hFL : ∀ (s : BitVec 32 × BitVec 32 × List (BitVec 32)) m',
      sz - s.1.toNat < sz - k.toNat →
      (s.1.toNat ≤ sz ∧ s.2.2.length = h0.max_vars.toNat ∧
        s.2.1.toNat = (fltLits s.1.toNat).length ∧
        (∀ j < s.2.1.toNat, (s.2.2[j]?.getD 0#32).toNat = (fltLits s.1.toNat)[j]?.getD 0) ∧
        (∀ l ∈ origLits s.1.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8) ∧
        (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
          array (t := i32) h0.tmp_lits s.2.2 ⋆
          array (t := i8) h0.values vsL.values ⋆ R_flt) m') →
      JsL (s.2.1, s.1, ()) m')
    (hb0 : DenseHdrBounds h0) (_hsc0' : h0.scratch_cap.toNat < dimacsBound)
    (hscr0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hre0 : r_end.toNat ≤ h0.scratch_cap.toNat) (hsz_le : p.toNat + 1 + sz ≤ r_end.toNat)
    (hsz_eq : vs0.scratch_buf[p.toNat].toNat = sz)
    (hsz_le_cv : sz ≤ h0.cur_vars.toNat)
    (hcvL : hL.cur_vars = h0.cur_vars)
    (hvaL_len : vsL.values.length = 2 * h0.max_vars.toNat)
    (hlits_lt : ∀ j < sz,
      (vs0.scratch_buf[p.toNat + 1 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hk_le : k.toNat ≤ sz)
    (htmpK_len : tmpK.length = h0.max_vars.toNat)
    (hnsz_len : nsz.toNat = (fltLits k.toNat).length)
    (htmp_flt : ∀ j < nsz.toNat, (tmpK[j]?.getD 0#32).toNat = (fltLits k.toNat)[j]?.getD 0)
    (horig_nsat : ∀ l ∈ origLits k.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8)
    (hmK : (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
      array (t := i32) h0.tmp_lits tmpK ⋆
      array (t := i8) h0.values vsL.values ⋆ R_flt) mK) :
    wp Γ Q X (commitFltBodySub h0.scratch_buf h0.tmp_lits h0.values
      (vs0.scratch_buf[p.toNat]) (p + 1#64) (JsB, ()) (JsL, ()) nsz k) mK := by
  have _hmx0 := hb0.max_vars_lt
  unfold dimacsBound at _hmx0 _hsc0'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk_lt : k.toNat < sz := by
          have hc : k.toNat < (vs0.scratch_buf[p.toNat]).toNat := by assumption
          rwa [hsz_eq] at hc
        have hpk_scr : p.toNat + 1 + k.toNat < vs0.scratch_buf.length := by omega
        have hlk_lt : (vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat < 2 * h0.cur_vars.toNat := by
          have h1 := hlits_lt k.toNat hk_lt
          rwa [List.getElem?_eq_getElem hpk_scr, Option.getD_some] at h1
        have hlk_va : (vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat < vsL.values.length := by
          have := hb0.cur_vars_le; omega
        have hk1_n : (k + 1#32).toNat = k.toNat + 1 := by wnf_omega
        have hnsz_le_k : nsz.toNat ≤ k.toNat := by
          rw [hnsz_len, hflt_def]
          exact Nat.le_trans List.filter_sublist.length_le (by simp [horig_def])
        have hnsz_lt_tmp : nsz.toNat < tmpK.length := by have := hb0.cur_vars_le; omega
        have hnsz1_n : (nsz + 1#32).toNat = nsz.toNat + 1 := by wnf_omega
        have hidx_eq : p.toNat + k.toNat + 1 = p.toNat + 1 + k.toNat := by omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hB (true, nsz, k, tmpK) mK ⟨htmpK_len, fun h => Bool.noConfusion h, hmK⟩
          · ftactic =>
              have hidx1 : p.toNat + k.toNat + 1 < vs0.scratch_buf.length := hidx_eq.symm ▸ hpk_scr
              have hscr_k : vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1 =
                  vs0.scratch_buf[p.toNat + 1 + k.toNat]'hpk_scr := by simp only [hidx_eq]
              have hlk_va1 : (vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat <
                  vsL.values.length := hscr_k ▸ hlk_va
              have hlv_eq1 : vsL.values[(vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat]'
                  hlk_va1 = vsL.values[(vs0.scratch_buf[p.toNat + 1 + k.toNat]'hpk_scr).toNat]'
                  hlk_va := by simp only [hscr_k]
              have hnsgt : BitVec.slt (BitVec.ofNat 32 0)
                  (BitVec.signExtend 32 (vsL.values[(vs0.scratch_buf[p.toNat + k.toNat +
                    1]'hidx1).toNat]'hlk_va1)) = false := by assumption
              have hlv_ne1 : vsL.values[(vs0.scratch_buf[p.toNat + 1 +
                  k.toNat]).toNat]?.getD 0#8 ≠ 1#8 := by
                intro heq
                rw [List.getElem?_eq_getElem hlk_va, Option.getD_some] at heq
                rw [hlv_eq1, heq] at hnsgt; exact absurd hnsgt (by decide)
              have horig_succ : origLits (k.toNat + 1) = origLits k.toNat ++
                  [(vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat] := by
                simp only [horig_def, List.range_succ, List.map_append, List.map_cons,
                  List.map_nil, List.getElem?_eq_getElem hpk_scr, Option.getD_some]
              have hnsat1 : ∀ l ∈ origLits (k.toNat + 1), vsL.values[l]?.getD 0#8 ≠ 1#8 := by
                intro l hl; rw [horig_succ, List.mem_append] at hl
                rcases hl with h1 | h2
                · exact horig_nsat l h1
                · rw [List.mem_singleton] at h2; subst h2; exact hlv_ne1
              refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                (fun s => (s.1, ()))
                (fun (nsz', tmp') m' => tmp'.length = h0.max_vars.toNat ∧
                  nsz'.toNat = (fltLits (k.toNat + 1)).length ∧
                  (∀ j < nsz'.toNat, (tmp'[j]?.getD 0#32).toNat =
                    (fltLits (k.toNat + 1))[j]?.getD 0) ∧
                  (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                    array (t := i32) h0.tmp_lits tmp' ⋆
                    array (t := i8) h0.values vsL.values ⋆ R_flt) m')
                (fun _ ⟨nsz', tmp'⟩ m' ⟨ht', hn', hf', hm'⟩ => by
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hFL (k + 1#32, nsz', tmp') m' (by dsimp only; rw [hk1_n]; omega)
                        ⟨by rw [hk1_n]; omega, ht', by rw [hk1_n]; exact hn',
                         by rw [hk1_n]; exact hf', by rw [hk1_n]; exact hnsat1, hm'⟩)
                (fun _ hJF => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i mK1 tmpK1 htmpK1 hpk_len hmK1
                    have heqv : BitVec.signExtend 32
                        (vsL.values[(vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat]'hlk_va1)
                        = BitVec.ofNat 32 0 := by assumption
                    have hlv0 : vsL.values[(vs0.scratch_buf[p.toNat + 1 +
                        k.toNat]).toNat]?.getD 0#8 = 0#8 := by
                      rw [List.getElem?_eq_getElem hlk_va, Option.getD_some]
                      rw [hlv_eq1] at heqv
                      rcases hst.witness.vals_domain _ (by rw [hcvL]; exact hlk_lt) with
                        hv | hv | hv <;>
                      rw [List.getElem?_eq_getElem hlk_va, Option.getD_some] at hv
                      · exact hv
                      · rw [hv] at heqv; exact absurd heqv (by decide)
                      · rw [hv] at heqv; exact absurd heqv (by decide)
                    have hflt_succ : fltLits (k.toNat + 1) = fltLits k.toNat ++
                        [(vs0.scratch_buf[p.toNat + 1 + k.toNat]).toNat] := by
                      simp only [hflt_def, horig_succ, List.filter_append, List.filter_cons, hlv0,
                        beq_self_eq_true, ↓reduceIte, List.filter_nil]
                    refine hJF (nsz + 1#32, tmpK1) mK1
                      ⟨hpk_len.trans htmpK_len,
                       by rw [hnsz1_n, hflt_succ, List.length_append, List.length_singleton,
                           hnsz_len],
                       ?_, by fperm hmK1⟩
                    intro j hj; rw [hnsz1_n] at hj; rw [hflt_succ]
                    by_cases hjn : j = nsz.toNat
                    · subst hjn
                      rw [htmpK1, List.getElem?_set_self hnsz_lt_tmp, Option.getD_some,
                        List.getElem?_append_right (by omega),
                        show nsz.toNat - (fltLits k.toNat).length = 0 by omega]
                      simp [hidx_eq]
                    · rw [htmpK1, List.getElem?_set_ne (by omega),
                        List.getElem?_append_left (by omega)]
                      exact htmp_flt j (by omega)
                · ftactic =>
                    have hnev : ¬BitVec.signExtend 32
                        (vsL.values[(vs0.scratch_buf[p.toNat + k.toNat + 1]'hidx1).toNat]'hlk_va1)
                        = BitVec.ofNat 32 0 := by assumption
                    have hlv_ne0 : vsL.values[(vs0.scratch_buf[p.toNat + 1 +
                        k.toNat]).toNat]?.getD 0#8 ≠ 0#8 := by
                      rw [List.getElem?_eq_getElem hlk_va, Option.getD_some]
                      intro heq; rw [hlv_eq1, heq] at hnev; exact hnev (by decide)
                    have hflt_succ : fltLits (k.toNat + 1) = fltLits k.toNat := by
                      simp only [hflt_def, horig_succ, List.filter_append, List.filter_cons,
                        beq_iff_eq, hlv_ne0, ↓reduceIte, List.filter_nil, List.append_nil]
                    exact hJF (nsz, tmpK) mK
                      ⟨htmpK_len, by rw [hflt_succ]; exact hnsz_len,
                       by rw [hflt_succ]; exact htmp_flt, hmK⟩
    · ftactic =>
        have hnc : ¬k.toNat < vs0.scratch_buf[p.toNat].toNat := by assumption
        have hk_eq : k.toNat = sz := by rw [hsz_eq] at hnc; omega
        exact hB (false, nsz, k, tmpK) mK
          ⟨htmpK_len, fun _ => ⟨hk_eq ▸ hnsz_len, hk_eq ▸ htmp_flt, hk_eq ▸ horig_nsat⟩, hmK⟩

private noncomputable def CommitOuterInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp r_end : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (p, hL, vsL) mL =>
    p.toNat ≤ r_end.toNat ∧
    ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat p.toNat ∧
    CommitStateOk F0 F_cur h0 vs0 hL vsL ∧ CommitMem F hp hL vsL R mL

private def commitOrigLits (vs0 : ArrVals) (p_nat : Nat) (k : Nat) : List Nat :=
  (List.range k).map fun j => (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat

private def commitFltLits (vs0 vsL : ArrVals) (p_nat : Nat) (k : Nat) : List Nat :=
  (commitOrigLits vs0 p_nat k).filter fun l => vsL.values[l]?.getD 0#8 == 0#8

private def CommitBrkSt : Type := Bool × BitVec 32 × BitVec 32 × List (BitVec 32)
private def CommitFltSt : Type := BitVec 32 × BitVec 32 × List (BitVec 32)

private noncomputable def CommitFltPost
    (h0 : FullHdr) (vs0 vsL : ArrVals) (p_nat sz : Nat) (R_flt : Mem 64 → Prop) :
    CommitBrkSt → Mem 64 → Prop :=
  fun (sat, nsz, _, tmpF) mF =>
    tmpF.length = h0.max_vars.toNat ∧
    (sat = false →
      nsz.toNat = (commitFltLits vs0 vsL p_nat sz).length ∧
      (∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat =
        (commitFltLits vs0 vsL p_nat sz)[j]?.getD 0) ∧
      (∀ l ∈ commitOrigLits vs0 p_nat sz, vsL.values[l]?.getD 0#8 ≠ 1#8)) ∧
    (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
      array (t := i32) h0.tmp_lits tmpF ⋆
      array (t := i8) h0.values vsL.values ⋆ R_flt) mF

private noncomputable def CommitFltInv
    (h0 : FullHdr) (vs0 vsL : ArrVals) (p_nat sz : Nat) (R_flt : Mem 64 → Prop) :
    CommitFltSt → Mem 64 → Prop :=
  fun (k, nsz, tmpK) mK =>
    k.toNat ≤ sz ∧ tmpK.length = h0.max_vars.toNat ∧
    nsz.toNat = (commitFltLits vs0 vsL p_nat k.toNat).length ∧
    (∀ j < nsz.toNat, (tmpK[j]?.getD 0#32).toNat =
      (commitFltLits vs0 vsL p_nat k.toNat)[j]?.getD 0) ∧
    (∀ l ∈ commitOrigLits vs0 p_nat k.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8) ∧
    (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
      array (t := i32) h0.tmp_lits tmpK ⋆
      array (t := i8) h0.values vsL.values ⋆ R_flt) mK

private theorem commit_hdr_loads_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kAfter : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kAfter h0.scratch_buf h0.tmp_lits h0.values h0.cur_vars) m) :
    wp Γ Q X (commitHdrLoadsSlice hp kAfter) m := by
  unfold commitHdrLoadsSlice
  sym => fsteps_nogrp; ftactic => exact hk

private theorem commit_post_flt_unit_wp {Γ : Env} {F : ElimExtraFrame}
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mF : Mem 64} {nsz kB : BitVec 32} {tmpF : List (BitVec 32)} {Js : Cont [i32]}
    (hRet : ∀ r h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp h' vs' R m' → Q (r, ()) m')
    (hStep : ∀ (s : BitVec 32 × FullHdr × ArrVals) m,
      CommitStepJoinInv F F0 F_cur hp h0 vs0 R s m → Js (s.1, ()) m)
    (hcfgL : h0.CfgEq hL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hnsz1 : nsz.toNat = 1) (hnsz_le_tmp : nsz.toNat ≤ tmpF.length)
    (hflt_lt : ∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hflt_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat)))
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL { vsL with tmp_lits := tmpF })
    (hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF) :
    wp Γ Q X (commitPostFltUnitSub hp h0.tmp_lits kB (Js, ())) mF := by
  unfold commitPostFltUnitSub
  have h0_lt : 0 < tmpF.length := by omega
  obtain ⟨R_t1, hmTmp⟩ := commitMem_read_tmp hcfgL hmF_c
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmTmp R_t1
      have hl0_lt : (tmpF[0]'h0_lt).toNat < 2 * hL.cur_vars.toNat := by
        have h1 := hflt_lt 0 (by omega)
        rw [List.getElem?_eq_getElem h0_lt, Option.getD_some] at h1
        rw [hcvL]; exact h1
      have hl0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmpF[0]'h0_lt).toNat]) := by
        rw [hnsz1] at hflt_ent
        simpa [List.range_succ, List.getElem?_eq_getElem h0_lt] using hflt_ent
      refine commit_call_assignUnit hUnit hstF hmF_c hl0_lt hl0_ent
        (fun ok h1 vs1 m1 hst1 huns1 hm1 => ?_)
      sym =>
        fsteps_nogrp
        · ftactic => exact hStep (kB, h1, vs1) m1 ⟨hst1, hm1⟩
        · ftactic =>
            exact hRet 20#64 h1 vs1 m1 hst1 (Or.inr (Or.inr rfl))
              (fun _ => huns1 (by cases ok <;> first | rfl | contradiction)) hm1

private theorem commit_post_flt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ElimExtraFrame} (hF : ElimFrameOk F)
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r_end p : BitVec 64} {hidx sz_bv nsz kB : BitVec 32} {sat : Bool}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {tmpF : List (BitVec 32)}
    {R : Mem 64 → Prop} {mF : Mem 64} {J_lp : Cont [i64]} {sz : Nat}
    (hb0 : DenseHdrBounds h0) (hdm0 : h0.dense_mode ≠ 0#64)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hsz_le_cv : sz ≤ h0.cur_vars.toNat)
    (hlits_lt : ∀ k < sz,
      (vs0.scratch_buf[p.toNat + 1 + k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range sz).map fun k =>
      (vs0.scratch_buf[p.toNat + 1 + k]?.getD 0#32).toNat / 2).Nodup)
    (hent_lits : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range sz).map fun k =>
        (vs0.scratch_buf[p.toNat + 1 + k]?.getD 0#32).toNat)))
    (hp_next_le : (p + 1#64 + sz_bv.setWidth 64).toNat ≤ r_end.toNat)
    (hp_next_lt : r_end.toNat - (p + 1#64 + sz_bv.setWidth 64).toNat < r_end.toNat - p.toNat)
    (hbuf_next : ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat
      (p + 1#64 + sz_bv.setWidth 64).toNat)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hsatF : sat = false →
      nsz.toNat = (commitFltLits vs0 vsL p.toNat sz).length ∧
      (∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat =
        (commitFltLits vs0 vsL p.toNat sz)[j]?.getD 0) ∧
      (∀ l ∈ commitOrigLits vs0 p.toNat sz, vsL.values[l]?.getD 0#8 ≠ 1#8))
    (hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF)
    (hLoop : ∀ (s : BitVec 64 × FullHdr × ArrVals) (m' : Mem 64),
      r_end.toNat - s.1.toNat < r_end.toNat - p.toNat →
      CommitOuterInv F F0 F_cur hp r_end h0 vs0 R s m' → J_lp (s.1, ()) m')
    (hRet : ∀ r h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp h' vs' R m' → Q (r, ()) m') :
    wp Γ Q X (commitPostFltSub hp h0.scratch_buf h0.tmp_lits h0.cur_vars hidx (J_lp, ())
      sz_bv (p + 1#64) sat nsz kB) mF := by
  unfold commitPostFltSub
  have hcfgL : h0.CfgEq hL := hst.frame.hdr.cfg
  have hcvL : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have hacL : hL.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hcfgL
  have hflL_len : vsL.flags.length = h0.max_vars.toNat := hmvL ▸ hst.arr_lens .flags (by decide)
  have hguL_len : vsL.glue_used.length = 64 := hst.arr_lens .glue_used (by decide)
  have harL_len : vsL.arena.length = h0.arena_cap.toNat := hacL ▸ hst.arr_lens .arena (by decide)
  have hstF := commit_after_tmp hst (hmvL.symm ▸ htmpF_len)
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hLoop (p + 1#64 + sz_bv.setWidth 64, hL, { vsL with tmp_lits := tmpF }) mF
          hp_next_lt ⟨hp_next_le, hbuf_next, hstF, hmF_c⟩
    · ftactic =>
        have hmF_u : (Eq (hL.At hp) ⋆
            ArrSet hL bveCommitArrs { vsL with tmp_lits := tmpF } ⋆
            F hp hL ⋆ R) mF := hmF_c
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m1 hm1
            have hsat_f : sat = false := by cases sat <;> first | rfl | contradiction
            obtain ⟨hnsz_len, htmp_flt, horig_nsat⟩ := hsatF hsat_f
            obtain ⟨_, _, _, _, hflt_ent⟩ := commit_flt_facts hst hcvL
              hb0.cur_vars_le htmpF_len hsz_le_cv hlits_lt hnd_lits
              hent_lits hnsz_len htmp_flt horig_nsat
            have hnsz0 : nsz.toNat = 0 := by
              have h0v : nsz = 0#32 := by assumption
              rw [h0v]; rfl
            obtain ⟨hst1, huns0⟩ := commit_after_empty hstF
              (by rw [hnsz0] at hflt_ent; simpa using hflt_ent)
            refine hRet 20#64 (hL.set_inconsistent 1#64)
              { vsL with tmp_lits := tmpF } m1 hst1
              (Or.inr (Or.inr rfl)) (fun _ => huns0) ?_
            rw [← hF hp hL (hL.set_inconsistent 1#64) rfl,
                ← ArrSet.congr_hdr (rfl : hL.CfgEq (hL.set_inconsistent 1#64))]
            sep_perm
    · ftactic =>
        have hsat_f : sat = false := by cases sat <;> first | rfl | contradiction
        obtain ⟨hnsz_len, htmp_flt, horig_nsat⟩ := hsatF hsat_f
        obtain ⟨_, hnsz_le_tmp, hflt_lt, hflt_nd, hflt_ent⟩ :=
          commit_flt_facts hst hcvL hb0.cur_vars_le htmpF_len hsz_le_cv
            hlits_lt hnd_lits hent_lits hnsz_len htmp_flt horig_nsat
        refine wp_join_state (ts := [i32])
          (α := BitVec 32 × FullHdr × ArrVals) (fun s => (s.1, ()))
          (CommitStepJoinInv F F0 F_cur hp h0 vs0 R)
          (fun _ ⟨_, hS, vsS⟩ mS ⟨hstS, hmS⟩ => by
            rw [Blocks.get_here]; dsimp only
            exact hLoop (p + 1#64 + sz_bv.setWidth 64, hS, vsS) mS
              hp_next_lt ⟨hp_next_le, hbuf_next, hstS, hmS⟩)
          (fun _ hStep => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnsz1 : nsz.toNat = 1 := by
                    have h1v : nsz = 1#32 := by assumption
                    rw [h1v]; rfl
                  exact commit_post_flt_unit_wp hUnit hRet hStep hcfgL hcvL hnsz1 hnsz_le_tmp
                    hflt_lt hflt_ent hstF hmF_c
              · ftactic =>
                  have hne0 : ¬nsz = 0#32 := by assumption
                  have hne1 : ¬nsz = 1#32 := by assumption
                  exact commit_post_flt_else1_wp Γ F hF hBin hAlloc hPush
                    hMark hUpd hRet hStep hb0 hhidx_lt hdm0 hcfgL
                    hcvL hmvL hacL hflL_len hguL_len harL_len hne0 hne1
                    hnsz_le_tmp htmpF_len hflt_lt hflt_nd hflt_ent hstF hmF_c)

private theorem commit_outer_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ElimExtraFrame} (hF : ElimFrameOk F)
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r_end p : BitVec 64} {hidx : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {J_lp : Cont [i64]}
    (hb0 : DenseHdrBounds h0) (hsc0' : h0.scratch_cap.toNat < 2 ^ 28)
    (hscr0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hdm0 : h0.dense_mode ≠ 0#64) (hre0 : r_end.toNat ≤ h0.scratch_cap.toNat)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hinv : CommitOuterInv F F0 F_cur hp r_end h0 vs0 R (p, hL, vsL) mL)
    (hLoop : ∀ (s : BitVec 64 × FullHdr × ArrVals) (m' : Mem 64),
      r_end.toNat - s.1.toNat < r_end.toNat - p.toNat →
      CommitOuterInv F F0 F_cur hp r_end h0 vs0 R s m' → J_lp (s.1, ()) m')
    (hRet : ∀ r h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp h' vs' R m' → Q (r, ()) m') :
    wp Γ Q X (commitOuterIterSub hp r_end h0.scratch_buf h0.tmp_lits h0.values
      h0.cur_vars hidx (J_lp, ()) p) mL := by
  unfold commitOuterIterSub
  rcases hinv with ⟨hp_le, hbuf, hst, hmL⟩
  have hcfgL : h0.CfgEq hL := hst.frame.hdr.cfg
  have hcvL : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have hacL : hL.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hcfgL
  have hflL_len : vsL.flags.length = h0.max_vars.toNat :=
    hmvL ▸ hst.arr_lens .flags (by decide)
  have hguL_len : vsL.glue_used.length = 64 := hst.arr_lens .glue_used (by decide)
  have harL_len : vsL.arena.length = h0.arena_cap.toNat :=
    hacL ▸ hst.arr_lens .arena (by decide)
  have htmpL_len : vsL.tmp_lits.length = h0.max_vars.toNat :=
    hmvL ▸ hst.arr_lens .tmp_lits (by decide)
  have hvaL_len : vsL.values.length = 2 * h0.max_vars.toNat :=
    hmvL ▸ hst.arr_lens .values (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hp_lt : p.toNat < r_end.toNat := by assumption
        generalize hp_eq : p.toNat = pn at hbuf
        cases hbuf with
        | nil => omega
        | @cons _ sz hsz_le hsz_get hlits_lt hnd_lits hent_lits hbuf_next =>
          subst hp_eq
          have hp_scr : p.toNat < vs0.scratch_buf.length := by omega
          have hscr_L : vsL.scratch_buf = vs0.scratch_buf := hst.scr_eq
          have hsz_le_cv : sz ≤ h0.cur_vars.toNat := by
            simpa using commit_nodup_len_le hnd_lits (fun x hx => by
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨k, hk, rfl⟩ := hx
              have := hlits_lt k hk; exact Nat.div_lt_of_lt_mul (by omega))
          have hsz_eq : (vs0.scratch_buf[p.toNat]).toNat = sz := by
            rwa [List.getElem?_eq_getElem hp_scr, Option.getD_some] at hsz_get
          have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by wnf_omega
          have hp_next_n : (p + 1#64 + (vs0.scratch_buf[p.toNat]).setWidth 64).toNat =
              p.toNat + 1 + sz := by
            rw [BitVec.toNat_add, hp1_n, Common.bv32_setWidth64_toNat, hsz_eq]
            exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨R_flt, hmFlt0, hback_flt⟩ := commitMem_lens_flt hcfgL hscr_L hmL; clear hmL
          sym =>
            fsteps_nogrp
            ftactic =>
              fwhile_brk_state
                (projB := fun s : CommitBrkSt => (s.1, s.2.1, s.2.2.1, ()))
                (invB := CommitFltPost h0 vs0 vsL p.toNat sz R_flt)
                (projL := fun s : CommitFltSt => (s.2.1, s.1, ()))
                (μ := fun s => sz - s.1.toNat)
                (invL := CommitFltInv h0 vs0 vsL p.toNat sz R_flt)
              · rename_i mF hflt_post
                rcases s with ⟨sat, nsz, _kB, tmpF⟩
                rcases hflt_post with ⟨htmpF_len, hsatF, hmF⟩
                have hmF_c : CommitMem F hp hL { vsL with tmp_lits := tmpF } R mF :=
                  hback_flt tmpF mF hmF
                clear hmF hmFlt0 hback_flt R_flt
                exact commit_post_flt_wp hF hUnit hBin hAlloc hPush hMark hUpd hb0 hdm0 hhidx_lt
                  hsz_le_cv hlits_lt hnd_lits hent_lits
                  (by rw [hp_next_n]; omega) (by rw [hp_next_n]; omega)
                  (hp_next_n ▸ hbuf_next) hst htmpF_len hsatF hmF_c hLoop hRet
              · rename_i mK hB hFL hflt_inv
                rcases s with ⟨k, nsz, tmpK⟩
                rcases hflt_inv with ⟨hk_le, htmpK_len, hnsz_len, htmp_flt, horig_nsat, hmK⟩
                exact commit_flt_body_wp Γ sz (commitOrigLits vs0 p.toNat)
                  (commitFltLits vs0 vsL p.toNat)
                  (fun _ => rfl) (fun _ => rfl) hB hFL hb0 hsc0' hscr0_len hre0 hsz_le
                  hsz_eq hsz_le_cv hcvL hvaL_len hlits_lt hst hk_le htmpK_len hnsz_len
                  htmp_flt horig_nsat hmK
              · rename_i _ _ _ hFL
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hFL (0#32, 0#32, vsL.tmp_lits) mL
                      ⟨Nat.zero_le _, htmpL_len, by simp [commitFltLits, commitOrigLits],
                       fun _ hj => by simp at hj,
                       fun _ hl => by simp [commitOrigLits] at hl, hmFlt0⟩
    · ftactic =>
        exact hRet 1#64 hL vsL mL hst (Or.inl rfl) (fun h => by cases h) hmL

/-- Framed FrameCalc WP soundness proof for `kissat_bve_commit_resolvents`. -/
private theorem kissat_bve_commit_resolvents_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    (hMark : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUpd : Γ.Has "kissat_elim_heap_update" (elimHeapUpdateSpecWith F)) :
    ∀ a m Q X, bveCommitResolventsSpecWith F a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hsc_min, hsc0, hlen0, hw0, hnd0, hl0, hdm0, hle0, hre0,
     _hhi0, hbuf0, hm0, hQ⟩
  have hsc0' := hsc0; unfold dimacsBound at hsc0'
  have hscr0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hst0 : CommitStateOk F0 F_cur h0 vs0 h0 vs0 :=
    ⟨BveCommitFrame.refl hl0, hb0, hlen0, hw0, hnd0, fun _ h => h, rfl, rfl⟩
  have hRet : ∀ r hL vsL mL, CommitStateOk F0 F_cur h0 vs0 hL vsL →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem F hp hL vsL R mL → Q (r, ()) mL :=
    fun r hL vsL mL hst hr huns hm =>
      hQ r hL vsL mL hst.frame hst.bounds hst.arr_lens hst.witness hst.nodup hst.scr_eq
        hst.refs_mono hr huns hst.gu23 hm
  unfold Func.wp
  have hm0_hdr : (Eq (h0.At hp) ⋆ (ArrSet h0 bveCommitArrs vs0 ⋆ F hp h0 ⋆ R)) m := fperm% hm0
  fsplit_wp (commit_hdr_loads_wp hm0_hdr)
  clear hm0_hdr
  fjoin_same fun (hidx, ()) => hidx.toNat = bveHeapIdx h0
  · rename_i hidx hhidx
    have hhidx_lt : hidx.toNat < vs0.scratch_buf.length := by
      rw [hscr0_len, hhidx]; exact commit_bveHeapIdx_lt hsc_min
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
      (fun s => (s.1, ())) (fun s => r_end.toNat - s.1.toNat)
      (CommitOuterInv F F0 F_cur hp r_end h0 vs0 R) ?_ ?_
    · intro _ hLoop
      sym =>
        fsteps_nogrp
        ftactic => exact hLoop (r_off, h0, vs0) m ⟨hle0, hbuf0, hst0, hm0⟩
    · rintro J_lp ⟨p, hL, vsL⟩ mL hinv hLoop
      rw [Blocks.get_here]
      exact commit_outer_iter_wp hF hUnit hBin hAlloc hPush hMark hUpd
        hb0 hsc0' hscr0_len hdm0 hre0 hhidx_lt hinv hLoop hRet
  · have hm0_sc : (Eq (h0.At hp) ⋆ (ArrSet h0 bveCommitArrs vs0 ⋆ F hp h0 ⋆ R)) m := fperm% hm0
    clear hm0
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i hc; unfold bveHeapIdx
          rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hc
          rw [show (4133 : BitVec 32).toNat = 4133 from rfl]
          split <;> omega
      · ftactic =>
          rename_i hc; unfold bveHeapIdx
          rw [show (16384 : BitVec 64).toNat = 16384 from rfl] at hc
          rw [show (1059 : BitVec 32).toNat = 1059 from rfl]
          split <;> omega

/-- Canonical `Spec.Eliminate` WP soundness proof for `kissat_bve_commit_resolvents`. -/
public theorem kissat_bve_commit_resolvents_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" allocClauseSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hUpd : Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec) :
    ∀ a m Q X, bveCommitResolventsSpec a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hsc_min, hsc, hlen, hw, hnd, hl0, hdm, hle, hre, hhi, hbuf, hm, hQ⟩
  exact kissat_bve_commit_resolvents_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (assignUnitSpecWith_emp_of_spec hUnit)
    (addBinTopSpecWith_emp_of_spec hBin)
    (allocClauseSpecWith_emp_of_spec hAlloc) hPush
    (markAddedLiteralSpecWith_emp_of_spec hMark)
    (elimHeapUpdateSpecWith_emp_of_spec hUpd)
    (hp, r_off, r_end, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hsc_min, hsc, hlen, hw, hnd, hl0, hdm, hle, hre, hhi, hbuf,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr hb' hlen' hw' hnd' hscr' hmono hrdom huns hgu23' hm' =>
        hQ r h' vs' m' hfr hb' hlen' hw' hnd' hscr' hmono hrdom huns hgu23'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
