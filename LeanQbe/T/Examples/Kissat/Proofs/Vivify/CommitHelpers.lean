/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_commit
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Helpers and Sub-proofs for `kissat_vivify_commit` (`Proofs.Vivify.CommitHelpers`)

Provides:
1. `ArrSet` carve/merge helpers over `vivCommitArrs` and `VivCommitPostCond`.
2. Pure `BitVec`, `List.Perm`, entailment, and `Nodup` lemmas for `kissat_vivify_commit`.
3. `vivCommitArrs`-framed WP call wrappers for `kissat_backtrack`, `kissat_vivify_unreason`,
   `kissat_vivify_best_watch`, and `kissat_unwatch_large` pair.
4. Complete WP proofs for the `olen = 0` and `olen ≤ 2` branches of `kissat_vivify_commit`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `ArrSet` Carve / Merge & Postcondition Package -/

public abbrev vivCommitArenaRem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.arena])

public abbrev vivCommitArenaWs2Rem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.arena, .work_stk2])

public abbrev vivCommitFlagsWs2Rem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.flags, .work_stk2])

public theorem vivSimplifyArrs_sub_commit : vivSimplifyArrs ⊆ vivCommitArrs := by decide

public theorem vivUnreasonArrs_sub_commit : vivUnreasonArrs ⊆ vivCommitArrs := by decide

public theorem vivBestWatchArrs_sub_commit : vivBestWatchArrs ⊆ vivCommitArrs := by decide

public theorem viv_commit_carve_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h vivCommitArenaRem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h vivCommitArenaRem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena]
    (by decide) vivCommitArrs_nodup (by decide)]
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public theorem viv_commit_carve_arena_ws2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitArenaWs2Rem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .work_stk2]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_arena_ws2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitArenaWs2Rem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .work_stk2]
    (by decide) vivCommitArrs_nodup (by decide)]
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public theorem viv_commit_carve_flags_ws2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitFlagsWs2Rem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.flags, .work_stk2]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_flags_ws2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitFlagsWs2Rem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.flags, .work_stk2]
    (by decide) vivCommitArrs_nodup (by decide)]
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public abbrev VivCommitPostCond (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64])
    (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64) : Prop :=
  h0.CfgEq h' →
  DenseHdrBounds h' →
  ArrLensOk h' vivCommitArrs vs' →
  CoreWitnessInv F0 F_cur h' vs' →
  ArenaVarsNodup h'.arena_len.toNat vs'.arena →
  h'.dense_mode = 0#64 →
  h'.cur_vars = h0.cur_vars →
  h'.arena_len = h0.arena_len →
  h'.probing = h0.probing →
  h'.fuel = h0.fuel →
  h'.tmp_len = h0.tmp_len →
  h'.min_clr_len = h0.min_clr_len →
  h'.extend_len = h0.extend_len →
  (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
  arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat →
  (∀ a, a ∉ vivCommitArrs → vs' a = vs0 a) →
  (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
  (r = 20#64 → F0.Unsat) →
  (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
  Q (r, PUnit.unit) m'

/-! ## 2. Pure BitVec, Permutation & Entailment Helpers -/

public theorem viv_commit_word_off (x : BitVec 32) (k : Nat)
    (hx : x.toNat + k < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + BitVec.ofNat 64 k) * 4#64).toNat / 4 = x.toNat + k := by
  unfold dimacsBound at hx
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hxlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat + k < 2 ^ 64)]
  have h4 : (4 % 2 ^ 64 : Nat) = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (by omega : (x.toNat + k) * 4 < 2 ^ 64)]
  omega

public theorem viv_commit_word_off2 (x y : BitVec 32) (k : Nat)
    (hxy : x.toNat + k + y.toNat < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + BitVec.ofNat 64 k + BitVec.setWidth 64 y) * 4#64).toNat / 4 =
      x.toNat + k + y.toNat := by
  unfold dimacsBound at hxy
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hxlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have hylt : y.toNat < 2 ^ 64 := Nat.lt_trans y.isLt (by decide)
  rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hylt]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat + k < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat + k + y.toNat < 2 ^ 64)]
  have h4 : (4 % 2 ^ 64 : Nat) = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (by omega : (x.toNat + k + y.toNat) * 4 < 2 ^ 64)]
  omega

public theorem viv_commit_succ_toNat (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add]
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt hx]

public theorem viv_commit_sub2_toNat (x : BitVec 32) (hx : 3 ≤ x.toNat) :
    (BitVec.setWidth 64 (x - 2#32)).toNat = x.toNat - 2 := by
  have hx_lt := x.isLt
  have hsub : (x - 2#32).toNat = x.toNat - 2 := by
    rw [BitVec.toNat_sub]
    have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
    rw [h2]
    have hmod : (2 ^ 32 - 2 + x.toNat) = 2 ^ 32 + (x.toNat - 2) := by omega
    rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega)]

public theorem viv_commit_perm_props {F_cur : List (List Nat)} {cv mv n : Nat}
    {ws ws' : List (BitVec 32)}
    (hperm : (ws'.take n).Perm (ws.take n))
    (hlen : ws'.length = 2 * mv) (hn : n ≤ mv)
    (hlits : ∀ i < n, (ws[i]?.getD 0#32).toNat < 2 * cv)
    (hnd : ((ws.take n).map fun x => x.toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((ws.take n).map BitVec.toNat))) :
    (∀ i < n, (ws'[i]?.getD 0#32).toNat < 2 * cv) ∧
      ((ws'.take n).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((ws'.take n).map BitVec.toNat)) := by
  have htake_len : (ws'.take n).length = n := by rw [List.length_take]; omega
  have htake_len0 : (ws.take n).length = n := by
    rw [← hperm.length_eq]; exact htake_len
  have hlits' : ∀ i < n, (ws'[i]?.getD 0#32).toNat < 2 * cv := by
    intro i hi
    have hmem : ws'[i]'(by omega) ∈ ws'.take n := by
      have hi_t : i < (ws'.take n).length := by omega
      have hget : (ws'.take n)[i]'hi_t = ws'[i]'(by omega) := List.getElem_take
      rw [← hget]; exact List.getElem_mem hi_t
    have hmem0 : ws'[i]'(by omega) ∈ ws.take n := hperm.mem_iff.mp hmem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem0
    have hj_n : j < n := by omega
    have hget0 : (ws.take n)[j]'hj = ws[j]'(by
      have := Nat.lt_of_lt_of_le hj (List.length_take_le' _ _); exact this) := List.getElem_take
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hj_eq, hget0]
    have hlj := hlits j hj_n
    rwa [List.getElem?_eq_getElem (by
      have := Nat.lt_of_lt_of_le hj (List.length_take_le' _ _); exact this),
      Option.getD_some] at hlj
  have hnd' : ((ws'.take n).map fun x => x.toNat / 2).Nodup :=
    (hperm.map (fun x => x.toNat / 2)).nodup_iff.mpr hnd
  have hent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((ws'.take n).map BitVec.toNat)) := by
    rw [Std.Sat.CNF.entails_clause_def] at hent ⊢
    intro τ hτ
    have hperm_nat : ((ws'.take n).map BitVec.toNat).Perm ((ws.take n).map BitVec.toNat) :=
      hperm.map BitVec.toNat
    exact (sat_cnfClause_congr (fun x => hperm_nat.mem_iff)).mpr (hent τ hτ)
  exact ⟨hlits', hnd', hent'⟩

/-! ## 3. Callee Wrappers Over `vivCommitArrs` -/

public theorem viv_commit_backtrack_call_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp target_lvl : BitVec 64} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (htgt : target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' →
      DenseHdrBounds h' →
      ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' →
      h'.cur_level.toNat ≤ target_lvl.toNat →
      h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len →
      h'.probing = h.probing →
      h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len →
      h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent →
      vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.var target_lvl, PUnit.unit) K) m := by
  have hbt' := backtrackArrSetSpec_of_spec vivCommitArrs_nodup vivUnreasonArrs_sub_commit hBt
  refine wp_call_of_spec _ _ (hbt' (hp, target_lvl, PUnit.unit) m _ X ?_)
  have hmv31 : h.max_vars.toNat < 2 ^ 31 := by
    have := hb.max_vars_lt; unfold dimacsBound at *; omega
  let ofLen {α : Type} {xs : List α} (hx : xs.length = h.max_vars.toNat) :
      h.cur_vars.toNat ≤ xs.length :=
    Nat.le_trans hb.cur_vars_le (Nat.le_of_eq hx.symm)
  have hbt_ok : Backtrack.BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags
      vs.level vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score
      target_lvl :=
    { cur_vars_le := hb.cur_vars_le
      max_vars_lt := hmv31
      trail_end_le := hb.trail_end_le
      target_lvl_lt := htgt
      vals_len := by
        have hv : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
        have := hb.cur_vars_le; omega
      ptgt_len := ofLen (hlen .phases_target (by decide))
      pbst_len := ofLen (hlen .phases_best (by decide))
      fl_len := ofLen (hlen .flags (by decide))
      lvl_len := ofLen (hlen .level (by decide))
      rsns_len := ofLen (hlen .reason (by decide))
      trl_len := ofLen (hlen .trail (by decide))
      tpos_len := ofLen (hlen .trail_pos (by decide))
      qs_len := ofLen (hlen .q_stamp (by decide))
      ftrl_len := by
        have hf : vs.frame_trail.length = h.max_vars.toNat + 1 := hlen .frame_trail (by decide)
        omega
      hp_len := ofLen (hlen .heap (by decide))
      ps_len := ofLen (hlen .pos (by decide))
      sc_len := ofLen (hlen .score (by decide)) }
  refine ⟨h, vs, R, hbt_ok, hm, ?_⟩
  dsimp only
  split
  · rename_i hle
    exact hK h vs m rfl hb hlen hcw hle rfl rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl
      (fun _ _ => rfl) hm
  · rename_i hnle
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
      m' hpost hm'
    have ⟨hptgt, hpbst, hvals, hlvl, hrsns, htrl, htpos, hhp, hps, hte_le, hprop_le, _⟩ :=
      hpost
    let h' := Backtrack.backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' target_lvl
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst', level := lvl',
        reason := rsns', trail := trl', trail_pos := tpos', heap := hp', pos := ps' }
    have hcfg : h.CfgEq h' := by rfl
    have hb' : DenseHdrBounds h' :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := by have := hb.trail_end_le; exact Nat.le_trans hte_le this
        propagated_le := hprop_le }
    have hlen' : ArrLensOk h' vivCommitArrs vs' := by
      have hl_eq : ∀ a ∈ vivCommitArrs, (vs'.get a).length = (vs.get a).length := by
        intro a _
        cases a <;> simp only [ArrVals.get, vs']
        all_goals
          first
          | rfl
          | exact hvals
          | exact hptgt
          | exact hpbst
          | exact hlvl
          | exact hrsns
          | exact htrl
          | exact htpos
          | exact hhp
          | exact hps
      exact viv_arrLensOk_set_meta (viv_arrLensOk_with_tag hlen hl_eq) hcfg
    have hcw' : CoreWitnessInv F0 F_cur h' vs' := by
      have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
      have htrl_le : h.trail_end.toNat ≤ vs.trail.length := by
        have := hb.trail_end_le; have := hb.cur_vars_le; omega
      have hlt_cl : target_lvl.toNat < h.cur_level.toNat := by omega
      exact coreWitnessInv_of_backtrack hcw htrl_le hlt_cl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl hpost
    have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
      viv_denseWatchLargeOk_of_arenaKeep hdw0 (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (fun ho => by cases h; exact ho) rfl rfl rfl
        (fun _ _ => ⟨rfl, rfl, rfl⟩)
    exact hK h' vs' m' hcfg hb' hlen' hcw' (Nat.le_refl _) rfl rfl rfl rfl rfl
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      hdw' rfl rfl rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'

public theorem viv_commit_backtrack_zero_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {op : CmpOp} (hop : op = CmpOp.ne ∨ op = CmpOp.ugt)
    {τs : List Ty} {J : Cont []}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hJ : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' →
      DenseHdrBounds h' →
      ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' →
      h'.cur_level = 0#64 →
      h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len →
      h'.probing = h.probing →
      h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len →
      h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent →
      vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      J PUnit.unit m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool (by decide),
           args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
           (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump J PUnit.unit)
         (Expr.jump J PUnit.unit)) m := by
  have htgt0 : (0#64 : BitVec 64).toNat < h.cur_level.toNat →
      (0#64 : BitVec 64).toNat < h.max_vars.toNat := by
    intro hpos
    have hcpos : 0 < h.cur_level.toNat := hpos
    have hte := hcw.cur_level_le
    have hle := hb.trail_end_le
    have hcv := hb.cur_vars_le
    change 0 < h.max_vars.toNat; omega
  rcases hop with rfl | rfl
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine viv_commit_backtrack_call_wp hBt (target_lvl := 0#64) hb hlen hcw htgt0 hm ?_
          intro h' vs' m' hcfg hb' hlen' hcw' hcl_le hdm hcv hal hpr hfl htl hmcl hext hoom
            hdw hinc har hws2 hun hm'
          have hcl0 : h'.cur_level = 0#64 :=
            BitVec.eq_of_toNat_eq (Nat.le_zero.mp hcl_le)
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ h' vs' m' hcfg hb' hlen' hcw' hcl0 hdm hcv hal hpr hfl htl hmcl hext hoom
                hdw hinc har hws2 hun hm'
      · ftactic =>
          have hne : h.cur_level = 0#64 := by assumption
          exact hJ h vs m rfl hb hlen hcw hne rfl rfl rfl rfl rfl rfl rfl rfl rfl id
            rfl rfl rfl (fun _ _ => rfl) hm
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine viv_commit_backtrack_call_wp hBt (target_lvl := 0#64) hb hlen hcw htgt0 hm ?_
          intro h' vs' m' hcfg hb' hlen' hcw' hcl_le hdm hcv hal hpr hfl htl hmcl hext hoom
            hdw hinc har hws2 hun hm'
          have hcl0 : h'.cur_level = 0#64 :=
            BitVec.eq_of_toNat_eq (Nat.le_zero.mp hcl_le)
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ h' vs' m' hcfg hb' hlen' hcw' hcl0 hdm hcv hal hpr hfl htl hmcl hext hoom
                hdw hinc har hws2 hun hm'
      · ftactic =>
          have hc0 : h.cur_level = 0#64 := by
            have hc : ¬((0#64 : BitVec 64) < h.cur_level) := by assumption
            rw [BitVec.lt_def] at hc
            have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
            exact BitVec.eq_of_toNat_eq (by omega)
          exact hJ h vs m rfl hb hlen hcw hc0 rfl rfl rfl rfl rfl rfl rfl rfl rfl id
            rfl rfl rfl (fun _ _ => rfl) hm

public theorem viv_commit_opt_backtrack_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {implied olen : BitVec 32} {τs : List Ty} {J : Cont []}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (holen3 : 3 ≤ olen.toNat) (holen_max : olen.toNat ≤ h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hJ : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' →
      DenseHdrBounds h' →
      ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' →
      h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len →
      h'.probing = h.probing →
      h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len →
      h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent →
      vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      J PUnit.unit m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
          args := (Arg.var implied, Arg.imm 4294967295, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.sub i32,
              args := (Arg.var olen, Arg.imm 2, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i32], code := OpCode.zext 32 64,
               args := (Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.jump J PUnit.unit) Blocks.nil) fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p_1 =>
          Expr.load i64 (Arg.var p_1.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
              args := (Arg.var ld, Arg.var p.fst, PUnit.unit) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
              (Arg.var hp, Arg.var p.fst, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
            (Expr.jump Js.fst PUnit.unit))
         (Expr.jump J PUnit.unit)) m := by
  have htgt : (BitVec.setWidth 64 (olen - 2#32)).toNat < h.cur_level.toNat →
      (BitVec.setWidth 64 (olen - 2#32)).toNat < h.max_vars.toNat := by
    intro _
    rw [viv_commit_sub2_toNat olen holen3]
    omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun m' =>
          ∃ (h' : FullHdr) (vs' : ArrVals),
            h.CfgEq h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivCommitArrs vs' ∧
            CoreWitnessInv F0 F_cur h' vs' ∧ h'.dense_mode = h.dense_mode ∧
            h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
            h'.probing = h.probing ∧ h'.fuel = h.fuel ∧
            h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧
            h'.extend_len = h.extend_len ∧ h'.oom = h.oom ∧
            (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') ∧
            h'.inconsistent = h.inconsistent ∧ vs'.arena = vs.arena ∧
            vs'.work_stk2 = vs.work_stk2 ∧
            (∀ a, a ∉ vivCommitArrs → vs' a = vs a) ∧
            (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m') ?_ ?_
        · intro J1 m' ⟨h', vs', hcfg, hb', hlen', hcw', hdm, hcv, hal, hpr, hfl,
            htl, hmcl, hext, hoom, hdw, hinc, har, hws2, hun, hm'⟩
          rw [Blocks.get_here]
          exact hJ h' vs' m' hcfg hb' hlen' hcw' hdm hcv hal hpr hfl
            htl hmcl hext hoom hdw hinc har hws2 hun hm'
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine viv_commit_backtrack_call_wp hBt hb hlen hcw htgt hm ?_
                intro h' vs' m' hcfg hb' hlen' hcw' _ hdm hcv hal hpr hfl
                  htl hmcl hext hoom hdw hinc har hws2 hun hm'
                exact hJs m' ⟨h', vs', hcfg, hb', hlen', hcw', hdm, hcv, hal, hpr, hfl,
                  htl, hmcl, hext, hoom, hdw, hinc, har, hws2, hun, hm'⟩
            · ftactic =>
                exact ⟨h, vs, rfl, hb, hlen, hcw, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, id, rfl, rfl, rfl, fun _ _ => rfl, hm⟩
    · ftactic =>
        exact hJ h vs m rfl hb hlen hcw rfl rfl rfl rfl rfl rfl rfl rfl rfl id
          rfl rfl rfl (fun _ _ => rfl) hm

public theorem viv_commit_unreason_call_wp {Γ : Env}
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    {hp : BitVec 64} {cref : BitVec 32} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' →
      DenseHdrBounds h' →
      ArrLensOk h' vivCommitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' →
      NonActiveReason h' vs' cref.toNat →
      h'.cur_level.toNat ≤ h.cur_level.toNat →
      h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len →
      h'.probing = h.probing →
      h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len →
      h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      h'.inconsistent = h.inconsistent →
      vs'.arena = vs.arena →
      vs'.work_stk2 = vs.work_stk2 →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_unreason"
      (Arg.var hp, Arg.var cref, PUnit.unit) K) m := by
  have hur := vivUnreasonArrSetSpec_of_spec vivCommitArrs_nodup vivUnreasonArrs_sub_commit hUnreason
  refine wp_call_of_spec _ _ (hur (hp, cref, PUnit.unit) m _ X ?_)
  have hlen_u := viv_arrLensOk_subset vivUnreasonArrs_sub_commit hlen
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htrl_le : h.trail_end.toNat ≤ vs.trail.length := by
    have := hb.trail_end_le; have := hb.cur_vars_le; omega
  have hbt := coreWitnessInv_toBacktrackTrailInv hcw htrl_le
  have hl0r := coreWitnessInv_toLevel0RsnNone hcw
  have hmv2 : h.max_vars.toNat < 2 * dimacsBound := by
    have := hb.max_vars_lt; omega
  refine ⟨h, vs, R, hmv2, hb.cur_vars_le, hb.trail_end_le, hcw.cur_level_le,
    hlen_u, hbt, hl0r, hm, ?_⟩
  intro h' vs' m' hmp hlen'_u hna hcl_le _ hft_eq hun_u hdisj hm'
  have har_eq : vs'.arena = vs.arena := hun_u .arena (by decide)
  have hwv_eq : vs'.watch_vec = vs.watch_vec := hun_u .watch_vec (by decide)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hun_u .watch_stk (by decide)
  have hws2_eq : vs'.work_stk2 = vs.work_stk2 := hun_u .work_stk2 (by decide)
  have hun_c : ∀ a, a ∉ vivCommitArrs → vs' a = vs a :=
    viv_unowned_mono vivUnreasonArrs_sub_commit hun_u
  rcases hdisj with ⟨hh_eq, hvs_eq⟩ | ⟨hcl0, hcl_pos, hbp, hhdr⟩
  · subst hh_eq hvs_eq
    exact hK h' vs' m' hmp.cfg hb hlen hcw hna hcl_le hmp.dense_mode hmp.cur_vars
      hmp.arena_len hmp.probing hmp.fuel hmp.tmp_len hmp.min_clr_len hmp.extend_len hmp.oom
      id hmp.inconsistent har_eq hws2_eq hun_c hm'
  · have ⟨_, _, _, _, _, _, _, _, _, hte_le, hprop_le, _⟩ := hbp
    have hb' : DenseHdrBounds h' :=
      { max_vars_lt := by
          have := hb.max_vars_lt; rw [hhdr]; exact this
        arena_cap_lt := by
          have := hb.arena_cap_lt; rw [hhdr]; exact this
        wcap_lt := by
          have := hb.wcap_lt; rw [hhdr]; exact this
        cur_vars_le := by rw [hmp.cur_vars]; have := hb.cur_vars_le; rw [hhdr]; exact this
        arena_len_le := by rw [hmp.arena_len]; have := hb.arena_len_le; rw [hhdr]; exact this
        wlen_le := by rw [hmp.wlen]; have := hb.wlen_le; rw [hhdr]; exact this
        trail_end_le := by
          rw [hmp.cur_vars]; have := hb.trail_end_le; exact Nat.le_trans hte_le this
        propagated_le := hprop_le }
    have hlen' : ArrLensOk h' vivCommitArrs vs' :=
      viv_arrLensOk_merge hmp.cfg hlen hlen'_u hun_u
    have hcw' : CoreWitnessInv F0 F_cur h' vs' := by
      have hbp' : Backtrack.BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level
          vs.reason vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64 h'.heap_len
          h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated vs'.values
          vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap
          vs'.pos := hbp
      have hlt0 : (0#64 : BitVec 64).toNat < h.cur_level.toNat := hcl_pos
      exact coreWitnessInv_of_backtrack hcw htrl_le hlt0 hmp.cur_vars hmp.arena_len
        hmp.wlen hmp.dense_mode hmp.inconsistent hcl0 har_eq hwv_eq hws_eq hft_eq hbp'
    have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
      viv_denseWatchLargeOk_of_arenaKeep hdw0 hmp.dense_mode hmp.cur_vars hmp.arena_len
        (fun ho => by rw [hmp.oom] at ho; exact ho) hwv_eq hws_eq
        (by rw [har_eq, hmp.arena_len])
        (fun _ _ => by rw [har_eq]; exact ⟨rfl, rfl, rfl⟩)
    exact hK h' vs' m' hmp.cfg hb' hlen' hcw' hna hcl_le hmp.dense_mode hmp.cur_vars
      hmp.arena_len hmp.probing hmp.fuel hmp.tmp_len hmp.min_clr_len hmp.extend_len hmp.oom
      hdw' hmp.inconsistent har_eq hws2_eq hun_c hm'

public theorem viv_commit_best_watch_call_wp {Γ : Env}
    (hBestWatch : Γ.Has "kissat_vivify_best_watch" vivBestWatchSpec)
    {hp : BitVec 64} {olen : BitVec 32} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (holen_max : olen.toNat ≤ h.max_vars.toNat)
    (hlits : ∀ i < olen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) →
      ArrLensOk h vivCommitArrs { vs with work_stk2 := ws2' } →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with work_stk2 := ws2' } ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_best_watch"
      (Arg.var hp, Arg.var olen, PUnit.unit) K) m := by
  have hm_c := viv_carve vivBestWatchArrs_sub_commit vivCommitArrs_nodup vivBestWatchArrs_nodup hm
  refine wp_call_of_spec _ _ (hBestWatch (hp, olen, PUnit.unit) m _ X ?_)
  have hlen_bw := viv_arrLensOk_subset vivBestWatchArrs_sub_commit hlen
  refine ⟨h, vs, _, by have := hb.max_vars_lt; omega, hb.cur_vars_le, holen_max, hlen_bw, hlits,
    hm_c, ?_⟩
  intro ws2' m' hlen_ws hperm hm'
  have hm_m := viv_merge vivBestWatchArrs_sub_commit vivCommitArrs_nodup vivBestWatchArrs_nodup rfl
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  have hlen' : ArrLensOk h vivCommitArrs { vs with work_stk2 := ws2' } := by
    refine viv_arrLensOk_with_tag hlen fun a _ => ?_
    cases a <;> simp only [ArrVals.get]
    all_goals first | rfl | (
      have := hlen .work_stk2 (by decide)
      simp only [ArrVals.get, expectedArrLen] at this
      exact hlen_ws.trans this.symm)
  exact hK ws2' m' hlen_ws hperm hlen' hm_m

public theorem viv_commit_unwatch_two_wp {Γ : Env}
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    {hp ar_ptr : BitVec 64} {cref : BitVec 32} {τs : List Ty}
    {K : Expr Val Cont τs}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hdm : h.dense_mode = 0#64) (hoom : h.oom = 0#64)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hgarb : arenaClauseGarb vs.arena cref.toNat = false)
    (har_ptr : h.arena = ar_ptr)
    (hcref3_lt : cref.toNat + 3 < vs.arena.length)
    (hcref4_lt : cref.toNat + 4 < vs.arena.length)
    (hcref_bd : cref.toNat + 4 < 2 * dimacsBound)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ wus' wv' ws' m',
      h.CfgEq (h.set_wusable wus') →
      DenseHdrBounds (h.set_wusable wus') →
      ArrLensOk (h.set_wusable wus') vivCommitArrs
        { vs with watch_vec := wv', watch_stk := ws' } →
      ModeWatchesInv F_cur (h.set_wusable wus').cur_vars.toNat
        (h.set_wusable wus').arena_len.toNat (h.set_wusable wus').wlen.toNat
        (h.set_wusable wus').dense_mode vs.arena wv' ws' →
      (DenseWatchLargeOk h vs →
        DenseWatchLargeOk (h.set_wusable wus') { vs with watch_vec := wv', watch_stk := ws' } ∧
        ∀ l < 2 * (h.set_wusable wus').cur_vars.toNat,
          ∀ pr ∈ arenaWatchLargePairs ws' (watchOff wv' l) (watchSize wv' l), pr.2 ≠ cref) →
      (Eq ((h.set_wusable wus').At hp) ⋆
        ArrSet (h.set_wusable wus') vivCommitArrs
          { vs with watch_vec := wv', watch_stk := ws' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X
      (Expr.let_
         { sig := [i32], code := OpCode.zext 32 64,
           args := (Arg.var cref, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64,
           args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) fun _ =>
       Expr.let_
         { sig := [i32], code := OpCode.zext 32 64,
           args := (Arg.var cref, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64,
           args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) fun _ => K) m := by
  rw [← har_ptr]
  have hwf0 := ha.refs_wf cref.toNat href
  have hbd_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by
    have := hb.arena_len_le
    have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    exact Nat.le_trans hwf0.2.2.1 (Nat.le_trans hwf0.2.2.2.1 (by omega))
  have hl0_lt : (vs.arena[cref.toNat + 3]'hcref3_lt).toNat < 2 * h.cur_vars.toNat := by
    refine ha.lits_lt cref.toNat href hgarb _
      ((arenaClauseLits_mem_iff hbd_ar).mpr ⟨0, by omega, ?_⟩)
    rw [List.getElem?_eq_getElem hcref3_lt]; rfl
  have hl1_lt : (vs.arena[cref.toNat + 4]'hcref4_lt).toNat < 2 * h.cur_vars.toNat := by
    refine ha.lits_lt cref.toNat href hgarb _
      ((arenaClauseLits_mem_iff hbd_ar).mpr ⟨1, by omega, ?_⟩)
    rw [List.getElem?_eq_getElem hcref4_lt]; rfl
  have hal30 : h.arena_len.toNat < 2 ^ 30 := by
    have := hb.arena_len_le; have := hb.arena_cap_lt; unfold dimacsBound at *; omega
  have hcr30 : (cref &&& 0xC0000000#32) = 0#32 :=
    viv_bv32_bit30_31_zero_of_lt (by unfold dimacsBound at hcref_bd; omega)
  have hwat0 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    simpa [ModeWatchesInv, hdm] using hmw
  have hm_a := viv_commit_carve_arena hm
  clear hm
  have hidx3 : ((BitVec.setWidth 64 cref + 3#64) * 4#64).toNat / 4 = cref.toNat + 3 :=
    viv_commit_word_off cref 3 (by omega)
  have hidx4 : ((BitVec.setWidth 64 cref + 4#64) * 4#64).toNat / 4 = cref.toNat + 4 :=
    viv_commit_word_off cref 4 hcref_bd
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_m1 := viv_commit_merge_arena hm_a
      clear hm_a
      refine viv_unwatch_one_wp hUnw vivCommitArrs_nodup (by decide) hb hlen hmw hm_m1 ?_
      intro wus1 wv1 ws1 m1 _ hb1 hlen1 hmw1 hsub1_fn habs1_fn hm1
      have hm1_a := viv_commit_carve_arena hm1
      clear hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          have hm_m2 := viv_commit_merge_arena hm1_a
          clear hm1_a
          refine viv_unwatch_one_wp hUnw vivCommitArrs_nodup (by decide)
            hb1 hlen1 hmw1 hm_m2 ?_
          intro wus2 wv2 ws2 m2 _ hb2 hlen2 hmw2 hsub2_fn habs2_fn hm2
          let h2 := h.set_wusable wus2
          have h2_eq : ((h.set_wusable wus1).set_wusable wus2) = h2 := by cases h; rfl
          rw [h2_eq] at hb2 hlen2 hmw2 hm2
          have hdw_abs : DenseWatchLargeOk h vs →
              DenseWatchLargeOk h2 { vs with watch_vec := wv2, watch_stk := ws2 } ∧
              ∀ l < 2 * h2.cur_vars.toNat,
                ∀ pr ∈ arenaWatchLargePairs ws2 (watchOff wv2 l) (watchSize wv2 l),
                  pr.2 ≠ cref := by
            intro hdw0
            have hsub1 := hsub1_fn hdm F_cur h.arena_len.toNat vs.arena hal30 hwat0
            have habs1 := habs1_fn hl0_lt hcr30 hdm F_cur h.arena_len.toNat vs.arena hal30 hwat0
              (hdw0 hdm _ hl0_lt).1
            have hwat1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
                vs.arena wv1 ws1 := by
              change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
                h.dense_mode vs.arena wv1 ws1 at hmw1
              simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw1; exact hmw1
            have hsub2 := hsub2_fn hdm F_cur h.arena_len.toNat vs.arena hal30 hwat1
            have habs2 := habs2_fn hl1_lt hcr30 hdm F_cur h.arena_len.toNat vs.arena hal30 hwat1
              ((hsub1 _ hl1_lt).map _ |>.nodup (hdw0 hdm _ hl1_lt).1)
            exact viv_denseWatchLargeOk_unwatch_two (h2 := h2)
              (vs2 := { vs with watch_vec := wv2, watch_stk := ws2 })
              hdw0 hdm hoom hgarb hl0_lt hl1_lt
              (by rw [List.getElem?_eq_getElem hcref3_lt, Option.getD_some])
              (by rw [List.getElem?_eq_getElem hcref4_lt, Option.getD_some])
              hsub1 habs1 hsub2 habs2 rfl rfl rfl hdm
          exact hK wus2 wv2 ws2 m2 rfl hb2 hlen2 hmw2 hdw_abs hm2

/-! ## 4. Small Branches (`olen = 0`, `olen ≤ 2`) -/

public theorem viv_commit_nsz0_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb1 : DenseHdrBounds h1) (hlen1 : ArrLensOk h1 vivCommitArrs vs0)
    (hcw1 : CoreWitnessInv F0 F_cur h1 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg01 : h0.CfgEq h1) (hdm1 : h1.dense_mode = 0#64)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (hpr1 : h1.probing = h0.probing) (hfl1 : h1.fuel = h0.fuel)
    (htl1 : h1.tmp_len = h0.tmp_len) (hmcl1 : h1.min_clr_len = h0.min_clr_len)
    (hext1 : h1.extend_len = h0.extend_len)
    (hdw1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h1 vs0)
    (hunsat : (cnfOfClauses F_cur).Unsat ∧ F0.Unsat)
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R) m1) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 1024, PUnit.unit) } fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, PUnit.unit)))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
            args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
            (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
          (Expr.jump Js.fst PUnit.unit)) m1 := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun m2 =>
        ∃ (h2 : FullHdr) (vs2 : ArrVals),
          h1.CfgEq h2 ∧ DenseHdrBounds h2 ∧ ArrLensOk h2 vivCommitArrs vs2 ∧
          CoreWitnessInv F0 F_cur h2 vs2 ∧ h2.cur_level = 0#64 ∧
          h2.dense_mode = h1.dense_mode ∧ h2.cur_vars = h1.cur_vars ∧
          h2.arena_len = h1.arena_len ∧ h2.probing = h1.probing ∧ h2.fuel = h1.fuel ∧
          h2.tmp_len = h1.tmp_len ∧ h2.min_clr_len = h1.min_clr_len ∧
          h2.extend_len = h1.extend_len ∧
          (DenseWatchLargeOk h1 vs0 → DenseWatchLargeOk h2 vs2) ∧
          vs2.arena = vs0.arena ∧
          (∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a) ∧
          (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R) m2) ?_ ?_
      · intro J1 m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, _, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hdw2, har2, hun2, hm2⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m' hm'
            let h3 := h2.set_inconsistent 1#64
            have hcfg3 : h0.CfgEq h3 := (hcfg12.trans hcfg01)
            have hb3 : DenseHdrBounds h3 :=
              viv_denseHdrBounds_of_same hb2 rfl rfl rfl rfl rfl rfl rfl rfl
            have hlen3 : ArrLensOk h3 vivCommitArrs vs2 :=
              viv_arrLensOk_set_meta hlen2 (by rfl)
            have hcw3 : CoreWitnessInv F0 F_cur h3 vs2 :=
              Forward.coreWitnessInv_congr hcw2 rfl rfl rfl rfl rfl rfl
                (fun _ => hunsat.1) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs2.arena := by
              change ArenaVarsNodup h2.arena_len.toNat vs2.arena
              rw [har2, hal2, hal1]; exact hnd0
            have hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs2 := fun hdw0 =>
              viv_denseWatchLargeOk_of_arenaKeep (hdw2 (hdw1 hdw0)) rfl rfl rfl (fun ho => ho)
                rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
            rw [ArrSet.congr_hdr (h := h2) (h' := h3) rfl] at hm'
            exact hQ 20#64 h3 vs2 m' hcfg3 hb3 hlen3 hcw3 hnd3 (hdm2.trans hdm1)
              (hcv2.trans hcv1) (hal2.trans hal1) (hpr2.trans hpr1) (hfl2.trans hfl1)
              (htl2.trans htl1) (hmcl2.trans hmcl1) (hext2.trans hext1) hdw3
              (by change arenaClauseRefs vs2.arena h2.arena_len.toNat = _
                  rw [har2, hal2, hal1])
              hun2 (Or.inr (Or.inr rfl)) (fun _ => hunsat.2)
              (by simpa only [sep_assoc] using hm')
      · intro Js hJs
        refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb1 hlen1 hcw1 hm1 ?_
        intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hcl2 hdm2 hcv2 hal2 hpr2 hfl2 htl2 hmcl2 hext2 _
          hdw2 _ har2 _ hun2 hm2
        exact hJs m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hcl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hdw2, har2, hun2, hm2⟩

public theorem viv_commit_nsz12_body_wp {Γ : Env}
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    {hp : BitVec 64} {olen : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 : FullHdr} {vs0 vs4 : ArrVals}
    {R : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb5 : DenseHdrBounds h5) (hlen5 : ArrLensOk h5 vivCommitArrs vs4)
    (hcw5 : CoreWitnessInv F0 F_cur h5 vs4) (hnd5 : ArenaVarsNodup h5.arena_len.toNat vs4.arena)
    (hcfg05 : h0.CfgEq h5) (hl5 : h5.cur_level = 0#64) (hdm5 : h5.dense_mode = 0#64)
    (hcv5 : h5.cur_vars = h0.cur_vars) (hal5 : h5.arena_len = h0.arena_len)
    (hpr5 : h5.probing = h0.probing) (hfl5 : h5.fuel = h0.fuel)
    (htl5 : h5.tmp_len = h0.tmp_len) (hmcl5 : h5.min_clr_len = h0.min_clr_len)
    (hext5 : h5.extend_len = h0.extend_len)
    (hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs4)
    (hrefs5 : arenaClauseRefs vs4.arena h5.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun5 : ∀ a, a ∉ vivCommitArrs → vs4 a = vs0 a)
    (hws4 : vs4.work_stk2 = vs0.work_stk2)
    (holen_pos : 0 < olen.toNat) (holen_le2 : olen.toNat ≤ 2)
    (hlits_lt : ∀ i < olen.toNat, (vs0.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs0.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm5 : (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs4 ⋆ R) m5) :
    wp Γ Q X
      (Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
           args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, PUnit.unit)) Blocks.nil)
           fun Js =>
          Expr.let_
            { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h5.work_stk2, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
            (Arg.var hp, Arg.var ld, PUnit.unit) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))
            (Expr.jump Js.fst (Arg.imm 20, PUnit.unit)))
         (Expr.let_
            { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h5.work_stk2, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h5.work_stk2, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld_1 =>
          Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_impl"
            (Arg.var hp, Arg.var ld, Arg.var ld_1, PUnit.unit) fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 20, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                args := (Arg.var p.fst, Arg.imm 2, PUnit.unit) } fun p_2 =>
             Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
               (Expr.ret (Arg.imm 1, PUnit.unit))))) m5 := by
  have hws4_len : vs4.work_stk2.length = 2 * h5.max_vars.toNat :=
    hlen5 .work_stk2 (by decide)
  have hws4_0lt : 0 < vs4.work_stk2.length := by
    have := hb5.cur_vars_le
    have hcv5_nat : h5.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hcv5
    have := hlits_lt 0 holen_pos
    omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc1 : olen = 1#32 := by assumption
        have hc1_nat : olen.toNat = 1 := by rw [hc1]; rfl
        refine wp_join_group (ts := [i64]) (fun (r, ()) m_end =>
          ∃ (h_end : FullHdr) (vs_end : ArrVals),
            h5.CfgEq h_end ∧ DenseHdrBounds h_end ∧ ArrLensOk h_end vivCommitArrs vs_end ∧
            CoreWitnessInv F0 F_cur h_end vs_end ∧
            h_end.cur_vars = h5.cur_vars ∧ h_end.arena_len = h5.arena_len ∧
            h_end.probing = h5.probing ∧ h_end.fuel = h5.fuel ∧
            h_end.tmp_len = h5.tmp_len ∧ h_end.min_clr_len = h5.min_clr_len ∧
            h_end.extend_len = h5.extend_len ∧
            (DenseWatchLargeOk h5 vs4 → DenseWatchLargeOk h_end vs_end) ∧
            h_end.dense_mode = 0#64 ∧
            vs_end.arena = vs4.arena ∧
            arenaClauseRefs vs_end.arena h_end.arena_len.toNat =
              arenaClauseRefs vs4.arena h5.arena_len.toNat ∧
            (∀ a, a ∉ vivCommitArrs → vs_end a = vs4 a) ∧
            (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat) ∧
            (Eq (h_end.At hp) ⋆ ArrSet h_end vivCommitArrs vs_end ⋆ R) m_end) ?_ ?_
        · intro _ (r, ()) m_end ⟨h_end, vs_end, hcfg5e, hb_e, hlen_e, hcw_e,
            hcv_e, hal_e, hpr_e, hfl_e, htl_e, hmcl_e, hext_e, hdw_e,
            hdm_e, har_e, hrefs_e, hun_e, hr_e, h20_e, hm_e⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              have hnd_e : ArenaVarsNodup h_end.arena_len.toNat vs_end.arena := by
                rw [har_e, hal_e]; exact hnd5
              exact hQ r h_end vs_end m_end (hcfg5e.trans hcfg05) hb_e hlen_e hcw_e
                hnd_e hdm_e (hcv_e.trans hcv5) (hal_e.trans hal5) (hpr_e.trans hpr5)
                (hfl_e.trans hfl5) (htl_e.trans htl5) (hmcl_e.trans hmcl5) (hext_e.trans hext5)
                (fun hdw0 => hdw_e (hdw5 hdw0))
                (hrefs_e.trans hrefs5)
                (viv_unowned_trans hun5 hun_e) hr_e h20_e hm_e
        · intro Js1 hJs1
          have hcarve_w := ArrSet.carve (h := h5) (as := vivCommitArrs) (vs := vs4)
            [.work_stk2] (by decide) vivCommitArrs_nodup (by decide)
          have hm5_w : (Eq (h5.At hp) ⋆ array (t := i32) h5.work_stk2 vs4.work_stk2 ⋆
              ArrSet h5 (vivCommitArrs.filter (· ∉ [.work_stk2])) vs4 ⋆ R) m5 := by
            rw [hcarve_w] at hm5
            simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm5
          clear hm5
          have hs0 : (BitVec.signExtend 64 (0#32) * 4#64).toNat / 4 = 0 := by decide
          sym =>
            fsteps_nogrp
            ftactic =>
              have hm5_m : (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs4 ⋆ R) m5 := by
                rw [hcarve_w]
                simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                  using hm5_w
              clear hm5_w
              let u0 := vs4.work_stk2[0]'hws4_0lt
              have hu0_lt : u0.toNat < 2 * h5.cur_vars.toNat := by
                have := hlits_lt 0 holen_pos
                rw [← hws4, List.getElem?_eq_getElem hws4_0lt, Option.getD_some] at this
                rw [hcv5]; exact this
              have hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
                have h1t : (vs0.work_stk2.take olen.toNat).map BitVec.toNat =
                    [u0.toNat] := by
                  rw [hc1_nat, ← hws4]
                  cases hw : vs4.work_stk2 with
                  | nil => simp [hw] at hws4_0lt
                  | cons a tl => simp [u0, hw]
                rwa [h1t] at hent
              refine viv_assign_unit_call_wp hUnit vivCommitArrs_nodup (by decide)
                hb5 hlen5 hcw5 hl5 hu0_lt hent1 hm5_m ?_
              intro ok h6 vs6 m6 hcfg56 hb6 hlen6 hcw6 _ hdm6 hcv6 hal6 hpr6 hfl6
                htl6 hmcl6 hext6 _ hdw6 har6 hun6 hfalse6 hm6
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨h6, vs6, hcfg56, hb6, hlen6, hcw6, hcv6, hal6, hpr6, hfl6,
                      htl6, hmcl6, hext6, hdw6,
                      hdm6.trans hdm5, har6, by rw [har6, hal6], hun6,
                      Or.inl rfl, fun h20 => False.elim (by cases h20), hm6⟩
                · ftactic =>
                    have hokf : ok = false := by assumption
                    exact ⟨h6, vs6, hcfg56, hb6, hlen6, hcw6, hcv6, hal6, hpr6, hfl6,
                      htl6, hmcl6, hext6, hdw6,
                      hdm6.trans hdm5, har6, by rw [har6, hal6], hun6,
                      Or.inr (Or.inr rfl), fun _ => (hfalse6 hokf).1, hm6⟩
    · ftactic =>
        have hc1 : olen ≠ 1#32 := by assumption
        have hc1_nat : olen.toNat ≠ 1 := fun h => hc1 (BitVec.eq_of_toNat_eq h)
        have hc2_nat : olen.toNat = 2 := by omega
        have hws4_1lt : 1 < vs4.work_stk2.length := by omega
        have hcarve_w := ArrSet.carve (h := h5) (as := vivCommitArrs) (vs := vs4)
          [.work_stk2] (by decide) vivCommitArrs_nodup (by decide)
        have hm5_w : (Eq (h5.At hp) ⋆ array (t := i32) h5.work_stk2 vs4.work_stk2 ⋆
            ArrSet h5 (vivCommitArrs.filter (· ∉ [.work_stk2])) vs4 ⋆ R) m5 := by
          rw [hcarve_w] at hm5
          simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm5
        clear hm5
        have hs0 : (BitVec.signExtend 64 (0#32) * 4#64).toNat / 4 = 0 := by decide
        have hs1 : (BitVec.signExtend 64 (1#32) * 4#64).toNat / 4 = 1 := by decide
        sym =>
          fsteps_nogrp
          ftactic =>
            have hm5_m : (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs4 ⋆ R) m5 := by
              rw [hcarve_w]
              simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                using hm5_w
            clear hm5_w
            let l0 := vs4.work_stk2[0]'hws4_0lt
            let l1 := vs4.work_stk2[1]'hws4_1lt
            have hl0_lt : l0.toNat < 2 * h5.cur_vars.toNat := by
              have := hlits_lt 0 (by omega)
              rw [← hws4, List.getElem?_eq_getElem hws4_0lt, Option.getD_some] at this
              rw [hcv5]; exact this
            have hl1_lt : l1.toNat < 2 * h5.cur_vars.toNat := by
              have := hlits_lt 1 (by omega)
              rw [← hws4, List.getElem?_eq_getElem hws4_1lt, Option.getD_some] at this
              rw [hcv5]; exact this
            have hent2 : (cnfOfClauses F_cur).EntailsClause
                (cnfClause [l0.toNat, l1.toNat]) := by
              have h2t : (vs0.work_stk2.take olen.toNat).map BitVec.toNat =
                  [l0.toNat, l1.toNat] := by
                rw [hc2_nat, ← hws4]
                cases hw : vs4.work_stk2 with
                | nil => simp [hw] at hws4_0lt
                | cons a tl =>
                  cases tl with
                  | nil => simp [hw] at hws4_1lt
                  | cons b tl2 => simp [l0, l1, hw]
              rwa [h2t] at hent
            refine viv_add_bin_call_wp hBin vivCommitArrs_nodup (by decide) hb5 hlen5
              (Clause.coreWitnessInv_toClauseTrailOk hcw5) hl5 hdm5 hcw5.watches
              hl0_lt hl1_lt hent2 hm5_m ?_
            intro br h6 vs6 m6 hcfg56 hb6 hlen6 hct6 hl6 hdm6 hcv6 hal6 hpr6 hfl6
              htl6 hmcl6 hext6 hdw6 _ har6 hmw6 hun6 hret6 h20_6 hm6
            have hcw6 : CoreWitnessInv F0 F_cur h6 vs6 :=
              Forward.coreWitnessInv_of_clauseTrailOk_lvl0 hct6 hl6
                (by rw [har6, hcv6, hal6]; exact hcw5.arena) (by rw [har6]; exact hmw6)
                (by rw [har6, hal6]; exact hcw5.srch_ok)
            have hnd6 : ArenaVarsNodup h6.arena_len.toNat vs6.arena := by
              rw [har6, hal6]; exact hnd5
            have hrefs6 : arenaClauseRefs vs6.arena h6.arena_len.toNat =
                arenaClauseRefs vs0.arena h0.arena_len.toNat := by
              rw [har6, hal6]; exact hrefs5
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h20 : br = 20#64 := by assumption
                  rw [h20] at h20_6
                  exact hQ 20#64 h6 vs6 m6 (hcfg56.trans hcfg05) hb6 hlen6 hcw6 hnd6
                    hdm6 (hcv6.trans hcv5) (hal6.trans hal5) (hpr6.trans hpr5)
                    (hfl6.trans hfl5) (htl6.trans htl5) (hmcl6.trans hmcl5) (hext6.trans hext5)
                    (fun hdw0 => hdw6 (hdw5 hdw0))
                    hrefs6 (viv_unowned_trans hun5 hun6)
                    (Or.inr (Or.inr rfl)) (fun _ => (h20_6 rfl).1) hm6
              · ftactic =>
                  exact hQ 2#64 h6 vs6 m6 (hcfg56.trans hcfg05) hb6 hlen6 hcw6 hnd6
                    hdm6 (hcv6.trans hcv5) (hal6.trans hal5) (hpr6.trans hpr5)
                    (hfl6.trans hfl5) (htl6.trans htl5) (hmcl6.trans hmcl5) (hext6.trans hext5)
                    (fun hdw0 => hdw6 (hdw5 hdw0))
                    hrefs6 (viv_unowned_trans hun5 hun6)
                    (Or.inr (Or.inl rfl)) (fun h20 => False.elim (by cases h20)) hm6
              · ftactic =>
                  exact hQ 1#64 h6 vs6 m6 (hcfg56.trans hcfg05) hb6 hlen6 hcw6 hnd6
                    hdm6 (hcv6.trans hcv5) (hal6.trans hal5) (hpr6.trans hpr5)
                    (hfl6.trans hfl5) (htl6.trans htl5) (hmcl6.trans hmcl5) (hext6.trans hext5)
                    (fun hdw0 => hdw6 (hdw5 hdw0))
                    hrefs6 (viv_unowned_trans hun5 hun6)
                    (Or.inl rfl) (fun h20 => False.elim (by cases h20)) hm6

public theorem viv_commit_nsz12_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hUnwatch : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb1 : DenseHdrBounds h1) (hlen1 : ArrLensOk h1 vivCommitArrs vs0)
    (hcw1 : CoreWitnessInv F0 F_cur h1 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg01 : h0.CfgEq h1) (hdm1 : h1.dense_mode = 0#64)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (hpr1 : h1.probing = h0.probing) (hfl1 : h1.fuel = h0.fuel)
    (htl1 : h1.tmp_len = h0.tmp_len) (hmcl1 : h1.min_clr_len = h0.min_clr_len)
    (hext1 : h1.extend_len = h0.extend_len) (hoom1 : h1.oom = 0#64)
    (hdw1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h1 vs0)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (har_ptr : h1.arena = ar_ptr) (hws2_ptr : h1.work_stk2 = ws2_ptr)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcref_lt : cref.toNat < vs0.arena.length) (hhdr0 : hdr0 = vs0.arena[cref.toNat]'hcref_lt)
    (hcref4_lt : cref.toNat + 4 < vs0.arena.length)
    (hcref_bd : cref.toNat + 4 < 2 * dimacsBound)
    (holen_pos : 0 < olen.toNat) (holen_le2 : olen.toNat ≤ 2)
    (hlits_lt : ∀ i < olen.toNat, (vs0.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs0.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R) m1) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
            (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) fun _ =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
            (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) fun _ =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.or i32,
              args := (Arg.var hdr0, Arg.imm 524288, PUnit.unit) } fun p_1 =>
          Expr.store (t := i32) (Arg.var p_1.fst) (Arg.var p.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p =>
             Expr.load i64 (Arg.var p.fst) fun ld =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var ld, Arg.imm 3, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var old_sz_bv, PUnit.unit) } fun p_2 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.var p_2.fst, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p_3 =>
             Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst)
               (Expr.group (sig := [[]])
                 (fun _ => Blocks.cons (fun _ =>
                   Expr.let_
                     { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                       args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (Expr.group (sig := [[i64]])
                       (fun _ => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, PUnit.unit))
                         Blocks.nil) fun Js =>
                      Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, PUnit.unit) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
                        (Arg.var hp, Arg.var ld, PUnit.unit) fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))
                        (Expr.jump Js.fst (Arg.imm 20, PUnit.unit)))
                     (Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 0, PUnit.unit) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 1, PUnit.unit) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld_1 =>
                      Expr.call (as := [i64, i32, i32]) (bs := [i64])
                        "kissat_new_binary_clause_impl"
                        (Arg.var hp, Arg.var ld, Arg.var ld_1, PUnit.unit) fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                          args := (Arg.var p.fst, Arg.imm 20, PUnit.unit) } fun p_1 =>
                      Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            args := (Arg.var p.fst, Arg.imm 2, PUnit.unit) } fun p_2 =>
                         Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
                           (Expr.ret (Arg.imm 1, PUnit.unit))))) Blocks.nil)
                 fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
            args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
            (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
          (Expr.jump Js.fst PUnit.unit)) m1 := by
  rw [← har_ptr, ← hws2_ptr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun m2 =>
        ∃ (h2 : FullHdr) (vs2 : ArrVals),
          h1.CfgEq h2 ∧ DenseHdrBounds h2 ∧ ArrLensOk h2 vivCommitArrs vs2 ∧
          CoreWitnessInv F0 F_cur h2 vs2 ∧ h2.cur_level = 0#64 ∧
          h2.dense_mode = h1.dense_mode ∧ h2.cur_vars = h1.cur_vars ∧
          h2.arena_len = h1.arena_len ∧ h2.probing = h1.probing ∧ h2.fuel = h1.fuel ∧
          h2.tmp_len = h1.tmp_len ∧ h2.min_clr_len = h1.min_clr_len ∧
          h2.extend_len = h1.extend_len ∧ h2.oom = h1.oom ∧
          (DenseWatchLargeOk h1 vs0 → DenseWatchLargeOk h2 vs2) ∧
          vs2.arena = vs0.arena ∧ vs2.work_stk2 = vs0.work_stk2 ∧
          (∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a) ∧
          (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R) m2) ?_ ?_
      · intro J1 m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hun2, hm2⟩
        rw [Blocks.get_here]
        have har2_lt : cref.toNat + 3 < vs2.arena.length := by
          rw [har2]; omega
        have har2_4lt : cref.toNat + 4 < vs2.arena.length := by
          rw [har2]; exact hcref4_lt
        refine viv_commit_unwatch_two_wp hUnwatch hb2 hlen2 hcw2.arena hcw2.watches
          (hdm2.trans hdm1) (hoom2.trans hoom1)
          (by change cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat
              rw [har2, hal2, hal1]; exact href0)
          (by unfold arenaClauseGarb arenaHdr; rw [har2]; exact hgarb0)
          (congrArg (·.arena) hcfg12) har2_lt har2_4lt hcref_bd hm2 ?_
        intro wus3 wv3 ws3 m3 hcfg23 hb3 hlen3 hmw3 hdw_u hm3
        let h3 := h2.set_wusable wus3
        let vs3 := { vs2 with watch_vec := wv3, watch_stk := ws3 }
        have hcw3 : CoreWitnessInv F0 F_cur h3 vs3 :=
          Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h3) (vs' := vs3)
            hcw2 hl2 rfl hl2 rfl (fun hinc => hcw2.inconsistent_sound hinc)
            rfl rfl rfl rfl rfl rfl hcw2.arena hmw3 hcw2.srch_ok
        have hm3_a := viv_commit_carve_arena hm3
        clear hm3
        have hidx0 : ((BitVec.setWidth 64 cref) * 4#64).toNat / 4 = cref.toNat := by
          simpa using viv_commit_word_off cref 0 (by omega)
        have hcref3_lt : cref.toNat < vs3.arena.length := by
          change cref.toNat < vs2.arena.length; rw [har2]; exact hcref_lt
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk pk_h hpk_len _ m4 hm4
            clear hm3_a
            have hmg_ar := viv_simplify_nsz1_or_2_arena hb3
              (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3.arena
              (by change ArenaVarsNodup h2.arena_len.toNat vs2.arena
                  rw [har2, hal2, hal1]; exact hnd0)
              (by change cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat
                  rw [har2, hal2, hal1]; exact href0)
              rfl (fun _ _ => rfl)
            let ag' := h3.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
            let ar_g := vs3.arena.set cref.toNat (arenaHdr vs3.arena cref.toNat ||| 524288#32)
            have hpk_eq : pk = ar_g := by
              rw [pk_h, hhdr0]; congr 1
              unfold arenaHdr; change _ = vs2.arena[cref.toNat]?.getD 0#32 ||| 524288#32
              rw [har2, List.getElem?_eq_getElem hcref_lt, Option.getD_some]
            let h4 := h3.set_arena_garbage ag'
            let vs4 := { vs3 with arena := ar_g }
            have hm4' : (Eq (h4.At hp) ⋆ (ArrSet h4 vivCommitArrs vs4 ⋆ R)) m4 := by
              rw [hpk_eq] at hm4
              have hrem : ArrSet h3 vivCommitArenaRem vs3 = ArrSet h4 vivCommitArenaRem vs4 := by
                rw [ArrSet.congr_hdr (h := h3) (h' := h4) rfl]
                refine ArrSet.congr_vals fun a ha => ?_
                have hne : a ≠ .arena := fun h => by subst h; simp [vivCommitArenaRem] at ha
                cases a <;> first | exact False.elim (hne rfl) | rfl
              rw [hrem] at hm4
              have hm4c : (Eq (h4.At hp) ⋆ array (t := i32) h4.arena vs4.arena ⋆
                  ArrSet h4 vivCommitArenaRem vs4 ⋆ R) m4 := by
                change (Eq (h4.At hp) ⋆ (array (t := i32) h4.arena vs4.arena ⋆
                  (ArrSet h4 vivCommitArenaRem vs4 ⋆ R))) m4 at hm4
                simpa only [sep_assoc] using hm4
              have hm4m := viv_commit_merge_arena (h := h4) (vs := vs4) hm4c
              simpa only [sep_assoc] using hm4m
            refine wp_join0 (fun m5 =>
              ∃ ni nr : BitVec 64,
                let h5 := (h4.set_num_irred ni).set_num_redundant nr
                (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs4 ⋆ R) m5) ?_ ?_
            · intro _ m5 ⟨ni, nr, hm5'⟩
              rw [Blocks.get_here]
              clear hm4'
              let h5 := (h4.set_num_irred ni).set_num_redundant nr
              have h5_eq : (((h3.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr) =
                  h5 := rfl
              have hsrch_g := viv_simplify_nsz1_or_2_srch hb3
                (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3.arena
                (by change ArenaVarsNodup h2.arena_len.toNat vs2.arena
                    rw [har2, hal2, hal1]; exact hnd0) hcw3.srch_ok
                (by change cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat
                    rw [har2, hal2, hal1]; exact href0)
                rfl (fun _ _ => rfl)
              have hcw5_s := viv_simplify_nsz1_cw_garb (ag' := ag') (ni := ni) (nr := nr)
                hb3 (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3 hl2
                (hdm2.trans hdm1) hmg_ar hsrch_g
              rw [h5_eq] at hcw5_s
              have hcfg05 : h0.CfgEq h5 := hcfg23.trans (hcfg12.trans hcfg01)
              have hlen5 : ArrLensOk h5 vivCommitArrs vs4 := by
                refine viv_arrLensOk_merge (by rfl) (viv_arrLensOk_set_meta hlen3 hcfg23)
                  hcw5_s.2.1 ?_
                intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
              have hcw5 := hcw5_s.2.2.1
              have hnd5 : ArenaVarsNodup h5.arena_len.toNat vs4.arena := hcw5_s.2.2.2
              have hb5 := hcw5_s.1
              have hdm5 : h5.dense_mode = 0#64 := hdm2.trans hdm1
              have hcv5 : h5.cur_vars = h0.cur_vars := hcv2.trans hcv1
              have hal5 : h5.arena_len = h0.arena_len := hal2.trans hal1
              have hpr5 : h5.probing = h0.probing := hpr2.trans hpr1
              have hfl5 : h5.fuel = h0.fuel := hfl2.trans hfl1
              have hrefs5 : arenaClauseRefs vs4.arena h5.arena_len.toNat =
                  arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                change arenaClauseRefs ar_g h3.arena_len.toNat = _
                dsimp only [ar_g]
                rw [hmg_ar.1]; change arenaClauseRefs vs2.arena h2.arena_len.toNat = _
                rw [har2, hal2, hal1]
              have hun5 : ∀ a, a ∉ vivCommitArrs → vs4 a = vs0 a := fun a ha => by
                have h43 : vs4 a = vs2 a := by
                  cases a <;> first | rfl | exact absurd (by decide) ha
                rw [h43]; exact hun2 a ha
              have h5ws2 : h5.work_stk2 = h1.work_stk2 := by
                change (h2.set_wusable wus3).work_stk2 = h1.work_stk2
                exact congrArg (·.work_stk2) hcfg12
              have htl5 : h5.tmp_len = h0.tmp_len := by
                change h2.tmp_len = h0.tmp_len; exact htl2.trans htl1
              have hmcl5 : h5.min_clr_len = h0.min_clr_len := by
                change h2.min_clr_len = h0.min_clr_len; exact hmcl2.trans hmcl1
              have hext5 : h5.extend_len = h0.extend_len := by
                change h2.extend_len = h0.extend_len; exact hext2.trans hext1
              have hoom3 : h3.oom = 0#64 := by
                change h2.oom = 0#64; exact hoom2.trans hoom1
              have hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs4 := by
                intro hdw0
                have hdw3 := (hdw_u (hdw2 (hdw1 hdw0))).1
                have hcr_len : cref.toNat < vs3.arena.length := hcref3_lt
                have h19 : ((arenaHdr vs3.arena cref.toNat ||| 524288#32) &&& 0x00080000#32) ≠
                    0#32 := fun h0 => by have hg := congrArg (·.getLsbD 19) h0; simp at hg
                have hgarb_c : arenaClauseGarb ar_g cref.toNat = true := by
                  unfold arenaClauseGarb arenaHdr; dsimp only [ar_g]
                  rw [List.getElem?_set_self hcr_len, Option.getD_some]; exact bne_iff_ne.mpr h19
                refine viv_denseWatchLargeOk_markGarb_gen hdw3 rfl rfl rfl (fun _ => hoom3)
                  hmg_ar.1 (fun _ _ => List.Sublist.refl _) hgarb_c (fun r hr hne => ?_)
                have href2' : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat := by
                  rw [har2, hal2, hal1]; exact href0
                have hr2 : r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat := hr
                have hwf_r := hcw2.arena.refs_wf r hr2
                have hwf_c := hcw2.arena.refs_wf cref.toNat href2'
                have hdisj := Forward.arenaRefs_disjoint hr2 href2' hne
                have hno_r := hwf_r.2.2.1
                have hno_c := hwf_c.2.2.1
                have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := by have := hwf_r.2.1; omega
                have hsz_c : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by have := hwf_c.2.1; omega
                have hdisj_lt : r + 5 ≤ cref.toNat ∨ cref.toNat + 5 ≤ r := by
                  rcases hdisj with h | h
                  · exact Or.inl (by omega)
                  · exact Or.inr (by omega)
                have har_r : ∀ k, r ≤ k → k < r + 5 → ar_g[k]? = vs3.arena[k]? :=
                  fun k hk1 hk2 => by
                  dsimp only [ar_g]
                  exact List.getElem?_set_ne (by rcases hdisj_lt with h | h <;> omega)
                exact ⟨by unfold arenaClauseGarb arenaHdr; dsimp only [vs4]
                          exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                            (har_r r (Nat.le_refl _) (by omega)),
                  by dsimp only [vs4]; rw [har_r (r + 3) (by omega) (by omega)],
                  by dsimp only [vs4]; rw [har_r (r + 4) (by omega) (by omega)]⟩
              rw [← h5ws2]
              exact viv_commit_nsz12_body_wp hUnit hBin hb5 hlen5 hcw5 hnd5 hcfg05 hl2 hdm5
                hcv5 hal5 hpr5 hfl5 htl5 hmcl5 hext5 hdw5
                hrefs5 hun5 hws2 holen_pos holen_le2 hlits_lt hent hQ hm5'
            · intro Js hJs
              refine viv_decr_red_irred_wp hm4' ?_
              intro ni nr m5 _ _ hm5
              let h5 := (h4.set_num_irred ni).set_num_redundant nr
              rw [ArrSet.congr_hdr (h := h4) (h' := h5) rfl] at hm5
              have hm5c : (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs4 ⋆ R) m5 := by
                simpa only [sep_assoc] using hm5
              exact hJs m5 ⟨ni, nr, hm5c⟩
      · intro Js hJs
        refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb1 hlen1 hcw1 hm1 ?_
        intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hl2 hdm2 hcv2 hal2 hpr2 hfl2
          htl2 hmcl2 hext2 hoom2 hdw2 _ har2 hws2 hun2 hm2
        exact hJs m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hun2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
