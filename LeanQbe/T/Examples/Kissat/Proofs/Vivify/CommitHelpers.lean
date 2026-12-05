/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_commit
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch_slice
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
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

public abbrev vivCommitArenaFlagsRem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.arena, .flags])

public abbrev vivCommitFlagsWs2Rem : List ArrayFieldTag :=
  vivCommitArrs.filter (· ∉ [.flags, .work_stk2])

public theorem vivSimplifyArrs_sub_commit : vivSimplifyArrs ⊆ vivCommitArrs := by decide

public theorem vivUnreasonArrs_sub_commit : vivUnreasonArrs ⊆ vivCommitArrs := by decide

public theorem vivPropSearchArrs_sub_commit :
    Proofs.Dense.propSearchArrs ⊆ vivCommitArrs := by decide

public theorem viv_commit_capBounds_of_cfgEq {h h' : FullHdr}
    (hcfg : h.CfgEq h') (hcb : VivCapBounds h) : VivCapBounds h' :=
  { red_cap_lt := by
      have heq : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
      rw [heq]; exact hcb.red_cap_lt
    scratch_cap_lt := by
      have heq : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
      rw [heq]; exact hcb.scratch_cap_lt
    delayed_cap_lt := by
      have heq : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
      rw [heq]; exact hcb.delayed_cap_lt }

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

public theorem viv_commit_carve_arena_flags {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆
      ArrSet h vivCommitArenaFlagsRem vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .flags]
    (by decide) vivCommitArrs_nodup (by decide)] at hm
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm

public theorem viv_commit_merge_arena_flags {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆
      ArrSet h vivCommitArenaFlagsRem vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.arena, .flags]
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
  (VivFrameDecOk h0 vs0 → VivFrameDecOk h' vs') →
  ArenaVarsNodup h'.arena_len.toNat vs'.arena →
  h'.dense_mode = 0#64 →
  h'.cur_vars = h0.cur_vars →
  h'.arena_len = h0.arena_len →
  h'.probing = h0.probing →
  h'.fuel.toNat ≤ h0.fuel.toNat →
  h'.cur_level.toNat ≤ h0.cur_level.toNat →
  h'.tmp_len = h0.tmp_len →
  h'.min_clr_len = h0.min_clr_len →
  h'.extend_len = h0.extend_len →
  (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
  arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat →
  (∀ a, a ∉ vivCommitArrs → vs' a = vs0 a) →
  vs'.glue_used[23]? = vs0.glue_used[23]? →
  (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
  (r = 20#64 → F0.Unsat) →
  (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
  Q (r, PUnit.unit) m'

public abbrev VivCommitExtPostCond (F0 : CNF Nat) (F_cur : List (List Nat))
    (ext0 : List (BitVec 64)) (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64])
    (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
    (m' : Mem 64) : Prop :=
  h0.CfgEq h' →
  M6Geom hp ext' →
  (M6ExtInitOk ext0 → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext0 ext') →
  DenseHdrBounds h' →
  ArrLensOk h' vivCommitArrs vs' →
  CoreWitnessInv F0 F_cur h' vs' →
  (VivFrameDecOk h0 vs0 → VivFrameDecOk h' vs') →
  ArenaVarsNodup h'.arena_len.toNat vs'.arena →
  h'.dense_mode = 0#64 →
  h'.cur_vars = h0.cur_vars →
  h'.arena_len = h0.arena_len →
  h'.probing = h0.probing →
  h'.fuel.toNat ≤ h0.fuel.toNat →
  h'.cur_level.toNat ≤ h0.cur_level.toNat →
  h'.tmp_len = h0.tmp_len →
  h'.min_clr_len = h0.min_clr_len →
  h'.extend_len = h0.extend_len →
  (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
  arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat →
  (∀ a, a ∉ vivCommitArrs → vs' a = vs0 a) →
  vs'.glue_used[23]? = vs0.glue_used[23]? →
  (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
  (r = 20#64 → F0.Unsat) →
  (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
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
      (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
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
      vs'.glue_used = vs.glue_used →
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
    exact hK h vs m rfl hb hlen hcw id hle rfl rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl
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
    have hfd' : VivFrameDecOk h vs → VivFrameDecOk h' vs' := fun hfd => by
      have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
      have htrl_le : h.trail_end.toNat ≤ vs.trail.length := by
        have := hb.trail_end_le; have := hb.cur_vars_le; omega
      exact viv_frameDecOk_of_backtrack hfd rfl rfl (Nat.lt_of_not_le hnle) rfl
        (coreWitnessInv_toBacktrackTrailInv hcw htrl_le) hpost
    have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs' := fun hdw0 =>
      viv_denseWatchLargeOk_of_arenaKeep hdw0 (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (fun ho => by cases h; exact ho) rfl rfl rfl
        (fun _ _ => ⟨rfl, rfl, rfl⟩)
    exact hK h' vs' m' hcfg hb' hlen' hcw' hfd' (Nat.le_refl _) rfl rfl rfl rfl rfl
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      hdw' rfl rfl rfl rfl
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
      vs'.glue_used = vs.glue_used →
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
          intro h' vs' m' hcfg hb' hlen' hcw' _ hcl_le hdm hcv hal hpr hfl htl hmcl hext hoom
            hdw hinc har hws2 hgu hun hm'
          have hcl0 : h'.cur_level = 0#64 :=
            BitVec.eq_of_toNat_eq (Nat.le_zero.mp hcl_le)
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ h' vs' m' hcfg hb' hlen' hcw' hcl0 hdm hcv hal hpr hfl htl hmcl hext hoom
                hdw hinc har hws2 hgu hun hm'
      · ftactic =>
          have hne : h.cur_level = 0#64 := by assumption
          exact hJ h vs m rfl hb hlen hcw hne rfl rfl rfl rfl rfl rfl rfl rfl rfl id
            rfl rfl rfl rfl (fun _ _ => rfl) hm
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine viv_commit_backtrack_call_wp hBt (target_lvl := 0#64) hb hlen hcw htgt0 hm ?_
          intro h' vs' m' hcfg hb' hlen' hcw' _ hcl_le hdm hcv hal hpr hfl htl hmcl hext hoom
            hdw hinc har hws2 hgu hun hm'
          have hcl0 : h'.cur_level = 0#64 :=
            BitVec.eq_of_toNat_eq (Nat.le_zero.mp hcl_le)
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ h' vs' m' hcfg hb' hlen' hcw' hcl0 hdm hcv hal hpr hfl htl hmcl hext hoom
                hdw hinc har hws2 hgu hun hm'
      · ftactic =>
          have hc0 : h.cur_level = 0#64 := by
            have hc : ¬((0#64 : BitVec 64) < h.cur_level) := by assumption
            rw [BitVec.lt_def] at hc
            have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
            exact BitVec.eq_of_toNat_eq (by omega)
          exact hJ h vs m rfl hb hlen hcw hc0 rfl rfl rfl rfl rfl rfl rfl rfl rfl id
            rfl rfl rfl rfl (fun _ _ => rfl) hm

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
      (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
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
      vs'.glue_used = vs.glue_used →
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
            CoreWitnessInv F0 F_cur h' vs' ∧
            (VivFrameDecOk h vs → VivFrameDecOk h' vs') ∧
            h'.cur_level.toNat ≤ h.cur_level.toNat ∧
            h'.dense_mode = h.dense_mode ∧
            h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
            h'.probing = h.probing ∧ h'.fuel = h.fuel ∧
            h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧
            h'.extend_len = h.extend_len ∧ h'.oom = h.oom ∧
            (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') ∧
            h'.inconsistent = h.inconsistent ∧ vs'.arena = vs.arena ∧
            vs'.work_stk2 = vs.work_stk2 ∧ vs'.glue_used = vs.glue_used ∧
            (∀ a, a ∉ vivCommitArrs → vs' a = vs a) ∧
            (Eq (h'.At hp) ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m') ?_ ?_
        · intro J1 m' ⟨h', vs', hcfg, hb', hlen', hcw', hfd', hcl_le, hdm, hcv, hal, hpr, hfl,
            htl, hmcl, hext, hoom, hdw, hinc, har, hws2, hgu, hun, hm'⟩
          rw [Blocks.get_here]
          exact hJ h' vs' m' hcfg hb' hlen' hcw' hfd' hcl_le hdm hcv hal hpr hfl
            htl hmcl hext hoom hdw hinc har hws2 hgu hun hm'
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgt_n : (BitVec.setWidth 64 (olen - 2#32)).toNat < h.cur_level.toNat := by
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]; assumption
                refine viv_commit_backtrack_call_wp hBt hb hlen hcw htgt hm ?_
                intro h' vs' m' hcfg hb' hlen' hcw' hfd' hcl_t hdm hcv hal hpr hfl
                  htl hmcl hext hoom hdw hinc har hws2 hgu hun hm'
                exact hJs m' ⟨h', vs', hcfg, hb', hlen', hcw', hfd',
                  Nat.le_trans hcl_t (Nat.le_of_lt hgt_n), hdm, hcv, hal, hpr, hfl,
                  htl, hmcl, hext, hoom, hdw, hinc, har, hws2, hgu, hun, hm'⟩
            · ftactic =>
                exact ⟨h, vs, rfl, hb, hlen, hcw, id, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, id, rfl, rfl, rfl, rfl, fun _ _ => rfl, hm⟩
    · ftactic =>
        exact hJ h vs m rfl hb hlen hcw id (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl id
          rfl rfl rfl rfl (fun _ _ => rfl) hm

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
      (VivFrameDecOk h vs → VivFrameDecOk h' vs') →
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
      vs'.glue_used = vs.glue_used →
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
  have hgu_eq : vs'.glue_used = vs.glue_used := hun_u .glue_used (by decide)
  have hun_c : ∀ a, a ∉ vivCommitArrs → vs' a = vs a :=
    viv_unowned_mono vivUnreasonArrs_sub_commit hun_u
  rcases hdisj with ⟨hh_eq, hvs_eq⟩ | ⟨hcl0, hcl_pos, hbp, hhdr⟩
  · subst hh_eq hvs_eq
    exact hK h' vs' m' hmp.cfg hb hlen hcw id hna hcl_le hmp.dense_mode hmp.cur_vars
      hmp.arena_len hmp.probing hmp.fuel hmp.tmp_len hmp.min_clr_len hmp.extend_len hmp.oom
      id hmp.inconsistent har_eq hws2_eq hgu_eq hun_c hm'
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
    exact hK h' vs' m' hmp.cfg hb' hlen' hcw' (fun _ => viv_frameDecOk_of_curLevel_zero hcl0)
      hna hcl_le hmp.dense_mode hmp.cur_vars
      hmp.arena_len hmp.probing hmp.fuel hmp.tmp_len hmp.min_clr_len hmp.extend_len hmp.oom
      hdw' hmp.inconsistent har_eq hws2_eq hgu_eq hun_c hm'

public theorem viv_commit_best_watch_slice_call_wp {Γ : Env}
    (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec)
    {hp ws2_ptr : BitVec 64} {start olen : BitVec 32} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (hws2_ptr : h.work_stk2 = ws2_ptr)
    (hstart_lt : start.toNat < olen.toNat)
    (holen_max : olen.toNat ≤ h.max_vars.toNat)
    (hlits : ∀ i < olen.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) →
      ArrLensOk h vivCommitArrs { vs with work_stk2 := ws2' } →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with work_stk2 := ws2' } ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i32]) (bs := []) "kissat_vivify_best_watch_slice"
      (Arg.var hp, Arg.var ws2_ptr, Arg.imm start, Arg.var olen, PUnit.unit) K) m := by
  rw [← hws2_ptr]
  have hsub3 : ([.values, .level, .work_stk2] : List ArrayFieldTag) ⊆ vivCommitArrs := by decide
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs ⋆ R)) m := by
    rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs) [.values, .level, .work_stk2]
      hsub3 vivCommitArrs_nodup (by decide)] at hm
    simpa only [vivBestWatchSliceArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
      using hm
  have hlen_bw := viv_arrLensOk_subset vivBestWatchSliceArrs_sub_commit hlen
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmv_lt := hb.max_vars_lt
  have holen_le_ws : olen.toNat ≤ vs.work_stk2.length := by omega
  have htake_len : (vs.work_stk2.take olen.toNat).length = olen.toNat :=
    List.length_take_of_le holen_le_ws
  have hsp := array_append (t := i32) h.work_stk2 (vs.work_stk2.take olen.toNat)
    (vs.work_stk2.drop olen.toNat)
  rw [List.take_append_drop] at hsp
  rw [hsp] at hm_c
  refine wp_call_of_spec _ _ (hBestWatchSlice (hp, h.work_stk2, start, olen, PUnit.unit) m _ X ?_)
  refine ⟨h, vs, vs.work_stk2.take olen.toNat, _, by omega, hb.cur_vars_le, hstart_lt,
    by omega, by omega, hlen_bw, fun k _ hk => by
      have hgt : (vs.work_stk2.take olen.toNat)[k]? = vs.work_stk2[k]? := by
        rw [List.getElem?_take_of_lt hk]
      rw [hgt]; exact hlits k hk, by framecalc using hm_c, ?_⟩
  intro lits' m' hlen_lits hperm _ _ hm'
  have hlits'_len : lits'.length = olen.toNat := hlen_lits.trans htake_len
  let ws2' := lits' ++ vs.work_stk2.drop olen.toNat
  have hws2'_len : ws2'.length = 2 * h.max_vars.toNat := by
    simp only [ws2', List.length_append, List.length_drop, hlits'_len, hws2_len]; omega
  have hperm' : (ws2'.take olen.toNat).Perm (vs.work_stk2.take olen.toNat) := by
    have htk : ws2'.take olen.toNat = lits' := by
      dsimp only [ws2']
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have htk2 : lits'.take olen.toNat = lits' := List.take_of_length_le (by omega)
    have htk3 : (vs.work_stk2.take olen.toNat).take olen.toNat = vs.work_stk2.take olen.toNat :=
      List.take_of_length_le (by omega)
    rw [htk, ← htk2, ← htk3]; exact hperm
  have hsp' := array_append (t := i32) h.work_stk2 lits' (vs.work_stk2.drop olen.toNat)
  rw [hlen_lits] at hsp'
  let vs' := { vs with work_stk2 := ws2' }
  have hrem_eq :
      ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs =
      ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .work_stk2 := fun heq => by
      subst heq; simp at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm_m : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs' ⋆ R) m' := by
    have hm1 : (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs' ⋆
        array (t := i32) h.work_stk2 ws2' ⋆
        ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs' ⋆ R) m' := by
      rw [hsp']
      change (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
        (array (t := i32) h.work_stk2 lits' ⋆
          array (t := i32)
            (h.work_stk2 + BitVec.ofNat 64 (Ty.bytes i32 * (vs.work_stk2.take olen.toNat).length))
            (vs.work_stk2.drop olen.toNat)) ⋆
        ArrSet h (vivCommitArrs.filter (· ∉ [.values, .level, .work_stk2])) vs' ⋆ R) m'
      rw [← hrem_eq]
      framecalc using hm'
    rw [ArrSet.carve (h := h) (as := vivCommitArrs) (vs := vs') [.values, .level, .work_stk2]
      hsub3 vivCommitArrs_nodup (by decide)]
    simpa only [vivBestWatchSliceArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
      using hm1
  have hlen' : ArrLensOk h vivCommitArrs vs' := by
    refine viv_arrLensOk_with_tag hlen fun a _ => ?_
    cases a <;> simp only [ArrVals.get, vs']
    all_goals first | rfl | exact hws2'_len.trans hws2_len.symm
  exact hK ws2' m' hws2'_len hperm' hlen' hm_m

public theorem viv_commit_prop_ign_call_wp {Γ : Env}
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp ignore_ref : BitVec 64} {τs : List Ty}
    {K : Tup Val [i64] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hm6 : M6Geom hp ext) (hb : DenseHdrBounds h) (hcap : VivCapBounds h)
    (hlen : ArrLensOk h vivCommitArrs vs) (hcw : CoreWitnessInv F0 F_cur h vs)
    (hdw : DenseWatchLargeOk h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) m',
      VivPropPost F0 F_cur hp h h' ext ext' vs vs' r →
      ArrLensOk h' vivCommitArrs vs' →
      (∀ a, a ∉ vivCommitArrs → vs' a = vs a) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivCommitArrs vs' ⋆ R) m' →
      wp Γ Q X (K (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_propagate_ignore"
      (Arg.var hp, Arg.imm ignore_ref, PUnit.unit) K) m := by
  have hm_c := viv_carve_xin vivPropSearchArrs_sub_commit vivCommitArrs_nodup (by decide) hm
  refine wp_call_of_spec _ _ (hPropIgn (hp, ignore_ref, PUnit.unit) m _ X ?_)
  have hlen_p := viv_arrLensOk_subset vivPropSearchArrs_sub_commit hlen
  refine ⟨F0, F_cur, ext, h, vs, _, hm6, hb, hcap, hlen_p, hcw, hdw, hnd, hdm, hm_c, ?_⟩
  intro r ext' h' vs' m' hpost _ hm'
  have hlen' := viv_arrLensOk_merge hpost.hdr.cfg hlen hpost.lens hpost.unowned
  have hun' := viv_unowned_mono vivPropSearchArrs_sub_commit hpost.unowned
  have hm_m := viv_merge_xin vivPropSearchArrs_sub_commit vivCommitArrs_nodup (by decide)
    hpost.hdr.cfg hpost.unowned hm'
  exact hK r ext' h' vs' m' hpost hlen' hun' hm_m

@[expose] public def vivCommitElimCLoopExpr (fl_ptr ar_ptr : Val i64) (cref old_sz : Val i32)
    (Js_out : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js => Blocks.cons (fun p_k =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
          args := (Arg.var p_k.fst, Arg.var old_sz, PUnit.unit) } fun p_cmp =>
      Expr.jnz (Arg.var p_cmp.fst)
        (Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var cref, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p_k.fst, PUnit.unit) } fun p_1 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.lshr i32,
             args := (Arg.var ld, Arg.imm 1, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var fl_ptr, Arg.var p.fst, PUnit.unit) } fun p_dst =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.lshr i32,
             args := (Arg.var ld, Arg.imm 1, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var fl_ptr, Arg.var p.fst, PUnit.unit) } fun p_src =>
         Expr.load i32 (Arg.var p_src.fst) fun ld_fl =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.or i32,
             args := (Arg.var ld_fl, Arg.imm 16, PUnit.unit) } fun p_or =>
         Expr.store (t := i32) (Arg.var p_or.fst) (Arg.var p_dst.fst)
           (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_k.fst, Arg.imm 1, PUnit.unit) } fun p_inc =>
            Expr.jump Js.fst (Arg.var p_inc.fst, PUnit.unit)))
        (Expr.jump Js_out PUnit.unit)) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))

public theorem viv_commit_elim_c_loop_wp {Γ : Env}
    {fl_ptr ar_ptr : BitVec 64} {cref old_sz : BitVec 32} {Js_out : Cont []}
    {ar fl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {mv : Nat}
    (hfl_len : fl.length = mv) (hmv_lt : mv < 2 * dimacsBound)
    (hbd_ar : cref.toNat + 3 + old_sz.toNat ≤ ar.length)
    (hbd_sz : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < ar.length,
      (ar[cref.toNat + 3 + k]'hk).toNat < 2 * mv)
    (hm : (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl ⋆ R) m)
    (hJ : ∀ fl' m',
      fl'.length = fl.length →
      (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl' ⋆ R) m' →
      Js_out PUnit.unit m') :
    wp Γ Q X (vivCommitElimCLoopExpr fl_ptr ar_ptr cref old_sz Js_out) m := by
  unfold vivCommitElimCLoopExpr
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (k, _) mc =>
    ∃ fl_c, k.toNat ≤ old_sz.toNat ∧ fl_c.length = fl.length ∧
      (array (t := i32) ar_ptr ar ⋆ array (t := i32) fl_ptr fl_c ⋆ R) mc
  refine wp_loop_inv Inv (fun (k, _) _ => old_sz.toNat - k.toNat) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨fl, Nat.zero_le _, rfl, hm⟩
  · intro Js (k, _) mc ⟨fl_c, hk_le, hfl_c, hmc⟩ hstep
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : k < old_sz := by assumption
          have hlt_n : k.toNat < old_sz.toNat := BitVec.lt_def.mp hlt
          have hidx_lt : cref.toNat + 3 + k.toNat < ar.length := by omega
          have hidx_ar : ((BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 k) *
              4#64).toNat / 4 = cref.toNat + 3 + k.toNat :=
            viv_commit_word_off2 cref k 3 (by omega)
          have hidx_ca : cref.toNat + k.toNat + 3 < ar.length := by omega
          have hlit_lt : (ar[cref.toNat + k.toNat + 3]'hidx_ca).toNat < 2 * mv := by
            simpa only [Nat.add_right_comm] using hlits k.toNat hlt_n hidx_lt
          have hvar_lt : ((ar[cref.toNat + k.toNat + 3]'hidx_ca) >>> 1#32).toNat < fl_c.length := by
            rw [hfl_c, hfl_len]
            have : (ar[cref.toNat + k.toNat + 3]'hidx_ca).toNat < 2 * mv := hlit_lt
            grind (instances := 0)
          have hidx_fl : (BitVec.setWidth 64 ((ar[cref.toNat + k.toNat + 3]'hidx_ca) >>> 1#32) *
              4#64).toNat / 4 = ((ar[cref.toNat + k.toNat + 3]'hidx_ca) >>> 1#32).toNat := by
            unfold dimacsBound at *; grind (instances := 0)
          have hsucc : (k + 1#32).toNat = k.toNat + 1 :=
            viv_commit_succ_toNat k (by have := old_sz.isLt; omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have _hh : (k + 1 : BitVec 32) = k + 1#32 := rfl
                rw [_hh, hsucc]; omega
            · ftactic =>
                rename_i m' pk pk_h _ hm'
                rw [pk_h] at hm'
                let idx_v := (ar[cref.toNat + k.toNat + 3]'hidx_ca).toNat / 2
                have hvar_lt' : idx_v < fl_c.length := by
                  rw [hfl_c, hfl_len]; omega
                let fl_n := fl_c.set idx_v ((fl_c[idx_v]'hvar_lt') ||| 16#32)
                refine ⟨fl_n, ?_, by simp [fl_n, hfl_c], by simpa only [sep_assoc] using hm'⟩
                have _hh : (k + 1 : BitVec 32) = k + 1#32 := rfl
                rw [_hh, hsucc]; omega
      · ftactic =>
          exact hJ fl_c mc hfl_c hmc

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
          vs2.arena = vs0.arena ∧ vs2.glue_used = vs0.glue_used ∧
          (∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a) ∧
          (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R) m2) ?_ ?_
      · intro J1 m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hdw2, har2, hgu2, hun2, hm2⟩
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
            exact hQ 20#64 h3 vs2 m' hcfg3 hb3 hlen3 hcw3
              (fun _ => viv_frameDecOk_of_curLevel_zero hl2) hnd3 (hdm2.trans hdm1)
              (hcv2.trans hcv1) (hal2.trans hal1) (hpr2.trans hpr1)
              (by change h2.fuel.toNat ≤ h0.fuel.toNat; rw [hfl2, hfl1]; exact Nat.le_refl _)
              (by change h2.cur_level.toNat ≤ h0.cur_level.toNat; rw [hl2]; exact Nat.zero_le _)
              (htl2.trans htl1) (hmcl2.trans hmcl1) (hext2.trans hext1) hdw3
              (by change arenaClauseRefs vs2.arena h2.arena_len.toNat = _
                  rw [har2, hal2, hal1])
              hun2 (by rw [hgu2]) (Or.inr (Or.inr rfl)) (fun _ => hunsat.2)
              (by simpa only [sep_assoc] using hm')
      · intro Js hJs
        refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb1 hlen1 hcw1 hm1 ?_
        intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hcl2 hdm2 hcv2 hal2 hpr2 hfl2 htl2 hmcl2 hext2 _
          hdw2 _ har2 _ hgu2 hun2 hm2
        exact hJs m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hcl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hdw2, har2, hgu2, hun2, hm2⟩

@[expose] public def vivCommitDecrElimExpr (hp ar_ptr : Val i64)
    (cref hdr0 old_sz_bv : Val i32) (Js_out : Cont []) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32,
      args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
      args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Js_out PUnit.unit) Blocks.nil) fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 496, PUnit.unit) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
          args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var hp, Arg.imm 496, PUnit.unit) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var ld, Arg.imm 1, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var hp, Arg.imm 496, PUnit.unit) } fun p_1 =>
         Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst)
           (Expr.jump Js.fst PUnit.unit))
        (Expr.jump Js.fst PUnit.unit))
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 800, PUnit.unit) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld_fl =>
        vivCommitElimCLoopExpr ld_fl ar_ptr cref old_sz_bv Js_out) Blocks.nil)
      fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 488, PUnit.unit) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
          args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var hp, Arg.imm 488, PUnit.unit) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var ld, Arg.imm 1, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var hp, Arg.imm 488, PUnit.unit) } fun p_1 =>
         Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst)
           (Expr.jump Js.fst PUnit.unit))
        (Expr.jump Js.fst PUnit.unit))

public theorem viv_commit_decr_elim_wp {Γ : Env}
    {hp ar_ptr : BitVec 64} {cref hdr0 old_sz_bv : BitVec 32} {Js_out : Cont []}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr)
    (hbd_ar : cref.toNat + 3 + old_sz_bv.toNat ≤ vs.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz_bv.toNat, ∀ hk : cref.toNat + 3 + k < vs.arena.length,
      (vs.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hJ : ∀ (ni nr : BitVec 64) (fl' : List (BitVec 32)) m',
      fl'.length = h.max_vars.toNat →
      (Eq (((h.set_num_irred ni).set_num_redundant nr).At hp) ⋆
        ArrSet ((h.set_num_irred ni).set_num_redundant nr) vivCommitArrs
          { vs with flags := fl' } ⋆ R) m' →
      Js_out PUnit.unit m') :
    wp Γ Q X (vivCommitDecrElimExpr hp ar_ptr cref hdr0 old_sz_bv Js_out) m := by
  unfold vivCommitDecrElimExpr
  rw [← har_ptr]
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hni_id : h.set_num_irred h.num_irred = h := by cases h; rfl
  have hnr_id : h.set_num_redundant h.num_redundant = h := by cases h; rfl
  have hnr_nir : ∀ ni, (h.set_num_irred ni).set_num_redundant h.num_redundant =
      h.set_num_irred ni := fun ni => by cases h; rfl
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun mr => ∃ nr : BitVec 64,
          (Eq ((h.set_num_redundant nr).At hp) ⋆
            ArrSet (h.set_num_redundant nr) vivCommitArrs vs ⋆ R) mr) ?_ ?_
        · intro _ mr ⟨nr, hmr⟩
          rw [Blocks.get_here]
          have hvs_id : { vs with flags := vs.flags } = vs := by cases vs; rfl
          have hnr_eq : (h.set_num_irred h.num_irred).set_num_redundant nr =
              h.set_num_redundant nr := by rw [hni_id]
          rw [← hnr_eq, ← hvs_id] at hmr
          exact hJ h.num_irred nr vs.flags mr hfl_len hmr
        · intro _ hJr
          have hms : (Eq (h.At hp) ⋆ (ArrSet h vivCommitArrs vs ⋆ R)) m := by
            simpa only [sep_assoc] using hm
          clear hm
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i mr hmr
                rw [ArrSet.congr_hdr (h := h) (h' := h.set_num_redundant (h.num_redundant - 1#64))
                  rfl] at hmr
                exact ⟨h.num_redundant - 1#64, by simpa only [sep_assoc] using hmr⟩
            · ftactic =>
                exact ⟨h.num_redundant, by rw [hnr_id]; simpa only [sep_assoc] using hms⟩
    · ftactic =>
        refine wp_join0 (fun mj => ∃ ni : BitVec 64,
          (Eq ((h.set_num_irred ni).At hp) ⋆
            ArrSet (h.set_num_irred ni) vivCommitArrs vs ⋆ R) mj) ?_ ?_
        · intro _ mj ⟨ni, hmj⟩
          rw [Blocks.get_here]
          let h_ni := h.set_num_irred ni
          have hmj_s : (Eq (h_ni.At hp) ⋆ (ArrSet h_ni vivCommitArrs vs ⋆ R)) mj := by
            simpa only [sep_assoc] using hmj
          clear hmj
          sym =>
            fsteps_nogrp
            ftactic =>
              have hmj_c : (array (t := i32) h.arena vs.arena ⋆
                  array (t := i32) h_ni.flags vs.flags ⋆
                  (Eq (h_ni.At hp) ⋆ ArrSet h_ni vivCommitArenaFlagsRem vs ⋆ R)) mj := by
                have h1 := viv_commit_carve_arena_flags (by simpa only [sep_assoc] using hmj_s)
                framecalc using h1
              clear hmj_s
              refine viv_commit_elim_c_loop_wp hfl_len hb.max_vars_lt hbd_ar hbd_sz hlits hmj_c ?_
              intro fl' m' hfl' hm'
              let vs' := { vs with flags := fl' }
              have hrem : ArrSet h_ni vivCommitArenaFlagsRem vs =
                  ArrSet h_ni vivCommitArenaFlagsRem vs' := by
                refine ArrSet.congr_vals fun a ha => ?_
                have hne : a ≠ .flags := fun heq => by
                  subst heq; simp [vivCommitArenaFlagsRem] at ha
                cases a <;> first | exact False.elim (hne rfl) | rfl
              rw [hrem] at hm'
              have hm_m := viv_commit_merge_arena_flags (h := h_ni) (vs := vs')
                (by change (Eq (h_ni.At hp) ⋆ array (t := i32) h_ni.arena vs'.arena ⋆
                      array (t := i32) h_ni.flags vs'.flags ⋆
                      ArrSet h_ni vivCommitArenaFlagsRem vs' ⋆ R) m'
                    framecalc using hm')
              dsimp only [h_ni] at hm_m
              rw [← hnr_nir ni] at hm_m
              exact hJ ni h.num_redundant fl' m' (hfl'.trans hfl_len) hm_m
        · intro _ hJni
          have hms : (Eq (h.At hp) ⋆ (ArrSet h vivCommitArrs vs ⋆ R)) m := by
            simpa only [sep_assoc] using hm
          clear hm
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i mj hmj
                rw [ArrSet.congr_hdr (h := h) (h' := h.set_num_irred (h.num_irred - 1#64))
                  rfl] at hmj
                exact ⟨h.num_irred - 1#64, by simpa only [sep_assoc] using hmj⟩
            · ftactic =>
                exact ⟨h.num_irred, by rw [hni_id]; simpa only [sep_assoc] using hms⟩

public theorem viv_commit_nsz12_tail_wp {Γ : Env}
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp br : BitVec 64} {olen : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ext0 : List (BitVec 64)}
    {h0 h5 : FullHdr} {vs0 vs5 : ArrVals}
    {R : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm6 : M6Geom hp ext0) (hb5 : DenseHdrBounds h5) (hcap5 : VivCapBounds h5)
    (hlen5 : ArrLensOk h5 vivCommitArrs vs5)
    (hcw5 : CoreWitnessInv F0 F_cur h5 vs5) (hnd5 : ArenaVarsNodup h5.arena_len.toNat vs5.arena)
    (hcfg05 : h0.CfgEq h5) (hl5 : h5.cur_level = 0#64) (hdm5 : h5.dense_mode = 0#64)
    (hcv5 : h5.cur_vars = h0.cur_vars) (hal5 : h5.arena_len = h0.arena_len)
    (hpr5 : h5.probing = h0.probing) (hfl5 : h5.fuel = h0.fuel)
    (htl5 : h5.tmp_len = h0.tmp_len) (hmcl5 : h5.min_clr_len = h0.min_clr_len)
    (hext5 : h5.extend_len = h0.extend_len)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5)
    (hrefs5 : arenaClauseRefs vs5.arena h5.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs0 a)
    (hgu5 : vs5.glue_used[23]? = vs0.glue_used[23]?)
    (hbr20 : olen ≠ 1#32 → br = 20#64 → F0.Unsat)
    (hQ : ∀ r ext' h' vs' m', VivCommitExtPostCond F0 F_cur ext0 h0 vs0 hp R Q r ext' h' vs' m')
    (hm5 : (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h5 vivCommitArrs vs5 ⋆ R) m5) :
    wp Γ Q X
      (Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
           args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_propagate_ignore"
            (Arg.var hp, Arg.imm 4294967295, PUnit.unit) fun p_up =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p_up.fst, Arg.imm 1, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1024, PUnit.unit) } fun p =>
             Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, PUnit.unit)))
            (Expr.let_
               { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                 args := (Arg.var p_up.fst, Arg.imm 2, PUnit.unit) } fun p_2 =>
             Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
               (Expr.ret (Arg.imm 1, PUnit.unit))))
         (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var br, Arg.imm 20, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
            (Expr.let_
               { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                 args := (Arg.var br, Arg.imm 2, PUnit.unit) } fun p_2 =>
             Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
               (Expr.ret (Arg.imm 1, PUnit.unit))))) m5 := by
  have hfl5_le : h5.fuel.toNat ≤ h0.fuel.toNat := by rw [hfl5]; exact Nat.le_refl _
  have hcl5_le : h5.cur_level.toNat ≤ h0.cur_level.toNat := by rw [hl5]; exact Nat.zero_le _
  have hex_id : M6ExtInitOk ext0 → M6ExtInitOk ext0 ∧ Tiers.M6ExtW2bPres ext0 ext0 :=
    fun h => ⟨h, fun _ _ _ => rfl⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine viv_commit_prop_ign_call_wp hPropIgn hm6 hb5 hcap5 hlen5 hcw5 (hdw5 hdw0) hnd5 hdm5
          hm5 ?_
        intro up ext' h6 vs6 m6 hpost hlen6 hun6 hm6'
        have hcfg06 : h0.CfgEq h6 := FullHdr.CfgEq.trans hcfg05 hpost.hdr.cfg
        have hnd6 : ArenaVarsNodup h6.arena_len.toNat vs6.arena := hpost.nodup_pres hnd5
        have hdm6 : h6.dense_mode = 0#64 := hpost.dense_mode.trans hdm5
        have hcv6 : h6.cur_vars = h0.cur_vars := hpost.hdr.cur_vars.trans hcv5
        have hal6 : h6.arena_len = h0.arena_len := hpost.arena_len.trans hal5
        have hpr6 : h6.probing = h0.probing := hpost.probing.trans hpr5
        have hfl6 : h6.fuel.toNat ≤ h0.fuel.toNat := by rw [← hfl5]; exact hpost.fuel_le
        have hl6 : h6.cur_level = 0#64 := hpost.cur_level.trans hl5
        have hcl6 : h6.cur_level.toNat ≤ h0.cur_level.toNat := by rw [hl6]; exact Nat.zero_le _
        have htl6 : h6.tmp_len = h0.tmp_len := hpost.hdr.tmp_len.trans htl5
        have hmcl6 : h6.min_clr_len = h0.min_clr_len := hpost.hdr.min_clr_len.trans hmcl5
        have hext6 : h6.extend_len = h0.extend_len := hpost.hdr.extend_len.trans hext5
        have hdw6 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h6 vs6 :=
          fun hdw => hpost.watch_ok (hdw5 hdw)
        have hrefs6 : arenaClauseRefs vs6.arena h6.arena_len.toNat =
            arenaClauseRefs vs0.arena h0.arena_len.toNat := by
          rw [hpost.arena_len]; exact hpost.arena_perm.1.trans hrefs5
        have hun06 : ∀ a, a ∉ vivCommitArrs → vs6 a = vs0 a := viv_unowned_trans hun5 hun6
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m7 hm7
              have hup1 : up = 1#64 := by assumption
              let h7 := h6.set_inconsistent 1#64
              have hcfg67 : h6.CfgEq h7 := by rfl
              have hb7 : DenseHdrBounds h7 :=
                viv_denseHdrBounds_of_same hpost.bounds rfl rfl rfl rfl rfl rfl rfl rfl
              have hlen7 : ArrLensOk h7 vivCommitArrs vs6 := viv_arrLensOk_set_meta hlen6 hcfg67
              have hunsat_cur : (cnfOfClauses F_cur).Unsat :=
                (viv_unsat_of_conflict_lvl0 hpost.core hl6 (hpost.on_1 hup1).2).1
              have hcw7 : CoreWitnessInv F0 F_cur h7 vs6 :=
                Forward.coreWitnessInv_congr hpost.core rfl rfl rfl rfl rfl rfl
                  (fun _ => hunsat_cur) rfl rfl rfl rfl rfl rfl rfl rfl rfl
              have hdw7 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h7 vs6 := fun hdw =>
                viv_denseWatchLargeOk_of_arenaKeep (hdw6 hdw) rfl rfl rfl (fun ho => ho)
                  rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
              rw [ArrSet.congr_hdr (h := h6) (h' := h7) rfl] at hm7
              exact hQ 20#64 ext' h7 vs6 m7 (FullHdr.CfgEq.trans hcfg06 hcfg67)
                hpost.m6 hpost.ext_rel
                hb7 hlen7 hcw7 (fun _ => viv_frameDecOk_of_curLevel_zero hl6) hnd6 hdm6 hcv6 hal6
                hpr6 hfl6 hcl6 htl6 hmcl6 hext6 hdw7 hrefs6 hun06 (hpost.glue_used_23_eq.trans hgu5)
                (Or.inr (Or.inr rfl)) (fun _ => hpost.on_1_root hup1 hl5)
                (by framecalc using hm7)
          · ftactic =>
              exact hQ 2#64 ext' h6 vs6 m6 hcfg06 hpost.m6 hpost.ext_rel hpost.bounds hlen6
                hpost.core (fun _ => viv_frameDecOk_of_curLevel_zero hl6) hnd6 hdm6 hcv6 hal6
                hpr6 hfl6 hcl6 htl6 hmcl6 hext6 hdw6 hrefs6 hun06 (hpost.glue_used_23_eq.trans hgu5)
                (Or.inr (Or.inl rfl)) (fun h20 => False.elim (by cases h20)) hm6'
          · ftactic =>
              exact hQ 1#64 ext' h6 vs6 m6 hcfg06 hpost.m6 hpost.ext_rel hpost.bounds hlen6
                hpost.core (fun _ => viv_frameDecOk_of_curLevel_zero hl6) hnd6 hdm6 hcv6 hal6
                hpr6 hfl6 hcl6 htl6 hmcl6 hext6 hdw6 hrefs6 hun06 (hpost.glue_used_23_eq.trans hgu5)
                (Or.inl rfl) (fun h20 => False.elim (by cases h20)) hm6'
    · ftactic =>
        have hne1 : olen ≠ 1#32 := by assumption
        have hbr_eq : br = 20#64 := by assumption
        exact hQ 20#64 ext0 h5 vs5 m5 hcfg05 hm6 hex_id hb5 hlen5 hcw5
          (fun _ => viv_frameDecOk_of_curLevel_zero hl5) hnd5 hdm5
          hcv5 hal5 hpr5 hfl5_le hcl5_le htl5 hmcl5 hext5 hdw5 hrefs5 hun5 hgu5
          (Or.inr (Or.inr rfl)) (fun _ => hbr20 hne1 hbr_eq) hm5
    · ftactic =>
        exact hQ 2#64 ext0 h5 vs5 m5 hcfg05 hm6 hex_id hb5 hlen5 hcw5
          (fun _ => viv_frameDecOk_of_curLevel_zero hl5) hnd5 hdm5
          hcv5 hal5 hpr5 hfl5_le hcl5_le htl5 hmcl5 hext5 hdw5 hrefs5 hun5 hgu5
          (Or.inr (Or.inl rfl)) (fun h20 => False.elim (by cases h20)) hm5
    · ftactic =>
        exact hQ 1#64 ext0 h5 vs5 m5 hcfg05 hm6 hex_id hb5 hlen5 hcw5
          (fun _ => viv_frameDecOk_of_curLevel_zero hl5) hnd5 hdm5
          hcv5 hal5 hpr5 hfl5_le hcl5_le htl5 hmcl5 hext5 hdw5 hrefs5 hun5 hgu5
          (Or.inl rfl) (fun h20 => False.elim (by cases h20)) hm5

@[expose] public def vivCommitNsz12Expr (hp ar_ptr ws2_ptr : Val i64)
    (cref olen hdr0 old_sz_bv : Val i32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p_br =>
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
                     (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_propagate_ignore"
                        (Arg.var hp, Arg.imm 4294967295, PUnit.unit) fun p_up =>
                      Expr.let_
                        { sig := [i64, i64],
                          code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                          args := (Arg.var p_up.fst, Arg.imm 1, PUnit.unit) } fun p_1 =>
                      Expr.jnz (Arg.var p_1.fst)
                        (Expr.let_
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var hp, Arg.imm 1024, PUnit.unit) } fun p =>
                         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                           (Expr.ret (Arg.imm 20, PUnit.unit)))
                        (Expr.let_
                           { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                             args := (Arg.var p_up.fst, Arg.imm 2, PUnit.unit) } fun p_2 =>
                         Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
                           (Expr.ret (Arg.imm 1, PUnit.unit))))
                     (Expr.let_
                        { sig := [i64, i64],
                          code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                          args := (Arg.var p_br.fst, Arg.imm 20, PUnit.unit) } fun p_1 =>
                      Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
                        (Expr.let_
                           { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                             args := (Arg.var p_br.fst, Arg.imm 2, PUnit.unit) } fun p_2 =>
                         Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
                           (Expr.ret (Arg.imm 1, PUnit.unit))))) Blocks.nil)
                 fun Js => vivCommitDecrElimExpr hp ar_ptr cref hdr0 old_sz_bv Js.fst)))
          Blocks.nil)
        fun Js_br =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
            args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
        Expr.jnz (Arg.var p.fst)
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
           Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
             (Arg.var hp, Arg.var ld, PUnit.unit) fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 1032, PUnit.unit) } fun p =>
              Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                (Expr.jump Js_br.fst (Arg.imm 0, PUnit.unit)))
             (Expr.ret (Arg.imm 20, PUnit.unit)))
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
           Expr.jump Js_br.fst (Arg.var p.fst, PUnit.unit))) Blocks.nil)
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
      (Expr.jump Js.fst PUnit.unit)

public theorem viv_commit_nsz12_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ext0 : List (BitVec 64)}
    {h0 h1 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm6 : M6Geom hp ext0) (hb1 : DenseHdrBounds h1) (hcap1 : VivCapBounds h1)
    (hlen1 : ArrLensOk h1 vivCommitArrs vs0)
    (hcw1 : CoreWitnessInv F0 F_cur h1 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg01 : h0.CfgEq h1) (hdm1 : h1.dense_mode = 0#64)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (hpr1 : h1.probing = h0.probing) (hfl1 : h1.fuel = h0.fuel)
    (htl1 : h1.tmp_len = h0.tmp_len) (hmcl1 : h1.min_clr_len = h0.min_clr_len)
    (hext1 : h1.extend_len = h0.extend_len) (_hoom1 : h1.oom = 0#64)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hdw1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h1 vs0)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (har_ptr : h1.arena = ar_ptr) (hws2_ptr : h1.work_stk2 = ws2_ptr)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcref_lt : cref.toNat < vs0.arena.length) (hhdr0 : hdr0 = vs0.arena[cref.toNat]'hcref_lt)
    (hszo : old_sz_bv.toNat = arenaClauseSize vs0.arena cref.toNat)
    (hbd_ar : cref.toNat + 3 + old_sz_bv.toNat ≤ vs0.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (holen_pos : 0 < olen.toNat) (holen_le2 : olen.toNat ≤ 2)
    (hlits_lt : ∀ i < olen.toNat, (vs0.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs0.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r ext' h' vs' m', VivCommitExtPostCond F0 F_cur ext0 h0 vs0 hp R Q r ext' h' vs' m')
    (hm1 : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R) m1) :
    wp Γ Q X (vivCommitNsz12Expr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) m1 := by
  unfold vivCommitNsz12Expr
  rw [← har_ptr, ← hws2_ptr]
  let R_ext := array64 (hp - 2304#64) ext0 ⋆ R
  have hm1_e : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R_ext) m1 := by
    dsimp only [R_ext]; framecalc
  clear hm1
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
          vs2.arena = vs0.arena ∧ vs2.work_stk2 = vs0.work_stk2 ∧ vs2.glue_used = vs0.glue_used ∧
          (∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a) ∧
          (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R_ext) m2) ?_ ?_
      · intro _ m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hgu2, hun2, hm2⟩
        rw [Blocks.get_here]
        refine wp_join_group (ts := [i64]) (fun (br, _) m3 =>
          ∃ (h3 : FullHdr) (vs3 : ArrVals),
            h2.CfgEq h3 ∧ DenseHdrBounds h3 ∧ ArrLensOk h3 vivCommitArrs vs3 ∧
            CoreWitnessInv F0 F_cur h3 vs3 ∧ h3.cur_level = 0#64 ∧
            h3.dense_mode = 0#64 ∧ h3.cur_vars = h2.cur_vars ∧
            h3.arena_len = h2.arena_len ∧ h3.probing = h2.probing ∧ h3.fuel = h2.fuel ∧
            h3.tmp_len = h2.tmp_len ∧ h3.min_clr_len = h2.min_clr_len ∧
            h3.extend_len = h2.extend_len ∧
            (DenseWatchLargeOk h2 vs2 → DenseWatchLargeOk h3 vs3) ∧
            vs3.arena = vs0.arena ∧ vs3.glue_used[23]? = vs0.glue_used[23]? ∧
            (∀ a, a ∉ vivCommitArrs → vs3 a = vs2 a) ∧
            (olen ≠ 1#32 → br = 20#64 → F0.Unsat) ∧
            (Eq (h3.At hp) ⋆ ArrSet h3 vivCommitArrs vs3 ⋆ R_ext) m3) ?_ ?_
        · intro _ (br, _) m3 ⟨h3, vs3, hcfg23, hb3, hlen3, hcw3, hl3, hdm3, hcv3, hal3,
            hpr3, hfl3, htl3, hmcl3, hext3, hdw3, har3, hgu3, hun3, hbr20, hm3⟩
          rw [Blocks.get_here]
          have hcfg13 : h1.CfgEq h3 := FullHdr.CfgEq.trans hcfg12 hcfg23
          have har13 : h3.arena = h1.arena := congrArg (·.arena) hcfg13
          rw [← har13]
          have hm3_a := viv_commit_carve_arena hm3
          clear hm3
          have hidx0 : ((BitVec.setWidth 64 cref) * 4#64).toNat / 4 = cref.toNat := by
            simpa using viv_commit_word_off cref 0 (by omega)
          have hcref3_lt : cref.toNat < vs3.arena.length := by rw [har3]; exact hcref_lt
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pk pk_h _ _ m4 hm4
              clear hm3_a
              have href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat := by
                rw [har3, hal3, hal2, hal1]; exact href0
              have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
                rw [har3, hal3, hal2, hal1]; exact hnd0
              have hmg_ar := viv_simplify_nsz1_or_2_arena hb3
                (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3.arena
                hnd3 href3 rfl (fun _ _ => rfl)
              let ag' := h3.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
              let ar_g := vs3.arena.set cref.toNat (arenaHdr vs3.arena cref.toNat ||| 524288#32)
              have hpk_eq : pk = ar_g := by
                rw [pk_h, hhdr0]; congr 1
                unfold arenaHdr
                rw [har3, List.getElem?_eq_getElem hcref_lt, Option.getD_some]
              let h4 := h3.set_arena_garbage ag'
              let vs4 := { vs3 with arena := ar_g }
              have hm4' : (Eq (h4.At hp) ⋆ ArrSet h4 vivCommitArrs vs4 ⋆ R_ext) m4 := by
                rw [hpk_eq] at hm4
                have hrem : ArrSet h3 vivCommitArenaRem vs3 = ArrSet h4 vivCommitArenaRem vs4 := by
                  rw [ArrSet.congr_hdr (h := h3) (h' := h4) rfl]
                  refine ArrSet.congr_vals fun a ha => ?_
                  have hne : a ≠ .arena := fun h => by subst h; simp [vivCommitArenaRem] at ha
                  cases a <;> first | exact False.elim (hne rfl) | rfl
                rw [hrem] at hm4
                exact viv_commit_merge_arena (h := h4) (vs := vs4) (by framecalc)
              have hlen4 : ArrLensOk h4 vivCommitArrs vs4 := by
                refine viv_arrLensOk_with_tag (viv_arrLensOk_set_meta hlen3 (by rfl)) fun a _ => ?_
                cases a <;> simp only [ArrVals.get, vs4, ar_g]
                all_goals first | rfl | exact List.length_set
              have hb4 : DenseHdrBounds h4 :=
                viv_denseHdrBounds_of_same hb3 rfl rfl rfl rfl rfl rfl rfl rfl
              have hbd_ar4 : cref.toNat + 3 + old_sz_bv.toNat ≤ vs4.arena.length := by
                change cref.toNat + 3 + old_sz_bv.toNat ≤ ar_g.length
                simp only [ar_g, List.length_set, har3]; exact hbd_ar
              have hlits4 : ∀ k < old_sz_bv.toNat, ∀ hk : cref.toNat + 3 + k < vs4.arena.length,
                  (vs4.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h4.max_vars.toNat := by
                intro k hk_l hk_ar
                have hne : cref.toNat ≠ cref.toNat + 3 + k := by omega
                have hget_eq : vs4.arena[cref.toNat + 3 + k]'hk_ar =
                    vs3.arena[cref.toNat + 3 + k]'(by simpa [vs4, ar_g] using hk_ar) := by
                  change ar_g[cref.toNat + 3 + k]'hk_ar = _
                  exact List.getElem_set_ne hne _
                rw [hget_eq]
                have hwf3 := hcw3.arena.refs_wf cref.toNat href3
                have hbd3 : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤
                    vs3.arena.length := by
                  have hle3 := hb3.arena_len_le
                  have hcap3 : vs3.arena.length = h3.arena_cap.toNat := hlen3 .arena (by decide)
                  exact Nat.le_trans hwf3.2.2.1 (Nat.le_trans hwf3.2.2.2.1 (by omega))
                have hsz3 : old_sz_bv.toNat = arenaClauseSize vs3.arena cref.toNat := by
                  rw [har3]; exact hszo
                have hlt_cv :
                    (vs3.arena[cref.toNat + 3 + k]'(by simpa [vs4, ar_g] using hk_ar)).toNat <
                    2 * h3.cur_vars.toNat := by
                  refine hcw3.arena.lits_lt cref.toNat href3 (by rw [har3]; exact hgarb0) _
                    ((arenaClauseLits_mem_iff hbd3).mpr ⟨k, by omega, ?_⟩)
                  rw [List.getElem?_eq_getElem (by simpa [vs4, ar_g] using hk_ar)]; rfl
                have := hb3.cur_vars_le
                change _ < 2 * h3.max_vars.toNat; omega
              refine wp_join0 (fun m5 =>
                ∃ (ni nr : BitVec 64) (fl' : List (BitVec 32)),
                  fl'.length = h4.max_vars.toNat ∧
                  let h5 := (h4.set_num_irred ni).set_num_redundant nr
                  let vs5 := { vs4 with flags := fl' }
                  (Eq (h5.At hp) ⋆ ArrSet h5 vivCommitArrs vs5 ⋆ R_ext) m5) ?_ ?_
              · intro _ m5 ⟨ni, nr, fl', hfl', hm5'⟩
                rw [Blocks.get_here]
                clear hm4'
                let h5 := (h4.set_num_irred ni).set_num_redundant nr
                let vs5 := { vs4 with flags := fl' }
                have hsrch_g := viv_simplify_nsz1_or_2_srch hb3
                  (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3.arena hnd3
                  hcw3.srch_ok href3 rfl (fun _ _ => rfl)
                have hcw5_s := viv_simplify_nsz1_cw_garb (ag' := ag') (ni := ni) (nr := nr)
                  hb3 (viv_arrLensOk_subset vivSimplifyArrs_sub_commit hlen3) hcw3 hl3 hdm3
                  hmg_ar hsrch_g
                have hcfg35 : h3.CfgEq h5 := rfl
                have hcfg05 : h0.CfgEq h5 :=
                  FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg01 hcfg13) hcfg35
                have hcap5 : VivCapBounds h5 :=
                  viv_commit_capBounds_of_cfgEq (FullHdr.CfgEq.trans hcfg13 hcfg35) hcap1
                have hlen5 : ArrLensOk h5 vivCommitArrs vs5 := by
                  refine viv_arrLensOk_with_tag
                    (viv_arrLensOk_set_meta hlen4 (by rfl)) fun a _ => ?_
                  cases a <;> simp only [ArrVals.get, vs5]
                  all_goals first | rfl | (
                    have h1 := hlen4 .flags (by decide)
                    simp only [ArrVals.get, expectedArrLen] at h1
                    exact hfl'.trans h1.symm)
                have hcw5 : CoreWitnessInv F0 F_cur h5 vs5 :=
                  Forward.coreWitnessInv_congr hcw5_s.2.2.1 rfl rfl rfl rfl rfl rfl
                    (fun hinc => hcw5_s.2.2.1.inconsistent_sound hinc)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl
                have hnd5 : ArenaVarsNodup h5.arena_len.toNat vs5.arena := hcw5_s.2.2.2
                have hb5 := hcw5_s.1
                have hrefs5 : arenaClauseRefs vs5.arena h5.arena_len.toNat =
                    arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                  change arenaClauseRefs ar_g h3.arena_len.toNat = _
                  rw [hmg_ar.1, har3, hal3, hal2, hal1]
                have hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs0 a := fun a ha => by
                  have h53 : vs5 a = vs3 a := by
                    cases a <;> first | rfl | exact absurd (by decide) ha
                  exact (h53.trans (hun3 a ha)).trans (hun2 a ha)
                have hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5 := by
                  intro hdw0'
                  have hdw3' := hdw3 (hdw2 (hdw1 hdw0'))
                  have h19 : ((arenaHdr vs3.arena cref.toNat ||| 524288#32) &&& 0x00080000#32) ≠
                      0#32 := fun h0 => by have hg := congrArg (·.getLsbD 19) h0; simp at hg
                  have hgarb_c : arenaClauseGarb ar_g cref.toNat = true := by
                    unfold arenaClauseGarb arenaHdr; dsimp only [ar_g]
                    rw [List.getElem?_set_self hcref3_lt, Option.getD_some]
                    exact bne_iff_ne.mpr h19
                  refine viv_denseWatchLargeOk_markGarb_gen hdw3' rfl rfl rfl (fun ho => ho)
                    hmg_ar.1 (fun _ _ => List.Sublist.refl _) hgarb_c (fun r hr hne => ?_)
                  have hwf_r := hcw3.arena.refs_wf r hr
                  have hwf_c := hcw3.arena.refs_wf cref.toNat href3
                  have hdisj := Forward.arenaRefs_disjoint hr href3 hne
                  have hno_r := hwf_r.2.2.1; have hno_c := hwf_c.2.2.1
                  have hsz_r : 2 ≤ arenaClauseSize vs3.arena r := by have := hwf_r.2.1; omega
                  have hsz_c : 2 ≤ arenaClauseSize vs3.arena cref.toNat := by
                    have := hwf_c.2.1; omega
                  have hdisj_lt : r + 5 ≤ cref.toNat ∨ cref.toNat + 5 ≤ r := by
                    rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
                  have har_r : ∀ k, r ≤ k → k < r + 5 → ar_g[k]? = vs3.arena[k]? :=
                    fun k hk1 hk2 => List.getElem?_set_ne (by rcases hdisj_lt with h | h <;> omega)
                  exact ⟨by unfold arenaClauseGarb arenaHdr; dsimp only [vs5, vs4]
                            exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                              (har_r r (Nat.le_refl _) (by omega)),
                    by dsimp only [vs5, vs4]; rw [har_r (r + 3) (by omega) (by omega)],
                    by dsimp only [vs5, vs4]; rw [har_r (r + 4) (by omega) (by omega)]⟩
                have hm5_ext : (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
                    ArrSet h5 vivCommitArrs vs5 ⋆ R) m5 := by
                  dsimp only [R_ext] at hm5'; framecalc
                exact viv_commit_nsz12_tail_wp hPropIgn hm6 hb5 hcap5 hlen5 hcw5 hnd5 hcfg05
                  hl3 hdm3 (hcv3.trans (hcv2.trans hcv1)) (hal3.trans (hal2.trans hal1))
                  (hpr3.trans (hpr2.trans hpr1)) (hfl3.trans (hfl2.trans hfl1))
                  (htl3.trans (htl2.trans htl1)) (hmcl3.trans (hmcl2.trans hmcl1))
                  (hext3.trans (hext2.trans hext1)) hdw0 hdw5 hrefs5 hun5 hgu3 hbr20 hQ hm5_ext
              · intro Js_d hJs_d
                refine viv_commit_decr_elim_wp hb4 hlen4 (by rfl) hbd_ar4 hbd_sz hlits4 hm4' ?_
                intro ni nr fl' m5 hfl' hm5
                exact hJs_d m5 ⟨ni, nr, fl', hfl', hm5⟩
        · intro Js_br hJs_br
          have hws2_len : vs2.work_stk2.length = 2 * h2.max_vars.toNat :=
            hlen2 .work_stk2 (by decide)
          have hws2_0lt : 0 < vs2.work_stk2.length := by
            have := hb2.cur_vars_le
            have hcv2_n : h2.cur_vars.toNat = h0.cur_vars.toNat :=
              congrArg BitVec.toNat (hcv2.trans hcv1)
            have := hlits_lt 0 holen_pos; omega
          have h2ws2 : h2.work_stk2 = h1.work_stk2 := congrArg (·.work_stk2) hcfg12
          rw [← h2ws2]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hc1 : olen = 1#32 := by assumption
                have hc1_n : olen.toNat = 1 := by rw [hc1]; rfl
                have hcarve_w := ArrSet.carve (h := h2) (as := vivCommitArrs) (vs := vs2)
                  [.work_stk2] (by decide) vivCommitArrs_nodup (by decide)
                have hm2_w : (Eq (h2.At hp) ⋆ array (t := i32) h2.work_stk2 vs2.work_stk2 ⋆
                    ArrSet h2 (vivCommitArrs.filter (· ∉ [.work_stk2])) vs2 ⋆ R_ext) m2 := by
                  rw [hcarve_w] at hm2
                  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm2
                clear hm2
                have hs0 : (BitVec.signExtend 64 (0#32) * 4#64).toNat / 4 = 0 := by decide
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hm2_m : (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R_ext) m2 := by
                      rw [hcarve_w]
                      simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm2_w
                    clear hm2_w
                    let u0 := vs2.work_stk2[0]'hws2_0lt
                    have hu0_lt : u0.toNat < 2 * h2.cur_vars.toNat := by
                      have := hlits_lt 0 holen_pos
                      rw [← hws2, List.getElem?_eq_getElem hws2_0lt, Option.getD_some] at this
                      rw [hcv2, hcv1]; exact this
                    have hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
                      have h1t : (vs0.work_stk2.take olen.toNat).map BitVec.toNat = [u0.toNat] := by
                        rw [hc1_n, ← hws2]
                        cases hw : vs2.work_stk2 with
                        | nil => simp [hw] at hws2_0lt
                        | cons a tl => simp [u0, hw]
                      rwa [h1t] at hent
                    refine viv_assign_unit_call_wp hUnit vivCommitArrs_nodup (by decide)
                      hb2 hlen2 hcw2 hl2 hu0_lt hent1 hm2_m ?_
                    intro ok h3 vs3 m3 hcfg23 hb3 hlen3 hcw3 hl3 hdm3 hcv3 hal3 hpr3 hfl3
                      htl3 hmcl3 hext3 _ hdw3 _ har3 hgu3 hun3 hfalse3 hm3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m3' hm3'
                          let h3' := h3.set_iterating 1#64
                          have hcfg3' : h3.CfgEq h3' := by rfl
                          have hb3' : DenseHdrBounds h3' :=
                            viv_denseHdrBounds_of_same hb3 rfl rfl rfl rfl rfl rfl rfl rfl
                          have hlen3' := viv_arrLensOk_set_meta hlen3 hcfg3'
                          have hcw3' : CoreWitnessInv F0 F_cur h3' vs3 :=
                            Forward.coreWitnessInv_congr hcw3 rfl rfl rfl rfl rfl rfl
                              (fun hinc => hcw3.inconsistent_sound hinc)
                              rfl rfl rfl rfl rfl rfl rfl rfl rfl
                          have hdw3' : DenseWatchLargeOk h2 vs2 → DenseWatchLargeOk h3' vs3 :=
                            fun hd => viv_denseWatchLargeOk_of_arenaKeep (hdw3 hd) rfl rfl rfl
                              (fun ho => ho) rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
                          rw [ArrSet.congr_hdr (h := h3) (h' := h3') rfl] at hm3'
                          exact ⟨h3', vs3, FullHdr.CfgEq.trans hcfg23 hcfg3', hb3', hlen3',
                            hcw3', hl3,
                            hdm3.trans (hdm2.trans hdm1), hcv3, hal3, hpr3, hfl3, htl3, hmcl3,
                            hext3, hdw3', har3.trans har2, by rw [hgu3, hgu2], hun3,
                            fun hne => False.elim (hne hc1), by framecalc using hm3'⟩
                      · ftactic =>
                          have hokf : ok = false := by assumption
                          have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
                            rw [har3, har2, hal3, hal2, hal1]; exact hnd0
                          have hm3_ext : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
                              ArrSet h3 vivCommitArrs vs3 ⋆ R) m3 := by
                            dsimp only [R_ext] at hm3; framecalc using hm3
                          exact hQ 20#64 ext0 h3 vs3 m3
                            (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg01 hcfg12) hcfg23)
                            hm6 (fun h => ⟨h, fun _ _ _ => rfl⟩) hb3 hlen3 hcw3
                            (fun _ => viv_frameDecOk_of_curLevel_zero hl3) hnd3
                            (hdm3.trans (hdm2.trans hdm1)) (hcv3.trans (hcv2.trans hcv1))
                            (hal3.trans (hal2.trans hal1)) (hpr3.trans (hpr2.trans hpr1))
                            (by rw [hfl3, hfl2, hfl1]; exact Nat.le_refl _)
                            (by rw [hl3]; exact Nat.zero_le _)
                            (htl3.trans (htl2.trans htl1)) (hmcl3.trans (hmcl2.trans hmcl1))
                            (hext3.trans (hext2.trans hext1))
                            (fun hd => hdw3 (hdw2 (hdw1 hd)))
                            (by rw [har3, har2, hal3, hal2, hal1])
                            (viv_unowned_trans hun2 hun3) (by rw [hgu3, hgu2])
                            (Or.inr (Or.inr rfl)) (fun _ => (hfalse3 hokf).1) hm3_ext
            · ftactic =>
                have hc1 : olen ≠ 1#32 := by assumption
                have hc1_n : olen.toNat ≠ 1 := fun h => hc1 (BitVec.eq_of_toNat_eq h)
                have hc2_n : olen.toNat = 2 := by omega
                have hws2_1lt : 1 < vs2.work_stk2.length := by omega
                have hcarve_w := ArrSet.carve (h := h2) (as := vivCommitArrs) (vs := vs2)
                  [.work_stk2] (by decide) vivCommitArrs_nodup (by decide)
                have hm2_w : (Eq (h2.At hp) ⋆ array (t := i32) h2.work_stk2 vs2.work_stk2 ⋆
                    ArrSet h2 (vivCommitArrs.filter (· ∉ [.work_stk2])) vs2 ⋆ R_ext) m2 := by
                  rw [hcarve_w] at hm2
                  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm2
                clear hm2
                have hs0 : (BitVec.signExtend 64 (0#32) * 4#64).toNat / 4 = 0 := by decide
                have hs1 : (BitVec.signExtend 64 (1#32) * 4#64).toNat / 4 = 1 := by decide
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hm2_m : (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R_ext) m2 := by
                      rw [hcarve_w]
                      simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm2_w
                    clear hm2_w
                    let l0 := vs2.work_stk2[0]'hws2_0lt
                    let l1 := vs2.work_stk2[1]'hws2_1lt
                    have hl0_lt : l0.toNat < 2 * h2.cur_vars.toNat := by
                      have := hlits_lt 0 (by omega)
                      rw [← hws2, List.getElem?_eq_getElem hws2_0lt, Option.getD_some] at this
                      rw [hcv2, hcv1]; exact this
                    have hl1_lt : l1.toNat < 2 * h2.cur_vars.toNat := by
                      have := hlits_lt 1 (by omega)
                      rw [← hws2, List.getElem?_eq_getElem hws2_1lt, Option.getD_some] at this
                      rw [hcv2, hcv1]; exact this
                    have hent2 : (cnfOfClauses F_cur).EntailsClause
                        (cnfClause [l0.toNat, l1.toNat]) := by
                      have h2t : (vs0.work_stk2.take olen.toNat).map BitVec.toNat =
                          [l0.toNat, l1.toNat] := by
                        rw [hc2_n, ← hws2]
                        cases hw : vs2.work_stk2 with
                        | nil => simp [hw] at hws2_0lt
                        | cons a tl =>
                          cases tl with
                          | nil => simp [hw] at hws2_1lt
                          | cons b tl2 => simp [l0, l1, hw]
                      rwa [h2t] at hent
                    refine viv_add_bin_call_wp hBin vivCommitArrs_nodup (by decide) hb2 hlen2
                      (Clause.coreWitnessInv_toClauseTrailOk hcw2) hl2 (hdm2.trans hdm1)
                      hcw2.watches hl0_lt hl1_lt hent2 hm2_m ?_
                    intro br h3 vs3 m3 hcfg23 hb3 hlen3 hct3 hl3 hdm3 hcv3 hal3 hpr3 hfl3
                      htl3 hmcl3 hext3 hdw3 _ _ har3 hmw3 hun3 hgu3 _ h20_3 _ hm3
                    have hcw3 : CoreWitnessInv F0 F_cur h3 vs3 :=
                      Forward.coreWitnessInv_of_clauseTrailOk_lvl0 hct3 hl3
                        (by rw [har3, hcv3, hal3]; exact hcw2.arena) (by rw [har3]; exact hmw3)
                        (by rw [har3, hal3]; exact hcw2.srch_ok)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨h3, vs3, hcfg23, hb3, hlen3, hcw3, hl3, hdm3, hcv3, hal3, hpr3,
                          hfl3, htl3, hmcl3, hext3, hdw3, har3.trans har2,
                          by rw [hgu3, hgu2], hun3,
                          fun _ h20 => (h20_3 h20).1, hm3⟩
      · intro Js hJs
        refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb1 hlen1 hcw1 hm1_e ?_
        intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hl2 hdm2 hcv2 hal2 hpr2 hfl2
          htl2 hmcl2 hext2 hoom2 hdw2 _ har2 hws2 hgu2 hun2 hm2
        exact hJs m2 ⟨h2, vs2, hcfg12, hb2, hlen2, hcw2, hl2, hdm2, hcv2, hal2, hpr2, hfl2,
          htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hgu2, hun2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
