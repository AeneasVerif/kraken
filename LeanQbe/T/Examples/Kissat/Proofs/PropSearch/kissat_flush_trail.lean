/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_search_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# FrameCalc WP Soundness Proof for `kissat_flush_trail` (`Proofs.PropSearch.kissat_flush_trail`)

Verifies `Src.PropSearch.kissat_flush_trail_body` against `Spec.PropSearch.flushTrailSpec`.

Zero `Proof.*` imports (`R3`), zero hub imports (`R9`), zero `public section` (`R2`),
`framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.PropSearch

/-! ## 1. Pure & Join-Point Invariant Helpers -/

private noncomputable abbrev ftLet {rs as bs : List Ty} (c : OpCode as bs)
    (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := as, code := c, args := args } k

private noncomputable abbrev ftLd {rs : List Ty} (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load t a k

private noncomputable abbrev ftSt {rs : List Ty} (t : Ty) (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.store (t := t) v a k

private c0_subexpr! ft_after_inc_sub from kissat_flush_trail_body at
  [to_jnz, jnzF]

private c0_subexpr! ft_j1_sub from kissat_flush_trail_body at
  [to_jnz, jnzF, to_group, body 0]

private c0_subexpr! ft_bt_entry_sub from kissat_flush_trail_body at
  [to_jnz, jnzF, to_group, entry]

private c0_subexpr! ft_j2_clear_sub from ft_j1_sub at
  [to_jnz, jnzF, to_group, body 0]

private c0_subexpr! ft_prop_entry_sub from ft_j1_sub at
  [to_jnz, jnzF, to_group, entry]

private def FlushTrailRest (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ ArrSet h flushTrailArrs vs ⋆ R

private theorem ft_focus_hdr {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlushTrailM6Mem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ FlushTrailRest hp h ext vs R) m := by
  dsimp only [FlushTrailM6Mem, FlushTrailRest] at hm ⊢
  framecalc using hm

private theorem ft_unfocus_hdr {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ FlushTrailRest hp h ext vs R) m) :
    (FlushTrailM6Mem hp h' ext vs ⋆ R) m := by
  dsimp only [FlushTrailM6Mem, FlushTrailRest] at hm ⊢
  rw [ArrSet.congr_hdr hcfg] at hm
  framecalc using hm

private theorem sep_ft_carve_bt {H E A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((H ⋆ E ⋆ (A1 ⋆ A2)) ⋆ R) m) : ((H ⋆ A1) ⋆ (E ⋆ A2 ⋆ R)) m := by
  framecalc using hm

private theorem sep_ft_uncarve_bt {H E A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((H ⋆ A1) ⋆ (E ⋆ A2 ⋆ R)) m) : ((H ⋆ E ⋆ (A1 ⋆ A2)) ⋆ R) m := by
  framecalc using hm

private theorem sep_ft_carve_pr {H E A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((H ⋆ E ⋆ (A1 ⋆ A2)) ⋆ R) m) : ((H ⋆ E ⋆ A1) ⋆ (A2 ⋆ R)) m := by
  framecalc using hm

private theorem sep_ft_uncarve_pr {H E A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((H ⋆ E ⋆ A1) ⋆ (A2 ⋆ R)) m) : ((H ⋆ E ⋆ (A1 ⋆ A2)) ⋆ R) m := by
  framecalc using hm

private def FlushTrailPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
    (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → M6ExtStep h0 ext ext' → FlushTrailHdrPres h0 h' →
    PropSearchHdrBounds h' → ArrLensOk h' flushTrailArrs vs' →
    (∀ a, a ∉ flushTrailArrs → vs' a = vs0 a) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
    (r ≠ 20#64 → CoreWitnessInv F0 F_cur h' vs') →
    (r = 20#64 → CoreWitnessInv F0 F_cur h' vs') →
    ((DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') ∧
      (h'.oom = 0#64 → DenseWatchLargeOk h' vs')) → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena →
    (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat →
    h'.fuel.toNat ≤ h0.fuel.toNat →
    (h0.inconsistent = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) →
    (h0.cur_level = 0#64 → h0.inconsistent = 0#64 →
      (∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) ∧
      (r ≠ 1#64 → PropTrailExt h0 h' vs0 vs' ∧ PropTrailRsnsPres h0 vs0 vs')) →
    (h0.delayed_cap = 0#64 → vs'.delayed = vs0.delayed) →
    (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64 ∧
      (h0.inconsistent = 0#64 → h'.cur_level = 0#64) ∧
      (h0.cur_level = 0#64 → h'.cur_level = 0#64)) →
    (r = 0#64 → h'.cur_level = 0#64 ∧ h'.inconsistent = 0#64 ∧
      (h'.oom ≠ 0#64 ∨ h'.fuel = 0#64)) →
    (r = 1#64 → h'.cur_level = 0#64 ∧ h'.trail_end = 0#64 ∧ h'.propagated = 0#64 ∧
      h'.oom = 0#64 ∧ h'.unflushed = 0#64 ∧ h'.inconsistent = 0#64 ∧
      h'.confl_type = 0#64 ∧ h'.confl_ref = 0xFFFFFFFF#64 ∧
      (h0.cur_level = 0#64 → h0.propagated.toNat < h0.trail_end.toNat →
        h'.fuel.toNat < h0.fuel.toNat)) →
    (FlushTrailM6Mem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m'

private theorem hdr_set_inc_self (h : FullHdr) : h.set_inconsistent h.inconsistent = h := by
  cases h; rfl

private theorem hdr_set_conflicts_self (h : FullHdr) : h.set_conflicts h.conflicts = h := by
  cases h; rfl

private theorem flushTrailHdrPres_refl (h : FullHdr) : FlushTrailHdrPres h h :=
  ⟨by cases h; rfl⟩

private theorem arrLensOk_flush_of_prop {h1 h2 : FullHdr} {vs1 vs2 : ArrVals}
    (hl1 : ArrLensOk h1 flushTrailArrs vs1) (hcfg : h1.CfgEq h2)
    (hl_p : ArrLensOk h2 propSearchArrs vs2)
    (hun : ∀ a, a ∉ propSearchArrs → vs2 a = vs1 a) :
    ArrLensOk h2 flushTrailArrs vs2 := by
  intro a ha
  by_cases hp : a ∈ propSearchArrs
  · exact hl_p a hp
  · rw [hun a hp, ← expectedArrLen_congr_hdr hcfg.symm a]
    exact hl1 a ha

private theorem backtrackHdrSet_self_zero (h : FullHdr) (hcl0 : h.cur_level = 0#64) :
    h = Spec.Backtrack.backtrackHdrSet h h.target_assigned h.best_assigned h.heap_len
      h.unassigned h.q_search_idx h.q_search_stamp h.trail_end h.propagated 0#64 := by
  cases h; simp only at hcl0; subst hcl0; rfl

private theorem propTrailExt_hdr_eq {h0 h2 h3 : FullHdr} {vs0 vs2 : ArrVals}
    (he : PropTrailExt h0 h2 vs0 vs2) (hte : h3.trail_end = h2.trail_end) :
    PropTrailExt h0 h3 vs0 vs2 :=
  { trail_end_ge := hte ▸ he.trail_end_ge
    trail_pres := he.trail_pres
    values_pres := he.values_pres
    level_pres := he.level_pres
    trail_pos_pres := he.trail_pos_pres }

private theorem ext_step_congr_bt {h0 h1 : FullHdr} {ext ext' : List (BitVec 64)}
    (hbt : ∃ ta ba hl unass qsi qss te prop cl,
      h1 = Spec.Backtrack.backtrackHdrSet h0 ta ba hl unass qsi qss te prop cl)
    (hs : M6ExtStep h1 ext ext') : M6ExtStep h0 ext ext' := by
  rcases hbt with ⟨ta, ba, hl, unass, qsi, qss, te, prop, cl, rfl⟩
  exact hs

private theorem flushTrailHdrPres_of_bt_final {h0 h1 h2 : FullHdr}
    (h1eq : ∃ ta ba hl unass qsi qss te prop cl,
      h1 = Spec.Backtrack.backtrackHdrSet h0 ta ba hl unass qsi qss te prop cl)
    (h2p : PropSearchHdrPres h1 h2) :
    FlushTrailHdrPres h0
      (((((h2.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
        0xFFFFFFFF#64).set_confl_type 0#64) := by
  let h3 := (((((h2.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
    0xFFFFFFFF#64).set_confl_type 0#64)
  have hp3 : PropSearchHdrPres h1 h3 := h2p.trans ⟨by cases h2; rfl⟩
  have hret := flushTrailHdrPres_of_bt_prop h1eq hp3 h3.inconsistent
  rwa [hdr_set_inc_self h3] at hret

private theorem vals_lvl0_pres_of_bt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals}
    (hb : PropSearchHdrBounds h0) (hl : ArrLensOk h0 flushTrailArrs vs0)
    (hw : CoreWitnessInv F0 F_cur h0 vs0)
    (hbt : BacktrackPost h0 vs0.values vs0.phases_target vs0.phases_best vs0.level vs0.reason
      vs0.trail vs0.trail_pos vs0.frame_trail vs0.heap vs0.pos 0#64
      h1.heap_len h1.unassigned h1.q_search_idx h1.q_search_stamp h1.trail_end h1.propagated
      vs1.values vs1.phases_target vs1.phases_best vs1.level vs1.reason
      vs1.trail vs1.trail_pos vs1.heap vs1.pos) :
    ∀ l < 2 * h0.cur_vars.toNat,
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vs1.values[l]? = vs0.values[l]? := by
  have hv_len0 : vs0.values.length = 2 * h0.max_vars.toNat := hl .values (by decide)
  have hte_len : h0.trail_end.toNat ≤ vs0.trail.length := by
    have htrl : vs0.trail.length = h0.max_vars.toNat := hl .trail (by decide)
    rw [htrl]
    exact Nat.le_trans hb.dense.trail_end_le hb.dense.cur_vars_le
  have hv_len_eq := hbt.2.2.1
  have hinv := hbt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbt_inv :
      BacktrackTrailInv h0 vs0.values vs0.level vs0.trail vs0.trail_pos vs0.frame_trail := by
    have hnd_t : ((vs0.trail.take h0.trail_end.toNat).map (fun l => l.toNat / 2)).Nodup := by
      rw [List.Nodup, List.pairwise_iff_getElem]
      intro i j hi hj hij hbad
      have hlen : (List.map (fun l => l.toNat / 2)
          (vs0.trail.take h0.trail_end.toNat)).length = h0.trail_end.toNat := by
        rw [List.length_map, List.length_take, Nat.min_eq_left hte_len]
      simp only [List.getElem_map, List.getElem_take] at hbad
      have hit : i < h0.trail_end.toNat := hlen ▸ hi
      have hjt : j < h0.trail_end.toNat := hlen ▸ hj
      have heq : (vs0.trail[i]?.getD 0#32).toNat / 2 =
          (vs0.trail[j]?.getD 0#32).toNat / 2 := by
        simp only [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hit hte_len),
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjt hte_len), Option.getD_some]
        exact hbad
      exact absurd (hw.trail_vars_nodup i j hit hjt heq) (Nat.ne_of_lt hij)
    exact ⟨hw.trail_lits_lt, hnd_t, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true,
      hw.vals_pos_on_trail, hw.vals_lvl_le, hw.trail_pos_inv, hw.frame_trail_lt,
      hw.frame_trail_mono, hw.frame_trail_before_lt⟩
  have hw_vals := (hinv hbt_inv).2.2.2.1
  intro l hl_lt hlvl0 _
  have hl0_bd : l < vs0.values.length := by
    rw [hv_len0]; exact Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hb.dense.cur_vars_le)
  have hl1_bd : l < vs1.values.length := hv_len_eq.symm ▸ hl0_bd
  have hle0 : (vs0.level[l / 2]?.getD 0#32).toNat ≤ (0#64).toNat := by simp [hlvl0]
  have hget := hw_vals l hl_lt
  simp only [hle0, ↓reduceIte] at hget
  rw [List.getElem?_eq_getElem hl1_bd, List.getElem?_eq_getElem hl0_bd, Option.getD_some,
    Option.getD_some] at hget
  rw [List.getElem?_eq_getElem hl1_bd, List.getElem?_eq_getElem hl0_bd, hget]

private theorem coreWitnessInv_set_inc1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hu : F0.Unsat) (hc : (cnfOfClauses F_cur).Unsat) :
    CoreWitnessInv F0 F_cur (h.set_inconsistent 1#64) vs :=
  let _ := hu
  { ext_sound := hw.ext_sound
    inconsistent_sound := fun _ => hc
    arena := hw.arena
    watches := hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := hw.vals_pos_on_trail
    vals_lvl_le := hw.vals_lvl_le
    dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt
    reason_inv := hw.reason_inv
    reason_lit_mem := hw.reason_lit_mem
    srch_ok := hw.srch_ok }

private structure FtBtState (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (h1 : FullHdr) (vs1 : ArrVals) (R : Mem 64 → Prop) (m1 : Mem 64) : Prop where
  bounds : PropSearchHdrBounds h1
  lens : ArrLensOk h1 flushTrailArrs vs1
  core : CoreWitnessInv F0 F_cur h1 vs1
  watch_ok_pres : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h1 vs1
  watch_ok : h1.oom = 0#64 → DenseWatchLargeOk h1 vs1
  nodup : ArenaVarsNodup h1.arena_len.toNat vs1.arena
  arena_perm : ArenaPermEq h0.arena_len.toNat vs0.arena vs1.arena
  unowned : ∀ a, a ∉ flushTrailArrs → vs1 a = vs0 a
  gu_eq : vs1.glue_used = vs0.glue_used
  vals_lvl0_pres : h0.inconsistent = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
    (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
    vs0.values[l]?.getD 0#8 ≠ 0#8 → vs1.values[l]? = vs0.values[l]?
  delayed_zero : h0.delayed_cap = 0#64 → vs1.delayed = vs0.delayed
  cl0 : h1.cur_level = 0#64
  dm0 : h1.dense_mode = 0#64
  inc0 : h1.inconsistent = 0#64
  fuel_le : h1.fuel.toNat ≤ h0.fuel.toNat
  h1_bt_hdr : ∃ ta ba hl unass qsi qss te prop cl,
    h1 = Spec.Backtrack.backtrackHdrSet h0 ta ba hl unass qsi qss te prop cl
  on_cl0 : h0.cur_level = 0#64 → h1 = h0 ∧ vs1 = vs0
  mem : (FlushTrailM6Mem hp h1 ext vs1 ⋆ R) m1

private structure FtPropState (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (h2 : FullHdr) (ext2 : List (BitVec 64)) (vs2 : ArrVals)
    (R : Mem 64 → Prop) (m2 : Mem 64) : Prop where
  m6 : M6Geom hp ext2
  ext_step : M6ExtStep h0 ext ext2
  hdr_final : FlushTrailHdrPres h0
    (((((h2.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
      0xFFFFFFFF#64).set_confl_type 0#64)
  bounds : PropSearchHdrBounds h2
  lens : ArrLensOk h2 flushTrailArrs vs2
  unowned : ∀ a, a ∉ flushTrailArrs → vs2 a = vs0 a
  gu23 : vs2.glue_used[23]? = vs0.glue_used[23]?
  core : CoreWitnessInv F0 F_cur h2 vs2
  watch_ok : DenseWatchLargeOk h2 vs2
  nodup : ArenaVarsNodup h2.arena_len.toNat vs2.arena
  arena_perm : ArenaPermEq h0.arena_len.toNat vs0.arena vs2.arena
  vals_lvl0_pres : h0.inconsistent = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
    (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
    vs0.values[l]?.getD 0#8 ≠ 0#8 → vs2.values[l]? = vs0.values[l]?
  vals_cl0_pres : h0.cur_level = 0#64 → h0.inconsistent = 0#64 →
    ∀ l < 2 * h0.cur_vars.toNat, vs0.values[l]?.getD 0#8 ≠ 0#8 → vs2.values[l]? = vs0.values[l]?
  delayed_zero : h0.delayed_cap = 0#64 → vs2.delayed = vs0.delayed
  cl0 : h2.cur_level = 0#64
  dm0 : h2.dense_mode = 0#64
  inc0 : h2.inconsistent = 0#64
  oom0 : h2.oom = 0#64
  prop_eq : h2.propagated = h2.trail_end
  fuel_le : h2.fuel.toNat ≤ h0.fuel.toNat
  fuel_lt : h0.cur_level = 0#64 → h0.propagated.toNat < h0.trail_end.toNat →
    h2.fuel.toNat < h0.fuel.toNat
  mem : (FlushTrailM6Mem hp h2 ext2 vs2 ⋆ R) m2

/-! ## 2. Backtrack Bridge (`h.cur_level != 0`) -/

private theorem flushTrail_bt_call_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {j1 : Cont []}
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h0) (hl : ArrLensOk h0 flushTrailArrs vs0)
    (hw : CoreWitnessInv F0 F_cur h0 vs0) (hwat : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena) (hdm : h0.dense_mode = 0#64)
    (hinc : h0.inconsistent = 0#64) (hcl_nz : h0.cur_level ≠ 0#64)
    (hm : (FlushTrailM6Mem hp h0 ext vs0 ⋆ R) m)
    (hJ1 : ∀ m1, (∃ h1 vs1, FtBtState F0 F_cur hp h0 ext vs0 h1 vs1 R m1) → j1 () m1) :
    wp Γ Q X
      (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
        (Arg.var hp, Arg.imm 0#64, ()) (fun _ => Expr.jump j1 ()) .auto) m := by
  let _ := hm6
  c0_hcall hBt
  have hmv32 : h0.max_vars.toNat < 2 ^ 31 :=
    Nat.lt_trans hb.dense.max_vars_lt (by unfold dimacsBound; decide)
  have hcl_pos : 0 < h0.cur_level.toNat := bv64_toNat_pos_of_ne_zero hcl_nz
  have hcv_le := hb.dense.cur_vars_le
  have hmv_pos : 0 < h0.max_vars.toNat :=
    Nat.lt_of_lt_of_le hcl_pos
      (Nat.le_trans hw.cur_level_le (Nat.le_trans hb.dense.trail_end_le hcv_le))
  have hok : BacktrackOk h0 vs0.values vs0.phases_target vs0.phases_best vs0.flags
      vs0.level vs0.reason vs0.trail vs0.trail_pos vs0.q_stamp vs0.frame_trail
      vs0.heap vs0.pos vs0.score 0#64 :=
    { cur_vars_le := hcv_le
      max_vars_lt := hmv32
      trail_end_le := hb.dense.trail_end_le
      target_lvl_lt := fun _ => hmv_pos
      vals_len := by erw [hl .values (by decide)]; exact Nat.mul_le_mul_left 2 hcv_le
      ptgt_len := by erw [hl .phases_target (by decide)]; exact hcv_le
      pbst_len := by erw [hl .phases_best (by decide)]; exact hcv_le
      fl_len := by erw [hl .flags (by decide)]; exact hcv_le
      lvl_len := by erw [hl .level (by decide)]; exact hcv_le
      rsns_len := by erw [hl .reason (by decide)]; exact hcv_le
      trl_len := by erw [hl .trail (by decide)]; exact hcv_le
      tpos_len := by erw [hl .trail_pos (by decide)]; exact hcv_le
      qs_len := by erw [hl .q_stamp (by decide)]; exact hcv_le
      ftrl_len := by erw [hl .frame_trail (by decide)]; exact Nat.le_refl _
      hp_len := by erw [hl .heap (by decide)]; exact hcv_le
      ps_len := by erw [hl .pos (by decide)]; exact hcv_le
      sc_len := by erw [hl .score (by decide)]; exact hcv_le }
  let Rbt := array64 (hp - 2304#64) ext ⋆
    ArrSet h0 (flushTrailArrs.filter (· ∉ backtrackArrs)) vs0 ⋆ R
  have hm_bt : (BacktrackMem hp h0 vs0.values vs0.phases_target vs0.phases_best
      vs0.flags vs0.level vs0.reason vs0.trail vs0.trail_pos vs0.q_stamp
      vs0.frame_trail vs0.heap vs0.pos vs0.score ⋆ Rbt) m := by
    dsimp only [FlushTrailM6Mem] at hm
    rw [flushTrailArrs_carve_backtrack h0 vs0] at hm
    rw [backtrackMem_eq_arrSet]
    exact sep_ft_carve_bt hm
  refine ⟨h0, vs0.values, vs0.phases_target, vs0.phases_best, vs0.flags, vs0.level,
    vs0.reason, vs0.trail, vs0.trail_pos, vs0.q_stamp, vs0.frame_trail, vs0.heap,
    vs0.pos, vs0.score, Rbt, hok, hm_bt, ?_⟩
  have hnot_le : ¬ h0.cur_level.toNat ≤ (0#64).toNat := Nat.not_le.mpr hcl_pos
  simp only [hnot_le, ↓reduceIte]
  intro ta' ba' hl' unass' qsi' qss' te' prop'
    vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps' m1 hbt hm1
  let h1 := Spec.Backtrack.backtrackHdrSet h0 ta' ba' hl' unass' qsi' qss' te' prop' 0#64
  let vs1 : ArrVals :=
    { vs0 with
      values := vals'
      phases_target := ptgt'
      phases_best := pbst'
      level := lvl'
      reason := rsns'
      trail := trl'
      trail_pos := tpos'
      heap := hp'
      pos := ps' }
  have hcfg1 : h0.CfgEq h1 := rfl
  obtain ⟨hb1, hw1, ⟨hwat1_pres, hwat1⟩, hnd1⟩ :=
    coreWitnessInv_of_backtrack_zero (h' := h1) (vs' := vs1)
      hb hl hw hwat hnd hinc hcl_nz rfl rfl rfl rfl hbt rfl
  have hvals_lvl0 := vals_lvl0_pres_of_bt (h1 := h1) (vs1 := vs1) hb hl hw hbt
  obtain ⟨hpt_len, hpb_len, hv_len, hlvl_len, hrsn_len, htrl_len, htp_len,
    hhp_len, hps_len, _⟩ := hbt
  have hl1 : ArrLensOk h1 flushTrailArrs vs1 := fun a ha => by
    have h0a := hl a ha
    rw [← expectedArrLen_congr_hdr hcfg1.symm a]
    cases a <;> first
      | exact hv_len.trans h0a
      | exact hpt_len.trans h0a
      | exact hpb_len.trans h0a
      | exact hlvl_len.trans h0a
      | exact hrsn_len.trans h0a
      | exact htrl_len.trans h0a
      | exact htp_len.trans h0a
      | exact hhp_len.trans h0a
      | exact hps_len.trans h0a
      | exact h0a
  have hrest_vals : ∀ a ∈ flushTrailArrs.filter (· ∉ backtrackArrs), vs1 a = vs0 a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hm1' : (FlushTrailM6Mem hp h1 ext vs1 ⋆ R) m1 := by
    rw [backtrackMem_eq_arrSet hp h1 vs1] at hm1
    have hc1 : ArrSet h0 (flushTrailArrs.filter (· ∉ backtrackArrs)) vs0 =
        ArrSet h1 (flushTrailArrs.filter (· ∉ backtrackArrs)) vs1 :=
      (ArrSet.congr_hdr hcfg1).trans (ArrSet.congr_vals hrest_vals).symm
    dsimp only [Rbt] at hm1
    rw [hc1] at hm1
    dsimp only [FlushTrailM6Mem]
    rw [flushTrailArrs_carve_backtrack h1 vs1]
    exact sep_ft_uncarve_bt hm1
  rw [wp_jump]
  exact hJ1 m1 ⟨h1, vs1,
    { bounds := hb1
      lens := hl1
      core := hw1
      watch_ok_pres := hwat1_pres
      watch_ok := hwat1
      nodup := hnd1
      arena_perm := arenaPermEq_refl h0.arena_len.toNat vs0.arena
      unowned := fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
      gu_eq := rfl
      vals_lvl0_pres := fun _ => hvals_lvl0
      delayed_zero := fun _ => rfl
      cl0 := rfl
      dm0 := hdm
      inc0 := hinc
      fuel_le := Nat.le_refl _
      h1_bt_hdr := ⟨ta', ba', hl', unass', qsi', qss', te', prop', 0#64, rfl⟩
      on_cl0 := fun hcl0 => absurd hcl0 hcl_nz
      mem := hm1' }⟩

/-! ## 3. Header-Only C0 Stepper Helpers & Propagate Call -/

private theorem ft_step_cfl_inc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h2 : FullHdr} {R_hdr : Mem 64 → Prop} {m2 : Mem 64}
    (hm2 : (Eq (h2.At hp) ⋆ R_hdr) m2)
    (hOn1 : ∀ (cfl_v : BitVec 64) (m' : Mem 64),
      (Eq (((h2.set_conflicts cfl_v).set_inconsistent 1#64).At hp) ⋆ R_hdr) m' →
      Q (20#64, ()) m') :
    wp Γ Q X
      (@Expr.group Val Cont [i64] [[]] (fun _ =>
        Blocks.cons (fun _ =>
          ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024#64, ()) fun p =>
            ftSt i64 (Arg.imm 1#64) (Arg.var p.1) (Expr.ret (Arg.imm 20#64, ())))
        Blocks.nil) fun j_cfl =>
        ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 520#64, ()) fun p_pr =>
        ftLd i64 (Arg.var p_pr.1) fun ld_pr =>
        ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var ld_pr, Arg.imm 0#64, ()) fun c_pr =>
        Expr.jnz (Arg.var c_pr.1)
          (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c1 =>
           ftLd i64 (Arg.var p_c1.1) fun ld_c =>
           ftLet (OpCode.add i64) (Arg.var ld_c, Arg.imm 1#64, ()) fun p_c2 =>
           ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c3 =>
           ftSt i64 (Arg.var p_c2.1) (Arg.var p_c3.1) (Expr.jump j_cfl.1 ()))
          (Expr.jump j_cfl.1 ())) m2 := by
  dsimp only [ftLet, ftLd, ftSt]
  refine wp_join_group (ts := [])
    (fun () m_c => ∃ cfl_v, (Eq ((h2.set_conflicts cfl_v).At hp) ⋆ R_hdr) m_c)
    (fun _ ⟨⟩ m_c hex => by
      rcases hex with ⟨cfl_v, hm_c⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m' hm'
          first | exact hm' | exact hOn1 cfl_v m' hm')
    (fun _ _ => by
      clear hOn1
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i m_c hm_c
            exact ⟨h2.conflicts + 1#64, hm_c⟩
        · ftactic =>
            exact ⟨h2.conflicts, by rwa [hdr_set_conflicts_self h2]⟩)

private theorem ft_step_post_prop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp pr : BitVec 64} {h2 : FullHdr} {R_hdr : Mem 64 → Prop} {m2 : Mem 64} {j2 : Cont []}
    (hm2 : (Eq (h2.At hp) ⋆ R_hdr) m2)
    (hOn1 : pr = 1#64 → ∀ (cfl_v : BitVec 64) (m' : Mem 64),
      (Eq (((h2.set_conflicts cfl_v).set_inconsistent 1#64).At hp) ⋆ R_hdr) m' →
      Q (20#64, ()) m')
    (hOn2 : pr ≠ 1#64 → pr ≠ 0#64 → Q (0#64, ()) m2)
    (hOnOom : pr = 0#64 → h2.oom ≠ 0#64 → Q (0#64, ()) m2)
    (hOnOk : pr = 0#64 → h2.oom = 0#64 → j2 () m2) :
    wp Γ Q X
      (ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr, Arg.imm 1#64, ()) fun c1 =>
        Expr.jnz (Arg.var c1.1)
          (@Expr.group Val Cont [i64] [[]] (fun _ =>
            Blocks.cons (fun _ =>
              ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024#64, ()) fun p =>
                ftSt i64 (Arg.imm 1#64) (Arg.var p.1) (Expr.ret (Arg.imm 20#64, ())))
            Blocks.nil) fun j_cfl =>
            ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 520#64, ()) fun p_pr =>
            ftLd i64 (Arg.var p_pr.1) fun ld_pr =>
            ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var ld_pr, Arg.imm 0#64, ()) fun c_pr =>
            Expr.jnz (Arg.var c_pr.1)
              (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c1 =>
               ftLd i64 (Arg.var p_c1.1) fun ld_c =>
               ftLet (OpCode.add i64) (Arg.var ld_c, Arg.imm 1#64, ()) fun p_c2 =>
               ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c3 =>
               ftSt i64 (Arg.var p_c2.1) (Arg.var p_c3.1) (Expr.jump j_cfl.1 ()))
              (Expr.jump j_cfl.1 ()))
          (ftLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var pr, Arg.imm 0#64, ()) fun c2 =>
            Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 0#64, ()))
              (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 760#64, ()) fun p =>
                ftLd i64 (Arg.var p.1) fun oom =>
                ftLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                  (Arg.var oom, Arg.imm 0#64, ()) fun c3 =>
                  Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 0#64, ()))
                    (Expr.jump j2 ())))) m2 := by
  dsimp only [ftLet, ftLd, ftSt]
  sym =>
    fstep
    fstep
    · ftactic =>
        exact ft_step_cfl_inc_wp hm2 (hOn1 hc)
    · ftactic =>
        have hne1 : pr ≠ 1#64 := hc
        sym =>
          fsteps_nogrp
          · ftactic => exact hOn2 hne1 (by assumption)
          · ftactic => exact hOnOom (by assumption) (by assumption)
          · ftactic => assumption
          · ftactic => assumption

private theorem flushTrail_prop_call_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h1 : FullHdr} {ext : List (BitVec 64)} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop}
    {m1 : Mem 64} {j2 : Cont []}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hm6 : M6Geom hp ext) (hbt : FtBtState F0 F_cur hp h0 ext vs0 h1 vs1 R m1)
    (h1_oom0 : h1.oom = 0#64) (hlt : h1.propagated.toNat < h1.trail_end.toNat)
    (hJ2 : ∀ m2, (∃ h2 ext2 vs2, FtPropState F0 F_cur hp h0 ext vs0 h2 ext2 vs2 R m2) → j2 () m2)
    (hQ : FlushTrailPostQ F0 F_cur hp h0 ext vs0 R Q) :
    wp Γ Q X
      (@Expr.call Val Cont [i64] "kissat_search_propagate" [i64] [i64] (Arg.var hp, ()) (fun pr =>
        ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr.1, Arg.imm 1#64, ()) fun c1 =>
        Expr.jnz (Arg.var c1.1)
          (@Expr.group Val Cont [i64] [[]] (fun _ =>
            Blocks.cons (fun _ =>
              ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024#64, ()) fun p =>
                ftSt i64 (Arg.imm 1#64) (Arg.var p.1) (Expr.ret (Arg.imm 20#64, ())))
            Blocks.nil) fun j_cfl =>
            ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 520#64, ()) fun p_pr =>
            ftLd i64 (Arg.var p_pr.1) fun ld_pr =>
            ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var ld_pr, Arg.imm 0#64, ()) fun c_pr =>
            Expr.jnz (Arg.var c_pr.1)
              (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c1 =>
               ftLd i64 (Arg.var p_c1.1) fun ld_c =>
               ftLet (OpCode.add i64) (Arg.var ld_c, Arg.imm 1#64, ()) fun p_c2 =>
               ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c3 =>
               ftSt i64 (Arg.var p_c2.1) (Arg.var p_c3.1) (Expr.jump j_cfl.1 ()))
              (Expr.jump j_cfl.1 ()))
          (ftLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var pr.1, Arg.imm 0#64, ()) fun c2 =>
            Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 0#64, ()))
              (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 760#64, ()) fun p =>
                ftLd i64 (Arg.var p.1) fun oom =>
                ftLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                  (Arg.var oom, Arg.imm 0#64, ()) fun c3 =>
                  Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 0#64, ()))
                    (Expr.jump j2 ())))) .auto) m1 := by
  c0_hcall hProp
  let Rpr := ArrSet h1 (flushTrailArrs.filter (· ∉ propSearchArrs)) vs1 ⋆ R
  have hm_pr : (PropSearchM6Mem hp h1 ext vs1 ⋆ Rpr) m1 := by
    have hm1 := hbt.mem
    dsimp only [FlushTrailM6Mem] at hm1
    rw [flushTrailArrs_carve_propSearch h1 vs1] at hm1
    dsimp only [PropSearchM6Mem, Rpr]
    exact sep_ft_carve_pr hm1
  refine ⟨F0, F_cur, h1, ext, vs1, Rpr, hm6, hbt.bounds,
    fun a ha => hbt.lens a (propSearchArrs_subset_flushTrail ha),
    hbt.core, fun _ => hbt.watch_ok h1_oom0, hbt.nodup, hbt.dm0, hm_pr, ?_⟩
  intro pr h2 ext2 vs2 m2 hpost_fn _ hm2
  have hpost := hpost_fn (hbt.watch_ok h1_oom0)
  have hcfg2 : h1.CfgEq h2 := hpost.hdr.cfg
  have h2_cl0 : h2.cur_level = 0#64 := (congrArg FullHdr.cur_level hpost.hdr.exact_eq).trans hbt.cl0
  have h2_dm0 : h2.dense_mode = 0#64 := hpost.hdr.dense_mode.trans hbt.dm0
  have h2_inc0 : h2.inconsistent = 0#64 := hpost.hdr.inconsistent.trans hbt.inc0
  have hl2 : ArrLensOk h2 flushTrailArrs vs2 :=
    arrLensOk_flush_of_prop hbt.lens hcfg2 hpost.lens hpost.unowned
  have hun2 : ∀ a, a ∉ flushTrailArrs → vs2 a = vs0 a := fun a ha =>
    (hpost.unowned a fun hp => ha (propSearchArrs_subset_flushTrail hp)).trans (hbt.unowned a ha)
  have hdz2 : h0.delayed_cap = 0#64 → vs2.delayed = vs0.delayed := fun hdz => by
    have hdc1 : h1.delayed_cap = 0#64 := by
      rcases hbt.h1_bt_hdr with ⟨ta, ba, hl', unass, qsi, qss, te, prop, cl, rfl⟩
      exact hdz
    exact (hpost.delayed_zero hdc1).trans (hbt.delayed_zero hdz)
  have hperm2 : ArenaPermEq h0.arena_len.toNat vs0.arena vs2.arena := by
    have hal1 : h1.arena_len = h0.arena_len := by
      rcases hbt.h1_bt_hdr with ⟨ta, ba, hl', unass, qsi, qss, te, prop, cl, rfl⟩
      rfl
    exact arenaPermEq_trans hbt.arena_perm (hal1 ▸ hpost.arena_perm)
  have hft_pres2 : FlushTrailHdrPres h0 h2 := by
    have h1r := flushTrailHdrPres_of_bt_prop hbt.h1_bt_hdr hpost.hdr h2.inconsistent
    rwa [hdr_set_inc_self h2] at h1r
  have hm2' : (FlushTrailM6Mem hp h2 ext2 vs2 ⋆ R) m2 := by
    dsimp only [PropSearchM6Mem, Rpr] at hm2
    have hrest2 : ArrSet h1 (flushTrailArrs.filter (· ∉ propSearchArrs)) vs1 =
        ArrSet h2 (flushTrailArrs.filter (· ∉ propSearchArrs)) vs2 :=
      (ArrSet.congr_hdr hcfg2).trans
        (ArrSet.congr_vals fun a ha =>
          (hpost.unowned a (by simpa using (List.mem_filter.mp ha).2)).symm)
    rw [hrest2] at hm2
    dsimp only [FlushTrailM6Mem]
    rw [flushTrailArrs_carve_propSearch h2 vs2]
    exact sep_ft_uncarve_pr hm2
  clear hm2
  have hext2 := ext_step_congr_bt hbt.h1_bt_hdr hpost.ext_step
  have hcl_le2 : h2.cur_level.toNat ≤ h0.cur_level.toNat := by rw [h2_cl0]; exact Nat.zero_le _
  have hfuel_le2 : h2.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hpost.fuel_le hbt.fuel_le
  have h1_cv : h1.cur_vars = h0.cur_vars := by
    rcases hbt.h1_bt_hdr with ⟨ta, ba, hl', unass, qsi, qss, te, prop, cl, rfl⟩; rfl
  have hgu23_2 : vs2.glue_used[23]? = vs0.glue_used[23]? :=
    hpost.glue_used_23_eq.trans (congrArg (·[23]?) hbt.gu_eq)
  have hvals_lvl0_2 : h0.inconsistent = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vs2.values[l]? = vs0.values[l]? := by
    intro hinc0 l hl hlvl hval
    have hv1 := hbt.vals_lvl0_pres hinc0 l hl hlvl hval
    exact (hpost.values_pres l (h1_cv ▸ hl) (by rwa [hv1])).trans hv1
  have hvals_cl0_2 : h0.cur_level = 0#64 → h0.inconsistent = 0#64 →
      ∀ l < 2 * h0.cur_vars.toNat,
        vs0.values[l]?.getD 0#8 ≠ 0#8 → vs2.values[l]? = vs0.values[l]? := by
    intro hcl0 _ l hl hval
    obtain ⟨rfl, rfl⟩ := hbt.on_cl0 hcl0
    exact hpost.values_pres l hl hval
  refine ft_step_post_prop_wp (ft_focus_hdr hm2') ?_ ?_ ?_ ?_
  · intro hpr1 cfl_v m' hm'
    subst hpr1
    have hconfl := (hpost.on_1 rfl rfl).2.2.1
    have hcu : (cnfOfClauses F_cur).Unsat :=
      propConflictOkW_root_unsat hpost.core hconfl h2_cl0
    have hf0 : F0.Unsat := hpost.core.ext_sound.2 hcu
    let h3 := (h2.set_conflicts cfl_v).set_inconsistent 1#64
    have h3_cw : CoreWitnessInv F0 F_cur h3 vs2 :=
      coreWitnessInv_set_inc1 { hpost.core with arena := hpost.core.arena } hf0 hcu
    have h3_bounds : PropSearchHdrBounds h3 :=
      { dense :=
          { max_vars_lt := hpost.bounds.dense.max_vars_lt
            arena_cap_lt := hpost.bounds.dense.arena_cap_lt
            wcap_lt := hpost.bounds.dense.wcap_lt
            cur_vars_le := hpost.bounds.dense.cur_vars_le
            arena_len_le := hpost.bounds.dense.arena_len_le
            wlen_le := hpost.bounds.dense.wlen_le
            trail_end_le := hpost.bounds.dense.trail_end_le
            propagated_le := hpost.bounds.dense.propagated_le }
        delayed_cap_lt := hpost.bounds.delayed_cap_lt }
    have h3_lens : ArrLensOk h3 flushTrailArrs vs2 := arrLensOk_congr_hdr rfl hl2
    have h3_wat : DenseWatchLargeOk h3 vs2 := fun _ l hl => hpost.watch_ok h2_dm0 l hl
    have h3_te : h0.cur_level = 0#64 → h0.inconsistent = 0#64 →
        PropTrailExt h0 h3 vs0 vs2 ∧ PropTrailRsnsPres h0 vs0 vs2 := by
      intro hcl0 _
      obtain ⟨rfl, rfl⟩ := hbt.on_cl0 hcl0
      have hp1 := (hpost.on_1 rfl rfl).2.2.2.2
      exact ⟨propTrailExt_hdr_eq hp1.1 rfl, hp1.2⟩
    exact hQ 20#64 h3 ext2 vs2 m' hpost.m6 hext2
      (flushTrailHdrPres_of_bt_prop_cfl hbt.h1_bt_hdr hpost.hdr cfl_v 1#64)
      h3_bounds h3_lens hun2 hgu23_2 ⟨F_cur, h3_cw⟩ (fun hne => absurd rfl hne)
      (fun _ => h3_cw) ⟨fun _ => h3_wat, fun _ => h3_wat⟩ hpost.nodup hperm2
      (Or.inr (Or.inr rfl)) hcl_le2 hfuel_le2 hvals_lvl0_2
      (fun hcl0 hinc => ⟨hvals_cl0_2 hcl0 hinc, fun _ => h3_te hcl0 hinc⟩) hdz2
      (fun _ => ⟨hf0, by show (1#64 : BitVec 64) ≠ 0#64; decide, fun _ => h2_cl0, fun _ => h2_cl0⟩)
      (fun h => by cases h) (fun h => by cases h) (ft_unfocus_hdr rfl hm')
  · intro hpr_ne1 hpr_ne0
    have hpr2 : pr = 2#64 := by
      rcases hpost.ret_cases with h0 | h1 | h2
      · exact absurd h0 hpr_ne0
      · exact absurd h1 hpr_ne1
      · exact h2
    have htr_cl0 : h0.cur_level = 0#64 → h0.inconsistent = 0#64 →
        PropTrailExt h0 h2 vs0 vs2 ∧ PropTrailRsnsPres h0 vs0 vs2 := by
      intro hcl0 _
      obtain ⟨rfl, rfl⟩ := hbt.on_cl0 hcl0
      exact hpost.on_2_trail hpr2
    exact hQ 0#64 h2 ext2 vs2 m2 hpost.m6 hext2 hft_pres2 hpost.bounds hl2 hun2 hgu23_2
      ⟨F_cur, hpost.core⟩ (fun _ => hpost.core) (fun h20 => absurd h20 (by decide))
      ⟨fun _ => hpost.watch_ok, fun _ => hpost.watch_ok⟩ hpost.nodup hperm2 (Or.inl rfl)
      hcl_le2 hfuel_le2 hvals_lvl0_2
      (fun hcl0 hinc => ⟨hvals_cl0_2 hcl0 hinc, fun _ => htr_cl0 hcl0 hinc⟩) hdz2
      (fun h => by cases h) (fun _ => ⟨h2_cl0, h2_inc0, hpost.on_2 hpr2⟩)
      (fun h => by cases h) hm2'
  · intro hpr_z hoom2
    exact absurd ((hpost.on_0 hpr_z).2.2.1 h1_oom0) hoom2
  · intro hpr_z hoom2
    have hon0 := hpost.on_0 hpr_z
    have hflt : h0.cur_level = 0#64 → h0.propagated.toNat < h0.trail_end.toNat →
        h2.fuel.toNat < h0.fuel.toNat := fun hcl0 hlt0 => by
      obtain ⟨rfl, _⟩ := hbt.on_cl0 hcl0
      exact hon0.2.2.2 hlt0
    exact hJ2 m2 ⟨h2, ext2, vs2,
      { m6 := hpost.m6
        ext_step := hext2
        hdr_final := flushTrailHdrPres_of_bt_final hbt.h1_bt_hdr hpost.hdr
        bounds := hpost.bounds
        lens := hl2
        unowned := hun2
        gu23 := hgu23_2
        core := hpost.core
        watch_ok := hpost.watch_ok
        nodup := hpost.nodup
        arena_perm := hperm2
        vals_lvl0_pres := hvals_lvl0_2
        vals_cl0_pres := hvals_cl0_2
        delayed_zero := hdz2
        cl0 := h2_cl0
        dm0 := h2_dm0
        inc0 := h2_inc0
        oom0 := hoom2
        prop_eq := hon0.1
        fuel_le := hfuel_le2
        fuel_lt := hflt
        mem := hm2' }⟩

/-! ## 4. Main `kissat_flush_trail_wp` Sub-Blocks & Entry Theorem -/

private theorem ft_j2_clear_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h2 : FullHdr} {R_hdr : Mem 64 → Prop} {m2 : Mem 64}
    (hm2 : (Eq (h2.At hp) ⋆ R_hdr) m2)
    (hDone : ∀ m',
      (Eq ((((((h2.set_trail_end 0#64).set_propagated 0#64).set_unflushed
        0#64).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64).At hp) ⋆ R_hdr) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (ft_j2_clear_sub hp) m2 := by
  unfold ft_j2_clear_sub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' hm'
      first | exact hm' | exact hDone m' hm'

private theorem ft_finish_flushed {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h2 : FullHdr} {ext ext2 : List (BitVec 64)} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m2 m' : Mem 64}
    (hps : FtPropState F0 F_cur hp h0 ext vs0 h2 ext2 vs2 R m2)
    (hQ : FlushTrailPostQ F0 F_cur hp h0 ext vs0 R Q)
    (hm' : (Eq ((((((h2.set_trail_end 0#64).set_propagated 0#64).set_unflushed
        0#64).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64).At hp) ⋆
      FlushTrailRest hp h2 ext2 vs2 R) m') :
    Q (1#64, ()) m' := by
  let h3 := (((((h2.set_trail_end 0#64).set_propagated 0#64).set_unflushed
    0#64).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64)
  have h3_bounds : PropSearchHdrBounds h3 :=
    { dense :=
        { max_vars_lt := hps.bounds.dense.max_vars_lt
          arena_cap_lt := hps.bounds.dense.arena_cap_lt
          wcap_lt := hps.bounds.dense.wcap_lt
          cur_vars_le := hps.bounds.dense.cur_vars_le
          arena_len_le := hps.bounds.dense.arena_len_le
          wlen_le := hps.bounds.dense.wlen_le
          trail_end_le := Nat.zero_le _
          propagated_le := Nat.le_refl _ }
      delayed_cap_lt := hps.bounds.delayed_cap_lt }
  have h3_lens : ArrLensOk h3 flushTrailArrs vs2 := arrLensOk_congr_hdr rfl hps.lens
  have h3_cw := coreWitnessInv_flush_trail_zero hps.core hps.cl0
  have h3_wat : DenseWatchLargeOk h3 vs2 := fun _ l hl => hps.watch_ok hps.dm0 l hl
  have h3_cl0 : h3.cur_level = 0#64 := hps.cl0
  exact hQ 1#64 h3 ext2 vs2 m' hps.m6 hps.ext_step hps.hdr_final h3_bounds
    h3_lens hps.unowned hps.gu23 ⟨F_cur, h3_cw⟩ (fun _ => h3_cw)
    (fun h20 => absurd h20 (by decide)) ⟨fun _ => h3_wat, fun _ => h3_wat⟩ hps.nodup
    hps.arena_perm (Or.inr (Or.inl rfl)) (by rw [h3_cl0]; exact Nat.zero_le _)
    hps.fuel_le hps.vals_lvl0_pres
    (fun hcl0 hinc => ⟨hps.vals_cl0_pres hcl0 hinc, fun hne => absurd rfl hne⟩)
    hps.delayed_zero (fun h => by cases h) (fun h => by cases h)
    (fun _ => ⟨h3_cl0, rfl, rfl, hps.oom0, rfl, hps.inc0, rfl, rfl, hps.fuel_lt⟩)
    (ft_unfocus_hdr rfl hm')

private theorem ft_prop_entry_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h1 : FullHdr} {R_hdr : Mem 64 → Prop} {m1 : Mem 64} {J2 : Cont []}
    (hm1 : (Eq (h1.At hp) ⋆ R_hdr) m1)
    (hLt : h1.propagated.toNat < h1.trail_end.toNat →
      wp Γ Q X
        (@Expr.call Val Cont [i64] "kissat_search_propagate" [i64] [i64] (Arg.var hp, ()) (fun pr =>
          ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr.1, Arg.imm 1#64, ()) fun c1 =>
          Expr.jnz (Arg.var c1.1)
            (@Expr.group Val Cont [i64] [[]] (fun _ =>
              Blocks.cons (fun _ =>
                ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024#64, ()) fun p =>
                  ftSt i64 (Arg.imm 1#64) (Arg.var p.1) (Expr.ret (Arg.imm 20#64, ())))
              Blocks.nil) fun j_cfl =>
              ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 520#64, ()) fun p_pr =>
              ftLd i64 (Arg.var p_pr.1) fun ld_pr =>
              ftLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var ld_pr, Arg.imm 0#64, ()) fun c_pr =>
              Expr.jnz (Arg.var c_pr.1)
                (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c1 =>
                 ftLd i64 (Arg.var p_c1.1) fun ld_c =>
                 ftLet (OpCode.add i64) (Arg.var ld_c, Arg.imm 1#64, ()) fun p_c2 =>
                 ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 336#64, ()) fun p_c3 =>
                 ftSt i64 (Arg.var p_c2.1) (Arg.var p_c3.1) (Expr.jump j_cfl.1 ()))
                (Expr.jump j_cfl.1 ()))
            (ftLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var pr.1, Arg.imm 0#64, ()) fun c2 =>
              Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 0#64, ()))
                (ftLet (OpCode.add i64) (Arg.var hp, Arg.imm 760#64, ()) fun p =>
                  ftLd i64 (Arg.var p.1) fun oom =>
                  ftLet (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                    (Arg.var oom, Arg.imm 0#64, ()) fun c3 =>
                    Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.jump J2 ())))) .auto) m1)
    (hGe : ¬ h1.propagated.toNat < h1.trail_end.toNat → J2 () m1) :
    wp Γ Q X (ft_prop_entry_sub hp (J2, ())) m1 := by
  unfold ft_prop_entry_sub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : h1.propagated.toNat < h1.trail_end.toNat := by
          first | assumption | exact BitVec.lt_def.mp (by assumption)
        exact hLt hlt
    · ftactic =>
        have hnge : ¬ h1.propagated.toNat < h1.trail_end.toNat := by
          first
          | assumption
          | exact fun h => (by assumption : ¬ h1.propagated < h1.trail_end) (BitVec.lt_def.mpr h)
        exact hnge

private theorem ft_finish_oom_bt {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h1 : FullHdr} {ext : List (BitVec 64)} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m1 : Mem 64}
    (hm6 : M6Geom hp ext) (hbt : FtBtState F0 F_cur hp h0 ext vs0 h1 vs1 R m1)
    (hoom_nz : h1.oom ≠ 0#64) (hQ : FlushTrailPostQ F0 F_cur hp h0 ext vs0 R Q) :
    Q (0#64, ()) m1 := by
  have hft_pres : FlushTrailHdrPres h0 h1 := by
    have h1r := flushTrailHdrPres_of_bt_prop hbt.h1_bt_hdr
      (PropSearchHdrPres.refl h1) h1.inconsistent
    rwa [hdr_set_inc_self h1] at h1r
  exact hQ 0#64 h1 ext vs1 m1 hm6 (M6ExtStep.refl h0 ext) hft_pres hbt.bounds
    hbt.lens hbt.unowned (congrArg (·[23]?) hbt.gu_eq) ⟨F_cur, hbt.core⟩
    (fun _ => hbt.core) (fun h20 => absurd h20 (by decide))
    ⟨hbt.watch_ok_pres, fun h1_oom0 => absurd h1_oom0 hoom_nz⟩
    hbt.nodup hbt.arena_perm (Or.inl rfl)
    (by rw [hbt.cl0]; exact Nat.zero_le _) hbt.fuel_le hbt.vals_lvl0_pres
    (fun hcl0 _ =>
      ⟨fun _ _ _ => by obtain ⟨rfl, rfl⟩ := hbt.on_cl0 hcl0; rfl,
       fun _ => by
         obtain ⟨rfl, rfl⟩ := hbt.on_cl0 hcl0
         exact ⟨propTrailExt_refl h1 vs1, propTrailRsnsPres_refl h1 vs1⟩⟩)
    hbt.delayed_zero (fun h => by cases h)
    (fun _ => ⟨hbt.cl0, hbt.inc0, Or.inl hoom_nz⟩)
    (fun h => by cases h) hbt.mem

private theorem ft_j1_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h1 : FullHdr} {ext : List (BitVec 64)} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop}
    {m1 : Mem 64}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hm6 : M6Geom hp ext) (hbt : FtBtState F0 F_cur hp h0 ext vs0 h1 vs1 R m1)
    (hQ : FlushTrailPostQ F0 F_cur hp h0 ext vs0 R Q) :
    wp Γ Q X (ft_j1_sub hp) m1 := by
  have hm1_f := ft_focus_hdr hbt.mem
  unfold ft_j1_sub
  sym =>
    fstep
    fstep
    fstep
    fstep
    · ftactic =>
        exact ft_finish_oom_bt hm6 hbt hc hQ
    · ftactic =>
        have h1_oom0 : h1.oom = 0#64 := hc
        refine wp_join0
          (fun m2 => ∃ h2 ext2 vs2, FtPropState F0 F_cur hp h0 ext vs0 h2 ext2 vs2 R m2) ?_ ?_
        · intro _ m2 hex
          rcases hex with ⟨h2, ext2, vs2, hps⟩
          rw [Blocks.get_here]
          fsplit_wp (ft_j2_clear_sub_wp (ft_focus_hdr hps.mem) fun m' hm' =>
            ft_finish_flushed hps hQ hm')
        · intro J2 hJ2
          have hSkip : ¬ h1.propagated.toNat < h1.trail_end.toNat → J2 () m1 := fun hnge => by
            have hpeq1 : h1.propagated = h1.trail_end :=
              BitVec.eq_of_toNat_eq
                (Nat.le_antisymm hbt.bounds.dense.propagated_le (Nat.le_of_not_lt hnge))
            exact hJ2 m1 ⟨h1, ext, vs1,
              { m6 := hm6
                ext_step := M6ExtStep.refl h0 ext
                hdr_final := flushTrailHdrPres_of_bt_final hbt.h1_bt_hdr
                  (PropSearchHdrPres.refl h1)
                bounds := hbt.bounds
                lens := hbt.lens
                unowned := hbt.unowned
                gu23 := congrArg (·[23]?) hbt.gu_eq
                core := hbt.core
                watch_ok := hbt.watch_ok h1_oom0
                nodup := hbt.nodup
                arena_perm := hbt.arena_perm
                vals_lvl0_pres := hbt.vals_lvl0_pres
                vals_cl0_pres := fun hcl0 _ _ _ _ => by
                  obtain ⟨rfl, rfl⟩ := hbt.on_cl0 hcl0; rfl
                delayed_zero := hbt.delayed_zero
                cl0 := hbt.cl0
                dm0 := hbt.dm0
                inc0 := hbt.inc0
                oom0 := h1_oom0
                prop_eq := hpeq1
                fuel_le := hbt.fuel_le
                fuel_lt := fun hcl0 hlt0 => by
                  obtain ⟨rfl, _⟩ := hbt.on_cl0 hcl0
                  exact absurd hlt0 hnge
                mem := hbt.mem }⟩
          fsplit_wp (ft_prop_entry_sub_wp hm1_f
            (fun hlt => flushTrail_prop_call_wp hProp hm6 hbt h1_oom0 hlt hJ2 hQ) hSkip)

private theorem ft_bt_entry_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64} {J1 : Cont []}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hNz : h0.cur_level ≠ 0#64 →
      wp Γ Q X
        (@Expr.call Val Cont [i64] "kissat_backtrack" [i64, i64] []
          (Arg.var hp, Arg.imm 0#64, ()) (fun _ => Expr.jump J1 ()) .auto) m)
    (hZ : h0.cur_level = 0#64 → J1 () m) :
    wp Γ Q X (ft_bt_entry_sub hp (J1, ())) m := by
  unfold ft_bt_entry_sub
  sym =>
    fstep
    fstep
    fstep
    fstep
    · ftactic => exact hNz hc
    · ftactic => exact hZ hc

private theorem ft_finish_inc_early {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : PropSearchHdrBounds h0) (hl : ArrLensOk h0 flushTrailArrs vs0)
    (hw : CoreWitnessInv F0 F_cur h0 vs0) (hwat : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena) (hinc_nz : h0.inconsistent ≠ 0#64)
    (hm : (FlushTrailM6Mem hp h0 ext vs0 ⋆ R) m)
    (hQ : FlushTrailPostQ F0 F_cur hp h0 ext vs0 R Q) :
    Q (20#64, ()) m := by
  have hf0 : F0.Unsat := hw.ext_sound.2 (hw.inconsistent_sound hinc_nz)
  exact hQ 20#64 h0 ext vs0 m hm6 (M6ExtStep.refl h0 ext) (flushTrailHdrPres_refl h0) hb hl
    (fun _ _ => rfl) rfl ⟨F_cur, hw⟩ (fun hne => absurd rfl hne) (fun _ => hw) ⟨id, hwat⟩ hnd
    (arenaPermEq_refl h0.arena_len.toNat vs0.arena) (Or.inr (Or.inr rfl))
    (Nat.le_refl _) (Nat.le_refl _)
    (fun hinc0 => absurd hinc0 hinc_nz) (fun _ hinc0 => absurd hinc0 hinc_nz)
    (fun _ => rfl) (fun _ => ⟨hf0, hinc_nz, fun hinc0 => absurd hinc0 hinc_nz, id⟩)
    (fun h => by cases h) (fun h => by cases h) hm

private theorem ft_entry_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    (hm_f : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hInc : h0.inconsistent ≠ 0#64 → Q (20#64, ()) m)
    (hOk : h0.inconsistent = 0#64 → wp Γ Q X (ft_after_inc_sub hp) m) :
    Func.wp Γ kissat_flush_trail_body (hp, ()) m Q X := by
  unfold Func.wp kissat_flush_trail_body
  sym =>
    fstep
    fstep
    fstep
    fstep
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic => exact hc
    · ftactic =>
        fsplit_wp (hOk hc)

/-- FrameCalc WP soundness proof for `kissat_flush_trail`. -/
public theorem kissat_flush_trail_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec) :
    ∀ a m Q X, flushTrailSpec a m Q X → Func.wp Γ kissat_flush_trail_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm6, hb, hl, hw, hwat, hnd, hdm, hm, hQ⟩
  refine ft_entry_step_wp (ft_focus_hdr hm)
    (fun hinc_nz => ft_finish_inc_early hm6 hb hl hw hwat hnd hinc_nz hm hQ) ?_
  intro hinc0
  unfold ft_after_inc_sub
  refine wp_join0
    (fun m1 => ∃ h1 vs1, FtBtState F0 F_cur hp h0 ext vs0 h1 vs1 R m1) ?_ ?_
  · intro _ m1 hex
    rcases hex with ⟨h1, vs1, hbt⟩
    rw [Blocks.get_here]
    fsplit_wp (ft_j1_sub_wp hProp hm6 hbt hQ)
  · intro J1 hJ1
    have hCl0 : h0.cur_level = 0#64 → J1 () m := fun hcl0 =>
      hJ1 m ⟨h0, vs0,
        { bounds := hb
          lens := hl
          core := hw
          watch_ok_pres := id
          watch_ok := hwat
          nodup := hnd
          arena_perm := arenaPermEq_refl h0.arena_len.toNat vs0.arena
          unowned := fun _ _ => rfl
          gu_eq := rfl
          vals_lvl0_pres := fun _ _ _ _ _ => rfl
          delayed_zero := fun _ => rfl
          cl0 := hcl0
          dm0 := hdm
          inc0 := hinc0
          fuel_le := Nat.le_refl _
          h1_bt_hdr := ⟨h0.target_assigned, h0.best_assigned, h0.heap_len,
            h0.unassigned, h0.q_search_idx, h0.q_search_stamp, h0.trail_end,
            h0.propagated, 0#64, backtrackHdrSet_self_zero h0 hcl0⟩
          on_cl0 := fun _ => ⟨rfl, rfl⟩
          mem := hm }⟩
    fsplit_wp (ft_bt_entry_sub_wp (ft_focus_hdr hm)
      (fun hcl_nz => flushTrail_bt_call_wp hBt hm6 hb hl hw hwat hnd hdm hinc0 hcl_nz hm hJ1)
      hCl0)

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
