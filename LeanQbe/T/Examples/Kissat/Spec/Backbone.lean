/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Backbone` (`Spec.Backbone`)

Coalesced specification module defining `Backbone` contracts and `specs` matching `Src.Backbone.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Flag & Binary-Watch Constants -/

/-- Variable active flag bit (`FL_ACTIVE = 1`). -/
@[expose] def flActive : BitVec 32 := 1#32

/-- Positive backbone candidate flag bit (`FL_BONE0 = 128`). -/
@[expose] def flBone0 : BitVec 32 := 128#32

/-- Negative backbone candidate flag bit (`FL_BONE1 = 256`). -/
@[expose] def flBone1 : BitVec 32 := 256#32

/-- Binary watch word bit (`PW_BIN_FLAG = 0x80000000`). -/
@[expose] def pwBinFlag : BitVec 32 := 0x80000000#32

/-- Binary watch literal payload mask (`PW_LIT_MASK = 0x7FFFFFFF`). -/
@[expose] def pwLitMask : BitVec 32 := 0x7FFFFFFF#32

/-! ## 2. Exact Per-Function Array Footprints (`Spec.ArrSet`) -/

/-- Exact `3`-array footprint of `kissat_schedule_backbone_candidates`. -/
@[expose] def bbSchedArrs : List ArrayFieldTag :=
  [.flags, .values, .work_stk1]

/-- Exact `2`-array footprint of `kissat_keep_backbone_candidates`. -/
@[expose] def bbKeepArrs : List ArrayFieldTag :=
  [.flags, .work_stk1]

/-- Exact `2`-array footprint of `kissat_backbone_backtrack`. -/
@[expose] def bbUnwindArrs : List ArrayFieldTag :=
  [.values, .trail]

/-- Exact `6`-array footprint of `kissat_backbone_propagate`. -/
@[expose] def bbPropArrs : List ArrayFieldTag :=
  [.values, .level, .reason, .trail, .watch_vec, .watch_stk]

/-- Exact `4`-array footprint of `kissat_backbone_analyze`. -/
@[expose] def bbAnalyzeArrs : List ArrayFieldTag :=
  [.level, .reason, .trail, .mark]

/-- Exact `10`-array footprint of `kissat_backbone_round`. -/
@[expose] def bbRoundArrs : List ArrayFieldTag :=
  [.values, .flags, .mark, .level, .reason, .trail, .watch_vec, .watch_stk, .work_stk1,
   .work_stk2]

/-- Exact `24`-array footprint of `kissat_binary_clauses_backbone`. -/
@[expose] def bbTopArrs : List ArrayFieldTag :=
  enterDenseArrs ++ [.mark, .work_stk1, .work_stk2]

/-! ## 3. Watch, Trail & Probe-Segment Invariants -/

/-- Arena-free binary watch-slice invariant for `kissat_backbone_propagate` and
`kissat_backbone_round` (`PW_BIN_FLAG` entries are sound entailed binary clauses within
`2 * cur_vars`; large entries consume `2` watch words). -/
inductive BbWatchSliceOk (F_cur : List (List Nat)) (cur_vars : Nat)
    (wstk : List (BitVec 32)) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : BbWatchSliceOk F_cur cur_vars wstk lit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& pwBinFlag) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& pwLitMask).toNat < 2 * cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat]) →
      BbWatchSliceOk F_cur cur_vars wstk lit (p + 1) rem →
      BbWatchSliceOk F_cur cur_vars wstk lit p (rem + 1)
  | large {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& pwBinFlag) = 0#32 →
      BbWatchSliceOk F_cur cur_vars wstk lit (p + 2) rem →
      BbWatchSliceOk F_cur cur_vars wstk lit p (rem + 2)

/-- Arena-free binary watch-table invariant over `0 ..< 2 * cur_vars`. -/
structure BbWatchesOk (F_cur : List (List Nat)) (cur_vars wlen : Nat)
    (wvec wstk : List (BitVec 32)) : Prop where
  bounds : ∀ l < 2 * cur_vars, watchOff wvec l + watchSize wvec l ≤ wlen
  wlen_le : wlen ≤ wstk.length
  slices : ∀ l < 2 * cur_vars,
    BbWatchSliceOk F_cur cur_vars wstk l (watchOff wvec l) (watchSize wvec l)

/-- Small-footprint multi-level backbone trail invariant preserving a level-0 prefix
`0 ..< saved0` from `(vals0, lvl0, rsns0, trl0)`. -/
structure BbTrailInv (F_cur : List (List Nat)) (cur_vars saved0 max_lvl : Nat)
    (vals0 : List (BitVec 8)) (lvl0 rsns0 trl0 : List (BitVec 32))
    (te clvl : Nat) (vals : List (BitVec 8)) (lvl rsns trl : List (BitVec 32)) : Prop where
  saved0_le : saved0 ≤ te
  cur_le_max : clvl ≤ max_lvl
  lvl0_zero : ∀ i < saved0, (lvl0[(trl0[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
  vals0_dom : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 = 0#8 ∨ vals0[l]?.getD 0#8 = 1#8 ∨ vals0[l]?.getD 0#8 = 0xFF#8
  vals0_neg_iff : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 = 0xFF#8 ↔ vals0[l ^^^ 1]?.getD 0#8 = 1#8
  vals0_lvl_zero : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0
  vals0_l0_entails : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 = 1#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  trl_prefix : ∀ i < saved0, trl[i]? = trl0[i]?
  vals_prefix : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 ≠ 0#8 → vals[l]?.getD 0#8 = vals0[l]?.getD 0#8
  vals_hi : ∀ l, 2 * cur_vars ≤ l → vals[l]? = vals0[l]?
  lvl_prefix : ∀ i < saved0,
    let v := (trl0[i]?.getD 0#32).toNat / 2
    lvl[v]? = lvl0[v]? ∧ rsns[v]? = rsns0[v]?
  lvl_vals0_prefix : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 = 1#8 → lvl[l / 2]? = lvl0[l / 2]? ∧ rsns[l / 2]? = rsns0[l / 2]?
  trl_new_unassigned0 : ∀ k, saved0 ≤ k → k < te →
    vals0[(trl[k]?.getD 0#32).toNat]?.getD 0#8 = 0#8 ∧
    vals0[(trl[k]?.getD 0#32).toNat ^^^ 1]?.getD 0#8 = 0#8
  trl_lits_lt : ∀ i < te, (trl[i]?.getD 0#32).toNat < 2 * cur_vars
  trl_vars_nodup : ∀ i j, i < te → j < te →
    (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j
  trl_vals_ok : ∀ i < te,
    let l := (trl[i]?.getD 0#32).toNat
    vals[l]?.getD 0#8 = 1#8 ∧ vals[l ^^^ 1]?.getD 0#8 = 0xFF#8
  vals_dom : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  vals_neg_iff : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0xFF#8 ↔ vals[l ^^^ 1]?.getD 0#8 = 1#8
  vals_true_new : ∀ l < 2 * cur_vars,
    vals0[l]?.getD 0#8 = 0#8 → vals[l]?.getD 0#8 = 1#8 →
    ∃ i, saved0 ≤ i ∧ i < te ∧ (trl[i]?.getD 0#32).toNat = l
  lvl_le_max : ∀ i < te, (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ max_lvl
  l0_entails : ∀ i < te,
    (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(trl[i]?.getD 0#32).toNat])

/-- Active probe-level binary-reason DAG invariant on `trl[saved ..< te)`. -/
@[expose] def BackboneProbeSeg (F_cur : List (List Nat)) (cur_vars te : Nat)
    (lvl rsns trl : List (BitVec 32)) (saved target_lvl : Nat) : Prop :=
  saved < te ∧
  (∀ i < saved, (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < target_lvl) ∧
  (∀ i, saved ≤ i → i < te →
    let p := (trl[i]?.getD 0#32).toNat
    (lvl[p / 2]?.getD 0#32).toNat = target_lvl ∧
    (saved < i →
      let rsn := rsns[p / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& pwBinFlag) ≠ 0#32 ∧
      let not_q := (rsn &&& pwLitMask).toNat
      not_q < 2 * cur_vars ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [p, not_q]) ∧
      ∃ m, saved ≤ m ∧ m < i ∧ (trl[m]?.getD 0#32).toNat = not_q ^^^ 1))

/-! ## 4. Factored Pre/Post Contracts for the `7` `Backbone` Functions -/

/-- Bounds required by `kissat_schedule_backbone_candidates`. -/
structure BbSchedOk (h : FullHdr) (fl : List (BitVec 32)) (vals : List (BitVec 8))
    (ws1 : List (BitVec 32)) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 29
  fl_len : h.cur_vars.toNat ≤ fl.length
  fl_lt : fl.length < 2 ^ 62
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length
  vals_lt : vals.length < 2 ^ 62
  ws1_len : 2 * h.cur_vars.toNat ≤ ws1.length
  ws1_lt : ws1.length < 2 ^ 62

/-- Bounds required by `kissat_keep_backbone_candidates`. -/
structure BbKeepOk (cand_n : Nat) (fl ws1 : List (BitVec 32)) : Prop where
  cand_le : cand_n ≤ ws1.length
  ws1_lt : ws1.length < 2 ^ 62
  fl_lt : fl.length < 2 ^ 62
  cands_lt : ∀ i < cand_n, (ws1[i]?.getD 0#32).toNat / 2 < fl.length

/-- Bounds required by `kissat_backbone_backtrack`. -/
structure BbUnwindOk (h : FullHdr) (saved : Nat) (vals : List (BitVec 8))
    (trl : List (BitVec 32)) : Prop where
  saved_le : saved ≤ h.trail_end.toNat
  te_le : h.trail_end.toNat ≤ trl.length
  trl_lt : trl.length < 2 ^ 62
  vals_lt : vals.length < 2 ^ 62
  lits_in : ∀ i, saved ≤ i → i < h.trail_end.toNat →
    let ul := (trl[i]?.getD 0#32).toNat
    ul < vals.length ∧ ul ^^^ 1 < vals.length

/-- Exact pointwise `vals` update performed by `kissat_backbone_backtrack` over `[saved ..< te)`.
-/
@[expose] def BbUnwindValsEq (saved te : Nat) (trl : List (BitVec 32))
    (vals vals' : List (BitVec 8)) : Prop :=
  vals'.length = vals.length ∧
  (∀ i, saved ≤ i → i < te →
    let ul := (trl[i]?.getD 0#32).toNat
    vals'[ul]?.getD 0#8 = 0#8 ∧ vals'[ul ^^^ 1]?.getD 0#8 = 0#8) ∧
  (∀ l, (∀ i, saved ≤ i → i < te →
      l ≠ (trl[i]?.getD 0#32).toNat ∧ l ≠ (trl[i]?.getD 0#32).toNat ^^^ 1) →
    vals'[l]? = vals[l]?)

/-- Header and length bounds for `kissat_backbone_propagate`. -/
structure BbPropHdrOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  arrs_ok : ArrLensOk h bbPropArrs vs

/-- Precondition of `kissat_backbone_propagate`. -/
structure BbPropPre (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) : Prop where
  hdr_ok : BbPropHdrOk h vs
  trail_inv : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
    h.trail_end.toNat h.cur_level.toNat vs.values vs.level vs.reason vs.trail
  watches_ok : BbWatchesOk F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  saved0_le : saved0 ≤ prop_start
  prop_le : prop_start ≤ h.trail_end.toNat
  lvl_mode :
    (h.cur_level.toNat = 0 ∧ ∀ i, prop_start ≤ i → i < h.trail_end.toNat →
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) ∨
    (0 < h.cur_level.toNat ∧ h.cur_level.toNat ≤ h.max_vars.toNat)

/-- Postcondition of `kissat_backbone_propagate`. -/
structure BbPropPost (F_cur : List (List Nat)) (h h' : FullHdr) (vs vs' : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (ok : Bool) : Prop where
  hdr_eq : ∃ te' c0' c1' asz' st',
    h' = ((((h.set_trail_end te').set_confl_lit0 c0').set_confl_lit1 c1').set_ant_sz
      asz').set_search_ticks st'
  arrs_eq : ∃ vals' lvl' rsns' trl',
    vs' = { vs with values := vals', level := lvl', reason := rsns', trail := trl' }
  hdr_ok : BbPropHdrOk h' vs'
  trail_inv : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
    h'.trail_end.toNat h.cur_level.toNat vs'.values vs'.level vs'.reason vs'.trail
  te_mono : h.trail_end.toNat ≤ h'.trail_end.toNat
  trl_prefix : ∀ i < h.trail_end.toNat, vs'.trail[i]? = vs.trail[i]?
  lvl_rsn_prefix : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs'.level[v]? = vs.level[v]? ∧ vs'.reason[v]? = vs.reason[v]?
  probe_seg_pres : ∀ saved, saved0 ≤ saved → saved ≤ prop_start → 0 < h.cur_level.toNat →
    BackboneProbeSeg F_cur h.cur_vars.toNat h.trail_end.toNat vs.level vs.reason vs.trail
      saved h.cur_level.toNat →
    BackboneProbeSeg F_cur h.cur_vars.toNat h'.trail_end.toNat vs'.level vs'.reason vs'.trail
      saved h.cur_level.toNat
  on_confl : ok = false →
    h'.confl_lit0.toNat < 2 * h.cur_vars.toNat ∧
    h'.confl_lit1.toNat < 2 * h.cur_vars.toNat ∧
    vs'.values[h'.confl_lit0.toNat]?.getD 0#8 = 0xFF#8 ∧
    vs'.values[h'.confl_lit1.toNat]?.getD 0#8 = 0xFF#8 ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [h'.confl_lit0.toNat, h'.confl_lit1.toNat]) ∧
    ∃ idx0, prop_start ≤ idx0 ∧ idx0 < h'.trail_end.toNat ∧
      (vs'.trail[idx0]?.getD 0#32).toNat = h'.confl_lit0.toNat ^^^ 1

/-- Header and length bounds for `kissat_backbone_analyze`. -/
structure BbAnalyzeHdrOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.max_vars.toNat
  arrs_ok : ArrLensOk h bbAnalyzeArrs vs

/-- Trail structural precondition factored out of `BbAnalyzePre`. -/
structure BbAnalyzeTrailOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) : Prop where
  mrk_zero : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8
  saved0_lvl0 : ∀ i < h.res_sz.toNat,
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
  trl_lits_lt : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trl_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j
  l0_entails : ∀ i < h.trail_end.toNat,
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat])

/-- Precondition of `kissat_backbone_analyze`. -/
structure BbAnalyzePre (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (c0 c1 : BitVec 32) (saved : Nat) : Prop where
  hdr_ok : BbAnalyzeHdrOk h vs
  trail_ok : BbAnalyzeTrailOk F_cur h vs
  saved0_le : h.res_sz.toNat ≤ saved
  cur_level_pos : 0 < h.cur_level.toNat
  probe_seg : BackboneProbeSeg F_cur h.cur_vars.toNat h.trail_end.toNat
    vs.level vs.reason vs.trail saved h.cur_level.toNat
  rsn_sav : vs.reason[(vs.trail[saved]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  c0_lt : c0.toNat < 2 * h.cur_vars.toNat
  c1_lt : c1.toNat < 2 * h.cur_vars.toNat
  ent_c : (cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat, c1.toNat])
  idx0_ex : ∃ idx0, saved ≤ idx0 ∧ idx0 < h.trail_end.toNat ∧
    (vs.trail[idx0]?.getD 0#32).toNat = c0.toNat ^^^ 1
  idx1_ex :
    ((vs.level[c1.toNat / 2]?.getD 0#32).toNat = 0 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1])) ∨
    ∃ idx1 < h.trail_end.toNat,
      (vs.trail[idx1]?.getD 0#32).toNat = c1.toNat ^^^ 1

/-- Postcondition of `kissat_backbone_analyze`. -/
structure BbAnalyzePost (F_cur : List (List Nat)) (h : FullHdr)
    (uip : BitVec 32) (mrk' : List (BitVec 8)) : Prop where
  mrk_len : mrk'.length = h.max_vars.toNat
  mrk_zero : ∀ v < h.max_vars.toNat, mrk'[v]?.getD 0#8 = 0#8
  uip_sound : uip ≠ 0xFFFFFFFF#32 →
    uip.toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [uip.toNat ^^^ 1])

/-- Header and length bounds for `kissat_backbone_round`. -/
structure BbRoundHdrOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  arrs_ok : ArrLensOk h bbRoundArrs vs

/-- Level-0 trail soundness over `bbRoundArrs` arrays (`values`, `level`, `reason`, `trail`). -/
structure BbRoundTrailOk (F_cur : List (List Nat)) (cur_vars te : Nat)
    (vals : List (BitVec 8)) (lvl trl : List (BitVec 32)) : Prop where
  trl_lits_lt : ∀ i < te, (trl[i]?.getD 0#32).toNat < 2 * cur_vars
  trl_vars_nodup : ∀ i j, i < te → j < te →
    (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j
  vals_dom : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  vals_neg_iff : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 0xFF#8 ↔ vals[l ^^^ 1]?.getD 0#8 = 1#8
  trail_vals_true : ∀ i < te, vals[(trl[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_lvl_zero : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 1#8 → (lvl[l / 2]?.getD 0#32).toNat = 0
  vals_level0_sound : ∀ l < 2 * cur_vars,
    vals[l]?.getD 0#8 = 1#8 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])

/-- Precondition of `kissat_backbone_round`. -/
structure BbRoundPre (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (cand_n : Nat) : Prop where
  hdr_ok : BbRoundHdrOk h vs
  cur_level_zero : h.cur_level = 0#64
  trail_ok : BbRoundTrailOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values vs.level vs.trail
  watches_ok : BbWatchesOk F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  mrk_zero : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8
  cand_le : cand_n ≤ 2 * h.cur_vars.toNat
  cands_lt : ∀ i < cand_n, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

/-- Exact header modification envelope of `kissat_backbone_round`. -/
@[expose] def BbRoundHdrRel (h h' : FullHdr) : Prop :=
  ∃ asz' c0' c1' rsz' st',
    h' = ((((h.set_ant_sz asz').set_confl_lit0 c0').set_confl_lit1 c1').set_res_sz
      rsz').set_search_ticks st'

/-- Postcondition of `kissat_backbone_round`. -/
structure BbRoundPost (F_cur : List (List Nat)) (h h' : FullHdr) (vs vs' : ArrVals)
    (keep : Nat) : Prop where
  hdr_rel : BbRoundHdrRel h h'
  hdr_ok : BbRoundHdrOk h' vs'
  trail_inv : BbTrailInv F_cur h.cur_vars.toNat h.trail_end.toNat 0
    vs.values vs.level vs.reason vs.trail
    h'.trail_end.toNat h'.cur_level.toNat vs'.values vs'.level vs'.reason vs'.trail
  mrk_zero : ∀ v < h.max_vars.toNat, vs'.mark[v]?.getD 0#8 = 0#8
  watch_vec_eq : vs'.watch_vec = vs.watch_vec
  watch_stk_eq : vs'.watch_stk = vs.watch_stk
  keep_le : keep ≤ 2 * h.cur_vars.toNat
  keep_lt : ∀ i < keep, (vs'.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  ucnt_le : (h'.res_sz &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 2 * h.cur_vars.toNat
  ucnt_ok : ∀ i < (h'.res_sz &&& 0x7FFFFFFFFFFFFFFF#64).toNat,
    (vs'.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs'.work_stk2[i]?.getD 0#32).toNat])

/-- Option D header frame preserved by `kissat_binary_clauses_backbone` (identical to
`DenseHdrFrame` except `delayed_len` may increase when unary clauses are queued). -/
structure BbHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_vars : h'.cur_vars = h.cur_vars
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  extend_len : h'.extend_len = h.extend_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val
  first_reducible : h'.first_reducible = h.first_reducible

/-- Combined `bbTopArrs` + `M6HdrExt` precondition for `kissat_binary_clauses_backbone`. -/
structure BbTopOk (hp : BitVec 64) (h : FullHdr) (F0 : CNF Nat)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6_geom : M6Geom hp ext
  bounds : DenseHdrBounds h
  m6_caps : DenseM6CapBounds h
  arrs_ok : ArrLensOk h bbTopArrs vs
  witness : ∃ F_cur, CoreWitnessInv F0 F_cur h vs
  watch_ok : h.oom = 0#64 → DenseWatchLargeOk h vs
  mrk_zero : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned_wf : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  dense_zero : h.dense_mode = 0#64

/-- Combined postcondition for `kissat_binary_clauses_backbone`. -/
structure BbTopPost (hp : BitVec 64) (h h' : FullHdr) (F0 : CNF Nat)
    (ext ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  top_ok : BbTopOk hp h' F0 ext' vs'
  hdr_fr : BbHdrFrame h h'
  ext_rel : M6ExtW2aRel ext ext'
  cur_level_zero : h'.cur_level = 0#64
  probing_eq : h'.probing = h.probing
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  lit_mark_eq : vs'.lit_mark = vs.lit_mark
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  res_cases : r = 1#64 ∨ r = 20#64
  unsat_on_20 : r = 20#64 → F0.Unsat

/-- Small-footprint `3`-array contract for `kissat_schedule_backbone_candidates(h)`: populates
`work_stk1[0 ..< cand_n)` with active unassigned candidate literals prioritized by `FL_BONE0`/`1`,
preserving `flags`, `values`, `work_stk1.length`, and header `h`. -/
@[expose] def scheduleBackboneCandidatesSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (vals : List (BitVec 8))
      (ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      BbSchedOk h fl vals ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (cand_n : BitVec 64) (ws1' : List (BitVec 32)) (m' : Mem 64),
        cand_n.toNat ≤ 2 * h.cur_vars.toNat →
        ws1'.length = ws1.length →
        (∀ i < cand_n.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.work_stk1 ws1' ⋆ R) m' →
        Q (cand_n, ()) m'

/-- Small-footprint `2`-array contract for `kissat_keep_backbone_candidates(h, cand_n)`: marks
remaining active candidate literals in `flags` when none remain prioritized, preserving
`flags.length`, `work_stk1`, and header `h`. -/
@[expose] def keepBackboneCandidatesSpec : Spec [i64, i64] [] :=
  fun (hp, cand_n, ()) m Q _ =>
    ∃ (h : FullHdr) (fl ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      BbKeepOk cand_n.toNat fl ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
        fl'.length = fl.length →
        (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ R) m' →
        Q () m'

/-- Small-footprint `2`-array contract for `kissat_backbone_backtrack(h, saved, target_lvl)`:
unwinds `trail` back to `saved`, clearing `values` on popped literal pairs and setting
`trail_end := saved` and `cur_level := target_lvl`. -/
@[expose] def backboneBacktrackSpec : Spec [i64, i64, i64] [] :=
  fun (hp, saved, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (trl : List (BitVec 32)) (R : Mem 64 → Prop),
      BbUnwindOk h saved.toNat vals trl ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.trail trl ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        let h' := (h.set_trail_end saved).set_cur_level target_lvl
        BbUnwindValsEq saved.toNat h.trail_end.toNat trl vals vals' →
        (Eq (h'.At hp) ⋆ array (t := i8) h'.values vals' ⋆
          array (t := i32) h'.trail trl ⋆ R) m' →
        Q () m'

/-- Small-footprint `6`-array binary propagation contract for
`kissat_backbone_propagate(h, prop_start, stop_early)`: preserves `BbTrailInv`, extends
`BackboneProbeSeg` when `cur_level > 0`, and records a sound entailed conflict on `false`. -/
@[expose] def backbonePropagateSpec : Spec [i64, i64, .bool] [.bool] :=
  fun (hp, prop_start, _stop_early, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
      (lvl0 rsns0 trl0 : List (BitVec 32)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      BbPropPre F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbPropArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        BbPropPost F_cur h h' vs vs' prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ok →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbPropArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `4`-array binary 1UIP conflict analysis contract for
`kissat_backbone_analyze(h, c0, c1, saved)`: returns `0xFFFFFFFF#32` or a UIP literal whose
negation is entailed by `F_cur`, leaving `mark[0 ..< max_vars)` cleared and `h` untouched. -/
@[expose] def backboneAnalyzeSpec : Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, c0, c1, saved, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BbAnalyzePre F_cur h vs c0 c1 saved.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs vs ⋆ R) m ∧
      ∀ (uip : BitVec 32) (mrk' : List (BitVec 8)) (m' : Mem 64),
        BbAnalyzePost F_cur h uip mrk' →
        (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk' } ⋆ R) m' →
        Q (uip, ()) m'

/-- Small-footprint `10`-array backbone probing round contract for
`kissat_backbone_round(h, cand_n, stop_early)`: probes candidates, collects entailed unary
backbone literals into `work_stk2`, unwinds to entry level `0`, and compacts remaining
candidates in `work_stk1[0 ..< keep')`. -/
@[expose] def backboneRoundSpec : Spec [i64, i64, .bool] [i64] :=
  fun (hp, cand_n, _stop_early, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      M6Geom hp ext ∧ BbRoundPre F_cur h vs cand_n.toNat ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbRoundArrs vs ⋆ R) m ∧
      ∀ (keep' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → BbRoundPost F_cur h h' vs vs' keep'.toNat →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbRoundArrs vs' ⋆ R) m' →
        Q (keep', ()) m'

/-- Small-footprint `24`-array + `M6HdrExt` contract for
`kissat_binary_clauses_backbone(h, tick_lim)`: preserves sparse soundness (`CoreWitnessInv` at
level `0` and `dense_mode = 0`), restores `probing`, never increases `fuel`, and certifies
`F0.Unsat` whenever returning `20#64`. -/
@[expose] def binaryClausesBackboneSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      BbTopOk hp h F0 ext vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        BbTopPost hp h h' F0 ext ext' vs vs' r →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint read-only specification of `kissat_count_watches(h, lit)`.
Footprint: `FullHdr` + `watch_vec` + `watch_stk` (`2` arrays). -/
@[expose] def countWatchesSpec : Spec [i64, i32] [i64] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      OccCountOk wvec wstk lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

/-- Canonical `8`-row `SpecEntry` table matching `Src.Backbone.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_schedule_backbone_candidates", [i64],           [i64],
      scheduleBackboneCandidatesSpec, true⟩
  , ⟨"kissat_keep_backbone_candidates",     [i64, i64],      [],
      keepBackboneCandidatesSpec, true⟩
  , ⟨"kissat_backbone_backtrack",           [i64, i64, i64], [],
      backboneBacktrackSpec, true⟩
  , ⟨"kissat_backbone_propagate",           [i64, i64, .bool], [.bool],
      backbonePropagateSpec, true⟩
  , ⟨"kissat_backbone_analyze",             [i64, i32, i32, i64], [i32],
      backboneAnalyzeSpec, true⟩
  , ⟨"kissat_backbone_round",               [i64, i64, .bool], [i64],
      backboneRoundSpec, true⟩
  , ⟨"kissat_binary_clauses_backbone",      [i64, i64],      [i64],
      binaryClausesBackboneSpec, true⟩
  , ⟨"kissat_count_watches",                [i64, i32],      [i64],
      countWatchesSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Backbone
