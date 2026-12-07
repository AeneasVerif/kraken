/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Variable-Compaction Invariants & Footprint Helpers (`Spec.Compact.Base`)

Pure domain definitions, array-footprint tag lists (`Spec.ArrSet`), Option D header frame
relations (`FullHdr.CfgEq` and shrink-compatible `CompactCfgCompat`), bijection/watch/arena
compaction invariants, and deterministic `FullHdr` setter helpers shared by the `13` per-function
specifications under `Spec/Compact/*.lean`.

Zero `: Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `22`-array transitive footprint of `kissat_compact_flush_trail`
(`Backtrack.backtrack` + `PropSearch.search_propagate`, M6-threaded). -/
@[expose] def compactFlushArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec, .arena,
   .watch_stk, .phases, .phases_target, .phases_best, .heap, .pos, .q_stamp, .q_prev, .q_next,
   .score, .wsort, .delayed, .glue_used]

/-- Exact `20`-array direct footprint of `kissat_compact_variables` (`work_stk1`/`work_stk2`
read-only). -/
@[expose] def compactVarsArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .frame_dec, .phases,
   .phases_target, .phases_best, .walk_best, .score, .q_stamp, .q_prev, .q_next, .pos, .work_stk1,
   .work_stk2, .glue_used]

/-- Exact `28`-array transitive footprint of top-level `kissat_compact` (M6-threaded). -/
@[expose] def compactArrs : List ArrayFieldTag :=
  compactFlushArrs ++
    [.work_stk1, .work_stk2, .extend_stk, .last_learned, .frame_dec, .walk_best]

theorem compactFlushArrs_length : compactFlushArrs.length = 22 := by decide
theorem compactFlushArrs_nodup : compactFlushArrs.Nodup := by decide
theorem compactVarsArrs_length : compactVarsArrs.length = 20 := by decide
theorem compactVarsArrs_nodup : compactVarsArrs.Nodup := by decide
theorem compactArrs_length : compactArrs.length = 28 := by decide
theorem compactArrs_nodup : compactArrs.Nodup := by decide
theorem compactFlushArrs_subset_compactArrs : compactFlushArrs ⊆ compactArrs := by decide
theorem compactVarsArrs_subset_compactArrs : compactVarsArrs ⊆ compactArrs := by decide

/-! ## 2. Shrink-Compatible Header Config Relation (`CompactCfgCompat`) & Bounds -/

/-- Header config compatibility allowing dead-variable compaction to shrink `d.mv` and grow
`bva_cap = max_vars - d.mv`, while preserving all other `50` immutable words of `FullHdr.cfg`
(every array pointer, `nc`, `max_vars`, `min_depth`, and all buffer capacities). -/
structure CompactCfgCompat (h h' : FullHdr) : Prop where
  cfg_eq : { h'.cfg with mv := h.d.mv, bva_cap := h.bva_cap } = h.cfg
  mv_le : h'.d.mv.toNat ≤ h.d.mv.toNat
  bva_upd : (h'.d.mv = h.d.mv ∧ h'.bva_cap = h.bva_cap) ∨
    h'.d.mv.toNat + h'.bva_cap.toNat = h.max_vars.toNat

namespace CompactCfgCompat

theorem refl (h : FullHdr) : CompactCfgCompat h h :=
  ⟨rfl, Nat.le_refl _, Or.inl ⟨rfl, rfl⟩⟩

theorem of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h') : CompactCfgCompat h h' := by
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
  refine ⟨?_, by rw [hmv]; exact Nat.le_refl _, Or.inl ⟨hmv, hbva⟩⟩
  rw [← hmv, ← hbva]
  exact hc

theorem max_vars_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.max_vars = h.max_vars :=
  congrArg FullHdrCfg.max_vars hc.cfg_eq

theorem arena_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.arena = h.arena :=
  congrArg FullHdrCfg.arena hc.cfg_eq

theorem swpSchedRegion_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    swpSchedRegion h' = swpSchedRegion h :=
  swpSchedRegion_congr hc.arena_eq hc.max_vars_eq

theorem min_depth_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.min_depth = h.min_depth :=
  congrArg FullHdrCfg.min_depth hc.cfg_eq

theorem arena_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.arena_cap = h.arena_cap :=
  congrArg FullHdrCfg.arena_cap hc.cfg_eq

theorem wcap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.wcap = h.wcap :=
  congrArg FullHdrCfg.wcap hc.cfg_eq

theorem delayed_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.delayed_cap = h.delayed_cap :=
  congrArg FullHdrCfg.delayed_cap hc.cfg_eq

theorem red_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.red_cap = h.red_cap :=
  congrArg FullHdrCfg.red_cap hc.cfg_eq

theorem extend_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.extend_cap = h.extend_cap :=
  congrArg FullHdrCfg.extend_cap hc.cfg_eq

theorem scratch_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.scratch_cap = h.scratch_cap :=
  congrArg FullHdrCfg.scratch_cap hc.cfg_eq

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : CompactCfgCompat h₁ h₂) (h₂₃ : CompactCfgCompat h₂ h₃) :
    CompactCfgCompat h₁ h₃ := by
  have hcfg : { h₃.cfg with mv := h₁.d.mv, bva_cap := h₁.bva_cap } = h₁.cfg := by
    have h1 := congrArg (fun c : FullHdrCfg => { c with mv := h₁.d.mv, bva_cap := h₁.bva_cap })
      h₂₃.cfg_eq
    simpa only using h1.trans h₁₂.cfg_eq
  refine ⟨hcfg, Nat.le_trans h₂₃.mv_le h₁₂.mv_le, ?_⟩
  rcases h₂₃.bva_upd with ⟨hm23, hb23⟩ | hsum23
  · rcases h₁₂.bva_upd with ⟨hm12, hb12⟩ | hsum12
    · exact Or.inl ⟨hm23.trans hm12, hb23.trans hb12⟩
    · exact Or.inr (by rw [hm23, hb23]; exact hsum12)
  · exact Or.inr (by rw [hsum23, h₁₂.max_vars_eq])

theorem expectedArrLen_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') (a : ArrayFieldTag) :
    expectedArrLen h' a = expectedArrLen h a := by
  have hmv := hc.max_vars_eq
  have hmd := hc.min_depth_eq
  have hac := hc.arena_cap_eq
  have hwc := hc.wcap_eq
  have hdc := hc.delayed_cap_eq
  have hrc := hc.red_cap_eq
  have hec := hc.extend_cap_eq
  have hsc := hc.scratch_cap_eq
  cases a <;> simp only [expectedArrLen, hmv, hmd, hac, hwc, hdc, hrc, hec, hsc]

theorem ptr_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') (a : ArrayFieldTag) :
    ArrayFieldTag.ptr h' a = ArrayFieldTag.ptr h a := by
  let h0 : FullHdr := { h' with d := { h'.d with mv := h.d.mv }, bva_cap := h.bva_cap }
  have hc0 : h.CfgEq h0 := hc.cfg_eq
  have hp0 : ArrayFieldTag.ptr h0 a = ArrayFieldTag.ptr h a := ArrayFieldTag.ptr_congr_hdr hc0 a
  have hpe : ArrayFieldTag.ptr h0 a = ArrayFieldTag.ptr h' a := by cases a <;> rfl
  exact hpe.symm.trans hp0

theorem arrSet_congr {h h' : FullHdr} (hc : CompactCfgCompat h h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h as vs = ArrSet h' as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [arrAtom_eq_array, hc.ptr_eq a]

end CompactCfgCompat

/-- Decision-literal bounds for `frame_dec[1 ..= cur_level]`. -/
@[expose] def FrameDecOk (h : FullHdr) (fd : List (BitVec 32)) : Prop :=
  ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → (fd[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

/-- Core header bounds shared by top-level `kissat_compact` (`DenseHdrBounds`,
`extend_cap`/`extend_len`, and `delayed_cap`). -/
structure CompactHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound

/-- Header frame preserved by top-level `kissat_compact` (`CompactCfgCompat` + untouched
non-compacted cursor/DIMACS words). -/
structure CompactHdrFrame (h h' : FullHdr) : Prop where
  compat : CompactCfgCompat h h'
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  d_cur : h'.d.cur = h.d.cur
  d_val : h'.d.val = h.d.val

namespace CompactHdrFrame

theorem refl (h : FullHdr) : CompactHdrFrame h h :=
  ⟨CompactCfgCompat.refl h, rfl, rfl, rfl, rfl, rfl⟩

theorem of_dense {h h' : FullHdr} (hf : DenseHdrFrame h h') : CompactHdrFrame h h' :=
  ⟨CompactCfgCompat.of_cfgEq hf.cfg, hf.tmp_len, hf.min_clr_len, hf.delayed_len,
   hf.d_cur, hf.d_val⟩

theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : CompactHdrFrame h₁ h₂) (h₂₃ : CompactHdrFrame h₂ h₃) : CompactHdrFrame h₁ h₃ :=
  ⟨h₁₂.compat.trans h₂₃.compat, h₂₃.tmp_len.trans h₁₂.tmp_len,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

end CompactHdrFrame

/-! ## 3. Deterministic `FullHdr` Setter Helpers -/

/-- Header state after `kissat_compact_arena` updates its `9` mutable header words. -/
@[expose] def compactArenaUpdHdr (h : FullHdr)
    (al' fred' ni' nr' wl' wu' nb' oom' : BitVec 64) : FullHdr :=
  { h with
    arena_len := al', arena_garbage := 0#64, first_reducible := fred',
    num_irred := ni', num_redundant := nr', wlen := wl', wusable := wu',
    num_binary := nb', oom := oom' }

/-- Header state after `kissat_compact_variables` updates trail/conflict/queue cursors,
`target_assigned`/`best_assigned`/`cur_vars`/`unassigned`, and conditionally shrinks `d.mv` and
grows `bva_cap = max_vars - ncv`. -/
@[expose] def compactVarsUpdHdr (h : FullHdr)
    (ncv tgt_asg bst_asg n_unass qsi' : BitVec 64) : FullHdr :=
  let h1 : FullHdr :=
    { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end,
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated,
      unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64,
      q_search_idx := qsi', target_assigned := tgt_asg,
      best_assigned := bst_asg, cur_vars := ncv, unassigned := n_unass }
  if ncv.toNat < h.d.mv.toNat then
    { h1 with d := { h1.d with mv := ncv }, bva_cap := h.max_vars - ncv }
  else h1

/-- Header state after `kissat_compact_queue` updates its `5` VMTF queue words. -/
@[expose] def compactQueueUpdHdr (h : FullHdr)
    (qf' ql' qsi' qss' qcs' : BitVec 64) : FullHdr :=
  { h with
    q_first := qf', q_last := ql', q_search_idx := qsi',
    q_search_stamp := qss', q_cur_stamp := qcs' }

theorem compactVarsUpdHdr_compat {h : FullHdr}
    {ncv tgt_asg bst_asg n_unass qsi' : BitVec 64}
    (hncv : ncv.toNat ≤ h.max_vars.toNat) :
    CompactCfgCompat h (compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi') := by
  unfold compactVarsUpdHdr
  dsimp only
  by_cases hlt : ncv.toNat < h.d.mv.toNat
  · simp only [hlt, ↓reduceIte]
    refine ⟨rfl, Nat.le_of_lt hlt, Or.inr ?_⟩
    change ncv.toNat + (h.max_vars - ncv).toNat = h.max_vars.toNat
    have hsub : (h.max_vars - ncv).toNat = h.max_vars.toNat - ncv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hncv)]
    omega
  · simp only [hlt, ↓reduceIte]
    exact ⟨rfl, Nat.le_refl _, Or.inl ⟨rfl, rfl⟩⟩

theorem compactVarsUpdHdr_mv_le (h : FullHdr) (ncv tgt_asg bst_asg n_unass qsi' : BitVec 64) :
    (compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi').d.mv.toNat ≤ ncv.toNat := by
  unfold compactVarsUpdHdr
  dsimp only
  by_cases hlt : ncv.toNat < h.d.mv.toNat
  · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt hlt

/-! ## 4. Pure Compaction Bijection, Binary-Watch & Arena Invariants -/

/-- Bijection between surviving variables `[0 ..< ncv)` and non-eliminated surviving variables in
`[0 ..< old_cv)` stored in `map` (`work_stk1`) and `inv` (`work_stk2`). -/
structure CompactBijOk (old_cv ncv : Nat) (vals : List (BitVec 8))
    (map inv : List (BitVec 32)) : Prop where
  ncv_le : ncv ≤ old_cv
  old_cv_lt : old_cv < 0x7FFFFFFF
  map_ok : ∀ ov < old_cv,
    map[ov]? = some 0xFFFFFFFF#32 ∨
    ∃ nv < ncv, nv ≤ ov ∧
      map[ov]? = some (BitVec.ofNat 32 nv) ∧ inv[nv]? = some (BitVec.ofNat 32 ov)
  inv_ok : ∀ nv < ncv,
    ∃ ov < old_cv, nv ≤ ov ∧
      inv[nv]? = some (BitVec.ofNat 32 ov) ∧ map[ov]? = some (BitVec.ofNat 32 nv)

/-- Pre-remap compacted binary watch slice for old literal `olit` (`< 2 * old_cv`). -/
inductive CompactPreBinSliceOk (ncv : Nat) (inv : List (BitVec 32))
    (F_cur : List (List Nat)) (wstk : List (BitVec 32)) (olit : Nat) : Nat → Nat → Prop where
  | empty {p} : CompactPreBinSliceOk ncv inv F_cur wstk olit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * ncv →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [olit, compactUnmapLit inv (w0 &&& 0x7FFFFFFF#32).toNat]) →
      CompactPreBinSliceOk ncv inv F_cur wstk olit (p + 1) rem →
      CompactPreBinSliceOk ncv inv F_cur wstk olit p (rem + 1)

/-- Post-remap binary-only watch slice for new literal `nlit` (`< 2 * ncv`). -/
inductive CompactUnmapBinSliceOk (ncv : Nat) (inv : List (BitVec 32))
    (F_cur : List (List Nat)) (wstk : List (BitVec 32)) (nlit : Nat) : Nat → Nat → Prop where
  | empty {p} : CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p 0
  | bin {p rem w0} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * ncv →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [compactUnmapLit inv nlit,
          compactUnmapLit inv (w0 &&& 0x7FFFFFFF#32).toNat]) →
      CompactUnmapBinSliceOk ncv inv F_cur wstk nlit (p + 1) rem →
      CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p (rem + 1)

/-- Complete compacted binary-only watch invariant over `[0 ..< 2 * ncv)` with zeroed tail
`[2 * ncv ..< 2 * cur_vars)`. -/
structure CompactUnmapBinsOk (ncv : Nat) (inv : List (BitVec 32))
    (F_cur : List (List Nat)) (cur_vars wlen : Nat)
    (wvec wstk : List (BitVec 32)) : Prop where
  layout : WatchStackLayout cur_vars wlen wvec wstk
  empty_hi : ∀ l, 2 * ncv ≤ l → l < 2 * cur_vars → watchSize wvec l = 0
  slices : ∀ l < 2 * ncv,
    CompactUnmapBinSliceOk ncv inv F_cur wstk l (watchOff wvec l) (watchSize wvec l)

/-- Compacted large-clause arena invariant under `compactUnmapLit inv`. -/
structure CompactArenaOk (ncv : Nat) (inv : List (BitVec 32))
    (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)) : Prop where
  len_ok : alen = 0 ∨ 3 ≤ alen
  refs_wf : ∀ r ∈ arenaClauseRefs ar alen,
    r + 3 ≤ alen ∧ 3 ≤ arenaClauseSize ar r ∧
    r + 3 + arenaClauseSize ar r ≤ arenaNextOff ar alen r ∧
    arenaNextOff ar alen r ≤ alen ∧
    (arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r + 3 ≤ alen)
  no_shrk : ∀ r ∈ arenaClauseRefs ar alen, (arenaHdr ar r &&& 0x00800000#32) = 0#32
  no_garb : ∀ r ∈ arenaClauseRefs ar alen, (arenaHdr ar r &&& 0x00080000#32) = 0#32
  srch_2 : ∀ r ∈ arenaClauseRefs ar alen, (ar[r + 1]?.getD 0#32).toNat = 2
  lits_lt : ∀ r ∈ arenaClauseRefs ar alen, ∀ l ∈ arenaClauseLits ar r, l < 2 * ncv
  nodup : ∀ r ∈ arenaClauseRefs ar alen, ((arenaClauseLits ar r).map (· / 2)).Nodup
  entails : ∀ r ∈ arenaClauseRefs ar alen,
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits ar r).map (compactUnmapLit inv)))

/-! ## 5. Small-Footprint Per-Function Bounds & Pre/Post Packages -/

/-- Bounds and array lengths for `kissat_compact_mark_live` (`6` arrays). -/
structure CompactMarkLiveOk (h : FullHdr) (vals : List (BitVec 8))
    (fl wvec wstk ar ws1 : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  ar_len : ar.length = h.arena_cap.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  watch_bounds : ∀ l < 2 * h.cur_vars.toNat, watchOff wvec l + watchSize wvec l ≤ h.wlen.toNat

/-- Bounds and array lengths for `kissat_compact_assign_map` (`5` arrays). -/
structure CompactAssignMapOk (h : FullHdr) (vals : List (BitVec 8))
    (fl lvl ws1 ws2 : List (BitVec 32)) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 0x7FFFFFFF
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length
  vals_lt : vals.length < 2 ^ 62
  fl_len : h.cur_vars.toNat ≤ fl.length
  fl_lt : fl.length < 2 ^ 62
  lvl_len : h.cur_vars.toNat ≤ lvl.length
  lvl_lt : lvl.length < 2 ^ 62
  ws1_len : h.cur_vars.toNat ≤ ws1.length
  ws1_lt : ws1.length < 2 ^ 62
  ws2_len : h.cur_vars.toNat ≤ ws2.length
  ws2_lt : ws2.length < 2 ^ 62

/-- Bounds and array lengths for `kissat_compact_record_extend` (`4` arrays). -/
structure CompactRecordExtOk (h : FullHdr) (old_cv ncv : BitVec 64)
    (vals : List (BitVec 8)) (lvl ws2 extStk : List (BitVec 32)) : Prop where
  old_cv_lt : old_cv.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  cur_vars_eq : h.cur_vars = old_cv
  ncv_le : ncv.toNat ≤ old_cv.toNat
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  vals_len : 2 * old_cv.toNat ≤ vals.length
  vals_lt : vals.length < 2 ^ 62
  lvl_len : old_cv.toNat ≤ lvl.length
  lvl_lt : lvl.length < 2 ^ 62
  ws2_len : ncv.toNat ≤ ws2.length
  ws2_lt : ws2.length < 2 ^ 62
  extStk_len : extStk.length = h.extend_cap.toNat

/-- Bounds and array lengths for `kissat_compact_binaries` (`5` arrays). -/
structure CompactBinsOk (h : FullHdr) (old_cv ncv : BitVec 64)
    (vals : List (BitVec 8)) (lvl ws1 wvec wstk : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_eq : h.cur_vars = old_cv
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  ncv_le : ncv.toNat ≤ old_cv.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat

/-- Optional trail-reason preservation precondition for `kissat_compact_arena`, vacuous when
every assigned variable has `lvl[v] = 0`. -/
@[expose] def CompactReasonPre (old_cv alen : Nat) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (lvl rsns ws1 : List (BitVec 32)) : Prop :=
  ∀ v < old_cv, ∀ s < 2,
    let p := 2 * v + s
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    vals[p]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
    vals[p ^^^ 1]?.getD 0#8 = 0xFF#8 ∧
    (ws1[v]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    r0.toNat ∈ arenaClauseRefs ar alen ∧
    arenaClauseGarb ar r0.toNat = false ∧
    (arenaHdr ar r0.toNat &&& 0x00200000#32) ≠ 0#32 ∧
    p ∈ arenaClauseLits ar r0.toNat ∧
    (∀ q ∈ arenaClauseLits ar r0.toNat, q ≠ p →
      vals[q]?.getD 0#8 = 0xFF#8 ∧
      ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨
        ((ws1[q / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧ q / 2 < old_cv))) ∧
    2 ≤ (arenaClauseLits ar r0.toNat).countP (fun q => 0 < (lvl[q / 2]?.getD 0#32).toNat)

/-- Reason update postcondition for `kissat_compact_arena` when `ast = 0#64`: non-arena/unused
reasons stay unchanged, while active non-binary reasons are either promoted to binary `(q |||
0x80000000)` or redirected to their compacted clause ref `r1`. -/
@[expose] def CompactReasonPost (F_cur : List (List Nat)) (old_cv ncv : Nat)
    (inv : List (BitVec 32)) (al' : Nat) (ar ar' : List (BitVec 32))
    (vals : List (BitVec 8)) (lvl rsns rsns' ws1 : List (BitVec 32)) : Prop :=
  (∀ v < old_cv,
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    (r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 ∨
      (lvl[v]?.getD 0#32).toNat = 0 ∨
      (vals[2 * v]?.getD 0#8 = 0#8 ∧ vals[2 * v + 1]?.getD 0#8 = 0#8)) →
    rsns'[v]? = rsns[v]?) ∧
  (∀ v < old_cv, ∀ s < 2,
    let p := 2 * v + s
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    vals[p]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
    (∃ q ∈ arenaClauseLits ar r0.toNat,
      q ≠ p ∧ 0 < (lvl[q / 2]?.getD 0#32).toNat ∧ q / 2 < old_cv ∧
      (ws1[q / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
      rsns'[v]? = some ((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [p, q])) ∨
    (let r1 := rsns'[v]?.getD 0xFFFFFFFF#32;
     r1 ≠ 0xFFFFFFFF#32 ∧ (r1 &&& 0x80000000#32) = 0#32 ∧
      r1.toNat ∈ arenaClauseRefs ar' al' ∧
      arenaClauseGarb ar' r1.toNat = false ∧
      (∀ nq ∈ arenaClauseLits ar' r1.toNat, nq < 2 * ncv) ∧
      (∃ np ∈ arenaClauseLits ar' r1.toNat, compactUnmapLit inv np = p) ∧
      (∀ nq ∈ arenaClauseLits ar' r1.toNat,
        compactUnmapLit inv nq ∈ arenaClauseLits ar r0.toNat ∧
        (compactUnmapLit inv nq = p ∨
          (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
           compactUnmapLit inv nq ≠ p)))))

/-- Precondition package for `kissat_compact_arena` (`9` arrays: `arena`, `values`, `level`,
`reason`, `work_stk1`, `watch_vec`, `watch_stk`, `last_learned`, `wsort`). -/
structure CompactArenaPre (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat)
    (inv : List (BitVec 32)) (h : FullHdr) (old_cv : BitVec 64)
    (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_eq : h.cur_vars = old_cv
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  ar_len : ar.length = h.arena_cap.toNat
  vals_len : vals.length = 2 * h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  rsns_len : rsns.length = h.max_vars.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  wvec_len : wvec.length = 4 * h.max_vars.toNat
  wstk_len : wstk.length = h.wcap.toNat
  ll_len : ll.length = 16
  ws_len : ws.length = 2 * h.max_vars.toNat
  ext_sound : ExtUnsatSound F0 old_cv.toNat F_cur
  arena_inv : ArenaClausesInv F_cur old_cv.toNat h.arena_len.toNat ar
  nodup : ArenaVarsNodup h.arena_len.toNat ar
  dense_zero : h.dense_mode = 0#64
  ncv_le : ncv ≤ old_cv.toNat
  bij : CompactBijOk old_cv.toNat ncv vals ws1 inv
  vals_tri : ∀ l < 2 * old_cv.toNat,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8
  false_entails : ∀ l < 2 * old_cv.toNat,
    (lvl[l / 2]?.getD 0#32).toNat = 0 →
    vals[l]?.getD 0#8 = 0xFF#8 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])
  bins_ok : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat h.wlen.toNat wvec wstk
  reasons_pre : CompactReasonPre old_cv.toNat h.arena_len.toNat ar vals lvl rsns ws1

/-- Postcondition package for `kissat_compact_arena`. -/
structure CompactArenaPost (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat)
    (inv : List (BitVec 32)) (h : FullHdr) (old_cv ast al' wl' oom' : BitVec 64)
    (ar ar' : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns rsns' ws1 wvec wvec' wstk wstk' ll' ws ws' : List (BitVec 32)) : Prop where
  al_le : al'.toNat ≤ h.arena_cap.toNat
  wl_le : wl'.toNat ≤ h.wcap.toNat
  ar_len : ar'.length = ar.length
  rsns_len : rsns'.length = rsns.length
  wvec_len : wvec'.length = wvec.length
  wstk_len : wstk'.length = wstk.length
  ll_len : ll'.length = 16
  ws_len : ws'.length = ws.length
  ret_cases : ast = 0#64 ∨ ast = 2#64 ∨ ast = 3#64
  unsat_of_2 : ast = 2#64 → F0.Unsat
  oom_of_3 : ast = 3#64 → oom' = 1#64
  bins_ok : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl'.toNat wvec' wstk'
  arena_ok : CompactArenaOk ncv inv F_cur al'.toNat ar'
  last_learned_wf : LastLearnedWf al'.toNat ar' ll'
  reasons_post : ast = 0#64 →
    CompactReasonPost F_cur old_cv.toNat ncv inv al'.toNat
      ar ar' vals lvl rsns rsns' ws1

/-- Bounds and array lengths for `kissat_compact_queue` (`5` arrays). -/
structure CompactQueueOk (ncv : BitVec 64) (qs qp qn ws fl : List (BitVec 32)) : Prop where
  ncv_lt : ncv.toNat < 2 ^ 32
  qs_len : ncv.toNat ≤ qs.length
  qp_len : ncv.toNat ≤ qp.length
  qn_len : ncv.toNat ≤ qn.length
  ws_len : ncv.toNat ≤ ws.length
  fl_len : ncv.toNat ≤ fl.length

/-- Bounds and array lengths for `kissat_compact_heap` (`5` arrays). -/
structure CompactHeapOk (h : FullHdr) (ncv : BitVec 64) (sc : List (BitVec 64))
    (hparr ps fl map : List (BitVec 32)) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  ncv_le : ncv.toNat ≤ h.max_vars.toNat
  sc_len : sc.length = h.max_vars.toNat
  hp_len : hparr.length = h.max_vars.toNat
  ps_len : ps.length = h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  map_len : map.length = 2 * h.max_vars.toNat

end LeanQbe.T.Examples.Kissat.Spec.Compact
