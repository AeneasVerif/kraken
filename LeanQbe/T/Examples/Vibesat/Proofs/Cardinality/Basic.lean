/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_refute
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_uf_find
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Pigeonhole
public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Uf
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Memory Framing & Stage Invariants for `vibesat_card_refute`
(`Vibesat.Proofs.Cardinality.Basic`)

Provides:
1. `CardMem` / `CardFrame` carving and merging over `SearchPrepMem` (`tarjan_reach` split into
   `seen[0..cv)` ⋆ `pused[0..cv)` ⋆ `trTail`).
2. `CardCszInv`, `CardDegSound`, `CardSeenBound`, `ValidHoles`, `CardFlatInv`, and `CardPigeonInv`
   with pure transition lemmas for Stages 0–4.
3. Framed `kissat_arena_next` and `vibesat_card_uf_find` call adapters over `CardMem`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

/-! ## 1. `CardMem` Carving & Merging (`SearchPrepMem`) -/

/-- Exact `8`-array active spatial footprint of `vibesat_card_refute`, with `tarjan_reach` split
into `seen[0..cv)` and `pused[0..cv)`. -/
public abbrev CardMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (par csz deg seen pused : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i8) h.values vs.values ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆
  array (t := i32) h.watch_stk vs.watch_stk ⋆
  array (t := i32) h.arena vs.arena ⋆
  array (t := i32) h.work_stk1 par ⋆
  array (t := i32) h.work_stk2 csz ⋆
  array (t := i32) h.wsort deg ⋆
  array (t := i32) h.tarjan_reach seen ⋆
  array (t := i32) (h.tarjan_reach + h.cur_vars * 4#64) pused

/-- Untouched spatial frame outside `CardMem`. -/
public abbrev CardFrame (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (trTail : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) (h.tarjan_reach + h.cur_vars * 8#64) trTail ⋆
  array64 (hp - 2304#64) ext ⋆
  ArrSet h (preprocessArrs.filter (· ∉ cardArrs)) vs ⋆
  swpSchedRegion h ⋆ R

fc_unfold CardMem
fc_unfold CardFrame

private theorem bv64_mul4_eq (x : BitVec 64) :
    BitVec.ofNat 64 (4 * x.toNat) = x * 4#64 := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem bv64_add_mul4_mul4 (base x : BitVec 64) :
    base + x * 4#64 + x * 4#64 = base + x * 8#64 := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem tarjan_split_eq {base cv : BitVec 64} {tr : List (BitVec 32)}
    (h2cv : 2 * cv.toNat ≤ tr.length) :
    array (t := i32) base tr =
      (array (t := i32) base (tr.take cv.toNat) ⋆
       array (t := i32) (base + cv * 4#64) ((tr.drop cv.toNat).take cv.toNat) ⋆
       array (t := i32) (base + cv * 8#64) (tr.drop (2 * cv.toNat))) := by
  have h1 :
      tr = tr.take cv.toNat ++ (tr.drop cv.toNat).take cv.toNat ++ tr.drop (2 * cv.toNat) := by
    have ha := (List.take_append_drop cv.toNat tr).symm
    have hb := (List.take_append_drop cv.toNat (tr.drop cv.toNat)).symm
    have hdrop : (tr.drop cv.toNat).drop cv.toNat = tr.drop (2 * cv.toNat) := by
      rw [List.drop_drop, show cv.toNat + cv.toNat = 2 * cv.toNat by omega]
    rw [hdrop] at hb
    rw [List.append_assoc, ← hb, ← ha]
  have hlen1 : (tr.take cv.toNat).length = cv.toNat := by simp; omega
  have hlen2 : ((tr.drop cv.toNat).take cv.toNat).length = cv.toNat := by simp; omega
  have hb4 : i32.bytes = 4 := rfl
  calc array (t := i32) base tr
      = array (t := i32) base
          (tr.take cv.toNat ++ ((tr.drop cv.toNat).take cv.toNat ++ tr.drop (2 * cv.toNat))) := by
        rw [← List.append_assoc, ← h1]
    _ = (array (t := i32) base (tr.take cv.toNat) ⋆
         array (t := i32) (base + cv * 4#64) ((tr.drop cv.toNat).take cv.toNat) ⋆
         array (t := i32) (base + cv * 8#64) (tr.drop (2 * cv.toNat))) := by
        rw [array_append, array_append, hb4, hlen1, hlen2,
          bv64_mul4_eq cv, bv64_add_mul4_mul4 base cv, sep_assoc]

private theorem tarjan_merge_eq {base cv : BitVec 64} {seen pused trTail : List (BitVec 32)}
    (hs : seen.length = cv.toNat) (hp : pused.length = cv.toNat) :
    array (t := i32) base (seen ++ pused ++ trTail) =
      (array (t := i32) base seen ⋆
       array (t := i32) (base + cv * 4#64) pused ⋆
       array (t := i32) (base + cv * 8#64) trTail) := by
  have hb4 : i32.bytes = 4 := rfl
  rw [List.append_assoc, array_append, array_append, hb4, hs, hp,
    bv64_mul4_eq cv, bv64_add_mul4_mul4 base cv, sep_assoc]

/-- Carve `CardMem ⋆ CardFrame` out of `SearchPrepMem ⋆ R`. -/
public theorem card_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    let cv := h.cur_vars.toNat
    (CardMem hp h vs vs.work_stk1 vs.work_stk2 vs.wsort
      (vs.tarjan_reach.take cv) ((vs.tarjan_reach.drop cv).take cv) ⋆
     CardFrame hp h ext vs (vs.tarjan_reach.drop (2 * cv)) R) m := by
  dsimp only
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hl .tarjan_reach (by decide)
  unfold SearchPrepMem at hm
  rw [ArrSet.carve cardArrs cardArrs_subset_preprocessArrs preprocessArrs_nodup cardArrs_nodup]
    at hm
  simp only [cardArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  rw [tarjan_split_eq (base := h.tarjan_reach) (cv := h.cur_vars) (tr := vs.tarjan_reach)
    (by omega)] at hm
  framecalc using hm

/-- Construct updated `ArrVals` modifying only the `4` scratch arrays (`work_stk1`, `work_stk2`,
`wsort`, `tarjan_reach`). -/
@[expose] public def cardUpdateVs (vs : ArrVals) (par csz deg tr : List (BitVec 32)) : ArrVals :=
  { vs with work_stk1 := par, work_stk2 := csz, wsort := deg, tarjan_reach := tr }

private theorem cardUpdateVs_get_other (vs : ArrVals) (par csz deg tr : List (BitVec 32))
    {a : ArrayFieldTag}
    (h1 : a ≠ .work_stk1) (h2 : a ≠ .work_stk2) (h3 : a ≠ .wsort) (h4 : a ≠ .tarjan_reach) :
    cardUpdateVs vs par csz deg tr a = vs a := by
  cases a <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 |
    exact absurd rfl h3 | exact absurd rfl h4

private theorem searchSparseInv_cardUpdateVs {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {par csz deg tr : List (BitVec 32)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h (cardUpdateVs vs par csz deg tr) := by
  obtain ⟨F_cur, hw⟩ := hsp
  exact ⟨F_cur,
    { witness :=
        { ext_sound := hw.witness.ext_sound
          inconsistent_sound := hw.witness.inconsistent_sound
          arena := hw.witness.arena
          watches := hw.witness.watches
          cur_level_le := hw.witness.cur_level_le
          trail_lits_lt := hw.witness.trail_lits_lt
          trail_vars_nodup := hw.witness.trail_vars_nodup
          vals_domain := hw.witness.vals_domain
          vals_neg_iff := hw.witness.vals_neg_iff
          trail_vals_true := hw.witness.trail_vals_true
          vals_pos_on_trail := hw.witness.vals_pos_on_trail
          vals_lvl_le := hw.witness.vals_lvl_le
          dec_earliest := hw.witness.dec_earliest
          levels_inhabited := hw.witness.levels_inhabited
          vals_level0_sound := hw.witness.vals_level0_sound
          trail_pos_inv := hw.witness.trail_pos_inv
          vals_level0_rsn_none := hw.witness.vals_level0_rsn_none
          frame_trail_lt := hw.witness.frame_trail_lt
          frame_trail_mono := hw.witness.frame_trail_mono
          frame_trail_before_lt := hw.witness.frame_trail_before_lt
          reason_inv := hw.witness.reason_inv
          reason_lit_mem := hw.witness.reason_lit_mem
          srch_ok := hw.witness.srch_ok }
      watch_ok := hw.watch_ok
      frame_dec_ok := hw.frame_dec_ok
      marks_clear := hw.marks_clear
      arena_nodup := hw.arena_nodup
      last_learned := hw.last_learned
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := hw.swp_sched_len_le }⟩

/-- Merge `CardMem ⋆ CardFrame` back into `SearchPrepMem` for a `1ULL` return (preserving `h` and
`SearchSparseInv`). -/
public theorem card_merge_ret1 {F0 : CNF Nat} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    {par csz deg seen pused trTail : List (BitVec 32)} {m' : Mem 64}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hpar : par.length = 2 * h.max_vars.toNat)
    (hcsz : csz.length = 2 * h.max_vars.toNat)
    (hdeg : deg.length = 2 * h.max_vars.toNat)
    (hseen : seen.length = h.cur_vars.toNat)
    (hpused : pused.length = h.cur_vars.toNat)
    (htail : trTail.length = 2 * h.max_vars.toNat - 2 * h.cur_vars.toNat)
    (hm' : (CardMem hp h vs par csz deg seen pused ⋆ CardFrame hp h ext vs trTail R) m') :
    ∃ vs', ArrLensOk h preprocessArrs vs' ∧ SearchSparseInv F0 h vs' ∧
      (SearchPrepMem hp h ext vs' ⋆ R) m' := by
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  let tr' := seen ++ pused ++ trTail
  let vs' := cardUpdateVs vs par csz deg tr'
  have htr'_len : tr'.length = 2 * h.max_vars.toNat := by
    dsimp only [tr']; simp only [List.length_append, hseen, hpused, htail]; omega
  refine ⟨vs', ?_, searchSparseInv_cardUpdateVs hsp, ?_⟩
  · intro a ha
    by_cases h1 : a = .work_stk1
    · subst h1; exact hpar
    · by_cases h2 : a = .work_stk2
      · subst h2; exact hcsz
      · by_cases h3 : a = .wsort
        · subst h3; exact hdeg
        · by_cases h4 : a = .tarjan_reach
          · subst h4; exact htr'_len
          · rw [cardUpdateVs_get_other vs par csz deg tr' h1 h2 h3 h4]
            exact hl a ha
  · unfold SearchPrepMem
    rw [ArrSet.carve cardArrs cardArrs_subset_preprocessArrs preprocessArrs_nodup cardArrs_nodup]
    have hrest_eq :
        ArrSet h (preprocessArrs.filter (· ∉ cardArrs)) vs' =
        ArrSet h (preprocessArrs.filter (· ∉ cardArrs)) vs := by
      refine ArrSet.congr_vals fun a ha => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      have hnc : a ∉ cardArrs := ha.2
      refine cardUpdateVs_get_other vs par csz deg tr' ?_ ?_ ?_ ?_ <;>
        (intro hEq; subst hEq; exact hnc (by decide))
    rw [hrest_eq]
    simp only [cardArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, vs', cardUpdateVs]
    rw [show tr' = seen ++ pused ++ trTail from rfl,
      tarjan_merge_eq (cv := h.cur_vars) hseen hpused]
    framecalc using hm'

/-- Merge `CardMem ⋆ CardFrame` back into `SearchPrepMem` after `h->inconsistent = 1ULL` on a
`20ULL` return. -/
public theorem card_merge_ret20 {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    {par csz deg seen pused trTail : List (BitVec 32)} {m' : Mem 64}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hpar : par.length = 2 * h.max_vars.toNat)
    (hcsz : csz.length = 2 * h.max_vars.toNat)
    (hdeg : deg.length = 2 * h.max_vars.toNat)
    (hseen : seen.length = h.cur_vars.toNat)
    (hpused : pused.length = h.cur_vars.toNat)
    (htail : trTail.length = 2 * h.max_vars.toNat - 2 * h.cur_vars.toNat)
    (hm' : (Eq ((h.set_inconsistent 1#64).At hp) ⋆
      array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk1 par ⋆
      array (t := i32) h.work_stk2 csz ⋆
      array (t := i32) h.wsort deg ⋆
      array (t := i32) h.tarjan_reach seen ⋆
      array (t := i32) (h.tarjan_reach + h.cur_vars * 4#64) pused ⋆
      CardFrame hp h ext vs trTail R) m') :
    let h' := h.set_inconsistent 1#64
    ∃ vs', h.CfgEq h' ∧ SearchHdrBounds h' ∧ ArrLensOk h' preprocessArrs vs' ∧
      (SearchPrepMem hp h' ext vs' ⋆ R) m' := by
  intro h'
  have hcfg : h.CfgEq h' := rfl
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hb.dense.max_vars_lt
          arena_cap_lt := hb.dense.arena_cap_lt
          wcap_lt := hb.dense.wcap_lt
          cur_vars_le := hb.dense.cur_vars_le
          arena_len_le := hb.dense.arena_len_le
          wlen_le := hb.dense.wlen_le
          trail_end_le := hb.dense.trail_end_le
          propagated_le := hb.dense.propagated_le }
      tmp_len_le := hb.tmp_len_le
      min_clr_len_le := hb.min_clr_len_le
      mv_lt := hb.mv_lt
      nc_lt := hb.nc_lt
      bva_sum := hb.bva_sum
      delayed_cap_lt := hb.delayed_cap_lt
      red_cap_lt := hb.red_cap_lt
      extend_cap_lt := hb.extend_cap_lt
      scratch_cap_lt := hb.scratch_cap_lt }
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  let tr' := seen ++ pused ++ trTail
  let vs' := cardUpdateVs vs par csz deg tr'
  have htr'_len : tr'.length = 2 * h.max_vars.toNat := by
    dsimp only [tr']; simp only [List.length_append, hseen, hpused, htail]; omega
  have hl' : ArrLensOk h' preprocessArrs vs' := by
    intro a ha
    rw [expectedArrLen_congr_hdr hcfg a]
    by_cases h1 : a = .work_stk1
    · subst h1; exact hpar
    · by_cases h2 : a = .work_stk2
      · subst h2; exact hcsz
      · by_cases h3 : a = .wsort
        · subst h3; exact hdeg
        · by_cases h4 : a = .tarjan_reach
          · subst h4; exact htr'_len
          · rw [cardUpdateVs_get_other vs par csz deg tr' h1 h2 h3 h4]
            exact hl a ha
  refine ⟨vs', hcfg, hb', hl', ?_⟩
  unfold SearchPrepMem
  rw [← ArrSet.congr_hdr hcfg, show swpSchedRegion h' = swpSchedRegion h from rfl]
  rw [ArrSet.carve cardArrs cardArrs_subset_preprocessArrs preprocessArrs_nodup cardArrs_nodup]
  have hrest_eq :
      ArrSet h (preprocessArrs.filter (· ∉ cardArrs)) vs' =
      ArrSet h (preprocessArrs.filter (· ∉ cardArrs)) vs := by
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    have hnc : a ∉ cardArrs := ha.2
    refine cardUpdateVs_get_other vs par csz deg tr' ?_ ?_ ?_ ?_ <;>
      (intro hEq; subst hEq; exact hnc (by decide))
  rw [hrest_eq]
  simp only [cardArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, vs', cardUpdateVs]
  rw [show tr' = seen ++ pused ++ trTail from rfl, tarjan_merge_eq (cv := h.cur_vars) hseen hpused]
  framecalc using hm'

/-! ## 2. Pure Stage Invariants (Passes 1–4) -/

/-- Root component-size invariant: every root `r < cv` stores its exact component cardinality in
`csz[r]`. -/
@[expose] public def CardCszInv (cv : Nat) (par csz : List (BitVec 32)) : Prop :=
  ∀ r < cv, par[r]? = some (BitVec.ofNat 32 r) →
    (csz[r]?.getD 0#32).toNat = (compNodes cv par r).length

/-- Degree-soundness invariant for vertex `u`: `deg[u]` counts a duplicate-free set `S` of
neighbors `v ≠ u` with entailed negative-binary clause `[2*u+1, 2*v+1]` in `u`'s component. -/
@[expose] public def CardDegSound (F_cur : List (List Nat)) (cv : Nat)
    (par deg : List (BitVec 32)) (u : Nat) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ S.length = (deg[u]?.getD 0#32).toNat ∧
    ∀ v ∈ S, v < cv ∧ v ≠ u ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u + 1, 2 * v + 1]) ∧
      CardSameRoot cv par u v

/-- Stamp upper bound on `seen[0 ..< cv)` before processing vertex `u`. -/
@[expose] public def CardSeenBound (cv : Nat) (seen : List (BitVec 32)) (u : Nat) : Prop :=
  ∀ v < cv, seen[v]? = some 0xFFFFFFFF#32 ∨ (seen[v]?.getD 0#32).toNat < u

/-- List of valid AMO hole roots (`r < cv`, `par[r] = r`, `csz[r] ≥ 2`). -/
@[expose] public def ValidHoles (cv : Nat) (par csz : List (BitVec 32)) : List Nat :=
  (List.range cv).filter (fun r =>
    decide (par[r]? = some (BitVec.ofNat 32 r) ∧ 2 ≤ (csz[r]?.getD 0#32).toNat))

public theorem mem_validHoles_iff {cv : Nat} {par csz : List (BitVec 32)} {r : Nat} :
    r ∈ ValidHoles cv par csz ↔
      r < cv ∧ par[r]? = some (BitVec.ofNat 32 r) ∧ 2 ≤ (csz[r]?.getD 0#32).toNat := by
  unfold ValidHoles
  simp [List.mem_filter, List.mem_range]

/-- Post-Pass-2 flattened-forest and exact AMO-clique invariant. -/
@[expose] public def CardFlatInv (F_cur : List (List Nat)) (cv : Nat)
    (par csz : List (BitVec 32)) : Prop :=
  (∀ u < cv, par[u]? = some 0xFFFFFFFF#32 ∨
    ∃ r < cv, par[u]? = some (BitVec.ofNat 32 r) ∧ par[r]? = some (BitVec.ofNat 32 r)) ∧
  (∀ r ∈ ValidHoles cv par csz, ∀ ρ, (cnfOfClauses F_cur).Sat ρ →
    ∀ u v, u < cv → v < cv →
      (par[u]?.getD 0xFFFFFFFF#32).toNat = r →
      (par[v]?.getD 0xFFFFFFFF#32).toNat = r →
      ρ u = true → ρ v = true → u = v) ∧
  (∀ v < cv, ∀ r : BitVec 32,
    par[v]? = some r → r ≠ 0xFFFFFFFF#32 → 2 ≤ (csz[r.toNat]?.getD 0#32).toNat →
    r.toNat ∈ ValidHoles cv par csz)

/-- Build `CardFlatInv` once Pass 2 completes. -/
public theorem cardFlatInv_of_pass2 {F_cur : List (List Nat)} {cv : Nat}
    {par csz deg : List (BitVec 32)}
    (hFor : CardUfForest cv par)
    (hFlat : ∀ u < cv, ∀ r, CardHasRoot cv par u r → par[u]? = some (BitVec.ofNat 32 r))
    (hCsz : ∀ r < cv, par[r]? = some (BitVec.ofNat 32 r) →
      (csz[r]?.getD 0#32) = 0#32 ∨
      ((csz[r]?.getD 0#32).toNat = (compNodes cv par r).length ∧
       ∀ u < cv, CardHasRoot cv par u r →
         (deg[u]?.getD 0#32).toNat = (csz[r]?.getD 0#32).toNat - 1))
    (hDeg : ∀ u < cv, CardDegSound F_cur cv par deg u) :
    CardFlatInv F_cur cv par csz := by
  have hCvLt : cv < 2 ^ 31 := hFor.2.1
  have h1 : ∀ u < cv, par[u]? = some 0xFFFFFFFF#32 ∨
      ∃ r < cv, par[u]? = some (BitVec.ofNat 32 r) ∧ par[r]? = some (BitVec.ofNat 32 r) := by
    intro u hu
    rcases hFor.2.2 u hu with hs | ⟨r, hr⟩
    · exact .inl hs
    · exact .inr ⟨r, cardHasRoot_lt_right hr, hFlat u hu r hr, cardHasRoot_root_self hr⟩
  have h3 : ∀ v < cv, ∀ r : BitVec 32,
      par[v]? = some r → r ≠ 0xFFFFFFFF#32 → 2 ≤ (csz[r.toNat]?.getD 0#32).toNat →
      r.toNat ∈ ValidHoles cv par csz := by
    intro v hv r hpar hne hge
    rcases h1 v hv with hs | ⟨r0, hr0_lt, hpar0, hr0_self⟩
    · rw [hs] at hpar; exact absurd (Option.some.inj hpar).symm hne
    · rw [hpar0] at hpar
      have hr_eq : BitVec.ofNat 32 r0 = r := Option.some.inj hpar
      have hrt : r.toNat = r0 := by
        rw [← hr_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hrt] at hge ⊢
      exact mem_validHoles_iff.mpr ⟨hr0_lt, hr0_self, hge⟩
  refine ⟨h1, ?_, h3⟩
  intro r hr ρ hSat u v hu hv hpu hpv hru hrv
  obtain ⟨hr_lt, hr_self, hr_ge2⟩ := mem_validHoles_iff.mp hr
  have hcsz_r : (csz[r]?.getD 0#32).toNat = (compNodes cv par r).length ∧
      ∀ w < cv, CardHasRoot cv par w r →
        (deg[w]?.getD 0#32).toNat = (csz[r]?.getD 0#32).toNat - 1 := by
    rcases hCsz r hr_lt hr_self with hz | hok
    · rw [hz] at hr_ge2; simp at hr_ge2
    · exact hok
  have h_mem_of_par : ∀ w < cv, (par[w]?.getD 0xFFFFFFFF#32).toNat = r →
      w ∈ compNodes cv par r := by
    intro w hw hpw
    rcases hFor.2.2 w hw with hs | ⟨rw0, hrw0⟩
    · rw [hs] at hpw; simp at hpw; omega
    · have hflat_w := hFlat w hw rw0 hrw0
      have hrw_lt := cardHasRoot_lt_right hrw0
      rw [hflat_w, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpw
      subst hpw
      exact mem_compNodes_iff.mpr ⟨hw, hrw0⟩
  have huC : u ∈ compNodes cv par r := h_mem_of_par u hu hpu
  have hvC : v ∈ compNodes cv par r := h_mem_of_par v hv hpv
  refine clique_amo_of_deg (C := compNodes cv par r) ?_ hSat u huC v hvC hru hrv
  intro w hwC
  obtain ⟨hw_lt, hwr⟩ := mem_compNodes_iff.mp hwC
  obtain ⟨S, hSnd, hSlen, hSmem⟩ := hDeg w hw_lt
  refine ⟨S, hSnd, ?_, ?_⟩
  · rw [hSlen, hcsz_r.2 w hw_lt hwr, hcsz_r.1]
  · intro x hx
    obtain ⟨hx_lt, hxne, hent, ⟨r', hwr', hxr'⟩⟩ := hSmem x hx
    have hrr' : r' = r := cardHasRoot_det hCvLt hwr' hwr
    subst hrr'
    exact ⟨mem_compNodes_iff.mpr ⟨hx_lt, hxr'⟩, hxne, hent⟩

/-- Pass-4 pigeon-clause collection invariant. -/
@[expose] public def CardPigeonInv (F_cur : List (List Nat)) (cv : Nat)
    (par csz pused : List (BitVec 32)) (pigeons : List (List Nat)) : Prop :=
  (∀ i j (hi : i < pigeons.length) (hj : j < pigeons.length),
    i ≠ j → ∀ v ∈ pigeons[i], v ∉ pigeons[j]) ∧
  (∀ P ∈ pigeons, ∀ v ∈ P, v < cv ∧
    (par[v]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles cv par csz ∧
    pused[v]? = some 1#32) ∧
  (∀ P ∈ pigeons, ∀ ρ, (cnfOfClauses F_cur).Sat ρ → ∃ v ∈ P, ρ v = true)

/-- Appending one verified disjoint positive pigeon clause `P_new` after marking `pused'[v] = 1`. -/
public theorem cardPigeonInv_snoc {F_cur : List (List Nat)} {cv : Nat}
    {par csz pused pused' : List (BitVec 32)} {pigeons : List (List Nat)} {P_new : List Nat}
    (hPrev : CardPigeonInv F_cur cv par csz pused pigeons)
    (hMono : ∀ v < cv, pused[v]? = some 1#32 → pused'[v]? = some 1#32)
    (hNewFresh : ∀ v ∈ P_new, v < cv ∧
      (par[v]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles cv par csz ∧
      pused[v]? = some 0#32 ∧ pused'[v]? = some 1#32)
    (hNewEnt : ∀ ρ, (cnfOfClauses F_cur).Sat ρ → ∃ v ∈ P_new, ρ v = true) :
    CardPigeonInv F_cur cv par csz pused' (pigeons ++ [P_new]) := by
  rcases hPrev with ⟨hDisj, hIn, hEnt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hne v hvi hvj
    rw [List.length_append, List.length_singleton] at hi hj
    by_cases hi_old : i < pigeons.length
    · by_cases hj_old : j < pigeons.length
      · rw [List.getElem_append_left hi_old] at hvi
        rw [List.getElem_append_left hj_old] at hvj
        exact hDisj i j hi_old hj_old hne v hvi hvj
      · have hj_eq : j = pigeons.length := by omega
        subst hj_eq
        rw [List.getElem_append_left hi_old] at hvi
        rw [List.getElem_append_right (Nat.le_refl _)] at hvj
        simp only [Nat.sub_self, List.getElem_singleton] at hvj
        have h1 := (hIn pigeons[i] (List.getElem_mem hi_old) v hvi).2.2
        have h0 := (hNewFresh v hvj).2.2.1
        rw [h1] at h0; cases h0
    · have hi_eq : i = pigeons.length := by omega
      subst hi_eq
      have hj_old : j < pigeons.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)] at hvi
      simp only [Nat.sub_self, List.getElem_singleton] at hvi
      rw [List.getElem_append_left hj_old] at hvj
      have h1 := (hIn pigeons[j] (List.getElem_mem hj_old) v hvj).2.2
      have h0 := (hNewFresh v hvi).2.2.1
      rw [h1] at h0; cases h0
  · intro P hP v hv
    rcases List.mem_append.mp hP with hOld | hNew
    · obtain ⟨hlt, hvh, hp1⟩ := hIn P hOld v hv
      exact ⟨hlt, hvh, hMono v hlt hp1⟩
    · simp only [List.mem_singleton] at hNew
      subst hNew
      obtain ⟨hlt, hvh, _, hp1⟩ := hNewFresh v hv
      exact ⟨hlt, hvh, hp1⟩
  · intro P hP ρ hSat
    rcases List.mem_append.mp hP with hOld | hNew
    · exact hEnt P hOld ρ hSat
    · simp only [List.mem_singleton] at hNew
      subst hNew
      exact hNewEnt ρ hSat

/-- Extract `F0.Unsat` from `CardFlatInv` + `CardPigeonInv` when `pigeons.length > holes`. -/
public theorem card_unsat_of_pigeons_gt_holes {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cv : Nat} {par csz pused : List (BitVec 32)} {pigeons : List (List Nat)}
    (hExt : ExtUnsatSound F0 cv F_cur)
    (hFlat : CardFlatInv F_cur cv par csz)
    (hPig : CardPigeonInv F_cur cv par csz pused pigeons)
    (hGt : (ValidHoles cv par csz).length < pigeons.length) :
    F0.Unsat := by
  refine hExt.2 ?_
  refine amo_pigeonhole_unsat (cv := cv) (validHoles := ValidHoles cv par csz)
    (holeOf := fun v => (par[v]?.getD 0xFFFFFFFF#32).toNat)
    (pigeons := pigeons) ?_ hPig.1 ?_ hPig.2.2 hGt
  · intro r hr ρ hSat u v hu hv hru hrv htu htv
    exact hFlat.2.1 r hr ρ hSat u v hu hv hru hrv htu htv
  · intro P hP v hv
    have ⟨hlt, hvh, _⟩ := hPig.2.1 P hP v hv
    exact ⟨hlt, hvh⟩

/-! ## 3. Watch-Slice & Call Adapters -/

public theorem watchSliceOk_cases {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : WatchSliceOk F_cur cv alen ar wstk lit p rem) (hpos : 0 < rem) :
    ∃ w0, wstk[p]? = some w0 ∧
      (((w0 &&& 0x80000000#32) ≠ 0#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
        WatchSliceOk F_cur cv alen ar wstk lit (p + 1) (rem - 1)) ∨
       ((w0 &&& 0x80000000#32) = 0#32 ∧ 2 ≤ rem ∧
        WatchSliceOk F_cur cv alen ar wstk lit (p + 2) (rem - 2))) := by
  cases hs with
  | empty => omega
  | bin hw0 hbin _ hlt hent hrest =>
    exact ⟨_, hw0, .inl ⟨hbin, hlt, hent, by simpa using hrest⟩⟩
  | large hw0 _ hlg _ _ hrest =>
    exact ⟨_, hw0, .inr ⟨hlg, by omega, by simpa using hrest⟩⟩

/-- Framing helper for `kissat_arena_next(h, cref)` over `CardMem`. -/
public theorem card_arena_next {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par csz deg seen pused : List (BitVec 32)} {F : Mem 64 → Prop} {m : Mem 64}
    {cref : BitVec 32} {k : Tup Val [i32] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hm : (CardMem hp h vs par csz deg seen pused ⋆ F) m)
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cref, ()) k) m := by
  have har_ok : ArenaOk h vs.arena :=
    ⟨hb.dense.arena_len_le, hl .arena (by decide),
      by have := hb.dense.arena_cap_lt; unfold dimacsBound at this; omega⟩
  refine wp_call_of_spec _ _ (hNext (hp, cref, ()) m _ X
    ⟨h, vs.arena,
      array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.work_stk1 par ⋆
      array (t := i32) h.work_stk2 csz ⋆
      array (t := i32) h.wsort deg ⋆
      array (t := i32) h.tarjan_reach seen ⋆
      array (t := i32) (h.tarjan_reach + h.cur_vars * 4#64) pused ⋆ F,
      har_ok, (by framecalc using hm), hk⟩)

/-- Framing helper for `vibesat_card_uf_find(par, x)` over `CardMem`. -/
public theorem card_uf_find {Γ : Env}
    (hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par csz deg seen pused : List (BitVec 32)} {F : Mem 64 → Prop} {m : Mem 64}
    {cv r : Nat} {x : BitVec 32} {k : Tup Val [i32] → Expr Val Cont [i64]}
    {Q : Post [i64]} {X : XPost}
    (hFor : CardUfForest cv par) (hParLt : par.length < 2 ^ 60)
    (hRoot : CardHasRoot cv par x.toNat r)
    (hm : (CardMem hp h vs par csz deg seen pused ⋆ F) m)
    (hk : ∀ par' m',
      par'.length = par.length →
      (∀ i, cv ≤ i → par'[i]? = par[i]?) →
      CardUfForest cv par' →
      (∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32) →
      (∀ u r', u < cv → (CardHasRoot cv par' u r' ↔ CardHasRoot cv par u r')) →
      (∀ w rw, w < cv → rw < cv →
        par[w]? = some (BitVec.ofNat 32 rw) →
        par[rw]? = some (BitVec.ofNat 32 rw) →
        par'[w]? = some (BitVec.ofNat 32 rw)) →
      par'[x.toNat]? = some (BitVec.ofNat 32 r) →
      (CardMem hp h vs par' csz deg seen pused ⋆ F) m' →
      wp Γ Q X (k (BitVec.ofNat 32 r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "vibesat_card_uf_find"
      (Arg.var h.work_stk1, Arg.var x, ()) k) m := by
  refine wp_call_of_spec _ _ (hFind (h.work_stk1, x, ()) m _ X
    ⟨cv, r, par,
      Eq (h.At hp) ⋆
      array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk2 csz ⋆
      array (t := i32) h.wsort deg ⋆
      array (t := i32) h.tarjan_reach seen ⋆
      array (t := i32) (h.tarjan_reach + h.cur_vars * 4#64) pused ⋆ F,
      hFor, hParLt, hRoot, (by framecalc using hm),
      fun par' m' hlen htail hfor' hsent hroot' hflat' hx' hm' =>
        hk par' m' hlen htail hfor' hsent hroot' hflat' hx' (by framecalc using hm')⟩)

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
