/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.ExportCnfFmtProof
public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base

/-!
# Pure Clause Extraction, Bounds, and UNSAT-Soundness for `ExportCnfState`

Split out of `ExportCnfStateProof.lean` so each file stays compact (`0` `import all`, `0`
`@[expose]` on theorems/lemmas, `<= std3`):
1. Pure clause extraction from `(h : FullHdr, vs : ArrVals)` (`exportTrailUnitClauses`,
   `exportBinSliceClauses`, `exportBinClauses`, `fullArenaClauseIrredLiveCore`,
   `exportArenaClauses`, `exportStateClauses`, `exportStateMv`, `exportStateBytes`).
2. Disjoint-interval pigeonhole & pure size/byte-length bounds (`< 2^31` clauses, `< 2^36` bytes).
3. Semantic UNSAT-soundness (`exportStateBytes_sound`, `exportStateBytes_sound_dimacs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.ExportCnfState

open Std Std.Internal.Sat
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref hiding dimacsBound parseDimacs
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.ExportCnfFmt

/-! ## 1. Pure Clause Extraction and DIMACS Stream -/

@[expose] public section

/-- Level-0 trail unit clauses `[l]` extracted from `vs.trail[0 ..< h.trail_end)`. -/
def exportTrailUnitClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  ((vs.trail.take h.trail_end.toNat).map BitVec.toNat).map fun l => [l]

/-- Deduplicated binary watch clauses `[l0, l1]` (`l0 < l1`) extracted from watch-stack slice
`wstk[p ..< p + rem)` (works identically in sparse 2WL and dense occurrence watch modes). -/
def exportBinSliceClauses (wstk : List (BitVec 32)) (l0 p : Nat) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    let w0 := wstk[p]?.getD 0#32
    if (w0 &&& 0x80000000#32) ≠ 0#32 then
      let l1 := (w0 &&& 0x7FFFFFFF#32).toNat
      let rest := exportBinSliceClauses wstk l0 (p + 1) fuel
      if l0 < l1 then [l0, l1] :: rest else rest
    else match fuel with | 0 => [] | fuel' + 1 => exportBinSliceClauses wstk l0 (p + 2) fuel'

/-- All deduplicated binary clauses `[l0, l1]` (`l0 < l1`) across `0 ..< 2 * h.cur_vars`. -/
def exportBinClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  (List.range (2 * h.cur_vars.toNat)).flatMap fun l0 =>
    exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0) (watchSize vs.watch_vec l0)

/-- Predicate selecting live irredundant arena clauses (`(hdr & (PH_GARB | PH_RED)) == 0`). -/
def fullArenaClauseIrredLiveCore (ar : List (BitVec 32)) (r : Nat) : Bool :=
  (arenaHdr ar r &&& 0x00480000#32) == 0#32

/-- All live irredundant arena clauses in scan order (`arenaClauseRefs`). -/
def exportArenaClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  ((arenaClauseRefs vs.arena h.arena_len.toNat).filter
    (fullArenaClauseIrredLiveCore vs.arena)).map (arenaClauseLits vs.arena)

/-- Complete exported 0-based Kissat clause list for a level-0 state `(h, vs)`. -/
def exportStateClauses (h : FullHdr) (vs : ArrVals) : List (List Nat) :=
  if h.inconsistent ≠ 0#64 then [[]]
  else exportTrailUnitClauses h vs ++ exportBinClauses h vs ++ exportArenaClauses h vs

/-- Declared DIMACS header `max_var` for level-0 state `h`. -/
def exportStateMv (h : FullHdr) : Nat := if h.inconsistent ≠ 0#64 then 0 else h.cur_vars.toNat

/-- Complete emitted ASCII DIMACS byte stream for level-0 state `(h, vs)`. -/
def exportStateBytes (h : FullHdr) (vs : ArrVals) : List UInt8 :=
  emitDimacsBytes (exportStateMv h) (exportStateClauses h vs)

end

/-! ## 2. Pure Size Bounds, Disjoint-Interval Pigeonhole, and Semantic Soundness -/

public section

theorem arenaScanRefs_fuel_ge {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {f1 f2 pos : Nat}, alen - pos ≤ f1 → alen - pos ≤ f2 →
      arenaScanRefs ar alen pos f1 = arenaScanRefs ar alen pos f2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, pos, h1, _ => by
    have : ¬ (pos + 3 ≤ alen) := by omega
    simp [arenaScanRefs, this]
  | _ + 1, 0, pos, _, h2 => by
    have : ¬ (pos + 3 ≤ alen) := by omega
    simp [arenaScanRefs, this]
  | f1 + 1, f2 + 1, pos, h1, h2 => by
    unfold arenaScanRefs
    by_cases hle : pos + 3 ≤ alen
    · simp only [hle, ↓reduceIte]
      have hb := Proofs.Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      congr 1; exact arenaScanRefs_fuel_ge (by omega) (by omega)
    · simp [hle]

private theorem nodup_not_mem_erase_self {a : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → a ∉ xs.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases h : x == a
    · have hxa : x = a := beq_iff_eq.mp h; subst hxa; simp [List.erase_cons_head, hnd.1]
    · have hne : x ≠ a := fun heq => h (beq_iff_eq.mpr heq)
      rw [List.erase_cons_tail (by simpa using h)]
      rintro hm; rcases List.mem_cons.mp hm with rfl | hrest
      · exact hne rfl
      · exact nodup_not_mem_erase_self hnd.2 hrest

private theorem nodup_length_le_of_lt :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.zero_le 0
  | 0, x :: _, _, hlt => absurd (hlt x (by simp)) (by omega)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have ih := nodup_length_le_of_lt N (xs.erase N) (hnd.erase N) fun x hx => by
        have hltN := hlt x (List.mem_of_mem_erase hx)
        have hne : x ≠ N := fun heq => nodup_not_mem_erase_self hnd (heq ▸ hx); omega
      have := List.length_erase_of_mem hmem; have := List.length_pos_of_mem hmem; omega
    · have ih := nodup_length_le_of_lt N xs hnd fun x hx => by
        have := hlt x hx; have : x ≠ N := fun heq => hmem (heq ▸ hx); omega
      omega

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj hinj hnd.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm; exact hnd.1 ((hinj y x hfy) ▸ hy)

private theorem range_map_add_nodup (off sz : Nat) : ((List.range sz).map (off + ·)).Nodup :=
  nodup_map_inj (fun _ _ h => by omega) List.nodup_range

private theorem mem_range_map_add_iff {off sz x : Nat} :
    x ∈ (List.range sz).map (off + ·) ↔ off ≤ x ∧ x < off + sz := by
  rw [List.mem_map]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - off, List.mem_range.mpr (by omega), by omega⟩

private theorem flatMap_length_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem flatMap_range_intervals_nodup {off sz : Nat → Nat} : ∀ (n : Nat),
    (∀ l1 l2, l1 < n → l2 < n → l1 ≠ l2 → 0 < sz l1 → 0 < sz l2 →
      off l1 + sz l1 ≤ off l2 ∨ off l2 + sz l2 ≤ off l1) →
    ((List.range n).flatMap fun l => (List.range (sz l)).map (off l + ·)).Nodup
  | 0, _ => by simp
  | n + 1, hdisj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨flatMap_range_intervals_nodup n (fun l1 l2 h1 h2 => hdisj l1 l2 (by omega) (by omega)),
      range_map_add_nodup (off n) (sz n), ?_⟩
    intro x hx y hy hxy; subst hxy
    rw [List.mem_flatMap] at hx; obtain ⟨l, hl, hxl⟩ := hx; rw [List.mem_range] at hl
    rw [mem_range_map_add_iff] at hxl hy
    rcases hdisj l n (by omega) (by omega) (by omega) (by omega) (by omega) with h | h <;> omega

theorem watchStackLayout_sum_sizes_le {cur_vars wlen : Nat} {wvec wstk : List (BitVec 32)}
    (h : WatchStackLayout cur_vars wlen wvec wstk) :
    ((List.range (2 * cur_vars)).map (watchSize wvec)).sum ≤ wlen := by
  let idxList := (List.range (2 * cur_vars)).flatMap fun l =>
    (List.range (watchSize wvec l)).map (watchOff wvec l + ·)
  have hlen : idxList.length = ((List.range (2 * cur_vars)).map (watchSize wvec)).sum := by
    dsimp only [idxList]; rw [flatMap_length_sum]
    congr 1; apply List.map_congr_left; intro l _; simp
  have hlt : ∀ x ∈ idxList, x < wlen := by
    intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨l, hl, hxl⟩ := hx
    rw [List.mem_range] at hl; rw [mem_range_map_add_iff] at hxl; have := h.bounds l hl; omega
  rw [← hlen]; exact nodup_length_le_of_lt wlen idxList
    (flatMap_range_intervals_nodup (2 * cur_vars) h.disjoint) hlt

private theorem emitDimacsClauseBytes_length_le {cl : List Nat} (hcl : ∀ l ∈ cl, l < 2 ^ 64) :
    (emitDimacsClauseBytes cl).length ≤ 22 * cl.length + 2 := by
  unfold emitDimacsClauseBytes
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
  suffices (cl.flatMap emitDimacsLitBytes).length ≤ 22 * cl.length by omega
  induction cl with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := emitDimacsLitBytes_length_le_22 (hcl l (by simp))
    have h2 := ih (fun x hx => hcl x (by simp [hx])); omega

theorem exportTrailUnitClauses_length {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (htrl : vs.trail.length = h.max_vars.toNat) :
    (exportTrailUnitClauses h vs).length = h.trail_end.toNat := by
  unfold exportTrailUnitClauses; simp only [List.length_map, List.length_take]
  have := hb.trail_end_le; have := hb.cur_vars_le; omega

theorem exportTrailUnitClauses_bytes_le {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (htrl : vs.trail.length = h.max_vars.toNat) :
    ((exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes).length ≤
      24 * h.trail_end.toNat := by
  have hbound : ∀ xs : List (BitVec 32),
      (((xs.map BitVec.toNat).map fun l =>
        [l]).flatMap emitDimacsClauseBytes).length ≤ 24 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      have hx : x.toNat < 2 ^ 64 := lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)
      have h1 := emitDimacsClauseBytes_length_le (cl := [x.toNat]) (by simp [hx])
      simp only [List.length_singleton] at h1; omega
  have hh := hbound (vs.trail.take h.trail_end.toNat)
  have ht : (vs.trail.take h.trail_end.toNat).length = h.trail_end.toNat := by
    rw [List.length_take]; have := hb.trail_end_le; have := hb.cur_vars_le; omega
  rwa [ht] at hh

theorem exportTrailUnitClauses_sound {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat)
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64) :
    ∀ cl ∈ exportTrailUnitClauses h vs,
      (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  intro cl hcl; unfold exportTrailUnitClauses at hcl
  rw [List.mem_map] at hcl; obtain ⟨l, hl, rfl⟩ := hcl
  rw [List.mem_map] at hl; obtain ⟨bv, hbv, rfl⟩ := hl
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbv
  have := hb.trail_end_le; have := hb.cur_vars_le
  have hi_te : i < h.trail_end.toNat := by rw [List.length_take] at hi; omega
  rw [List.getElem_take] at hget
  have hget_opt : (vs.trail[i]?.getD 0#32).toNat = bv.toNat := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hget]
  have hlit_lt := hw.trail_lits_lt i hi_te; have hlvl_le := hw.lvl_le i hi_te
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  rw [hcl0] at hlvl_le
  have hlvl_z : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by omega
  have hent := hw.level0_sound i hi_te hlvl_z; rw [hget_opt] at hlit_lt hent
  exact ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hlit_lt, hent⟩

/-- Unified sparse/dense slice validity predicate (`WatchSliceOk` when `dense_mode = 0`,
`DenseWatchSliceOk` otherwise). -/
def ModeWatchSliceOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (l0 p rem : Nat) : Prop :=
  if h.dense_mode = 0#64 then WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
    vs.watch_stk l0 p rem
  else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l0 p rem

theorem modeWatchesInv_slice {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) {l0 : Nat} (hl0 : l0 < 2 * h.cur_vars.toNat) :
    ModeWatchSliceOk F_cur h vs l0 (watchOff vs.watch_vec l0) (watchSize vs.watch_vec l0) := by
  by_cases hdm : h.dense_mode = 0#64 <;>
    simp only [ModeWatchesInv, ModeWatchSliceOk, hdm, ↓reduceIte] at hw ⊢ <;> exact hw.slices l0 hl0

theorem modeWatchesInv_layout {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) :
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  unfold ModeWatchesInv at hw; split at hw <;> exact hw.layout

theorem modeWatchSlice_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {l0 p rem : Nat} (hms : ModeWatchSliceOk F_cur h vs l0 p rem) (hpos : 0 < rem) :
    ∃ w0, vs.watch_stk[p]? = some w0 ∧
      ((w0 &&& 0x80000000#32) ≠ 0#32 → (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
        ModeWatchSliceOk F_cur h vs l0 (p + 1) (rem - 1)) ∧
      ((w0 &&& 0x80000000#32) = 0#32 →
        2 ≤ rem ∧ ModeWatchSliceOk F_cur h vs l0 (p + 2) (rem - 2)) := by
  by_cases hdm : h.dense_mode = 0#64
  · rw [ModeWatchSliceOk, ite_eq_left hdm] at hms; cases hms with
    | empty => omega
    | @bin _ _ w0 hp hflag _ hlt hent hrest => exact ⟨w0, hp, fun _ =>
        ⟨hlt, hent, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩, fun hz => absurd hz hflag⟩
    | @large _ _ w0 _ hp _ hflag _ _ hrest => exact ⟨w0, hp, fun hne => absurd hflag hne, fun _ =>
        ⟨by omega, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩⟩
  · rw [ModeWatchSliceOk, ite_eq_right hdm] at hms; cases hms with
    | empty => omega
    | @bin _ _ w0 hp hflag _ hlt hent hrest => exact ⟨w0, hp, fun _ =>
        ⟨hlt, hent, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩, fun hz => absurd hz hflag⟩
    | @occ _ _ w0 _ hp _ hflag _ _ _ hrest => exact ⟨w0, hp, fun hne => absurd hflag hne, fun _ =>
        ⟨by omega, by simp [ModeWatchSliceOk, hdm]; exact hrest⟩⟩

private theorem exportBinSliceClauses_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) {l0 : Nat} (hl0 : l0 < 2 * h.cur_vars.toNat) :
    ∀ {rem p : Nat}, ModeWatchSliceOk F_cur h vs l0 p rem →
      (exportBinSliceClauses vs.watch_stk l0 p rem).length ≤ rem ∧
      ((exportBinSliceClauses vs.watch_stk l0 p rem).flatMap emitDimacsClauseBytes).length ≤ 46 *
        rem ∧
      ∀ cl ∈ exportBinSliceClauses vs.watch_stk l0 p rem,
        (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro p hslice; cases rem with
    | zero => simp [exportBinSliceClauses]
    | succ r =>
      obtain ⟨w0, hget, hbin, hlg⟩ := modeWatchSlice_step hslice (Nat.succ_pos r)
      have hmax := hb.max_vars_lt; unfold Ref.dimacsBound at hmax; have hcv := hb.cur_vars_le
      have hl0_64 : l0 < 2 ^ 64 := by omega
      unfold exportBinSliceClauses; rw [hget, Option.getD_some]
      by_cases hflag : (w0 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hflag]; obtain ⟨hl1, hent, hrest⟩ := hbin hflag
        obtain ⟨hlen_r, hbytes_r, hsound_r⟩ := ih r (by omega) (by simpa using hrest)
        have hl1_64 : (w0 &&& 0x7FFFFFFF#32).toNat < 2 ^ 64 := by omega
        by_cases hlt : l0 < (w0 &&& 0x7FFFFFFF#32).toNat
        · rw [ite_eq_left hlt]
          have hcl_len := emitDimacsClauseBytes_length_le (cl := [l0, (w0 &&& 0x7FFFFFFF#32).toNat])
            (fun l hl => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption)
          simp only [List.length_cons, List.length_nil] at hcl_len
          refine ⟨by simp; omega, by simp only [List.flatMap_cons, List.length_append]; omega,
            fun cl hcl => ?_⟩
          rcases List.mem_cons.mp hcl with rfl | hmem
          · exact ⟨fun l hl => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> assumption, hent⟩
          · exact hsound_r cl hmem
        · rw [ite_eq_right hlt]; exact ⟨by omega, by omega, hsound_r⟩
      · have hz : (w0 &&& 0x80000000#32) = 0#32 := Classical.byContradiction fun hne => hflag hne
        rw [ite_eq_right hflag]; obtain ⟨hge2, hrest⟩ := hlg hz
        cases r with
        | zero => omega
        | succ r' =>
          obtain ⟨hlen_r, hbytes_r, hsound_r⟩ := ih r' (by omega) (by simpa using hrest)
          dsimp only; exact ⟨by omega, by omega, hsound_r⟩

theorem exportBinClauses_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
      h.wlen.toNat h.dense_mode vs.arena vs.watch_vec vs.watch_stk) :
    (exportBinClauses h vs).length ≤ h.wlen.toNat ∧
    ((exportBinClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 46 * h.wlen.toNat ∧
    ∀ cl ∈ exportBinClauses h vs,
      (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  have hsum := watchStackLayout_sum_sizes_le (modeWatchesInv_layout hw)
  have hlen_go : ∀ xs : List Nat, (∀ l ∈ xs, l < 2 * h.cur_vars.toNat) →
      (xs.flatMap fun l0 => exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0)
        (watchSize vs.watch_vec l0)).length ≤ (xs.map (watchSize vs.watch_vec)).sum ∧
      ((xs.flatMap fun l0 => exportBinSliceClauses vs.watch_stk l0 (watchOff vs.watch_vec l0)
        (watchSize vs.watch_vec l0)).flatMap emitDimacsClauseBytes).length ≤
        46 * (xs.map (watchSize vs.watch_vec)).sum ∧
      ∀ cl ∈ (xs.flatMap fun l0 => exportBinSliceClauses vs.watch_stk l0
        (watchOff vs.watch_vec l0) (watchSize vs.watch_vec l0)),
        (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
    intro xs hxs; induction xs with
    | nil => simp
    | cons l0 ls ih =>
      have hl0 : l0 < 2 * h.cur_vars.toNat := hxs l0 (by simp)
      have h1 := exportBinSliceClauses_props hb hl0 (modeWatchesInv_slice hw hl0)
      have h2 := ih (fun x hx => hxs x (by simp [hx]))
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        List.flatMap_append]
      exact ⟨by omega, by omega, fun cl hcl =>
        (List.mem_append.mp hcl).elim (h1.2.2 cl) (h2.2.2 cl)⟩
  obtain ⟨h1, h2, h3⟩ := hlen_go (List.range (2 * h.cur_vars.toNat)) fun l hl =>
    List.mem_range.mp hl
  exact ⟨Nat.le_trans h1 hsum, Nat.le_trans h2 (Nat.mul_le_mul_left 46 hsum), h3⟩

private theorem arenaClauseGarb_false_of_irredLive {ar : List (BitVec 32)} {r : Nat}
    (hirr : fullArenaClauseIrredLiveCore ar r = true) : arenaClauseGarb ar r = false := by
  unfold fullArenaClauseIrredLiveCore at hirr
  have h0 : (arenaHdr ar r &&& 0x00480000#32) = 0#32 := beq_iff_eq.mp hirr
  have hsub : (0x00480000#32 &&& 0x00080000#32) = 0x00080000#32 := by decide
  have hg : (arenaHdr ar r &&& 0x00080000#32) = 0#32 := by
    rw [← hsub, ← BitVec.and_assoc, h0]; decide
  simp [arenaClauseGarb, hg]

private theorem exportArenaScan_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena) : ∀ (fuel pos : Nat),
      (∀ r ∈ arenaScanRefs vs.arena h.arena_len.toNat pos fuel,
        r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      let cls := ((arenaScanRefs vs.arena h.arena_len.toNat pos fuel).filter
        (fullArenaClauseIrredLiveCore vs.arena)).map (arenaClauseLits vs.arena)
      cls.length ≤ h.arena_len.toNat - pos ∧
        (cls.flatMap emitDimacsClauseBytes).length ≤ 22 * (h.arena_len.toNat - pos) := by
  intro fuel; induction fuel with
  | zero => intro pos _; simp [arenaScanRefs]
  | succ fuel ih =>
    intro pos hsub; unfold arenaScanRefs
    by_cases hle : pos + 3 ≤ h.arena_len.toNat
    · rw [ite_eq_left hle]
      have hpos_mem : pos ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
        hsub pos (by simp [arenaScanRefs, hle])
      have hwf := ha.refs_wf pos hpos_mem
      obtain ⟨hl_r, hb_r⟩ := ih (arenaNextOff vs.arena h.arena_len.toNat pos)
        fun r hr => hsub r (by simp [arenaScanRefs, hle, hr])
      have hstep := hwf.2.2.1; have hnxt_le := hwf.2.2.2.1
      have hmax := hb.max_vars_lt; unfold Ref.dimacsBound at hmax; have hcv := hb.cur_vars_le
      by_cases hlive : fullArenaClauseIrredLiveCore vs.arena pos = true
      · simp only [List.filter_cons, hlive, ↓reduceIte, List.map_cons, List.length_cons,
          List.flatMap_cons, List.length_append]
        have hng := arenaClauseGarb_false_of_irredLive hlive
        have hlits_len : (arenaClauseLits vs.arena pos).length = arenaClauseSize vs.arena pos := by
          unfold arenaClauseLits; rw [List.length_map, List.length_take, List.length_drop]
          have := hb.arena_len_le; omega
        have hcl_b := emitDimacsClauseBytes_length_le (cl := arenaClauseLits vs.arena pos)
          fun l hl => Nat.lt_trans (ha.lits_lt pos hpos_mem hng l hl) (by omega)
        rw [hlits_len] at hcl_b; exact ⟨by omega, by omega⟩
      · have hlf : fullArenaClauseIrredLiveCore vs.arena pos = false := Bool.eq_false_iff.mpr hlive
        simp only [List.filter_cons, hlf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hle]; simp

theorem exportArenaClauses_props {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena) :
    (exportArenaClauses h vs).length ≤ h.arena_len.toNat ∧
    ((exportArenaClauses h vs).flatMap emitDimacsClauseBytes).length ≤ 22 * h.arena_len.toNat ∧
    ∀ cl ∈ exportArenaClauses h vs,
      (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
  obtain ⟨h1, h2⟩ := exportArenaScan_props hb har_len ha h.arena_len.toNat 0 (fun _ hr => hr)
  refine ⟨by simpa [exportArenaClauses, arenaClauseRefs] using h1,
    by simpa [exportArenaClauses, arenaClauseRefs] using h2, fun cl hcl => ?_⟩
  unfold exportArenaClauses at hcl; rw [List.mem_map] at hcl; obtain ⟨r, hr, rfl⟩ := hcl
  rw [List.mem_filter] at hr; have hng := arenaClauseGarb_false_of_irredLive hr.2
  exact ⟨ha.lits_lt r hr.1 hng, ha.entails r hr.1 hng⟩

theorem exportState_counts_lt {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (hw : CoreWitnessInv F0 F_cur h vs) :
    (exportTrailUnitClauses h vs).length + (exportBinClauses h vs).length +
      (exportArenaClauses h vs).length < 2 ^ 31 ∧
    ((exportTrailUnitClauses h vs).flatMap emitDimacsClauseBytes).length +
      ((exportBinClauses h vs).flatMap emitDimacsClauseBytes).length +
      ((exportArenaClauses h vs).flatMap emitDimacsClauseBytes).length < 2 ^ 36 ∧
    (exportStateBytes h vs).length < 2 ^ 36 := by
  have ht_l := exportTrailUnitClauses_length hb htrl
  have ht_b := exportTrailUnitClauses_bytes_le hb htrl
  obtain ⟨hb_l, hb_b, _⟩ := exportBinClauses_props hb hw.watches
  obtain ⟨ha_l, ha_b, _⟩ := exportArenaClauses_props hb har_len hw.arena
  have hmx := hb.max_vars_lt; have har := hb.arena_cap_lt; have hwc := hb.wcap_lt
  unfold Ref.dimacsBound at hmx har hwc
  have := hb.cur_vars_le; have := hb.trail_end_le; have := hb.arena_len_le; have := hb.wlen_le
  refine ⟨by omega, by omega, ?_⟩
  unfold exportStateBytes exportStateMv exportStateClauses emitDimacsBytes
  by_cases hinc : h.inconsistent ≠ 0#64
  · rw [ite_eq_left hinc, ite_eq_left hinc]; decide
  · rw [ite_eq_right hinc, ite_eq_right hinc]; simp only [List.length_append, List.flatMap_append]
    have hhdr := emitDimacsHdrBytes_length_le_48 (mv := h.cur_vars.toNat)
      (nc := (exportTrailUnitClauses h vs).length + (exportBinClauses h vs).length +
        (exportArenaClauses h vs).length) (by omega) (by omega)
    omega

/-- Semantic UNSAT lift from 1-based exported DIMACS `kissatCnfToDimacs clauses` back to
0-based `cnfOfClauses F_cur` whenever every exported clause is entailed by `F_cur`. -/
theorem kissatCnfToDimacs_unsat_of_entails {F_cur clauses : List (List Nat)}
    (hent : ∀ cl ∈ clauses, (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hu : (kissatCnfToDimacs clauses).Unsat) : (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat] at hu ⊢; intro α hα; apply hu (fun v => α (v - 1))
  rw [CNF.sat_iff_all_mem_sat]; intro clD hclD
  rw [CNF.Internal.mem_iff, kissatCnfToDimacs, List.mem_toArray, List.mem_map] at hclD
  obtain ⟨cl, hcl, rfl⟩ := hclD
  have hsat_cl : (cnfClause cl).Sat α := CNF.entails_clause_def.mp (hent cl hcl) α hα
  rw [CNF.Clause.sat_iff_exists_mem_eq] at hsat_cl ⊢; obtain ⟨⟨v, p⟩, hmem, heq⟩ := hsat_cl
  rw [← CNF.Clause.mem_literals_iff, cnfClause, CNF.Clause.literals_ofLiterals,
    List.mem_map] at hmem
  obtain ⟨l, hl, hlit_eq⟩ := hmem; cases hlit_eq; refine ⟨kissatLitToDimacs l, ?_, ?_⟩
  · rw [← CNF.Clause.mem_literals_iff, kissatClauseToDimacs, CNF.Clause.literals_ofLiterals]
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  · simpa [kissatLitToDimacs, litToLiteral] using heq

/-- Complete pure DIMACS grammar & UNSAT-soundness for `exportStateBytes h vs` at level 0. -/
theorem exportStateBytes_sound {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hmv : exportStateMv h < dimacsBound)
    (hnc : (exportStateClauses h vs).length < dimacsBound) :
    let cnfOut := kissatCnfToDimacs (exportStateClauses h vs)
    parseDimacs (exportStateBytes h vs) = some cnfOut ∧ (cnfOut.Unsat → F0.Unsat) := by
  intro cnfOut
  by_cases hinc : h.inconsistent ≠ 0#64
  · have hmv0 : exportStateMv h = 0 := by simp [exportStateMv, hinc]
    have hcls0 : exportStateClauses h vs = [[]] := by simp [exportStateClauses, hinc]
    refine ⟨?_, fun _ => hw.ext_sound.2 (hw.inconsistent_sound hinc)⟩
    dsimp only [cnfOut]; unfold exportStateBytes; rw [hmv0, hcls0]
    exact parseDimacs_emitDimacsBytes (mv := 0) (clauses := [[]])
      (by simp [dimacsBound]) (by simp [dimacsBound]) (by simp)
  · have hmv0 : exportStateMv h = h.cur_vars.toNat := by simp [exportStateMv, hinc]
    have hcls0 : exportStateClauses h vs =
        exportTrailUnitClauses h vs ++ exportBinClauses h vs ++ exportArenaClauses h vs := by
      simp [exportStateClauses, hinc]
    have htrl' := exportTrailUnitClauses_sound hb htrl hw hl0
    have hbin := (exportBinClauses_props hb hw.watches).2.2
    have harn := (exportArenaClauses_props hb har_len hw.arena).2.2
    have hall : ∀ cl ∈ exportStateClauses h vs,
        (∀ l ∈ cl, l < 2 * h.cur_vars.toNat) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause cl) := by
      intro cl hcl; rw [hcls0] at hcl; simp only [List.mem_append] at hcl
      rcases hcl with (h1 | h2) | h3
      · exact htrl' cl h1
      · exact hbin cl h2
      · exact harn cl h3
    have hvars : ∀ cl ∈ exportStateClauses h vs, ∀ l ∈ cl, litVar l < exportStateMv h :=
      fun cl hcl l hl => by rw [hmv0]; exact Nat.div_lt_of_lt_mul ((hall cl hcl).1 l hl)
    exact ⟨parseDimacs_emitDimacsBytes hmv hnc hvars,
      fun hu => hw.ext_sound.2 (kissatCnfToDimacs_unsat_of_entails (fun cl hcl =>
        (hall cl hcl).2) hu)⟩

/-- 1-based input DIMACS corollary (`F0 = shiftDownCnf cnfIn`, `CnfVarsPos cnfIn`):
unsatisfiability of the exported simplified CNF directly proves `cnfIn.Unsat`. -/
theorem exportStateBytes_sound_dimacs {cnfIn : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : DenseHdrBounds h) (htrl : vs.trail.length = h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat) (hpos : CnfVarsPos cnfIn)
    (hw : CoreWitnessInv (shiftDownCnf cnfIn) F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hmv : exportStateMv h < dimacsBound) (hnc : (exportStateClauses h vs).length < dimacsBound) :
    let cnfOut := kissatCnfToDimacs (exportStateClauses h vs)
    parseDimacs (exportStateBytes h vs) = some cnfOut ∧ (cnfOut.Unsat → cnfIn.Unsat) := by
  obtain ⟨hp, hu⟩ := exportStateBytes_sound hb htrl har_len hw hl0 hmv hnc
  exact ⟨hp, fun huo => shiftDownCnf_unsat hpos (hu huo)⟩

end

end LeanQbe.T.Examples.Kissat.ExportCnfState
