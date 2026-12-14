/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Search, Preprocessing & Top-Level Invariants (`Spec.Search.Base`)

Pure domain definitions, exact transitive array-footprint tag lists (`Spec.ArrSet`), Option D
header bounds (`SearchHdrBounds`), and sparse-mode UNSAT-only solver invariants (`SearchSparseInvW`
/ `SearchSparseInv`) shared by the `5` per-function specifications under `Spec/Search/*.lean`.

Reuses `Spec.Compact.CompactCfgCompat`, `Spec.Dense.{DenseHdrBounds,ArrLensOk,CoreWitnessInv,
ArenaVarsNodup,LastLearnedWf}`, and `Spec.UnsatPkg` (`Spec.Solver.*`).

Zero `: Spec` function contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Search

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-! ## 1. Exact Transitive Array Footprint Lists (`Spec.ArrSet`) -/

/-- Exact `39`-array transitive footprint of `kissat_preprocess` and `kissat_simplify`
(all `41` Kissat arrays except unused `.min_stk` and walk-only `.walk_vals`). -/
@[expose] def preprocessArrs : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (fun a => a != .min_stk && a != .walk_vals)

/-- Exact `40`-array transitive footprint of `kissat_search`
(all `41` Kissat arrays except initialization-only `.min_stk`). -/
@[expose] def searchArrs : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· != .min_stk)

theorem preprocessArrs_length : preprocessArrs.length = 39 := by decide
theorem preprocessArrs_nodup : preprocessArrs.Nodup := by decide
theorem searchArrs_length : searchArrs.length = 40 := by decide
theorem searchArrs_nodup : searchArrs.Nodup := by decide
theorem preprocessArrs_subset_searchArrs : preprocessArrs ⊆ searchArrs := by decide
theorem compactArrs_subset_preprocessArrs : compactArrs ⊆ preprocessArrs := by decide
theorem enterDenseArrs_subset_preprocessArrs : enterDenseArrs ⊆ preprocessArrs := by decide

/-- Spatial footprint of `kissat_preprocess` and `kissat_simplify`: `FullHdr`, `2,304`-byte
`M6HdrExt` prefix, the `39` arrays in `preprocessArrs`, and `[h.arena - swpSchedBytes h ..
h.arena)`. -/
abbrev SearchPrepMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆ swpSchedRegion h

/-- Spatial footprint of `kissat_search`: `FullHdr`, `2,304`-byte `M6HdrExt` prefix, the `40`
arrays in `searchArrs`, and `[h.arena - swpSchedBytes h .. h.arena)`. -/
abbrev SearchMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h searchArrs vs ⋆ swpSchedRegion h

/-! ## 2. Header Capacity & Cursor Bounds (`SearchHdrBounds`) -/

/-- Complete capacity and cursor bounds on `FullHdr` preserved across every exit path (`0`, `1`,
`10`, `20`) of `kissat_preprocess`, `kissat_simplify`, and `kissat_search`. -/
structure SearchHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mv_lt : h.d.mv.toNat < dimacsBound
  nc_lt : h.d.nc.toNat < dimacsBound
  bva_sum : h.d.mv.toNat + h.bva_cap.toNat = h.max_vars.toNat
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound

/-- Project `CompactHdrBounds` from `SearchHdrBounds` whenever `h.extend_len ≤ h.extend_cap`. -/
theorem SearchHdrBounds.toCompactHdrBounds {h : FullHdr} (hb : SearchHdrBounds h)
    (hel : h.extend_len.toNat ≤ h.extend_cap.toNat) : CompactHdrBounds h where
  dense := hb.dense
  extend_cap_lt := hb.extend_cap_lt
  extend_len_le := hel
  delayed_cap_lt := hb.delayed_cap_lt

/-! ## 3. Pure Marks, Frame-Decision & Sparse CDCL Invariants -/

/-- All variable marks `mark[0 ..< h.max_vars)` are cleared to `0#8`. -/
@[expose] def VarMarksClear (h : FullHdr) (mrk : List (BitVec 8)) : Prop :=
  ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8

/-- All literal marks `lit_mark[0 ..< 2 * h.max_vars)` are cleared to `0#8`. -/
@[expose] def LitMarksClear (h : FullHdr) (lm : List (BitVec 8)) : Prop :=
  ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 = 0#8

/-- Both variable marks (`mark`) and literal marks (`lit_mark`) are cleared to `0#8`. -/
@[expose] def MarksClear (h : FullHdr) (vs : ArrVals) : Prop :=
  VarMarksClear h vs.mark ∧ LitMarksClear h vs.lit_mark

/-- Decision-literal bounds for `frame_dec[1 ..= h.cur_level]`. -/
@[expose] def SearchFrameDecOk (h : FullHdr) (fd : List (BitVec 32)) : Prop :=
  ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → (fd[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

/-- `SearchFrameDecOk` holds vacuously at decision level `0`. -/
theorem searchFrameDecOk_of_zero {h : FullHdr} (hl0 : h.cur_level = 0#64)
    (fd : List (BitVec 32)) : SearchFrameDecOk h fd := fun L h1 hL => by
  have hz : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  omega

/-- Witnessed sparse-mode (2WL) UNSAT-only core solver invariant over `(FullHdr, ArrVals)`,
independent of whether the enclosing footprint is `preprocessArrs` (`39`) or `searchArrs` (`40`). -/
structure SearchSparseInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  watch_ok : DenseWatchLargeOk h vs
  frame_dec_ok : SearchFrameDecOk h vs.frame_dec
  marks_clear : MarksClear h vs
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  dense_zero : h.dense_mode = 0#64
  swp_sched_len_le : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1

/-- Existentially witnessed sparse-mode (2WL) UNSAT-only solver invariant (`FullMem`-free
counterpart of legacy `FullSparseInv`, paired with `SearchHdrBounds` and `ArrLensOk`). -/
@[expose] def SearchSparseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, SearchSparseInvW F0 F_cur h vs

theorem SearchSparseInvW.toSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : SearchSparseInvW F0 F_cur h vs) :
    SearchSparseInv F0 h vs :=
  ⟨F_cur, hw⟩

/-- Shared body of `Spec.Search.simplifySpec` (reused by `Vibesat.Spec.Search`). -/
abbrev SimplifySpecBody (hp : BitVec 64) (do_probe : Bool)
    (m : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
    M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
    SearchSparseInv F0 h vs ∧
    (SearchPrepMem hp h ext vs ⋆ R) m ∧
    ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h h' →
      SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ (do_probe = true → h'.cur_level = 0#64)) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
      Q (r, ()) m'

/-- Shared body of `Spec.Search.searchSpec` (reused by `Vibesat.Spec.Search`). -/
abbrev SearchSpecBody (hp : BitVec 64)
    (m : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
    M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
    SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
    (SearchMem hp h ext vs ⋆ R) m ∧
    ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h h' →
      SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchMem hp h' ext' vs' ⋆ R) m' →
      Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Search
