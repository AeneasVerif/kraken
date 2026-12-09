/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Small-Footprint Callee Contracts for Unported `Search` Dependencies
(`Proofs.Search.Callees`)

Defines `FullMem`-free `FullHdr` / `ArrSet` / `M6Geom` contracts for the `16` upstream callees
of `Src.Search` whose `Spec/<Subsys>/` modules have not yet been ported from legacy `FullMem`
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Search

/-! ## 1. Region Bundle Helper for `ArrayFieldTag` Lists -/

/-- Byte-region version of `ArrSet h as vs`, depending only on `h.cfg`. -/
@[expose] public def ArrRegionSet (h : FullHdr) (as : List ArrayFieldTag) : Mem 64 → Prop :=
  ArrSet.sepL (as.map fun a => region (a.ptr h) (expectedArrLen h a * a.elemTy.bytes))

public theorem ArrRegionSet.congr_compat {h h' : FullHdr} (hc : CompactCfgCompat h h')
    (as : List ArrayFieldTag) : ArrRegionSet h' as = ArrRegionSet h as := by
  unfold ArrRegionSet
  congr 1
  apply List.map_congr_left
  intro a _
  rw [hc.ptr_eq a, hc.expectedArrLen_eq a]

public theorem arrSet_to_arrRegionSet {h : FullHdr} {vs : ArrVals} :
    ∀ (as : List ArrayFieldTag),
      ArrLensOk h as vs →
      (∀ a ∈ as, expectedArrLen h a * a.elemTy.bytes ≤ 2 ^ 64) →
      ∀ m, ArrSet h as vs m → ArrRegionSet h as m
  | [], _, _, m, hm => hm
  | a :: as, hl, hfit, m, hm => by
    rw [ArrSet.cons] at hm
    unfold ArrRegionSet ArrSet.sepL
    simp only [List.map_cons]
    have ha_len : (vs a).length = expectedArrLen h a := hl a List.mem_cons_self
    have ha_fit : expectedArrLen h a * a.elemTy.bytes ≤ 2 ^ 64 := hfit a List.mem_cons_self
    have ha_reg : ∀ m1, arrAtom h a vs m1 →
        region (a.ptr h) (expectedArrLen h a * a.elemTy.bytes) m1 := by
      intro m1 hm1
      rw [arrAtom_eq_array] at hm1
      have hr := array_to_region (t := a.elemTy)
        (by rw [ha_len, Nat.mul_comm]; exact ha_fit) hm1
      rwa [ha_len, Nat.mul_comm] at hr
    exact sep_mono ha_reg
      (sep_mono_r (arrSet_to_arrRegionSet as
        (fun b hb => hl b (List.mem_cons_of_mem a hb))
        (fun b hb => hfit b (List.mem_cons_of_mem a hb))) hm)

public theorem expectedArrLen_mul_bytes_le {h : FullHdr} (hb : SearchHdrBounds h)
    (hmd : h.min_depth.toNat ≤ 1000) :
    ∀ a ∈ ArrayFieldTag.all, expectedArrLen h a * a.elemTy.bytes ≤ 2 ^ 64 := by
  intro a _
  have hmx := hb.dense.max_vars_lt
  have har := hb.dense.arena_cap_lt
  have hwc := hb.dense.wcap_lt
  have hdl := hb.delayed_cap_lt
  have hrd := hb.red_cap_lt
  have hex := hb.extend_cap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx har hwc hdl hrd hex hsc
  cases a <;>
    simp only [arrset_simp, Ty.bytes, Ty.size] <;>
    omega

/-! ## 2. Preprocessing, Simplification & CDCL Core Callee Contracts -/

/-- Small-footprint contract for `kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInvW F0 F_cur h vs ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        SearchSparseInvW F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.cur_level = h.cur_level →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h.cur_level ≠ 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 0#64 → h'.propagated = h'.trail_end ∧ (h.oom = 0#64 → h'.oom = 0#64) ∧
          (h.propagated.toNat < h.trail_end.toNat → h'.fuel.toNat < h.fuel.toNat)) →
        (r = 1#64 → h'.fuel.toNat < h.fuel.toNat ∧ h'.oom = 0#64 ∧
          LearnConflictOkW F_cur h' vs') →
        (r = 2#64 → h'.oom ≠ 0#64 ∨ h'.fuel = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_sparse_collect(h)`. -/
@[expose] public def sparseCollectSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_vars = h.cur_vars → h'.cur_level = 0#64 → h'.fuel = h.fuel →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
        (∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧ vs.values[l]?.getD 0#8 = 0#8) →
        (r = 2#64 → F0.Unsat) →
        (r = 3#64 → h'.oom ≠ 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint read-only contract for `kissat_scale_delta_probe(h, base)`. -/
@[expose] public def scaleDeltaProbeSpec : Spec [i64, i64] [i64] :=
  fun (hp, _base, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧ ∀ delta : BitVec 64, Q (delta, ()) m

/-- Small-footprint contract for `kissat_probe(h, initial)`. -/
@[expose] public def probeSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (r = 1#64 → h'.oom = 0#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_backtrack(h, target_lvl)`. -/
@[expose] public def backtrackSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      target_lvl.toNat ≤ h.cur_level.toNat ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_level.toNat = min h.cur_level.toNat target_lvl.toNat →
        h'.fuel = h.fuel → h'.oom = h.oom → h'.inconsistent = h.inconsistent →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_eliminate(h, initial)`. -/
@[expose] public def eliminateSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (r = 1#64 → h'.oom = 0#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 3. Search Loop Helper Callee Contracts (`M6HdrExt` / `SearchMem`) -/

/-- Small-footprint contract for `kissat_classify(h)`, `kissat_set_watermark(h, kind, val)`,
and `kissat_switch_search_mode(h)` (mutate only `FullHdr` non-core scalars and `M6HdrExt`). -/
@[expose] public def m6ScalarUpdateSpec (extraArgs : List Ty) : Spec (i64 :: extraArgs) [] :=
  fun xs m Q _ =>
    let hp := xs.1
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → searchView h' = searchView h → h'.fuel = h.fuel → h'.oom = h.oom →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_restarting(h)`. -/
@[expose] public def restartingSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → searchView h' = searchView h → h'.fuel = h.fuel → h'.oom = h.oom →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_restart(h)`. -/
@[expose] public def restartSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.fuel = h.fuel → h'.cur_level.toNat ≤ h.cur_level.toNat →
        (SearchMem hp h' ext' vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_reorder(h, budget)`. -/
@[expose] public def reorderSpec : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_level = h.cur_level → h'.fuel = h.fuel →
        (SearchMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_rephase(h)`. -/
@[expose] public def rephaseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_level.toNat ≤ h.cur_level.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
        (SearchMem hp h' ext' vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_decide(h)`. -/
@[expose] public def decideSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.fuel = h.fuel → (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → h'.cur_level.toNat = h.cur_level.toNat + 1 ∧
          h'.trail_end.toNat = h.trail_end.toNat + 1) →
        (SearchMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 4. Top-Level Init & DIMACS Body Contracts (`kissat_solve_bytes_seeded`) -/

/-- Total M6 extended header + `FullHdr` byte size (`2,304 + 1,152 = 3,456` bytes). -/
@[expose] public def m6HdrTotalBytes : Nat := fullM6ExtBytes + 1152

public theorem not_fullInitAvailInsufficient_of_le {avail mv nc : Nat}
    (hge : fullFixedBytes mv + nc * 40 + 136 ≤ avail) (hnc : nc ≤ 122) :
    ¬ fullInitAvailInsufficient avail mv nc := by
  rintro (hlt | ⟨max_v, _, _, h8192, hrem⟩)
  · omega
  · unfold fullInitMaxDynBytes at hrem
    split at hrem <;> omega

/-- Small-footprint contract for `kissat_init_workspace(cnf_ptr, cend, work_base, avail, fuel)`. -/
@[expose] public def initWorkspaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, work_base, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_base.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
        (avail.toNat < m6HdrTotalBytes ∨
          ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
            fullInitAvailInsufficient (avail.toNat - fullM6ExtBytes) mv nc) →
        Q (0#64, ()) m') ∧
      (∀ (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (j : Nat) (rest : List UInt8)
          (Pad : Mem 64 → Prop) (m' : Mem 64),
        let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
        hp ≠ 0#64 →
        M6Geom hp ext0 → SearchHdrBounds h0 → h0.min_depth.toNat ≤ 1000 →
        ArrLensOk h0 ArrayFieldTag.all vs0 →
        SearchSparseInv (shiftDownCnf CNF.empty) h0 vs0 →
        parseHeader cnfBytes = some (h0.d.mv.toNat, h0.d.nc.toNat, rest) →
        j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        h0.cur_vars = h0.d.mv → h0.d.cur = cnf_ptr + BitVec.ofNat 64 j →
        h0.arena_len = 0#64 → h0.wlen = 1#64 → h0.trail_end = 0#64 →
        h0.propagated = 0#64 → h0.cur_level = 0#64 → h0.fuel = fuel →
        h0.oom = 0#64 → h0.inconsistent = 0#64 → h0.probing = 0#64 →
        vs0.values = List.replicate (2 * h0.max_vars.toNat) 0#8 →
        vs0.watch_vec = List.replicate (4 * h0.max_vars.toNat) 0#32 →
        (∀ m_body,
          (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
            ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
          region work_base avail.toNat m_body) →
        (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
          ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆ R) m' →
        Q (hp, ()) m')

/-- Small-footprint contract for `kissat_parse_dimacs_body(h, cend)`. -/
@[expose] public def parseDimacsBodySpec : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (cnf_ptr : BitVec 64)
      (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ i0 ≤ cnfBytes.length ∧
      parseHeader cnfBytes = some (h.d.mv.toNat, h.d.nc.toNat, cnfBytes.drop i0) ∧
      h.cur_vars = h.d.mv ∧ h.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      h.cur_level = 0#64 ∧ h.trail_end = 0#64 ∧ h.propagated = 0#64 ∧
      h.arena_len = 0#64 ∧ h.oom = 0#64 ∧ h.probing = 0#64 ∧ h.inconsistent = 0#64 ∧
      vs.values = List.replicate (2 * h.max_vars.toNat) 0#8 ∧
      vs.watch_vec = List.replicate (4 * h.max_vars.toNat) 0#32 ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv (shiftDownCnf CNF.empty) h vs ∧
      (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel = h.fuel → (r ≠ 0#64 → h'.oom = 0#64) → h'.probing = 0#64 →
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
        (r = 1#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
          SearchSparseInv (shiftDownCnf cnf) h' vs' ∧ h'.cur_level = 0#64) →
        (UnitUnsatTrace h.d.mv.toNat (vs.values.take (2 * h.d.mv.toNat))
          (cnfBytes.drop i0) h.d.nc.toNat → r = 20#64) →
        (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 5. Frame-Parameterized (`With F`) Contracts for Stage-2a Certification -/

/-- Forward frame-preservation invariant under `CompactCfgCompat` (covers `emp`, `.min_stk`,
`.walk_vals`, `c.pad`, and any combination thereof). -/
public abbrev CompactCfgFrame (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Prop :=
  ∀ hp h h', CompactCfgCompat h h' → ∀ m, F hp h m → F hp h' m

/-- Empty frame predicate used to recover standalone unframed `*_wp` corollaries. -/
@[expose] public def empHdrFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

public theorem empHdrFrame_ok : CompactCfgFrame empHdrFrame :=
  fun _ _ _ _ _ hm => hm

/-- Forward preservation invariant on `(hp, h, Pad)` across `CompactCfgCompat`. -/
public abbrev CompactOkFrame
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ hp h h' Pad, CompactCfgCompat h h' → Ok hp h Pad → Ok hp h' Pad

/-- Generic extra-array + padding frame tying `(ArrayFieldTag.all.filter (· ∉ as))` arrays and
an abstract `Pad : Mem 64 → Prop` under `Ok hp h Pad`. -/
@[expose] public def extraArrFrame
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (as : List ArrayFieldTag) (Pad : Mem 64 → Prop)
    (hp : BitVec 64) (h : FullHdr) (m : Mem 64) : Prop :=
  Ok hp h Pad ∧
  ∃ (vs_ex : ArrVals), ArrLensOk h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ∧
    (ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ⋆ Pad) m

public theorem extraArrFrame_ok
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (hOk : CompactOkFrame Ok)
    (as : List ArrayFieldTag) (Pad : Mem 64 → Prop) :
    CompactCfgFrame (extraArrFrame Ok as Pad) := by
  intro hp h h' hcomp m ⟨hok, vs_ex, hl_ex, hm_ex⟩
  refine ⟨hOk hp h h' Pad hcomp hok, vs_ex, ?_, ?_⟩
  · intro a ha
    rw [hcomp.expectedArrLen_eq a]
    exact hl_ex a ha
  · rw [← hcomp.arrSet_congr (as := ArrayFieldTag.all.filter (· ∉ as)) (vs := vs_ex)]
    exact hm_ex

/-- Framed small-footprint contract for `kissat_search_propagate(h)` over `SearchPrepMem`. -/
@[expose] public def searchPropagateSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInvW F0 F_cur h vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        SearchSparseInvW F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.cur_level = h.cur_level →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h.cur_level ≠ 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 0#64 → h'.propagated = h'.trail_end ∧ (h.oom = 0#64 → h'.oom = 0#64) ∧
          (h.propagated.toNat < h.trail_end.toNat → h'.fuel.toNat < h.fuel.toNat)) →
        (r = 1#64 → h'.fuel.toNat < h.fuel.toNat ∧ h'.oom = 0#64 ∧
          LearnConflictOkW F_cur h' vs') →
        (r = 2#64 → h'.oom ≠ 0#64 ∨ h'.fuel = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed small-footprint contract for `kissat_sparse_collect(h)` over `SearchPrepMem`. -/
@[expose] public def sparseCollectSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_vars = h.cur_vars → h'.cur_level = 0#64 → h'.fuel = h.fuel →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
        (∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧ vs.values[l]?.getD 0#8 = 0#8) →
        (r = 2#64 → F0.Unsat) →
        (r = 3#64 → h'.oom ≠ 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_scale_delta_probe(h, base)` over `SearchPrepMem`. -/
@[expose] public def prepScaleDeltaSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _base, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ delta : BitVec 64, Q (delta, ()) m

/-- Framed contract for `kissat_has_elim_candidates(h)` over `SearchPrepMem`. -/
@[expose] public def prepHasElimCandsSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (res : Bool) (m' : Mem 64),
        (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m' → Q (res, ()) m'

/-- Framed contract for `kissat_has_elim_candidates(h)` over `SearchMem`. -/
@[expose] public def searchHasElimCandsSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (res : Bool) (m' : Mem 64),
        (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m' → Q (res, ()) m'

/-- Framed contract for `kissat_flush_trail(h)` over `SearchMem`. -/
@[expose] public def searchFlushTrailSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r ≠ 20#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_compact(h)` over `SearchPrepMem`. -/
@[expose] public def prepCompactSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level.toNat ≤ h.cur_level.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_lucky(h)` over `SearchPrepMem`. -/
@[expose] public def prepLuckySpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 0#64 ∨ r = 2#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed small-footprint contract for `kissat_probe(h, initial)` over `SearchPrepMem`. -/
@[expose] public def probeSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (r = 1#64 → h'.oom = 0#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed small-footprint contract for `kissat_backtrack(h, target_lvl)` over `SearchPrepMem`. -/
@[expose] public def backtrackSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      target_lvl.toNat ≤ h.cur_level.toNat ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_level.toNat = min h.cur_level.toNat target_lvl.toNat →
        h'.fuel = h.fuel → h'.oom = h.oom → h'.inconsistent = h.inconsistent →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed small-footprint contract for `kissat_eliminate(h, initial)` over `SearchPrepMem`. -/
@[expose] public def eliminateSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (r = 1#64 → h'.oom = 0#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_lucky(h)` over `SearchMem`. -/
@[expose] public def searchLuckySpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 0#64 ∨ r = 2#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_search_propagate(h)` over `SearchMem`. -/
@[expose] public def searchPropagateSrchSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInvW F0 F_cur h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInvW F0 F_cur h' vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h.cur_level ≠ 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 → h'.fuel.toNat < h.fuel.toNat ∧ h'.oom = 0#64 ∧ LearnConflictOkW F_cur h' vs') →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_analyze(h)` over `SearchMem`. -/
@[expose] public def searchAnalyzeSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInvW F0 F_cur h vs ∧ h.oom = 0#64 ∧ LearnConflictOkW F_cur h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs') →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_reduce(h, false)` over `SearchMem`. -/
@[expose] public def searchReduceSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool] [i64] :=
  fun (hp, f, ()) m Q _ =>
    f = false ∧
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' →
        ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for scalar-update helpers (`kissat_classify`, `kissat_set_watermark`,
`kissat_switch_search_mode`) over `SearchMem`. -/
@[expose] public def searchM6ScalarSpecWith (extraArgs : List Ty)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec (i64 :: extraArgs) [] :=
  fun (hp, _) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → searchView h' = searchView h → h'.fuel = h.fuel → h'.oom = h.oom →
        ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed contract for `kissat_restarting(h)` over `SearchMem`. -/
@[expose] public def searchRestartingSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → searchView h' = searchView h → h'.fuel = h.fuel → h'.oom = h.oom →
        ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_restart(h)` over `SearchMem`. -/
@[expose] public def restartSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.fuel = h.fuel → h'.cur_level.toNat ≤ h.cur_level.toNat →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed contract for `kissat_reorder(h, budget)` over `SearchMem`. -/
@[expose] public def reorderSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_level = h.cur_level → h'.fuel = h.fuel →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_rephase(h)` over `SearchMem`. -/
@[expose] public def rephaseSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.cur_level.toNat ≤ h.cur_level.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Framed contract for `kissat_simplify(h, dp, de)` over `SearchMem`. -/
@[expose] public def searchSimplifySpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool, .bool] [i64] :=
  fun (hp, do_probe, _de, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' →
        ArrLensOk h' searchArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ (do_probe = true → h'.cur_level = 0#64)) →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_decide(h)` over `SearchMem`. -/
@[expose] public def decideSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        SearchSparseInv F0 h' vs' →
        h'.fuel = h.fuel → (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → h'.cur_level.toNat = h.cur_level.toNat + 1 ∧
          h'.trail_end.toNat = h.trail_end.toNat + 1) →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_simplify(h, do_probe, do_elim)` over `SearchPrepMem`. -/
@[expose] public def simplifySpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool, .bool] [i64] :=
  fun (hp, do_probe, _de, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ (do_probe = true → h'.cur_level = 0#64)) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_preprocess(h)` over `SearchPrepMem`. -/
@[expose] public def preprocessSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_search(h)` over `SearchMem`. -/
@[expose] public def searchSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h searchArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' searchArrs vs' →
        (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed contract for `kissat_init_workspace` attaching an abstract `Ok` predicate on `Pad`. -/
@[expose] public def initWorkspaceSpecWith
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, work_base, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_base.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
        (avail.toNat < m6HdrTotalBytes ∨
          ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
            fullInitAvailInsufficient (avail.toNat - fullM6ExtBytes) mv nc) →
        Q (0#64, ()) m') ∧
      (∀ (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (j : Nat) (rest : List UInt8)
          (Pad : Mem 64 → Prop) (m' : Mem 64),
        let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
        hp ≠ 0#64 → Ok hp h0 Pad →
        M6Geom hp ext0 → SearchHdrBounds h0 → h0.min_depth.toNat ≤ 1000 →
        ArrLensOk h0 ArrayFieldTag.all vs0 →
        SearchSparseInv (shiftDownCnf CNF.empty) h0 vs0 →
        parseHeader cnfBytes = some (h0.d.mv.toNat, h0.d.nc.toNat, rest) →
        j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        h0.cur_vars = h0.d.mv → h0.d.cur = cnf_ptr + BitVec.ofNat 64 j →
        h0.arena_len = 0#64 → h0.wlen = 1#64 → h0.trail_end = 0#64 →
        h0.propagated = 0#64 → h0.cur_level = 0#64 → h0.fuel = fuel →
        h0.oom = 0#64 → h0.inconsistent = 0#64 → h0.probing = 0#64 →
        vs0.values = List.replicate (2 * h0.max_vars.toNat) 0#8 →
        vs0.watch_vec = List.replicate (4 * h0.max_vars.toNat) 0#32 →
        (∀ m_body,
          (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
            ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
          region work_base avail.toNat m_body) →
        (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
          ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆ R) m' →
        Q (hp, ()) m')

/-- Framed contract for `kissat_parse_dimacs_body(h, cend)` over `SearchPrepMem`. -/
@[expose] public def parseDimacsBodySpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (cnf_ptr : BitVec 64)
      (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ i0 ≤ cnfBytes.length ∧
      parseHeader cnfBytes = some (h.d.mv.toNat, h.d.nc.toNat, cnfBytes.drop i0) ∧
      h.cur_vars = h.d.mv ∧ h.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      h.cur_level = 0#64 ∧ h.trail_end = 0#64 ∧ h.propagated = 0#64 ∧
      h.arena_len = 0#64 ∧ h.oom = 0#64 ∧ h.probing = 0#64 ∧ h.inconsistent = 0#64 ∧
      vs.values = List.replicate (2 * h.max_vars.toNat) 0#8 ∧
      vs.watch_vec = List.replicate (4 * h.max_vars.toNat) 0#32 ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv (shiftDownCnf CNF.empty) h vs ∧
      (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel = h.fuel → (r ≠ 0#64 → h'.oom = 0#64) → h'.probing = 0#64 →
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
        (r = 1#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
          SearchSparseInv (shiftDownCnf cnf) h' vs' ∧ h'.cur_level = 0#64) →
        (UnitUnsatTrace h.d.mv.toNat (vs.values.take (2 * h.d.mv.toNat))
          (cnfBytes.drop i0) h.d.nc.toNat → r = 20#64) →
        (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 6. Unframed Specializations (`empHdrFrame` / `extraArrFrame (fun _ _ _ => True)`) -/

private theorem lift_frame_sep1 {A F F' R : Mem 64 → Prop} (hF : ∀ x, F x → F' x) {m : Mem 64}
    (hm : (A ⋆ (F ⋆ R)) m) : (A ⋆ F' ⋆ R) m :=
  sep_cast (sep_mono_r (P := A) (Q := F ⋆ R) (Q' := F' ⋆ R)
    (fun _ hx => sep_mono hF hx) hm) (by ac_rfl)

private theorem lift_frame_sep2 {B A F F' R : Mem 64 → Prop} (hF : ∀ x, F x → F' x) {m : Mem 64}
    (hm : (B ⋆ A ⋆ (F ⋆ R)) m) : (B ⋆ A ⋆ F' ⋆ R) m :=
  sep_cast (sep_mono_r (P := B) (Q := A ⋆ (F ⋆ R)) (Q' := A ⋆ F' ⋆ R)
    (fun _ hx => lift_frame_sep1 hF hx) (sep_cast hm (by ac_rfl))) (by ac_rfl)

public theorem searchPropagateSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (searchPropagateSpecWith F).Le searchPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hw, hm, hQ⟩
  refine ⟨F0, F_cur, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hw, sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hw' hcv' hcl' hfl' hte' hvp' hr' h0 h1 h2 hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hw' hcv' hcl' hfl' hte' hvp' hr' h0 h1 h2
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem sparseCollectSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (sparseCollectSpecWith F).Le sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, hcl0, sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hsp' hcv' hcl' hfl' hr' h01 hvp' h1 h2 h3 hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hsp' hcv' hcl' hfl' hr' h01 hvp' h1 h2 h3
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem prepScaleDeltaSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} :
    (prepScaleDeltaSpecWith F).Le scaleDeltaProbeSpec := by
  rintro ⟨hp, base, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, _, hm, hQ⟩
  unfold SearchPrepMem at hm
  exact ⟨h, array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆ swpSchedRegion h ⋆
    F hp h ⋆ R, by simpa only [sep_assoc] using hm, hQ⟩

public theorem prepHasElimCandsSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} :
    (prepHasElimCandsSpecWith F).Le Spec.Eliminate.hasElimCandidatesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hb, hl, hm, hQ⟩
  have hm0 := hm
  unfold SearchPrepMem at hm
  rw [ArrSet.carve [.flags, .values] (by decide) preprocessArrs_nodup (by decide)] at hm
  have hm_split :
      (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.filter (· ∉ [.flags, .values])) vs ⋆ swpSchedRegion h ⋆
          F hp h ⋆ R)) m := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
    framecalc using hm
  exact ⟨h, vs.flags, vs.values,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ [.flags, .values])) vs ⋆ swpSchedRegion h ⋆
      F hp h ⋆ R,
    ⟨hb.dense.max_vars_lt, hb.dense.cur_vars_le, hl .flags (by decide), hl .values (by decide)⟩,
    hm_split, fun b => hQ b m hm0⟩

public theorem searchHasElimCandsSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} :
    (searchHasElimCandsSpecWith F).Le Spec.Eliminate.hasElimCandidatesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hb, hl, hm, hQ⟩
  have hm0 := hm
  unfold SearchMem at hm
  rw [ArrSet.carve [.flags, .values] (by decide) searchArrs_nodup (by decide)] at hm
  have hm_split :
      (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (searchArrs.filter (· ∉ [.flags, .values])) vs ⋆ swpSchedRegion h ⋆
          F hp h ⋆ R)) m := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
    framecalc using hm
  exact ⟨h, vs.flags, vs.values,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (searchArrs.filter (· ∉ [.flags, .values])) vs ⋆ swpSchedRegion h ⋆
      F hp h ⋆ R,
    ⟨hb.dense.max_vars_lt, hb.dense.cur_vars_le, hl .flags (by decide), hl .values (by decide)⟩,
    hm_split, fun b => hQ b m hm0⟩

public theorem probeSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (probeSpecWith F).Le probeSpec := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, hcl0, sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hfl' hr' h20 hpinc h1 hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hfl' hr' h20 hpinc h1
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem backtrackSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (backtrackSpecWith F).Le backtrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, htl, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, htl, hm6, hb, hl, hsp, sep_cast hm (by ac_rfl),
    fun h' ext' vs' m' hm6' hc' hb' hl' hsp' hcl' hfl' hoom hinc hm' => ?_⟩
  exact hQ h' ext' vs' m' hm6' hc' hb' hl' hsp' hcl' hfl' hoom hinc
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem eliminateSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (eliminateSpecWith F).Le eliminateSpec := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, hcl0, sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hfl' hr' h20 hinc h1 hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hfl' hr' h20 hinc h1
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem searchM6ScalarSpecWith_of_spec {extraArgs : List Ty}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (searchM6ScalarSpecWith extraArgs F).Le (m6ScalarUpdateSpec extraArgs) := by
  rintro ⟨hp, _⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  refine ⟨h, ext, ArrSet h searchArrs vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R, hm6,
    sep_cast hm (by ac_rfl), fun h' ext' m' hm6' hv hfl hoom hm' => ?_⟩
  have hce : h.CfgEq h' := congrArg SearchCoreView.cfg hv
  have hl' : ArrLensOk h' searchArrs vs := arrLensOk_of_cfgEq hce hl
  have hsp' : SearchSparseInv F0 h' vs := searchSparseInv_of_view hv hsp
  have hm1 : (SearchMem hp h' ext' vs ⋆ (F hp h ⋆ R)) m' := by
    unfold SearchMem
    rw [← ArrSet.congr_hdr hce, swpSchedRegion_cfgEq hce]
    exact sep_cast hm' (by ac_rfl)
  exact hQ h' ext' vs m' hm6' hv hfl hoom hl' hsp'
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hce)) hm1)

public theorem searchRestartingSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (searchRestartingSpecWith F).Le restartingSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  refine ⟨h, ext, ArrSet h searchArrs vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R, hm6,
    sep_cast hm (by ac_rfl), fun r h' ext' m' hm6' hv hfl hoom hm' => ?_⟩
  have hce : h.CfgEq h' := congrArg SearchCoreView.cfg hv
  have hl' : ArrLensOk h' searchArrs vs := arrLensOk_of_cfgEq hce hl
  have hsp' : SearchSparseInv F0 h' vs := searchSparseInv_of_view hv hsp
  have hm1 : (SearchMem hp h' ext' vs ⋆ (F hp h ⋆ R)) m' := by
    unfold SearchMem
    rw [← ArrSet.congr_hdr hce, swpSchedRegion_cfgEq hce]
    exact sep_cast hm' (by ac_rfl)
  exact hQ r h' ext' vs m' hm6' hv hfl hoom hl' hsp'
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hce)) hm1)

public theorem restartSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (restartSpecWith F).Le restartSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, sep_cast hm (by ac_rfl),
    fun h' ext' vs' m' hm6' hc' hb' hl' hsp' hfl' hcl' hm' => ?_⟩
  exact hQ h' ext' vs' m' hm6' hc' hb' hl' hsp' hfl' hcl'
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem reorderSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (reorderSpecWith F).Le reorderSpec := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hsp' hcl' hfl' hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hsp' hcl' hfl'
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem rephaseSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (rephaseSpecWith F).Le rephaseSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, sep_cast hm (by ac_rfl),
    fun h' ext' vs' m' hm6' hc' hb' hl' hsp' hcl' hfl' hm' => ?_⟩
  exact hQ h' ext' vs' m' hm6' hc' hb' hl' hsp' hcl' hfl'
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem decideSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (decideSpecWith F).Le decideSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hsp' hfl' hr' h1 hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hsp' hfl' hr' h1
    (lift_frame_sep1 (hF hp h h' (.of_cfgEq hc')) hm')

public theorem initWorkspaceSpecWith_true_of_spec :
    (initWorkspaceSpecWith (fun _ _ _ => True)).Le initWorkspaceSpec := by
  rintro ⟨cp, cend, wb, av, fl, ⟨⟩⟩ m Q X ⟨bs, R, h1, h2, h3, hm, hf0, hok⟩
  refine ⟨bs, R, h1, h2, h3, hm, hf0, ?_⟩
  intro h0' ext0 vs0 j rest Pad m' hp hne
  exact hok h0' ext0 vs0 j rest Pad m' hne trivial

public theorem parseDimacsBodySpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (parseDimacsBodySpecWith F).Le parseDimacsBodySpec := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨h, ext, vs, cp, bs, i0, R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨h, ext, vs, cp, bs, i0, F hp h ⋆ R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hm6, hb, hl, hsp,
    sep_cast hm (by ac_rfl), fun r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' hoom hpr h20 h1p hu
      hm' => ?_⟩
  exact hQ r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' hoom hpr h20 h1p hu
    (lift_frame_sep2 (hF hp h h' (.of_cfgEq hc')) hm')

end LeanQbe.T.Examples.Kissat.Proofs.Search
