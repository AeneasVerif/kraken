/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0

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
    simp only [expectedArrLen, ArrayFieldTag.elemTy, Ty.bytes, Ty.size] <;>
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
        h'.fuel.toNat ≤ h.fuel.toNat → h.trail_end.toNat ≤ h'.trail_end.toNat →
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
        (r = 1#64 → h.trail_end.toNat < h'.trail_end.toNat) →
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
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_backtrack(h, target_lvl)`. -/
@[expose] public def backtrackSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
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
        SearchSparseInv F0 h' vs' →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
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
            avail.toNat - fullM6ExtBytes < fullFixedBytes mv + nc * 40 + 136) →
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
            ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
          region work_base avail.toNat m_body) →
        (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
          ArrSet h0 ArrayFieldTag.all vs0 ⋆ Pad ⋆ R) m' →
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

end LeanQbe.T.Examples.Kissat.Proofs.Search
