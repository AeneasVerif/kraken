/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.All
public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
public import LeanQbe.T.Examples.Kissat.DetReloc.DetInitImplWP
public import LeanQbe.T.Examples.Kissat.DetReloc.DetSeededWP
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Spec.Lib.InternalFull
import LeanQbe.T.Examples.Kissat.Proofs.FullLeaf
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_workspace
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.SeededStages
import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Relocation-Aware Kissat Host Environment & `ModuleOk` (`Kissat.DetReloc.DetEnv`)

Defines `detEnv ρ₁ : Env` overriding `Proofs.Full.fullEnv` on ONLY `12` functions (`7` boundary
phases carrying `AllDataArrsInRData ρ₁ h` / `InRData` + `5` init/solve wrappers carrying placement
bounds), and proves `kissatDetModuleOk ρ₁ : ModuleOk (detEnv ρ₁) kissatModule` by:
- Reusing `Proofs.Full.full_moduleOk` + `wp_env_agree_of_callsOk` (`t_kernel_rfl`) across ALL `449`
  non-wrapper functions (`442` untouched + `7` leaf phases);
- Explicit FrameCalc WP proofs for the `5` init/solve wrappers.

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Src.Search
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Proofs.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Search

/-! ## 1. Overridden Specifications & `detEnv ρ₁` -/

@[expose] public def InRIn (ρ : Placement) (p : BitVec 64) (len : Nat) : Prop :=
  (ρ.base 0).toNat ≤ p.toNat ∧ p.toNat + len ≤ (ρ.base 0).toNat + ρ.size 0

@[expose] public def detParseDimacsBodySpec (ρ₁ : Placement) : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      InRIn ρ₁ cnf_ptr cnfBytes.length ∧
      AllDataArrsInRData ρ₁ h ∧
      ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs' →
        (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def detPreprocessSpec (ρ₁ : Placement) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      SwpSchedInRData ρ₁ h ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def detSearchSpec (ρ₁ : Placement) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      SwpSchedInRData ρ₁ h ∧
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

@[expose] public def detInitStateImplSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (cnf_ptr, cend, hdr_addr, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      ρ₁.base 2 = hdr_addr + 1152#64 ∧
      avail.toNat ≤ 1152 + ρ₁.size 2 ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      hdr_addr.toNat + avail.toNat < 2 ^ 64 ∧
      1152 ≤ avail.toNat ∧
      (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m' →
        (∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
          Spec.Internal.initAvailInsufficient avail.toNat mv nc) →
        Q (false, ()) m') ∧
      (∀ (hd : FullHdr)
          (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
            hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
          (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m')

public abbrev detInitStateSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64] [.bool] :=
  detInitStateImplSpec ρ₁

@[expose] public def detInitWorkspaceSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, work_base, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      ρ₁.base 2 = work_base + 3456#64 ∧
      avail.toNat ≤ 3456 + ρ₁.size 2 ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_base.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
        (avail.toNat < 3456 ∨
          ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
            Spec.Internal.initAvailInsufficient (avail.toNat - 2304) mv nc) →
        Q (0#64, ()) m') ∧
      (∀ (h : FullHdr) (ext : List (BitVec 64))
          (a : InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
            h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat)
          (j : Nat) (rest : List UInt8) (m' : Mem 64),
        3456 ≤ avail.toNat →
        ext.length = 288 →
        InitStateHdrOk h (work_base + 2304#64) (avail.toNat - 2304) cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (h.At (work_base + 2304#64)) ⋆
          initStateArrsMem h (avail.toNat - 2304) a ⋆ R) m' →
        Q (work_base + 2304#64, ()) m')

@[expose] public def detSolveBytesSeededSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_len, fuel, seed, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
      ValidPlacement kissatRelocCfg ρ₁ ∧
      InRIn ρ₁ cnf_ptr cnfBytes.length ∧
      work_ptr = ρ₁.base 1 ∧
      wlen = 3456 + ρ₁.size 2 ∧
      ρ₁.base 2 = ρ₁.base 1 + 3456#64 ∧
      cnf_len = BitVec.ofNat 64 cnfBytes.length ∧
      work_len = BitVec.ofNat 64 wlen ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + wlen < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        Solver.SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r →
        (seed >>> 63#64 = 0#64 → r = 10#64 →
          (∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (∃ vp : BitVec 64,
            loadVal m' i64 (work_ptr + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat)) →
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def detSolveBytesSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
      ValidPlacement kissatRelocCfg ρ₁ ∧
      InRIn ρ₁ cnf_ptr cnfBytes.length ∧
      work_ptr = ρ₁.base 1 ∧
      wlen = 3456 + ρ₁.size 2 ∧
      ρ₁.base 2 = ρ₁.base 1 + 3456#64 ∧
      cnf_len = BitVec.ofNat 64 cnfBytes.length ∧
      work_len = BitVec.ofNat 64 wlen ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + wlen < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        Solver.SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r →
        (r = 10#64 →
          (∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (∃ vp : BitVec 64,
            loadVal m' i64 (work_ptr + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat)) →
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def detNewSpecs (ρ₁ : Placement) : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], detZeroTables1Spec ρ₁, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], detZeroTables2Spec ρ₁, true⟩
  , ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], detParseDimacsBodySpec ρ₁, true⟩
  , ⟨"kissat_preprocess", [i64], [i64], detPreprocessSpec ρ₁, true⟩
  , ⟨"kissat_search", [i64], [i64], detSearchSpec ρ₁, true⟩
  , ⟨"kissat_extend", [i64], [], detExtendSpec ρ₁, true⟩
  , ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], detCheckModelSpec ρ₁, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
      detInitStateImplSpec ρ₁, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
      detInitStateSpec ρ₁, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      detInitWorkspaceSpec ρ₁, true⟩
  , ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
      detSolveBytesSeededSpec ρ₁, true⟩
  , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      detSolveBytesSpec ρ₁, true⟩ ]

@[expose] public def overridden12Names : List Sym :=
  [ "kissat_zero_tables_part1"
  , "kissat_zero_tables_part2"
  , "kissat_parse_dimacs_body"
  , "kissat_preprocess"
  , "kissat_search"
  , "kissat_extend"
  , "kissat_check_model"
  , "kissat_init_state_impl"
  , "kissat_init_state"
  , "kissat_init_workspace"
  , "kissat_solve_bytes_seeded"
  , "kissat_solve_bytes" ]

@[expose] public def wrapper5Names : List Sym :=
  [ "kissat_init_state_impl"
  , "kissat_init_state"
  , "kissat_init_workspace"
  , "kissat_solve_bytes_seeded"
  , "kissat_solve_bytes" ]

@[expose] public def detEnv (ρ₁ : Placement) : Env :=
  Env.override overridden12Names (Env.ofTable (detNewSpecs ρ₁)) fullEnv

/-! ## 2. Environment Capabilities & Untouched `fullEnv` Projections -/

private theorem detNewSpecs_names (ρ₁ : Placement) :
    (detNewSpecs ρ₁).map SpecEntry.name = overridden12Names := rfl

public theorem detNewSpecs_nodup (ρ₁ : Placement) :
    ((detNewSpecs ρ₁).map SpecEntry.name).Nodup := by
  rw [detNewSpecs_names]
  decide

private theorem detEnv_sat_new (ρ₁ : Placement) :
    (detEnv ρ₁).Sat (detNewSpecs ρ₁) := by
  refine Env.Sat.override_new (Env.Sat.ofTable_self (detNewSpecs_nodup ρ₁)) ?_
  intro e he
  simp only [detNewSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [overridden12Names]

public theorem detEnv_has_zero_tables_part1 (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_zero_tables_part1" (detZeroTables1Spec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_zero_tables_part1", [i64], [],
    detZeroTables1Spec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detZeroTables1Spec; xfree)

public theorem detEnv_has_zero_tables_part2 (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_zero_tables_part2" (detZeroTables2Spec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_zero_tables_part2", [i64], [],
    detZeroTables2Spec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detZeroTables2Spec; xfree)

public theorem detEnv_has_parse_dimacs_body (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_parse_dimacs_body" (detParseDimacsBodySpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
    detParseDimacsBodySpec ρ₁, true⟩) (by simp [detNewSpecs])
    (by unfold detParseDimacsBodySpec; xfree)

public theorem detEnv_has_preprocess (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_preprocess" (detPreprocessSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_preprocess", [i64], [i64],
    detPreprocessSpec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detPreprocessSpec; xfree)

public theorem detEnv_has_search (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_search" (detSearchSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_search", [i64], [i64],
    detSearchSpec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detSearchSpec; xfree)

public theorem detEnv_has_extend (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_extend" (detExtendSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_extend", [i64], [],
    detExtendSpec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detExtendSpec; xfree)

public theorem detEnv_has_check_model (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_check_model" (detCheckModelSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64],
    detCheckModelSpec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detCheckModelSpec; xfree)

public theorem detEnv_has_init_state_impl (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_init_state_impl" (detInitStateImplSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
    detInitStateImplSpec ρ₁, true⟩) (by simp [detNewSpecs])
    (by unfold detInitStateImplSpec; xfree)

public theorem detEnv_has_init_state (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_init_state" (detInitStateSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
    detInitStateSpec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detInitStateSpec; xfree)

public theorem detEnv_has_init_workspace (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_init_workspace" (detInitWorkspaceSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
    detInitWorkspaceSpec ρ₁, true⟩) (by simp [detNewSpecs])
    (by unfold detInitWorkspaceSpec; xfree)

public theorem detEnv_has_solve_bytes_seeded (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_solve_bytes_seeded" (detSolveBytesSeededSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_solve_bytes_seeded",
    [i64, i64, i64, i64, i64, i64], [i64], detSolveBytesSeededSpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (by unfold detSolveBytesSeededSpec; xfree)

public theorem detEnv_has_solve_bytes (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_solve_bytes" (detSolveBytesSpec ρ₁) :=
  (detEnv_sat_new ρ₁).has (e := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
    detSolveBytesSpec ρ₁, true⟩) (by simp [detNewSpecs]) (by unfold detSolveBytesSpec; xfree)

public theorem detEnv_eq_fullEnv_of_not_mem {ρ₁ : Placement} {f : Sym}
    (hout : f ∉ overridden12Names) {as bs xs m Q X} :
    detEnv ρ₁ f as bs xs m Q X ↔ fullEnv f as bs xs m Q X :=
  Env.override_neg hout

public theorem fullEnv_sat : fullEnv.Sat Proofs.Full.fullSpecs :=
  Env.Sat.ofTable Proofs.Full.fullSpecs_nodup fun _ h => h

private theorem fullEnv_sat_preProp : fullEnv.Sat Proofs.FullLeaf.prePropLeafSpecs :=
  fullEnv_sat.left.left.left

private theorem fullEnv_sat_postProp : fullEnv.Sat Proofs.FullLeaf.postPropLeafSpecs :=
  fullEnv_sat.left.right

public theorem fullEnv_sat_dimacs : fullEnv.Sat Spec.Dimacs.specs :=
  fullEnv_sat_preProp.left.left.left.left.left.left.left.left.left.right

public theorem fullEnv_sat_tiers : fullEnv.Sat Spec.Tiers.specs :=
  fullEnv_sat_preProp.left.left.right

public theorem fullEnv_sat_internal : fullEnv.Sat Spec.Internal.fullSpecs :=
  fullEnv_sat_preProp.right

public theorem fullEnv_sat_parse : fullEnv.Sat Spec.Parse.specs := by
  have h := fullEnv_sat_postProp
  unfold Proofs.FullLeaf.postPropLeafSpecs at h
  exact h.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left
    |>.left.left.left.left.left.left.left.left.left.left

public theorem fullEnv_sat_extend : fullEnv.Sat Spec.Extend.specs := by
  have h := fullEnv_sat_postProp
  unfold Proofs.FullLeaf.postPropLeafSpecs at h
  exact h.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left
    |>.right

public theorem fullEnv_has_zt1 : fullEnv.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
  Env.Sat.has fullEnv_sat_internal List.mem_cons_self kissatZeroTables1Spec_xfree

public theorem fullEnv_has_zt2 : fullEnv.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
  Env.Sat.has fullEnv_sat_internal (.tail _ List.mem_cons_self) kissatZeroTables2Spec_xfree

public theorem fullEnv_has_fixed_bytes : fullEnv.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
  Env.Sat.has fullEnv_sat_internal (.tail _ (.tail _ List.mem_cons_self))
    kissatFixedBytesSpec_xfree

public theorem fullEnv_has_init_header : fullEnv.Has "kissat_init_header" kissatInitHeaderSpec :=
  Env.Sat.has fullEnv_sat_internal (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    kissatInitHeaderSpec_xfree

public theorem fullEnv_has_calc_max_vars :
    fullEnv.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
  Env.Sat.has fullEnv_sat_internal
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    kissatCalcMaxVarsSpec_xfree

public theorem fullEnv_has_calc_extend_cap :
    fullEnv.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
  Env.Sat.has fullEnv_sat_internal
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    kissatCalcExtendCapSpec_xfree

public theorem fullEnv_has_calc_scratch_cap :
    fullEnv.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
  Env.Sat.has fullEnv_sat_internal
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    kissatCalcScratchCapSpec_xfree

public theorem fullEnv_has_init_arenas :
    fullEnv.Has "kissat_init_arenas" kissatInitArenasSpec :=
  Env.Sat.has fullEnv_sat_internal
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self))))))))
    kissatInitArenasSpec_xfree

/-! ## 3. Word-Level `FullHdr` Equality & `AllDataArrsInRData` Transfer -/

private theorem wordsToBytes_inj :
    ∀ {ws₁ ws₂ : List (BitVec 64)},
      ws₁.length = ws₂.length → wordsToBytes ws₁ = wordsToBytes ws₂ → ws₁ = ws₂
  | [], [], _, _ => rfl
  | w₁ :: ws₁, w₂ :: ws₂, hlen, hwb => by
    simp only [wordsToBytes, List.flatMap_cons] at hwb
    have ⟨hbs, htl⟩ := List.append_inj hwb (by simp [Int.toBytes_length])
    have hw : w₁ = w₂ := by
      have load_at : ∀ v : BitVec 64,
          loadVal ((Int.toBytes 8 v.toInt).At 0#64) (.bits 64) 0#64 =
            some (BitVec.ofInt 64 v.toInt) :=
        fun v => loadVal_toBytes_bits (n := 64) (a := 0#64) (x := v.toInt) (by decide)
          (R := emp) (m := (Int.toBytes 8 v.toInt).At 0#64) (by rw [sep_emp]; rfl)
      have l1 := load_at w₁
      have l2 := load_at w₂
      rw [hbs, l2, Option.some.injEq] at l1
      have hbv : ∀ x : BitVec 64, BitVec.ofInt 64 x.toInt = x := fun x => by grind
      simpa [hbv] using l1.symm
    have hrest := wordsToBytes_inj (Nat.succ.inj hlen) htl
    rw [hw, hrest]

private theorem fullHdrWords_eq_of_bytes_eq {h₁ h₂ : FullHdr}
    (hb : h₁.toBytes = h₂.toBytes) : fullHdrWords h₁ = fullHdrWords h₂ := by
  have hw :=
    (fullHdrToBytes_eq_wordsToBytes h₁).symm.trans (hb.trans (fullHdrToBytes_eq_wordsToBytes h₂))
  exact wordsToBytes_inj (by rw [fullHdrWords_length, fullHdrWords_length]) hw

private theorem allDataArrsInRData_congr_words {ρ₁ : Placement} {h₁ h₂ : FullHdr}
    (hw : fullHdrWords h₁ = fullHdrWords h₂)
    (ha : AllDataArrsInRData ρ₁ h₁) : AllDataArrsInRData ρ₁ h₂ := by
  have ⟨hw012, hw3⟩ := List.append_inj hw (by rfl)
  have ⟨hw01, hw2⟩ := List.append_inj hw012 (by rfl)
  have ⟨hw0, hw1⟩ := List.append_inj hw01 (by rfl)
  simp only [fullHdrWords0, List.cons.injEq, and_true] at hw0
  simp only [fullHdrWords1, List.cons.injEq, and_true] at hw1
  simp only [fullHdrWords2, List.cons.injEq, and_true] at hw2
  simp only [fullHdrWords3, List.cons.injEq, and_true] at hw3
  rcases hw0 with ⟨_, _, _, _, e_ac, e_wc, _, _, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    _, _, _, _, _, _, _, h25, h26, h27, h28, h29, h30, _, _, e_md, _, _⟩
  rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, j9, j10, j11, j12, j13, j14, j15, j16, j17, j18,
    e_rc, e_dc, _⟩
  rcases hw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e_mx, _, _, _, k28, k29, k30, k31, k32, k33, k34, k35⟩
  rcases hw3 with ⟨l0, l1, l2, l3, l4, e_ec, _, l7, e_sc, l9, _⟩
  have e_ptr : ∀ a : ArrayFieldTag, a.ptr h₁ = a.ptr h₂ := fun a => by
    cases a <;> dsimp only [ArrayFieldTag.ptr] <;> assumption
  have e_len : ∀ a : ArrayFieldTag, expectedArrLen h₁ a = expectedArrLen h₂ a := fun a => by
    cases a <;> dsimp only [expectedArrLen] <;>
      first | rw [e_mx] | rw [e_md] | rw [e_ac] | rw [e_wc] | rw [e_dc] | rw [e_rc] |
        rw [e_ec] | rw [e_sc] | rfl
  intro a
  dsimp only [DataArrInRData]
  rw [← e_ptr a, ← e_len a]
  exact ha a

private theorem allDataArrsInRData_of_hdr_sep {ρ₁ : Placement} {hp : BitVec 64} {m : Mem 64}
    {h₁ h₂ : FullHdr} {R₁ R₂ : Mem 64 → Prop}
    (hm₁ : (Eq (h₁.At hp) ⋆ R₁) m) (hm₂ : (Eq (h₂.At hp) ⋆ R₂) m)
    (ha : AllDataArrsInRData ρ₁ h₁) : AllDataArrsInRData ρ₁ h₂ := by
  have hl1 := loadBytes_sep_At (FullHdr.toBytes_length h₁ ▸ (by decide : 1152 ≤ 2 ^ 64)) hm₁
  have hl2 := loadBytes_sep_At (FullHdr.toBytes_length h₂ ▸ (by decide : 1152 ≤ 2 ^ 64)) hm₂
  rw [FullHdr.toBytes_length] at hl1 hl2
  rw [hl2, Option.some.injEq] at hl1
  exact allDataArrsInRData_congr_words (fullHdrWords_eq_of_bytes_eq hl1.symm) ha

/-! ## 4. Leaf-Phase `.Le` Bridges (`detEnv` ↔ `fullEnv` / `Framed`) -/

private theorem detParseDimacsBodySpec_le (ρ₁ : Placement) :
    (detParseDimacsBodySpec ρ₁).Le Spec.Parse.parseDimacsBodySpec := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨cp, cbs, i0, h, ext, vs, R, _, _, hpre, hm, hQ⟩
  exact ⟨cp, cbs, i0, h, ext, vs, R, hpre, hm, hQ⟩

private theorem detPreprocessSpec_le (ρ₁ : Placement) :
    (detPreprocessSpec ρ₁).Le Spec.Search.preprocessSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _, _, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩

private theorem detSearchSpec_le (ρ₁ : Placement) :
    (detSearchSpec ρ₁).Le Spec.Search.searchSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _, _, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩

private theorem det_searchPrepArrs_nodup : Spec.Search.preprocessArrs.Nodup := by decide

private theorem det_searchHdrBounds_of_cfg {h h' : Spec.FullHdr} (hcf : h.CfgEq h')
    (hb : Spec.Search.SearchHdrBounds h) (hd : Spec.Dense.DenseHdrBounds h')
    (htmp : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat) : Spec.Search.SearchHdrBounds h' :=
  have hm : h'.d.mv = h.d.mv := congrArg Spec.FullHdrCfg.mv hcf
  have hn : h'.d.nc = h.d.nc := congrArg Spec.FullHdrCfg.nc hcf
  have hbv : h'.bva_cap = h.bva_cap := congrArg Spec.FullHdrCfg.bva_cap hcf
  have hmx : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hcf
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg Spec.FullHdrCfg.delayed_cap hcf
  have hrd : h'.red_cap = h.red_cap := congrArg Spec.FullHdrCfg.red_cap hcf
  have hex : h'.extend_cap = h.extend_cap := congrArg Spec.FullHdrCfg.extend_cap hcf
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg Spec.FullHdrCfg.scratch_cap hcf
  { dense := hd, tmp_len_le := htmp, min_clr_len_le := hmcl, mv_lt := hm ▸ hb.mv_lt
    nc_lt := hn ▸ hb.nc_lt, bva_sum := hm ▸ hbv ▸ hmx ▸ hb.bva_sum
    delayed_cap_lt := hdl ▸ hb.delayed_cap_lt, red_cap_lt := hrd ▸ hb.red_cap_lt
    extend_cap_lt := hex ▸ hb.extend_cap_lt, scratch_cap_lt := hsc ▸ hb.scratch_cap_lt }

private theorem det_marksClear_congr {h h' : Spec.FullHdr} {vs vs' : Spec.ArrVals}
    (hmv : h'.max_vars = h.max_vars) (hmk : vs'.mark = vs.mark) (hlm : vs'.lit_mark = vs.lit_mark)
    (hmc : Spec.Search.MarksClear h vs) : Spec.Search.MarksClear h' vs' :=
  ⟨by unfold Spec.Search.VarMarksClear at *; rw [hmk, hmv]; exact hmc.1,
   by unfold Spec.Search.LitMarksClear at *; rw [hlm, hmv]; exact hmc.2⟩

private theorem det_coreWitness_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : Spec.FullHdr} {vs vs' : Spec.ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent) (hva : vs'.values = vs.values)
    (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) (hw : Spec.Dense.CoreWitnessInv F0 F_cur h vs) :
    Spec.Dense.CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ hw.ext_sound, inconsistent_sound := hinc ▸ hw.inconsistent_sound
    arena := by change Spec.Dense.ArenaClausesInv _ _ _ _; rw [hcv, hal, har]; exact hw.arena
    watches := by
      change Spec.Dense.ModeWatchesInv _ _ _ _ _ _ _ _
      rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hw.watches
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le, trail_lits_lt := hte ▸ hcv ▸ htr ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ htr ▸ hw.trail_vars_nodup, vals_domain := hcv ▸ hva ▸ hw.vals_domain
    vals_neg_iff := hcv ▸ hva ▸ hw.vals_neg_iff
    trail_vals_true := hte ▸ hva ▸ htr ▸ hw.trail_vals_true
    vals_pos_on_trail := hte ▸ hcv ▸ hva ▸ hlv ▸ htr ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hcl ▸ hva ▸ hlv ▸ hw.vals_lvl_le
    dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ hw.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hlv ▸ htr ▸ hw.levels_inhabited
    vals_level0_sound := hcv ▸ hva ▸ hlv ▸ hw.vals_level0_sound
    trail_pos_inv := hte ▸ htp ▸ htr ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hva ▸ hlv ▸ hrs ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hft ▸ hw.frame_trail_lt
    frame_trail_mono := hcl ▸ hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hft ▸ hlv ▸ htr ▸ hw.frame_trail_before_lt
    reason_inv := by rw [hte, hcv, hal, hrs, htr, hlv, hva, har]; exact hw.reason_inv
    reason_lit_mem := by rw [hte, hrs, htr, har]; exact hw.reason_lit_mem
    srch_ok := by rw [hal, har]; exact hw.srch_ok }

private theorem detParseDimacsBody_search_le (ρ₁ : Placement) (Pad : Mem 64 → Prop) :
    (parseDimacsBodySpecIn (fun cp cbs => InRIn ρ₁ cp cbs.length)
      (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad)).Le
      (detParseDimacsBodySpec ρ₁) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨h, ext, vs, cnf_ptr, cnfBytes, i0, R,
    hInCnf, hcend, hfit, hi0, hhdr, hcv, hdcur, hcl0, hte0, hpr0, hal0, hoom0, hprob0, hinc0,
    hvals0, hwvec0, hm6, hsb, hlen, hsp, hm, hQ⟩
  rw [sep_iff] at hm
  obtain ⟨m_l, m_r, hu_o, hd_o, hm_l, h_r⟩ := hm
  rw [sep_iff] at hm_l
  obtain ⟨m_pm, m_ex, hu_i, hd_i, hm_pm, ⟨⟨hAll, hSwp⟩, vs_ex, hl_ex, hm_ex⟩⟩ := hm_l
  have hm_raw : (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆
      (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))) m := by
    have hm1 : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs) ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad)) m_l :=
      sep_iff.mpr ⟨m_pm, m_ex, hu_i, hd_i, hm_pm, hm_ex⟩
    have hm2 : (((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs) ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad)) ⋆ R) m :=
      sep_iff.mpr ⟨m_l, m_r, hu_o, hd_o, hm1, h_r⟩
    unfold SearchPrepMem
    framecalc using hm2
  obtain ⟨F_cur, hw⟩ := hsp
  have hsub : Spec.Parse.parseArrs ⊆ Spec.Search.preprocessArrs := by decide
  have hpnd : Spec.Parse.parseArrs.Nodup := by decide
  have hm00 : ((Eq (h.At hp) ⋆ ArrSet h Spec.Search.preprocessArrs vs) ⋆
      (array64 (hp - 2304#64) ext ⋆ (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))))) m := by
    dsimp only [Spec.Search.SearchPrepMem] at hm_raw; exact sep_cast hm_raw (by ac_rfl)
  have hm0 := Proofs.Full.arrSet_carve_mem hsub det_searchPrepArrs_nodup hpnd hp h vs hm00
  have hm_in : (bytes cnf_ptr cnfBytes ⋆ Spec.Parse.ParseM6Mem hp h ext vs ⋆
      (ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
        (swpSchedRegion h ⋆
          (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))))) m := by
    dsimp only [Spec.Parse.ParseM6Mem]; exact sep_cast hm0 (by ac_rfl)
  have hpb : Spec.Parse.ParseHdrBounds h :=
    { dense := hsb.dense, mv_lt := hsb.mv_lt, mv_le_max := by have := hsb.bva_sum; omega
      nc_lt := hsb.nc_lt, delayed_cap_lt := hsb.delayed_cap_lt, extend_cap_lt := hsb.extend_cap_lt
      extend_len_le := hw.extend_len_le, tmp_len_le := hsb.tmp_len_le }
  have hpsp : Spec.Parse.ParseSparseInv (shiftDownCnf CNF.empty) h vs := ⟨F_cur,
    { witness := hw.witness, watch_ok := hw.watch_ok, cur_level_zero := hcl0
      marks_clear := hw.marks_clear, arena_nodup := hw.arena_nodup
      last_learned := hw.last_learned, first_red_ok := hw.first_red_ok
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero }⟩
  have hpre : Spec.Parse.ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs :=
    { m6 := hm6, bounds := hpb, lens := arrLensOk_subset hsub hlen
      cend_eq := hcend, cnf_fit := hfit
      i0_le := hi0, header_ok := hhdr, cur_vars_eq := hcv, d_cur_eq := hdcur
      cur_level_zero := hcl0, trail_end_zero := hte0, propagated_zero := hpr0
      arena_len_zero := hal0, oom_zero := hoom0, probing_zero := hprob0
      inconsistent_zero := hinc0, values_zero := hvals0, wvec_zero := hwvec0, sparse := hpsp }
  refine ⟨cnf_ptr, cnfBytes, i0, h, ext, vs,
    ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
      (swpSchedRegion h ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))),
    hInCnf, hAll, hpre, hm_in, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let vs'' := Proofs.Full.patchArr Spec.Parse.parseArrs vs' vs
  have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.Parse.parseArrs vs') ⋆
      (ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆
          (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R)))))) m' := by
    dsimp only [Spec.Parse.ParseM6Mem] at hm'; exact sep_cast hm' (by ac_rfl)
  have hm2 := Proofs.Full.arrSet_merge_mem hsub det_searchPrepArrs_nodup hpnd hp (h := h) (h' := h')
    hpst.cfg hm1
  rw [← swpSchedRegion_cfgEq hpst.cfg] at hm2
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ Spec.Search.SearchPrepMem hp h' ext' vs'' ⋆
      (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))) m' := by
    dsimp only [Spec.Search.SearchPrepMem]; exact sep_cast hm2 (by ac_rfl)
  have hAll' : AllDataArrsInRData ρ₁ h' := hAll.congr_cfgEq hpst.cfg
  have hSwp' : SwpSchedInRData ρ₁ h' := hSwp.congr_cfgEq hpst.cfg
  have har' : ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex =
      ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex :=
    ArrSet.congr_hdr hpst.cfg
  rw [har'] at hm_out
  have hl_ex' : ArrLensOk h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex :=
    arrLensOk_of_cfgEq hpst.cfg hl_ex
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hpst.cfg
  have hsb' := det_searchHdrBounds_of_cfg hpst.cfg hsb hpst.bounds.dense hpst.bounds.tmp_len_le
    (by rw [hpst.min_clr_len, hmv]; exact hsb.min_clr_len_le)
  have hm'_l : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs'' ⋆
      ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad) ⋆ R) m' :=
    sep_cast hm_out (by ac_rfl)
  have hm'_ex : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs'' ⋆
      extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad hp h') ⋆ R) m' :=
    sep_mono (fun _ hx => sep_mono_r (fun _ hy => ⟨⟨hAll', hSwp'⟩, vs_ex, hl_ex', hy⟩)
      (sep_cast hx (by ac_rfl))) hm'_l
  refine hQ r h' ext' vs'' m' hpst.m6 hpst.cfg hsb'
    (Proofs.Full.arrLensOk_patch hpst.cfg hpst.lens hlen)
    hpst.ret_cases hpst.fuel hpst.oom_ok hpst.probing hpst.r20_unsat (fun hr1 => ?_)
    hpst.unit_trace (sep_cast hm'_ex (by ac_rfl))
  obtain ⟨cnf, hc_ok, hsp_p, hcl0'⟩ := hpst.r1_inv hr1
  obtain ⟨F_cur', hw'⟩ := hsp_p
  have hmem : ∀ a ∈ Spec.Parse.parseArrs, vs''.get a = vs'.get a := fun a ha => by
    dsimp only [vs'', Proofs.Full.patchArr]; rw [ArrVals.get_ofFn]; simp [ha]
  have hcw'' := det_coreWitness_congr_hdr rfl rfl rfl rfl rfl rfl rfl
    (hmem .values (by decide)) (hmem .level (by decide)) (hmem .reason (by decide))
    (hmem .trail (by decide)) (hmem .trail_pos (by decide)) (hmem .frame_trail (by decide))
    (hmem .watch_vec (by decide)) (hmem .arena (by decide)) (hmem .watch_stk (by decide))
    hw'.witness
  refine ⟨cnf, hc_ok, ⟨F_cur',
    { witness := hcw''
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw'.watch_ok rfl rfl rfl rfl
        (hmem .arena (by decide)) (hmem .watch_vec (by decide)) (hmem .watch_stk (by decide))
      frame_dec_ok := Spec.Search.searchFrameDecOk_of_zero hcl0' _
      marks_clear := det_marksClear_congr rfl (hmem .mark (by decide))
        (hmem .lit_mark (by decide)) hw'.marks_clear
      arena_nodup := by
        rw [show vs''.arena = vs'.arena from hmem .arena (by decide)]; exact hw'.arena_nodup
      last_learned := by
        rw [show vs''.arena = vs'.arena from hmem .arena (by decide),
            show vs''.last_learned = vs'.last_learned from hmem .last_learned (by decide)]
        exact hw'.last_learned
      first_red_ok := by
        rw [show vs''.arena = vs'.arena from hmem .arena (by decide)]
        exact hw'.first_red_ok
      extend_len_le := hw'.extend_len_le, dense_zero := hw'.dense_zero
      swp_sched_len_le := by
        rw [show vs''.glue_used = vs'.glue_used from hmem .glue_used (by decide),
            hpst.glue_used23_eq, hmv]
        exact hw.swp_sched_len_le }⟩, hcl0'⟩

private theorem detPreprocess_search_le (ρ₁ : Placement) (Pad : Mem 64 → Prop) :
    (preprocessSpecWith
      (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad)).Le
      (detPreprocessSpec ρ₁) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  have hm_all : ((SearchPrepMem hp h ext vs ⋆
      extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad hp h) ⋆ R) m ∧
      (AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h) := by
    rw [sep_iff] at hm
    obtain ⟨ml, mr, hul, hdl, hml, hmr⟩ := hm
    rw [sep_iff] at hml
    obtain ⟨mp, me, hup, hdp, hmp, ⟨hOk, vs_ex, hl_ex, hm_ex⟩⟩ := hml
    exact ⟨sep_iff.mpr ⟨ml, mr, hul, hdl, sep_iff.mpr ⟨mp, me, hup, hdp, hmp,
      ⟨hOk, vs_ex, hl_ex, hm_ex⟩⟩, hmr⟩, hOk⟩
  obtain ⟨hm', ⟨hAll, hSwp⟩⟩ := hm_all
  refine ⟨F0, h, ext, vs,
    extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      preprocessArrs Pad hp h ⋆ R,
    hAll, hSwp, hm6, hb, hl, hsp, hcl, sep_cast hm' (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20 h1 h10 hm'' => ?_⟩
  refine hQ r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20 h1 h10 ?_
  have hm''_l : ((SearchPrepMem hp h' ext' vs' ⋆
      extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad hp h) ⋆ R) m' :=
    sep_cast hm'' (by ac_rfl)
  refine sep_mono (fun _ hx => sep_mono_r (fun _ hy =>
    extraArrFrame_ok
      (fun _ h1 h2 _ hc h1ok => ⟨h1ok.1.congr_compat hc, h1ok.2.congr_compat hc⟩)
      preprocessArrs Pad hp h h' hc' _ hy) hx) hm''_l

private theorem detSearch_search_le (ρ₁ : Placement) (Pad : Mem 64 → Prop) :
    (searchSpecWith
      (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        searchArrs Pad)).Le
      (detSearchSpec ρ₁) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  have hm_all : ((SearchMem hp h ext vs ⋆
      extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        searchArrs Pad hp h) ⋆ R) m ∧
      (AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h) := by
    rw [sep_iff] at hm
    obtain ⟨ml, mr, hul, hdl, hml, hmr⟩ := hm
    rw [sep_iff] at hml
    obtain ⟨mp, me, hup, hdp, hmp, ⟨hOk, vs_ex, hl_ex, hm_ex⟩⟩ := hml
    exact ⟨sep_iff.mpr ⟨ml, mr, hul, hdl, sep_iff.mpr ⟨mp, me, hup, hdp, hmp,
      ⟨hOk, vs_ex, hl_ex, hm_ex⟩⟩, hmr⟩, hOk⟩
  obtain ⟨hm', ⟨hAll, hSwp⟩⟩ := hm_all
  refine ⟨F0, h, ext, vs,
    extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      searchArrs Pad hp h ⋆ R,
    hAll, hSwp, hm6, hb, hl, hsp, hcl, sep_cast hm' (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h10 hm'' => ?_⟩
  refine hQ r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h10 ?_
  have hm''_l : ((SearchMem hp h' ext' vs' ⋆
      extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        searchArrs Pad hp h) ⋆ R) m' :=
    sep_cast hm'' (by ac_rfl)
  refine sep_mono (fun _ hx => sep_mono_r (fun _ hy =>
    extraArrFrame_ok
      (fun _ h1 h2 _ hc h1ok => ⟨h1ok.1.congr_compat hc, h1ok.2.congr_compat hc⟩)
      searchArrs Pad hp h h' hc' _ hy) hx) hm''_l

/-! ## 5. Explicit Wrapper WP Proofs (`detEnv ρ₁`) -/

private theorem kissat_init_state_impl_det_wp (ρ₁ : Placement) :
    ∀ a m Q X, detInitStateImplSpec ρ₁ a m Q X →
      Func.wp (detEnv ρ₁) Src.Internal.kissat_init_state_impl_body a m Q X := by
  rintro ⟨cnf_ptr, cend, hdr_addr, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcarve, hav_rd, hcend, hcfit, hfit, h1152, hm, hFail, hOk⟩
  have hHdr : (detEnv ρ₁).Has "kissat_parse_header" kissatParseHeaderSpec :=
    (Spec.Dimacs.has_kissat_parse_header fullEnv_sat_dimacs).override_old (by decide)
  have hFixed : (detEnv ρ₁).Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
    fullEnv_has_fixed_bytes.override_old (by decide)
  have hMaxV : (detEnv ρ₁).Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
    fullEnv_has_calc_max_vars.override_old (by decide)
  have hExt : (detEnv ρ₁).Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
    fullEnv_has_calc_extend_cap.override_old (by decide)
  have hScr : (detEnv ρ₁).Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
    fullEnv_has_calc_scratch_cap.override_old (by decide)
  have hArenas : (detEnv ρ₁).Has "kissat_init_arenas" kissatInitArenasSpec :=
    fullEnv_has_init_arenas.override_old (by decide)
  have hInitHdr : (detEnv ρ₁).Has "kissat_init_header" kissatInitHeaderSpec :=
    fullEnv_has_init_header.override_old (by decide)
  have hZt1 := detEnv_has_zero_tables_part1 ρ₁
  have hZt2 := detEnv_has_zero_tables_part2 ρ₁
  exact kissat_init_state_impl_wp_gen (detEnv ρ₁) hHdr hFixed hMaxV hExt hScr hcend hcfit hfit
    h1152 hm hFail
    fun hd_eq hmv_lt hnc_lt hparse hj hdrop hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hsz_max hdn_eq
        hdn_le hm2 =>
      init_state_post_arenas_det (detEnv ρ₁) ρ₁ hArenas hInitHdr hZt1 hZt2 hcarve hav_rd
        hd_eq hmv_lt hnc_lt hparse hj hdrop h1152 hfit hmax_ge hmax_lt hdc_lt hec_lt hsc_lt
        hsz_max hdn_eq hdn_le hm2 hOk

private theorem kissat_init_state_det_wp (ρ₁ : Placement) :
    ∀ a m Q X, detInitStateSpec ρ₁ a m Q X →
      Func.wp (detEnv ρ₁) Src.Internal.kissat_init_state_body a m Q X :=
  kissat_init_state_wp_gen (detEnv ρ₁) (detInitStateImplSpec ρ₁) (detEnv_has_init_state_impl ρ₁)

private theorem sep_ws_det_merge {A B1 B2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B2 ⋆ (B1 ⋆ R)) m) : (A ⋆ (B1 ⋆ B2) ⋆ R) m := sep_ac h

private theorem sep_ws_det_for_hdr {A H E C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ H ⋆ E ⋆ C ⋆ R) m) : (H ⋆ E ⋆ (A ⋆ C ⋆ R)) m := sep_ac h

private theorem sep_ws_det_from_hdr {H E A C R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ E ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ E ⋆ H ⋆ C ⋆ R) m := sep_ac h

private theorem sep_ws_det_mono4 {A B C P P' R : Mem 64 → Prop}
    (h : ∀ m, P m → P' m) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ (P ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (P' ⋆ R)) m := by
  have hm1 : (P ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_ac hm
  exact sep_ac (sep_mono h hm1)

private theorem sep_ws_det_ext_pull {A B C R : Mem 64 → Prop}
    {P : List (BitVec 64) → Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ P ext m) ⋆ R)) m) :
    ∃ ext : List (BitVec 64), ext.length = 288 ∧ (A ⋆ B ⋆ P ext ⋆ C ⋆ R) m := by
  have hm1 : ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ P ext m) ⋆
      (A ⋆ B ⋆ C ⋆ R)) m := sep_ac hm
  rw [sep_ex_l] at hm1
  obtain ⟨ext, hm2⟩ := hm1
  rw [sep_pure_l] at hm2
  exact ⟨ext, hm2.1, sep_ac hm2.2⟩

private theorem init_ws_det_tiers_full {Γ : Env} (hTiers : Γ.Has "kissat_tiers_init" tiersInitSpec)
    {work_base cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {avail j : Nat}
    {rest : List UInt8} {fuel : BitVec 64} {hd : FullHdr} {R : Mem 64 → Prop}
    {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hav3456 : 3456 ≤ avail)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    (hsOk : InitStateHdrOk hd (work_base + 2304#64) (avail - 2304) cnf_ptr cnfBytes
      j rest fuel)
    (hm' : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At (work_base + 2304#64)) ⋆
      initStateArrsMem hd (avail - 2304) a ⋆ (region work_base 2304 ⋆ R)) m')
    (hOk : ∀ (h : FullHdr) (ext : List (BitVec 64))
        (a : InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
          h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8) (m' : Mem 64),
      have hp := work_base + 2304#64
      3456 ≤ avail → ext.length = 288 →
      InitStateHdrOk h hp (avail - 2304) cnf_ptr cnfBytes j rest fuel →
      (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (h.At hp) ⋆
        initStateArrsMem h (avail - 2304) a ⋆ R) m' → Q (hp, ()) m') :
    wp Γ Q X
      (@Expr.call Val Cont [i64] "kissat_tiers_init" [i64] []
        ((Arg.var (work_base + 2304#64) : Arg Val i64), PUnit.unit)
        (fun _ => @Expr.ret Val Cont [i64]
          ((Arg.var (work_base + 2304#64) : Arg Val i64), PUnit.unit))
        .auto)
      m' := by
  let hp := work_base + 2304#64
  have hm_ext : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆
      initStateArrsMem hd (avail - 2304) a ⋆
      ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ array64 work_base ext m) ⋆ R)) m' :=
    sep_ws_det_mono4 (fun _ hr => region_to_array64 288 (by decide) hr) hm'
  obtain ⟨ext, hext_len, hm'_ext⟩ := sep_ws_det_ext_pull hm_ext
  have heq_base : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
  have hm'_wm : (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      initStateArrsMem hd (avail - 2304) a ⋆ R) m' := by
    rw [heq_base]; exact hm'_ext
  c0_hcall hTiers
  let rf := (bytes hp ((FullHdr.toBytes hd).take 560) ⋆
    bytes (hp + 568#64) ((FullHdr.toBytes hd).drop 568) ⋆
    (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R))
  have hwm : (wmMem false hp hd.switched ext ⋆ rf) m' := by
    have heq := congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp ext
      (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m'
    exact heq.mp (sep_ws_det_for_hdr hm'_wm)
  refine ⟨hd.switched, ext, rf, hext_len, hwm, ?_⟩
  intro m'' hm''
  have hm''_hdr : (bytes cnf_ptr cnfBytes ⋆ array64 work_base (m6InitExt hd.switched) ⋆
      Eq (hd.At hp) ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R) m'' := by
    have heq := congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp (m6InitExt hd.switched)
      (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m''
    have hm2 := heq.mpr hm''
    rw [heq_base] at hm2
    exact sep_ws_det_from_hdr hm2
  have hext'_len : (m6InitExt hd.switched).length = 288 := by
    rw [Proofs.Tiers.m6InitExt_len]; rfl
  c0_hfast_nogrp
  exact hOk hd (m6InitExt hd.switched) a j rest m'' hav3456 hext'_len hsOk hm''_hdr

private theorem kissat_init_workspace_det_wp (ρ₁ : Placement) :
    ∀ a m Q X, detInitWorkspaceSpec ρ₁ a m Q X →
      Func.wp (detEnv ρ₁) Src.Internal.kissat_init_workspace_body a m Q X := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcarve, hav_rd, hcend, hcfit, hwfit, hm, hFail, hOk⟩
  have hInit := detEnv_has_init_state ρ₁
  have hTiers : (detEnv ρ₁).Has "kissat_tiers_init" tiersInitSpec :=
    (Spec.Tiers.has_kissat_tiers_init fullEnv_sat_tiers).override_old (by decide)
  refine kissat_init_workspace_wp_gen (detEnv ρ₁) hwfit hm (fun hlt => hFail m hm (Or.inl hlt))
    fun hav3456 hhp_to hrem_to hreg hsp => ?_
  c0_hcall hInit
  have hcarve' : ρ₁.base 2 = (work_base + 2304#64) + 1152#64 := by
    rw [hcarve]; bv_omega
  have hav_rd' : (avail - 2304#64).toNat ≤ 1152 + ρ₁.size 2 := by
    have h2 : (avail - 2304#64).toNat = avail.toNat - 2304 := hrem_to
    omega
  refine ⟨cnfBytes, (region work_base 2304 ⋆ R), hcarve', hav_rd', hcend, hcfit,
    by rw [hhp_to, hrem_to]; omega, by rw [hrem_to]; omega, hsp, ?_, ?_⟩
  · intro m' hm' hNoHdr
    c0_hfast_nogrp
    · exact Bool.noConfusion hc
    · have hm_merged : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' := by
        rw [hreg]; exact sep_ws_det_merge hm'
      exact hFail m' hm_merged (Or.inr fun mv nc rest hp_ => by
        have hlt := hNoHdr mv nc rest hp_
        rw [hrem_to] at hlt
        exact hlt)
  · intro hd dynArr j rest m' hsOk hm'
    rw [hrem_to] at hsOk hm'
    c0_hfast_nogrp
    · exact init_ws_det_tiers_full hTiers hav3456 dynArr hsOk hm' hOk
    · exact Bool.noConfusion hc

private theorem bv64_ugt_sub_allOnes_false_det (a b : BitVec 64)
    (hfit : a.toNat + b.toNat < 2 ^ 64) : (~~~0#64 - a).ult b = false := by
  have hle : a ≤ ~~~0#64 := by
    rw [BitVec.le_def]; have := a.isLt; have : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hsub : (~~~0#64 - a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_sub_of_le hle]; have : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  change decide ((~~~0#64 - a) < b) = false
  rw [decide_eq_false_iff_not, BitVec.lt_def, hsub]
  omega

private theorem kissat_solve_bytes_seeded_det_wp (ρ₁ : Placement) :
    ∀ xs m Q X, detSolveBytesSeededSpec ρ₁ xs m Q X →
      Func.wp (detEnv ρ₁) Src.Search.kissat_solve_bytes_seeded_body xs m Q X := by
  intro xs m Q X hs
  rcases xs with ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, seed, ⟨⟩⟩
  obtain ⟨cnfBytes, wlen, R, hV, hInCnf, hwp_eq, hwlen_eq, hcarve, rfl, rfl, hfit_cnf, hfit_w,
    hm0, hk_raw⟩ := hs
  have hwlen : wlen ≤ 2 ^ 64 := by omega
  have hw_lt : wlen < 2 ^ 64 := by omega
  have hc_lt : cnfBytes.length < 2 ^ 64 := by omega
  have hpad_lt : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  have hpad0 : alignPad work_ptr = 0 := by
    have hal : 2 ^ kissatRelocCfg.alignLog2 1 ∣ (ρ₁.base 1).toNat := hV.aligned 1 (by decide)
    change 64 ∣ (ρ₁.base 1).toNat at hal
    unfold alignPad
    rw [hwp_eq]
    have hm8 : (ρ₁.base 1).toNat % 8 = 0 := by omega
    rw [hm8]
  have hk_done : ∀ r m',
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64) →
      (seed >>> 63#64 = 0#64 → r = 10#64 →
        (∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m' :=
    fun r m' hr h20 hunit h10 hm' => hk_raw r m' ⟨hr, h20, hunit⟩
      (fun hs hr10 => by
        have h := h10 hs hr10
        rw [hpad0] at h; simpa using h) hm'
  have hret0 : (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False) →
      Q (0#64, ()) m := fun hno =>
    hk_done 0#64 m (.inl rfl) (fun h => absurd h (by decide))
      (fun h => False.elim (hno h)) (fun _ h => absurd h (by decide)) hm0
  unfold Func.wp kissat_solve_bytes_seeded_body
  c0_hstraight
  refine wp_jnz_iff (fuel = 0#64) (by simp [Arg.val, beq_iff_eq]) ?_ ?_
  · intro hfl0; c0_hstraight
    exact hret0 (fun ⟨_, _, _, _, _, hf, _⟩ => by rw [hfl0] at hf; simp at hf)
  intro _; c0_hstraight
  refine wp_jnz_iff (cnf_ptr = 0#64) (by simp [Arg.val, beq_iff_eq]) ?_ ?_
  · intro hc0; c0_hstraight; exact hret0 (fun ⟨_, _, _, hc, _⟩ => hc hc0)
  intro _; c0_hstraight
  refine wp_jnz_iff (work_ptr = 0#64) (by simp [Arg.val, beq_iff_eq]) ?_ ?_
  · intro hw0; c0_hstraight; exact hret0 (fun ⟨_, _, _, _, hw, _⟩ => hw hw0)
  intro _; c0_hstraight
  refine wp_jnz_false ?_ ?_
  · exact bv64_ugt_sub_allOnes_false_det cnf_ptr (BitVec.ofNat 64 cnfBytes.length)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]; exact hfit_cnf)
  c0_hstraight
  refine wp_jnz_false ?_ ?_
  · exact bv64_ugt_sub_allOnes_false_det work_ptr (BitVec.ofNat 64 wlen)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; exact hfit_w)
  c0_hstraight
  refine wp_jnz_iff (wlen < alignPad work_ptr + 3456) ?_ ?_ ?_
  · dsimp only [Arg.val]; rw [align_pad_bv_eq work_ptr]
    change decide (BitVec.ofNat 64 wlen < BitVec.ofNat 64 (alignPad work_ptr) + 3456#64) = true ↔ _
    rw [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt,
      Nat.mod_eq_of_lt (by omega : alignPad work_ptr < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  · intro hlt; c0_hstraight
    exact hret0 (fun ⟨mv, _, _, _, _, _, ⟨hneed, _⟩, _⟩ => by
      have := fullFixedBytes_ge_1472 mv; have : Spec.fullM6ExtBytes = 2304 := rfl; omega)
  intro hge
  have hfit_w' : alignPad work_ptr ≤ wlen := by omega
  c0_hstraight
  rw [align_pad_bv_eq work_ptr]
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)
  have hwb_eq : work_base = ρ₁.base 1 := by
    dsimp only [work_base]; rw [hpad0, hwp_eq]; simp
  have hav_eq : avail.toNat = wlen - alignPad work_ptr := by
    have hle : BitVec.ofNat 64 (alignPad work_ptr) ≤ BitVec.ofNat 64 wlen := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    change (BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)).toNat = _
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwb_fit : work_base.toNat + avail.toNat < 2 ^ 64 := by
    have hwb : work_base.toNat = work_ptr.toNat + alignPad work_ptr := by
      change (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  have hm_split : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m := by
    have hsp := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (by omega)
    have heq : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := by omega
    rw [heq] at hsp; rw [hsp, ← hav_eq] at hm0; dsimp only [work_base]; framecalc using hm0
  let Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop :=
    fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h
  have hParseBody : ∀ Pad, (detEnv ρ₁).Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecIn (fun cp cbs => InRIn ρ₁ cp cbs.length)
        (extraArrFrame Ok preprocessArrs Pad)) :=
    fun Pad => (detEnv_has_parse_dimacs_body ρ₁).of_le (detParseDimacsBody_search_le ρ₁ Pad)
  have hPrep : ∀ Pad, (detEnv ρ₁).Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)) :=
    fun Pad => (detEnv_has_preprocess ρ₁).of_le (detPreprocess_search_le ρ₁ Pad)
  have hSearch : ∀ Pad, (detEnv ρ₁).Has "kissat_search"
      (searchSpecWith (extraArrFrame Ok searchArrs Pad)) :=
    fun Pad => (detEnv_has_search ρ₁).of_le (detSearch_search_le ρ₁ Pad)
  have hExtend := detEnv_has_extend ρ₁
  have hCheck := detEnv_has_check_model ρ₁
  c0_hcall (detEnv_has_init_workspace ρ₁)
  refine ⟨cnfBytes, region work_ptr (alignPad work_ptr) ⋆ R,
    by change ρ₁.base 2 = work_base + 3456#64; rw [hwb_eq, hcarve],
    by rw [hav_eq, hpad0, hwlen_eq]; omega,
    rfl, hfit_cnf, hwb_fit, hm_split, ?_, ?_⟩
  · intro m' hm' hfail
    c0_hstraight
    refine wp_jnz_true rfl ?_
    c0_hstraight
    have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' := by
      have hr1 : ((region work_ptr (alignPad work_ptr) ⋆ region work_base avail.toNat) ⋆
          (bytes cnf_ptr cnfBytes ⋆ R)) m' := by framecalc using hm'
      rw [hav_eq] at hr1; dsimp only [work_base] at hr1
      rw [region_merge_eq (by omega) hwlen] at hr1; framecalc using hr1
    refine hk_done 0#64 m' (.inl rfl) (fun h => absurd h (by decide))
      (by
        rintro ⟨mv, nc, i0, _, _, _, ⟨hfit, hnc⟩, _, hhdr, _⟩
        exfalso; rw [hav_eq] at hfail
        rcases hfail with hsmall | hshort
        · have := fullFixedBytes_ge_1472 mv; have : Spec.fullM6ExtBytes = 2304 := rfl; omega
        · have hs : fullInitAvailInsufficient (wlen - alignPad work_ptr - 2304) mv nc :=
            hshort mv nc (cnfBytes.drop i0) hhdr
          have : Spec.fullM6ExtBytes = 2304 := rfl
          exact Proofs.Search.not_fullInitAvailInsufficient_of_le (by omega) hnc hs)
      (fun _ h => absurd h (by decide)) hm_reg
  · intro h0 ext0 a j rest m' hav3456 hext0 hsOk hm'
    have hcarve_hdr : ρ₁.base 2 = (work_base + 2304#64) + 1152#64 := by
      rw [hwb_eq, hcarve]; bv_omega
    have hav_hdr : avail.toNat - 2304 ≤ 1152 + ρ₁.size 2 := by
      rw [hav_eq, hpad0, hwlen_eq]; omega
    rw [hav_eq] at hav3456 hsOk hm' hav_hdr
    have hAll0 : AllDataArrsInRData ρ₁ h0 :=
      AllDataArrsInRData_of_initStateHdrOk hcarve_hdr hav_hdr hsOk
    have hSwp0 : SwpSchedInRData ρ₁ h0 :=
      SwpSchedInRData_of_initStateHdrOk hcarve_hdr hav_hdr hsOk
    have hm_ws' : (bytes cnf_ptr cnfBytes ⋆
        array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) ext0 ⋆
        Eq (h0.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + 2304#64)) ⋆
        initStateArrsMem h0 ((wlen - alignPad work_ptr) - 2304) a ⋆
        (region work_ptr (alignPad work_ptr) ⋆ R)) m' :=
      hm'
    exact det_init_workspace_to_after_init_wp hParseBody hPrep hSearch hExtend hCheck
      hInCnf hAll0 hSwp0 hfit_cnf hfit_w hfit_w' hwlen hav3456 hext0 hsOk hm_ws' hk_done

private theorem kissat_solve_bytes_det_wp (ρ₁ : Placement) :
    ∀ xs m Q X, detSolveBytesSpec ρ₁ xs m Q X →
      Func.wp (detEnv ρ₁) Src.Search.kissat_solve_bytes_body xs m Q X := by
  intro xs m Q X hs
  rcases xs with ⟨p0, p1, p2, p3, p4, ⟨⟩⟩
  obtain ⟨cnfBytes, wlen, R, hV, hInCnf, hwp, hwlen, hcarve, hcl, hwl, hcf, hwf, hm, hk⟩ := hs
  unfold Func.wp kissat_solve_bytes_body
  c0_hcall (detEnv_has_solve_bytes_seeded ρ₁)
  refine ⟨cnfBytes, wlen, R, hV, hInCnf, hwp, hwlen, hcarve, hcl, hwl, hcf, hwf, hm, ?_⟩
  intro r m' hpost hsat hm'
  c0_hfast_nogrp
  exact hk r m' hpost (hsat rfl) hm'

/-! ## 6. Closed `454`-Function `ModuleOk (detEnv ρ₁) kissatModule` -/

public theorem fn_eq_of_name_eq :
    ∀ {fs : List Fn}, (fs.map Fn.name).Nodup →
      ∀ {f₁ f₂ : Fn}, f₁ ∈ fs → f₂ ∈ fs → f₁.name = f₂.name → f₁ = f₂
  | [], _, _, _, h1, _, _ => nomatch h1
  | f :: fs, hnd, f₁, f₂, h1, h2, hname => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hnd.1 ⟨f₂, h2', hname.symm⟩)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnd.1 ⟨f₁, h1', hname⟩)
      · exact fn_eq_of_name_eq hnd.2 h1' h2' hname

mutual
@[expose] public def exprCallsNone (bad : List Sym) {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprCallsNone bad (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k => exprCallsNone bad (k ())
  | .load _ _ k => exprCallsNone bad (k ())
  | .store _ _ k => exprCallsNone bad k
  | .call f (bs := bs) _ k _ => !(bad.any (· == f)) && exprCallsNone bad (k (Tup.units bs))
  | .callTable tbl (bs := bs) _ _ k =>
      tbl.targets.all (fun f => !(bad.any (· == f))) && exprCallsNone bad (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprCallsNone bad (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprCallsNone bad (body () ()) && exprCallsNone bad (k (Tup.units ts))
  | .jnz _ t e => exprCallsNone bad t && exprCallsNone bad e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group (sig := sig) bodies k =>
      blocksCallsNone bad (bodies (Tup.units sig)) && exprCallsNone bad (k (Tup.units sig))

@[expose] public def blocksCallsNone (bad : List Sym) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => exprCallsNone bad (b (Tup.units _)) && blocksCallsNone bad bs
end

mutual
private theorem callsOk_filter_of_exprCallsNone {bad : List Sym} {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed exits → exprCallsNone bad e = true →
    e.callsOk (allowed.filter fun se => !(bad.any (· == se.1))) exits
  | .let_ _ k, hc, hn => callsOk_filter_of_exprCallsNone (k (Tup.units _)) hc hn
  | .roAddr _ k, hc, hn | .fnAddr _ k, hc, hn => callsOk_filter_of_exprCallsNone (k ()) hc hn
  | .load _ _ k, hc, hn => callsOk_filter_of_exprCallsNone (k ()) hc hn
  | .store _ _ k, hc, hn => callsOk_filter_of_exprCallsNone k hc hn
  | .call f (as := as) (bs := bs) _ k _, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨List.mem_filter.mpr ⟨hc.1, hn.1⟩,
        callsOk_filter_of_exprCallsNone (k (Tup.units bs)) hc.2 hn.2⟩
  | .callTable tbl (bs := bs) _ _ k, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true, List.all_eq_true] at hn
      exact ⟨fun f hf => List.mem_filter.mpr ⟨hc.1 f hf, hn.1 f hf⟩,
        callsOk_filter_of_exprCallsNone (k (Tup.units bs)) hc.2 hn.2⟩
  | .callInd _ (bs := bs) _ k, hc, hn =>
      callsOk_filter_of_exprCallsNone (k (Tup.units bs)) hc hn
  | .stackalloc _ _ (ts := ts) body k, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨callsOk_filter_of_exprCallsNone (body () ()) hc.1 hn.1,
        callsOk_filter_of_exprCallsNone (k (Tup.units ts)) hc.2 hn.2⟩
  | .jnz _ t e, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨callsOk_filter_of_exprCallsNone t hc.1 hn.1,
        callsOk_filter_of_exprCallsNone e hc.2 hn.2⟩
  | .jump _ _, hc, _ | .ret _, hc, _ | .exit _ _, hc, _ | .hlt, hc, _ => hc
  | .group (sig := sig) bodies k, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨blocks_callsOk_filter_of_none (bodies (Tup.units sig)) hc.1 hn.1,
        callsOk_filter_of_exprCallsNone (k (Tup.units sig)) hc.2 hn.2⟩

private theorem blocks_callsOk_filter_of_none {bad : List Sym} {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed exits → blocksCallsNone bad bs = true →
    bs.callsOk (allowed.filter fun se => !(bad.any (· == se.1))) exits
  | _, .nil, _, _ => trivial
  | _, .cons b bs, hc, hn => by
      simp only [blocksCallsNone, Bool.and_eq_true] at hn
      exact ⟨callsOk_filter_of_exprCallsNone (b (Tup.units _)) hc.1 hn.1,
        blocks_callsOk_filter_of_none bs hc.2 hn.2⟩
end

private theorem nonWrapper_calls_none :
    (kissatModule.fns.all fun fn =>
      wrapper5Names.any (· == fn.name) ||
        exprCallsNone overridden12Names (fn.body (fun _ => Unit) (fun _ => Unit)
          (Tup.units fn.as))) = true := by
  t_kernel_rfl

private theorem leafOverridden7_sig_check :
    (kissatModule.fns.all fun fn =>
      (fn.name != "kissat_zero_tables_part1" || (fn.as == [i64] && fn.rs == [])) &&
      (fn.name != "kissat_zero_tables_part2" || (fn.as == [i64] && fn.rs == [])) &&
      (fn.name != "kissat_parse_dimacs_body" || (fn.as == [i64, i64] && fn.rs == [i64])) &&
      (fn.name != "kissat_preprocess" || (fn.as == [i64] && fn.rs == [i64])) &&
      (fn.name != "kissat_search" || (fn.as == [i64] && fn.rs == [i64])) &&
      (fn.name != "kissat_extend" || (fn.as == [i64] && fn.rs == [])) &&
      (fn.name != "kissat_check_model" ||
        (fn.as == [i64, i64, i64, i64, i64] && fn.rs == [i64]))) = true := by
  t_kernel_rfl

public theorem ofTable_extract {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    (hno : e.noExit = true) (hx : Spec.XFree e.spec)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.spec xs m Q X := by
  induction tbl with
  | nil => cases he
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [Env.ofTable] at h
    rcases List.mem_cons.mp he with rfl | he_tl
    · rcases h with ⟨_, hc⟩ | ⟨hne, _⟩
      · simp only [SpecEntry.cast, SpecEntry.eff, hno, ↓reduceIte] at hc
        exact hx _ _ _ _ _ hc
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · rcases h with ⟨⟨hn, _⟩, _⟩ | ⟨_, htl⟩
      · exact absurd ⟨e, he_tl, hn.symm⟩ hnd.1
      · exact ih he_tl hnd.2 htl

private theorem detEnv_to_fullEnv_of_sig {ρ₁ : Placement} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hf : f = "kissat_zero_tables_part1" ∨ f = "kissat_zero_tables_part2" ∨
      f = "kissat_parse_dimacs_body" ∨ f = "kissat_preprocess" ∨ f = "kissat_search" ∨
      f = "kissat_extend" ∨ f = "kissat_check_model")
    (hsig :
      (f = "kissat_zero_tables_part1" → as = [i64] ∧ bs = []) ∧
      (f = "kissat_zero_tables_part2" → as = [i64] ∧ bs = []) ∧
      (f = "kissat_parse_dimacs_body" → as = [i64, i64] ∧ bs = [i64]) ∧
      (f = "kissat_preprocess" → as = [i64] ∧ bs = [i64]) ∧
      (f = "kissat_search" → as = [i64] ∧ bs = [i64]) ∧
      (f = "kissat_extend" → as = [i64] ∧ bs = []) ∧
      (f = "kissat_check_model" → as = [i64, i64, i64, i64, i64] ∧ bs = [i64]))
    (hspec : detEnv ρ₁ f as bs xs m Q X) :
    fullEnv f as bs xs m Q X := by
  have hnew : Env.ofTable (detNewSpecs ρ₁) f as bs xs m Q X := by
    have hin : f ∈ overridden12Names := by
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Env.override_pos hin).mp hspec
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hsig.1 rfl with ⟨rfl, rfl⟩
    exact fullEnv_has_zt1 _ _ _ _ (detZeroTables1Spec_le ρ₁ _ _ _ _
      (ofTable_extract (e := ⟨"kissat_zero_tables_part1", [i64], [], detZeroTables1Spec ρ₁, true⟩)
        (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl (by unfold detZeroTables1Spec; xfree)
        hnew))
  · rcases hsig.2.1 rfl with ⟨rfl, rfl⟩
    exact fullEnv_has_zt2 _ _ _ _ (detZeroTables2Spec_le ρ₁ _ _ _ _
      (ofTable_extract (e := ⟨"kissat_zero_tables_part2", [i64], [], detZeroTables2Spec ρ₁, true⟩)
        (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl (by unfold detZeroTables2Spec; xfree)
        hnew))
  · rcases hsig.2.2.1 rfl with ⟨rfl, rfl⟩
    exact (Env.Sat.has fullEnv_sat_parse (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
        Spec.Parse.parseDimacsBodySpec, true⟩)
      (by simp [Spec.Parse.specs]) (by unfold Spec.Parse.parseDimacsBodySpec; xfree)) xs m Q X
      (detParseDimacsBodySpec_le ρ₁ xs m Q X
        (ofTable_extract (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
          detParseDimacsBodySpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl
          (by unfold detParseDimacsBodySpec; xfree) hnew))
  · rcases hsig.2.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Spec.Search.has_kissat_preprocess_dual fullEnv_sat.right _ _ _ _
      (detPreprocessSpec_le ρ₁ _ _ _ _
        (ofTable_extract (e := ⟨"kissat_preprocess", [i64], [i64], detPreprocessSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl (by unfold detPreprocessSpec; xfree)
          hnew))
  · rcases hsig.2.2.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Spec.Search.has_kissat_search_dual fullEnv_sat.right _ _ _ _
      (detSearchSpec_le ρ₁ _ _ _ _
        (ofTable_extract (e := ⟨"kissat_search", [i64], [i64], detSearchSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl (by unfold detSearchSpec; xfree)
          hnew))
  · rcases hsig.2.2.2.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Spec.Extend.has_kissat_extend fullEnv_sat_extend _ _ _ _
      (detExtendSpec_le ρ₁ _ _ _ _
        (ofTable_extract (e := ⟨"kissat_extend", [i64], [], detExtendSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl (by unfold detExtendSpec; xfree)
          hnew))
  · rcases hsig.2.2.2.2.2.2 rfl with ⟨rfl, rfl⟩
    exact Spec.Dimacs.has_kissat_check_model fullEnv_sat_dimacs _ _ _ _
      (detCheckModelSpec_le ρ₁ _ _ _ _
        (ofTable_extract (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64],
          detCheckModelSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl (by unfold detCheckModelSpec; xfree)
          hnew))

/-- Closed `454`-function `ModuleOk (detEnv ρ₁) Src.Full.kissatModule`. -/
public theorem kissatDetModuleOk (ρ₁ : Placement) :
    ModuleOk (detEnv ρ₁) kissatModule := by
  refine ⟨full_moduleOk.nodup, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf, hcalls, hwp_full⟩ := full_moduleOk.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X hspec => ?_⟩
  have hfn : fn ∈ kissatModule.fns := by rw [hsplit]; simp
  have hfnd : (kissatModule.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp full_moduleOk.nodup).1
  by_cases hwrap : fn.name ∈ wrapper5Names
  · have hnew : Env.ofTable (detNewSpecs ρ₁) fn.name fn.as fn.rs xs m Q X :=
      (Env.override_pos (by
        simp only [wrapper5Names, List.mem_cons, List.not_mem_nil, or_false] at hwrap
        rcases hwrap with h | h | h | h | h <;> rw [h] <;> decide)).mp hspec
    simp only [wrapper5Names, List.mem_cons, List.not_mem_nil, or_false] at hwrap
    rcases hwrap with hn | hn | hn | hn | hn
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnInitStateImpl_mem
        (hn.trans fnInitStateImpl_name.symm)
      exact kissat_init_state_impl_det_wp ρ₁ xs m Q X
        (ofTable_extract (e := ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
          detInitStateImplSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl
          (by unfold detInitStateImplSpec; xfree) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnInitState_mem
        (hn.trans fnInitState_name.symm)
      exact kissat_init_state_det_wp ρ₁ xs m Q X
        (ofTable_extract (e := ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
          detInitStateSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl
          (by unfold detInitStateSpec detInitStateImplSpec; xfree) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnInitWorkspace_mem
        (hn.trans fnInitWorkspace_name.symm)
      exact kissat_init_workspace_det_wp ρ₁ xs m Q X
        (ofTable_extract (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
          detInitWorkspaceSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl
          (by unfold detInitWorkspaceSpec; xfree) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnSolveBytesSeeded_mem
        (hn.trans fnSolveBytesSeeded_name.symm)
      exact kissat_solve_bytes_seeded_det_wp ρ₁ xs m Q X
        (ofTable_extract (e := ⟨"kissat_solve_bytes_seeded",
          [i64, i64, i64, i64, i64, i64], [i64], detSolveBytesSeededSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl
          (by unfold detSolveBytesSeededSpec; xfree) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnSolveBytes_mem
        (hn.trans fnSolveBytes_name.symm)
      exact kissat_solve_bytes_det_wp ρ₁ xs m Q X
        (ofTable_extract (e := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
          detSolveBytesSpec ρ₁, true⟩)
          (by simp [detNewSpecs]) (detNewSpecs_nodup ρ₁) rfl
          (by unfold detSolveBytesSpec; xfree) hnew)
  · have hfull_spec : fullEnv fn.name fn.as fn.rs xs m Q X := by
      by_cases hov : fn.name ∈ overridden12Names
      · have hsigs := List.all_eq_true.mp leafOverridden7_sig_check fn hfn
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hsigs
        have hl7 : fn.name = "kissat_zero_tables_part1" ∨ fn.name = "kissat_zero_tables_part2" ∨
            fn.name = "kissat_parse_dimacs_body" ∨ fn.name = "kissat_preprocess" ∨
            fn.name = "kissat_search" ∨ fn.name = "kissat_extend" ∨
            fn.name = "kissat_check_model" := by
          simp only [overridden12Names, List.mem_cons, List.not_mem_nil, or_false] at hov
          rcases hov with h | h | h | h | h | h | h | h | h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr (.inl h))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
          all_goals exact absurd (by simp [wrapper5Names, h]) hwrap
        exact detEnv_to_fullEnv_of_sig hl7
          ⟨fun h => Or.resolve_left hsigs.1.1.1.1.1.1 (fun hn => hn h),
           fun h => Or.resolve_left hsigs.1.1.1.1.1.2 (fun hn => hn h),
           fun h => Or.resolve_left hsigs.1.1.1.1.2 (fun hn => hn h),
           fun h => Or.resolve_left hsigs.1.1.1.2 (fun hn => hn h),
           fun h => Or.resolve_left hsigs.1.1.2 (fun hn => hn h),
           fun h => Or.resolve_left hsigs.1.2 (fun hn => hn h),
           fun h => Or.resolve_left hsigs.2 (fun hn => hn h)⟩
          hspec
      · exact (detEnv_eq_fullEnv_of_not_mem hov).mp hspec
    have hnone : exprCallsNone overridden12Names
        (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) = true := by
      have hall := List.all_eq_true.mp nonWrapper_calls_none fn hfn
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hall
      exact hall.resolve_left (fun ⟨w, hw, heq⟩ => hwrap (heq ▸ hw))
    have hcalls' := callsOk_filter_of_exprCallsNone (bad := overridden12Names)
      (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) hcalls hnone
    exact wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hcalls'
      (fun g as bs hg _ _ _ _ hfull => by
        have hout : g ∉ overridden12Names := fun hmem => by
          have := (List.mem_filter.mp hg).2
          simp only [Bool.not_eq_true'] at this
          exact Bool.false_ne_true (this.symm.trans (List.any_eq_true.mpr ⟨g, hmem, by simp⟩))
        exact (detEnv_eq_fullEnv_of_not_mem hout).mpr hfull)
      m (hwp_full xs m Q X hfull_spec)

public theorem fullEnv_has_parse_header :
    fullEnv.Has "kissat_parse_header" kissatParseHeaderSpec :=
  Spec.Dimacs.has_kissat_parse_header fullEnv_sat_dimacs

public theorem fullEnv_has_tiers_init :
    fullEnv.Has "kissat_tiers_init" tiersInitSpec :=
  Spec.Tiers.has_kissat_tiers_init fullEnv_sat_tiers

public theorem fnMem_tiers0 : Src.Tiers.fns[0] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem]

end LeanQbe.T.Examples.Kissat.DetReloc
