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
public import LeanQbe.T.Examples.Kissat.Spec.Internal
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

open Std.Internal.Sat Std.ExtHashMap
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
    (detEnv ρ₁).Sat (detNewSpecs ρ₁) :=
  Env.Sat.override_new (Env.Sat.ofTable_self (detNewSpecs_nodup ρ₁)) fun _ he =>
    detNewSpecs_names ρ₁ ▸ List.mem_map_of_mem he

private theorem detEnv_has_at (ρ₁ : Placement) (i : Nat) {e : SpecEntry}
    (hi : (detNewSpecs ρ₁)[i]? = some e) (hx : e.spec.XFree) :
    (detEnv ρ₁).Has e.name e.spec :=
  (detEnv_sat_new ρ₁).has (List.mem_of_getElem? hi) hx

private theorem det_xfree1 {a : Ty} {rs : List Ty} {S : Spec [a] rs}
    (h : ∀ (x : Val a) m Q X X', S (x, ()) m Q X → S (x, ()) m Q X') : S.XFree := by
  rintro ⟨x, ⟨⟩⟩ m Q X X' hs; exact h x m Q X X' hs

private theorem det_xfree2 {a b : Ty} {rs : List Ty} {S : Spec [a, b] rs}
    (h : ∀ (x : Val a) (y : Val b) m Q X X', S (x, y, ()) m Q X → S (x, y, ()) m Q X') :
    S.XFree := by
  rintro ⟨x, y, ⟨⟩⟩ m Q X X' hs; exact h x y m Q X X' hs

private theorem det_xfree5 {a b c d e : Ty} {rs : List Ty} {S : Spec [a, b, c, d, e] rs}
    (h : ∀ x1 x2 x3 x4 x5 m Q X X',
      S (x1, x2, x3, x4, x5, ()) m Q X → S (x1, x2, x3, x4, x5, ()) m Q X') : S.XFree := by
  rintro ⟨x1, x2, x3, x4, x5, ⟨⟩⟩ m Q X X' hs; exact h x1 x2 x3 x4 x5 m Q X X' hs

private theorem det_xfree6 {a b c d e f : Ty} {rs : List Ty} {S : Spec [a, b, c, d, e, f] rs}
    (h : ∀ x1 x2 x3 x4 x5 x6 m Q X X',
      S (x1, x2, x3, x4, x5, x6, ()) m Q X → S (x1, x2, x3, x4, x5, x6, ()) m Q X') :
    S.XFree := by
  rintro ⟨x1, x2, x3, x4, x5, x6, ⟨⟩⟩ m Q X X' hs; exact h x1 x2 x3 x4 x5 x6 m Q X X' hs

public theorem detEnv_has_zero_tables_part1 (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_zero_tables_part1" (detZeroTables1Spec ρ₁) :=
  detEnv_has_at ρ₁ 0 rfl (det_xfree1 fun _ _ _ _ _ h => h)

public theorem detEnv_has_zero_tables_part2 (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_zero_tables_part2" (detZeroTables2Spec ρ₁) :=
  detEnv_has_at ρ₁ 1 rfl (det_xfree1 fun _ _ _ _ _ h => h)

public theorem detEnv_has_parse_dimacs_body (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_parse_dimacs_body" (detParseDimacsBodySpec ρ₁) :=
  detEnv_has_at ρ₁ 2 rfl (det_xfree2 fun _ _ _ _ _ _ h => h)

public theorem detEnv_has_preprocess (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_preprocess" (detPreprocessSpec ρ₁) :=
  detEnv_has_at ρ₁ 3 rfl (det_xfree1 fun _ _ _ _ _ h => h)

public theorem detEnv_has_search (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_search" (detSearchSpec ρ₁) :=
  detEnv_has_at ρ₁ 4 rfl (det_xfree1 fun _ _ _ _ _ h => h)

public theorem detEnv_has_extend (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_extend" (detExtendSpec ρ₁) :=
  detEnv_has_at ρ₁ 5 rfl (det_xfree1 fun _ _ _ _ _ h => h)

public theorem detEnv_has_check_model (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_check_model" (detCheckModelSpec ρ₁) :=
  detEnv_has_at ρ₁ 6 rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h)

public theorem detEnv_has_init_state_impl (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_init_state_impl" (detInitStateImplSpec ρ₁) :=
  detEnv_has_at ρ₁ 7 rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h)

public theorem detEnv_has_init_state (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_init_state" (detInitStateSpec ρ₁) :=
  detEnv_has_at ρ₁ 8 rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h)

public theorem detEnv_has_init_workspace (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_init_workspace" (detInitWorkspaceSpec ρ₁) :=
  detEnv_has_at ρ₁ 9 rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h)

public theorem detEnv_has_solve_bytes_seeded (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_solve_bytes_seeded" (detSolveBytesSeededSpec ρ₁) :=
  detEnv_has_at ρ₁ 10 rfl (det_xfree6 fun _ _ _ _ _ _ _ _ _ _ h => h)

public theorem detEnv_has_solve_bytes (ρ₁ : Placement) :
    (detEnv ρ₁).Has "kissat_solve_bytes" (detSolveBytesSpec ρ₁) :=
  detEnv_has_at ρ₁ 11 rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h)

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
    (fun _ _ _ _ _ h => h)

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

/-! ## 4. Leaf-Phase `.Le` Bridges (`detEnv` ↔ `fullEnv` / `Framed`) -/

private theorem detParseDimacsBodySpec_le (ρ₁ : Placement) :
    (detParseDimacsBodySpec ρ₁).Le Spec.Parse.parseDimacsBodySpec := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨cp, cbs, i0, h, ext, vs, R, h'⟩
  exact ⟨cp, cbs, i0, h, ext, vs, R, h'.2.2⟩

private theorem detPreprocessSpec_le (ρ₁ : Placement) :
    (detPreprocessSpec ρ₁).Le Spec.Search.preprocessSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, h'⟩
  exact ⟨F0, h, ext, vs, R, h'.2.2⟩

private theorem detSearchSpec_le (ρ₁ : Placement) :
    (detSearchSpec ρ₁).Le Spec.Search.searchSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, h'⟩
  exact ⟨F0, h, ext, vs, R, h'.2.2⟩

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

private theorem detParseDimacsBody_search_le (ρ₁ : Placement) (Pad : Mem 64 → Prop) :
    (parseDimacsBodySpecIn (fun cp cbs => InRIn ρ₁ cp cbs.length)
      (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad)).Le
      (detParseDimacsBodySpec ρ₁) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨h, ext, vs, cnf_ptr, cnfBytes, i0, R, ha⟩
  have hsb := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlen := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases sep_iff.mp hm with ⟨m_l, m_r, hu_o, hd_o, hm_l, h_r⟩
  rcases sep_iff.mp hm_l with ⟨m_pm, m_ex, hu_i, hd_i, hm_pm, ⟨⟨hAll, hSwp⟩, vs_ex, hl_ex, hm_ex⟩⟩
  have hm_raw : (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆
      (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))) m := by
    have hm1 : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs) ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad)) m_l :=
      sep_iff.mpr ⟨m_pm, m_ex, hu_i, hd_i, hm_pm, hm_ex⟩
    have hm2 : (((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs) ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad)) ⋆ R) m :=
      sep_iff.mpr ⟨m_l, m_r, hu_o, hd_o, hm1, h_r⟩
    fperm hm2
  obtain ⟨F_cur, hw⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : Spec.Parse.parseArrs ⊆ Spec.Search.preprocessArrs := by decide
  have hpnd : Spec.Parse.parseArrs.Nodup := by decide
  have hm00 : ((Eq (h.At hp) ⋆ ArrSet h Spec.Search.preprocessArrs vs) ⋆
      (array64 (hp - 2304#64) ext ⋆ (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))))) m := by
    dsimp only [Spec.Search.SearchPrepMem] at hm_raw; fperm hm_raw
  have hm0 := Proofs.Full.arrSet_carve_mem hsub det_searchPrepArrs_nodup hpnd hp h vs hm00
  have hm_in : (bytes cnf_ptr cnfBytes ⋆ Spec.Parse.ParseM6Mem hp h ext vs ⋆
      (ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
        (swpSchedRegion h ⋆
          (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))))) m := by
    dsimp only [Spec.Parse.ParseM6Mem]; fperm hm0
  have hpb : Spec.Parse.ParseHdrBounds h :=
    { dense := hsb.dense, mv_lt := hsb.mv_lt, mv_le_max := hsb.bva_sum ▸ Nat.le_add_right _ _
      nc_lt := hsb.nc_lt, delayed_cap_lt := hsb.delayed_cap_lt, extend_cap_lt := hsb.extend_cap_lt
      extend_len_le := hw.extend_len_le, tmp_len_le := hsb.tmp_len_le }
  have hpsp : Spec.Parse.ParseSparseInv (shiftDownCnf CNF.empty) h vs := ⟨F_cur,
    { witness := hw.witness, watch_ok := hw.watch_ok
      cur_level_zero := ha.2.2.2.2.2.2.2.1
      marks_clear := hw.marks_clear, arena_nodup := hw.arena_nodup
      last_learned := hw.last_learned, first_red_ok := hw.first_red_ok
      extend_len_le := hw.extend_len_le, dense_zero := hw.dense_zero }⟩
  have hpre : Spec.Parse.ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs :=
    { m6 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, bounds := hpb, lens := arrLensOk_subset hsub hlen
      cend_eq := ha.2.1, cnf_fit := ha.2.2.1, i0_le := ha.2.2.2.1, header_ok := ha.2.2.2.2.1
      cur_vars_eq := ha.2.2.2.2.2.1, d_cur_eq := ha.2.2.2.2.2.2.1
      cur_level_zero := ha.2.2.2.2.2.2.2.1, trail_end_zero := ha.2.2.2.2.2.2.2.2.1
      propagated_zero := ha.2.2.2.2.2.2.2.2.2.1, arena_len_zero := ha.2.2.2.2.2.2.2.2.2.2.1
      oom_zero := ha.2.2.2.2.2.2.2.2.2.2.2.1, probing_zero := ha.2.2.2.2.2.2.2.2.2.2.2.2.1
      inconsistent_zero := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      values_zero := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      wvec_zero := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sparse := hpsp }
  refine ⟨cnf_ptr, cnfBytes, i0, h, ext, vs,
    ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
      (swpSchedRegion h ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))),
    ha.1, hAll, hpre, hm_in, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let vs'' := Proofs.Full.patchArr Spec.Parse.parseArrs vs' vs
  have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' Spec.Parse.parseArrs vs') ⋆
      (ArrSet h (Spec.Search.preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs ⋆
        (array64 (hp - 2304#64) ext' ⋆ (bytes cnf_ptr cnfBytes ⋆ swpSchedRegion h ⋆
          (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R)))))) m' := by
    dsimp only [Spec.Parse.ParseM6Mem] at hm'; fperm hm'
  have hm2 := Proofs.Full.arrSet_merge_mem hsub det_searchPrepArrs_nodup hpnd hp (h := h) (h' := h')
    hpst.cfg hm1
  rw [← swpSchedRegion_cfgEq hpst.cfg] at hm2
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ Spec.Search.SearchPrepMem hp h' ext' vs'' ⋆
      (ArrSet h (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))) m' := by
    dsimp only [Spec.Search.SearchPrepMem]; fperm hm2
  have hAll' : AllDataArrsInRData ρ₁ h' := hAll.congr_cfgEq hpst.cfg
  have hSwp' : SwpSchedInRData ρ₁ h' := hSwp.congr_cfgEq hpst.cfg
  rw [ArrSet.congr_hdr hpst.cfg] at hm_out
  have hl_ex' : ArrLensOk h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex :=
    arrLensOk_of_cfgEq hpst.cfg hl_ex
  have hmv : h'.max_vars = h.max_vars := congrArg Spec.FullHdrCfg.max_vars hpst.cfg
  have hsb' := det_searchHdrBounds_of_cfg hpst.cfg hsb hpst.bounds.dense hpst.bounds.tmp_len_le
    (by rw [hpst.min_clr_len, hmv]; exact hsb.min_clr_len_le)
  have hm'_l : (((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs'') ⋆
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad)) ⋆ R) m' :=
    fperm% hm_out
  have hm'_ex : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs'' ⋆
      extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad hp h') ⋆ R) m' :=
    sep_mono (fun _ hx => sep_mono_r (fun _ hy => ⟨⟨hAll', hSwp'⟩, vs_ex, hl_ex', hy⟩) hx) hm'_l
  refine hQ r h' ext' vs'' m' hpst.m6 hpst.cfg hsb'
    (Proofs.Full.arrLensOk_patch hpst.cfg hpst.lens hlen)
    hpst.ret_cases hpst.fuel hpst.oom_ok hpst.probing hpst.r20_unsat (fun hr1 => ?_)
    hpst.unit_trace (fperm% hm'_ex)
  obtain ⟨cnf, hc_ok, ⟨F_cur', hw'⟩, hcl0'⟩ := hpst.r1_inv hr1
  have e_ar : vs''.arena = vs'.arena := Proofs.Full.patchArr_mem (a := .arena) (by decide)
  have e_wv : vs''.watch_vec = vs'.watch_vec :=
    Proofs.Full.patchArr_mem (a := .watch_vec) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk :=
    Proofs.Full.patchArr_mem (a := .watch_stk) (by decide)
  have e_ll : vs''.last_learned = vs'.last_learned :=
    Proofs.Full.patchArr_mem (a := .last_learned) (by decide)
  have hcw'' := Proofs.Transitive.coreWitnessInv_congr_arrs hw'.witness
    (Proofs.Full.patchArr_mem (a := .values) (by decide))
    (Proofs.Full.patchArr_mem (a := .level) (by decide))
    (Proofs.Full.patchArr_mem (a := .reason) (by decide))
    (Proofs.Full.patchArr_mem (a := .trail) (by decide))
    (Proofs.Full.patchArr_mem (a := .trail_pos) (by decide))
    (Proofs.Full.patchArr_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws
  refine ⟨cnf, hc_ok, ⟨F_cur',
    { witness := hcw''
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw'.watch_ok rfl rfl rfl rfl e_ar e_wv e_ws
      frame_dec_ok := Spec.Search.searchFrameDecOk_of_zero hcl0' _
      marks_clear :=
        ⟨(show vs''.mark = vs'.mark from Proofs.Full.patchArr_mem (a := .mark) (by decide)).symm ▸
           hw'.marks_clear.1,
         (show vs''.lit_mark = vs'.lit_mark from
           Proofs.Full.patchArr_mem (a := .lit_mark) (by decide)).symm ▸ hw'.marks_clear.2⟩
      arena_nodup := e_ar.symm ▸ hw'.arena_nodup
      last_learned := e_ar.symm ▸ e_ll.symm ▸ hw'.last_learned
      first_red_ok := e_ar.symm ▸ hw'.first_red_ok
      extend_len_le := hw'.extend_len_le, dense_zero := hw'.dense_zero
      swp_sched_len_le := by
        rw [show vs''.glue_used = vs'.glue_used from
              Proofs.Full.patchArr_mem (a := .glue_used) (by decide),
            hpst.glue_used23_eq, hmv]
        exact hw.swp_sched_len_le }⟩, hcl0'⟩

private theorem extract_extraArrFrame_ok {ρ₁ : Placement} {as : List ArrayFieldTag}
    {Core Pad R : Mem 64 → Prop} {hp : BitVec 64} {h : FullHdr} {m : Mem 64}
    (hm : (Core ⋆ extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      as Pad hp h ⋆ R) m) :
    AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h := by
  rcases sep_iff.mp hm with ⟨_, _, _, _, hml, _⟩
  rcases sep_iff.mp hml with ⟨_, _, _, _, _, hOk, _⟩
  exact hOk

private theorem transport_extraArrFrame_ok {ρ₁ : Placement} {as : List ArrayFieldTag}
    {Core Pad R : Mem 64 → Prop} {hp : BitVec 64} {h h' : FullHdr} {m' : Mem 64}
    (hc : CompactCfgCompat h h')
    (hm : (Core ⋆ (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      as Pad hp h ⋆ R)) m') :
    (Core ⋆ extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      as Pad hp h' ⋆ R) m' := by
  have hm1 : ((Core ⋆ extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      as Pad hp h) ⋆ R) m' := fperm% hm
  exact sep_mono (fun _ hx => sep_mono_r (fun _ hy =>
    extraArrFrame_ok
      (fun _ _ _ _ hc' h1ok => ⟨h1ok.1.congr_compat hc', h1ok.2.congr_compat hc'⟩)
      as Pad hp h h' hc _ hy) hx) hm1

private theorem detPreprocess_search_le (ρ₁ : Placement) (Pad : Mem 64 → Prop) :
    (preprocessSpecWith
      (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        preprocessArrs Pad)).Le
      (detPreprocessSpec ρ₁) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ha⟩
  have hOk := extract_extraArrFrame_ok ha.2.2.2.2.2.1
  exact ⟨F0, h, ext, vs,
    extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      preprocessArrs Pad hp h ⋆ R,
    hOk.1, hOk.2, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, fperm% ha.2.2.2.2.2.1,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20 h1 h10 hm'' =>
      ha.2.2.2.2.2.2 r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20 h1 h10
        (transport_extraArrFrame_ok hc' hm'')⟩

private theorem detSearch_search_le (ρ₁ : Placement) (Pad : Mem 64 → Prop) :
    (searchSpecWith
      (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
        searchArrs Pad)).Le
      (detSearchSpec ρ₁) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ha⟩
  have hOk := extract_extraArrFrame_ok ha.2.2.2.2.2.1
  exact ⟨F0, h, ext, vs,
    extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
      searchArrs Pad hp h ⋆ R,
    hOk.1, hOk.2, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, fperm% ha.2.2.2.2.2.1,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h10 hm'' =>
      ha.2.2.2.2.2.2 r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h10
        (transport_extraArrFrame_ok hc' hm'')⟩

/-! ## 5. Explicit Wrapper WP Proofs (`detEnv ρ₁`) -/

private theorem kissat_init_state_impl_det_wp (ρ₁ : Placement) :
    ∀ a m Q X, detInitStateImplSpec ρ₁ a m Q X →
      Func.wp (detEnv ρ₁) Src.Internal.kissat_init_state_impl_body a m Q X := by
  rintro ⟨cnf_ptr, cend, hdr_addr, avail, fuel, ⟨⟩⟩ m Q X ⟨cnfBytes, R, ha⟩
  have hHdr : (detEnv ρ₁).Has "kissat_parse_header" kissatParseHeaderSpec :=
    (Env.Sat.has fullEnv_sat_dimacs (List.mem_of_getElem? (i := 5) rfl)
      (fun _ _ _ _ _ h => h)).override_old (by decide)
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
  exact kissat_init_state_impl_wp_gen (detEnv ρ₁) hHdr hFixed hMaxV hExt hScr
    ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1
    fun hd_eq hmv_lt hnc_lt hparse hj hdrop hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hsz_max hdn_eq
        hdn_le hm2 =>
      init_state_post_arenas_det (detEnv ρ₁) ρ₁ hArenas hInitHdr
        (detEnv_has_zero_tables_part1 ρ₁) (detEnv_has_zero_tables_part2 ρ₁)
        ha.1 ha.2.1 hd_eq hmv_lt hnc_lt hparse hj hdrop ha.2.2.2.2.2.1 ha.2.2.2.2.1
        hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hsz_max hdn_eq hdn_le hm2 ha.2.2.2.2.2.2.2.2

private theorem kissat_init_state_det_wp (ρ₁ : Placement) :
    ∀ a m Q X, detInitStateSpec ρ₁ a m Q X →
      Func.wp (detEnv ρ₁) Src.Internal.kissat_init_state_body a m Q X :=
  kissat_init_state_wp_gen (detEnv ρ₁) (detInitStateImplSpec ρ₁) (detEnv_has_init_state_impl ρ₁)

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
  have hm1 : ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ array64 work_base ext m) ⋆
      (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hp) ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m' :=
    sep_mono (fun _ hr => region_to_array64 288 (by decide) hr) (by fperm hm')
  obtain ⟨ext, hm2⟩ := sep_ex_l.mp hm1
  obtain ⟨hext_len, hm3⟩ := sep_pure_l.mp hm2
  have heq_base : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
  have hm'_wm : (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m' := by
    rw [heq_base]; fperm hm3
  c0_hcall hTiers
  let rf := (bytes hp ((FullHdr.toBytes hd).take 560) ⋆
    bytes (hp + 568#64) ((FullHdr.toBytes hd).drop 568) ⋆
    (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R))
  have hwm : (wmMem false hp hd.switched ext ⋆ rf) m' :=
    (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp ext _) m').mp hm'_wm
  refine ⟨hd.switched, ext, rf, hext_len, hwm, ?_⟩
  intro m'' hm''
  have hm''_hdr : (bytes cnf_ptr cnfBytes ⋆ array64 work_base (m6InitExt hd.switched) ⋆
      Eq (hd.At hp) ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R) m'' := by
    have hm2 := (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hp (m6InitExt hd.switched)
      (bytes cnf_ptr cnfBytes ⋆ initStateArrsMem hd (avail - 2304) a ⋆ R)) m'').mpr hm''
    rw [heq_base] at hm2
    fperm hm2
  have hext'_len : (m6InitExt hd.switched).length = 288 := by
    rw [Proofs.Tiers.m6InitExt_len]; rfl
  fsteps_straight
  exact hOk hd (m6InitExt hd.switched) a j rest m'' hav3456 hext'_len hsOk hm''_hdr

private theorem kissat_init_workspace_det_wp (ρ₁ : Placement) :
    ∀ a m Q X, detInitWorkspaceSpec ρ₁ a m Q X →
      Func.wp (detEnv ρ₁) Src.Internal.kissat_init_workspace_body a m Q X := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X ⟨cnfBytes, R, ha⟩
  have hInit := detEnv_has_init_state ρ₁
  have hTiers : (detEnv ρ₁).Has "kissat_tiers_init" tiersInitSpec :=
    (Spec.Tiers.has_kissat_tiers_init fullEnv_sat_tiers).override_old (by decide)
  refine kissat_init_workspace_wp_gen (detEnv ρ₁) ha.2.2.2.2.1 ha.2.2.2.2.2.1
    (fun hlt => ha.2.2.2.2.2.2.1 m ha.2.2.2.2.2.1 (Or.inl hlt))
    fun hav3456 hhp_to hrem_to hreg hsp => ?_
  c0_hcall hInit
  have hcarve' : ρ₁.base 2 = (work_base + 2304#64) + 1152#64 := by
    rw [ha.1, BitVec.add_assoc]; rfl
  have hav_rd' : (avail - 2304#64).toNat ≤ 1152 + ρ₁.size 2 := by
    change (avail - 2304).toNat ≤ 1152 + ρ₁.size 2
    rw [hrem_to]
    exact Nat.sub_le_of_le_add (Nat.le_trans ha.2.1
      (by rw [Nat.add_right_comm]; exact Nat.le_refl _))
  refine ⟨cnfBytes, (region work_base 2304 ⋆ R), hcarve', hav_rd', ha.2.2.1, ha.2.2.2.1,
    by
      rw [hhp_to, hrem_to, Nat.add_assoc,
        Nat.add_sub_cancel' (Nat.le_trans (by decide : 2304 ≤ 3456) hav3456)]
      exact ha.2.2.2.2.1,
    by rw [hrem_to]; exact Nat.le_sub_of_add_le hav3456, hsp, ?_, ?_⟩
  · intro m' hm' hNoHdr
    fguard; fsteps_straight
    have hm_merged : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' := by
      rw [hreg]; fperm hm'
    exact ha.2.2.2.2.2.2.1 m' hm_merged (Or.inr fun mv nc rest hp_ => by
      have hlt := hNoHdr mv nc rest hp_
      rw [hrem_to] at hlt
      exact hlt)
  · intro hd dynArr j rest m' hsOk hm'
    rw [hrem_to] at hsOk hm'
    fguard; fsteps_straight
    exact init_ws_det_tiers_full hTiers hav3456 dynArr hsOk hm' ha.2.2.2.2.2.2.2

private theorem kissat_solve_bytes_seeded_det_wp (ρ₁ : Placement) :
    ∀ xs m Q X, detSolveBytesSeededSpec ρ₁ xs m Q X →
      Func.wp (detEnv ρ₁) Src.Search.kissat_solve_bytes_seeded_body xs m Q X := by
  rintro ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, seed, ⟨⟩⟩ m Q X ⟨cnfBytes, wlen, R, ha⟩
  have hV := ha.1; have hInCnf := ha.2.1; have hwp_eq := ha.2.2.1
  have hwlen_eq := ha.2.2.2.1; have hcarve := ha.2.2.2.2.1
  have hcl_eq := ha.2.2.2.2.2.1; have hwl_eq := ha.2.2.2.2.2.2.1
  have hfit_cnf := ha.2.2.2.2.2.2.2.1; have hfit_w := ha.2.2.2.2.2.2.2.2.1
  have hm0 := ha.2.2.2.2.2.2.2.2.2.1; have hk_raw := ha.2.2.2.2.2.2.2.2.2.2
  subst hcl_eq; subst hwl_eq
  have hw_lt : wlen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_w
  have hwlen : wlen ≤ 2 ^ 64 := Nat.le_of_lt hw_lt
  have hc_lt : cnfBytes.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_cnf
  have hpad0 : alignPad work_ptr = 0 := by
    have hal : 64 ∣ (ρ₁.base 1).toNat := hV.aligned 1 (by decide)
    obtain ⟨k, hk⟩ := hal
    have hm8 : (ρ₁.base 1).toNat % 8 = 0 := by
      rw [hk, show 64 * k = 8 * (8 * k) by rw [← Nat.mul_assoc]]
      exact Nat.mul_mod_right 8 (8 * k)
    dsimp only [alignPad]; rw [hwp_eq, hm8]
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
        rw [hpad0, Nat.zero_add] at h; exact h) hm'
  have hret0 : (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False) →
      Q (0#64, ()) m := fun hno =>
    hk_done 0#64 m (.inl rfl) (fun h => absurd h (by decide))
      (fun h => False.elim (hno h)) (fun _ h => absurd h (by decide)) hm0
  dsimp only [Func.wp, kissat_solve_bytes_seeded_body]
  fguard_split hfl0 =>
    exact hret0 (by
      rintro ⟨_, _, _, _, _, hf, _⟩
      exact Nat.not_lt_zero _ ((congrArg BitVec.toNat hfl0) ▸ hf))
  fguard_split hc0 => exact hret0 (by rintro ⟨_, _, _, hc, _⟩; exact hc hc0)
  fguard_split hw0 => exact hret0 (by rintro ⟨_, _, _, _, hw, _⟩; exact hw hw0)
  fsteps_straight
  refine wp_jnz_false ?_ ?_
  · exact Proofs.Search.bv64_ugt_sub_allOnes_false cnf_ptr (BitVec.ofNat 64 cnfBytes.length)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]; exact hfit_cnf)
  fsteps_straight
  refine wp_jnz_false ?_ ?_
  · exact Proofs.Search.bv64_ugt_sub_allOnes_false work_ptr (BitVec.ofNat 64 wlen)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; exact hfit_w)
  have hpad_bv : (8#64 - (work_ptr &&& 7#64) &&& 7#64) = 0#64 :=
    (align_pad_bv_eq work_ptr).trans (by rw [hpad0])
  fguard_split hlt, _ =>
    exfalso
    rw [hpad_bv, BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt, hwlen_eq,
      show (3456#64 : BitVec 64).toNat = 3456 from rfl] at hlt
    exact Nat.not_lt.mpr (Nat.le_add_right 3456 _) hlt
  have hfit_w' : alignPad work_ptr ≤ wlen := hpad0.symm ▸ Nat.zero_le wlen
  fsteps_straight
  rw [align_pad_bv_eq work_ptr]
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)
  have hwb_eq : work_base = ρ₁.base 1 := by
    dsimp only [work_base]; rw [hpad0, hwp_eq]; exact BitVec.add_zero _
  have hav_eq : avail.toNat = wlen - alignPad work_ptr := by
    dsimp only [avail]; rw [hpad0, Nat.sub_zero]
    change (BitVec.ofNat 64 wlen - 0#64).toNat = wlen
    rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have hwb_fit : work_base.toNat + avail.toNat < 2 ^ 64 := by
    rw [hwb_eq, ← hwp_eq, hav_eq, hpad0, Nat.sub_zero]; exact hfit_w
  have hm_split : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m := by
    have hsp := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (by rw [Nat.add_sub_cancel' hfit_w']; exact hwlen)
    rw [Nat.add_sub_cancel' hfit_w'] at hsp
    rw [hsp, ← hav_eq] at hm0; dsimp only [work_base]; fperm hm0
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
    by rw [hav_eq, hpad0, Nat.sub_zero, hwlen_eq]; exact Nat.le_refl _,
    rfl, hfit_cnf, hwb_fit, hm_split, ?_, ?_⟩
  · intro m' hm' hfail
    fguard; fsteps_straight
    have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' := by
      have hr1 : ((region work_ptr (alignPad work_ptr) ⋆ region work_base avail.toNat) ⋆
          (bytes cnf_ptr cnfBytes ⋆ R)) m' := by fperm hm'
      rw [hav_eq] at hr1; dsimp only [work_base] at hr1
      rw [region_merge_eq (Nat.add_sub_cancel' hfit_w') hwlen] at hr1; fperm hr1
    refine hk_done 0#64 m' (.inl rfl) (fun h => absurd h (by decide))
      (by
        rintro ⟨mv, nc, i0, _, _, _, ⟨hfit, hnc⟩, _, hhdr, _⟩
        exfalso; rw [hav_eq] at hfail
        rcases hfail with hsmall | hshort
        · rw [hpad0, Nat.sub_zero, hwlen_eq] at hsmall
          exact Nat.not_lt.mpr (Nat.le_add_right 3456 _) hsmall
        · have hs : fullInitAvailInsufficient (wlen - alignPad work_ptr - 2304) mv nc :=
            hshort mv nc (cnfBytes.drop i0) hhdr
          have hge : Spec.fullFixedBytes mv + nc * 40 + 136 ≤ wlen - alignPad work_ptr - 2304 := by
            rw [hpad0, Nat.sub_zero]
            refine Nat.le_sub_of_add_le ?_
            rw [Nat.add_comm _ 2304, ← Nat.add_assoc, ← Nat.add_assoc]
            exact Nat.le_trans (Nat.le_add_right _ 8) hfit
          exact Proofs.Search.not_fullInitAvailInsufficient_of_le hge hnc hs)
      (fun _ h => absurd h (by decide)) hm_reg
  · intro h0 ext0 a j rest m' hav3456 hext0 hsOk hm'
    have hcarve_hdr : ρ₁.base 2 = (work_base + 2304#64) + 1152#64 := by
      rw [hwb_eq, hcarve, BitVec.add_assoc]; rfl
    have hav_hdr : avail.toNat - 2304 ≤ 1152 + ρ₁.size 2 := by
      rw [hav_eq, hpad0, Nat.sub_zero, hwlen_eq,
        show 3456 + ρ₁.size 2 = 2304 + (1152 + ρ₁.size 2) by rw [← Nat.add_assoc],
        Nat.add_sub_cancel_left]
      exact Nat.le_refl _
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
  rintro ⟨p0, p1, p2, p3, p4, ⟨⟩⟩ m Q X ⟨cnfBytes, wlen, R, ha⟩
  dsimp only [Func.wp, kissat_solve_bytes_body]
  c0_hcall (detEnv_has_solve_bytes_seeded ρ₁)
  refine ⟨cnfBytes, wlen, R, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1,
    ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro r m' hpost hsat hm'
  fsteps_straight
  exact ha.2.2.2.2.2.2.2.2.2.2 r m' hpost (hsat rfl) hm'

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
  | .call _ (bs := bs) _ k _, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨List.mem_filter.mpr ⟨hc.1, h1⟩, callsOk_filter_of_exprCallsNone (k (Tup.units bs)) hc.2 h2⟩
  | .callTable _ (bs := bs) _ _ k, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨fun f hf => List.mem_filter.mpr ⟨hc.1 f hf, List.all_eq_true.mp h1 f hf⟩,
       callsOk_filter_of_exprCallsNone (k (Tup.units bs)) hc.2 h2⟩
  | .callInd _ (bs := bs) _ k, hc, hn =>
      callsOk_filter_of_exprCallsNone (k (Tup.units bs)) hc hn
  | .stackalloc _ _ (ts := ts) body k, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨callsOk_filter_of_exprCallsNone (body () ()) hc.1 h1,
       callsOk_filter_of_exprCallsNone (k (Tup.units ts)) hc.2 h2⟩
  | .jnz _ t e, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨callsOk_filter_of_exprCallsNone t hc.1 h1, callsOk_filter_of_exprCallsNone e hc.2 h2⟩
  | .jump _ _, hc, _ | .ret _, hc, _ | .exit _ _, hc, _ | .hlt, hc, _ => hc
  | .group (sig := sig) bodies k, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨blocks_callsOk_filter_of_none (bodies (Tup.units sig)) hc.1 h1,
       callsOk_filter_of_exprCallsNone (k (Tup.units sig)) hc.2 h2⟩

private theorem blocks_callsOk_filter_of_none {bad : List Sym} {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed exits → blocksCallsNone bad bs = true →
    bs.callsOk (allowed.filter fun se => !(bad.any (· == se.1))) exits
  | _, .nil, _, _ => trivial
  | _, .cons b bs, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨callsOk_filter_of_exprCallsNone (b (Tup.units _)) hc.1 h1,
       blocks_callsOk_filter_of_none bs hc.2 h2⟩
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

private theorem detNewSpecs_extract (ρ₁ : Placement) (i : Nat) {e : SpecEntry}
    (hi : (detNewSpecs ρ₁)[i]? = some e) (hno : e.noExit = true) (hx : e.spec.XFree)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable (detNewSpecs ρ₁) e.name e.as e.rs xs m Q X) : e.spec xs m Q X :=
  ofTable_extract (List.mem_of_getElem? hi) (detNewSpecs_nodup ρ₁) hno hx h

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
      (detNewSpecs_extract ρ₁ 0 rfl rfl (det_xfree1 fun _ _ _ _ _ h => h) hnew))
  · rcases hsig.2.1 rfl with ⟨rfl, rfl⟩
    exact fullEnv_has_zt2 _ _ _ _ (detZeroTables2Spec_le ρ₁ _ _ _ _
      (detNewSpecs_extract ρ₁ 1 rfl rfl (det_xfree1 fun _ _ _ _ _ h => h) hnew))
  · rcases hsig.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Env.Sat.has fullEnv_sat_parse (List.mem_of_getElem? (i := 4) rfl)
      (det_xfree2 fun _ _ _ _ _ _ h => h) xs m Q X
      (detParseDimacsBodySpec_le ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 2 rfl rfl (det_xfree2 fun _ _ _ _ _ _ h => h) hnew))
  · rcases hsig.2.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Env.Sat.has fullEnv_sat.right (List.mem_of_getElem? (i := 0) rfl)
      (fun _ _ _ _ _ h => h) xs m Q X
      (detPreprocessSpec_le ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 3 rfl rfl (det_xfree1 fun _ _ _ _ _ h => h) hnew))
  · rcases hsig.2.2.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Env.Sat.has fullEnv_sat.right (List.mem_of_getElem? (i := 2) rfl)
      (fun _ _ _ _ _ h => h) xs m Q X
      (detSearchSpec_le ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 4 rfl rfl (det_xfree1 fun _ _ _ _ _ h => h) hnew))
  · rcases hsig.2.2.2.2.2.1 rfl with ⟨rfl, rfl⟩
    exact Env.Sat.has fullEnv_sat_extend (List.mem_of_getElem? (i := 4) rfl)
      (fun _ _ _ _ _ h => h) xs m Q X
      (detExtendSpec_le ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 5 rfl rfl (det_xfree1 fun _ _ _ _ _ h => h) hnew))
  · rcases hsig.2.2.2.2.2.2 rfl with ⟨rfl, rfl⟩
    exact Env.Sat.has fullEnv_sat_dimacs (List.mem_of_getElem? (i := 7) rfl)
      (fun _ _ _ _ _ h => h) xs m Q X
      (detCheckModelSpec_le ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 6 rfl rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h) hnew))

/-- Closed `454`-function `ModuleOk (detEnv ρ₁) Src.Full.kissatModule`. -/
public theorem kissatDetModuleOk (ρ₁ : Placement) :
    ModuleOk (detEnv ρ₁) kissatModule := by
  refine ⟨full_moduleOk.nodup, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf, hcalls, hwp_full⟩ := full_moduleOk.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X hspec => ?_⟩
  have hfn : fn ∈ kissatModule.fns := hsplit.symm ▸ List.mem_append_right _ List.mem_cons_self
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
        (detNewSpecs_extract ρ₁ 7 rfl rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnInitState_mem
        (hn.trans fnInitState_name.symm)
      exact kissat_init_state_det_wp ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 8 rfl rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnInitWorkspace_mem
        (hn.trans fnInitWorkspace_name.symm)
      exact kissat_init_workspace_det_wp ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 9 rfl rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnSolveBytesSeeded_mem
        (hn.trans fnSolveBytesSeeded_name.symm)
      exact kissat_solve_bytes_seeded_det_wp ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 10 rfl rfl (det_xfree6 fun _ _ _ _ _ _ _ _ _ _ h => h) hnew)
    · obtain rfl := fn_eq_of_name_eq hfnd hfn fnSolveBytes_mem
        (hn.trans fnSolveBytes_name.symm)
      exact kissat_solve_bytes_det_wp ρ₁ xs m Q X
        (detNewSpecs_extract ρ₁ 11 rfl rfl (det_xfree5 fun _ _ _ _ _ _ _ _ _ h => h) hnew)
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
          all_goals exact absurd (h.symm ▸ (by decide : _ ∈ wrapper5Names)) hwrap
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
          exact Bool.false_ne_true
            (this.symm.trans (List.any_eq_true.mpr ⟨g, hmem, beq_self_eq_true g⟩))
        exact (detEnv_eq_fullEnv_of_not_mem hout).mpr hfull)
      m (hwp_full xs m Q X hfull_spec)

public theorem fullEnv_has_parse_header :
    fullEnv.Has "kissat_parse_header" kissatParseHeaderSpec :=
  Env.Sat.has fullEnv_sat_dimacs (List.mem_of_getElem? (i := 5) rfl) (fun _ _ _ _ _ h => h)

public theorem fullEnv_has_tiers_init :
    fullEnv.Has "kissat_tiers_init" tiersInitSpec :=
  Spec.Tiers.has_kissat_tiers_init fullEnv_sat_tiers

public theorem fnMem_tiers0 : Src.Tiers.fns[0] ∈ kissatModule.fns := by
  rw [Proofs.Full.kissatFns_split]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.getElem_mem _))))))

end LeanQbe.T.Examples.Kissat.DetReloc
