/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.DetReloc.Check01
public import LeanQbe.T.Examples.Kissat.DetReloc.Check02
public import LeanQbe.T.Examples.Kissat.DetReloc.Check03
public import LeanQbe.T.Examples.Kissat.DetReloc.Check04
public import LeanQbe.T.Examples.Kissat.DetReloc.Check05
public import LeanQbe.T.Examples.Kissat.DetReloc.Check06
public import LeanQbe.T.Examples.Kissat.DetReloc.Check07
public import LeanQbe.T.Examples.Kissat.DetReloc.Check08
public import LeanQbe.T.Examples.Kissat.DetReloc.Check09
public import LeanQbe.T.Examples.Kissat.DetReloc.Check10
public import LeanQbe.T.Examples.Kissat.DetReloc.Check11
public import LeanQbe.T.Examples.Kissat.DetReloc.Check12
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount0
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount1
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount2
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount3
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount4
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount5
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount6
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount7
import LeanQbe.T.Examples.Kissat.DetReloc.PhaseCount8
import LeanQbe.T.FlatLemmas

/-!
# Composed `453/454` Kissat Relocation Certificate (`Kissat.DetReloc.All`)

Composes all `12` sharded `t_kernel_rfl` certificates (`Check01..Check12`) via
`CalleeRelocChecked.of_fnSubsets` with ZERO re-checking:
- **`447` phase functions:** `kissat_calleeRelocChecked` + `kissat_fnRelocLockstep` +
  `kissat_calleeRelocChecked_extendRegions` (1-line Vibesat 5-region reuse).
- **`6` `.hdr`-only init/entry wrappers:** `init_arenas_relocCheckEntry`,
  `init_state_impl_relocCheckEntry`, `init_state_relocCheckEntry`,
  `init_workspace_relocCheckEntry`, `solve_bytes_seeded_relocCheckEntry`,
  `solve_bytes_relocCheckEntry` (re-exported from `Check02` and `Check12`).
- Only `kissat_init_ptrs` (`1/454`) performs the cross-region carve (handled in `InitCarve.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full

@[expose] public section

def kissatShardSubsets : List (List Fn) := [
  shard01Fns, shard02Fns, shard03Fns, shard04Fns,
  shard05Fns, shard06Fns, shard07Fns, shard08Fns,
  shard09Fns, shard10Fns, shard11Fns, shard12Fns
]

end

public section

theorem kissatRelocCfg_fieldRangesScalar : kissatRelocCfg.fieldRangesScalar = true := rfl

private theorem mem_shard06_or_07_08 {fn : Fn}
    (h : fn ∈ Dense.fns ++ Congruence.fns ++ Kitten.fns) :
    ∃ s ∈ kissatShardSubsets, fn ∈ s := by
  simp only [List.mem_append] at h
  rcases h with (hd | hc) | hk
  · exact ⟨shard06Fns, by simp [kissatShardSubsets], List.mem_append_left _ hd⟩
  · rcases mem_slicePart_2 hc with h7 | h8
    · exact ⟨shard07Fns, by simp [kissatShardSubsets], h7⟩
    · exact ⟨shard08Fns, by simp [kissatShardSubsets], h8⟩
  · exact ⟨shard06Fns, by simp [kissatShardSubsets], List.mem_append_right _ hk⟩

/-- Every phase function in `kissatModule.fns` belongs to one of the `12` verified shards. -/
theorem kissatShardSubsets_cover :
    ∀ fn ∈ kissatModule.fns, (kissatPhaseTbl.lookup fn.name).isSome = true →
      ∃ s ∈ kissatShardSubsets, fn ∈ s := by
  intro fn hmem hsome
  change fn ∈ kissatFns at hmem
  unfold kissatFns at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with
    (((((((((((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) |
      h6) | h7) | h8) | h9) | h10) |
      h11) | h12) | h13) | h14) | h15) |
      h16) | h17) | h18) | h19) | h20) | h21) |
      h22) | h23) | h24) | h25) | h26) | h27) |
      h28) | h29) | h30) |
      h31) |
      h32) | h33) | h34) |
      h35) | h36) |
      h37) | h38) | h39) | h40
  · exact ⟨shard01Fns, by simp [kissatShardSubsets], by simp [shard01Fns, h0]⟩
  · exact ⟨shard01Fns, by simp [kissatShardSubsets], by simp [shard01Fns, h1]⟩
  · exact ⟨shard01Fns, by simp [kissatShardSubsets], by simp [shard01Fns, h2]⟩
  · exact ⟨shard01Fns, by simp [kissatShardSubsets], by simp [shard01Fns, h3]⟩
  · exact ⟨shard01Fns, by simp [kissatShardSubsets], by simp [shard01Fns, h4]⟩
  · exact ⟨shard01Fns, by simp [kissatShardSubsets], by simp [shard01Fns, h5]⟩
  · exact ⟨shard02Fns, by simp [kissatShardSubsets], by simp [shard02Fns, h6]⟩
  · exact ⟨shard02Fns, by simp [kissatShardSubsets], by simp [shard02Fns, h7]⟩
  · exact ⟨shard02Fns, by simp [kissatShardSubsets], by simp [shard02Fns, h8]⟩
  · exact ⟨shard02Fns, by simp [kissatShardSubsets], by simp [shard02Fns, h9]⟩
  · exact ⟨shard02Fns, by simp [kissatShardSubsets],
      by simp [shard02Fns, internalPhaseFns, h10, hsome]⟩
  · exact ⟨shard03Fns, by simp [kissatShardSubsets], by simp [shard03Fns, h11]⟩
  · exact ⟨shard03Fns, by simp [kissatShardSubsets], by simp [shard03Fns, h12]⟩
  · exact ⟨shard03Fns, by simp [kissatShardSubsets], by simp [shard03Fns, h13]⟩
  · exact ⟨shard03Fns, by simp [kissatShardSubsets], by simp [shard03Fns, h14]⟩
  · exact ⟨shard03Fns, by simp [kissatShardSubsets], by simp [shard03Fns, h15]⟩
  · exact ⟨shard04Fns, by simp [kissatShardSubsets], by simp [shard04Fns, h16]⟩
  · exact ⟨shard04Fns, by simp [kissatShardSubsets], by simp [shard04Fns, h17]⟩
  · exact ⟨shard04Fns, by simp [kissatShardSubsets], by simp [shard04Fns, h18]⟩
  · exact ⟨shard04Fns, by simp [kissatShardSubsets], by simp [shard04Fns, h19]⟩
  · exact ⟨shard04Fns, by simp [kissatShardSubsets], by simp [shard04Fns, h20]⟩
  · exact ⟨shard04Fns, by simp [kissatShardSubsets], by simp [shard04Fns, h21]⟩
  · exact ⟨shard05Fns, by simp [kissatShardSubsets], by simp [shard05Fns, h22]⟩
  · exact ⟨shard05Fns, by simp [kissatShardSubsets], by simp [shard05Fns, h23]⟩
  · exact ⟨shard05Fns, by simp [kissatShardSubsets], by simp [shard05Fns, h24]⟩
  · exact ⟨shard05Fns, by simp [kissatShardSubsets], by simp [shard05Fns, h25]⟩
  · exact ⟨shard05Fns, by simp [kissatShardSubsets], by simp [shard05Fns, h26]⟩
  · exact ⟨shard05Fns, by simp [kissatShardSubsets], by simp [shard05Fns, h27]⟩
  · exact mem_shard06_or_07_08 (by simp [h28])
  · exact mem_shard06_or_07_08 (by simp [h29])
  · exact mem_shard06_or_07_08 (by simp [h30])
  · exact ⟨shard09Fns, by simp [kissatShardSubsets], h31⟩
  · exact ⟨shard10Fns, by simp [kissatShardSubsets], by simp [shard10Fns, h32]⟩
  · exact ⟨shard10Fns, by simp [kissatShardSubsets], by simp [shard10Fns, h33]⟩
  · exact ⟨shard10Fns, by simp [kissatShardSubsets], by simp [shard10Fns, h34]⟩
  · exact ⟨shard11Fns, by simp [kissatShardSubsets], by simp [shard11Fns, h35]⟩
  · exact ⟨shard11Fns, by simp [kissatShardSubsets], by simp [shard11Fns, h36]⟩
  · exact ⟨shard12Fns, by simp [kissatShardSubsets], by simp [shard12Fns, h37]⟩
  · exact ⟨shard12Fns, by simp [kissatShardSubsets], by simp [shard12Fns, h38]⟩
  · exact ⟨shard12Fns, by simp [kissatShardSubsets], by simp [shard12Fns, h39]⟩
  · exact ⟨shard12Fns, by simp [kissatShardSubsets],
      by simp [shard12Fns, searchPhaseFns, h40, hsome]⟩

private theorem kissatShardSubsets_checked :
    ∀ s ∈ kissatShardSubsets,
      ∃ hintsOf, fnsRelocChecked kissatRelocCfg kissatPhaseTbl hintsOf s = true := by
  intro s hs
  simp only [kissatShardSubsets, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨shard01Hints, shard01_relocChecked⟩
  · exact ⟨shard02Hints, shard02_relocChecked⟩
  · exact ⟨shard03Hints, shard03_relocChecked⟩
  · exact ⟨shard04Hints, shard04_relocChecked⟩
  · exact ⟨shard05Hints, shard05_relocChecked⟩
  · exact ⟨shard06Hints, shard06_relocChecked⟩
  · exact ⟨shard07Hints, shard07_relocChecked⟩
  · exact ⟨shard08Hints, shard08_relocChecked⟩
  · exact ⟨shard09Hints, shard09_relocChecked⟩
  · exact ⟨shard10Hints, shard10_relocChecked⟩
  · exact ⟨shard11Hints, shard11_relocChecked⟩
  · exact ⟨shard12Hints, shard12_relocChecked⟩

/-- Composed module-wide `CalleeRelocChecked` covering all `447` Kissat phase functions
(all `454` fns in `kissatModule` except the `6` `relocCheckEntry` wrappers and `kissat_init_ptrs`),
assembled from `12` sharded `t_kernel_rfl` certificates with ZERO re-checking. -/
theorem kissat_calleeRelocChecked :
    CalleeRelocChecked kissatRelocCfg kissatPhaseTbl.lookup kissatModule :=
  CalleeRelocChecked.of_fnSubsets kissatShardSubsets_cover kissatShardSubsets_checked

/-- 1-line region-extension lift for Vibesat's 5-region partition (`R_IN, R_HDR, R_DATA, R_WASM,
R_VMCTX`) — reuses all `447` Kissat phase certificates with ZERO extra `t_kernel_rfl` work! -/
theorem kissat_calleeRelocChecked_extendRegions (extra : List RegionSpec) :
    CalleeRelocChecked ⟨kissatRelocCfg.regions ++ extra⟩ kissatPhaseTbl.lookup kissatModule :=
  CalleeRelocChecked.extendRegions kissat_calleeRelocChecked

/-- Every one of the `447` phase functions in `kissatModule` satisfies strong same-fuel lockstep
relocation (`FnRelocLockstep`). -/
theorem kissat_fnRelocLockstep {fn : Fn} (hfn : fn ∈ kissatModule.fns) {sig : RelocSig}
    (hsig : kissatPhaseTbl.lookup fn.name = some sig) :
    FnRelocLockstep kissatRelocCfg kissatModule fn sig := by
  have hsome : (kissatPhaseTbl.lookup fn.name).isSome = true := by rw [hsig]; rfl
  obtain ⟨s, hs_mem, hfn_s⟩ := kissatShardSubsets_cover fn hfn hsome
  obtain ⟨hintsOf, hshard⟩ := kissatShardSubsets_checked s hs_mem
  have hall := List.all_eq_true.mp hshard fn hfn_s
  dsimp only [Fn.relocCheckTbl] at hall
  rw [hsig] at hall
  exact Fn.relocCheck_lockstep kissat_calleeRelocChecked hall

/-- Membership of the `6` `relocCheckEntry`-verified entry/init wrappers in `kissatModule.fns`. -/
theorem fnInitArenas_mem : fnInitArenas ∈ kissatModule.fns := by
  change fnInitArenas ∈ kissatFns
  unfold kissatFns; simp [findFnByName_mem (xs := Internal.fns) (name := "kissat_init_arenas") rfl]

theorem fnInitStateImpl_mem : fnInitStateImpl ∈ kissatModule.fns := by
  change fnInitStateImpl ∈ kissatFns
  unfold kissatFns
  simp [findFnByName_mem (xs := Internal.fns) (name := "kissat_init_state_impl") rfl]

theorem fnInitState_mem : fnInitState ∈ kissatModule.fns := by
  change fnInitState ∈ kissatFns
  unfold kissatFns; simp [findFnByName_mem (xs := Internal.fns) (name := "kissat_init_state") rfl]

theorem fnInitWorkspace_mem : fnInitWorkspace ∈ kissatModule.fns := by
  change fnInitWorkspace ∈ kissatFns
  unfold kissatFns
  simp [findFnByName_mem (xs := Internal.fns) (name := "kissat_init_workspace") rfl]

theorem fnSolveBytesSeeded_mem : fnSolveBytesSeeded ∈ kissatModule.fns := by
  change fnSolveBytesSeeded ∈ kissatFns
  unfold kissatFns
  simp [findFnByName_mem (xs := Search.fns) (name := "kissat_solve_bytes_seeded") rfl]

theorem fnSolveBytes_mem : fnSolveBytes ∈ kissatModule.fns := by
  change fnSolveBytes ∈ kissatFns
  unfold kissatFns
  simp [findFnByName_mem (xs := Search.fns) (name := "kissat_solve_bytes") rfl]

theorem fnInitArenas_name : fnInitArenas.name = "kissat_init_arenas" := rfl
theorem fnInitStateImpl_name : fnInitStateImpl.name = "kissat_init_state_impl" := rfl
theorem fnInitState_name : fnInitState.name = "kissat_init_state" := rfl
theorem fnInitWorkspace_name : fnInitWorkspace.name = "kissat_init_workspace" := rfl
theorem fnSolveBytesSeeded_name : fnSolveBytesSeeded.name = "kissat_solve_bytes_seeded" := rfl
theorem fnSolveBytes_name : fnSolveBytes.name = "kissat_solve_bytes" := rfl

theorem kissatShardSubsets_count :
    (kissatShardSubsets.map List.length).sum = 447 := by
  t_kernel_rfl

theorem kissatPhaseFns_count :
    (kissatModule.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 447 := by
  have hfns : kissatModule.fns =
      ((((((((pc0Fns ++ pc1Fns) ++ pc2Fns) ++ pc3Fns) ++ pc4Fns) ++ pc5Fns) ++ pc6Fns) ++
        pc7Fns) ++ pc8Fns) := by
    unfold kissatModule kissatFns
      pc0Fns pc1Fns pc2Fns pc3Fns pc4Fns pc5Fns pc6Fns pc7Fns pc8Fns
    simp only [List.append_assoc]
  rw [hfns]
  simp only [List.filter_append, List.length_append,
    pc0_count, pc1_count, pc2_count, pc3_count, pc4_count, pc5_count,
    pc6_count, pc7_count, pc8_count]

end

end LeanQbe.T.Examples.Kissat.DetReloc
