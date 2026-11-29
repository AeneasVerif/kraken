/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Header
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Table for `Kissat.Src.Internal` (`Proof.Internal.Spec`)

Defines canonical `XFree` (`XPost`-polymorphic, UNSAT soundness scope) specifications for all `15`
functions in `Src.Internal.fns`, reuses upstream `Proof.Spec` / `Proof.Spec.Header` contracts
where aligned with `Step-7`/`Step-13`/`M5`/`M6`, defines `fullCalcExtCapM5Spec`,
`fullCalcScrCapM5Spec`, `fullSetInactiveSpec`, and `fullInitFreshVarSpec`, and ties `deps` to
`Dimacs.Spec.specs ++ Float64.Spec.specs ++ Heap.Spec.specs ++ Tiers.Spec.specs`
(`0` legacy imports, `0` `@[expose]` on theorems/lemmas, `<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Internal.Spec

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src
open Kraken.Bedrock2.Test

/-- Canonical specification for `kissat_zero_tables_part1`. -/
abbrev fullZeroTables1Spec : Spec [i64] [] :=
  Proof.Spec.fullZeroTables1Spec

/-- Canonical specification for `kissat_zero_tables_part2`. -/
abbrev fullZeroTables2Spec : Spec [i64] [] :=
  Proof.Spec.fullZeroTables2Spec

/-- Canonical specification for `kissat_fixed_bytes`. -/
abbrev fullFixedBytesSpec : Spec [i64] [i64] :=
  Proof.Spec.fullFixedBytesSpec

/-- Canonical specification for `kissat_init_ptrs`. -/
abbrev fullInitPtrsSpec : Spec [i64, i64, i64] [] :=
  Proof.Spec.fullInitPtrsSpec

/-- Canonical specification for `kissat_init_header`. -/
abbrev fullInitHdrSpec : Spec [i64, i64, i64, i64] [] :=
  Proof.Spec.fullInitHdrSpec

/-- Canonical specification for `kissat_calc_max_vars`. -/
abbrev fullCalcMaxVSpec : Spec [i64, i64, i64, i64] [i64] :=
  Proof.Spec.fullCalcMaxVSpec

/-- Canonical `M5` extend-stack capacity sizing contract (`cap ≤ 4194304`). -/
@[expose] def fullCalcExtCapM5Spec : Spec [i64] [i64] := fun (rem, ()) m Q _ =>
  ∀ r : BitVec 64, r.toNat ≤ 4194304 → (rem.toNat < 8192 → r = 0#64) →
    4 * r.toNat ≤ rem.toNat / 8 → Q (r, ()) m

/-- Canonical `M5` scratch-buffer capacity sizing contract (`cap ≤ 67108864`). -/
@[expose] def fullCalcScrCapM5Spec : Spec [i64] [i64] := fun (rem, ()) m Q _ =>
  ∀ r : BitVec 64, r.toNat ≤ 67108864 → (rem.toNat < 8192 → r = 0#64) →
    4 * r.toNat ≤ rem.toNat / 4 → Q (r, ()) m

/-- Canonical specification for `kissat_init_arenas`. -/
abbrev fullInitArenasSpec : Spec [i64, i64, i64, i64] [] :=
  Proof.Spec.fullInitArenasSpec

/-- Canonical specification for `kissat_init_state_impl` and `kissat_init_state`. -/
abbrev fullInitStateSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  Proof.Spec.fullInitStateSpec

/-- Canonical specification for `kissat_init_workspace`. -/
abbrev fullM6MemInitSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  Proof.Spec.fullM6MemInitSpec

/-- Exact `kissat_init_workspace` contract exposing the already-proved `probing = 0#64`,
zeroed `vals`, and zeroed `wvec` postconditions required by `Proof.Parse.Spec.fullParseBodyM6Spec`.
-/
@[expose] def fullM6MemInitExactSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, work_base, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_base.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
        (avail.toNat < fullM6HdrTotalBytes ∨
          ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
            avail.toNat - fullM6ExtBytes < fullFixedBytes mv + nc * 40 + 136) →
        Q (0#64, ()) m') ∧
      (∀ (c : FullCfg) (ext : List (BitVec 64)) (s : FullState) (j : Nat) (rest : List UInt8)
          (m' : Mem 64),
        c.hdr = work_base + BitVec.ofNat 64 fullM6ExtBytes →
        c.avail = avail.toNat - fullM6ExtBytes →
        FullM6HdrCfgOk c → M6HdrExtInitOk ext →
        parseHeader cnfBytes = some (c.mv, c.nc, rest) →
        j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        FullM6HdrInv c (shiftDownCnf CNF.empty) ext s →
        s.core.cur_vars = c.mv → s.core.d_cur = cnf_ptr + BitVec.ofNat 64 j →
        s.core.arena_len = 0 → s.core.wlen = 1 → s.core.trail_end = 0 →
        s.core.propagated = 0 → s.core.cur_level = 0 → s.core.fuel = fuel →
        s.core.oom = 0#64 → s.core.inconsistent = 0#64 →
        s.core.probing = 0#64 →
        s.core.vals = List.replicate (2 * c.max_vars) 0#8 →
        s.core.wvec = List.replicate (4 * c.max_vars) 0#32 →
        (bytes cnf_ptr cnfBytes ⋆ FullM6HdrMem c ext s ⋆ R) m' →
        Q (c.hdr, ()) m')

theorem fullM6MemInitSpec_le_exact :
    ∀ a m Q X, fullM6MemInitSpec a m Q X → fullM6MemInitExactSpec a m Q X := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hfit, hwfit, hm, hFail, hOk⟩
  exact ⟨cnfBytes, R, hcend, hfit, hwfit, hm, hFail,
    fun c ext s j rest m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
        _ _ _ hm' =>
      hOk c ext s j rest m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hm'⟩

/-- Canonical `Step-13` `kissat_deactivate_variable` contract preserving `s.core` (modulo `flags`
and
`unassigned`) and `FullProbeScratchPres s s'` across VMTF queue removal and EVSIDS heap
rebalance (`kissat_bubble_up` / `kissat_bubble_down`). -/
@[expose] def fullSetInactiveSpec : Spec [i64, i32, i32] [] := fun (h, v, _flag, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧
    if s.core.cur_vars ≤ v.toNat then
      Q () m
    else
      ∀ flags' unass' (sc' : FullScratch) m',
        let s' : FullState :=
          { core := { s.core with flags := flags', unassigned := unass' }
            scratch := sc' }
        s'.LengthsOk c → FullProbeScratchPres s s' →
        (FullMem c s' ⋆ R) m' → Q () m'

/-- Canonical `Step-13` `kissat_init_fresh_variable` contract (`step13InitFreshVarSpec` /
`step7InitFreshVarSpec`): initializes literal values, marks, flags, level, reason, watch buckets,
VMTF queue, and pushes active `fv` onto EVSIDS heap when `stable != 0`. -/
@[expose] def fullInitFreshVarSpec : Spec [i64, i32] [] := fun (h, fv, ()) m Q _ =>
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ fv.toNat < s.core.cur_vars ∧ (FullMem c s ⋆ R) m ∧
    ∀ vals' mrk' flags' lvl' rsns' wvec' unass' sc' m',
      let s' : FullState :=
        { s with
          core := { s.core with vals := vals', mrk := mrk', flags := flags', lvl := lvl',
                                rsns := rsns', wvec := wvec', unassigned := unass' }
          scratch := sc' }
      s'.LengthsOk c → FullExtScratchPres s s' →
      sc'.scratch_buf = s.scratch.scratch_buf →
      sc'.wsort = s.scratch.wsort →
      sc'.tarjan_mark = s.scratch.tarjan_mark →
      sc'.tarjan_reach = s.scratch.tarjan_reach →
      sc'.sim_sig = s.scratch.sim_sig →
      sc'.res_sz = s.scratch.res_sz →
      vals'[2 * fv.toNat]?.getD 1#8 = 0#8 → vals'[2 * fv.toNat + 1]?.getD 1#8 = 0#8 →
      (∀ l < 2 * c.max_vars, l / 2 ≠ fv.toNat → vals'[l]? = s.core.vals[l]?) →
      mrk'[fv.toNat]?.getD 1#8 = 0#8 →
      (∀ v < c.max_vars, v ≠ fv.toNat → mrk'[v]? = s.core.mrk[v]?) →
      lvl'[fv.toNat]?.getD 1#32 = 0#32 →
      (∀ v < c.max_vars, v ≠ fv.toNat → lvl'[v]? = s.core.lvl[v]?) →
      rsns'[fv.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
      (∀ v < c.max_vars, v ≠ fv.toNat → rsns'[v]? = s.core.rsns[v]?) →
      (∀ k < 4, wvec'[4 * fv.toNat + k]?.getD 1#32 = 0#32) →
      (∀ i < 4 * c.max_vars, i / 4 ≠ fv.toNat → wvec'[i]? = s.core.wvec[i]?) →
      (FullMem c s' ⋆ R) m' → Q () m'

/-- Canonical `FullM6HdrMem` contract for `kissat_classify`. -/
abbrev fullUpdateClassifyFidSpec : Spec [i64] [] :=
  m6HdrW2aSpec [] []

theorem fullZeroTables1Spec_xfree : Spec.XFree fullZeroTables1Spec := by xfree
theorem fullZeroTables2Spec_xfree : Spec.XFree fullZeroTables2Spec := by xfree
theorem fullFixedBytesSpec_xfree : Spec.XFree fullFixedBytesSpec := by xfree
theorem fullInitPtrsSpec_xfree : Spec.XFree fullInitPtrsSpec := by xfree
theorem fullInitHdrSpec_xfree : Spec.XFree fullInitHdrSpec := by xfree
theorem fullCalcMaxVSpec_xfree : Spec.XFree fullCalcMaxVSpec := by xfree
theorem fullCalcExtCapM5Spec_xfree : Spec.XFree fullCalcExtCapM5Spec := by xfree
theorem fullCalcScrCapM5Spec_xfree : Spec.XFree fullCalcScrCapM5Spec := by xfree
theorem fullInitArenasSpec_xfree : Spec.XFree fullInitArenasSpec := by xfree
theorem fullInitStateSpec_xfree : Spec.XFree fullInitStateSpec := by xfree
theorem fullM6MemInitSpec_xfree : Spec.XFree fullM6MemInitSpec := by xfree
theorem fullM6MemInitExactSpec_xfree : Spec.XFree fullM6MemInitExactSpec := by xfree
theorem fullSetInactiveSpec_xfree : Spec.XFree fullSetInactiveSpec := by xfree
theorem fullInitFreshVarSpec_xfree : Spec.XFree fullInitFreshVarSpec := by xfree
theorem fullUpdateClassifyFidSpec_xfree : Spec.XFree fullUpdateClassifyFidSpec :=
  fun _ _ _ _ _ h => m6HdrW2aSpec_monoX h

/-- Upstream capability dependencies for `Src.Internal`:
`Dimacs` (`kissat_parse_header`), `Float64` (`kissat_get_watermark4`, `kissat_set_watermark4`),
`Heap` (`kissat_bubble_up`, `kissat_bubble_down`, `kissat_push_heap`), and `Tiers`
(`kissat_tiers_init`). -/
@[expose] def deps : List SpecEntry :=
  Dimacs.Spec.specs ++ Float64.Spec.specs ++ Heap.Spec.specs ++ Tiers.Spec.specs

/-- Canonical `SpecEntry` table matching `Src.Internal.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], fullZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], fullZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], fullFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], fullInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], fullInitHdrSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], fullCalcMaxVSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], fullCalcExtCapM5Spec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], fullCalcScrCapM5Spec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], fullInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], fullInitStateSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], fullInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], fullM6MemInitExactSpec, true⟩
  , ⟨"kissat_deactivate_variable", [i64, i32, i32], [], fullSetInactiveSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], fullInitFreshVarSpec, true⟩
  , ⟨"kissat_classify", [i64], [], fullUpdateClassifyFidSpec, true⟩ ]

theorem specs_sigs : specs.map SpecEntry.sig = Internal.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact fullZeroTables1Spec_xfree
  · exact fullZeroTables2Spec_xfree
  · exact fullFixedBytesSpec_xfree
  · exact fullInitPtrsSpec_xfree
  · exact fullInitHdrSpec_xfree
  · exact fullCalcMaxVSpec_xfree
  · exact fullCalcExtCapM5Spec_xfree
  · exact fullCalcScrCapM5Spec_xfree
  · exact fullInitArenasSpec_xfree
  · exact fullInitStateSpec_xfree
  · exact fullInitStateSpec_xfree
  · exact fullM6MemInitExactSpec_xfree
  · exact fullSetInactiveSpec_xfree
  · exact fullInitFreshVarSpec_xfree
  · exact fullUpdateClassifyFidSpec_xfree

theorem has_kissat_zero_tables_part1 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_zero_tables_part1" fullZeroTables1Spec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 0) (by decide)) fullZeroTables1Spec_xfree

theorem has_kissat_zero_tables_part2 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_zero_tables_part2" fullZeroTables2Spec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 1) (by decide)) fullZeroTables2Spec_xfree

theorem has_kissat_fixed_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_fixed_bytes" fullFixedBytesSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 2) (by decide)) fullFixedBytesSpec_xfree

theorem has_kissat_init_ptrs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_ptrs" fullInitPtrsSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 3) (by decide)) fullInitPtrsSpec_xfree

theorem has_kissat_init_header {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_header" fullInitHdrSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 4) (by decide)) fullInitHdrSpec_xfree

theorem has_kissat_calc_max_vars {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_calc_max_vars" fullCalcMaxVSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 5) (by decide)) fullCalcMaxVSpec_xfree

theorem has_kissat_calc_extend_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_calc_extend_cap" fullCalcExtCapM5Spec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 6) (by decide)) fullCalcExtCapM5Spec_xfree

theorem has_kissat_calc_scratch_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_calc_scratch_cap" fullCalcScrCapM5Spec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 7) (by decide)) fullCalcScrCapM5Spec_xfree

theorem has_kissat_init_arenas {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_arenas" fullInitArenasSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 8) (by decide)) fullInitArenasSpec_xfree

theorem has_kissat_init_state_impl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_state_impl" fullInitStateSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 9) (by decide)) fullInitStateSpec_xfree

theorem has_kissat_init_state {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_state" fullInitStateSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 10) (by decide)) fullInitStateSpec_xfree

theorem has_kissat_init_workspace_exact {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_workspace" fullM6MemInitExactSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 11) (by decide)) fullM6MemInitExactSpec_xfree

theorem has_kissat_init_workspace {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_workspace" fullM6MemInitSpec :=
  (has_kissat_init_workspace_exact h).of_le fullM6MemInitSpec_le_exact

theorem has_kissat_deactivate_variable {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_deactivate_variable" fullSetInactiveSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 12) (by decide)) fullSetInactiveSpec_xfree

theorem has_kissat_init_fresh_variable {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_init_fresh_variable" fullInitFreshVarSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 13) (by decide)) fullInitFreshVarSpec_xfree

theorem has_kissat_classify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_classify" fullUpdateClassifyFidSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 14) (by decide))
    fullUpdateClassifyFidSpec_xfree

end LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
