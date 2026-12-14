/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Search.Base

/-!
# Specification Hub for `Kissat.Src.PlainMode` (`Spec.PlainMode`)

Upward-only pure specification hub re-exporting `PlainOptions13Ok`, `SolveBytesCfgPostDual`,
`solveBytesCfgDualSpec`, and the public entry rows `entrySpecs` (`0` `: Spec` defs in hub,
`0` `theorem` decls, `0` `Src.*` or `Proofs.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.PlainMode

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-- All `12` boolean flags disabled by upstream `src/config.c:set_plain_options`. -/
@[expose] def plainDisabledFlags : List (BitVec 64) :=
  [ cfgFlagBumpReasons
  , cfgFlagChrono
  , cfgFlagCompact
  , cfgFlagEagerSubsume
  , cfgFlagJumpReasons
  , cfgFlagOtfs
  , cfgFlagPreprocess
  , cfgFlagReorder
  , cfgFlagRephase
  , cfgFlagRestartReuseTrail
  , cfgFlagSimplify
  , cfgFlagTumble
  ]

/-- The `3` core CDCL flags kept enabled in `--plain` (and disabled only in `--basic`). -/
@[expose] def plainRetainedCoreFlags : List (BitVec 64) :=
  [ cfgFlagRestart
  , cfgFlagReduce
  , cfgFlagMinimize
  ]

/-- Exact characterization of the `13` upstream `--plain` option settings on config word `w`:
all `12` advanced flags in `plainDisabledFlags` are `false`, `options.stable = 2` (`stable-only`),
and core CDCL `restart` / `reduce` / `minimize` remain `true`. -/
@[expose] def PlainOptions13Ok (w : BitVec 64) : Prop :=
  (∀ f ∈ plainDisabledFlags, cfgHasFlag w f = false) ∧
  cfgStableVal w = cfgStablePlainVal ∧
  (∀ f ∈ plainRetainedCoreFlags, cfgHasFlag w f = true)

/-- Dual SAT+UNSAT postcondition for `kissat_solve_bytes_cfg(cnf_ptr, cnf_len, work_ptr, work_cap,
fuel, cfg_id)`:
- For valid supported presets `cfg_id = cfgIdDefault` (`0#64`) or `cfg_id = cfgIdPlain` (`1#64`),
  satisfies full `SolveBytesPostDual` (`r ∈ {0, 10, 20}`, `20 → Unsat`, `10 → ∃ cnf α, Sat`,
  and `UnitUnsatForced → r = 20#64`) and for `cfg_id = cfgIdPlain` certifies `PlainOptions13Ok`.
- For unsupported `cfg_id ∉ {cfgIdDefault, cfgIdPlain}`, returns `r = 0#64` cleanly. -/
@[expose] def SolveBytesCfgPostDual (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel cfg_id : BitVec 64) (wlen : Nat) (r : BitVec 64) : Prop :=
  ((cfg_id = cfgIdDefault ∨ cfg_id = cfgIdPlain) →
    SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r) ∧
  (cfg_id = cfgIdPlain →
    ∃ w, cfgOfId? cfg_id = some w ∧ PlainOptions13Ok w ∧
      SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r) ∧
  (cfg_id ≠ cfgIdDefault → cfg_id ≠ cfgIdPlain → r = 0#64)

/-- End-to-end dual SAT+UNSAT contract for `kissat_solve_bytes_cfg(cnf_ptr, cnf_len, work_ptr,
work_len, fuel, cfg_id)` covering both `cfgIdDefault` (`0#64`) and `cfgIdPlain` (`1#64`). -/
@[expose] def solveBytesCfgDualSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, _cfg_id, ()) (cnfBytes, wlen) =>
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, cfg_id, ()) (cnfBytes, wlen) (r, ()) () =>
      SolveBytesCfgPostDual cnfBytes cnf_ptr work_ptr fuel cfg_id wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) _ () =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

/-- Public top-level plain-mode and preset-configured entry rows. -/
@[expose] def entrySpecs : List SpecEntry :=
  [ ⟨"kissat_solve_bytes_plain", [i64, i64, i64, i64, i64], [i64], solveBytesDualSpec, true⟩
  , ⟨"kissat_solve_bytes_cfg", [i64, i64, i64, i64, i64, i64], [i64], solveBytesCfgDualSpec, true⟩
  ]

end LeanQbe.T.Examples.Kissat.Spec.PlainMode
