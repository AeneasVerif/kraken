/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Examples.Kissat.NvCdcl.FullNvCdcl

/-!
# AAPCS64 Arm64 `3v8c` Genuine-CDCL Non-Vacuity Certificate (`Arm64.KissatFidelityNvCdcl`)

Lifts the sharded kernel-verified `3v8c` (`p cnf 3 8`, `0` unit/binary clauses, `¬ UnitUnsatTrace`,
genuine CDCL search with `conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`,
`inconsistent = 0`) witness from `Kissat.NvCdcl.FullNvCdcl` onto `Build.Arm64.Full.fullCert.host`
via `fullCert.eventually_ret1_sep_i64_inlinePlan` and `ModuleOk.or_uSlabRunEnv`, proving
`run_unsat_cdcl` (`X0 = 20#64`, `cdclCnf.Unsat`, preserved `bytes ⋆ region` heap, and concrete
post-state CDCL counters on Kraken AArch64 machine memory).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityNvCdcl

open Std Std.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Arm64 LeanQbe.T.Arm64.KissatFidelity
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.NvCdcl

/-- Extended environment combining `fullEnv` with `uSlabRunEnv kissatModule`. -/
noncomputable def cdclEnv : Env :=
  fun f as bs xs m Q X =>
    fullEnv f as bs xs m Q X ∨ uSlabRunEnv kissatModule f as bs xs m Q X

theorem cdcl_moduleOk : ModuleOk cdclEnv kissatModule :=
  ModuleOk.or_uSlabRunEnv full_moduleOk

theorem cdclEnv_noExit :
    ∀ args m Q X X',
      cdclEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X →
      cdclEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (fullEnv_noExit fullSolveBytesFn fullSolveBytesFn_mem args m Q X X' h1)
  · exact Or.inr (uSlabRunEnv_noExit h2)

/-- Closed concrete-host AAPCS64 Arm64 `3v8c` genuine-CDCL UNSAT non-vacuity run on `fullCert.host`
(`X0 = 20#64`, `cdclCnf.Unsat`, `6,144 B` workspace, `¬ UnitUnsatTrace`, `conflicts = 4 ≥ 1`,
`decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`, `inconsistent = 0`). -/
theorem run_unsat_cdcl :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => cdclCnf.Unsat ∧
            (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
            loadVal m' i64 (cdclHdrPtr + 336#64) = some 4#64 ∧
            (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
            loadVal m' i64 (cdclHdrPtr + 1024#64) = some 0#64) ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload cdclBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
          cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  fullCert.eventually_ret1_sep_i64_inlinePlan armInit cdclEnv cdcl_moduleOk
    fullSolveBytesFn_mem rfl (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem).1
    (legalSigAll fullSolveBytesFn fullSolveBytesFn_mem).2
    cdclEnv_noExit (m6NvPayload cdclBytes)
    (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
      cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ())
    20#64
    (fun m' => cdclCnf.Unsat ∧
      (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
      loadVal m' i64 (cdclHdrPtr + 336#64) = some 4#64 ∧
      (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
        (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
      loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
      loadVal m' i64 (cdclHdrPtr + 1024#64) = some 0#64)
    (by rw [m6NvPayload_length, m6NvWorkLen_eq, cdclBytes_length]; decide)
    (by decide)
    (Or.inr cdcl_uSlabRunEnv_witness)
    (fun _ _ h => h)

end LeanQbe.T.Arm64.KissatFidelityNvCdcl
