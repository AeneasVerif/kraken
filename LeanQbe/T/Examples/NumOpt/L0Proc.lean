/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolver
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.L0Proc`: Arch-Free Direct Verified `ℓ₀` BnB Solver `QbeUnit`, `QbeCallSpec` & Global Opt

Packages the closed 47-function verified in-place `ℓ₀` Branch-and-Bound solver
(`bwen_l0_verified_solver.h`: 8 functions on top of the 39-function `iv64.h` + `bwen_checker.h`
prefix) as an arch-free `QbeUnit`, `@[interp_realization]`, and `NativeProc`
compatible with both `InterpVM` and closed x86-64 `byteSem` JIT (`LeanQbe.Attest.runExec`):
- `bwenL0VerifiedSolverUnit` / `bwenL0VerifiedSolverInterpReal`
- `bwenL0VerifiedSolver_callSpec : QbeCallSpec ...`
- `bwenL0VerifiedSolverProc : NativeProc ...`
- **`l0_vsolv_global_opt_sound`** (`#assert_std3`): returning `1#64` directly proves that the
  returned `beta_best` in `work[64..64+8*p)` is box-feasible and **globally `tol`-optimal** over
  EVERY `β ∈ [lo, hi]^p` (`unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ tol`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolver
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified 47-function QBE unit for `iv64.h` + `bwen_checker.h` +
`bwen_l0_verified_solver.h`. -/
@[expose] public def bwenL0VerifiedSolverUnit : QbeUnit :=
  ⟨Src.L0VerifiedSolver.bwenL0VerifiedSolverMod, bwenL0VerifiedSolverEnv,
   bwenL0VerifiedSolverModule_ok⟩

/-- Certified interpreter realization of `bwenL0VerifiedSolverUnit`. -/
@[expose, interp_realization] public def bwenL0VerifiedSolverInterpReal :
    InterpRealization bwenL0VerifiedSolverUnit :=
  InterpRealization.ofUnit bwenL0VerifiedSolverUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postcondition -/

/-- Solution-readback 6-argument ABI for `bwen_l0_vsolv_solve_and_check_bytes`
(reads back `outLen` bytes from `work`: 64-byte certified header + `beta_best[p]`). -/
@[expose] public def bwenL0VerifiedSolverAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenL0VerifiedSolverDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenL0VerifiedSolverAbi workLen outLen) maxNativeArenaBytes

/-- Solution-readback byte-level global `ℓ₀`-optimality postcondition. -/
@[expose] public def bwenL0VerifiedSolverPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0VsolvBytesWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec`, `NativeProc`, & Global `ℓ₀`-Optimality Soundness -/

private theorem bwen_l0_vsolv_solve_and_check_bytes_mem :
    Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes ∈
      bwenL0VerifiedSolverUnit.mod.fns := by
  change Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes ∈
    Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns
  rw [bwenL0VerifiedSolverFns_eq]
  simp [l0VerifiedSolverFns]

private theorem sep_rearr5_l0 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenL0VerifiedSolverEnv_wp_solve_and_check_bytes :
    ∀ xs m Q X, bwenL0VsolvSolveAndCheckBytesSpec xs m Q X →
      Func.wp bwenL0VerifiedSolverEnv
        Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes_body xs m Q X := by
  have hmem : Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes ∈
      Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns :=
    bwen_l0_vsolv_solve_and_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0VerifiedSolverModule_ok.fnsOk pre
    Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenL0VerifiedSolverEnv_has_solve_and_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_l0_vsolv_solve_and_check_bytes`. -/
public theorem bwenL0VerifiedSolver_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0VerifiedSolverUnit "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverDom workLen outLen)
      (bwenL0VerifiedSolverPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes_body) hout
    bwen_l0_vsolv_solve_and_check_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenL0VerifiedSolverEnv_wp_solve_and_check_bytes _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hok =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp, sep_rearr5_l0] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged `NativeProc` for the direct verified in-place `ℓ₀` BnB solver. -/
@[expose] public def bwenL0VerifiedSolverProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0VerifiedSolverUnit
  fn := "bwen_l0_vsolv_solve_and_check_bytes"
  abi := bwenL0VerifiedSolverAbi workLen outLen
  dom := bwenL0VerifiedSolverDom workLen outLen
  post := bwenL0VerifiedSolverPost outLen
  spec := bwenL0VerifiedSolver_callSpec workLen outLen hout

/-- **Master Direct Verified `ℓ₀` BnB Global Optimality Soundness Theorem (`<= std3`):**
Whenever `(bwenL0VerifiedSolverProc workLen outLen hout).Returns ins obs` with `obs.rc = 1#64`,
the decoded `cfg` words `cws` bind `tolBit = cws[0]` and `lam0 j = cws[3 + j]`, the certified
output header `ows` binds `ows[0] = 1#64` and `pHiBit = ows[2]`, and the returned `beta_best` in
`work[64..64+8*p)` is box-feasible and **globally `tol`-optimal** over EVERY box-feasible
`β ∈ [lo, hi]^p`:
`unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit`! -/
public theorem l0_vsolv_global_opt_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (hret : (bwenL0VerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs wb' : List UInt8) (pws cws ows betaWs : List (BitVec 64))
      (P : UnifiedProb) (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      bytes64 pws = ins[0] ∧ bytes64 cws = ins[1] ∧
      bytes64 ows = wb'.take bwenOutHdrBytes ∧
      bytes64 betaWs = (wb'.drop bwenOutHdrBytes).take (8 * P.p) ∧
      decodeProbWords pws = some P ∧ L0ValidProb P lam0 ∧
      cws.length = 3 + P.p ∧
      cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧
      ows.getD 0 0#64 = 1#64 ∧
      ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧
      betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      P.BoxFeas β_best ∧
      unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
      ∀ β : RVec P.p, P.BoxFeas β →
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit := by
  have hpost : bwenL0VerifiedSolverPost outLen ins obs :=
    hret.2 _ (bwenL0VerifiedSolver_callSpec workLen outLen hout)
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws, cws, ows, betaWs, P, lam0, tolBit, pHiBit,
    hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩ := hwit hrc hi
  exact ⟨outBs, wb', pws, cws, ows, betaWs, P, lam0, tolBit, pHiBit,
    houts, htake, hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩

#assert_std3 bwenL0VerifiedSolver_callSpec
#assert_std3 l0_vsolv_global_opt_sound

end LeanQbe.T.Examples.NumOpt
