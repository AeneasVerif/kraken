/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.L0SolverImg
public import LeanQbe.T.Examples.NumOpt.Proc.L0
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenL0VerifiedSolverUnit` (`55` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenL0VerifiedSolverReal : Realization byteSem bwenL0VerifiedSolverUnit`
  (`@[native_realization]`, exporting both `bwen_l0_vsolv_solve_and_check_bytes` and `hRun`-free
  `bwen_l0_verified_solve_arena`).
- `bwenL0VerifiedSolverX64_spec` / `bwenL0VerifiedSolverX64_arena_spec`.
- `bwenL0VerifiedSolverX64_global_opt_sound` / `bwenL0VerifiedSolverX64_global_opt_complete` /
  `bwenL0VerifiedSolverX64_global_opt_complete_arena` (**zero `hRun`!**).
- **`bwenL0VerifiedSolverX64_total_global_opt`** (`Realization.exists_returns`, **zero `hRun`**):
  guarantees **halting AND `obs.rc = 1#64` global exact `ℓ₀`-optimality** under closed x86-64
  `byteSem`!
- **`bwenL0VerifiedSolverX64_archimedean_global_opt`** &
  **`bwenL0VerifiedSolverX64_total_archimedean_global_opt`**: direct x86-64 `byteSem` →
  `[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`) global exact `ℓ₀`-optimality over ALL `R^p`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Solver

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.L0
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenL0VerifiedSolverImg_ok :
    ImageOk bwenL0VerifiedSolverImg
      ["bwen_l0_vsolv_solve_and_check_bytes", "bwen_l0_verified_solve_arena"] :=
  ImageOk.of_checkValidNat bwenL0VerifiedSolverImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenL0VerifiedSolverUnit` (`55` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenL0VerifiedSolverReal :
    Realization byteSem bwenL0VerifiedSolverUnit :=
  realizeLinked_inlinePlan bwenL0VerifiedSolverUnit Convex.numOptInlPlan
    bwenL0VerifiedSolverCert (by decide)
    bwenL0VerifiedSolverImg
    ["bwen_l0_vsolv_solve_and_check_bytes", "bwen_l0_verified_solve_arena"]
    bwenL0VerifiedSolverImg_ok
    bwenL0VerifiedSolverImg.hostOf bwenL0VerifiedSolverImg.loaded
    bwenL0VerifiedSolver_abiClean bwenL0VerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_l0_vsolv_solve_and_check_bytes`, lifting direct verified in-place `ℓ₀` Branch-and-Bound
soundness to the x86-64 machine-code image! -/
public theorem bwenL0VerifiedSolverX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0VerifiedSolverImg.Spec byteSem (bwenL0VerifiedSolverDom workLen outLen)
      "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverPost outLen) :=
  bwenL0VerifiedSolverReal.lift List.mem_cons_self
    (bwenL0VerifiedSolver_callSpec workLen outLen hout)

/-- Closed host-free **`hRun`-free** x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_l0_verified_solve_arena`! -/
public theorem bwenL0VerifiedSolverX64_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0VerifiedSolverImg.Spec byteSem (bwenL0VerifiedSolverDom workLen outLen)
      "bwen_l0_verified_solve_arena"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverArenaPost workLen outLen) :=
  bwenL0VerifiedSolverReal.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (bwenL0VerifiedSolverArena_callSpec workLen outLen hout)

/-- **Closed x86-64 Machine-Code Exact `ℓ₀` Global Optimality Theorem (`<= std3`):** -/
public theorem bwenL0VerifiedSolverX64_global_opt_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hret : bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      L0ValidProb P lam0 ∧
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_sound workLen outLen hout hi hpBytes hdecP houtFit
    (bwenL0VerifiedSolverReal.returns (P := bwenL0VerifiedSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Machine-Code Exact `ℓ₀` Global MIP Completeness Theorem (`<= std3`):** -/
public theorem bwenL0VerifiedSolverX64_global_opt_complete (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hret : bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) ins obs)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hPre : BwenL0VsolvCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      L0ValidProb P lam0 ∧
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_complete workLen outLen hout hi hpBytes hdecP houtFit
    (bwenL0VerifiedSolverReal.returns (P := bwenL0VerifiedSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret) hRun hPre

/-- **`hRun`-Free Closed x86-64 Machine-Code Exact `ℓ₀` Global MIP Completeness Theorem
(`bwenL0VerifiedSolverX64_global_opt_complete_arena`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenL0VerifiedSolverX64_global_opt_complete_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hret : bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_verified_solve_arena"
      (bwenL0VerifiedSolverAbi workLen outLen) ins obs)
    (hPre : BwenL0VsolvCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      L0ValidProb P lam0 ∧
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_complete_arena workLen outLen hout hi hpBytes hdecP houtFit
    (bwenL0VerifiedSolverReal.returns (P := bwenL0VerifiedSolverArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdom hret) hPre

/-- **Closed x86-64 Total Termination + Guaranteed Global Exact `ℓ₀`-Optimality
(`bwenL0VerifiedSolverX64_total_global_opt`, ZERO `hRun`, `<= std3`):**
For ANY admitted strongly-convex `L0L2` instance satisfying `BwenL0VsolvCompletePre`, there
**EXISTS** a terminating x86-64 `byteSem` execution `obs` of `bwenL0VerifiedSolverImg` at
`"bwen_l0_verified_solve_arena"` that halts with **`obs.rc = 1#64`** AND global exact
`ℓ₀`-optimality over all `2^p` supports! -/
public theorem bwenL0VerifiedSolverX64_total_global_opt (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hPre : BwenL0VsolvCompletePre ins[0] ins[1] workLen) :
    ∃ obs : NativeObs,
      bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_verified_solve_arena"
        (bwenL0VerifiedSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
        (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
        obs.outs = #[outBs] ∧
        bytes64 cws = ins[1] ∧
        bytes64 ows = outBs.take bwenOutHdrBytes ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        L0ValidProb P lam0 ∧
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
  obtain ⟨obs, hret, _, hpost⟩ := bwenL0VerifiedSolverReal.exists_returns
    (P := bwenL0VerifiedSolverArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ List.mem_cons_self) hdom
  exact ⟨obs, hret, l0_vsolv_global_opt_complete_of_arena_post workLen outLen hi hpBytes hdecP
    houtFit hpost hPre⟩

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Global Exact `ℓ₀`-Optimality
(`bwenL0VerifiedSolverX64_archimedean_global_opt`, `<= std3`):**
Directly lifts `bwenL0VerifiedSolverImg` x86-64 acceptance (`obs.rc = 1#64`) from `ℚ^p` to **any**
`[ArchimedeanField R]` (Mathlib `ℝ`, constructive `CReal`, or `ℚ`)! -/
public theorem bwenL0VerifiedSolverX64_archimedean_global_opt {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hret : bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_verified_solve_arena"
      (bwenL0VerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      cws.getD 0 0#64 = tolBit ∧
      ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
      L.toBwenProblem.BoxFeasR βR ∧
      L.objR βR ≤ ofRat (f64ValRat pHiBit) ∧
      ∀ β' : Fin P.p → R, L.toBwenProblem.BoxFeasR β' →
        L.objR βR - L.objR β' ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨outBs, cws, ows, betaWs, lam0, tolBit, pHiBit,
    houts, hcws, hows, hbb, hl0, _, htolEq, _, _, _, _, hows0, hows2, _, hbl, hfin,
    hbox, hobj, hglob⟩ := l0_vsolv_global_opt_sound_arena workLen outLen hout hi hpBytes hdecP
      houtFit (bwenL0VerifiedSolverReal.returns
        (P := bwenL0VerifiedSolverArenaProc workLen outLen hout)
        (List.mem_cons_of_mem _ List.mem_cons_self) hdom hret) hrc
  let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hboxL : L.BoxFeas β_best :=
    (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv _).mpr hbox
  refine ⟨outBs, cws, ows, betaWs, lam0, hl0, tolBit, pHiBit,
    houts, hcws, hows, hbb, htolEq, hows0, hows2, hbl, hfin,
    (L.toBwenProblem.boxFeasR_ofRat_iff β_best).mpr hboxL,
    by rw [L.objR_ofRat]; exact ofRat_le hobj, fun β' hβ' => ?_⟩
  have hlift := L.lift_rat_l0_opt_to_archimedean (R := R)
    (bound := L.primalL0Obj β_best - f64ValRat tolBit)
    (fun γ hγ => by
      have hg := hglob γ ((P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv γ).mp hγ)
      change unifiedL0Obj P lam0 β_best - f64ValRat tolBit ≤ unifiedL0Obj P lam0 γ; grind)
    β' hβ'
  rw [ofRat_sub, ← L.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) (f64ValRat tolBit))
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-L.objR β')
  rw [← sub_eq_add_neg, add_comm (L.objR β'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

/-- **Closed x86-64 Total Termination + `[ArchimedeanField R]` Global Exact `ℓ₀`-Optimality
(`bwenL0VerifiedSolverX64_total_archimedean_global_opt`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenL0VerifiedSolverX64_total_archimedean_global_opt
    {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hPre : BwenL0VsolvCompletePre ins[0] ins[1] workLen) :
    ∃ obs : NativeObs,
      bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_verified_solve_arena"
        (bwenL0VerifiedSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
        (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0) (tolBit pHiBit : BitVec 64),
        obs.outs = #[outBs] ∧
        bytes64 cws = ins[1] ∧
        bytes64 ows = outBs.take bwenOutHdrBytes ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        cws.getD 0 0#64 = tolBit ∧
        ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
        betaWs.length = P.p ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
        L.toBwenProblem.BoxFeasR βR ∧
        L.objR βR ≤ ofRat (f64ValRat pHiBit) ∧
        ∀ β' : Fin P.p → R, L.toBwenProblem.BoxFeasR β' →
          L.objR βR - L.objR β' ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨obs, hret, hrc, _⟩ :=
    bwenL0VerifiedSolverX64_total_global_opt workLen outLen hout hi hpBytes hdecP houtFit hdom hPre
  exact ⟨obs, hret, hrc, bwenL0VerifiedSolverX64_archimedean_global_opt (R := R) workLen outLen hout
    hi hpBytes hdecP hlo hhi hcurv houtFit hdom hret hrc⟩

#assert_std3 bwenL0VerifiedSolverReal
#assert_std3 bwenL0VerifiedSolverX64_spec
#assert_std3 bwenL0VerifiedSolverX64_arena_spec
#assert_std3 bwenL0VerifiedSolverX64_global_opt_sound
#assert_std3 bwenL0VerifiedSolverX64_global_opt_complete
#assert_std3 bwenL0VerifiedSolverX64_global_opt_complete_arena
#assert_std3 bwenL0VerifiedSolverX64_total_global_opt
#assert_std3 bwenL0VerifiedSolverX64_archimedean_global_opt
#assert_std3 bwenL0VerifiedSolverX64_total_archimedean_global_opt

end LeanQbe.T.Examples.NumOpt.Amd64.L0Solver
