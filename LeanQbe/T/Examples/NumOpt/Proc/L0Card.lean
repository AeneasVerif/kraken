/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSolver
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.Completeness
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedComplete
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.L0CardProc`: Unified `ℓ₀`-Card / Cardinality-Capped Path / Top-`M` `QbeUnit` & Soundness

Packages the closed 52-function unified verified in-place `ℓ₀` Branch-and-Bound solver
(`bwen_l0_card_solver.h`: 13 functions on top of the 39-function `iv64.h` + `bwen_checker.h`
prefix) as an arch-free `QbeUnit`, `@[interp_realization]`, and TWO `NativeProc` entry points
compatible with both `InterpVM` and closed x86-64 `byteSem` JIT (`LeanQbe.Attest.runExec`):
- `bwenL0CardSolverUnit` / `bwenL0CardSolverInterpReal`
- `bwenL0CardSolver_callSpec` / `bwenL0CardSolverProc` (`bwen_l0_card_solve_bytes`: Ext 1 & Ext 3)
- `bwenL0CardPath_callSpec` / `bwenL0CardPathProc` (`bwen_l0_card_path_bytes`: Ext 2)
- Master arch-free soundness theorems (`<= std3`, ALL wire bindings preserved directly on `outBs`):
  1. **`l0_card_topm_rashomon_sound`**: Full Extension 3 Best-`M` Rashomon global optimality +
     per-support optimality + cardinality-`M` pool completeness (`1 ≤ poolLen`, finite `ows[1..3]`)!
  2. **`l0_card_global_opt_sound`**: Extension 1 (`M = 1`) global `tol`-optimality for BOTH
     `‖β‖₀ ≤ K` (`.atMost K`) and `‖β‖₀ = K` (`.exact K`), including `lam0 = 0` pure BSS!
  3. **`l0_card_path_sound`**: Extension 2 globally-optimal cardinality-capped path (`‖β‖₀ ≤ q`,
     `q = 1..Q`) (`UnifiedL0CardPathCertified`) + pairwise `tol`-monotonicity!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.Completeness
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedComplete
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified 52-function QBE unit for `iv64.h` + `bwen_checker.h` +
`bwen_l0_card_solver.h`. -/
@[expose] public def bwenL0CardSolverUnit : QbeUnit :=
  ⟨Src.L0CardSolver.bwenL0CardSolverMod, bwenL0CardSolverEnv, bwenL0CardSolverModule_ok⟩

/-- Certified interpreter realization of `bwenL0CardSolverUnit`. -/
@[expose, interp_realization] public def bwenL0CardSolverInterpReal :
    InterpRealization bwenL0CardSolverUnit :=
  InterpRealization.ofUnit bwenL0CardSolverUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postconditions -/

/-- Solution-readback 6-argument ABI for `bwen_l0_card_solve_bytes` & `bwen_l0_card_path_bytes`. -/
@[expose] public def bwenL0CardSolverAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenL0CardSolverDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenL0CardSolverAbi workLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `bwen_l0_card_solve_bytes` (Ext 1 `M = 1` & Ext 3 Top-`M`). -/
@[expose] public def bwenL0CardSolverPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0CardBytesWitness ins[0] ins[1] wb')

/-- Byte-level postcondition for `bwen_l0_card_path_bytes`
(Ext 2 Globally-Optimal Cardinality-Capped Path `‖β‖₀ ≤ q`, `q = 1..Q`). -/
@[expose] public def bwenL0CardPathPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0CardPathBytesWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` & `NativeProc` Packaging -/

private theorem bwen_l0_card_solve_arena_mem :
    Src.L0CardSolver.bwen_l0_card_solve_arena ∈ bwenL0CardSolverUnit.mod.fns := by
  change Src.L0CardSolver.bwen_l0_card_solve_arena ∈ Src.L0CardSolver.bwenL0CardSolverMod.fns
  rw [bwenL0CardSolverFns_eq]
  simp [l0CardSolverFns]

private theorem bwen_l0_card_path_arena_mem :
    Src.L0CardSolver.bwen_l0_card_path_arena ∈ bwenL0CardSolverUnit.mod.fns := by
  change Src.L0CardSolver.bwen_l0_card_path_arena ∈ Src.L0CardSolver.bwenL0CardSolverMod.fns
  rw [bwenL0CardSolverFns_eq]
  simp [l0CardSolverFns]

private theorem bwen_l0_card_solve_bytes_mem :
    Src.L0CardSolver.bwen_l0_card_solve_bytes ∈ bwenL0CardSolverUnit.mod.fns := by
  change Src.L0CardSolver.bwen_l0_card_solve_bytes ∈ Src.L0CardSolver.bwenL0CardSolverMod.fns
  rw [bwenL0CardSolverFns_eq]
  simp [l0CardSolverFns]

private theorem bwen_l0_card_path_bytes_mem :
    Src.L0CardSolver.bwen_l0_card_path_bytes ∈ bwenL0CardSolverUnit.mod.fns := by
  change Src.L0CardSolver.bwen_l0_card_path_bytes ∈ Src.L0CardSolver.bwenL0CardSolverMod.fns
  rw [bwenL0CardSolverFns_eq]
  simp [l0CardSolverFns]

private theorem sep_rearr5_l0card (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenL0CardSolverEnv_wp_solve_arena :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp bwenL0CardSolverEnv Src.L0CardSolver.bwen_l0_card_solve_arena_body xs m Q X := by
  have hmem := bwen_l0_card_solve_arena_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardSolverModule_ok.fnsOk pre
    Src.L0CardSolver.bwen_l0_card_solve_arena post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardSolverEnv_has_solve_arena xs m Q X hs)

private theorem bwenL0CardSolverEnv_wp_path_arena :
    ∀ xs m Q X, bwenL0CardPathBytesSpec xs m Q X →
      Func.wp bwenL0CardSolverEnv Src.L0CardSolver.bwen_l0_card_path_arena_body xs m Q X := by
  have hmem := bwen_l0_card_path_arena_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardSolverModule_ok.fnsOk pre
    Src.L0CardSolver.bwen_l0_card_path_arena post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardSolverEnv_has_path_arena xs m Q X hs)

private theorem bwenL0CardSolverEnv_wp_solve_bytes :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp bwenL0CardSolverEnv Src.L0CardSolver.bwen_l0_card_solve_bytes_body xs m Q X := by
  have hmem := bwen_l0_card_solve_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardSolverModule_ok.fnsOk pre
    Src.L0CardSolver.bwen_l0_card_solve_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardSolverEnv_has_solve_bytes xs m Q X hs)

private theorem bwenL0CardSolverEnv_wp_path_bytes :
    ∀ xs m Q X, bwenL0CardPathBytesSpec xs m Q X →
      Func.wp bwenL0CardSolverEnv Src.L0CardSolver.bwen_l0_card_path_bytes_body xs m Q X := by
  have hmem := bwen_l0_card_path_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardSolverModule_ok.fnsOk pre
    Src.L0CardSolver.bwen_l0_card_path_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardSolverEnv_has_path_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_l0_card_solve_bytes` (Extensions 1 & 3). -/
public theorem bwenL0CardSolver_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardSolverUnit "bwen_l0_card_solve_bytes"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverDom workLen outLen)
      (bwenL0CardSolverPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0CardSolver.bwen_l0_card_solve_bytes_body) hout
    bwen_l0_card_solve_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenL0CardSolverEnv_wp_solve_bytes _ _ _ _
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
            rw [hsp, sep_rearr5_l0card] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Arch-free `QbeCallSpec` for `bwen_l0_card_path_bytes` (Extension 2). -/
public theorem bwenL0CardPath_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardSolverUnit "bwen_l0_card_path_bytes"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverDom workLen outLen)
      (bwenL0CardPathPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0CardSolver.bwen_l0_card_path_bytes_body) hout
    bwen_l0_card_path_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenL0CardSolverEnv_wp_path_bytes _ _ _ _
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
            rw [hsp, sep_rearr5_l0card] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Arch-free arena `QbeCallSpec` for `bwen_l0_card_solve_arena` (Extensions 1 & 3). -/
public theorem bwenL0CardSolverArena_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardSolverUnit "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverDom workLen outLen)
      (bwenL0CardSolverPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0CardSolver.bwen_l0_card_solve_arena_body) hout
    bwen_l0_card_solve_arena_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenL0CardSolverEnv_wp_solve_arena _ _ _ _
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
            rw [hsp, sep_rearr5_l0card] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Arch-free arena `QbeCallSpec` for `bwen_l0_card_path_arena` (Extension 2). -/
public theorem bwenL0CardPathArena_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardSolverUnit "bwen_l0_card_path_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverDom workLen outLen)
      (bwenL0CardPathPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0CardSolver.bwen_l0_card_path_arena_body) hout
    bwen_l0_card_path_arena_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenL0CardSolverEnv_wp_path_arena _ _ _ _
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
            rw [hsp, sep_rearr5_l0card] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged arena `NativeProc` for `bwen_l0_card_solve_arena` (Extensions 1 & 3). -/
@[expose] public def bwenL0CardSolverArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardSolverUnit
  fn := "bwen_l0_card_solve_arena"
  abi := bwenL0CardSolverAbi workLen outLen
  dom := bwenL0CardSolverDom workLen outLen
  post := bwenL0CardSolverPost outLen
  spec := bwenL0CardSolverArena_callSpec workLen outLen hout

/-- Packaged arena `NativeProc` for `bwen_l0_card_path_arena` (Extension 2). -/
@[expose] public def bwenL0CardPathArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardSolverUnit
  fn := "bwen_l0_card_path_arena"
  abi := bwenL0CardSolverAbi workLen outLen
  dom := bwenL0CardSolverDom workLen outLen
  post := bwenL0CardPathPost outLen
  spec := bwenL0CardPathArena_callSpec workLen outLen hout

/-- Packaged `NativeProc` for `bwen_l0_card_solve_bytes` (Extensions 1 & 3). -/
@[expose] public def bwenL0CardSolverProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardSolverUnit
  fn := "bwen_l0_card_solve_bytes"
  abi := bwenL0CardSolverAbi workLen outLen
  dom := bwenL0CardSolverDom workLen outLen
  post := bwenL0CardSolverPost outLen
  spec := bwenL0CardSolver_callSpec workLen outLen hout

/-- Packaged `NativeProc` for `bwen_l0_card_path_bytes` (Extension 2). -/
@[expose] public def bwenL0CardPathProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardSolverUnit
  fn := "bwen_l0_card_path_bytes"
  abi := bwenL0CardSolverAbi workLen outLen
  dom := bwenL0CardSolverDom workLen outLen
  post := bwenL0CardPathPost outLen
  spec := bwenL0CardPath_callSpec workLen outLen hout

/-! ## 4. Master End-to-End Soundness, Completeness, Path Monotonicity & Rashomon Theorems -/

private theorem bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- **Master Extension 3 Theorem — Best-`M` Diverse Rashomon Global Optimality & Completeness
(`<= std3`):**
Whenever `(bwenL0CardSolverProc workLen outLen hout).Returns ins obs` with `obs.rc = 1#64`, ALL wire
bindings (`tolBit`, `maxNodesBit`, `flagsBit`, `kBit`, `lam0`, `poolLen`, `poolM`, `pHiWs`,
`pBetaWs`) are preserved and the returned sorted pairwise-distinct pool satisfies:
1. Full validity (`UnifiedTopMPoolValid`): every entry is box-feasible, satisfies `CardFeas mode`,
   has certified `pHi` upper bound, pairwise-distinct supports, and ascending `pHi`.
2. **Global Top-`M` dominance**: every feasible `β` whose support is outside the pool implies the
   pool is full (`poolLen = poolM`) and `β` cannot beat the `M`-th entry by more than `tol`.
3. **Per-support `tol`-optimality**: for every pool entry `a`, no feasible `β` sharing the same
   support beats `pool.beta a` by more than `tol`.
4. **Completeness**: if at least `poolM` feasible pairwise-distinct-support solutions exist, the
   returned pool contains all `poolM` of them (`poolLen = poolM`). -/
public theorem l0_card_topm_rashomon_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hret : (bwenL0CardSolverProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
      1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
      (if (flagsBit &&& 4#64) == 0#64 then
         cws.length = 4 + P.p
       else
         ∃ warmCnt : Nat,
           cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
           warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      UnifiedTopMPoolValid P lam0 mode poolM pool ∧
      (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
        suppEq β (pool.beta a) →
        pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) := by
  have hpost : bwenL0CardSolverPost outLen ins obs :=
    hret.2 _ (bwenL0CardSolver_callSpec workLen outLen hout)
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM', hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hcEq : cws' = cws := bytes64_inj (hcws.trans hcBytes.symm)
  subst hcEq
  have hMEq : poolM' = poolM := by rw [hMdef, ← hc2, hpoolM]
  subst hMEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * poolM') =
      (wb'.drop bwenOutHdrBytes).take (8 * poolM') := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hRash := unifiedL0_topm_stack_empty_rashomon_opt hInv
  exact ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, houts, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin,
    hRash.1, hRash.2.1, hRash.2.2.1, hRash.2.2.2⟩

/-- **Master Extension 1 Theorem — Cardinality-Capped (`‖β‖₀ ≤ K`) & Exact (`‖β‖₀ = K`)
Global Optimality (`<= std3`):**
Specializes `bwenL0CardSolverProc` to `M = 1` (and covers `lam0 = 0` pure Best Subset Selection!):
whenever `obs.rc = 1#64` and `poolM = 1`, the fail-closed solver guarantees `poolLen = 1` with
finite `ows[1..3]` and the returned `β* = pool.beta 0` in `outBs` (`obs.outs = #[outBs]`) is
globally `tol`-optimal over EVERY box-feasible `γ` satisfying `CardFeas mode γ`. -/
public theorem l0_card_global_opt_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hret : (bwenL0CardSolverProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
      1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
      (if (flagsBit &&& 4#64) == 0#64 then
         cws.length = 4 + P.p
       else
         ∃ warmCnt : Nat,
           cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
           warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      (poolM = 1 →
        poolLen = 1 ∧
        P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
        unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
        ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
          pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit) := by
  have hpost : bwenL0CardSolverPost outLen ins obs :=
    hret.2 _ (bwenL0CardSolver_callSpec workLen outLen hout)
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM', hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hcEq : cws' = cws := bytes64_inj (hcws.trans hcBytes.symm)
  subst hcEq
  have hMEq : poolM' = poolM := by rw [hMdef, ← hc2, hpoolM]
  subst hMEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * poolM') =
      (wb'.drop bwenOutHdrBytes).take (8 * poolM') := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, houts, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, ?_⟩
  dsimp only
  intro hM1Eq
  have hLen1 : poolLen = 1 := by omega
  rw [hM1Eq] at hInv
  exact ⟨hLen1, unifiedL0_topm_m1_global_opt hInv (by rw [decodePool_len]; exact hLen1)⟩

/-- **Master Extension 2 Theorem — Globally-Optimal Cardinality-Capped Path (`‖β‖₀ ≤ q`,
`q = 1..Q`) & Monotonicity (`<= std3`):**
Whenever `(bwenL0CardPathProc workLen outLen hout).Returns ins obs` with `obs.rc = 1#64` and
`bwenOutHdrBytes + 8 * Q + 8 * (Q * P.p) ≤ outLen`, ALL wire bindings are preserved directly on
`outBs` (`obs.outs = #[outBs]`) and every cardinality cap `q ∈ [1, Q]` is globally `tol`-optimal
(`UnifiedL0CardPathCertified`) with certified pairwise `tol`-monotonicity (`1 ≤ q₁ ≤ q₂ ≤ Q`)! -/
public theorem l0_card_path_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {Q : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hQ : Q = (cws.getD 3 0#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * Q + 8 * (Q * P.p) ≤ outLen)
    (hret : (bwenL0CardPathProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit qBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * Q) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.length = 4 + P.p ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = qBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 13#64) = 8#64 ∧ ((flagsBit >>> 8) &&& 255#64) = 1#64 ∧
      Q = qBit.toNat ∧ 1 ≤ Q ∧ Q ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 1 0#64 = qBit ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 P.n ∧ ows.getD 7 0#64 = BitVec.ofNat 64 P.p ∧
      pHiWs.length = Q ∧ pBetaWs.length = Q * P.p ∧ PoolWordsFinite P.p Q pHiWs pBetaWs ∧
      let pathPHi : Nat → Rat := fun q => f64ValRat (pHiWs.getD (q - 1) 0#64)
      let pathBeta : Nat → RVec P.p := fun q j =>
        f64ValRat (pBetaWs.getD ((q - 1) * P.p + j.val) 0#64)
      UnifiedL0CardPathCertified P lam0 Q (f64ValRat tolBit) pathPHi pathBeta ∧
      (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
        unifiedL0Obj P lam0 (pathBeta q₂) ≤
          unifiedL0Obj P lam0 (pathBeta q₁) + f64ValRat tolBit) := by
  have hpost : bwenL0CardPathPost outLen ins obs :=
    hret.2 _ (bwenL0CardPath_callSpec workLen outLen hout)
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, qBit, Q',
    hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hcwsL, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf13, hfM, hQeq, hQ1, hQle, hlam, howsL, hows0, hows1, hows6, hows7,
    hpHiL, hpBetaL, hFin, hCert, hMono⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hcEq : cws' = cws := bytes64_inj (hcws.trans hcBytes.symm)
  subst hcEq
  have hQEq : Q' = Q := by rw [hQeq, ← hc3, hQ]
  subst hQEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * Q') =
      (wb'.drop bwenOutHdrBytes).take (8 * Q') := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * Q')).take (8 * (Q' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * Q')).take (8 * (Q' * P.p)) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, qBit,
    houts, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hl0val, hcwsL, hc0, hc1, hc2, hc3, htolF, htolNN, hf13, hfM, hQeq, hQ1, hQle, hlam,
    howsL, hows0, hows1, hows6, hows7, hpHiL, hpBetaL, hFin, hCert, hMono⟩

/-- **Arena Extension 3 Theorem — Best-`M` Rashomon Global Optimality & Completeness
(`<= std3`).** -/
public theorem l0_card_topm_rashomon_sound_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hret : (bwenL0CardSolverArenaProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
      1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
      (if (flagsBit &&& 4#64) == 0#64 then
         cws.length = 4 + P.p
       else
         ∃ warmCnt : Nat,
           cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
           warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      UnifiedTopMPoolValid P lam0 mode poolM pool ∧
      (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
        suppEq β (pool.beta a) →
        pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) := by
  have hpost : bwenL0CardSolverPost outLen ins obs := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM', hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hcEq : cws' = cws := bytes64_inj (hcws.trans hcBytes.symm)
  subst hcEq
  have hMEq : poolM' = poolM := by rw [hMdef, ← hc2, hpoolM]
  subst hMEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * poolM') =
      (wb'.drop bwenOutHdrBytes).take (8 * poolM') := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hRash := unifiedL0_topm_stack_empty_rashomon_opt hInv
  exact ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, houts, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin,
    hRash.1, hRash.2.1, hRash.2.2.1, hRash.2.2.2⟩

/-- **Arena Extension 1 Theorem — Cardinality-Capped & Exact Global Optimality (`<= std3`).** -/
public theorem l0_card_global_opt_sound_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hret : (bwenL0CardSolverArenaProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
      1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
      (if (flagsBit &&& 4#64) == 0#64 then
         cws.length = 4 + P.p
       else
         ∃ warmCnt : Nat,
           cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
           warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      (poolM = 1 →
        poolLen = 1 ∧
        P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
        unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
        ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
          pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit) := by
  have hpost : bwenL0CardSolverPost outLen ins obs := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM', hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hcEq : cws' = cws := bytes64_inj (hcws.trans hcBytes.symm)
  subst hcEq
  have hMEq : poolM' = poolM := by rw [hMdef, ← hc2, hpoolM]
  subst hMEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * poolM') =
      (wb'.drop bwenOutHdrBytes).take (8 * poolM') := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, houts, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, ?_⟩
  dsimp only
  intro hM1Eq
  have hLen1 : poolLen = 1 := by omega
  rw [hM1Eq] at hInv
  exact ⟨hLen1, unifiedL0_topm_m1_global_opt hInv (by rw [decodePool_len]; exact hLen1)⟩

/-- **Arena Extension 2 Theorem — Globally-Optimal Cardinality-Capped Path (`<= std3`).** -/
public theorem l0_card_path_sound_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {Q : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hQ : Q = (cws.getD 3 0#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * Q + 8 * (Q * P.p) ≤ outLen)
    (hret : (bwenL0CardPathArenaProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit qBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * Q) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.length = 4 + P.p ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = qBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 13#64) = 8#64 ∧ ((flagsBit >>> 8) &&& 255#64) = 1#64 ∧
      Q = qBit.toNat ∧ 1 ≤ Q ∧ Q ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 1 0#64 = qBit ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 P.n ∧ ows.getD 7 0#64 = BitVec.ofNat 64 P.p ∧
      pHiWs.length = Q ∧ pBetaWs.length = Q * P.p ∧ PoolWordsFinite P.p Q pHiWs pBetaWs ∧
      let pathPHi : Nat → Rat := fun q => f64ValRat (pHiWs.getD (q - 1) 0#64)
      let pathBeta : Nat → RVec P.p := fun q j =>
        f64ValRat (pBetaWs.getD ((q - 1) * P.p + j.val) 0#64)
      UnifiedL0CardPathCertified P lam0 Q (f64ValRat tolBit) pathPHi pathBeta ∧
      (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
        unifiedL0Obj P lam0 (pathBeta q₂) ≤
          unifiedL0Obj P lam0 (pathBeta q₁) + f64ValRat tolBit) := by
  have hpost : bwenL0CardPathPost outLen ins obs := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, qBit, Q',
    hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hcwsL, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf13, hfM, hQeq, hQ1, hQle, hlam, howsL, hows0, hows1, hows6, hows7,
    hpHiL, hpBetaL, hFin, hCert, hMono⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hcEq : cws' = cws := bytes64_inj (hcws.trans hcBytes.symm)
  subst hcEq
  have hQEq : Q' = Q := by rw [hQeq, ← hc3, hQ]
  subst hQEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * Q') =
      (wb'.drop bwenOutHdrBytes).take (8 * Q') := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * Q')).take (8 * (Q' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * Q')).take (8 * (Q' * P.p)) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, qBit,
    houts, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hl0val, hcwsL, hc0, hc1, hc2, hc3, htolF, htolNN, hf13, hfM, hQeq, hQ1, hQle, hlam,
    howsL, hows0, hows1, hows6, hows7, hpHiL, hpBetaL, hFin, hCert, hMono⟩

#assert_std3 bwenL0CardSolver_callSpec
#assert_std3 bwenL0CardPath_callSpec
#assert_std3 bwenL0CardSolverArena_callSpec
#assert_std3 bwenL0CardPathArena_callSpec
#assert_std3 l0_card_topm_rashomon_sound
#assert_std3 l0_card_topm_rashomon_sound_arena
#assert_std3 l0_card_global_opt_sound
#assert_std3 l0_card_global_opt_sound_arena
#assert_std3 l0_card_path_sound
#assert_std3 l0_card_path_sound_arena

/-! ## 5. Code-Level Arena Completeness (`M = 1`, `.atMost K` & `.exact K`, Zero `hRun`) -/

/-- Closed verified 55-function QBE unit for `iv64.h` + `bwen_checker.h` +
`bwen_l0_card_solver.h` under the additive `specOr` completeness environment
`bwenL0CardCompleteEnv`. -/
@[expose] public def bwenL0CardCompleteUnit : QbeUnit :=
  ⟨Src.L0CardSolver.bwenL0CardSolverMod, bwenL0CardCompleteEnv, bwenL0CardCompleteModule_ok⟩

/-- Byte-level `hRun`-free soundness + completeness postcondition for `bwen_l0_card_solve_arena`
(`M = 1`, BOTH `.atMost K` and `.exact K`). -/
@[expose] public def bwenL0CardCompleteArenaPost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ∃ (outBs wb' : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0CardBytesWitness ins[0] ins[1] wb') ∧
      ((h : 1 < ins.size) → BwenL0CardCompletePre ins[0] ins[1] workLen → obs.rc = 1#64)

private theorem bwen_l0_card_complete_solve_arena_mem :
    Src.L0CardSolver.bwen_l0_card_solve_arena ∈ bwenL0CardCompleteUnit.mod.fns :=
  bwen_l0_card_solve_arena_mem

/-- Arch-free **`hRun`-free** completeness `QbeCallSpec` for `bwen_l0_card_solve_arena`
(`<= std3`). -/
public theorem bwenL0CardCompleteArena_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardCompleteUnit "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverDom workLen outLen)
      (bwenL0CardCompleteArenaPost workLen outLen) := by
  have hwfScr : (bwenL0CardSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.L0CardSolver.bwen_l0_card_solve_arena_body,
    bwen_l0_card_complete_solve_arena_mem, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenL0CardSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs] using hScr) hm
  subst hb0; subst hb1
  have hnw0 : p0.toNat + ins[0].length < 2 ^ 64 := by
    simpa using hNwIn (p0, ins[0]) (by simp)
  have hnw1 : p1.toNat + ins[1].length < 2 ^ 64 := by
    simpa using hNwIn (p1, ins[1]) (by simp)
  have hnws : ps.toNat + (List.replicate workLen (0 : UInt8)).length < 2 ^ 64 := by
    have := hNwScr (ps, bs) (by simp)
    simpa [hbs] using this
  unfold maxNativeArenaBytes at hlen0 hlen1 hscrLe
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  let Qpost : Post [i64] := fun rets m' =>
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(ps, bs)] (bwenL0CardSolverAbi workLen outLen).outs outs ∧
      bwenL0CardCompleteArenaPost workLen outLen ins ⟨rets.1, outs⟩
  have hwp := bwenL0CardCompleteEnv_wp_solve_arena
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega, hnw0, hnw1, hnws,
      fun rc wb' m' hwbL h01 hmOut hok hComp => by
        have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
        have houtLen : (wb'.take outLen).length = outLen := by
          rw [List.length_take, hlenW, Nat.min_eq_left hout]
        have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
            (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
              bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
          have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
          rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
          dsimp only [bytes] at hmOut ⊢
          rw [hsp, sep_rearr5_l0card] at hmOut
          exact hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenL0CardSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        exact ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun hrc _ => hok hrc,
          fun _ hpre => hComp (by rwa [List.length_replicate])⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenL0CardSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenL0CardCompleteEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Packaged `hRun`-free arena completeness `NativeProc` for `bwen_l0_card_solve_arena`. -/
@[expose] public def bwenL0CardCompleteArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardCompleteUnit
  fn := "bwen_l0_card_solve_arena"
  abi := bwenL0CardSolverAbi workLen outLen
  dom := bwenL0CardSolverDom workLen outLen
  post := bwenL0CardCompleteArenaPost workLen outLen
  spec := bwenL0CardCompleteArena_callSpec workLen outLen hout

/-- Pure `hRun`-free extraction of guaranteed `obs.rc = 1#64` + global cardinality-constrained
`tol`-optimality (`M = 1`, BOTH `.atMost K` & `.exact K`) from `bwenL0CardCompleteArenaPost`
(`<= std3`). -/
public theorem l0_card_global_opt_complete_of_arena_post (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hpost : bwenL0CardCompleteArenaPost workLen outLen ins obs)
    (hPre : BwenL0CardCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit := by
  obtain ⟨_, outBs, wb', houts, htake, hwit, hComp⟩ := hpost
  have hrc : obs.rc = 1#64 := hComp hi hPre
  obtain ⟨pws', cws, ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM, hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, _, hKLe, _, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hMEq1 : poolM = 1 := by
    rcases hPre with ⟨_, cwsP, _, _, _, _, _, _, _, _, _, _, _, hcwsP, _, _, _, _, _, _, hM1P, _⟩
    have hcEq : cws = cwsP := bytes64_inj (hcws.trans hcwsP.symm)
    rw [hMdef, ← hc2, hcEq]; exact hM1P
  subst hMEq1
  have hLen1 : poolLen = 1 := by omega
  subst hLen1
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take 8 = (wb'.drop bwenOutHdrBytes).take 8 := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) =
      (wb'.drop (bwenOutHdrBytes + 8)).take (8 * P.p) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    houts, hcws, htakeHdr ▸ hows, htakePHi ▸ (by simpa using hpHi),
    htakePBeta ▸ (by simpa using hpBeta), hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8,
    hMdef.symm, hKLe, hlam, howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL,
    by simpa using hpBetaL, hFin,
    unifiedL0_topm_m1_global_opt hInv (by rw [decodePool_len])⟩

/-- **Master `hRun`-Free Arena Completeness Theorem — Guaranteed `obs.rc = 1#64` + Global
Cardinality-Capped & Exact `tol`-Optimality (`l0_card_global_opt_complete_arena`, `M = 1`,
`<= std3`):** -/
public theorem l0_card_global_opt_complete_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hret : (bwenL0CardCompleteArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0CardCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit :=
  l0_card_global_opt_complete_of_arena_post workLen outLen hi hpBytes hdecP houtFit
    (NativeProc.post_of_returns hret) hPre

#assert_std3 bwenL0CardCompleteArena_callSpec
#assert_std3 l0_card_global_opt_complete_of_arena_post
#assert_std3 l0_card_global_opt_complete_arena

/-! ## 6. CR-3 Relaxed Arena Completeness (`M = 1`, `2·binomSum(p,K)-1`, `ρ = 0` Pure BSS) -/

/-- Closed verified 55-function QBE unit for `iv64.h` + `bwen_checker.h` +
`bwen_l0_card_solver.h` under the CR-3 relaxed completeness environment `bwenL0CardRelaxedEnv`. -/
@[expose] public def bwenL0CardRelaxedUnit : QbeUnit :=
  ⟨Src.L0CardSolver.bwenL0CardSolverMod, bwenL0CardRelaxedEnv, bwenL0CardRelaxedModule_ok⟩

/-- Byte-level `hRun`-free CR-3 relaxed soundness + completeness postcondition for
`bwen_l0_card_solve_arena` (`M = 1`, BOTH `.atMost K` and `.exact K`, Regime 1 `ρ > 0`
support-`K` AND Regime 2 `ρ = 0` Pure BSS RSC `μK > 0`). -/
@[expose] public def bwenL0CardRelaxedArenaPost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ∃ (outBs wb' : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0CardBytesWitness ins[0] ins[1] wb') ∧
      ((h : 1 < ins.size) → BwenL0CardRelaxedPre ins[0] ins[1] workLen → obs.rc = 1#64)

private theorem bwen_l0_card_relaxed_solve_arena_mem :
    Src.L0CardSolver.bwen_l0_card_solve_arena ∈ bwenL0CardRelaxedUnit.mod.fns :=
  bwen_l0_card_solve_arena_mem

/-- Arch-free **`hRun`-free** CR-3 relaxed completeness `QbeCallSpec` for
`bwen_l0_card_solve_arena` (`<= std3`). -/
public theorem bwenL0CardRelaxedArena_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardRelaxedUnit "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverDom workLen outLen)
      (bwenL0CardRelaxedArenaPost workLen outLen) := by
  have hwfScr : (bwenL0CardSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.L0CardSolver.bwen_l0_card_solve_arena_body,
    bwen_l0_card_relaxed_solve_arena_mem, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenL0CardSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs] using hScr) hm
  subst hb0; subst hb1
  have hnw0 : p0.toNat + ins[0].length < 2 ^ 64 := by
    simpa using hNwIn (p0, ins[0]) (by simp)
  have hnw1 : p1.toNat + ins[1].length < 2 ^ 64 := by
    simpa using hNwIn (p1, ins[1]) (by simp)
  have hnws : ps.toNat + (List.replicate workLen (0 : UInt8)).length < 2 ^ 64 := by
    have := hNwScr (ps, bs) (by simp)
    simpa [hbs] using this
  unfold maxNativeArenaBytes at hlen0 hlen1 hscrLe
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  let Qpost : Post [i64] := fun rets m' =>
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(ps, bs)] (bwenL0CardSolverAbi workLen outLen).outs outs ∧
      bwenL0CardRelaxedArenaPost workLen outLen ins ⟨rets.1, outs⟩
  have hwp := bwenL0CardRelaxedEnv_wp_solve_arena
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega, hnw0, hnw1, hnws,
      fun rc wb' m' hwbL h01 hmOut hok hRel => by
        have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
        have houtLen : (wb'.take outLen).length = outLen := by
          rw [List.length_take, hlenW, Nat.min_eq_left hout]
        have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
            (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
              bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
          have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
          rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
          dsimp only [bytes] at hmOut ⊢
          rw [hsp, sep_rearr5_l0card] at hmOut
          exact hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenL0CardSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        exact ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun hrc _ => hok hrc,
          fun _ hpre => hRel (by rwa [List.length_replicate])⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenL0CardSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenL0CardSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenL0CardRelaxedEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Packaged CR-3 relaxed completeness `NativeProc` for `bwen_l0_card_solve_arena`. -/
@[expose] public def bwenL0CardRelaxedArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardRelaxedUnit
  fn := "bwen_l0_card_solve_arena"
  abi := bwenL0CardSolverAbi workLen outLen
  dom := bwenL0CardSolverDom workLen outLen
  post := bwenL0CardRelaxedArenaPost workLen outLen
  spec := bwenL0CardRelaxedArena_callSpec workLen outLen hout

/-- Pure `hRun`-free extraction of guaranteed `obs.rc = 1#64` + global cardinality-constrained
`tol`-optimality (`M = 1`, BOTH `.atMost K` & `.exact K`) from `bwenL0CardRelaxedArenaPost`
(`<= std3`). -/
public theorem l0_card_global_opt_relaxed_of_arena_post (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hpost : bwenL0CardRelaxedArenaPost workLen outLen ins obs)
    (hPre : BwenL0CardRelaxedPre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit := by
  obtain ⟨_, outBs, wb', houts, htake, hwit, hRel⟩ := hpost
  have hrc : obs.rc = 1#64 := hRel hi hPre
  obtain ⟨pws', cws, ows, pHiWs, pBetaWs, P', lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM, hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, _, hKLe, _, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have hMEq1 : poolM = 1 := by
    rcases hPre with ⟨_, cwsP, _, _, _, _, _, _, _, _, _, _, _, _, hcwsP, _, _, _, _, hM1P, _⟩
    have hcEq : cws = cwsP := bytes64_inj (hcws.trans hcwsP.symm)
    rw [hMdef, ← hc2, hcEq]; exact hM1P
  subst hMEq1
  have hLen1 : poolLen = 1 := by omega
  subst hLen1
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take 8 = (wb'.drop bwenOutHdrBytes).take 8 := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) =
      (wb'.drop (bwenOutHdrBytes + 8)).take (8 * P.p) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    houts, hcws, htakeHdr ▸ hows, htakePHi ▸ (by simpa using hpHi),
    htakePBeta ▸ (by simpa using hpBeta), hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8,
    hMdef.symm, hKLe, hlam, howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL,
    by simpa using hpBetaL, hFin,
    unifiedL0_topm_m1_global_opt hInv (by rw [decodePool_len])⟩

/-- **Master CR-3 Relaxed Arena Completeness Theorem (`l0_card_global_opt_relaxed_arena`,
`M = 1`, `<= std3`):** Covers BOTH Regime 1 (`ρ > 0` support-`K`) AND Regime 2 (`ρ = 0` Pure BSS
under `RestrictedStrongConvex P K μK`), up to `P.p ≤ 16384`, `leaf_iters ≤ 2^32`, and polynomial
node budget `2 * binomSum P.p K - 1 ≤ maxNodes`! -/
public theorem l0_card_global_opt_relaxed_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hret : (bwenL0CardRelaxedArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0CardRelaxedPre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit :=
  l0_card_global_opt_relaxed_of_arena_post workLen outLen hi hpBytes hdecP houtFit
    (NativeProc.post_of_returns hret) hPre

/-- **Regime 1 Corollary — Support-`K` Polynomial-Budget Completeness (`<= std3`).** -/
public theorem l0_card_global_opt_polyK_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hret : (bwenL0CardRelaxedArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0CardPolyKPre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit :=
  l0_card_global_opt_relaxed_arena workLen outLen hout hi hpBytes hdecP houtFit hret
    (bwenL0CardPolyKPre_to_relaxed hPre)

/-- **Regime 2 Corollary — Pure BSS (`ρ = 0`) RSC Completeness (`<= std3`).** -/
public theorem l0_card_global_opt_rsc_pure_bss_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen) {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hret : (bwenL0CardRelaxedArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0CardRscPre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit :=
  l0_card_global_opt_relaxed_arena workLen outLen hout hi hpBytes hdecP houtFit hret
    (bwenL0CardRscPre_to_relaxed hPre)

#assert_std3 bwenL0CardRelaxedArena_callSpec
#assert_std3 l0_card_global_opt_relaxed_of_arena_post
#assert_std3 l0_card_global_opt_relaxed_arena
#assert_std3 l0_card_global_opt_polyK_arena
#assert_std3 l0_card_global_opt_rsc_pure_bss_arena

end LeanQbe.T.Examples.NumOpt
