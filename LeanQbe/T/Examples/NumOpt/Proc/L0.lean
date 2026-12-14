/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolver
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.RelaxedComplete
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.L0Proc`: Arch-Free Direct Verified `ℓ₀` BnB Solver `QbeUnit`, `QbeCallSpec`,
  Soundness & Global MIP Completeness

Packages the closed 53-function verified in-place `ℓ₀` Branch-and-Bound solver
(`bwen_l0_verified_solver.h`: 14 functions on top of the 39-function `iv64.h` + `bwen_checker.h`
prefix) as an arch-free `QbeUnit`, `@[interp_realization]`, and `NativeProc`
compatible with both `InterpVM` and closed x86-64 `byteSem` JIT (`LeanQbe.Attest.runExec`):
- `bwenL0VerifiedSolverUnit` / `bwenL0VerifiedSolverInterpReal`
- `bwenL0VerifiedSolver_callSpec` & `bwenL0VerifiedSolver_complete_callSpec`
- `bwenL0VerifiedSolverProc : NativeProc ...`
- **`l0_vsolv_global_opt_sound`** (`#assert_std3`): returning `1#64` directly proves that the
  returned `beta_best` in `outBs[64..64+8*p)` (`obs.outs = #[outBs]`, under `64 + 8 * P.p ≤ outLen`)
  is box-feasible and **globally `tol`-optimal** over EVERY `β ∈ [lo, hi]^p`
  (`unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ tol`)!
- **`l0_vsolv_global_opt_complete`** (`#assert_std3`): for any strongly-convex `L0L2` instance
  under `L0CompleteRegime` with `2^(P.p + 1) - 1 ≤ l0VsolvEffMaxNodes cws[1]` (hence `P.p ≤ 63` for
  64-bit `maxNodes`, and `P.p ≤ 15` under default `maxNodes = 0#64`), `tol > l0LeafFpFloor`, and
  `l0LeafIterBound ≤ l0VsolvEffLeafIters cws[2] ≤ 4096`, **`obs.rc = 1#64` IS GUARANTEED**
  together with the full global `ℓ₀`-optimality witness bound directly to `outBs`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified 53-function QBE unit for `iv64.h` + `bwen_checker.h` +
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

/-- Strengthened byte-level soundness + MIP completeness postcondition (binds `workLen`). -/
@[expose] public def bwenL0VerifiedSolverCompletePost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ∃ (outBs wb' : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0VsolvBytesWitness ins[0] ins[1] wb') ∧
      ((∃ ows : List (BitVec 64),
          bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
        (h : 1 < ins.size) → BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen → obs.rc = 1#64)

/-- `hRun`-free arena byte-level soundness + relaxed MIP completeness postcondition for
`bwen_l0_verified_solve_arena` (ZERO `hRun` hypothesis! Covers `ρ > 0`, `ρ = 0` finite-box, and
`ρ = 0` Pure-BSS RSC!). -/
@[expose] public def bwenL0VerifiedSolverArenaPost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ∃ (outBs wb' : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0VsolvBytesWitness ins[0] ins[1] wb') ∧
      ((h : 1 < ins.size) → BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen → obs.rc = 1#64)

/-! ## 3. Arch-Free `QbeCallSpec`, `NativeProc`, & Global `ℓ₀`-Optimality Soundness -/

private theorem bwen_l0_verified_solve_arena_mem :
    Src.L0VerifiedSolver.bwen_l0_verified_solve_arena ∈ bwenL0VerifiedSolverUnit.mod.fns := by
  change Src.L0VerifiedSolver.bwen_l0_verified_solve_arena ∈
    Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns
  rw [bwenL0VerifiedSolverFns_eq]
  simp [l0VerifiedSolverFns]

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

private theorem bwenL0VerifiedSolverEnv_wp_verified_solve_arena :
    ∀ xs m Q X, bwenL0VerifiedSolveArenaSpec xs m Q X →
      Func.wp bwenL0VerifiedSolverEnv
        Src.L0VerifiedSolver.bwen_l0_verified_solve_arena_body xs m Q X := by
  have hmem : Src.L0VerifiedSolver.bwen_l0_verified_solve_arena ∈
      Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns := bwen_l0_verified_solve_arena_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0VerifiedSolverModule_ok.fnsOk pre
    Src.L0VerifiedSolver.bwen_l0_verified_solve_arena post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenL0VerifiedSolverEnv_has_verified_solve_arena xs m Q X hs)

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

/-- Arch-free completeness-enabled `QbeCallSpec` for `bwen_l0_vsolv_solve_and_check_bytes`,
propagating `ArenaNoWrap` and zero-filled scratch into `bwenL0VsolvSolveAndCheckBytesSpec`! -/
public theorem bwenL0VerifiedSolver_complete_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0VerifiedSolverUnit "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverDom workLen outLen)
      (bwenL0VerifiedSolverCompletePost workLen outLen) := by
  have hwfScr : (bwenL0VerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.L0VerifiedSolver.bwen_l0_vsolv_solve_and_check_bytes_body,
    bwen_l0_vsolv_solve_and_check_bytes_mem, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenL0VerifiedSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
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
      ArenaReadsOuts m' [(ps, bs)] (bwenL0VerifiedSolverAbi workLen outLen).outs outs ∧
      bwenL0VerifiedSolverCompletePost workLen outLen ins ⟨rets.1, outs⟩
  have hwp := bwenL0VerifiedSolverEnv_wp_solve_and_check_bytes
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega, hnw0, hnws, hnw1,
      fun rc wb' m' hwbL h01 hmOut hok _ hComp => by
        have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
        have houtLen : (wb'.take outLen).length = outLen := by
          rw [List.length_take, hlenW, Nat.min_eq_left hout]
        have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
            (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
              bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
          have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
          rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
          dsimp only [bytes] at hmOut ⊢
          rw [hsp, sep_rearr5_l0] at hmOut
          exact hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenL0VerifiedSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        exact ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun hrc _ => hok hrc,
          fun hows _ hpre => hComp hows (by rw [List.length_replicate])
            (by rwa [List.length_replicate])⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenL0VerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenL0VerifiedSolverEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Arch-free `QbeCallSpec` for `bwen_l0_vsolv_solve_and_check_bytes`. -/
public theorem bwenL0VerifiedSolver_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0VerifiedSolverUnit "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverDom workLen outLen)
      (bwenL0VerifiedSolverPost outLen) := by
  obtain ⟨body, hmem, hwf, hdom, hwp⟩ :=
    bwenL0VerifiedSolver_complete_callSpec workLen outLen hout
  refine ⟨body, hmem, hwf, hdom, fun ins hD inBufs scrBufs hIn hScr hNWIn hNWScr m hm => ?_⟩
  exact wp_mono
    (fun rets m' ⟨outs, hOuts, hrc, outBs, wb', hO, hT, hW, _⟩ =>
      ⟨outs, hOuts, hrc, outBs, wb', hO, hT, hW⟩)
    (fun _ _ _ _ h => h) _ m
    (hwp ins hD inBufs scrBufs hIn hScr hNWIn hNWScr m hm)

/-- Arch-free **`hRun`-free** `QbeCallSpec` for `bwen_l0_verified_solve_arena`! -/
public theorem bwenL0VerifiedSolverArena_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0VerifiedSolverUnit "bwen_l0_verified_solve_arena"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverDom workLen outLen)
      (bwenL0VerifiedSolverArenaPost workLen outLen) := by
  have hwfScr : (bwenL0VerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.L0VerifiedSolver.bwen_l0_verified_solve_arena_body,
    bwen_l0_verified_solve_arena_mem, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenL0VerifiedSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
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
      ArenaReadsOuts m' [(ps, bs)] (bwenL0VerifiedSolverAbi workLen outLen).outs outs ∧
      bwenL0VerifiedSolverArenaPost workLen outLen ins ⟨rets.1, outs⟩
  have hwp := bwenL0VerifiedSolverEnv_wp_verified_solve_arena
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega, hnw0, hnws, hnw1,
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
          rw [hsp, sep_rearr5_l0] at hmOut
          exact hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenL0VerifiedSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        exact ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun hrc _ => hok hrc,
          fun _ hpre => hComp (by rwa [List.length_replicate])⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenL0VerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenL0VerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenL0VerifiedSolverEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Packaged `hRun`-free arena `NativeProc` for `bwen_l0_verified_solve_arena`. -/
@[expose] public def bwenL0VerifiedSolverArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0VerifiedSolverUnit
  fn := "bwen_l0_verified_solve_arena"
  abi := bwenL0VerifiedSolverAbi workLen outLen
  dom := bwenL0VerifiedSolverDom workLen outLen
  post := bwenL0VerifiedSolverArenaPost workLen outLen
  spec := bwenL0VerifiedSolverArena_callSpec workLen outLen hout

/-- Packaged `NativeProc` for the direct verified in-place `ℓ₀` BnB solver. -/
@[expose] public def bwenL0VerifiedSolverProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0VerifiedSolverUnit
  fn := "bwen_l0_vsolv_solve_and_check_bytes"
  abi := bwenL0VerifiedSolverAbi workLen outLen
  dom := bwenL0VerifiedSolverDom workLen outLen
  post := bwenL0VerifiedSolverPost outLen
  spec := bwenL0VerifiedSolver_callSpec workLen outLen hout

private theorem bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- **Master Direct Verified `ℓ₀` BnB Global Optimality Soundness Theorem (`<= std3`):**
Whenever `(bwenL0VerifiedSolverProc workLen outLen hout).Returns ins obs` with `obs.rc = 1#64` and
`bwenOutHdrBytes + 8 * P.p ≤ outLen`, the decoded `cfg` words `cws` bind `tolBit = cws[0]` and
`lam0 j = cws[3 + j]`, the certified output header `ows` (`outBs.take 64`) binds `ows[0] = 1#64`
and `pHiBit = ows[2]`, and the returned `beta_best` in `outBs[64..64+8*p)` (`obs.outs = #[outBs]`)
is box-feasible and **globally `tol`-optimal** over EVERY box-feasible `β ∈ [lo, hi]^p`:
`unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit`! -/
public theorem l0_vsolv_global_opt_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverProc workLen outLen hout).Returns ins obs)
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit := by
  have hpost : bwenL0VerifiedSolverPost outLen ins obs :=
    hret.2 _ (bwenL0VerifiedSolver_callSpec workLen outLen hout)
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws', cws, ows, betaWs, P', lam0, tolBit, pHiBit,
    hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨outBs, cws, ows, betaWs, lam0, tolBit, pHiBit,
    houts, hcws, htakeHdr ▸ hows, htakeBeta ▸ hbeta, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩

/-- **Master Direct Verified `ℓ₀` BnB Code-Level Global MIP Completeness Theorem (`<= std3`):**
For any strongly-convex `L0L2` instance under `L0CompleteRegime` with sufficient work slab
(`bwenL0VsolvWorkBytes P.n P.p ≤ workLen`, `workLen % 8 = 0`), node budget
`2^(P.p + 1) - 1 ≤ l0VsolvEffMaxNodes cws[1]` (note: requires `P.p ≤ 63` for 64-bit `maxNodes`,
and `P.p ≤ 15` under default `maxNodes = 0#64`, i.e., `65536` nodes), tolerance
`l0LeafFpFloor R M_lam0 < tol`, and leaf CCD sweep cap
`l0LeafIterBound R M_lam0 tol ≤ l0VsolvEffLeafIters cws[2] ≤ 4096`, whenever
`(bwenL0VerifiedSolverProc workLen outLen hout).Returns ins obs` with
`bwenOutHdrBytes + 8 * P.p ≤ outLen` and the solver header witness `hRun` (ruling out host buffer
misalignment), **`obs.rc = 1#64` IS GUARANTEED** together with the full global `ℓ₀`-optimality
witness bound directly to `outBs` (`obs.outs = #[outBs]`) over all `2^p` supports! -/
public theorem l0_vsolv_global_opt_complete (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverProc workLen outLen hout).Returns ins obs)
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit := by
  have hpost : bwenL0VerifiedSolverCompletePost workLen outLen ins obs :=
    hret.2 _ (bwenL0VerifiedSolver_complete_callSpec workLen outLen hout)
  obtain ⟨_, outBs, wb', houts, houtEq, _, hComp⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hrc : obs.rc = 1#64 := hComp ⟨ows, htakeHdr ▸ hows, hne0⟩ hi (Or.inl hPre)
  exact ⟨hrc, l0_vsolv_global_opt_sound workLen outLen hout hi hpBytes hdecP houtFit hret hrc⟩

/-- Pure `hRun`-free extraction of global `ℓ₀`-optimality & relaxed completeness from
`bwenL0VerifiedSolverArenaPost` (covers `ρ > 0`, `ρ = 0` finite-box `O(1/K)`, and `ρ = 0` Pure BSS
RSC `O(log(1/tol))`!). -/
public theorem l0_vsolv_global_opt_relaxed_of_arena_post (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hpost : bwenL0VerifiedSolverArenaPost workLen outLen ins obs)
    (hPre : BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen) :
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
  obtain ⟨_, outBs, wb', houts, htake, hwit, hComp⟩ := hpost
  have hrc : obs.rc = 1#64 := hComp hi hPre
  obtain ⟨pws', cws, ows, betaWs, P', lam0, tolBit, pHiBit,
    hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨hrc, outBs, cws, ows, betaWs, lam0, tolBit, pHiBit,
    houts, hcws, htakeHdr ▸ hows, htakeBeta ▸ hbeta, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩

/-- Pure `hRun`-free extraction of global `ℓ₀`-optimality & completeness from
`bwenL0VerifiedSolverArenaPost` (original `ρ > 0` corollary). -/
public theorem l0_vsolv_global_opt_complete_of_arena_post (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hpost : bwenL0VerifiedSolverArenaPost workLen outLen ins obs)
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
  l0_vsolv_global_opt_relaxed_of_arena_post workLen outLen hi hpBytes hdecP houtFit hpost
    (Or.inl hPre)

/-- **Master `hRun`-Free Direct Verified `ℓ₀` BnB Code-Level Global MIP Completeness Theorem
(`l0_vsolv_global_opt_complete_arena`, `<= std3`):**
Proved directly on `(bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs` with
**ZERO `hRun` hypothesis**! -/
public theorem l0_vsolv_global_opt_complete_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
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
  l0_vsolv_global_opt_complete_of_arena_post workLen outLen hi hpBytes hdecP houtFit
    (NativeProc.post_of_returns hret) hPre

/-- **Master Arena Verified `ℓ₀` BnB Global Optimality Soundness Theorem (`<= std3`):** -/
public theorem l0_vsolv_global_opt_sound_arena (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit := by
  obtain ⟨_, outBs, wb', houts, htake, hwit, _⟩ := NativeProc.post_of_returns hret
  obtain ⟨pws', cws, ows, betaWs, P', lam0, tolBit, pHiBit,
    hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩ := hwit hrc hi
  have hpEq : pws' = pws := bytes64_inj (hpws.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdec
  subst hdec
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨outBs, cws, ows, betaWs, lam0, tolBit, pHiBit,
    houts, hcws, htakeHdr ▸ hows, htakeBeta ▸ hbeta, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩

/-! ## 4. Relaxed Completeness (`ρ = 0` Finite-Box, `ρ = 0` RSC, & Coercive Unbounded `[-∞, +∞]`) -/

/-- **Unified Relaxed `hRun`-Free Arena Global `ℓ₀` Completeness Theorem (`<= std3`):**
Guarantees `obs.rc = 1#64` and exact global `ℓ₀`-optimality across ALL 3 finite-box regimes
(`ρ > 0`, `ρ = 0` finite-box `O(1/K)`, and `ρ = 0` Pure BSS RSC `O(log(1/tol))`)! -/
public theorem l0_vsolv_global_opt_relaxed_complete_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧ bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      L0ValidProb P lam0 ∧ cws.length = 3 + P.p ∧ cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧ betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
      ∀ β : RVec P.p, P.BoxFeas β →
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_relaxed_of_arena_post workLen outLen hi hpBytes hdecP houtFit
    (NativeProc.post_of_returns hret) hPre

/-- **Regime (a): `ρ = 0` Finite-Box `O(1/K)` `hRun`-Free Arena Completeness (`<= std3`):** -/
public theorem l0_vsolv_global_opt_rho0_box_complete_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0VsolvRho0BoxCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧ bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      L0ValidProb P lam0 ∧ cws.length = 3 + P.p ∧ cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧ betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
      ∀ β : RVec P.p, P.BoxFeas β →
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_relaxed_complete_arena workLen outLen hout hi hpBytes hdecP houtFit hret
    (Or.inr (Or.inl hPre))

/-- **Regime (b): `ρ = 0` Pure BSS RSC `O(log(1/tol))` `hRun`-Free Arena Completeness
(`<= std3`):** -/
public theorem l0_vsolv_global_opt_rsc_complete_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0VsolvRscCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧ bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      L0ValidProb P lam0 ∧ cws.length = 3 + P.p ∧ cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧ betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
      ∀ β : RVec P.p, P.BoxFeas β →
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_relaxed_complete_arena workLen outLen hout hi hpBytes hdecP houtFit hret
    (Or.inr (Or.inr hPre))

/-- Pure `hRun`-free extraction of universal `[ArchimedeanField R]` global exact `ℓ₀`-optimality
from `bwenL0VerifiedSolverArenaPost` across ALL 3 relaxed finite-box regimes! -/
public theorem l0_vsolv_global_opt_archimedean_of_arena_post (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hpost : bwenL0VerifiedSolverArenaPost workLen outLen ins obs)
    (hPre : BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      cws.length = 3 + P.p ∧
      cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧
      betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
        L.toBwenProblem.BoxFeasR βR ∧
        L.objR βR ≤ ofRat (f64ValRat pHiBit) ∧
        ∀ β' : Fin P.p → R, L.toBwenProblem.BoxFeasR β' →
          L.objR βR - L.objR β' ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨hrc, outBs, cws, ows, betaWs, lam0, tolBit, pHiBit,
    houts, hcws, hows, hbb, hl0, hcwsLen, htolEq, htolF, htolNN, hlam,
    howsLen, hows0, hows2, hpHiF, hbl, hfin, hbox, hobj, hglob⟩ :=
    l0_vsolv_global_opt_relaxed_of_arena_post workLen outLen hi hpBytes hdecP houtFit hpost hPre
  refine ⟨hrc, outBs, cws, ows, betaWs, lam0, hl0, tolBit, pHiBit,
    houts, hcws, hows, hbb, hcwsLen, htolEq, htolF, htolNN, hlam,
    howsLen, hows0, hows2, hpHiF, hbl, hfin, fun {R} _ => ?_⟩
  let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hboxL : L.BoxFeas β_best :=
    (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv _).mpr hbox
  refine ⟨(L.toBwenProblem.boxFeasR_ofRat_iff β_best).mpr hboxL,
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

/-- **Regime (c): Finite Coercive Box `[-B, B]^p ⊆ [lo, hi]^p` Certifying Unconstrained
(`[-∞, +∞]^p`) Archimedean Global Exact `ℓ₀`-Optimality from `bwenL0VerifiedSolverArenaPost`
(`<= std3`):**
Running on a finite coercive sublevel box `[-B, B]^p ⊆ [lo, hi]^p` (`L2`, `L1` at `ρ = 0`, or
Pure-BSS `RSC` at `ρ = 0`) guarantees `obs.rc = 1#64` AND **UNCONSTRAINED `[-∞, +∞]^p` global exact
`ℓ₀`-optimality over EVERY `β' : Fin P.p → R`** in ANY `[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`)!
-/
public theorem l0_vsolv_global_opt_coercive_unbounded_of_arena_post (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p} {B : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hpost : bwenL0VerifiedSolverArenaPost workLen outLen ins obs)
    (hPre : BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen)
    (hCoerc : ∀ (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0),
      L0CoerciveBox (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) B) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      cws.length = 3 + P.p ∧
      cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧
      betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
        L.toBwenProblem.BoxFeasR βR ∧
        L.objR βR ≤ ofRat (f64ValRat pHiBit) ∧
        ∀ β' : Fin P.p → R, L.objR βR - L.objR β' ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨hrc, outBs, cws, ows, betaWs, lam0, hl0, tolBit, pHiBit,
    houts, hcws, hows, hbb, hcwsLen, htolEq, htolF, htolNN, hlam,
    howsLen, hows0, hows2, hpHiF, hbl, hfin, hArch⟩ :=
    l0_vsolv_global_opt_archimedean_of_arena_post.{u} workLen outLen hi hpBytes hdecP
      hlo hhi hcurv houtFit hpost hPre
  refine ⟨hrc, outBs, cws, ows, betaWs, lam0, hl0, tolBit, pHiBit,
    houts, hcws, hows, hbb, hcwsLen, htolEq, htolF, htolNN, hlam,
    howsLen, hows0, hows2, hpHiF, hbl, hfin, fun {R} _ => ?_⟩
  have ⟨hFeas, hObj, hBoxOpt⟩ := hArch (R := R)
  exact ⟨hFeas, hObj, l0_coercive_unbounded_opt_R
    (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv)
    (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) (hCoerc lam0 hl0) hBoxOpt⟩

/-- **Regime (c): Finite Coercive Box `[-B, B]^p ⊆ [lo, hi]^p` Certifying Unconstrained
(`[-∞, +∞]^p`) `hRun`-Free Arena Global Exact `ℓ₀`-Optimality Theorem (`<= std3`):** -/
public theorem l0_vsolv_global_opt_coercive_unbounded_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p} {B : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hret : (bwenL0VerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hPre : BwenL0VsolvRelaxedCompletePre ins[0] ins[1] workLen)
    (hCoerc : ∀ (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0),
      L0CoerciveBox (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) B) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧ bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      cws.length = 3 + P.p ∧ cws.getD 0 0#64 = tolBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 2 0#64 = pHiBit ∧
      f64IsFinite pHiBit = true ∧ betaWs.length = P.p ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let L := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
        L.toBwenProblem.BoxFeasR βR ∧ L.objR βR ≤ ofRat (f64ValRat pHiBit) ∧
        ∀ β' : Fin P.p → R, L.objR βR - L.objR β' ≤ ofRat (f64ValRat tolBit) :=
  l0_vsolv_global_opt_coercive_unbounded_of_arena_post.{u} workLen outLen hi hpBytes hdecP
    hlo hhi hcurv houtFit (NativeProc.post_of_returns hret) hPre hCoerc

#assert_std3 bwenL0VerifiedSolver_complete_callSpec
#assert_std3 bwenL0VerifiedSolver_callSpec
#assert_std3 bwenL0VerifiedSolverArena_callSpec
#assert_std3 l0_vsolv_global_opt_sound
#assert_std3 l0_vsolv_global_opt_sound_arena
#assert_std3 l0_vsolv_global_opt_complete
#assert_std3 l0_vsolv_global_opt_complete_arena
#assert_std3 l0_vsolv_global_opt_relaxed_complete_arena
#assert_std3 l0_vsolv_global_opt_rho0_box_complete_arena
#assert_std3 l0_vsolv_global_opt_rsc_complete_arena
#assert_std3 l0_vsolv_global_opt_archimedean_of_arena_post
#assert_std3 l0_vsolv_global_opt_coercive_unbounded_of_arena_post
#assert_std3 l0_vsolv_global_opt_coercive_unbounded_arena

end LeanQbe.T.Examples.NumOpt
