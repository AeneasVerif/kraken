/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Claims
public import LeanQbe.T.Examples.NumOpt.Amd64.Checker
public import LeanQbe.T.Examples.NumOpt.Amd64.CscChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public import LeanQbe.T.Examples.NumOpt.Amd64.DualGap
public import LeanQbe.T.Examples.NumOpt.Amd64.Tier2Conv
public import LeanQbe.T.Examples.NumOpt.Amd64.Coercive
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Solver
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.SupportRecovery
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Amd64.Claims`: Unified Universal Omnisemantic `Wp` x86-64 Presentation Facade (`<= std3`)

Single-entry presentation module for EVERY closed host-free x86-64 `byteSem` machine-code theorem
in `NumOpt` (`0` `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`):

1. **Thirteen Closed x86-64 `CodeImage` Realizations (`Realization byteSem`)**:
   - `checkerReal` (`bwenCheckerImg`, `39` fns)
   - `cscCheckerReal` (`bwenCscCheckerImg`, `33` fns)
   - `dualShardReal` (`bwenDualShardImg`, `44` fns, `3` exports: worker / reduce / single)
   - `dualShardAvx512Real` (`bwenDualShardAvx512Img`, `48` fns, EVEX-512 `v8f64`)
   - `solverReal` (`bwenVerifiedSolverImg`, `58` fns, exporting `bwen_verified_solve_arena`)
   - `l0SolverReal` (`bwenL0VerifiedSolverImg`, `55` fns, exporting `bwen_l0_verified_solve_arena`)
   - `l0CardSolverReal` (`bwenL0CardSolverImg`, `55` fns, exporting `bwen_l0_card_*_arena`)
   - `l0CardCheckerReal` (`bwenL0CardCheckerImg`, `57` fns, `L0C1` + `EL0PS` + OBBT + sharding)
   - `l0CardCheckerAvx512Real` (`bwenL0CardCheckerAvx512Img`, `59` fns, EVEX-512 `L0C1` + sharding)
   - `pwqCheckerReal` (`bwenPwqL0CheckerImg`, `36` fns, `PWC1` piecewise-quadratic checker)
   - `spectralCondReal` (`bwenSpectralCondImg`, `40` fns, `2` exports, `SPC1`/`SPC2`)
   - `rashomonUqReal` (`bwenRashomonUqImg`, `24` fns, `RUQ1` `EBIC_γ` + Boltzmann + tail mass)
   - `varProShiftReal` (`bwenVarProShiftImg`, `21` fns, opt-in `SHF1` 1D wavelength-shift applier)
2. **Primary Universal Omnisemantic Total `Wp` (`img.Spec byteSem` + Unfolded
   `Eventually (byteStep1 img baseAddr)`) over EVERY `[ArchimedeanField R]`**:
   - **Convex Solver (`bwenVerifiedSolverImg`)**:
     `solver_wp_certified_archimedean` (Tier-1 `BWEN` halting + `rax = 1#64` +
     `[ArchimedeanField R]` `tol`-optimality + sharp primal distance `ρMin * ‖βR - β*‖₂² ≤ 2 * tol`
     + Gap-Safe `screen[p]` soundness), `solver_tier2_wp_certified_archimedean` (Tier-2
     `ELITIST_L12`/`GROUP_SGL`/mixes), `solver_coercive_enet_wp_archimedean` &
     `solver_coercive_lasso_wp_archimedean` (finite coercive box `[-M_sub, M_sub]^p ⊆ [lo, hi]^p`
     certifying unconstrained `[-∞, +∞]^p` `[ArchimedeanField R]` optimality).
   - **Exact `L0` Solver (`CR-2`, `bwenL0VerifiedSolverImg`)**:
     `l0_wp_global_opt_archimedean`, `l0_wp_rho0_box_archimedean`, `l0_wp_rsc_archimedean`, and
     `l0_wp_coercive_unbounded_archimedean`.
   - **Exact `L0Card` Solver (`CR-3`, `bwenL0CardSolverImg`, `p ≤ 16,384` & Pure BSS `ρ = 0`)**:
     `l0_card_wp_relaxed_archimedean`, `l0_card_wp_global_opt_archimedean`,
     `l0_card_wp_unbounded_l2_coercive_archimedean`, and
     `l0_card_wp_unbounded_rsc_pure_bss_archimedean`.
   - **Verified Checkers (`bwenCheckerImg`, `bwenCscCheckerImg`, `bwenDualShardImg`,
     `bwenDualShardAvx512Img`, `bwenL0CardCheckerImg`, `bwenL0CardCheckerAvx512Img`)**:
     universal `Eventually (byteStep1 img baseAddr)` `Wp` proving every conforming execution halts
     cleanly at `pc = ra` without fault AND whenever `rax = 1#64`, the decoded solution / Top-`M`
     Rashomon pool is globally `tol`-optimal over EVERY `[ArchimedeanField R]`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.Claims

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Amd64
open LeanQbe.T.Examples.NumOpt.Amd64.Convex
open LeanQbe.T.Examples.NumOpt.Amd64.Csc
open LeanQbe.T.Examples.NumOpt.Amd64.DualShard
open LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
open LeanQbe.T.Examples.NumOpt.Amd64.L0
open LeanQbe.T.Examples.NumOpt.Amd64.L0Card
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Closed x86-64 `byteSem` Realizations (13 `CodeImage`s; `pwqCheckerReal` in §11) -/

public noncomputable abbrev checkerReal := Checker.bwenCheckerReal
public noncomputable abbrev cscCheckerReal := CscChecker.bwenCscCheckerReal
public noncomputable abbrev dualShardReal := DualShard.bwenDualShardReal
public noncomputable abbrev dualShardAvx512Real := DualShardAvx512.bwenDualShardAvx512Real
public noncomputable abbrev solverReal := Solver.bwenVerifiedSolverReal
public noncomputable abbrev solverScreenReal := Solver.bwenVerifiedSolverScreenReal
public noncomputable abbrev dualGapReal := DualGap.bwenDualGapX64Real
public noncomputable abbrev tier2Real := Tier2Conv.bwenVerifiedSolverTier2Real
public noncomputable abbrev tier2DualGapReal := Tier2Conv.bwenTier2DualGapX64Real
public noncomputable abbrev l0SolverReal := L0Solver.bwenL0VerifiedSolverReal
public noncomputable abbrev l0CardSolverReal := L0CardSolver.bwenL0CardSolverReal
public noncomputable abbrev l0CardCompleteReal := L0CardSolver.bwenL0CardCompleteReal
public noncomputable abbrev l0CardRelaxedReal := L0CardSolver.bwenL0CardRelaxedReal
public noncomputable abbrev l0CardCheckerReal := L0CardChecker.bwenL0CardCheckerReal
public noncomputable abbrev l0CardCheckerAvx512Real :=
  L0CardCheckerAvx512.bwenL0CardCheckerAvx512Real
public noncomputable abbrev spectralCondReal := SpectralCond.bwenSpectralCondReal
public noncomputable abbrev rashomonUqReal := RashomonUq.bwenRuqReal
public noncomputable abbrev varProShiftReal := VarProShift.bwenVarProShiftReal

/-! ## 2. Total Termination & `hRun`-Free Machine-Code Certification (`<= std3`) -/

public abbrev checker_total_returns := @Checker.bwenCheckerX64_total_returns
public abbrev checker_out_total_returns := @Checker.bwenCheckerOutX64_total_returns
public abbrev csc_checker_total_returns := @CscChecker.bwenCscCheckerX64_total_returns
public abbrev csc_checker_out_total_returns :=
  @CscChecker.bwenCscCheckerOutX64_total_returns
public abbrev solver_total_returns := @Solver.bwenVerifiedSolverX64_total_returns
public abbrev solver_total_certified_termination :=
  @DualGap.bwenVerifiedSolverX64_total_certified_termination
public abbrev solver_total_certified_archimedean :=
  @DualGap.bwenVerifiedSolverX64_total_certified_archimedean
public abbrev solver_tier2_total_convergence :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_convergence
public abbrev solver_tier2_total_primal_dist_sq_le :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_primal_dist_sq_le
public abbrev solver_tier2_total_certified_termination :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_certified_termination
public abbrev solver_tier2_total_certified_archimedean :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_total_certified_archimedean
public abbrev solver_coercive_enet_total :=
  @Coercive.bwenVerifiedSolverX64_coercive_enet_total
public abbrev solver_coercive_lasso_total :=
  @Coercive.bwenVerifiedSolverX64_coercive_lasso_total
public abbrev solver_coercive_enet_archimedean_primal_dist :=
  @Coercive.bwenVerifiedSolverX64_coercive_enet_archimedean_primal_dist
public abbrev l0_total_global_opt := @L0Solver.bwenL0VerifiedSolverX64_total_global_opt
public abbrev l0_total_archimedean_global_opt :=
  @L0Solver.bwenL0VerifiedSolverX64_total_archimedean_global_opt
public abbrev l0_card_solver_total_returns :=
  @L0CardSolver.bwenL0CardSolverX64_total_returns
public abbrev l0_card_path_total_returns :=
  @L0CardSolver.bwenL0CardPathX64_total_returns
public abbrev l0_card_total_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_total_global_opt
public abbrev l0_card_total_archimedean_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_total_archimedean_global_opt
public abbrev l0_card_total_relaxed_archimedean_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_total_relaxed_archimedean_global_opt

/-! ## 3. Direct x86-64 `byteSem` → `[ArchimedeanField R]` & Primal Distance (`<= std3`) -/

public abbrev checker_unified_dual_sphere := @Checker.bwenCheckerX64_unified_dual_sphere
public abbrev checker_archimedean_opt := @Checker.bwenCheckerX64_archimedean_opt
public abbrev checker_primal_dist_sq_le := @Checker.bwenCheckerX64_primal_dist_sq_le
public abbrev checker_screen_sound := @Checker.bwenCheckerX64_screen_sound
public abbrev checker_screen_archimedean := @Checker.bwenCheckerX64_screen_archimedean
public abbrev csc_checker_archimedean_opt := @CscChecker.bwenCscCheckerX64_archimedean_opt
public abbrev csc_checker_primal_dist_sq_le :=
  @CscChecker.bwenCscCheckerX64_primal_dist_sq_le
public abbrev solver_archimedean_opt := @Solver.bwenVerifiedSolverX64_archimedean_opt
public abbrev solver_primal_dist_sq_le := @Solver.bwenVerifiedSolverX64_primal_dist_sq_le
public abbrev solver_screen_sound := @Solver.bwenVerifiedSolverX64_screen_sound
public abbrev solver_screen_archimedean := @Solver.bwenVerifiedSolverX64_screen_archimedean
public abbrev solver_code_convergence_arena :=
  @Solver.bwenVerifiedSolverX64_code_convergence_arena
public abbrev solver_rho0_convergence_arena :=
  @Solver.bwenVerifiedSolverX64_rho0_convergence_arena
public abbrev solver_dual_gap_termination_arena :=
  @DualGap.bwenVerifiedSolverX64_dual_gap_termination_arena
public abbrev solver_tier2_block_convergence_arena :=
  @Tier2Conv.bwenVerifiedSolverX64_tier2_block_convergence_arena
public abbrev l0_global_opt_complete_arena :=
  @L0Solver.bwenL0VerifiedSolverX64_global_opt_complete_arena
public abbrev l0_archimedean_global_opt :=
  @L0Solver.bwenL0VerifiedSolverX64_archimedean_global_opt
public abbrev l0_card_global_opt_complete_arena :=
  @L0CardSolver.bwenL0CardSolverX64_global_opt_complete_arena
public abbrev l0_card_archimedean_topm_rashomon :=
  @L0CardSolver.bwenL0CardSolverX64_archimedean_topm_rashomon
public abbrev l0_card_archimedean_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_archimedean_global_opt
public abbrev l0c1_checker_rashomon_sound :=
  @L0CardChecker.bwenL0CardCheckerX64_rashomon_sound
public abbrev l0c1_checker_global_opt_sound :=
  @L0CardChecker.bwenL0CardCheckerX64_global_opt_sound
public abbrev l0c1_checker_min_effect_rashomon_sound :=
  @L0CardChecker.bwenL0CardCheckerX64_min_effect_rashomon_sound
public abbrev l0c1_checker_avx512_rashomon_sound :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_rashomon_sound
public abbrev l0c1_checker_avx512_global_opt_sound :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_global_opt_sound
public abbrev l0c1_checker_avx512_min_effect_rashomon_sound :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_min_effect_rashomon_sound

/-! ## 4. Generic Omnisemantic `CodeImage.Spec byteSem` & `Eventually byteStep1` Combinators -/

private theorem effectsAll_mono (eff : Effects) {P Q : MachineState → Prop}
    (h : ∀ s, P s → Q s) (hall : eff.All P) : eff.All Q := by
  induction eff with
  | done _ => exact h _ hall
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hall
  | undefined _ ih => exact fun v => ih v (hall v)
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall

private theorem effectsAll_and_reach (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : eff.All (fun st' => P st' ∧ x64EffectsReach st' eff) := by
  induction eff with
  | done _ => exact ⟨hall, rfl⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hall
  | undefined _ ih =>
    exact fun v => effectsAll_mono _ (fun _ ⟨hp, hr⟩ => ⟨hp, ⟨v, hr⟩⟩) (ih v (hall v))
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall

private theorem eventually_map {step1 : MachineState → (MachineState → Prop) → Prop}
    {P Q : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually step1 P st₀) (h : ∀ st, P st → Q st) :
    Eventually step1 Q st₀ :=
  eventually_weaken _ _ _ _ h hev

private theorem spec_map {img : CodeImage} {dom : NativeDom} {fn : Sym} {abi : NativeAbi}
    {P Q : NativePost} (hspec : img.Spec byteSem dom fn abi P)
    (himpl : ∀ ins obs, dom ins = true → P ins obs → Q ins obs) :
    img.Spec byteSem dom fn abi Q :=
  CodeImage.Spec.mono himpl hspec

private theorem steps_snoc {E S : Type} {stepRel : E → S → S → Prop} {e : E}
    {a b c : S} (h1 : Steps stepRel e a b) (h2 : stepRel e b c) :
    Steps stepRel e a c := by
  induction h1 with
  | refl _ => exact .step h2 (.refl c)
  | step hs _ ih => exact .step hs (ih h2)

private theorem eventually_byteStep1_conj_core {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P Q : MachineState → Prop} {st₀ : MachineState}
    (hevQ : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ Q st) st₀) :
    ∀ {st : MachineState},
      Eventually (byteStep1 img baseAddr) (fun st' => st'.pc = ra ∧ P st') st →
      ByteSteps img baseAddr st₀ st →
      Eventually (byteStep1 img baseAddr) (fun st' => st'.pc = ra ∧ P st' ∧ Q st') st := by
  intro st hevP hsteps
  induction hevP with
  | done s hp =>
    exact .done s ⟨hp.1, hp.2, byte_eventually_sound_at_ra hra hevQ hsteps hp.1⟩
  | step s R hs _ ih =>
    exact .step s (fun st' => R st' ∧ byteStepRel img baseAddr s st')
      (effectsAll_and_reach (stepB img baseAddr s .done) hs)
      (fun st' ⟨hr, hrel⟩ => ih st' hr (steps_snoc hsteps hrel))

/-- Conjoin two omnisemantic `Eventually (byteStep1 img baseAddr)` properties at an out-of-image
return address `ra` (`<= std3`). -/
public theorem eventually_byteStep1_conj_at_ra {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P Q : MachineState → Prop} {st₀ : MachineState}
    (hevP : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hevQ : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ Q st) st₀) :
    Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st ∧ Q st) st₀ :=
  eventually_byteStep1_conj_core hra hevQ hevP (.refl st₀)

/-- Conjoin two `CodeImage.Spec byteSem` specifications on the same `(img, dom, fn, abi)` into a
single `CodeImage.Spec byteSem` carrying `P₁ ∧ P₂` (`<= std3`). -/
public theorem spec_byteSem_conj {img : CodeImage} {dom : NativeDom} {fn : Sym}
    {abi : NativeAbi} {P₁ P₂ : NativePost}
    (h₁ : img.Spec byteSem dom fn abi P₁) (h₂ : img.Spec byteSem dom fn abi P₂) :
    img.Spec byteSem dom fn abi (fun ins obs => P₁ ins obs ∧ P₂ ins obs) := by
  rcases h₁.2.2 with ⟨hsz, b₁, hle₁, hM, hce, hcall₁⟩
  rcases h₂.2.2 with ⟨_, b₂, hle₂, _, _, hcall₂⟩
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  by_cases hle12 : b₁ ≤ b₂
  · refine ⟨hsz, b₂, hle₂, hM, hce,
      fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf₂ => ?_⟩
    obtain ⟨R₁, hconf₁⟩ := hconf₂.shrink_bound hle12 (Nat.lt_of_le_of_lt hle₂ hM)
    have hev₂ := hcall₂ baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf₂
    have hev₁ : Eventually (byteStep1 img baseAddr)
        (fun st => st.pc = ra ∧ ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
          P₁ ins ⟨st.data.regs.get64 .rax, outs⟩)
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_map
        (hcall₁ baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R₁ hconf₁)
        (fun _ hr => ⟨hr.1, hr.2.2.2.1⟩)
    have hev₂' : Eventually (byteStep1 img baseAddr)
        (fun st => st.pc = ra ∧
          x64Machine.abi.calleeSavedOk s st.data ∧
          x64Machine.abi.spRestored s st.data ∧
          (∃ outs : NativeOutputs,
            ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
            P₂ ins ⟨st.data.regs.get64 .rax, outs⟩) ∧
          ∃ m', st.data.dmem =⋆ Eq m' ⋆ x64Machine.abi.exitFrame s b₂ ⋆ R)
        ⟨s, baseAddr + Int64.ofNat off⟩ := hev₂
    refine eventually_map
      (eventually_byteStep1_conj_at_ra hconf₂.ra_outside hev₂' hev₁) ?_
    rintro st ⟨hpc, ⟨hcal, hsp, ⟨outs₂, hro₂, hp₂⟩, hmem⟩, ⟨outs₁, hro₁, hp₁⟩⟩
    have heq : outs₁ = outs₂ := hro₁.unique hro₂
    rw [heq] at hp₁
    exact ⟨hpc, hcal, hsp, ⟨outs₂, hro₂, hp₁, hp₂⟩, hmem⟩
  · have hle21 : b₂ ≤ b₁ := by omega
    refine ⟨hsz, b₁, hle₁, hM, hce,
      fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf₁ => ?_⟩
    obtain ⟨R₂, hconf₂⟩ := hconf₁.shrink_bound hle21 (Nat.lt_of_le_of_lt hle₁ hM)
    have hev₁ := hcall₁ baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf₁
    have hev₂ : Eventually (byteStep1 img baseAddr)
        (fun st => st.pc = ra ∧ ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
          P₂ ins ⟨st.data.regs.get64 .rax, outs⟩)
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_map
        (hcall₂ baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R₂ hconf₂)
        (fun _ hr => ⟨hr.1, hr.2.2.2.1⟩)
    have hev₁' : Eventually (byteStep1 img baseAddr)
        (fun st => st.pc = ra ∧
          x64Machine.abi.calleeSavedOk s st.data ∧
          x64Machine.abi.spRestored s st.data ∧
          (∃ outs : NativeOutputs,
            ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
            P₁ ins ⟨st.data.regs.get64 .rax, outs⟩) ∧
          ∃ m', st.data.dmem =⋆ Eq m' ⋆ x64Machine.abi.exitFrame s b₁ ⋆ R)
        ⟨s, baseAddr + Int64.ofNat off⟩ := hev₁
    refine eventually_map
      (eventually_byteStep1_conj_at_ra hconf₁.ra_outside hev₁' hev₂) ?_
    rintro st ⟨hpc, ⟨hcal, hsp, ⟨outs₁, hro₁, hp₁⟩, hmem⟩, ⟨outs₂, hro₂, hp₂⟩⟩
    have heq : outs₂ = outs₁ := hro₂.unique hro₁
    rw [heq] at hp₂
    exact ⟨hpc, hcal, hsp, ⟨outs₁, hro₁, hp₁, hp₂⟩, hmem⟩

/-- Unfold any `img.Spec byteSem dom fn abi post` directly into an explicit machine-level
`Eventually (byteStep1 img baseAddr)` total-correctness guarantee from any `X64ConformingCall`
with `maxNativeStack` headroom (`<= std3`). -/
public theorem wp_eventually_of_spec {img : CodeImage} {dom : NativeDom} {fn : Sym}
    {abi : NativeAbi} {post : NativePost}
    (hspec : img.Spec byteSem dom fn abi post)
    {ins : NativeInputs} (hdom : dom ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (hent : img.entry? fn = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
          post ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, hro, _⟩ => ⟨hpc, hcal, hsp, hro⟩)
    (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)

/-! ## 5. Private Archimedean Lifting Helpers (`ℚ^p → R^p`, `<= std3`) -/

private theorem claims_bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem lt_of_le_lt_cl {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans h1 (le_of_lt h2), fun hca =>
    (lt_iff_le_not_le.mp h2).2 (le_trans hca h1)⟩

private theorem add_lt_add_right_cl {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : a + c < b + c :=
  lt_iff_le_not_le.mpr ⟨add_le_add_right (le_of_lt h) c, fun hba =>
    (lt_iff_le_not_le.mp h).2 (le_of_add_le_add_right hba)⟩

private theorem lift_bwen_opt_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (B : BwenProblem m p) {βOut : RVec p} {tol : Rat}
    (hβ : B.BoxFeas βOut) (hgap : ∀ γ : RVec p, B.BoxFeas γ → B.obj βOut - B.obj γ ≤ tol) :
    let βR : Fin p → R := fun j => ofRat (βOut j)
    B.BoxFeasR βR ∧
    (∀ β' : Fin p → R, B.BoxFeasR β' → B.objR βR - B.objR β' ≤ ofRat tol) ∧
    (∀ (ρMin : Rat) (βStar : Fin p → R),
      0 < ρMin → (∀ j : Fin p, ρMin ≤ B.rho j) →
      B.BoxFeasR βStar → (∀ z : Fin p → R, B.BoxFeasR z → B.objR βStar ≤ B.objR z) →
      ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
      normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) := by
  refine ⟨(B.boxFeasR_ofRat_iff βOut).mpr hβ, fun β' hβ' => ?_,
    fun ρMin βStar hρPos hρ hStar hmin =>
      B.primal_dist_sq_le_of_rat_opt hβ hgap hStar hmin hρPos hρ⟩
  have hlift := B.lift_rat_opt_to_archimedean (R := R) (bound := B.obj βOut - tol)
    (fun γ hγ => by have := hgap γ hγ; grind) β' hβ'
  rw [ofRat_sub, ← B.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) tol)
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-B.objR β')
  rw [← sub_eq_add_neg, add_comm (B.objR β'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

private theorem lift_unified_opt_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {βOut : RVec P.p} {sOut : Fin P.effNg → Rat} {tol : Rat}
    (hβ : P.BoxFeas βOut) (hs : P.NormBounds βOut sOut)
    (hgap : ∀ (γ : RVec P.p) (sγ : Fin P.effNg → Rat),
      P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βOut sOut - P.unifiedObj γ sγ ≤ tol) :
    let βR : Fin P.p → R := fun j => ofRat (βOut j)
    let sR : Fin P.effNg → R := fun g => ofRat (sOut g)
    P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
    (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
      P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
    (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
      0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
      P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
      (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz → P.objR βStar sStar ≤ P.objR z sz) →
      ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
      normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) := by
  refine ⟨(P.boxFeasR_ofRat_iff βOut).mpr hβ, (P.normBoundsR_ofRat_iff βOut sOut).mpr hs,
    fun β' s' hβ' hs' => ?_,
    fun ρMin βStar sStar hρPos hρ hStar hsStar hmin =>
      P.primal_dist_sq_le_of_rat_opt hβ hs hgap hStar hsStar hmin hρPos hρ⟩
  have hlift := P.lift_rat_opt_to_archimedean (R := R)
    (bound := P.unifiedObj βOut sOut - tol)
    (fun γ sγ hγ hsγ => by have := hgap γ sγ hγ hsγ; grind) β' s' hβ' hs'
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) tol)
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-P.objR β' s')
  rw [← sub_eq_add_neg, add_comm (P.objR β' s'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

/-- Lift unconstrained rational `BwenProblem` optimality
(`∀ γ : RVec p, B.obj βOut - B.obj γ ≤ tol`) to unconstrained `[ArchimedeanField R]` optimality
(`∀ β' : Fin p → R`, ZERO box hypothesis!) via `B.objR_continuous` and
`exists_rat_approx_in_box_opt none none`. -/
private theorem lift_unconstrained_bwen_opt_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (B : BwenProblem m p) {βOut : RVec p} {tol : Rat}
    (hgap : ∀ γ : RVec p, B.obj βOut - B.obj γ ≤ tol) :
    let βR : Fin p → R := fun j => ofRat (βOut j)
    ∀ β' : Fin p → R, B.objR βR - B.objR β' ≤ ofRat tol := by
  intro βR β'
  have hbound : ofRat (R := R) (B.obj βOut - tol) ≤ B.objR β' := by
    apply le_of_forall_pos_lt; intro ε hε
    rcases B.objR_continuous β' hε with ⟨δ, hδ_pos, hcont⟩
    have hex : ∀ j : Fin p, ∃ qj : Rat, absR (ofRat (R := R) qj - β' j) < δ := fun j => by
      obtain ⟨qj, _, _, hd⟩ := exists_rat_approx_in_box_opt none none (β' j) trivial trivial hδ_pos
      exact ⟨qj, hd⟩
    let q : RVec p := fun j => Classical.choose (hex j)
    have hq : ∀ j : Fin p, absR (ofRat (R := R) (q j) - β' j) < δ :=
      fun j => Classical.choose_spec (hex j)
    have hbd : ofRat (R := R) (B.obj βOut - tol) ≤ B.objR (fun j => ofRat (q j)) := by
      rw [B.objR_ofRat]; exact ofRat_le (by have := hgap q; grind)
    have hnear := hcont (fun j => ofRat (q j)) hq
    have hsub := le_absR (B.objR (fun j => ofRat (q j)) - B.objR β')
    have hlt1 := lt_of_le_lt_cl hsub hnear
    have h1 := add_le_add_right hbd (-B.objR β')
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
    have h2 := lt_of_le_lt_cl h1 hlt1
    have h3 := add_lt_add_right_cl h2 (B.objR β')
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (B.objR β')] at h3
    exact h3
  rw [ofRat_sub, ← B.objR_ofRat] at hbound
  have h1 := add_le_add_right hbound (ofRat (R := R) tol)
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-B.objR β')
  rw [← sub_eq_add_neg, add_comm (B.objR β'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

private theorem screen_arch_of_screen_post {R : Type u} [ArchimedeanField R] {outLen : Nat}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hpost : bwenVerifiedSolverScreenArenaPost outLen ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ (outBs : List UInt8) (scrBs : List (BitVec 8)),
      obs.outs = #[outBs] ∧ scrBs.length = P.p ∧
      scrBs.map UInt8.ofBitVec = (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
      ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
        P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
        (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ → P.objR βstar sStar ≤ P.objR γ sγ) →
        ∀ j : Fin P.p,
          (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
          (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
          (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hCert⟩ := hpost
  obtain ⟨pws', aws', _, _, scrBs, P', _, hp', hdecP', ha', _, _,
    _, _, _, _, _, hscrL, hscrB, _, hScrCert⟩ := hCert hrc hi
  have hpEq : pws' = pws := claims_bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have haEq : aws' = aws := claims_bytes64_inj (ha'.trans haBytes.symm)
  subst haEq
  have htakeScr : (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p =
      (wb'.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨θ, rad, βScr, sScr, C, hradNN, hβScr, hsScr, hC, hgap2, hcert⟩ := hScrCert hbwen
  refine ⟨outBs, scrBs, houts, hscrL, htakeScr ▸ hscrB,
    fun βstar sStar hstar hsStar hmin => ?_⟩
  have hgap : P.unifiedObj βScr sScr - (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤
      ratSq rad / 2 := by grind
  have hsph0 := P.dual_gap_sphere_R (R := R) hβScr hsScr hC hgap hstar hsStar hmin
  have h2half : (2 : Rat) * (ratSq rad / 2) = ratSq rad := by grind
  rw [h2half] at hsph0
  exact P.screenFlagCert_archimedean hbwen hradNN hcert hstar hsStar hmin hsph0

private theorem decodeProbWords_bwen_ng0_cl {pws : List (BitVec 64)} {P : UnifiedProb}
    (hdec : decodeProbWords pws = some P) (hng0 : P.ng = 0) :
    ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 :=
  fun g => Or.inl (decodeProbWords_ng0_bwen hdec hng0 g)

/-! ## 6. Convex Solver Universal `Wp` (`img.Spec byteSem` + Unfolded `Eventually byteStep1`) -/

/-- **Universal Total `Wp` (`img.Spec byteSem`) — Convex Tier-1 `BWEN` Guaranteed Certified
Termination + `[ArchimedeanField R]` Optimality + Sharp Primal Distance + Gap-Safe `screen[p]`
Soundness (`<= std3`):** -/
public theorem solver_spec_certified_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena" (bwenVerifiedSolverAbi workLen outLen)
      (fun ins obs =>
        ∀ (hi : 1 < ins.size) (pws aws : List (BitVec 64)) (P : UnifiedProb)
          (loVal hiVal : RVec P.p)
          (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
          (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c),
          bytes64 pws = ins[0] → decodeProbWords pws = some P → bytes64 aws = ins[1] →
          bwenOutHdrBytes + 8 * P.p ≤ outLen →
          (bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0) →
          P.ng = 0 → DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws) →
          obs.rc = 1#64 ∧
          ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
            obs.outs = #[outBs] ∧ betaWs.length = P.p ∧
            bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
            (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
              let βR : Fin P.p → R := fun c => ofRat (f64ValRat (betaWs.getD c.val 0#64))
              let tol := f64ValRat (vsolvEffTolBits aws)
              B.BoxFeasR βR ∧
              (∀ β' : Fin P.p → R, B.BoxFeasR β' → B.objR βR - B.objR β' ≤ ofRat tol) ∧
              (∀ (ρMin : Rat) (βStar : Fin P.p → R),
                0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
                B.BoxFeasR βStar → (∀ z : Fin P.p → R, B.BoxFeasR z → B.objR βStar ≤ B.objR z) →
                ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
                normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) ∧
              (bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen →
                ∃ scrBs : List (BitVec 8),
                  scrBs.length = P.p ∧
                  scrBs.map UInt8.ofBitVec =
                    (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
                  ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
                    P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
                    (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ →
                      P.objR βstar sStar ≤ P.objR γ sγ) →
                    ∀ j : Fin P.p,
                      (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
                      (scrBs.getD j.val 0#8 = 2#8 →
                        ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
                      (scrBs.getD j.val 0#8 = 3#8 →
                        ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h))) :=
  spec_map
    (spec_byteSem_conj
      (DualGap.bwenVerifiedSolverX64_dual_gap_arena_spec workLen outLen hout)
      (Solver.bwenVerifiedSolverX64_screen_arena_spec workLen outLen hout))
    (fun _ _ _ ⟨hdg, hscr⟩ hi pws aws P loVal hiVal hlo hhi hcurv
        hpBytes hdecP haBytes houtFit hWorkFit hng0 hBudget => by
      obtain ⟨hrc, outBs, betaWs, houts, hbl, hbb, hfin, _, hβ, hgap, _⟩ :=
        bwen_dual_gap_of_arena_post hdg hi hpBytes hdecP haBytes houtFit hWorkFit
          hng0 hlo hhi hcurv hBudget
      refine ⟨hrc, outBs, betaWs, houts, hbl, hbb, hfin, fun {R} _ => ?_⟩
      have ⟨hFeasR, hOptR, hDistR⟩ := lift_bwen_opt_R (R := R)
        (P.toBwenProblem loVal hiVal hlo hhi hcurv) hβ hgap
      refine ⟨hFeasR, hOptR, hDistR, fun houtScr => ?_⟩
      obtain ⟨outBs', scrBs, houts', hscrL, hscrB, hscrSound⟩ :=
        screen_arch_of_screen_post (R := R) hscr hrc hi hpBytes hdecP haBytes houtScr
          (decodeProbWords_bwen_ng0_cl hdecP hng0)
      have houtEq : outBs' = outBs := by
        have h1 := congrArg (fun a => a[0]?.getD []) (houts'.symm.trans houts)
        simpa using h1
      subst houtEq
      exact ⟨scrBs, hscrL, hscrB, hscrSound⟩)

/-- **Unfolded Machine-Level Omnisemantic Total `Wp` (`Eventually byteStep1`) — Convex Tier-1
`BWEN` Guaranteed Certified Termination + `[ArchimedeanField R]` Optimality + Sharp Primal Distance
+ Gap-Safe `screen[p]` Soundness (`<= std3`, ZERO `Host`, ZERO `hRun`):**
Every SysV-conforming execution of `bwenVerifiedSolverImg` (`bwen_verified_solve_arena`) halts
without fault at `st.pc = ra`, restores callee-saved registers & `rsp`, returns `rax = 1#64`, and
outputs an `[ArchimedeanField R]` `tol`-optimal solution satisfying `ρMin * ‖βR - β*‖₂² ≤ 2 * tol`
and Gap-Safe `screen[0..p)` soundness! -/
public theorem solver_wp_certified_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws))
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenVerifiedSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenVerifiedSolverImg.entry? "bwen_verified_solve_arena" = some off)
    (hoff : off < bwenVerifiedSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenVerifiedSolverImg baseAddr
      (bwenVerifiedSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenVerifiedSolverImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        st.data.regs.get64 .rax = 1#64 ∧
        ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
          ArenaReadsOuts st.data.dmem scrBufs (bwenVerifiedSolverAbi workLen outLen).outs #[outBs] ∧
          betaWs.length = P.p ∧
          bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
          (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
          ∀ {R : Type u} [ArchimedeanField R],
            let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
            let βR : Fin P.p → R := fun c => ofRat (f64ValRat (betaWs.getD c.val 0#64))
            let tol := f64ValRat (vsolvEffTolBits aws)
            B.BoxFeasR βR ∧
            (∀ β' : Fin P.p → R, B.BoxFeasR β' → B.objR βR - B.objR β' ≤ ofRat tol) ∧
            (∀ (ρMin : Rat) (βStar : Fin P.p → R),
              0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
              B.BoxFeasR βStar → (∀ z : Fin P.p → R, B.BoxFeasR z → B.objR βStar ≤ B.objR z) →
              ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
              normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) ∧
            (bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen →
              ∃ scrBs : List (BitVec 8),
                scrBs.length = P.p ∧
                scrBs.map UInt8.ofBitVec =
                  (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
                ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
                  P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
                  (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ →
                    P.objR βstar sStar ≤ P.objR γ sγ) →
                  ∀ j : Fin P.p,
                    (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
                    (scrBs.getD j.val 0#8 = 2#8 →
                      ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
                    (scrBs.getD j.val 0#8 = 3#8 →
                      ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  refine eventually_map
    (wp_eventually_of_spec (solver_spec_certified_archimedean.{u} workLen outLen hout)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf) ?_
  rintro st ⟨hpc, hcal, hsp, outs, hro, hq⟩
  obtain ⟨hrc, outBs, betaWs, hO, hbl, hbb, hfin, hArch⟩ :=
    hq hi pws aws P loVal hiVal hlo hhi hcurv hpBytes hdecP haBytes houtFit hWorkFit hng0 hBudget
  dsimp only at hO; rw [hO] at hro
  exact ⟨hpc, hcal, hsp, hrc, outBs, betaWs, hro, hbl, hbb, hfin, hArch⟩

/-- **Universal Total `Wp` (`img.Spec byteSem`) — Convex Tier-2 (`ELITIST_L12` / `GROUP_SGL` /
Heterogeneous Block Mixes) Guaranteed Certified Termination (`<= std3`):** -/
public theorem solver_tier2_spec_certified_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena" (bwenVerifiedSolverAbi workLen outLen)
      (fun ins obs =>
        ∀ (hi : 1 < ins.size) (pws aws : List (BitVec 64)) (P : UnifiedProb)
          (T2 : Tier2DualGapRegime P) (s0 : Fin P.effNg → Rat) (H0 : Rat),
          bytes64 pws = ins[0] → decodeProbWords pws = some P → bytes64 aws = ins[1] →
          bwenOutHdrBytes + 8 * P.p ≤ outLen →
          (bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0) →
          T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws) →
          obs.rc = 1#64 ∧
          ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
            obs.outs = #[outBs] ∧ betaWs.length = P.p ∧
            bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
            (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let βR : Fin P.p → R := fun c => ofRat (f64ValRat (betaWs.getD c.val 0#64))
              let tol := f64ValRat (vsolvEffTolBits aws)
              ∃ sR : Fin P.effNg → R,
                P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
                (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
                  P.BoxFeasR β' → P.NormBoundsR β' s' → P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
                (∀ (βStarR : Fin P.p → R) (sStarR : Fin P.effNg → R),
                  P.BoxFeasR βStarR → P.NormBoundsR βStarR sStarR →
                  (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                    P.objR βStarR sStarR ≤ P.objR z sz) →
                  ofRat (R := R) T2.R.ρMin * normSqR (fun j => βR j - βStarR j) ≤
                    ofRat (2 * tol) ∧
                  normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol / T2.R.ρMin))) :=
  spec_map
    (Tier2Conv.bwenVerifiedSolverX64_tier2_dual_gap_arena_spec workLen outLen hout)
    (fun _ _ _ hpost hi pws aws P T2 s0 H0 hpBytes hdecP haBytes houtFit hWorkFit hBudget => by
      obtain ⟨hrc, outBs, betaWs, houts, hbl, hbb, hfin, sOut, _, hbox, hsOut, hgap, _⟩ :=
        tier2_dual_gap_of_arena_post T2 hpost hi hpBytes hdecP haBytes houtFit hWorkFit hBudget
      refine ⟨hrc, outBs, betaWs, houts, hbl, hbb, hfin, fun {R} _ => ?_⟩
      have ⟨hFeasR, hNormR, hOptR, hDistR⟩ :=
        lift_unified_opt_R (R := R) P hbox hsOut hgap
      exact ⟨fun g => ofRat (sOut g), hFeasR, hNormR, hOptR,
        fun βStarR sStarR hSR hsSR hminR =>
          hDistR T2.R.ρMin βStarR sStarR T2.R.hρMinPos T2.R.hrhoLo hSR hsSR hminR⟩)

/-- **Unfolded Machine-Level Omnisemantic Total `Wp` (`Eventually byteStep1`) — Convex Tier-2
(`ELITIST_L12` / `GROUP_SGL` / Heterogeneous Block Mixes) Guaranteed Certified Termination
(`<= std3`, ZERO `Host`, ZERO `hRun`):** -/
public theorem solver_tier2_wp_certified_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws))
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenVerifiedSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenVerifiedSolverImg.entry? "bwen_verified_solve_arena" = some off)
    (hoff : off < bwenVerifiedSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenVerifiedSolverImg baseAddr
      (bwenVerifiedSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenVerifiedSolverImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        st.data.regs.get64 .rax = 1#64 ∧
        ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
          ArenaReadsOuts st.data.dmem scrBufs (bwenVerifiedSolverAbi workLen outLen).outs #[outBs] ∧
          betaWs.length = P.p ∧
          bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
          (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
          ∀ {R : Type u} [ArchimedeanField R],
            let βR : Fin P.p → R := fun c => ofRat (f64ValRat (betaWs.getD c.val 0#64))
            let tol := f64ValRat (vsolvEffTolBits aws)
            ∃ sR : Fin P.effNg → R,
              P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
              (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
                P.BoxFeasR β' → P.NormBoundsR β' s' → P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
              (∀ (βStarR : Fin P.p → R) (sStarR : Fin P.effNg → R),
                P.BoxFeasR βStarR → P.NormBoundsR βStarR sStarR →
                (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                  P.objR βStarR sStarR ≤ P.objR z sz) →
                ofRat (R := R) T2.R.ρMin * normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol) ∧
                normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol / T2.R.ρMin)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  refine eventually_map
    (wp_eventually_of_spec (solver_tier2_spec_certified_archimedean.{u} workLen outLen hout)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf) ?_
  rintro st ⟨hpc, hcal, hsp, outs, hro, hq⟩
  obtain ⟨hrc, outBs, betaWs, hO, hbl, hbb, hfin, hArch⟩ :=
    hq hi pws aws P T2 s0 H0 hpBytes hdecP haBytes houtFit hWorkFit hBudget
  dsimp only at hO; rw [hO] at hro
  exact ⟨hpc, hcal, hsp, hrc, outBs, betaWs, hro, hbl, hbb, hfin, hArch⟩

/-- **Unfolded Machine-Level Omnisemantic Total `Wp` (`Eventually byteStep1`) — Finite Coercive
Box `[-M_sub, M_sub]^p ⊆ [lo, hi]^p` Elastic Net Convergence Certifying Unconstrained
(`[-∞, +∞]^p`) Optimality & Sharp Primal Distance over EVERY `[ArchimedeanField R]` (`<= std3`,
ZERO box constraint on `β'`, ZERO `hRun`):** -/
public theorem solver_coercive_enet_wp_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam M_ρ rhoMin : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsub : 0 ≤ M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ) (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j) (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hSubSq : normSq P.y ≤ rhoMin * ratSq M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hFloor :
      (coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv).E_cyc /
        (1 - bwenCycleFactorQ P.p rhoMin ((P.n : Rat) * (P.p : Rat) * ratSq M_X)) <
        f64ValRat (vsolvEffTolBits aws))
    (hBudget :
      let Reg := coerciveEnetRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam hMρ hrhoPos
        hX hy hBoxBd hlam hrhoLo hrhoHi hEnv
      bwenCodeIterBound P.p rhoMin Reg.L Reg.E_cyc ((1 / 2) * normSq P.y)
        (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws)
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenVerifiedSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenVerifiedSolverImg.entry? "bwen_verified_solve_arena" = some off)
    (hoff : off < bwenVerifiedSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenVerifiedSolverImg baseAddr
      (bwenVerifiedSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenVerifiedSolverImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
          ArenaReadsOuts st.data.dmem scrBufs (bwenVerifiedSolverAbi workLen outLen).outs #[outBs] ∧
          betaWs.length = P.p ∧
          bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j :=
            fun j => by
              have hnn := finSum_nonneg (fun i => ratSq_nonneg (P.X i j))
              have hle := hrhoLo j; grind
          let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
          let tol := f64ValRat (vsolvEffTolBits aws)
          ∀ {R : Type u} [ArchimedeanField R],
            let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
            B.BoxFeasR βR ∧
            (∀ β' : Fin P.p → R, B.objR βR - B.objR β' ≤ ofRat tol) ∧
            (∀ βStarR : Fin P.p → R, B.BoxFeasR βStarR →
              (∀ z : Fin P.p → R, B.BoxFeasR z → B.objR βStarR ≤ B.objR z) →
              ofRat (R := R) rhoMin * normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol) ∧
              normSqR (fun j => βR j - βStarR j) ≤ ofRat (2 * tol / rhoMin)))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  refine eventually_map
    (wp_eventually_of_spec (Solver.bwenVerifiedSolverX64_arena_spec workLen outLen hout)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf) ?_
  rintro st ⟨hpc, hcal, hsp, outs, hro, hpostA⟩
  let ⟨hpost, hRun⟩ := hpostA.to_post_and_hRun hi hpBytes hdecP haBytes (by omega) hWorkFit
  obtain ⟨outBs, betaWs, hO, hbl, hbb, hfin, hbox, _, hgapU⟩ :=
    bwen_vsolv_coercive_enet_of_post hpost hi hpBytes hdecP haBytes houtFit hRun hng0 htolFin
      htolNN hMaxLt hlo hhi hMX hMy hMsub hMbox hMlam hMρ hrhoPos hX hy hlam hrhoLo hrhoHi
      hSubSq hWideLo hWideHi hBoxBd hEnv hMin hFloor hBudget
  dsimp only at hO; rw [hO] at hro
  have hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j := fun j => by
    have hnn := finSum_nonneg (fun i => ratSq_nonneg (P.X i j))
    have hle := hrhoLo j; grind
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hbwen := decodeProbWords_bwen_ng0_cl hdecP hng0
  have hgapB : ∀ γ : RVec P.p, B.obj βOut - B.obj γ ≤ f64ValRat (vsolvEffTolBits aws) :=
    fun γ => by
      have h1 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen βOut (fun _ => 0)
      have h2 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen γ (fun _ => 0)
      rw [h1, h2]; exact hgapU γ
  exact ⟨hpc, hcal, hsp, hpostA.1, outBs, betaWs, hro, hbl, hbb, hfin, fun {R} _ =>
    ⟨(B.boxFeasR_ofRat_iff βOut).mpr hbox,
      lift_unconstrained_bwen_opt_R (R := R) B hgapB,
      fun βStarR hSR hminR =>
        B.primal_dist_sq_le_of_rat_opt hbox (fun γ _ => hgapB γ) hSR hminR hrhoPos hrhoLo⟩⟩

/-- **Unfolded Machine-Level Omnisemantic Total `Wp` (`Eventually byteStep1`) — Finite Coercive
Box `[-M_sub, M_sub]^p ⊆ [lo, hi]^p` Pure LASSO (`ρ = 0`) Convergence Certifying Unconstrained
(`[-∞, +∞]^p`) Optimality over EVERY `[ArchimedeanField R]` (`<= std3`, ZERO box constraint on
`β'`, ZERO `hRun`):** -/
public theorem solver_coercive_lasso_wp_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws aws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {M_X M_y M_sub M_box M_lam lamMin cMin : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMsubPos : 0 < M_sub) (hMbox : 0 ≤ M_box)
    (hMlam : 0 ≤ M_lam) (hlamPos : 0 < lamMin) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlamLo : ∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    (hlamHi : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hSubL1 : normSq P.y / (2 * lamMin) ≤ M_sub)
    (hWideLo : ∀ j, loVal j ≤ -M_sub) (hWideHi : ∀ j, M_sub ≤ hiVal j)
    (hBoxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2)
    {βstar : RVec P.p}
    (hMin : ∀ γ : RVec P.p,
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ)
    (hEwBudget :
      4 * (coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩).E_w ≤
        f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget :
      let R := coerciveLassoRegime P loVal hiVal hlo hhi hMX hMy hMbox hMlam (Rat.le_refl) hcMinPos
        hX hy hBoxBd hlamHi (fun j => by rw [hrho0 j]; exact Rat.le_refl) hcurvLo
        ⟨hEnv.1, hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, Rat.le_of_lt (pow2Z_pos 200),
          hEnv.2.2.2.2⟩
      bwenCodeIterBoundRho0 R ((1 / 2) * normSq P.y + 1) (f64ValRat (vsolvEffTolBits aws)) ≤
        vsolvEffMaxIters aws)
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenVerifiedSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenVerifiedSolverImg.entry? "bwen_verified_solve_arena" = some off)
    (hoff : off < bwenVerifiedSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenVerifiedSolverImg baseAddr
      (bwenVerifiedSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenVerifiedSolverImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
          ArenaReadsOuts st.data.dmem scrBufs (bwenVerifiedSolverAbi workLen outLen).outs #[outBs] ∧
          betaWs.length = P.p ∧
          bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j :=
            fun j => by have := hcurvLo j; grind
          let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
          let tol := f64ValRat (vsolvEffTolBits aws)
          ∀ {R : Type u} [ArchimedeanField R],
            let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
            B.BoxFeasR βR ∧
            ∀ β' : Fin P.p → R, B.objR βR - B.objR β' ≤ ofRat tol)
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  refine eventually_map
    (wp_eventually_of_spec (Solver.bwenVerifiedSolverX64_arena_spec workLen outLen hout)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf) ?_
  rintro st ⟨hpc, hcal, hsp, outs, hro, hpostA⟩
  let ⟨hpost, hRun⟩ := hpostA.to_post_and_hRun hi hpBytes hdecP haBytes (by omega) hWorkFit
  obtain ⟨outBs, betaWs, hO, hbl, hbb, hfin, hbox, _, _, hgapU⟩ :=
    bwen_vsolv_coercive_lasso_of_post hpost hi hpBytes hdecP haBytes houtFit hRun hng0 htolFin
      htolPos hMaxLt hlo hhi hMX hMy hMsubPos hMbox hMlam hlamPos hcMinPos hX hy hlamLo hlamHi
      hrho0 hcurvLo hSubL1 hWideLo hWideHi hBoxBd hEnv hMin hEwBudget hFloorBudget hBudget
  dsimp only at hO; rw [hO] at hro
  have hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j :=
    fun j => by have := hcurvLo j; grind
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hbwen := decodeProbWords_bwen_ng0_cl hdecP hng0
  have hgapB : ∀ γ : RVec P.p, B.obj βOut - B.obj γ ≤ f64ValRat (vsolvEffTolBits aws) :=
    fun γ => by
      have h1 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen βOut (fun _ => 0)
      have h2 := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen γ (fun _ => 0)
      rw [h1, h2]; exact hgapU γ
  exact ⟨hpc, hcal, hsp, hpostA.1, outBs, betaWs, hro, hbl, hbb, hfin, fun {R} _ =>
    ⟨(B.boxFeasR_ofRat_iff βOut).mpr hbox, lift_unconstrained_bwen_opt_R (R := R) B hgapB⟩⟩

/-! ## 7. Exact `L0` & `L0Card` (`CR-2` & `CR-3`) Universal `Wp` (`Eventually byteStep1`) -/

public abbrev l0_spec_global_opt_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_spec_global_opt_archimedean
public abbrev l0_spec_rho_pos_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_spec_rho_pos_archimedean
public abbrev l0_spec_rho0_box_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_spec_rho0_box_archimedean
public abbrev l0_spec_rsc_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_spec_rsc_archimedean
public abbrev l0_spec_coercive_unbounded_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_spec_coercive_unbounded_archimedean
public abbrev l0_wp_global_opt_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_wp_global_opt_archimedean
public abbrev l0_wp_rho0_box_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_wp_rho0_box_archimedean
public abbrev l0_wp_rsc_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_wp_rsc_archimedean
public abbrev l0_wp_coercive_unbounded_archimedean :=
  @L0Solver.bwenL0VerifiedSolverX64_wp_coercive_unbounded_archimedean

public abbrev l0_card_spec_relaxed_global_opt :=
  @L0CardSolver.bwenL0CardSolverX64_wp_relaxed_global_opt_spec
public abbrev l0_card_wp_global_opt_archimedean :=
  @L0CardSolver.bwenL0CardSolverX64_wp_global_opt_archimedean
public abbrev l0_card_wp_unbounded_l2_coercive_archimedean :=
  @L0CardSolver.bwenL0CardSolverX64_wp_unbounded_l2_coercive_archimedean
public abbrev l0_card_wp_unbounded_rsc_pure_bss_archimedean :=
  @L0CardSolver.bwenL0CardSolverX64_wp_unbounded_rsc_pure_bss_archimedean

/-- Direct `maxNativeStack`-conforming unfolded `Eventually byteStep1` `Wp` theorem for `CR-3`
(`bwenL0CardSolverImg`, `p ≤ 16,384` polynomial `2·binomSum(p,K)-1` & Pure BSS `ρ = 0` RSC)
matching the uniform `X64ConformingCall ... maxNativeStack` facade signature (`<= std3`). -/
public theorem l0_card_wp_relaxed_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPre : Proofs.L0Card.RelaxedSpecs.BwenL0CardRelaxedPre ins[0] ins[1] workLen)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenL0CardSolverImg.entry? "bwen_l0_card_solve_arena" = some off)
    (hoff : off < bwenL0CardSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardSolverImg baseAddr
      (bwenL0CardSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardSolverImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        st.data.regs.get64 .rax = 1#64 ∧
        ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
          (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0) (tolBit flagsBit kBit : BitVec 64),
          ArenaReadsOuts st.data.dmem scrBufs (bwenL0CardSolverAbi workLen outLen).outs #[outBs] ∧
          bytes64 cws = ins[1] ∧
          bytes64 ows = outBs.take bwenOutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
          bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
          cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
          f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
          (∀ j : Fin P.p,
            f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
            f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
          f64IsFinite (ows.getD 1 0#64) = true ∧
          f64IsFinite (ows.getD 2 0#64) = true ∧
          f64IsFinite (ows.getD 3 0#64) = true ∧
          ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
          pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
          ∀ {R : Type u} [ArchimedeanField R],
            let L := L0CardSolver.cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
            let mode := decodeCardMode flagsBit kBit.toNat
            let pool := decodePool P.p pHiWs pBetaWs 1
            let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
            L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
            L.objR β0R ≤ ofRat (pool.pHi 0) ∧
            ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
              L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  refine eventually_map
    (wp_eventually_of_spec
      (L0CardSolver.bwenL0CardSolverX64_wp_relaxed_global_opt_spec.{u} workLen outLen hout)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf) ?_
  rintro st ⟨hpc, hcal, hsp, outs, hro, hpost⟩
  obtain ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
    hO, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩ :=
    hpost.2 hi pws P loVal hiVal hpBytes hdecP hlo hhi hcurv houtFit hPre
  dsimp only at hO; rw [hO] at hro
  exact ⟨hpc, hcal, hsp, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
    hro, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩

/-! ## 8. Verified Checkers Universal `Wp` (`img.Spec byteSem` + Unfolded `Eventually byteStep1`) -/

/-- **Dense `BWN1` Checker (`bwenCheckerImg`) Universal `img.Spec byteSem` (`<= std3`):** -/
public theorem checker_spec_archimedean (workLen : Nat) :
    bwenCheckerImg.Spec byteSem (bwenCheckerDom workLen) "bwen_check_bytes"
      (bwenCheckerAbi workLen)
      (fun ins obs =>
        (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
        (obs.rc = 1#64 →
          ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput),
            bytes64 pws = ins[0] → decodeProbWords pws = some P →
            bytes64 cws = ins[1] → decodeCertWords P.n P.p cws = some ci →
            (∀ j : Fin P.p, f64IsFinite (ci.betaBits.getD j.val 0#64) = true) ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
              ∃ sR : Fin P.effNg → R,
                P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
                (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
                  P.BoxFeasR β' → P.NormBoundsR β' s' →
                  P.objR βR sR - P.objR β' s' ≤ ofRat ci.tol) ∧
                (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
                  0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
                  P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
                  (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                    P.objR βStar sStar ≤ P.objR z sz) →
                  ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤
                    ofRat (2 * ci.tol) ∧
                  normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * ci.tol / ρMin)))) :=
  spec_map (Checker.bwenCheckerX64_spec workLen)
    (fun _ _ _ hpost => ⟨hpost.1, fun hrc hi pws cws P ci hpB hdecP hcB hdecC => by
      obtain ⟨_, pws', cws', _, P', ci', _, hp', hdecP', hc', hdecC', _, _, _, _, _, _, hw⟩ :=
        hpost.2 hrc hi
      have hpEq : pws' = pws := claims_bytes64_inj (hp'.trans hpB.symm)
      rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
      have hcEq : cws' = cws := claims_bytes64_inj (hc'.trans hcB.symm)
      rw [hcEq, hdecC, Option.some.injEq] at hdecC'; subst hdecC'
      have htolEq : f64ValRat ci.tolBits = ci.tol := by
        simp +zetaHave only [decodeCertWords] at hdecC
        by_cases h1 : cws.length < 2
        · rw [ite_eq_left h1] at hdecC; cases hdecC
        · rw [ite_eq_right h1] at hdecC
          by_cases h2 : cws.length ≠
              2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
          · rw [ite_eq_left h2] at hdecC; cases hdecC
          · rw [ite_eq_right h2] at hdecC
            by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
            · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
            · rw [dite_eq_right h3] at hdecC; cases hdecC
      refine ⟨hw.2.2.2.2.2.2.2.2.2.1, fun {R} _ => ?_⟩
      obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
      have ⟨hFeasR, hNormR, hOptR, hDistR⟩ :=
        lift_unified_opt_R (R := R) (tol := ci.tol) P hβ hsβ
          (fun γ sγ hγ hsγ => by
            have ⟨h1, h2⟩ := hgap γ sγ hγ hsγ; rw [htolEq] at h2; exact Rat.le_trans h1 h2)
      exact ⟨fun g => ofRat (sβ g), hFeasR, hNormR, hOptR, hDistR⟩⟩)

/-- **Unfolded `Eventually byteStep1` Total `Wp` — Dense `BWN1` Checker (`bwenCheckerImg`,
`<= std3`):** -/
public theorem checker_wp_archimedean (workLen : Nat)
    {ins : NativeInputs} (hdom : bwenCheckerDom workLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenCheckerImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenCheckerImg.entry? "bwen_check_bytes" = some off)
    (hoff : off < bwenCheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenCheckerImg baseAddr
      (bwenCheckerAbi workLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenCheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput),
            bytes64 pws = ins[0] → decodeProbWords pws = some P →
            bytes64 cws = ins[1] → decodeCertWords P.n P.p cws = some ci →
            (∀ j : Fin P.p, f64IsFinite (ci.betaBits.getD j.val 0#64) = true) ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
              ∃ sR : Fin P.effNg → R,
                P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
                (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
                  P.BoxFeasR β' → P.NormBoundsR β' s' →
                  P.objR βR sR - P.objR β' s' ≤ ofRat ci.tol) ∧
                (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
                  0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
                  P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
                  (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                    P.objR βStar sStar ≤ P.objR z sz) →
                  ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤
                    ofRat (2 * ci.tol) ∧
                  normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * ci.tol / ρMin))))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  eventually_map
    (wp_eventually_of_spec (checker_spec_archimedean.{u} workLen)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf)
    (fun _ ⟨hpc, hcal, hsp, _, _, h01, hq⟩ => ⟨hpc, hcal, hsp, h01, hq⟩)

/-- **Sparse `BWN2` CSC Checker (`bwenCscCheckerImg`) Universal `img.Spec byteSem` (`<= std3`):** -/
public theorem csc_checker_spec_archimedean (workLen : Nat) :
    bwenCscCheckerImg.Spec byteSem (bwenCscCheckerDom workLen) "bwen_csc_check_bytes"
      (bwenCscCheckerAbi workLen)
      (fun ins obs =>
        (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
        (obs.rc = 1#64 →
          ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput),
            bytes64 pws = ins[0] → decodeBwn2ProbWords pws = some P →
            bytes64 cws = ins[1] → decodeCertWords P.n P.p cws = some ci →
            (∀ j : Fin P.p, f64IsFinite (ci.betaBits.getD j.val 0#64) = true) ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
              ∃ sR : Fin P.effNg → R,
                P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
                (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
                  P.BoxFeasR β' → P.NormBoundsR β' s' →
                  P.objR βR sR - P.objR β' s' ≤ ofRat ci.tol) ∧
                (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
                  0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
                  P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
                  (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                    P.objR βStar sStar ≤ P.objR z sz) →
                  ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤
                    ofRat (2 * ci.tol) ∧
                  normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * ci.tol / ρMin)))) :=
  spec_map (CscChecker.bwenCscCheckerX64_spec workLen)
    (fun _ _ _ hpost => ⟨hpost.1, fun hrc hi pws cws P ci hpB hdecP hcB hdecC => by
      obtain ⟨_, pws', cws', _, P', ci', _, hp', hdecP', hc', hdecC', _, _, _, _, _, _, hw⟩ :=
        hpost.2 hrc hi
      have hpEq : pws' = pws := claims_bytes64_inj (hp'.trans hpB.symm)
      rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
      have hcEq : cws' = cws := claims_bytes64_inj (hc'.trans hcB.symm)
      rw [hcEq, hdecC, Option.some.injEq] at hdecC'; subst hdecC'
      have htolEq : f64ValRat ci.tolBits = ci.tol := by
        simp +zetaHave only [decodeCertWords] at hdecC
        by_cases h1 : cws.length < 2
        · rw [ite_eq_left h1] at hdecC; cases hdecC
        · rw [ite_eq_right h1] at hdecC
          by_cases h2 : cws.length ≠
              2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
          · rw [ite_eq_left h2] at hdecC; cases hdecC
          · rw [ite_eq_right h2] at hdecC
            by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
            · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
            · rw [dite_eq_right h3] at hdecC; cases hdecC
      refine ⟨hw.2.2.2.2.2.2.2.2.2.1, fun {R} _ => ?_⟩
      obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
      have ⟨hFeasR, hNormR, hOptR, hDistR⟩ :=
        lift_unified_opt_R (R := R) (tol := ci.tol) P hβ hsβ
          (fun γ sγ hγ hsγ => by
            have ⟨h1, h2⟩ := hgap γ sγ hγ hsγ; rw [htolEq] at h2; exact Rat.le_trans h1 h2)
      exact ⟨fun g => ofRat (sβ g), hFeasR, hNormR, hOptR, hDistR⟩⟩)

/-- **Unfolded `Eventually byteStep1` Total `Wp` — Sparse `BWN2` CSC Checker (`bwenCscCheckerImg`,
`<= std3`):** -/
public theorem csc_checker_wp_archimedean (workLen : Nat)
    {ins : NativeInputs} (hdom : bwenCscCheckerDom workLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenCscCheckerImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenCscCheckerImg.entry? "bwen_csc_check_bytes" = some off)
    (hoff : off < bwenCscCheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenCscCheckerImg baseAddr
      (bwenCscCheckerAbi workLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenCscCheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput),
            bytes64 pws = ins[0] → decodeBwn2ProbWords pws = some P →
            bytes64 cws = ins[1] → decodeCertWords P.n P.p cws = some ci →
            (∀ j : Fin P.p, f64IsFinite (ci.betaBits.getD j.val 0#64) = true) ∧
            ∀ {R : Type u} [ArchimedeanField R],
              let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
              ∃ sR : Fin P.effNg → R,
                P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
                (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
                  P.BoxFeasR β' → P.NormBoundsR β' s' →
                  P.objR βR sR - P.objR β' s' ≤ ofRat ci.tol) ∧
                (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
                  0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
                  P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
                  (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                    P.objR βStar sStar ≤ P.objR z sz) →
                  ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤
                    ofRat (2 * ci.tol) ∧
                  normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * ci.tol / ρMin))))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  eventually_map
    (wp_eventually_of_spec (csc_checker_spec_archimedean.{u} workLen)
      hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf)
    (fun _ ⟨hpc, hcal, hsp, _, _, h01, hq⟩ => ⟨hpc, hcal, hsp, h01, hq⟩)

/-- Shared `[ArchimedeanField R]` postcondition for 1-pass fused `DualShard` (`bwenDualShardImg`
and EVEX-512 `bwenDualShardAvx512Img`) single-call entrypoints. -/
@[expose] public def DualShardSingleArchPost : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 →
      ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws = ins[0] → decodeProbWords pws = some P → bytes64 cws = ins[1] →
        cws.length = 2 + P.p + P.n ∧
        f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
        (∀ j : Fin P.p, f64IsFinite (((cws.drop 2).take P.p).getD j.val 0#64) = true) ∧
        ∀ {R : Type u} [ArchimedeanField R],
          let tol := f64ValRat (cws.getD 0 0#64)
          let βR : Fin P.p → R :=
            fun j => ofRat (f64ValRat (((cws.drop 2).take P.p).getD j.val 0#64))
          ∃ sR : Fin P.effNg → R,
            P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
            (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
              P.BoxFeasR β' → P.NormBoundsR β' s' →
              P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
            (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
              0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
              P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
              (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
                P.objR βStar sStar ≤ P.objR z sz) →
              ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
              normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)))

private theorem dual_shard_single_post_to_arch {outLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    (hpost : bwenDualShardSinglePost outLen ins obs) :
    DualShardSingleArchPost.{u} ins obs := by
  refine ⟨hpost.1, fun hrc hi pws cws P hpB hdecP hcB => ?_⟩
  obtain ⟨_, _, _, _, pws', cws', _, P', _, hp', hdecP', hc', hcLen, _, _, _, _, _, _, _, hw⟩ :=
    hpost.2 hrc hi
  have hpEq : pws' = pws := claims_bytes64_inj (hp'.trans hpB.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have hcEq : cws' = cws := claims_bytes64_inj (hc'.trans hcB.symm)
  subst hcEq
  refine ⟨hcLen, hw.2.1, hw.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, fun {R} _ => ?_⟩
  obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
  have ⟨hFeasR, hNormR, hOptR, hDistR⟩ :=
    lift_unified_opt_R (R := R) (tol := f64ValRat (cws'.getD 0 0#64)) P hβ hsβ
      (fun γ sγ hγ hsγ => by have ⟨h1, h2⟩ := hgap γ sγ hγ hsγ; exact Rat.le_trans h1 h2)
  exact ⟨fun g => ofRat (sβ g), hFeasR, hNormR, hOptR, hDistR⟩

/-- **1-Pass AVX2 `DualShard` (`bwenDualShardImg`) Universal `img.Spec byteSem` (`<= std3`):** -/
public theorem dual_shard_single_spec_archimedean (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardImg.Spec byteSem (bwenDualShardDom workLen outLen)
      "bwen_dual_shard_check_single_bytes" (bwenDualShardAbi workLen outLen)
      DualShardSingleArchPost.{u} :=
  CodeImage.Spec.mono (fun _ _ _ hp => dual_shard_single_post_to_arch.{u} hp)
    (DualShard.bwenDualShardSingleX64_spec workLen outLen hout)

/-- **Unfolded `Eventually byteStep1` Total `Wp` — 1-Pass AVX2 `DualShard` Single Checker
(`bwenDualShardImg`, `<= std3`):** -/
public theorem dual_shard_single_wp_archimedean (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenDualShardDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenDualShardImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenDualShardImg.entry? "bwen_dual_shard_check_single_bytes" = some off)
    (hoff : off < bwenDualShardImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenDualShardImg baseAddr
      (bwenDualShardAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenDualShardImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenDualShardAbi workLen outLen).outs outs ∧
          DualShardSingleArchPost.{u} ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (dual_shard_single_spec_archimedean.{u} workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

/-- **Unfolded `Eventually byteStep1` Total `Wp` — 1-Pass AVX2 `DualShard` Worker & Reducer
(`bwenDualShardImg`, `<= std3`):** -/
public theorem dual_shard_worker_wp (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenDualShardDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenDualShardImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenDualShardImg.entry? "bwen_dual_shard_worker_bytes" = some off)
    (hoff : off < bwenDualShardImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenDualShardImg baseAddr
      (bwenDualShardAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenDualShardImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenDualShardAbi workLen outLen).outs outs ∧
          bwenDualShardWorkerPost outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (DualShard.bwenDualShardWorkerX64_spec workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

public theorem dual_shard_reduce_wp (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenDualShardDom workLen outLen ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + bwenDualShardImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenDualShardImg.entry? "bwen_dual_shard_reduce_bytes" = some off)
    (hoff : off < bwenDualShardImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenDualShardImg baseAddr
      (bwenDualShardAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenDualShardImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenDualShardAbi workLen outLen).outs outs ∧
          bwenDualShardReducePost outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (DualShard.bwenDualShardReduceX64_spec workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

/-- **EVEX-512 `v8f64` `DualShardAvx512` (`bwenDualShardAvx512Img`) Universal `img.Spec byteSem`
(`<= std3`):** -/
public theorem dual_shard_avx512_single_spec_archimedean (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega) :
    bwenDualShardAvx512Img.Spec byteSem (bwenDualShardAvx512Dom workLen outLen)
      "bwen_dual_shard_v8_check_single_bytes" (bwenDualShardAvx512Abi workLen outLen)
      DualShardSingleArchPost.{u} :=
  CodeImage.Spec.mono (fun _ _ _ hp => dual_shard_single_post_to_arch.{u} hp)
    (DualShardAvx512.bwenDualShardAvx512SingleX64_spec workLen outLen hout)

/-- **Unfolded `Eventually byteStep1` Total `Wp` — EVEX-512 `v8f64` `DualShardAvx512` Single,
Worker & Reducer (`bwenDualShardAvx512Img`, `<= std3`):** -/
public theorem dual_shard_avx512_single_wp_archimedean (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenDualShardAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenDualShardAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenDualShardAvx512Img.entry? "bwen_dual_shard_v8_check_single_bytes" = some off)
    (hoff : off < bwenDualShardAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenDualShardAvx512Img baseAddr
      (bwenDualShardAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenDualShardAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenDualShardAvx512Abi workLen outLen).outs outs ∧
          DualShardSingleArchPost.{u} ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (dual_shard_avx512_single_spec_archimedean.{u} workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

public theorem dual_shard_avx512_worker_wp (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenDualShardAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenDualShardAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenDualShardAvx512Img.entry? "bwen_dual_shard_v8_worker_bytes" = some off)
    (hoff : off < bwenDualShardAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenDualShardAvx512Img baseAddr
      (bwenDualShardAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenDualShardAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenDualShardAvx512Abi workLen outLen).outs outs ∧
          bwenDualShardAvx512WorkerPost outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (DualShardAvx512.bwenDualShardAvx512WorkerX64_spec workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

public theorem dual_shard_avx512_reduce_wp (workLen : Nat)
    (outLen : Nat := 64) (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenDualShardAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenDualShardAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenDualShardAvx512Img.entry? "bwen_dual_shard_v8_reduce_bytes" = some off)
    (hoff : off < bwenDualShardAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenDualShardAvx512Img baseAddr
      (bwenDualShardAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenDualShardAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenDualShardAvx512Abi workLen outLen).outs outs ∧
          bwenDualShardAvx512ReducePost outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (DualShardAvx512.bwenDualShardAvx512ReduceX64_spec workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

private theorem dual_shard_multishard_arch_of_posts
    {T : Nat} {outLenW outLenR : Nat} {houtW64 : bwenDsShardHdrBytes ≤ outLenW}
    {insR : NativeInputs} {obsR : NativeObs}
    {insW : Fin T → NativeInputs} {obsW : Fin T → NativeObs}
    {pws rwsRed : List (BitVec 64)} {P : UnifiedProb}
    (hpostR : bwenDualShardReducePost outLenR insR obsR)
    (hrcR : obsR.rc = 1#64) (hiR : 1 < insR.size)
    (hpostW : ∀ t : Fin T, bwenDualShardWorkerPost outLenW (insW t) (obsW t))
    (hrcW : ∀ t : Fin T, (obsW t).rc = 1#64) (hiW : ∀ t : Fin T, 1 < (insW t).size)
    (hSameProb : ∀ t : Fin T, (insW t)[0]'(by have := hiW t; omega) = insR[0])
    (hpBytes : bytes64 pws = insR[0]) (hdecP : decodeProbWords pws = some P)
    (hrBytes : bytes64 rwsRed = insR[1]) (hTEq : (rwsRed.getD 1 0#64).toNat = T)
    (hHdrMatch : ∀ t : Fin T, ∀ outBsW, (obsW t).outs = #[outBsW] →
      outBsW.take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes)
    (hVecMatch : ∀ t : Fin T,
      ((insW t)[1]'(hiW t)).drop bwenDsReqHdrBytes =
        insR[1].drop (bwenDsRedHdrBytes + T * bwenDsShardHdrBytes)) :
    let betaOff := 3 + 8 * T
    f64IsFinite (rwsRed.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (rwsRed.getD 0 0#64) ∧
    (∀ j : Fin P.p, f64IsFinite (((rwsRed.drop betaOff).take P.p).getD j.val 0#64) = true) ∧
    ∀ {R : Type u} [ArchimedeanField R],
      let tol := f64ValRat (rwsRed.getD 0 0#64)
      let βR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((rwsRed.drop betaOff).take P.p).getD j.val 0#64))
      ∃ sR : Fin P.effNg → R,
        P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
        (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
          P.BoxFeasR β' → P.NormBoundsR β' s' →
          P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
        (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
          0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
          P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
          (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
            P.objR βStar sStar ≤ P.objR z sz) →
          ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
          normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) := by
  obtain ⟨_, wbRed', _, _, hRedWit⟩ := hpostR.2 hrcR hiR
  have hWorkEx : ∀ t : Fin T, ∃ (outBsW wbW' : List UInt8),
      (obsW t).outs = #[outBsW] ∧ outBsW = wbW'.take outLenW ∧
      Proofs.DualShard.Specs.BwenDsWorkerWitness insR[0] ((insW t)[1]'(hiW t)) wbW' := fun t => by
    obtain ⟨outBsW, wbW', h1, h2, h3⟩ := (hpostW t).2 (hrcW t) (hiW t)
    rw [hSameProb t] at h3
    exact ⟨outBsW, wbW', h1, h2, h3⟩
  let wbW' : Fin T → List UInt8 := fun t => Classical.choose (Classical.choose_spec (hWorkEx t))
  have hWbSpec : ∀ t : Fin T,
      (wbW' t).take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes ∧
      Proofs.DualShard.Specs.BwenDsWorkerWitness insR[0] ((insW t)[1]'(hiW t)) (wbW' t) :=
    fun t => by
      have h1 := Classical.choose_spec (Classical.choose_spec (hWorkEx t))
      have htake : (wbW' t).take bwenDsShardHdrBytes =
          (Classical.choose (hWorkEx t)).take bwenDsShardHdrBytes := by
        rw [h1.2.1, List.take_take, Nat.min_eq_left houtW64]
      exact ⟨htake.trans (hHdrMatch t _ h1.1), h1.2.2⟩
  obtain ⟨pws', rwsRed', _, P', _, hp', hdecP', hr', _, _, _, _, _, _, _, hw⟩ :=
    Proofs.DualShard.Helpers.compose_workers_and_reduce hRedWit ⟨rwsRed, hrBytes, hTEq⟩
      (fun t => (hWbSpec t).2) (fun t => (hWbSpec t).1) hVecMatch
  have hpEq : pws' = pws := claims_bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have hrEq : rwsRed' = rwsRed := claims_bytes64_inj (hr'.trans hrBytes.symm)
  subst hrEq
  refine ⟨hw.2.1, hw.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, fun {R} _ => ?_⟩
  obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
  have ⟨hFeasR, hNormR, hOptR, hDistR⟩ :=
    lift_unified_opt_R (R := R) (tol := f64ValRat (rwsRed'.getD 0 0#64)) P hβ hsβ
      (fun γ sγ hγ hsγ => by have ⟨h1, h2⟩ := hgap γ sγ hγ hsγ; exact Rat.le_trans h1 h2)
  exact ⟨fun g => ofRat (sβ g), hFeasR, hNormR, hOptR, hDistR⟩

/-- **Multi-Core `T`-Shard AVX2 `DualShard` (`bwenDualShardImg`) Closed x86-64 `byteSem` →
`[ArchimedeanField R]` Composition Theorem (`<= std3`):**
Composes `T` independent verified x86-64 worker executions (`bwen_dual_shard_worker_bytes`,
`rc = 1#64`) with one verified x86-64 reducer execution (`bwen_dual_shard_reduce_bytes`,
`rc = 1#64`) to certify `tol`-optimality and sharp strong-convexity primal distance over EVERY
`[ArchimedeanField R]` (`ℝ^p`) for ALL `UnifiedProb` block kinds & arbitrary box bounds! -/
public theorem dual_shard_multishard_archimedean
    {T : Nat} {wLenW outLenW wLenR outLenR : Nat}
    {houtW : outLenW ≤ wLenW} {houtR : outLenR ≤ wLenR}
    {houtW64 : bwenDsShardHdrBytes ≤ outLenW}
    {insR : NativeInputs} {obsR : NativeObs}
    {insW : Fin T → NativeInputs} {obsW : Fin T → NativeObs}
    {pws rwsRed : List (BitVec 64)} {P : UnifiedProb}
    (hdomR : bwenDualShardDom wLenR outLenR insR = true)
    (hRed : bwenDualShardImg.Returns byteSem "bwen_dual_shard_reduce_bytes"
      (bwenDualShardAbi wLenR outLenR) insR obsR)
    (hrcR : obsR.rc = 1#64) (hiR : 1 < insR.size)
    (hdomW : ∀ t : Fin T, bwenDualShardDom wLenW outLenW (insW t) = true)
    (hWork : ∀ t : Fin T, bwenDualShardImg.Returns byteSem "bwen_dual_shard_worker_bytes"
      (bwenDualShardAbi wLenW outLenW) (insW t) (obsW t))
    (hrcW : ∀ t : Fin T, (obsW t).rc = 1#64) (hiW : ∀ t : Fin T, 1 < (insW t).size)
    (hSameProb : ∀ t : Fin T, (insW t)[0]'(by have := hiW t; omega) = insR[0])
    (hpBytes : bytes64 pws = insR[0]) (hdecP : decodeProbWords pws = some P)
    (hrBytes : bytes64 rwsRed = insR[1]) (hTEq : (rwsRed.getD 1 0#64).toNat = T)
    (hHdrMatch : ∀ t : Fin T, ∀ outBsW, (obsW t).outs = #[outBsW] →
      outBsW.take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes)
    (hVecMatch : ∀ t : Fin T,
      ((insW t)[1]'(hiW t)).drop bwenDsReqHdrBytes =
        insR[1].drop (bwenDsRedHdrBytes + T * bwenDsShardHdrBytes)) :
    let betaOff := 3 + 8 * T
    f64IsFinite (rwsRed.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (rwsRed.getD 0 0#64) ∧
    (∀ j : Fin P.p, f64IsFinite (((rwsRed.drop betaOff).take P.p).getD j.val 0#64) = true) ∧
    ∀ {R : Type u} [ArchimedeanField R],
      let tol := f64ValRat (rwsRed.getD 0 0#64)
      let βR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((rwsRed.drop betaOff).take P.p).getD j.val 0#64))
      ∃ sR : Fin P.effNg → R,
        P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
        (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
          P.BoxFeasR β' → P.NormBoundsR β' s' →
          P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
        (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
          0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
          P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
          (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
            P.objR βStar sStar ≤ P.objR z sz) →
          ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
          normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) :=
  dual_shard_multishard_arch_of_posts.{u} (houtW64 := houtW64)
    (NativeProc.post_of_returns
      (DualShard.bwenDualShardReal.returns (P := bwenDualShardReduceProc wLenR outLenR houtR)
        (List.mem_cons_of_mem _ List.mem_cons_self) hdomR hRed))
    hrcR hiR
    (fun t => NativeProc.post_of_returns
      (DualShard.bwenDualShardReal.returns (P := bwenDualShardWorkerProc wLenW outLenW houtW)
        List.mem_cons_self (hdomW t) (hWork t)))
    hrcW hiW hSameProb hpBytes hdecP hrBytes hTEq hHdrMatch hVecMatch

/-- **Multi-Core `T`-Shard EVEX-512 `v8f64` `DualShardAvx512` (`bwenDualShardAvx512Img`) Closed
x86-64 `byteSem` → `[ArchimedeanField R]` Composition Theorem (`<= std3`):** -/
public theorem dual_shard_avx512_multishard_archimedean
    {T : Nat} {wLenW outLenW wLenR outLenR : Nat}
    {houtW : outLenW ≤ wLenW} {houtR : outLenR ≤ wLenR}
    {houtW64 : bwenDsShardHdrBytes ≤ outLenW}
    {insR : NativeInputs} {obsR : NativeObs}
    {insW : Fin T → NativeInputs} {obsW : Fin T → NativeObs}
    {pws rwsRed : List (BitVec 64)} {P : UnifiedProb}
    (hdomR : bwenDualShardAvx512Dom wLenR outLenR insR = true)
    (hRed : bwenDualShardAvx512Img.Returns byteSem "bwen_dual_shard_v8_reduce_bytes"
      (bwenDualShardAvx512Abi wLenR outLenR) insR obsR)
    (hrcR : obsR.rc = 1#64) (hiR : 1 < insR.size)
    (hdomW : ∀ t : Fin T, bwenDualShardAvx512Dom wLenW outLenW (insW t) = true)
    (hWork : ∀ t : Fin T, bwenDualShardAvx512Img.Returns byteSem "bwen_dual_shard_v8_worker_bytes"
      (bwenDualShardAvx512Abi wLenW outLenW) (insW t) (obsW t))
    (hrcW : ∀ t : Fin T, (obsW t).rc = 1#64) (hiW : ∀ t : Fin T, 1 < (insW t).size)
    (hSameProb : ∀ t : Fin T, (insW t)[0]'(by have := hiW t; omega) = insR[0])
    (hpBytes : bytes64 pws = insR[0]) (hdecP : decodeProbWords pws = some P)
    (hrBytes : bytes64 rwsRed = insR[1]) (hTEq : (rwsRed.getD 1 0#64).toNat = T)
    (hHdrMatch : ∀ t : Fin T, ∀ outBsW, (obsW t).outs = #[outBsW] →
      outBsW.take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes)
    (hVecMatch : ∀ t : Fin T,
      ((insW t)[1]'(hiW t)).drop bwenDsReqHdrBytes =
        insR[1].drop (bwenDsRedHdrBytes + T * bwenDsShardHdrBytes)) :
    let betaOff := 3 + 8 * T
    f64IsFinite (rwsRed.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (rwsRed.getD 0 0#64) ∧
    (∀ j : Fin P.p, f64IsFinite (((rwsRed.drop betaOff).take P.p).getD j.val 0#64) = true) ∧
    ∀ {R : Type u} [ArchimedeanField R],
      let tol := f64ValRat (rwsRed.getD 0 0#64)
      let βR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((rwsRed.drop betaOff).take P.p).getD j.val 0#64))
      ∃ sR : Fin P.effNg → R,
        P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
        (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
          P.BoxFeasR β' → P.NormBoundsR β' s' →
          P.objR βR sR - P.objR β' s' ≤ ofRat tol) ∧
        (∀ (ρMin : Rat) (βStar : Fin P.p → R) (sStar : Fin P.effNg → R),
          0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
          P.BoxFeasR βStar → P.NormBoundsR βStar sStar →
          (∀ z sz, P.BoxFeasR z → P.NormBoundsR z sz →
            P.objR βStar sStar ≤ P.objR z sz) →
          ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
          normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) :=
  dual_shard_multishard_arch_of_posts.{u} (houtW64 := houtW64)
    (NativeProc.post_of_returns
      (DualShardAvx512.bwenDualShardAvx512Real.returns
        (P := bwenDualShardAvx512ReduceProc wLenR outLenR houtR)
        (List.mem_cons_of_mem _ List.mem_cons_self) hdomR hRed))
    hrcR hiR
    (fun t => NativeProc.post_of_returns
      (DualShardAvx512.bwenDualShardAvx512Real.returns
        (P := bwenDualShardAvx512WorkerProc wLenW outLenW houtW)
        List.mem_cons_self (hdomW t) (hWork t)))
    hrcW hiW hSameProb hpBytes hdecP hrBytes hTEq hHdrMatch hVecMatch

/-- Universal `[ArchimedeanField R]` `L0C1` feasibility directly on `UnifiedProb`
(covers finite boxes, nonnegative half-lines `[0, +∞)^p`, unconstrained `(-∞, +∞)^p`,
AND zero-curvature columns `‖X_j‖² + ρ_j = 0` with ZERO `hlo`/`hhi`/`hcurv` restrictions!). -/
@[expose] public def L0C1FeasR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : Fin P.p → R) : Prop :=
  P.BoxFeasR β ∧
  CardFeasR (l0c1CardMode flags K) β ∧
  (l0c1HasMinEff flags = true → MinEffectFeasR dmin β) ∧
  (l0c1HasCompDist flags = true →
    ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0)

private theorem cardFeas_of_eq_cl {R : Type u} [ArchimedeanField R]
    {p : Nat} {mode : CardMode} {q : RVec p} {β : Fin p → R}
    (hcard : CardFeasR mode β) (heq : supportCount q = supportSizeR β) :
    CardFeas mode q := by
  cases mode with
  | atMost _ => unfold CardFeas; unfold CardFeasR at hcard; omega
  | exact _ => unfold CardFeas; unfold CardFeasR at hcard; omega

/-- Shared, non-vacuous `[ArchimedeanField R]` Top-`M` Rashomon & Global Optimality postcondition
for `L0C1` proof-tree checkers (`bwenL0CardCheckerImg` and EVEX-512 `bwenL0CardCheckerAvx512Img`)
directly on `UnifiedProb.l0ObjR` (ZERO `hlo`/`hhi`/`hcurv` — covers nonnegative Beer-Lambert
`[0, +∞)^p` spectral problems, zero-curvature columns, `EXACT_K`, `COMP_DISTINCT`, and
`MIN_EFFECT`!). -/
@[expose] public def L0C1CheckerArchPost (outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 →
      ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (P : UnifiedProb) (poolM : Nat),
        bytes64 pws = ins[0] → decodeProbWords pws = some P →
        bytes64 cws = ins[1] → poolM = l0c1PoolM (cws.getD 3 0#64) →
        l0c1IsSharded (cws.getD 3 0#64) = false →
        bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen →
        ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
          (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
          obs.outs = #[outBs] ∧
          bytes64 ows = outBs.take bwenOutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
          bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
          pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
          cws.getD 0 0#64 = l0c1Magic ∧ cws.getD 1 0#64 = l0c1Version ∧
          cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
          cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
          cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
          f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
          kBit.toNat ≤ P.p ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
          f64IsFinite (ows.getD 1 0#64) = true ∧ f64IsFinite (ows.getD 2 0#64) = true ∧
          f64IsFinite (ows.getD 3 0#64) = true ∧
          0 < (ows.getD 5 0#64).toNat ∧
          ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
          ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
          1 ≤ poolLen ∧ poolLen ≤ poolM ∧
          PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
          (∀ j : Fin P.p, f64IsFinite (cws.getD (l0c1HdrWords + j.val) 0#64) = true) ∧
          let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
          let compId : Fin P.p → Nat := fun j =>
            if l0c1HasCompDist flagsBit then
              (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
            else 0
          let pool := decodePool P.p pHiWs pBetaWs poolLen
          L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
          L0C1PoolValid P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
          ∀ {R : Type u} [ArchimedeanField R],
            (∀ a : Nat, a < pool.len →
              L0C1FeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
                (fun j => ofRat (pool.beta a j)) ∧
              P.l0ObjR lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (pool.pHi a)) ∧
            (∀ β' : Fin P.p → R,
              L0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
              (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
              pool.len = poolM ∧ 0 < poolM ∧
                ofRat (R := R) (pool.pHi (poolM - 1)) - P.l0ObjR lam0 β' ≤
                  ofRat (f64ValRat tolBit) ∧
                P.l0ObjR lam0 (fun j => ofRat (pool.beta (poolM - 1) j)) - P.l0ObjR lam0 β' ≤
                  ofRat (f64ValRat tolBit)) ∧
            (∀ a : Nat, a < pool.len →
              ∀ β' : Fin P.p → R,
                L0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                suppEqR β' (fun j => ofRat (pool.beta a j)) →
                ofRat (R := R) (pool.pHi a) - P.l0ObjR lam0 β' ≤ ofRat (f64ValRat tolBit) ∧
                P.l0ObjR lam0 (fun j => ofRat (pool.beta a j)) - P.l0ObjR lam0 β' ≤
                  ofRat (f64ValRat tolBit)))

private theorem l0c1_post_to_arch {outLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    (hpost : bwenL0CardCheckerPost outLen ins obs) :
    L0C1CheckerArchPost.{u} outLen ins obs := by
  refine ⟨hpost.1, fun hrc hi pws cws P poolM hpB hdecP hcB hpoolM hNoShard houtFit => ?_⟩
  obtain ⟨outBs, wb', houts, houtEq, hW⟩ := hpost.2
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', _, hpB', hcB', hows', _, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, _, hM', _, _, _, _, hDmOk, howsL, hows0, hows1F, hows2F, hows3F, hows4, hows5,
    hows6, hows7, hpl1, hplM, hForP⟩ := hW hrc hi
  have hpwsEq : pws' = pws := claims_bytes64_inj (hpB'.trans hpB.symm)
  have hcwsEq : cws' = cws := claims_bytes64_inj (hcB'.trans hcB.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, hKLe, _, hPoolFin, hValid, hLamFin, hInv⟩ :=
    hForP P hdecP
  have hr := l0c1_empty_to_rashomon_opt (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outBs.drop bwenOutHdrBytes).take (8 * poolM') =
      (wb'.drop bwenOutHdrBytes).take (8 * poolM') := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outBs.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * poolM')).take (8 * (poolM' * P.p)) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, htakeHdr ▸ hows', htakePHi ▸ hpHiB, htakePBeta ▸ hpBetaB,
    hpHiL, hpBetaL, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, hKLe, howsL, hows0, hows4, hows1F, hows2F, hows3F, hows5 hNoShF, hows6, hows7,
    hpl1, hplM, hPoolFin, hLamFin, hValid, hr.1, fun {R} _ => ?_⟩
  let lam0 : RVec P.p := fun j => f64ValRat (cws'.getD (l0c1HdrWords + j.val) 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist flagsBit then (cws'.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
  let pool := decodePool P.p pHiWs pBetaWs poolLen
  let dEff : Rat := if l0c1HasMinEff flagsBit then f64ValRat dminBit else 0
  have hdEffNN : 0 ≤ dEff := by
    dsimp only [dEff]
    by_cases hmf : l0c1HasMinEff flagsBit = true
    · simp only [hmf, ↓reduceIte] at hDmOk ⊢; exact Rat.le_of_lt hDmOk.2
    · simp [hmf]
  have hmeOfFeas : ∀ β' : Fin P.p → R,
      L0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
      MinEffectFeasR dEff β' := fun β' hF => by
    dsimp only [dEff]
    by_cases hmf : l0c1HasMinEff flagsBit = true
    · simp only [hmf, ↓reduceIte]; exact hF.2.2.1 hmf
    · simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact fun j => Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  have hqFeas : ∀ (β' : Fin P.p → R) (q : RVec P.p),
      L0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
      P.BoxFeas q → (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) →
      supportCount q = supportSizeR β' → MinEffectFeas dEff q →
      L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId q :=
    fun β' q hF hqB hqS hqC hqM => by
      refine ⟨hqB, cardFeas_of_eq_cl hF.2.1 hqC,
        fun hmf => by dsimp only [dEff] at hqM; simpa [hmf] using hqM,
        fun hcd j₁ j₂ hne hcid => ?_⟩
      rcases hF.2.2.2 hcd j₁ j₂ hne hcid with h1 | h2
      · exact Or.inl ((hqS j₁).mpr h1)
      · exact Or.inr ((hqS j₂).mpr h2)
  have hEntry : ∀ a : Nat, a < pool.len →
      L0C1FeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
        (fun j => ofRat (pool.beta a j)) ∧
      P.l0ObjR lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (pool.pHi a) :=
    fun a ha => by
    have ⟨hf, hle⟩ := hr.1.2.1 a ha
    refine ⟨⟨(P.boxFeasR_ofRat_iff _).mpr hf.1,
      (L0BwenProb.cardFeasR_ofRat_iff _ _).mpr hf.2.1,
      fun hmf => (L0BwenProb.minEffectFeasR_ofRat_iff _ _).mpr (hf.2.2.1 hmf),
      fun hcd j₁ j₂ hne hcid => (hf.2.2.2 hcd j₁ j₂ hne hcid).imp
        (fun h => by dsimp only; rw [h, ofRat_zero])
        (fun h => by dsimp only; rw [h, ofRat_zero])⟩, ?_⟩
    rw [P.l0ObjR_ofRat]; exact ofRat_le hle
  refine ⟨hEntry, ?_, ?_⟩
  · intro β' hF hnot
    rcases P.exists_rat_approx_l0_same_supp lam0 hValid.2.1 hdEffNN β' hF.1 (hmeOfFeas β' hF)
        (zero_lt_one (R := R)) with ⟨q0, hq0B, hq0S, hq0C, hq0M, _⟩
    have hq0Not : ∀ a : Nat, a < pool.len → ¬ suppEq q0 (pool.beta a) := fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0S j).symm.trans (hsq j)
    have ⟨hfull, hMpos, _, _⟩ := hr.2.1 q0 (hqFeas β' q0 hF hq0B hq0S hq0C hq0M) hq0Not
    have hbound : ofRat (R := R) (pool.pHi (poolM' - 1) - f64ValRat tolBit) ≤
        P.l0ObjR lam0 β' := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases P.exists_rat_approx_l0_same_supp lam0 hValid.2.1 hdEffNN β' hF.1 (hmeOfFeas β' hF) hε
        with ⟨q, hqB, hqS, hqC, hqM, hnear⟩
      have hqNot : ∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a) := fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqS j).symm.trans (hsq j)
      have hqOpt := (hr.2.1 q (hqFeas β' q hF hqB hqS hqC hqM) hqNot).2.2.1
      have hbd : ofRat (R := R) (pool.pHi (poolM' - 1) - f64ValRat tolBit) ≤
          P.l0ObjR lam0 (fun j => ofRat (q j)) := by
        rw [P.l0ObjR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
      have hsub := le_absR (P.l0ObjR lam0 (fun j => ofRat (q j)) - P.l0ObjR lam0 β')
      have hlt1 := lt_of_le_lt_cl hsub hnear
      have h1 := add_le_add_right hbd (-P.l0ObjR lam0 β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 := lt_of_le_lt_cl h1 hlt1
      have h3 := add_lt_add_right_cl h2 (P.l0ObjR lam0 β')
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (P.l0ObjR lam0 β')] at h3
      exact h3
    rw [ofRat_sub] at hbound
    have hobjM := (hEntry (poolM' - 1) (by rw [hfull]; omega)).2
    have hgap1 : ofRat (R := R) (pool.pHi (poolM' - 1)) - P.l0ObjR lam0 β' ≤
        ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hbound (ofRat (R := R) (f64ValRat tolBit))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      have h2 := add_le_add_right h1 (-P.l0ObjR lam0 β')
      rw [← sub_eq_add_neg, add_comm (P.l0ObjR lam0 β'), add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    have hgap2 : P.l0ObjR lam0 (fun j => ofRat (pool.beta (poolM' - 1) j)) - P.l0ObjR lam0 β' ≤
        ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hobjM (-P.l0ObjR lam0 β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact le_trans h1 hgap1
    exact ⟨hfull, hMpos, hgap1, hgap2⟩
  · intro a ha β' hF hsupp
    have hbound : ofRat (R := R) (pool.pHi a - f64ValRat tolBit) ≤ P.l0ObjR lam0 β' := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases P.exists_rat_approx_l0_same_supp lam0 hValid.2.1 hdEffNN β' hF.1 (hmeOfFeas β' hF) hε
        with ⟨q, hqB, hqS, hqC, hqM, hnear⟩
      have hqSupp : suppEq q (pool.beta a) := fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hqS j).trans hs
      have hqOpt := (hr.2.2.1 a ha q (hqFeas β' q hF hqB hqS hqC hqM) hqSupp).1
      have hbd : ofRat (R := R) (pool.pHi a - f64ValRat tolBit) ≤
          P.l0ObjR lam0 (fun j => ofRat (q j)) := by
        rw [P.l0ObjR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
      have hsub := le_absR (P.l0ObjR lam0 (fun j => ofRat (q j)) - P.l0ObjR lam0 β')
      have hlt1 := lt_of_le_lt_cl hsub hnear
      have h1 := add_le_add_right hbd (-P.l0ObjR lam0 β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 := lt_of_le_lt_cl h1 hlt1
      have h3 := add_lt_add_right_cl h2 (P.l0ObjR lam0 β')
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (P.l0ObjR lam0 β')] at h3
      exact h3
    rw [ofRat_sub] at hbound
    have hobjA := (hEntry a ha).2
    have hgap1 : ofRat (R := R) (pool.pHi a) - P.l0ObjR lam0 β' ≤ ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hbound (ofRat (R := R) (f64ValRat tolBit))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      have h2 := add_le_add_right h1 (-P.l0ObjR lam0 β')
      rw [← sub_eq_add_neg, add_comm (P.l0ObjR lam0 β'), add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    have hgap2 : P.l0ObjR lam0 (fun j => ofRat (pool.beta a j)) - P.l0ObjR lam0 β' ≤
        ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hobjA (-P.l0ObjR lam0 β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact le_trans h1 hgap1
    exact ⟨hgap1, hgap2⟩

/-- **Batched `L0C1` Proof-Tree Checker (`bwenL0CardCheckerImg`) Universal `img.Spec byteSem`
(`<= std3`):** -/
public theorem l0c1_checker_spec_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardCheckerImg.Spec byteSem (bwenL0CardCheckerDom workLen outLen)
      "bwen_l0_card_check_bytes" (bwenL0CardCheckerAbi workLen outLen)
      (L0C1CheckerArchPost.{u} outLen) :=
  CodeImage.Spec.mono (fun _ _ _ hp => l0c1_post_to_arch.{u} hp)
    (L0CardChecker.bwenL0CardCheckerX64_spec workLen outLen hout)

/-- **Unfolded `Eventually byteStep1` Total `Wp` — Batched `L0C1` Proof-Tree Checker
(`bwenL0CardCheckerImg`, `<= std3`):**
Every SysV-conforming execution halts cleanly without fault at `st.pc = ra` AND whenever
`rax = 1#64`, the decoded Top-`M` Rashomon pool is globally `tol`-optimal over EVERY
`[ArchimedeanField R]`! -/
public theorem l0c1_checker_wp_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenL0CardCheckerDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenL0CardCheckerImg.entry? "bwen_l0_card_check_bytes" = some off)
    (hoff : off < bwenL0CardCheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerImg baseAddr
      (bwenL0CardCheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs (bwenL0CardCheckerAbi workLen outLen).outs outs ∧
          L0C1CheckerArchPost.{u} outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (l0c1_checker_spec_rashomon_archimedean.{u} workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

/-- **EVEX-512 `v8f64` `L0C1` Proof-Tree Checker (`bwenL0CardCheckerAvx512Img`) Universal
`img.Spec byteSem` (`<= std3`):** -/
public theorem l0c1_checker_avx512_spec_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardCheckerAvx512Img.Spec byteSem (bwenL0CardCheckerAvx512Dom workLen outLen)
      "bwen_l0_card_check_v8_bytes" (bwenL0CardCheckerAvx512Abi workLen outLen)
      (L0C1CheckerArchPost.{u} outLen) :=
  CodeImage.Spec.mono (fun _ _ _ hp => l0c1_post_to_arch.{u} hp)
    (L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_spec workLen outLen hout)

/-- **Unfolded `Eventually byteStep1` Total `Wp` — EVEX-512 `v8f64` `L0C1` Proof-Tree Checker
(`bwenL0CardCheckerAvx512Img`, `<= std3`):** -/
public theorem l0c1_checker_avx512_wp_rashomon_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs
            (bwenL0CardCheckerAvx512Abi workLen outLen).outs outs ∧
          L0C1CheckerArchPost.{u} outLen ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  wp_eventually_of_spec (l0c1_checker_avx512_spec_rashomon_archimedean.{u} workLen outLen hout)
    hdom baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf

/-- Re-export of the `M = 1` unfolded `Eventually byteStep1` `Wp` theorem for
`bwenL0CardCheckerImg` (`<= std3`). -/
public abbrev l0c1_checker_wp_global_opt_archimedean :=
  @L0CardChecker.bwenL0CardCheckerX64_wp_global_opt_archimedean

/-- Re-export of the `M = 1` unfolded `Eventually byteStep1` `Wp` theorem for EVEX-512
`bwenL0CardCheckerAvx512Img` (`<= std3`). -/
public abbrev l0c1_checker_avx512_wp_global_opt_archimedean :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_wp_global_opt_archimedean

/-- Re-export of the closed AVX2 parallel frontier-forest `Wp` theorem (`<= std3`). -/
public abbrev l0c1_checker_frontier_forest_wp_archimedean :=
  @L0CardChecker.bwenL0CardCheckerX64_frontier_forest_wp_archimedean

/-- Re-export of the closed EVEX-512 parallel frontier-forest `Wp` theorem (`<= std3`). -/
public abbrev l0c1_checker_avx512_frontier_forest_wp_archimedean :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_frontier_forest_wp_archimedean

/-- Re-export of the closed AVX2 recursive straggler re-split DAG soundness theorem (`<= std3`). -/
public abbrev l0c1_checker_resplit_dag_sound :=
  @L0CardChecker.bwenL0CardCheckerX64_resplit_dag_sound

/-- Re-export of the closed EVEX-512 recursive straggler re-split DAG soundness (`<= std3`). -/
public abbrev l0c1_checker_avx512_resplit_dag_sound :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_resplit_dag_sound

/-! ## 9. `#assert_std3` Kernel Axiom Guards -/

#assert_std3 checkerReal
#assert_std3 cscCheckerReal
#assert_std3 dualShardReal
#assert_std3 dualShardAvx512Real
#assert_std3 solverReal
#assert_std3 solverScreenReal
#assert_std3 dualGapReal
#assert_std3 tier2Real
#assert_std3 tier2DualGapReal
#assert_std3 l0SolverReal
#assert_std3 l0CardSolverReal
#assert_std3 l0CardCompleteReal
#assert_std3 l0CardRelaxedReal
#assert_std3 l0CardCheckerReal
#assert_std3 l0CardCheckerAvx512Real
#assert_std3 checker_total_returns
#assert_std3 checker_out_total_returns
#assert_std3 csc_checker_total_returns
#assert_std3 csc_checker_out_total_returns
#assert_std3 solver_total_returns
#assert_std3 solver_total_certified_termination
#assert_std3 solver_total_certified_archimedean
#assert_std3 solver_tier2_total_convergence
#assert_std3 solver_tier2_total_primal_dist_sq_le
#assert_std3 solver_tier2_total_certified_termination
#assert_std3 solver_tier2_total_certified_archimedean
#assert_std3 solver_coercive_enet_total
#assert_std3 solver_coercive_lasso_total
#assert_std3 solver_coercive_enet_archimedean_primal_dist
#assert_std3 l0_total_global_opt
#assert_std3 l0_total_archimedean_global_opt
#assert_std3 l0_card_solver_total_returns
#assert_std3 l0_card_path_total_returns
#assert_std3 l0_card_total_global_opt
#assert_std3 l0_card_total_archimedean_global_opt
#assert_std3 l0_card_total_relaxed_archimedean_global_opt
#assert_std3 checker_unified_dual_sphere
#assert_std3 checker_archimedean_opt
#assert_std3 checker_primal_dist_sq_le
#assert_std3 checker_screen_sound
#assert_std3 checker_screen_archimedean
#assert_std3 csc_checker_archimedean_opt
#assert_std3 csc_checker_primal_dist_sq_le
#assert_std3 solver_archimedean_opt
#assert_std3 solver_primal_dist_sq_le
#assert_std3 solver_screen_sound
#assert_std3 solver_screen_archimedean
#assert_std3 solver_code_convergence_arena
#assert_std3 solver_rho0_convergence_arena
#assert_std3 solver_dual_gap_termination_arena
#assert_std3 solver_tier2_block_convergence_arena
#assert_std3 l0_global_opt_complete_arena
#assert_std3 l0_archimedean_global_opt
#assert_std3 l0_card_global_opt_complete_arena
#assert_std3 l0_card_archimedean_topm_rashomon
#assert_std3 l0_card_archimedean_global_opt
#assert_std3 l0c1_checker_rashomon_sound
#assert_std3 l0c1_checker_global_opt_sound
#assert_std3 l0c1_checker_min_effect_rashomon_sound
#assert_std3 l0c1_checker_avx512_rashomon_sound
#assert_std3 l0c1_checker_avx512_global_opt_sound
#assert_std3 l0c1_checker_avx512_min_effect_rashomon_sound
#assert_std3 eventually_byteStep1_conj_at_ra
#assert_std3 spec_byteSem_conj
#assert_std3 wp_eventually_of_spec
#assert_std3 solver_spec_certified_archimedean
#assert_std3 solver_wp_certified_archimedean
#assert_std3 solver_tier2_spec_certified_archimedean
#assert_std3 solver_tier2_wp_certified_archimedean
#assert_std3 solver_coercive_enet_wp_archimedean
#assert_std3 solver_coercive_lasso_wp_archimedean
#assert_std3 l0_spec_global_opt_archimedean
#assert_std3 l0_spec_rho_pos_archimedean
#assert_std3 l0_spec_rho0_box_archimedean
#assert_std3 l0_spec_rsc_archimedean
#assert_std3 l0_spec_coercive_unbounded_archimedean
#assert_std3 l0_wp_global_opt_archimedean
#assert_std3 l0_wp_rho0_box_archimedean
#assert_std3 l0_wp_rsc_archimedean
#assert_std3 l0_wp_coercive_unbounded_archimedean
#assert_std3 l0_card_spec_relaxed_global_opt
#assert_std3 l0_card_wp_global_opt_archimedean
#assert_std3 l0_card_wp_unbounded_l2_coercive_archimedean
#assert_std3 l0_card_wp_unbounded_rsc_pure_bss_archimedean
#assert_std3 l0_card_wp_relaxed_archimedean
#assert_std3 checker_spec_archimedean
#assert_std3 checker_wp_archimedean
#assert_std3 csc_checker_spec_archimedean
#assert_std3 csc_checker_wp_archimedean
#assert_std3 dual_shard_single_spec_archimedean
#assert_std3 dual_shard_single_wp_archimedean
#assert_std3 dual_shard_worker_wp
#assert_std3 dual_shard_reduce_wp
#assert_std3 dual_shard_avx512_single_spec_archimedean
#assert_std3 dual_shard_avx512_single_wp_archimedean
#assert_std3 dual_shard_avx512_worker_wp
#assert_std3 dual_shard_avx512_reduce_wp
#assert_std3 dual_shard_multishard_archimedean
#assert_std3 dual_shard_avx512_multishard_archimedean
#assert_std3 l0c1_checker_spec_rashomon_archimedean
#assert_std3 l0c1_checker_wp_rashomon_archimedean
#assert_std3 l0c1_checker_avx512_spec_rashomon_archimedean
#assert_std3 l0c1_checker_avx512_wp_rashomon_archimedean
#assert_std3 l0c1_checker_wp_global_opt_archimedean
#assert_std3 l0c1_checker_avx512_wp_global_opt_archimedean
#assert_std3 l0c1_checker_frontier_forest_wp_archimedean
#assert_std3 l0c1_checker_avx512_frontier_forest_wp_archimedean
#assert_std3 l0c1_checker_resplit_dag_sound
#assert_std3 l0c1_checker_avx512_resplit_dag_sound

/-! ## 10. Opt-In Verified Spectral Conditioning (`SPC1`/`SPC2`), `RUQ1` UQ, & `SHF1` VarPro -/

public abbrev spectral_apply_wp := @SpectralCond.bwenSpectralApplyX64_wp
public abbrev spectral_cond_wp := @SpectralCond.bwenSpectralCondX64_wp
public abbrev spectral_apply_dual_shard_e2e_archimedean :=
  @SpectralCond.bwenSpectralApplyX64_dual_shard_e2e_archimedean
public abbrev spectral_cond_dual_shard_e2e_archimedean :=
  @SpectralCond.bwenSpectralCondX64_dual_shard_e2e_archimedean
public abbrev spectral_apply_l0c1_rashomon_e2e_archimedean :=
  @SpectralCond.bwenSpectralApplyX64_l0c1_rashomon_e2e_archimedean
public abbrev spectral_cond_l0c1_rashomon_e2e_archimedean :=
  @SpectralCond.bwenSpectralCondX64_l0c1_rashomon_e2e_archimedean

public abbrev rashomon_uq_wp_certified_R := @RashomonUq.bwenRuqX64_wp_certified_R
public abbrev rashomon_uq_certified_R := @RashomonUq.bwenRuqX64_certified_R
public abbrev rashomon_uq_l0c1_tail_mass_R := @RashomonUq.bwenRuqX64_l0c1_tail_mass_R

public abbrev varpro_shift_wp := @VarProShift.bwenVarProShiftX64_wp
public abbrev varpro_shift_dual_shard_e2e_archimedean :=
  @VarProShift.varpro_shift_dual_shard_e2e_archimedean
public abbrev varpro_shift_l0c1_e2e_archimedean :=
  @VarProShift.varpro_shift_l0c1_e2e_archimedean

#assert_std3 spectral_apply_wp
#assert_std3 spectral_cond_wp
#assert_std3 spectral_apply_dual_shard_e2e_archimedean
#assert_std3 spectral_cond_dual_shard_e2e_archimedean
#assert_std3 spectral_apply_l0c1_rashomon_e2e_archimedean
#assert_std3 spectral_cond_l0c1_rashomon_e2e_archimedean
#assert_std3 rashomon_uq_wp_certified_R
#assert_std3 rashomon_uq_certified_R
#assert_std3 rashomon_uq_l0c1_tail_mass_R
#assert_std3 varpro_shift_wp
#assert_std3 varpro_shift_dual_shard_e2e_archimedean
#assert_std3 varpro_shift_l0c1_e2e_archimedean

/-! ## 11. Piecewise-Quadratic `PWC1`, Unbounded `L0C1`, & Certified Support Recovery -/

public noncomputable abbrev pwqCheckerReal := PwqChecker.bwenPwqL0CheckerReal
public abbrev pwq_checker_rashomon_sound := @PwqChecker.bwenPwqL0CheckerX64_rashomon_sound
public abbrev pwq_checker_global_opt_sound := @PwqChecker.bwenPwqL0CheckerX64_global_opt_sound
public abbrev pwq_checker_min_effect_rashomon_sound :=
  @PwqChecker.bwenPwqL0CheckerX64_min_effect_rashomon_sound
public abbrev pwq_checker_spec_rashomon_archimedean :=
  @PwqChecker.bwenPwqL0CheckerX64_spec_rashomon_archimedean
public abbrev pwq_checker_wp_rashomon_arch_post :=
  @PwqChecker.bwenPwqL0CheckerX64_wp_rashomon_arch_post
public abbrev pwq_checker_wp_rashomon_archimedean :=
  @PwqChecker.bwenPwqL0CheckerX64_wp_rashomon_archimedean
public abbrev pwq_checker_wp_global_opt_archimedean :=
  @PwqChecker.bwenPwqL0CheckerX64_wp_global_opt_archimedean

public abbrev l0c1_checker_wp_rashomon_unbounded_archimedean :=
  @L0CardChecker.bwenL0CardCheckerX64_wp_rashomon_unbounded_archimedean
public abbrev l0c1_checker_wp_global_opt_unbounded_archimedean :=
  @L0CardChecker.bwenL0CardCheckerX64_wp_global_opt_unbounded_archimedean
public abbrev l0c1_checker_avx512_wp_rashomon_unbounded_archimedean :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_wp_rashomon_unbounded_archimedean
public abbrev l0c1_checker_avx512_wp_global_opt_unbounded_archimedean :=
  @L0CardCheckerAvx512.bwenL0CardCheckerAvx512X64_wp_global_opt_unbounded_archimedean

public abbrev l0c1_checker_wp_unique_support_ridge :=
  @SupportRecovery.bwenL0CardCheckerX64_wp_unique_support_ridge
public abbrev l0c1_checker_wp_unique_support_rsc :=
  @SupportRecovery.bwenL0CardCheckerX64_wp_unique_support_rsc
public abbrev l0c1_checker_wp_unique_support_psd :=
  @SupportRecovery.bwenL0CardCheckerX64_wp_unique_support_psd
public abbrev l0c1_checker_avx512_wp_unique_support_ridge :=
  @SupportRecovery.bwenL0CardCheckerAvx512X64_wp_unique_support_ridge
public abbrev l0c1_checker_avx512_wp_unique_support_rsc :=
  @SupportRecovery.bwenL0CardCheckerAvx512X64_wp_unique_support_rsc
public abbrev l0c1_checker_avx512_wp_unique_support_psd :=
  @SupportRecovery.bwenL0CardCheckerAvx512X64_wp_unique_support_psd
public abbrev pwq_checker_wp_unique_support_ridge :=
  @SupportRecovery.bwenPwqL0CheckerX64_wp_unique_support_ridge
public abbrev pwq_checker_wp_unique_support_rsc :=
  @SupportRecovery.bwenPwqL0CheckerX64_wp_unique_support_rsc

#assert_std3 pwqCheckerReal
#assert_std3 pwq_checker_rashomon_sound
#assert_std3 pwq_checker_global_opt_sound
#assert_std3 pwq_checker_min_effect_rashomon_sound
#assert_std3 pwq_checker_spec_rashomon_archimedean
#assert_std3 pwq_checker_wp_rashomon_arch_post
#assert_std3 pwq_checker_wp_rashomon_archimedean
#assert_std3 pwq_checker_wp_global_opt_archimedean
#assert_std3 l0c1_checker_wp_rashomon_unbounded_archimedean
#assert_std3 l0c1_checker_wp_global_opt_unbounded_archimedean
#assert_std3 l0c1_checker_avx512_wp_rashomon_unbounded_archimedean
#assert_std3 l0c1_checker_avx512_wp_global_opt_unbounded_archimedean
#assert_std3 l0c1_checker_wp_unique_support_ridge
#assert_std3 l0c1_checker_wp_unique_support_rsc
#assert_std3 l0c1_checker_wp_unique_support_psd
#assert_std3 l0c1_checker_avx512_wp_unique_support_ridge
#assert_std3 l0c1_checker_avx512_wp_unique_support_rsc
#assert_std3 l0c1_checker_avx512_wp_unique_support_psd
#assert_std3 pwq_checker_wp_unique_support_ridge
#assert_std3 pwq_checker_wp_unique_support_rsc

end LeanQbe.T.Examples.NumOpt.Amd64.Claims
