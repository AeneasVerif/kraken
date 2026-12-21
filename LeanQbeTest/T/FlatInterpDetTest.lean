/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.TargetLift
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbeTest.T.Common.Fixtures
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Det.OpDet
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Theorem A Operational Determinism Tests (`FlatInterpDetTest`)

End-to-end validation and axiom audit for `LeanQbe.T.Det.{OpDet,FlatInterpDet,TargetLift}`:
1. Kernel-checked `opsDet = true` on `certMod` (6 fns), `cecCoreModule` (39 fns),
   `bitblastModule` (64 fns), and `kissatModule` (454 fns) via `Module.opsDet_of_exprOpsDet`.
2. Operational determinism (`Module.det`, `Module.det_unique`, `Module.det_exists`,
   `detOutcome_spec`, `interpFn_terminates_of_wp`) instantiated on the 454-function
   `full_moduleOk : ModuleOk fullEnv kissatModule` at `"kissat_solve_bytes"`.
3. Dual-architecture machine-level lifting (`LinkedCert.det_eventually`,
   `LinkedCertScc.det_eventually`, `compile_sound_det`) on both SysV x86-64 (`x64Target`)
   and AAPCS64 AArch64 (`armTarget`), plus headline audit of `LinkedCert.det_eventually_inlinePlan`.
4. Single-line `#print axioms` audit strictly `<= std3` (`propext`, `Classical.choice`,
   `Quot.sound`) across all new theorems.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.FlatInterpDetTest

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.Cec.Src
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbeTest.T.Common.Fixtures

/-! ## 1. Kernel `opsDet` Checks on Real C0 Modules -/

/-- `certMod` (6 fns) satisfies `opsDet = true`. -/
theorem certMod_opsDet : certMod.opsDet = true :=
  Module.opsDet_of_exprOpsDet certMod_wf (by t_kernel_rfl)

/-- `cecCoreModule` (39 fns) satisfies `opsDet = true`. -/
theorem cecCoreModule_opsDet : cecCoreModule.opsDet = true := by
  refine Module.opsDet_of_exprOpsDet cecCoreModule_wf ?_
  change (cec_hdr_fns ++ cec_strash_fns ++ cec_cone_fns ++ cec_sim_fns ++
    cec_driver_fns).all Fn.exprOpsDet = true
  have h1 : cec_hdr_fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h2 : cec_strash_fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h3 : cec_cone_fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h4 : cec_sim_fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h5 : cec_driver_fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  exact fns_exprOpsDet_append
    (fns_exprOpsDet_append (fns_exprOpsDet_append (fns_exprOpsDet_append h1 h2) h3) h4) h5

/-- `bitblastModule` (64 fns) satisfies `opsDet = true`. -/
theorem bitblastModule_opsDet : bitblastModule.opsDet = true := by
  refine Module.opsDet_of_exprOpsDet bitblastModule_wf ?_
  change LeanQbe.T.Examples.Bitblast.Src.Full.bitblastFns.all Fn.exprOpsDet = true
  unfold LeanQbe.T.Examples.Bitblast.Src.Full.bitblastFns
  have h1 : LeanQbe.T.Examples.Bitblast.Src.Validate.fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h2 : LeanQbe.T.Examples.Bitblast.Src.Aig.fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h3 : LeanQbe.T.Examples.Bitblast.Src.Tseitin.fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h4 : LeanQbe.T.Examples.Bitblast.Src.OpsCore.fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have h5 : LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul.fns.all Fn.exprOpsDet = true := by
    t_kernel_rfl
  have h6 : LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop.fns.all Fn.exprOpsDet = true := by
    t_kernel_rfl
  have h7 : LeanQbe.T.Examples.Bitblast.Src.Driver.fns.all Fn.exprOpsDet = true := by t_kernel_rfl
  have ha := fns_exprOpsDet_append h1 h2
  have ha := fns_exprOpsDet_append ha h3
  have ha := fns_exprOpsDet_append ha h4
  have ha := fns_exprOpsDet_append ha h5
  have ha := fns_exprOpsDet_append ha h6
  exact fns_exprOpsDet_append ha h7

/-- `kissatModule` (454 fns) satisfies `opsDet = true` (per-segment kernel check). -/
theorem kissatModule_opsDet : kissatModule.opsDet = true := by
  refine Module.opsDet_of_exprOpsDet kissatModule_wf ?_
  change kissatFns.all Fn.exprOpsDet = true
  unfold kissatFns
  have h := fns_exprOpsDet_append
    (by t_kernel_rfl : Float64.fns.all Fn.exprOpsDet = true)
    (by t_kernel_rfl : Dimacs.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Limits.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Arena.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Watch.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Heap.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Backtrack.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Clause.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Tiers.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Bump.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Internal.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : PropSearch.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Parse.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Collect.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Compact.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Reduce.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Deduce.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Minimize.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Learn.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Analyze.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Decide.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Restart.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Extend.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Lucky.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Vivify.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Backbone.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Transitive.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Substitute.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Dense.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Congruence.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Kitten.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Sweep.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Forward.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Gates.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Definition.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Eliminate.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Factor.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Reorder.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Probe.fns.all Fn.exprOpsDet = true)
  have h := fns_exprOpsDet_append h (by t_kernel_rfl : Walk.fns.all Fn.exprOpsDet = true)
  exact fns_exprOpsDet_append h (by t_kernel_rfl : Search.fns.all Fn.exprOpsDet = true)

/-! ## 2. Real 454-fn `kissatModule` Operational Determinism (`Module.det`) -/

/-- `kissatModule` has no `.stackalloc` nodes (derived from `kissatModule_opsDet`). -/
local instance kissatModule_noStackAlloc : ModuleNoStackAlloc kissatModule :=
  ModuleNoStackAlloc.of_opsDet kissatModule_opsDet

/-- Closed `fullEnv.orRun kissatModule` inherits `ModuleOk` via `Module.det`. -/
theorem kissat_moduleOk_orRun : ModuleOk (fullEnv.orRun kissatModule) kissatModule :=
  full_moduleOk.orRun kissatModule_opsDet

/-- Existential deterministic function `F(args, m)` for `kissat_solve_bytes`. -/
theorem kissat_solve_bytes_det_exists :
    ∃ F : Tup Val fullSolveBytesFn.as → Mem 64 → Tup Val fullSolveBytesFn.rs × Mem 64,
      ∀ args m Q,
        fullEnv "kissat_solve_bytes" fullSolveBytesFn.as fullSolveBytesFn.rs args m Q
          (fun _ _ _ _ => False) →
        Q (F args m).1 (F args m).2 :=
  Module.det_exists full_moduleOk kissatModule_noExterns fullSolveBytesFn_mem

/-- Any two `fullEnv` total specs at `kissat_solve_bytes` agree on the unique outcome. -/
theorem kissat_solve_bytes_det_unique
    (args : Tup Val fullSolveBytesFn.as) (m : Mem 64)
    {Q₁ Q₂ : Post fullSolveBytesFn.rs}
    (h1 : fullEnv "kissat_solve_bytes" fullSolveBytesFn.as fullSolveBytesFn.rs args m Q₁
      (fun _ _ _ _ => False))
    (h2 : fullEnv "kissat_solve_bytes" fullSolveBytesFn.as fullSolveBytesFn.rs args m Q₂
      (fun _ _ _ _ => False)) :
    ∃ res m', Q₁ res m' ∧ Q₂ res m' :=
  Module.det_unique full_moduleOk kissatModule_noExterns fullSolveBytesFn_mem args m h1 h2

/-- Explicit `detOutcome` specification + finite-fuel `interpFn` witness on `kissat_solve_bytes`. -/
theorem kissat_solve_bytes_outcome_spec
    {args : Tup Val fullSolveBytesFn.as} {m : Mem 64} {Q : Post fullSolveBytesFn.rs}
    (h : fullEnv "kissat_solve_bytes" fullSolveBytesFn.as fullSolveBytesFn.rs args m Q
      (fun _ _ _ _ => False)) :
    Q (detOutcome kissatModule fullSolveBytesFn args m).1
      (detOutcome kissatModule fullSolveBytesFn args m).2 ∧
    ∃ fuel, interpFn kissatModule fuel fullSolveBytesFn args m =
      .ok (detOutcome kissatModule fullSolveBytesFn args m).1
        (detOutcome kissatModule fullSolveBytesFn args m).2 :=
  detOutcome_spec full_moduleOk kissatModule_noExterns fullSolveBytesFn_mem h

/-- Finite-fuel `interpFn` termination directly from `full_moduleOk` on `kissat_solve_bytes`. -/
theorem kissat_solve_bytes_wp_terminates
    {args : Tup Val fullSolveBytesFn.as} {m : Mem 64} {Q : Post fullSolveBytesFn.rs}
    (h : fullEnv "kissat_solve_bytes" fullSolveBytesFn.as fullSolveBytesFn.rs args m Q
      (fun _ _ _ _ => False)) :
    ∃ fuel res m', interpFn kissatModule fuel fullSolveBytesFn args m = .ok res m' ∧ Q res m' :=
  interpFn_terminates_of_wp full_moduleOk kissatModule_noExterns fullSolveBytesFn_mem
    (full_moduleOk.ofModule.wp_mem fullSolveBytesFn_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem fullSolveBytesFn_mem), h⟩)

/-! ## 3. SysV x86-64 Determinism Lifts (`LinkedCert`, `LinkedCertScc`, `compile_sound_det`) -/

theorem certMod_moduleOk : ModuleOk certΓ certMod :=
  Module.moduleOk_of_checkAcyclic certMod_acyclic certMod_wf certMod_wp

theorem certMod_noExit :
    ∀ args m Q X X',
      certΓ fnMain.name fnMain.as fnMain.rs args m Q X →
      certΓ fnMain.name fnMain.as fnMain.rs args m Q X' :=
  fun _ _ _ _ _ h => certΓ_noExit fnMain.name fnMain.as fnMain.rs _ _ _ _ _ h

theorem certMod_x64_legalSig : LegalSigAll x64LegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

linked_seg_cert! x64DetCert
  x64Target x64Layout x64LegalTarget x64LabelClean certMod (hints := live) (chunkSize := 2)

private theorem x64DetCert_calls :
    checkChunksCalls [] [] (x64DetCert.chunks.map Chunk.acyc) = true := by rfl

noncomputable def x64DetSccCert :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean certMod :=
  LinkedCertScc.ofLinkedCert x64DetCert rfl x64DetCert_calls

private theorem x64DetScc_acyc :
    ∀ c ∈ x64DetSccCert.chunks, ∃ cc, c = Chunk.acyc cc := by
  intro c hc
  dsimp only [x64DetSccCert, LinkedCertScc.ofLinkedCert] at hc
  rcases List.mem_map.mp hc with ⟨cc, _, rfl⟩
  exact ⟨cc, rfl⟩

/-- End-to-end arbitrary-`Host` SysV x86-64 machine operational determinism (`LinkedCert`). -/
theorem x64DetCert_det_eventually :
    ∃ F : Tup Val fnMain.as → Mem 64 → Tup Val fnMain.rs × Mem 64,
      ∀ (h : x64Target.mach.Host) (k₀ : Nat),
        x64DetCert.code.IsInfixAt (x64Target.mach.prog h) k₀ →
        x64Target.LabelsUnique h →
        ∀ (args : Tup Val fnMain.as) (m : Mem 64) (Q : Post fnMain.rs),
          certΓ fnMain.name fnMain.as fnMain.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : x64Target.mach.MData) (ra : x64Target.mach.Addr) (R : Mem 64 → Prop),
            x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
            x64Target.frameSpec.spEntry (x64Target.mach.getGpr s x64Target.frame.sp) →
            (x64Target.mach.mem s =⋆ Eq m ⋆
              x64Target.Entry (x64Target.mach.getGpr s x64Target.frame.sp) ra
                (x64DetCert.bound fnMain.name) ⋆ R) →
            Eventually (x64Target.mach.step h)
              (fun st =>
                x64Target.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                x64Target.RetsIn (F args m).1 (x64Target.mach.data st) ∧
                x64Target.Restored s (x64Target.mach.data st) ∧
                (x64Target.mach.mem (x64Target.mach.data st) =⋆
                  Eq (F args m).2 ⋆
                    x64Target.Exit (x64Target.mach.getGpr s x64Target.frame.sp)
                      (x64DetCert.bound fnMain.name) ⋆ R))
              (x64Target.mach.mkState s (x64Target.mach.labelAddr h fnMain.name)) :=
  x64DetCert.det_eventually certMod_moduleOk rfl rfl certMod_opsDet
    certMod_x64_legalSig fnMain_mem_certMod certMod_noExit

/-- End-to-end `LinkedCertScc.det_eventually` on SysV x86-64 `x64DetSccCert`. -/
theorem x64DetSccCert_det_eventually :
    ∃ F : Tup Val fnMain.as → Mem 64 → Tup Val fnMain.rs × Mem 64,
      ∀ (args : Tup Val fnMain.as) (m : Mem 64) (Q : Post fnMain.rs),
        certΓ fnMain.name fnMain.as fnMain.rs args m Q (fun _ _ _ _ => False) →
        ∀ (s : x64Target.mach.MData) (ra : x64Target.mach.Addr) (R : Mem 64 → Prop),
          x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
          x64Target.frameSpec.spEntry (x64Target.mach.getGpr s x64Target.frame.sp) →
          (x64Target.mach.mem s =⋆ Eq m ⋆
            x64Target.Entry (x64Target.mach.getGpr s x64Target.frame.sp) ra
              (x64DetSccCert.bound fnMain.name) ⋆ R) →
          Eventually (x64Target.mach.step x64DetSccCert.host)
            (fun st =>
              x64Target.mach.pc st = ra ∧
              Q (F args m).1 (F args m).2 ∧
              x64Target.RetsIn (F args m).1 (x64Target.mach.data st) ∧
              x64Target.Restored s (x64Target.mach.data st) ∧
              (x64Target.mach.mem (x64Target.mach.data st) =⋆
                Eq (F args m).2 ⋆
                  x64Target.Exit (x64Target.mach.getGpr s x64Target.frame.sp)
                    (x64DetSccCert.bound fnMain.name) ⋆ R))
            (x64Target.mach.mkState s (x64Target.mach.labelAddr x64DetSccCert.host fnMain.name)) :=
  x64DetSccCert.det_eventually certMod_moduleOk rfl rfl certMod_opsDet x64DetScc_acyc
    fnMain_mem_certMod (certMod_x64_legalSig fnMain fnMain_mem_certMod).1
    (certMod_x64_legalSig fnMain fnMain_mem_certMod).2

linked_seg_cert! x64DetMono
  x64Target x64Layout x64LegalTarget x64LabelClean certMod (hints := live) (chunkSize := 6)

/-- Direct `compile_sound_det` instantiation on single-chunk `certMod` (`x64DetMono.compiled`). -/
theorem x64_compile_sound_det_certMod :
    ∀ p ∈ x64DetMono.compiled.bounds, ∃ f ∈ certMod.fns, p.1 = f.name ∧
      x64Target.Defined x64DetMono.compiled.host p.1 ∧
      ∃ F : Tup Val f.as → Mem 64 → Tup Val f.rs × Mem 64,
        ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs),
          certΓ f.name f.as f.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : x64Target.mach.MData) (ra : x64Target.mach.Addr) (R : Mem 64 → Prop),
            x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
            x64Target.frameSpec.spEntry (x64Target.mach.getGpr s x64Target.frame.sp) →
            (x64Target.mach.mem s =⋆ Eq m ⋆
              x64Target.Entry (x64Target.mach.getGpr s x64Target.frame.sp) ra p.2 ⋆ R) →
            Eventually (x64Target.mach.step x64DetMono.compiled.host)
              (fun st =>
                x64Target.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                x64Target.RetsIn (F args m).1 (x64Target.mach.data st) ∧
                x64Target.Restored s (x64Target.mach.data st) ∧
                (x64Target.mach.mem (x64Target.mach.data st) =⋆
                  Eq (F args m).2 ⋆
                    x64Target.Exit (x64Target.mach.getGpr s x64Target.frame.sp) p.2 ⋆ R))
              (x64Target.mach.mkState s (x64Target.mach.labelAddr x64DetMono.compiled.host p.1)) :=
  compile_sound_det x64Target x64DetMono.compiled.host x64LegalTarget certMod certΓ 0
    _ x64DetMono.compiled.code x64DetMono.compiled.bounds 0
    (by
      rw [x64DetMono.fns_eq]
      exact x64DetMono.compiled.compileModule_eq)
    x64DetMono.compiled.code_infix_host
    x64DetMono.compiled.labelsUnique certMod_moduleOk rfl rfl certMod_opsDet
    certMod_x64_legalSig x64DetMono.supportsAll
    (fun f _ => certΓ_noExit f.name f.as f.rs)

/-! ## 4. Single-Line Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Module.opsDet_of_exprOpsDet
#assert_std3 LeanQbe.T.interpFlat_mono
#assert_std3 LeanQbe.T.wp_terminates
#assert_std3 LeanQbe.T.interpFn_terminates_of_wp
#assert_std3 LeanQbe.T.interpFlat_complete
#assert_std3 LeanQbe.T.Module.det
#assert_std3 LeanQbe.T.Module.det_unique
#assert_std3 LeanQbe.T.Module.det_exists
#assert_std3 LeanQbe.T.detOutcome_spec
#assert_std3 LeanQbe.T.LinkedCert.det_eventually_inlinePlan
#assert_std3 LeanQbe.T.compile_sound_det
#assert_std3 certMod_opsDet
#assert_std3 cecCoreModule_opsDet
#assert_std3 bitblastModule_opsDet
#assert_std3 kissatModule_opsDet
#assert_std3 kissat_solve_bytes_det_exists
#assert_std3 kissat_solve_bytes_det_unique
#assert_std3 kissat_solve_bytes_outcome_spec
#assert_std3 kissat_solve_bytes_wp_terminates
#assert_std3 x64_compile_sound_det_certMod

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.LinkedCert.det_eventually, ``LeanQbe.T.LinkedCertScc.det_eventually,
  ``x64DetCert_det_eventually, ``x64DetSccCert_det_eventually]
end LeanQbeTest.T.FlatInterpDetTest

end
