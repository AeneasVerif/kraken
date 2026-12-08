/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RegaSlotShuffleFixtures
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.RegaSlotShuffleFixtures
meta import LeanQbe.T.Arm64.Isa

/-!
# AArch64 Slot-Shuffle Unit, Loop, & Parity Tests (`RegaSlotShuffleArm64Test`)

AArch64 companion to `RegaSlotShuffleTest`: tests `Rega.shuffle` on `armIsa` / `armTarget` for
`imm -> .slot`, `.slot -> .slot`, 2-slot swap (`slot0 <-> slot1`), `gpr <-> slot`, `flag -> .slot`,
`scratch -> .slot`, `remat -> .slot`, `.gprZ` preservation, plus `> 16`-param (18-param) and
`> 28`-param (30-param, spilling even across all 27 AArch64 GPRs) `.jump` loops (`--wfail`,
`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.RegaSlotShuffleArm64Test

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.RegaSlotShuffleFixtures

/-! ## 1. Scalar `.slot` Shuffle Unit Guards (AArch64) -/

#guard immToSlotOk armIsa
#guard slotToSlotOk armIsa
#guard slotCycleOk armIsa
#guard flagScratchRematZextOk armIsa

/-! ## 2. End-to-End `> 16` & `> 28`-Param Spilled `.jump` Loops & Flat Parity (AArch64) -/

def spilledLoop18Arm64 : Fn := mkSpilledParamLoop "spilled_loop_18_arm64" 16
def spilledLoop30Arm64 : Fn := mkSpilledParamLoop "spilled_loop_30_arm64" 28

def spilledLoop18Arm64Flat : TFlatFn := Driver.toFlatFn spilledLoop18Arm64
def spilledLoop30Arm64Flat : TFlatFn := Driver.toFlatFn spilledLoop30Arm64
def spilledLoop30Arm64Mid : TFlatFn :=
  midStageFlat armLegalTarget (earlyOptFlat spilledLoop30Arm64Flat)
def spilledLoop30Arm64Hints : armIsa.Hints :=
  dedupPlocHints armIsa (Spill.hints armIsa spilledLoop30Arm64Mid.toFn)

#guard hasSpilledPloc armIsa armLegalTarget spilledLoop30Arm64
#guard hasValidSpilledPloc armIsa spilledLoop30Arm64Hints
#guard (compileFn armIsa armLegalTarget
  (Spill.hints armIsa (midStageFlat armLegalTarget (earlyOptFlat spilledLoop18Arm64Flat)).toFn)
  spilledLoop18Arm64Flat.toFn).isOk
#guard (compileFn armIsa armLegalTarget spilledLoop30Arm64Hints spilledLoop30Arm64Flat.toFn).isOk
#guard (Driver.compileFnFlat armIsa armLegalTarget spilledLoop18Arm64).isOk
#guard (compileFlatFn armIsa armLegalTarget spilledLoop30Arm64Hints spilledLoop30Arm64Flat).isOk

theorem spilledLoop18Arm64_wf : spilledLoop18Arm64Flat.wfCheck = true := by decide
theorem spilledLoop30Arm64_wf : spilledLoop30Arm64Flat.wfCheck = true := by decide

theorem spilledLoop18Arm64_flat_eq (h : armTarget.toIsa.Hints) :
    compileFlatFn armTarget.toIsa armLegalTarget h spilledLoop18Arm64Flat =
      compileFn armTarget.toIsa armLegalTarget h spilledLoop18Arm64Flat.toFn :=
  compileFlatFn_eq_compileFn _ _ _ _ spilledLoop18Arm64_wf

theorem spilledLoop30Arm64_flat_eq (h : armTarget.toIsa.Hints) :
    compileFlatFn armTarget.toIsa armLegalTarget h spilledLoop30Arm64Flat =
      compileFn armTarget.toIsa armLegalTarget h spilledLoop30Arm64Flat.toFn :=
  compileFlatFn_eq_compileFn _ _ _ _ spilledLoop30Arm64_wf

#assert_std3 spilledLoop18Arm64_flat_eq
#assert_std3 spilledLoop30Arm64_flat_eq

end LeanQbeTest.T.RegaSlotShuffleArm64Test
