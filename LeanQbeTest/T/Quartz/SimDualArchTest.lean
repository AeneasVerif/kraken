/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Image
import LeanQbe.T.Examples.ArchClaimBundle
import LeanQbe.T.Examples.Quartz.Sim.Cert
import LeanQbeTest.T.Quartz.SimCertX64
import LeanQbeTest.T.Quartz.SimCertArm64
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Image
meta import LeanQbe.T.Examples.Quartz.Sim.Cert
meta import LeanQbeTest.T.Quartz.SimCertX64
meta import LeanQbeTest.T.Quartz.SimCertArm64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Simultaneous Dual-Arch (`x86-64` & `AArch64`) Verified Native Quartz Simulator Test
(`LeanQbeTest.T.Quartz.SimDualArchTest`)

Rule M6 private-import leaf test (`rdeps == 0`, `0` `public import`, `0` `*Hub` imports, `<= std3`,
`0` `sorry`) simultaneously composing `SimCertX64` (`x64ByteSem`, Intel XED) and `SimCertArm64`
(`arm64ByteSem`, Arm `ISA_A64_xml`) via both `DualArchQuartzSimCert` and
`ArchClaimBundle.DualArchCert`:

1. **`quartzSimDualCert` & `quartzSimArchClaimCert`**: concrete dual-arch `byteSem` bundles.
2. **`quartzSim_dualArch_spec`**: simultaneous `CodeImage.Spec` across `x86-64` and `AArch64`.
3. **`quartzSim_dualArch_obs_eq`**: cross-architecture observational identity (`obsX = obsA`) on
   every domain-admitted byte buffer.
4. **`quartzSim_dualArch_total`**: simultaneous dual-arch termination + 4-cycle `qSerdesBer`
   (`QSeqModule`) trace refinement.
5. **`quartzSim_dualArch_concrete_4cycle`**: concrete 4-cycle SerDes PRBS/BER + `safe_kill` + ICG
   testbench input buffer (`rstN = 0` seed load -> active PRBS/BER step -> ICG stutter ->
   clockless `safe_kill` clamp) verified to terminate with `rc = 1#64` and identical `40`-byte
   `qSerdesBer` trace output on BOTH `x86-64` and `AArch64`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.SimDualArchTest

open LeanQbe.T.Native
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Examples.Quartz.Sim
open LeanQbeTest.T.Quartz.SimCertX64
open LeanQbeTest.T.Quartz.SimCertArm64

/-- Closed dual-architecture (`x86-64` & `AArch64`) certificate bundle for
`quartzSimCanaryUnit`. -/
def quartzSimDualCert : DualArchQuartzSimCert x64ByteSem arm64ByteSem where
  hx64Arch   := x64ByteSem_arch
  harm64Arch := arm64ByteSem_arch
  x64Real    := quartzSimRealX64
  arm64Real  := quartzSimRealArm64
  hx64Sim    := quartzSimRealX64_exports
  harmSim    := quartzSimRealArm64_exports

/-- Direct `ArchClaimBundle.DualArchCert` packaging for `quartzSimCanaryUnit`. -/
def quartzSimArchClaimCert :
    DualArchCert x64ByteSem arm64ByteSem quartzSimCanaryUnit where
  hx64Arch   := x64ByteSem_arch
  harm64Arch := arm64ByteSem_arch
  x64Real    := quartzSimRealX64
  arm64Real  := quartzSimRealArm64

/-- **Simultaneous `x86-64` & `AArch64` Machine-Code Specification (`<= std3`):**
Both native machine images satisfy `quartzSimCanaryPost` against `qSerdesBer`. -/
theorem quartzSim_dualArch_spec :
    quartzSimRealX64.image.Spec x64ByteSem quartzSimCanaryDom "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryPost ∧
    quartzSimRealArm64.image.Spec arm64ByteSem quartzSimCanaryDom "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryPost :=
  quartzSimDualCert.canary_dual_spec

/-- **Cross-Architecture Machine-Code Observational Agreement (`obsX = obsA`, `<= std3`):**
On every admitted input buffer `ins`, `x86-64` (`x64ByteSem`) and `AArch64` (`arm64ByteSem`)
produce bit-for-bit identical return codes and 40-byte output buffers. -/
theorem quartzSim_dualArch_obs_eq {ins : NativeInputs}
    (hdom : quartzSimCanaryDom ins = true)
    {obsX obsA : NativeObs}
    (hrX : quartzSimRealX64.image.Returns x64ByteSem "qz_canary_sim"
      quartzSimCanaryAbi ins obsX)
    (hrA : quartzSimRealArm64.image.Returns arm64ByteSem "qz_canary_sim"
      quartzSimCanaryAbi ins obsA) :
    obsX = obsA ∧ quartzSimCanaryPost ins obsX :=
  quartzSimDualCert.cross_arch_obs_eq hdom hrX hrA

/-- **Simultaneous Dual-Arch Totality & `QSeqModule` Refinement (`<= std3`):**
Every admitted input buffer terminates and returns the same `qSerdesBer`-refining `NativeObs`
on both `x86-64` and `AArch64`. -/
theorem quartzSim_dualArch_total {ins : NativeInputs}
    (hdom : quartzSimCanaryDom ins = true) :
    ∃ obs : NativeObs,
      quartzSimCanaryPost ins obs ∧
      quartzSimRealX64.image.Returns x64ByteSem "qz_canary_sim" quartzSimCanaryAbi ins obs ∧
      quartzSimRealArm64.image.Returns arm64ByteSem "qz_canary_sim" quartzSimCanaryAbi ins obs :=
  quartzSimDualCert.canary_dual_total hdom

/-- Concrete 40-byte (`5` canonical `u16`-in-`u64` words) 4-cycle SerDes testbench stimulus:
- `s0  = 0x059B`: arbitrary pre-reset state
- `in0 = 0x0000`: cycle 0 active-low reset (`rstN = 0`, seed `0xA5`, `ber = 0`)
- `in1 = 0xEF05`: cycle 1 active (`rstN = 1, safeKill = 0, icgEn = 1, rxByte = 0xEF`)
- `in2 = 0xA501`: cycle 2 ICG stutter (`rstN = 1, safeKill = 0, icgEn = 0`)
- `in3 = 0xBE07`: cycle 3 clockless `safe_kill` (`rstN = 1, safeKill = 1, icgEn = 1`) -/
def canaryStimulusWords : List (BitVec 64) :=
  [ 0x00000000_0000059B#64
  , 0x00000000_00000000#64
  , 0x00000000_0000EF05#64
  , 0x00000000_0000A501#64
  , 0x00000000_0000BE07#64 ]

/-- Concrete `NativeInputs` encoding `canaryStimulusWords`. -/
def canaryStimulusInputs : NativeInputs :=
  #[limbsToBytes canaryStimulusWords]

theorem canaryStimulus_dom : quartzSimCanaryDom canaryStimulusInputs = true := by
  decide

theorem canaryStimulus_canon16 :
    canaryWordsCanon16 (decodeBytes64 5 (canaryStimulusInputs[0]'(by decide))) = true := by
  decide

/-- Arch-free parametric 4-cycle concrete theorem audited directly via `#assert_std3`. -/
theorem quartzSim_concrete_4cycle_of {x64Sem arm64Sem : NativeSem}
    (C : DualArchQuartzSimCert x64Sem arm64Sem) :
    ∃ obs : NativeObs,
      obs.rc = 1#64 ∧
      obs.outs.size = 1 ∧
      obs.outs[0]! =
        limbsToBytes (serdesExpectedWords (decodeBytes64 5 (limbsToBytes canaryStimulusWords))) ∧
      C.x64Real.image.Returns x64Sem "qz_canary_sim"
        quartzSimCanaryAbi canaryStimulusInputs obs ∧
      C.arm64Real.image.Returns arm64Sem "qz_canary_sim"
        quartzSimCanaryAbi canaryStimulusInputs obs := by
  obtain ⟨obs, hpost, hretX, hretA⟩ := C.canary_dual_total canaryStimulus_dom
  have hpos : 0 < canaryStimulusInputs.size := by decide
  have hlen40 : (canaryStimulusInputs[0]'hpos).length = 40 := rfl
  have hrc1 : obs.rc = 1#64 := (hpost.2.2.2.2.1 hpos).mpr ⟨hlen40, canaryStimulus_canon16⟩
  have houtEq : obs.outs[0]! =
      limbsToBytes (serdesExpectedWords (decodeBytes64 5 (canaryStimulusInputs[0]'hpos))) :=
    hpost.2.2.2.2.2 hrc1 hpos
  exact ⟨obs, hrc1, hpost.1, houtEq, hretX, hretA⟩

/-- **Concrete 4-Cycle SerDes Dual-Arch Machine-Code Execution Theorem (`<= std3`):**
On `canaryStimulusInputs`, BOTH `x86-64` (`x64ByteSem`) and `AArch64` (`arm64ByteSem`) terminate
with `obs.rc = 1#64` and `obs.outs[0]!` equal to the exact 40-byte `qSerdesBer` output trace
plus final state. -/
theorem quartzSim_dualArch_concrete_4cycle :
    ∃ obs : NativeObs,
      obs.rc = 1#64 ∧
      obs.outs.size = 1 ∧
      obs.outs[0]! =
        limbsToBytes (serdesExpectedWords (decodeBytes64 5 (limbsToBytes canaryStimulusWords))) ∧
      quartzSimRealX64.image.Returns x64ByteSem "qz_canary_sim"
        quartzSimCanaryAbi canaryStimulusInputs obs ∧
      quartzSimRealArm64.image.Returns arm64ByteSem "qz_canary_sim"
        quartzSimCanaryAbi canaryStimulusInputs obs :=
  quartzSim_concrete_4cycle_of quartzSimDualCert

/-! ## Strict Kernel Axiom Audit (`<= std3`) & `#assert_std3` Guards
(`quartzSimRealX64` and `quartzSimRealArm64` each carry full `#assert_std3` proofs in
`SimCertX64` and `SimCertArm64` respectively; here we audit all concrete dual-arch compositions
via `AxiomAudit.checkAllowedAxioms` and `#assert_std3`-verify all arch-free dual theorems.) -/

run_meta do
  let env ← Lean.getEnv
  for nm in
      [ ``quartzSimRealX64
      , ``quartzSimRealArm64
      , ``quartzSimDualCert
      , ``quartzSimArchClaimCert
      , ``quartzSim_dualArch_spec
      , ``quartzSim_dualArch_obs_eq
      , ``quartzSim_dualArch_total
      , ``quartzSim_dualArch_concrete_4cycle
      ] do
    let axs := (← Lean.collectAxiomsCore nm).axioms
    let badAx := axs.filter fun a =>
      !LeanQbeTest.T.Common.AxiomAudit.allowedStdAxioms.contains a
    if !badAx.isEmpty then
      throwError "Declaration {nm} depends on disallowed axioms: {badAx.toList}"
    let some ci := env.find? nm | throwError "Missing {nm}"
    if ci.isUnsafe then
      throwError "{nm} is unsafe"

#assert_std3 canaryStimulus_dom
#assert_std3 canaryStimulus_canon16
#assert_std3 quartzSim_concrete_4cycle_of

end LeanQbeTest.T.Quartz.SimDualArchTest
