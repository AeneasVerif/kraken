module

public import Kraken.RISCV.CTCore
public import Kraken.RISCV.CTPreservation

/-!
# Constant-Time Omnisemantics for RISC-V (`Kraken.RISCV.CT`)

Backwards-compatible re-export barrel for directive-level RISC-V constant-time omnisemantics
(`namespace Kraken.RISCV.CT`), combining:
- `Kraken.RISCV.CTCore`: `CtProfile`, `CtOpClass`, `Operation.isSingleCycleBitmanip`,
  `Operation.ctClass`, `Operation.leakEvents`, `Operation.interp_of_fallthrough`, and `Zkt` /
  `Operation.interp` adequacy (`zkt_op_leak_spec`).
- `Kraken.RISCV.CTPreservation`: determinism, next-PC adequacy, `stepCT` / `stepRelCT` / `StepsCT`,
  erasure, profile projection, configuration/label/fragment monotonicity, and absorbing-exit
  noninterference (`HasPubLeakAt`, `IsConstantTimeAt`).
-/

set_option autoImplicit false

namespace Kraken.RISCV.CT

/-! ## Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.Operation.leakEvents_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.leakEvents_congr

/-- info: 'Kraken.RISCV.CT.zkt_op_leak_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.zkt_op_leak_spec

/-- info: 'Kraken.RISCV.Operation.interp_branch_agrees_with_isTaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_branch_agrees_with_isTaken

/-- info: 'Kraken.RISCV.Operation.interp_branch_agrees_with_leakEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_branch_agrees_with_leakEvents

/-- info: 'Kraken.RISCV.Operation.interp_load_agrees_with_leakEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_load_agrees_with_leakEvents

/-- info: 'Kraken.RISCV.Operation.interp_store_agrees_with_leakEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.interp_store_agrees_with_leakEvents

/-- info: 'Kraken.RISCV.Operation.leakEvents_determines_nextPc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.Operation.leakEvents_determines_nextPc

/-- info: 'Kraken.RISCV.CT.stepCT_iff_step1_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepCT_iff_step1_delta

/-- info: 'Kraken.RISCV.CT.eventually_stepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_stepCT_erasure_iff

/-- info: 'Kraken.RISCV.CT.eventually_stepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_stepCT_shift_trace

/-- info: 'Kraken.RISCV.CT.stepCT_project_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepCT_project_profile

/-- info: 'Kraken.RISCV.CT.stepCT_mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepCT_mono_config

/-- info: 'Kraken.RISCV.CT.Eventually.stepCT_mono_of_zeroSizePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.Eventually.stepCT_mono_of_zeroSizePrefix

/-- info: 'Kraken.RISCV.CT.eventually_ct_sound_at_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_ct_sound_at_exit

/--
info: 'Kraken.RISCV.CT.IsConstantTimeAt.noninterference_operational_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Kraken.RISCV.CT.IsConstantTimeAt.noninterference_operational_total

/-- info: 'Kraken.RISCV.CT.profile_refines_admitsLeakTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.profile_refines_admitsLeakTransform

end Kraken.RISCV.CT
