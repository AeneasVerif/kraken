module

public import LeanQbeAttest
public import AttestCommon
public import LeanQbe.T.Arm64.Examples.NativeCollatz
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeAttest
meta import AttestCommon
meta import LeanQbe.T.Arm64.Examples.NativeCollatz
meta import LeanQbe.T.Native.Std3Guard

/-!
# Genuine AArch64 `@[native_realization]` `.auto` & W^X Fallback Test (`AttestInterpArm64Test`)
-/

set_option autoImplicit false

namespace AttestInterpArm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest
open LeanQbe.T.Examples.Native AttestCommon

/-- Register genuine AArch64 `collatzReal` via `@[native_realization]`. -/
@[expose, native_realization] public noncomputable def hostCollatzRealArm64 :
    Realization LeanQbe.T.Arm64.Native.byteSem Collatz.collatzUnit :=
  LeanQbe.T.Arm64.Examples.NativeCollatz.collatzReal

syntax (name := execAutoCollatzArm) "exec_auto_collatz_arm" : tactic

public meta section
@[tactic execAutoCollatzArm] def elabExecAutoCollatzArm : Lean.Elab.Tactic.Tactic :=
  AttestCommon.elabExecAutoCollatz "exec_auto_collatz_arm"
end

/-- Proved under default `ExecPolicy.auto` with zero `LeanQbeNative` imports in tactic code. -/
theorem collatz837799_arm64_auto : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_auto_collatz_arm
  exact h rfl

set_option leanqbe.exec.policy "interp" in
theorem collatz837799_arm64_forced_interp : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_auto_collatz_arm
  exact h rfl

/-- Spoofed host-arch `NativeSem` claiming `.aarch64` to verify fail-closed pin checking. -/
@[expose] public def spoofSemArm64 : NativeSem :=
  NativeSem.ofExec .aarch64 (fun _ _ _ _ => True) (fun _ _ _ _ _ => False)

run_meta do
  AttestCommon.runAttestInterpArchTest .aarch64 "arm64"
    ``hostCollatzRealArm64 ``collatz837799_arm64_auto ``collatz837799_arm64_forced_interp
    ``spoofSemArm64 ``LeanQbe.T.Arm64.Native.byteSem

end AttestInterpArm64Test
