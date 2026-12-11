module

public import LeanQbeAttest
public import AttestCommon
public import LeanQbe.T.Amd64.Examples.NativeCollatz
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeAttest
meta import AttestCommon
meta import LeanQbe.T.Amd64.Examples.NativeCollatz
meta import LeanQbe.T.Native.Std3Guard

/-!
# Genuine Amd64 `@[native_realization]` `.auto` & W^X Fallback Test (`AttestInterpX64Test`)
-/

set_option autoImplicit false

namespace AttestInterpX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest
open LeanQbe.T.Examples.Native AttestCommon

/-- Register genuine x86-64 `collatzReal` via `@[native_realization]` (inferred unit & arch). -/
@[expose, native_realization] public noncomputable def hostCollatzRealX64 :
    Realization LeanQbe.T.Amd64.Native.byteSem Collatz.collatzUnit :=
  LeanQbe.T.Amd64.Examples.NativeCollatz.collatzReal

syntax (name := execAutoCollatz) "exec_auto_collatz" : tactic

public meta section
@[tactic execAutoCollatz] def elabExecAutoCollatz : Lean.Elab.Tactic.Tactic :=
  AttestCommon.elabExecAutoCollatz "exec_auto_collatz"
end

/-- Proved under default `ExecPolicy.auto` with zero `LeanQbeNative` imports in tactic code. -/
theorem collatz837799_x64_auto : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_auto_collatz
  exact h rfl

set_option leanqbe.exec.policy "interp" in
theorem collatz837799_x64_forced_interp : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_auto_collatz
  exact h rfl

/-- Spoofed host-arch `NativeSem` claiming `.x86_64` to verify fail-closed pin checking. -/
@[expose] public def spoofSemX64 : NativeSem :=
  NativeSem.ofExec .x86_64 (fun _ _ _ _ => True) (fun _ _ _ _ _ => False)

run_meta do
  AttestCommon.runAttestInterpArchTest .x86_64 "x64"
    ``hostCollatzRealX64 ``collatz837799_x64_auto ``collatz837799_x64_forced_interp
    ``spoofSemX64 ``LeanQbe.T.Amd64.Native.byteSem

end AttestInterpX64Test
