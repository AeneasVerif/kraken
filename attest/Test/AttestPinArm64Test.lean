module

public import LeanQbeAttest
public import AttestToy
import LeanQbe.T.Arm64.Native.ByteSem
meta import LeanQbeAttest
meta import AttestToy

/-!
# The Genuine Arm64 Pin (`AttestPinArm64Test`)

This module imports `LeanQbe.T.Arm64.Native.ByteSem`, the module that defines the host-free
byte-fetching semantics `LeanQbe.T.Arm64.Native.byteSem` (the two architectures cannot be imported
together, so each has its own test module).

- The hook's pin table names exactly this constant (checked with a double-backtick name) and
  exactly its defining module.
- On a host of this architecture the production `runAttested` accepts the pin and rejects a toy
  realization at the kernel type check (`Realization toySemArm64 _` is not
  `Realization byteSem _`), with zero loads. On another host the pin for THAT host is absent from
  this environment and the call is rejected by the origin check.
-/

set_option autoImplicit false

open Lean Meta Elab LeanQbe.Native LeanQbe.Attest AttestTest in
run_meta do
  let (pin, mod) := pinnedSems .aarch64
  unless pin == ``LeanQbe.T.Arm64.Native.byteSem do
    throwError "pin table names {pin}, not the genuine constant"
  let env ← getEnv
  unless (env.getModuleIdxFor? pin).bind (env.header.moduleNames[·]?) == some mod do
    throwError "{pin} is not defined in module {mod}"
  let onHost := hostArch? == some .aarch64
  let needle := if onHost then "not defeq to expected type"
    else "is not the constant defined in module"
  let count ← IO.mkRef 0
  for real in [host ``trapX64 ``trapArm64, host ``goodX64 ``goodArm64] do
    expectReject count "production runAttested, toy realization" needle <|
      runAttested (mkConst ``toyLenProc) real #[bytes [1, 2, 3]]
  let how := if onHost then "at the kernel type check" else "(the host's pin is absent)"
  logInfo m!"attest pin test (Arm64): PASS (pin table = genuine constant and module; toy \
    realization rejected {how}, 0 images loaded)"
