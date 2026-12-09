module

public import Tier1.Host.Arm64
public import Examples.NativeCollatz
public meta import Lean
public meta import Tier1.Host.Arm64
public meta import Examples.NativeCollatz

/-! Native AArch64 Collatz showcase (`Tier1.Host.Arm64` + `Examples.NativeCollatz`). -/

set_option autoImplicit false

namespace Examples.NativeCollatzArm64

open LeanQbe.T.Examples.Native.Collatz CollatzDemo

public section

public theorem collatz_27 : collatzReachesOne 200 27 := by native_collatz

public theorem collatz_837799 : collatzReachesOne 1000 837799 := by native_collatz

public theorem collatz_27_fuel50_rejected : True := by
  fail_if_success
    have : collatzReachesOne 50 27 := by native_collatz
  trivial

end

run_meta auditCollatzDemo [``collatz_27, ``collatz_837799] ``collatz_27_fuel50_rejected

#print axioms collatz_27
#print axioms collatz_837799
#print axioms collatz_27_fuel50_rejected

end Examples.NativeCollatzArm64
