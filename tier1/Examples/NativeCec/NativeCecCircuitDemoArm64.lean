module

public import Tier1.Host.CecArm64
public import Examples.NativeCec.CecCircuitCore
public meta import Lean
public meta import Tier1.Host.CecArm64
public meta import Examples.NativeCec.CecCircuitCore

/-! Native AArch64 `BvExpr` & `ElabNetlist` CEC showcase (`Tier1.Host.CecArm64`). -/

set_option autoImplicit false

namespace Examples.NativeCec.NativeCecCircuitDemoArm64

open LeanQbe.T.Examples.Cec.Netlist (evalNetlistOut)
open LeanQbe.T.Examples.Native.CecCircuit NativeCecCircuitDemo

public section

public theorem ripple16_eq_cla16 : ∀ ρ : Nat → Bool, ripple16.evalBv ρ = cla16.evalBv ρ := by
  native_bv_equiv

public theorem sub8_eq_twos8 : ∀ ρ : Nat → Bool, sub8.evalBv ρ = twos8.evalBv ρ := by
  native_bv_equiv

public theorem mul4_shiftAdd_eq_array :
    ∀ ρ : Nat → Bool, mul4ShiftAdd.evalBv ρ = mul4Array.evalBv ρ := by
  native_bv_equiv

public theorem elab_add2_eq : evalNetlistOut nlGoldAdd2 = evalNetlistOut nlImplAdd2 := by
  native_elab_equiv

public theorem buggy8_rejected : True := by
  fail_if_success (
    have : ∀ ρ : Nat → Bool, good8.evalBv ρ = buggy8.evalBv ρ := by
      native_bv_equiv
  )
  trivial

public theorem good8_ne_buggy8 :
    ∃ ρ : Nat → Bool, good8.evalBv ρ ≠ buggy8.evalBv ρ := by
  native_bv_nonequiv 0x0808

end

run_meta do
  auditCecCircuitDemo
    [``ripple16_eq_cla16, ``sub8_eq_twos8, ``mul4_shiftAdd_eq_array,
     ``elab_add2_eq, ``good8_ne_buggy8]
    ``buggy8_rejected

end Examples.NativeCec.NativeCecCircuitDemoArm64
