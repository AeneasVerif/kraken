module

public import Tier1.Host.CecArm64
public import Examples.NativeCec.CecCore
public meta import Lean
public meta import Tier1.Host.CecArm64
public meta import Examples.NativeCec.CecCore

/-! Native AArch64 Combinational CEC showcase (`Tier1.Host.CecArm64` + `Examples.NativeCec.CecCore`). -/

set_option autoImplicit false

namespace Examples.NativeCec.NativeCecDemoArm64

open NativeCecDemo

public section

public theorem mux_andor_eq_xor :
    CombPairEquiv muxSpecCircuit.1 muxSpecCircuit.2 muxXorCircuit.1 muxXorCircuit.2 := by
  native_cec_equiv

public theorem mux_swap_polarity :
    CombPairEquiv muxSpecCircuit.1 muxSpecCircuit.2 muxSwapCircuit.1 muxSwapCircuit.2 := by
  native_cec_equiv

public theorem ripple4_eq_cla4 :
    CombPairEquiv
      rippleAdder4Circuit.1 rippleAdder4Circuit.2
      claAdder4Circuit.1 claAdder4Circuit.2 := by
  native_cec_equiv 1048576

public theorem buggy_adder_rejected : True := by
  fail_if_success
    have : CombPairEquiv
        rippleAdder4Circuit.1 rippleAdder4Circuit.2
        buggyAdder4Circuit.1 buggyAdder4Circuit.2 := by
      native_cec_equiv 1048576
  trivial

public theorem ripple4_ne_buggy4 :
    CombPairNonEquiv
      rippleAdder4Circuit.1 rippleAdder4Circuit.2
      buggyAdder4Circuit.1 buggyAdder4Circuit.2 := by
  native_cec_nonequiv 0x13

end

run_meta auditCecDemo [``mux_andor_eq_xor, ``mux_swap_polarity, ``ripple4_eq_cla4, ``ripple4_ne_buggy4]

end Examples.NativeCec.NativeCecDemoArm64
