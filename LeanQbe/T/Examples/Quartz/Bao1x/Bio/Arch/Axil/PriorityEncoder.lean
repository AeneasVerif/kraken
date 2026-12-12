/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO AXI4-Lite 1-Bit Priority Encoder
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.PriorityEncoder`)

Quartz model of `priority_encoder.v` (`WIDTH = 1`, `LSB_HIGH_PRIORITY = 1`), instantiated
twice inside each 1-port `arbiter` of `/axil_demux`.

Combinational (`0` FF; no clock or reset):
- `LEVELS = 1`, `W = 2`, `input_padded = {1'b0, input_unencoded[0]}`.
- `output_valid     = |input_padded[1:0] = input_unencoded`.
- `output_encoded   = !input_padded[0]   = !input_unencoded`.
- `output_unencoded = (1 << output_encoded)[0:0] = input_unencoded`.

Provides `qPriorityEncoder1` (`QCombModule`), `qPriorityEncoder1_wf`, and exact functional
evaluation lemmas (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.PriorityEncoder

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- Combinational body of `priority_encoder` (`WIDTH = 1`, `LSB_HIGH_PRIORITY = 1`). -/
@[expose] def priorityEncoder1Body {var fn}
    (inp : QExpr var fn PriorityEncoder1In.qtype) :
    QEExpr var fn PriorityEncoder1Out.qtype :=
  (quartz|
    let x := ($inp).input_unencoded
    { output_valid     := x
    , output_encoded   := !x
    , output_unencoded := x : PriorityEncoder1Out })

/-- Combinational `priority_encoder` (`WIDTH = 1`, `LSB_HIGH_PRIORITY = 1`, `0` FF). -/
@[expose] def qPriorityEncoder1 :
    QCombModule PriorityEncoder1In.qtype PriorityEncoder1Out.qtype :=
  mkCombE "priority_encoder_WIDTH1_LSB_HIGH_PRIORITY1" fun inp => priorityEncoder1Body (.var inp)

/-- PHOAS well-formedness certificate for `qPriorityEncoder1` (`<= std3`). -/
theorem qPriorityEncoder1_wf : qPriorityEncoder1.Wf :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- Exact functional specification of `qPriorityEncoder1` on all 1-bit inputs. -/
theorem qPriorityEncoder1_spec (x : BitVec 1) :
    PriorityEncoder1Out.ofQ
      (qPriorityEncoder1.eval (PriorityEncoder1In.toQ { input_unencoded := x })) =
    { output_valid := x, output_encoded := ~~~x, output_unencoded := x } := by
  rcases bv1_cases x with rfl | rfl <;> rfl

/-- When `input_unencoded = 1`, `output_valid = 1`, `output_encoded = 0`, `output_unencoded = 1`. -/
theorem qPriorityEncoder1_high :
    PriorityEncoder1Out.ofQ
      (qPriorityEncoder1.eval (PriorityEncoder1In.toQ { input_unencoded := 1#1 })) =
    { output_valid := 1#1, output_encoded := 0#1, output_unencoded := 1#1 } := rfl

/-- When `input_unencoded = 0`, `output_valid = 0`, `output_encoded = 1`, `output_unencoded = 0`. -/
theorem qPriorityEncoder1_low :
    PriorityEncoder1Out.ofQ
      (qPriorityEncoder1.eval (PriorityEncoder1In.toQ { input_unencoded := 0#1 })) =
    { output_valid := 0#1, output_encoded := 1#1, output_unencoded := 0#1 } := rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.PriorityEncoder
