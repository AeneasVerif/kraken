module

public import KrakenSDM.Proofs.Alu

open Kraken.X64

/-!
# The forms of the one-operand operations

`inc`, `dec`, `neg` and `not` have spec forms that differ only in the operation they call, as the
two-operand ones do (`Alu.lean`): each form's code with that call abstracted, from the generated
`INC` form. (`NOT`'s operation is pure; its forms are this code at `pure ∘ Instr_NOT`.) They are in
a module of their own so that proofs can unfold them.
-/

@[expose] public section

namespace KrakenSDM.Spec

alu_form unR8 from Form.INC_GPR8 over Instr_INC
alu_form unRv from Form.INC_GPRv_FFr0 over Instr_INC
alu_form unM8 from Form.INC_MEMb over Instr_INC
alu_form unMv from Form.INC_MEMv over Instr_INC

end KrakenSDM.Spec
