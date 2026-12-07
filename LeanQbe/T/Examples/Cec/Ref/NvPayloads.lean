/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Concrete `CEC2` / `CEH2` Non-Vacuity Byte Payloads (`Cec.Ref.NvPayloads`)

Strictly pure `Ref/` byte literals (`0` imports, `0` proofs) extracted from `Cec.Proofs.FullNv`
so FastInterp executables (`fastinterp_bench`) can reference `nvProbBs` without pulling proof or
slab-interpreter closures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-- Equivalent `CEC2` problem buffer (`n_pi = 1`, `n_gates = 0`, `n_out = 1`, outs `[(2, 2)]`,
`28` bytes = `7` little-endian `u32` words). -/
def nvProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 2, 0, 0, 0 ]

/-- Non-equivalent `CEC2` problem buffer (`n_pi = 1`, `n_gates = 0`, `n_out = 1`, outs `[(2, 3)]`,
`28` bytes = `7` little-endian `u32` words). -/
def nvBadProbBs : List UInt8 :=
  [ 0x43, 0x45, 0x43, 0x32
  , 2, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0
  , 1, 0, 0, 0
  , 2, 0, 0, 0
  , 3, 0, 0, 0 ]

/-- `CEH2` hint stream carrying one `CEC_OP_CEX_PI` record (`n_words = 1`, `bits = [0]`,
`24` bytes = `6` little-endian `u32` words). -/
def nvCexHintsBs : List UInt8 :=
  [ 0x43, 0x45, 0x48, 0x32
  , 1, 0, 0, 0
  , 5, 0, 0, 0
  , 8, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0 ]

end

end LeanQbe.T.Examples.Cec.Ref
