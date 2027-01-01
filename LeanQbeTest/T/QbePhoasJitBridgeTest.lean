/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.QbePhoasJitBridge
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Examples.Native.ThreeBufMix
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Native.Std3Guard

/-!
# PHOAS JIT Compiler + Assembler Bridge Parity Tests (`QbePhoasJitBridgeTest`)

Certifies:
1. `assembleX64CodeImageFast_eq` (`rfl`, `<= std3`): the bridge's minimal-import assembler
   entrypoint is definitionally identical to
   `LeanQbe.T.Amd64.AsmV2.NativeBridge.assembleX64CodeImage`.
2. `threeBufMod` passes `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.QbePhoasJitBridgeTest

open LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native.QbePhoasJitBridge
open LeanQbe.T.Examples.Native.ThreeBufMix

/-- Certifies that the bridge's minimal-import assembler entrypoint is definitionally identical
to the verified `NativeBridge.assembleX64CodeImage`. -/
theorem assembleX64CodeImageFast_eq (rc : RelaxChoices) (globals : List String)
    (prog : Kraken.X64.Program) :
    assembleX64CodeImageFast rc globals prog = assembleX64CodeImage rc globals prog :=
  rfl

#assert_std3 assembleX64CodeImageFast_eq
#assert_std3 threeBufMod

end LeanQbeTest.T.QbePhoasJitBridgeTest
