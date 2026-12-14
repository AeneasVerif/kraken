/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Arisca.Spec.Core

/-!
# Shared WasmFull Host Descriptor Predicates (`Arisca.Spec.Module.Base`)

Host descriptor separation predicates `arAigDescMem` (`32 B`) and `arBytesDescMem` (`24 B`).
Zero `: Spec` contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Module

open LeanQbe.T

/-- Separation predicate for the 32-byte host `ArAigDesc` struct (`[aig, olit, M, I, A, O]`). -/
@[expose] def arAigDescMem (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) : Mem 64 → Prop :=
  cell64 p aigPtr ⋆
  cell64 (p + 8#64) olitPtr ⋆
  cell (t := i32) (p + 16#64) M ⋆
  cell (t := i32) (p + 20#64) I ⋆
  cell (t := i32) (p + 24#64) A ⋆
  cell (t := i32) (p + 28#64) O

/-- Separation predicate for the 24-byte host `ArBytesDesc` struct (`[aig, aig_len, spec]`). -/
@[expose] def arBytesDescMem (p aigPtr aigLen spec : BitVec 64) : Mem 64 → Prop :=
  cell64 p aigPtr ⋆
  cell64 (p + 8#64) aigLen ⋆
  cell64 (p + 16#64) spec

end LeanQbe.T.Examples.Arisca.Spec.Module

end
