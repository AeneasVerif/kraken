/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundOps

/-!
# Promoted-Local to QBE Environment Refinement (`MiniRustSpec.CompileSound`)

Re-exports the QBE-free source semantics (`MiniRustSpec.RegSem`) and value/memory refinement
primitives (`MiniRustSpec.CompileSoundOps`), and defines `RegEnvRel` connecting
`RegFrameState.locals` to QBE `SEnv QVal pf.localSTys` for `CompileSoundMain`/`CompileSoundThm`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

@[expose] public section

/-- Pointwise relation between `RegFrameState.locals` and QBE `SEnv QVal pf.localSTys`. -/
def RegEnvRel (pf : ParsedFn) (locals : SpecMap LocalName (Option (Value BasicProv)))
    (qEnv : SEnv QVal pf.localSTys) : Prop :=
  ∀ nm idx s,
    findLocalIdx pf.localEntries nm = some (idx, s) →
    ∀ v, locals.get nm = some (some v) →
      ∃ sv : SVal QVal s, qEnv.get idx = some ⟨s, sv⟩ ∧ ValRel s v sv.eval

end

end LeanQbe.T.Frontend.MiniRustSpec
