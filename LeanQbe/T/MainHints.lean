module

public import LeanQbe.T.Main
public import LeanQbe.T.Spill

/-!
# Untrusted Heuristic Hint Driver

Provides `Fn.computeHints` outside `LeanQbe.T.Main` so heuristic edits to `Live`/`Spill` do
not invalidate the verified compiler driver or precomputed-oracle cert builds.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-- Compute register-allocation / spill hints for `f.mid lt`. For meta/CLI hint splicing ONLY;
never invoked inside `compileFn`, `compile`, or `compileModule`. -/
def Fn.computeHints (I : Isa) (lt : LegalTarget) (f : Fn) : I.Hints :=
  Spill.hints I (f.mid lt)

/-- Compute register-allocation / spill hints for `Fn.midWithPassCfg cfg lt f`. -/
def Fn.computeHintsWithPassCfg (cfg : PassCfg) (I : Isa) (lt : LegalTarget) (f : Fn) : I.Hints :=
  Spill.hints I (Fn.midWithPassCfg cfg lt f)

/-- Compute register-allocation / spill hints for `f.midTables lt` (`.callTable`-aware). -/
def Fn.computeHintsTables (I : Isa) (lt : LegalTarget) (f : Fn) : I.Hints :=
  Spill.hints I (f.midTables lt)

/-- Non-`optParam` wrapper around `Spill.hints` (`Fn → I.Hints`) for dynamic meta cert
resolution without importing `Spill` or `MainHints` in `MainCert*`. -/
def spillHintsFn (I : Isa) (f : Fn) : I.Hints :=
  Spill.hints I f

end LeanQbe.T
