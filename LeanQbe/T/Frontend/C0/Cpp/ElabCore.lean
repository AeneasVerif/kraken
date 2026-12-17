/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import Std.Data.HashMap.Basic

/-!
# C++0 Core Driver Configuration & Pure Pipeline Helpers (`ElabCore`)

Pure (non-`meta`) foundation module re-exporting the PR-CPP-1 C++0 pipeline
(`Syntax`, `Lexer`, `Parser`, `EmitC0`, `Mangle`, `ConstRef`), option configuration
(`Cpp0DeclOptsCfg`), and pure compilation/desugaring entry points:
* `compileCpp0CoreToC0Str`: compile C++0 source to readable desugared C0 source string.
* `compileCpp0CoreStructsOnly`: compile C++0 source to C0 struct/union/enum declarations only.
* `lowerCpp0CoreToLModule`: compile & lower C++0 source directly to `C0.LModule`.

For `CommandElabM` meta elaborators (`elabCpp0TU`, `elabCpp0ModuleWith`,
`elabCpp0RecordBytesWith`, `elabCpp0DeclAndRecordBytesWith`, `cpp0_core_*!`),
import `LeanQbe.T.Frontend.C0.Cpp.CoreElab` (named `*Elab.lean` per LeanQbe's M3
module-system firewall convention).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Optional implicit context parameter threaded at parameter slot 0 of every non-`extern "C"`,
non-C-ABI-`fnPtr` function, method, constructor, destructor, lambda, and synthesized helper in a
C++0 translation unit (e.g., `contextParam := ("__lk_rt", "LkRuntime *")`). -/
public structure ContextParamCfg : Type where
  name : String
  tyStr : String
  deriving Repr, BEq, Inhabited

/-- Parsed options shared by `cpp0_core_decl!` and `cpp0_decl!` commands. -/
public structure Cpp0DeclOptsCfg : Type where
  emitWf : Bool := false
  pruneInline : Bool := false
  flattenElseIf : Bool := false
  balancedSwitch : Bool := true
  cyclic : Bool := false
  forceCompact : Bool := false
  forceExpose : Bool := false
  realFnPtr : Bool := true
  contextParam : Option ContextParamCfg := none
  deriving Repr, BEq, Inhabited

/-- Compile C++0 source with `compile` and pretty-print the desugared `C0.TranslationUnit`. -/
public def desugarCpp0With
    (compile : String → Std.HashMap String String → Except String TranslationUnit)
    (src : String) (headers : Std.HashMap String String := {}) : Except String String := do
  let tu ← compile src headers
  pure (emitC0TU tu)

/-- Compile C++0 source with the PR-CPP-1 core pipeline and emit readable C0 source. -/
public def compileCpp0CoreToC0Str (src : String) (headers : Std.HashMap String String := {})
    (hooks : ResolveHooks := {}) : Except String String :=
  desugarCpp0With (fun s h => compileCpp0Core s h hooks) src headers

/-- Compile C++0 source with the PR-CPP-1 core pipeline and emit C0 structs/enums only
(matching the input expected by `C0.RecordBytesElab.elabC0RecordBytes`). -/
def compileCpp0CoreStructsOnly (src : String) (headers : Std.HashMap String String := {})
    (hooks : ResolveHooks := {}) : Except String String := do
  let tu ← compileCpp0Core src headers hooks
  pure (emitC0StructsOnly tu)

/-- Compile C++0 source with the PR-CPP-1 core pipeline and lower all the way to `C0.LModule`. -/
def lowerCpp0CoreToLModule (src : String) (headers : Std.HashMap String String := {})
    (hooks : ResolveHooks := {}) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true) : Except String LModule := do
  let tu ← compileCpp0Core src headers hooks
  lowerTranslationUnit tu (pruneInline := pruneInline)
    (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

end LeanQbe.T.Frontend.C0.Cpp
