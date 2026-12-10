/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Machine
public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.TreeBorrows

set_option autoImplicit false

/-!
# Verbatim AeneasBelt MiniRust Operational Semantics TCB (`MiniRustSpec.Upstream.All`)

Umbrella re-export of the upstream AeneasBelt (`minirust-lean/tcb/`) `Specr`
(`namespace Specr`) and `MiniRust` (`namespace MiniRust`) operational semantics TCB:
- `Specr/{ITree,Primitives,Collections}`: `ITree`, `SafeSteps`, `SafeStepsIO`, `SpecInt`,
  `Size`, `Align`, `Endianness`, `SpecList`, `SpecMap`, `SpecSet`.
- `Prelude/{Main,Target}`, `Mem/{Pointer,Interface,IntPtrCast,Basic,Concurrent,TreeBorrows}`:
  `BasicMem`, `ConcurrentMemory`, `TreeBorrowsMemory`, `X86_64`.
- `Lang/{Types,Values,Syntax,Representation,EnumWfCheck,WellFormed,MachineState,StepHelpers,
  LangStep,Machine}`: `Ty.encode`/`decode`, `Program.checkWf`, `Thread.stepLang`,
  `expandNonAtomic`, `stepUntilYield`, `Machine.new`, `Machine.step`, `Machine.SafeProgram`.

Mechanical LeanQbe module-system adaptations only (`0` semantic changes):
`module` / `@[expose] public section` / `public section` wrappers, omission of JSON codecs,
kernel-transparent 1-line `Ord`/`BEq` instances matching `deriving Ord`/`BEq`, and total
`TerminationInfo.summary` / `Ty.tagName` diagnostic strings in place of `reprStr` (`<= std3`).
-/
