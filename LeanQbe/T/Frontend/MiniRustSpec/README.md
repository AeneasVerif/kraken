# Verified `MiniRustSpec` Frontend (AeneasBelt Operational Semantics)

`LeanQbe/T/Frontend/MiniRustSpec/` compiles the **verbatim upstream AeneasBelt
MiniRust** MIR AST (`Upstream/**`) into LeanQbe PHOAS IR and proves end-to-end
refinement against the unmodified AeneasBelt operational semantics
(`MiniRust.Machine.new`, `MiniRust.Machine.step`, `ConcurrentMemory`,
`BasicMem X86_64`, `Specr.SafeStepsIO`, and `MiniRust.Machine.SafeProgram`),
all strictly within Lean's 3 standard axioms (`≤ std3`, `0` sorry, `0` unsafe,
audited by `scripts/headlines.d/minirust.txt`).

## Relationship Between `MiniRust/` and `MiniRustSpec/`

LeanQbe currently maintains two complementary Rust MIR frontends:

| Frontend | Source Semantics & TCB | Verified Language Scope | Native Realizations |
| --- | --- | --- | --- |
| [`MiniRust/`](../MiniRust/) (`8` modules) | Self-contained custom MIR AST (`MrITree`/`MrMem`) | Stack `&mut` borrowing (`mrMutRefSwap`), Rust `Option<u64>` enums (`mrOptionAdd`), pointer derefs & `ptrAdd` (`mrSumArray`), full bitwise/shift/cast/div ops, multi-function acyclic `compileProgram_sound` | Closed dual-arch x86-64 & AArch64 `byteSem` across all `4` demos (`NativeMiniRust.lean`) |
| [`MiniRustSpec/`](./) (`44` `.lean` modules, incl. `22` verbatim `Upstream/**` TCB modules, `30,284` LOC; **`99/99`** [`minirust.txt`](../../../../scripts/headlines.d/minirust.txt) `<= std3` headlines) | Unmodified AeneasBelt `MiniRust.Machine.step` / `Machine.new` (`BasicMem X86_64` + `ConcurrentMemory`) | Soundness-verified (`compileFunc_sound_aeneas`, `compileFunc_sound_safeStepsIO_u64_bin`) on `PureLocalScalarFn` (local scalar `u64`/`u8`/`bool`/`unit`, `Validate`, `StorageLive`/`Dead`, `Assign`, `Switch`, `Assume`, `Goto`, `Return`, `Abort`); `CompileWf` additionally covers `Deref`/`Field`/`Index`/`AddrOf`/`Call`/`compileProgram` (`Wf`-only, soundness future work) | Closed dual-arch x86-64 & AArch64 `byteSem` for `mr_spec_gcd` & verbatim 7-local Charon `aeneas_gcd` (`NativeMiniRustSpec.lean`) |

*Convergence note:* LeanQbe's `Expr.stackalloc` (`LeanQbe/T/IL.lean`) enables
future `MiniRustSpec` lowering of address-taken locals without `MiniRust/`'s
trailing `framePtr` ABI parameter.

## Architecture DAG

```text
Upstream/Specr/{ITree,Primitives,Collections}
  └── Upstream/Prelude/{Main,Target}
        └── Upstream/Mem/{Pointer,Interface,IntPtrCast,Basic,Concurrent}
              └── Upstream/Lang/{Types..Machine}         (verbatim AeneasBelt TCB)
                    └── UpstreamWp                       (drops unused TreeBorrows import)
                          ├── StepKit                    (ITree/monad + expandNonAtomic rules)
                          └── Compile (+ PhoasKit) ──► CompileWf (Waves 1-5: CompileSound.olean 823 -> 10 KB, Examples.olean -94.3%)
                                └── RegSem               (WPLemmas/QBE-free promoted-local semantics)
                                      ├── CompileSound{Ops,,Main,Thm} (Waves 1-5: CompileSound.olean 823 -> 10 KB, Examples.olean -94.3%)
                                      └── BasicMemCodec ──► ScalarLangKit (shared LocalSlotSim)
                                            ├── AeneasToReg{Base,}      (Machine → Reg)
                                            ├── RegToAeneas{Base,Stmt,} (Reg → Machine)
                                            └── AeneasProgram{Harness,Sim,Step,Bridge}
                                                  └── BasicMemBridge ──► Examples
                                                        ├── Amd64/Examples/NativeMiniRustSpec
                                                        └── Arm64/Examples/NativeMiniRustSpec
```

## Key Exported Theorems (`scripts/headlines.d/minirust.txt`)

- **`aeneasCallWp_iff_regFuncWp`** (`BasicMemBridge.lean`): QBE-free exact
  bidirectional logical equivalence (`↔`) between `AeneasMachineCallWp`
  (unmodified `MiniRust.Machine.step`) and promoted-local `RegFuncWp` for any
  `PureLocalScalarFn`.
- **`compileFunc_sound_aeneas`** (`BasicMemBridge.lean`): transfers any
  `AeneasMachineCallWp` proof directly to `LeanQbe.T.Func.wp`.
- **`compileFunc_sound_safeStepsIO_u64_bin`** (`BasicMemBridge.lean`): transfers
  an unmodified whole-program coinductive `Specr.SafeStepsIO` theorem on
  `Machine.new (BasicMem X86_64) (mkU64BinHarnessProg fn a b)` to
  `LeanQbe.T.Func.wp`.
- **`aeneasGcd_{x64,arm64}_{spec,consistent,exists_returns}`** and
  **`mrSpecGcd_{x64,arm64}_{spec,consistent,exists_returns}`**: closed host-free
  Kraken x86-64 and AArch64 machine-byte realizations.
