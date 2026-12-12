# WordLoop to QBE

This package shows that [WordLoop](../wordloop) can be soundly compiled, by translating it to
`LeanQbe.T`, the typed QBE-level intermediate representation that LeanQbe's verified compiler
consumes.

| File | What it contains |
|---|---|
| [WordLoopQbe.lean](WordLoopQbe.lean) | the translation and its correctness theorems |
| [WordLoopQbeCollatz.lean](WordLoopQbeCollatz.lean) | the Collatz example as a verified `LeanQbe.T` module |
| [WordLoopQbeConst.lean](WordLoopQbeConst.lean) | a verified `WordLoop` module with chained `letconst` bindings |
| [WordLoopQbeExec.lean](WordLoopQbeExec.lean) | running the compiled Collatz checker inside a proof |
| [WordLoopHost.lean](WordLoopHost.lean) | `qbe_realize collatzUnitT`: compiles the example for the build machine through the `QbeCompiler` library (see below) |
| [WordLoopMemQbe.lean](WordLoopMemQbe.lean) | universal single-pass lowering of memory-extended `WordLoopMem` (`load`/`store`/`load8`/`store8`, `letmemUninit`, `letmemLiteral`) to `LeanQbe.T` (`toT_wf`, `toT_ok_of_moduleWp`, `toT_ok_of_callSpec`) |
| [WordLoopMemFastInterp.lean](WordLoopMemFastInterp.lean) | zero-fallback `FastInterp` (`VM.runSafe` & checked `Pack64VM`) soundness for `WordLoopMem` (`fastInterpCall_sound`, `fastInterpCallInterp`, `fastInterpPack64CallInterp`) and 3-ByteArray call equality with the reference interpreter (`fastInterpCall_eq_refInterp`, `fastInterpPack64Call_eq_refInterp`) |

Build with `lake build` in this directory. The default targets are `WordLoopQbe`,
`WordLoopQbeCollatz`, `WordLoopQbeConst`, `WordLoopMemQbe`, `WordLoopMemFastInterp`, and
`WordLoopQbeExec`, which imports `WordLoopHost`. The package requires `LeanQbe`, `leanqbe_attest`,
`tier1`, and `../wordloop`.

## The translation

`LeanQbe.T` uses the same kind of syntax as WordLoop, so the translation is a third reading of a
program (see the table in the WordLoop README): variables become IR variables, labels become IR
labels, and functions become symbol names.

- `Body.toT` translates a function body, constructor for constructor. A `loop` becomes a group of
  two join points. Comparisons produce an IR `bool`, which is widened back to a word.
- `Module.toT` takes a list of symbol names, names the functions by position, evaluates `letconst`
  chains via `Op.evalT` (materializing constant bindings via `Op.toT`), and collects them into a
  `LeanQbe.T` module.

## The theorems

- `Body.toT_wp`: a `Body.Wp` proof of a body is a `LeanQbe.T.wp` proof of its translation.
- `Module.toT_ok`: a module with a `Module.WpWith` proof (a `Module.Wp` proof with the function
  specs listed) translates to a module that satisfies `LeanQbe.T.ModuleOk`, and its exported
  symbols meet the module's specs. `Module.toT_ok_of_wp` obtains the `Module.WpWith` form from a
  plain `Module.Wp` proof.

`Module.toT_ok` has side conditions. Each is checked per module, in one line:

| Hypothesis | Says | Proved by |
|---|---|---|
| `hw` | the module's `Module.WpWith` proof, with the function specs listed | the `Wp` proof itself |
| `hsim` | the program is parametric | `sim_auto` |
| `hwf` | `LeanQbe.T`'s well-formedness of each function | `t_wf_reify` |
| `hacyc` | names are distinct and calls go to earlier functions | `t_kernel_rfl` |
| `hnames`, `hlen` | the names are distinct, and there are enough of them | `decide` |

## The example

`WordLoopQbeCollatz.lean` applies `Module.toT_ok` to the Collatz program and derives
`collatz_callSpec` and `collatzProc`: the `QbeCallSpec` and `NativeProc` that LeanQbe's native
execution requires of a function.

## Running the compiled code

`WordLoopHost` compiles the translated module with LeanQbe's verified compiler
(`qbe_realize collatzUnitT exports ["collatz_check"]`). The lakefile's `QbeCompiler` library
re-exports `Tier1.Host.QbeCompiler.{X64,Arm64,None}` from `tier1/host/{x64,arm64,none}/`, chosen by
`LEANQBE_NATIVE_HOST` (`none`, `x64`, `arm64`) or else by the build platform. Under `none`,
`qbe_realize` registers nothing.

`WordLoopQbeExec.lean` then proves Collatz statements with the tactic `qbe_collatz`, which runs
`collatz_check` through `LeanQbe.Attest.runExec`:

```lean
theorem collatz_837799 : collatzReachesOne 1000 837799 := by qbe_collatz
```

| Where it runs | How | Axiom added to the proof |
|---|---|---|
| a host that `WordLoopHost` compiled for | native machine code | one `_native_obs` |
| any other host, or with `-Dleanqbe.exec.policy=interp` | LeanQbe's verified interpreter | one `_interp_obs` |

The axiom states what the run returned. Compare this with `word_exec` in the WordLoop package,
which needs no axiom but evaluates in the Lean kernel.

With `-Dleanqbe.exec.policy=kernel` LeanQbe evaluates in the kernel instead and adds no axiom.

Step 9 of `scripts/native_ci.sh` builds this package and runs `WordLoopQbeExec.lean` in the auto,
forced-interp, and host/none modes.

## Limits

- The proofs use the fact that WordLoop has a single type.
