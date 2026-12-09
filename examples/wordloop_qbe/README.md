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
| [WordLoopHost.lean](WordLoopHost.lean) | compiles the example for the build machine via `tier1/` (`Tier1.Host.QbeCompiler`), or does nothing on `host/none` |

Build with `lake build` in this directory.

## The translation

`LeanQbe.T` uses the same kind of syntax as WordLoop, so the translation is a third reading of a
program (see the table in the WordLoop README): variables become IR variables, labels become IR
labels, and functions become symbol names.

- `Body.toT` translates a function body, constructor for constructor. A `loop` becomes a group of
  two join points. Comparisons produce an IR `bool`, which is widened back to a word.
- `Module.toT` names the functions by position, evaluates `letconst` chains via `Op.evalT`
  (materializing constant bindings via `Op.toT`), and collects them into a `LeanQbe.T` module.

## The theorems

- `Body.toT_wp`: a `Body.Wp` proof of a body is a `LeanQbe.T.wp` proof of its translation.
- `Module.toT_ok`: a module with a `Module.Wp` proof translates to a module that satisfies
  `LeanQbe.T.ModuleOk`, and its exported symbols meet the module's specs.

`Module.toT_ok` has side conditions. Each is checked per module, in one line:

| Hypothesis | Says | Proved by |
|---|---|---|
| `hw` | the module's `Wp` proof, with the function specs listed | the `Wp` proof itself |
| `hsim` | the program is parametric | `sim_auto` |
| `hwf` | `LeanQbe.T`'s well-formedness of each function | `t_wf_reify` |
| `hacyc` | names are distinct and calls go to earlier functions | `t_kernel_rfl` |
| `hnames`, `hlen` | the names are distinct, and there are enough of them | `decide` |

## The example

`WordLoopQbeCollatz.lean` applies `Module.toT_ok` to the Collatz program and derives
`collatz_callSpec` and `collatzProc`: the `QbeCallSpec` and `NativeProc` that LeanQbe's native
execution requires of a function.

## Running the compiled code

`WordLoopHost` compiles the translated module with LeanQbe's verified compiler (`qbe_realize` via
`Tier1.Host.QbeCompiler` in `tier1/`), which selects x86-64 Linux, AArch64 Linux, or a no-op `none`.

`WordLoopQbeExec.lean` then proves Collatz statements with the tactic `qbe_collatz`, which runs
`collatz_check` through LeanQbe's attestation hook:

```lean
theorem collatz_837799 : collatzReachesOne 1000 837799 := by qbe_collatz
```

| Where it runs | How | Axiom added to the proof |
|---|---|---|
| a host that `WordLoopHost` compiled for | native machine code | one `_native_obs` |
| any other host, or with `-Dleanqbe.exec.policy=interp` | LeanQbe's verified interpreter | one `_interp_obs` |

The axiom states what the run returned. Compare this with `word_exec` in the WordLoop package,
which needs no axiom but evaluates in the Lean kernel.

With `-Dleanqbe.exec.policy=kernel` LeanQbe evaluates in the kernel instead and adds no axiom. That
proves `collatz_27`, but `collatz_837799` runs out of heartbeats.

## Limits

- The proofs use the fact that WordLoop has a single type.
