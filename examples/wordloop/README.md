# WordLoop

WordLoop is a very small programming language, formalized in Lean 4 to show one style of language
formalization end to end. Core WordLoop computes on 64-bit words with loops and function calls
with no memory; the `WordLoopMem*` extension adds a verified 64-bit byte-addressed linear memory
layer, 3-`ByteArray` `CallSpec`, sound-interpreter determinism, and a reference interpreter.

The whole development is seven `.lean` files (`3,290` lines: `1,161` in the zero-axiom pure
baseline `WordLoop*` plus `2,129` in the memory-extended `WordLoopMem*` library):

| File | What it contains |
|---|---|
| [WordLoop.lean](WordLoop.lean) | the zero-axiom pure language, its program logic, an interpreter, and the proof that they agree |
| [WordLoopExec.lean](WordLoopExec.lean) | tactics that run a program inside a proof |
| [WordLoopCollatz.lean](WordLoopCollatz.lean) | a worked example: a verified Collatz checker |
| [WordLoopAxioms.lean](WordLoopAxioms.lean) | a build-time check that `WordLoop.lean` uses no axioms |
| [WordLoopMemBase.lean](WordLoopMemBase.lean) | standalone 64-bit partial byte memory (`Mem 64`), little-endian byte serialization, separation logic, and `DomBelow` disjointness |
| [WordLoopMem.lean](WordLoopMem.lean) | memory-extended WordLoop (`load`/`store`/`load8`/`store8`, `letmemUninit`, `letmemLiteral`), 3-ByteArray `CallSpec`, sound-interpreter determinism (`soundCallInterp_det`), and reference interpreter (`refRunCall` / `refEvalCall` / `refInterp_eq_soundCallInterp`) |
| [WordLoopMemDemo.lean](WordLoopMemDemo.lean) | worked 3-ByteArray example with overshift nondeterminism, `letmemLiteral`, `letmemUninit`, `loop`, `call`, and verified singleton `CallSpec` |

Build with `lake build` in this directory (default targets: all seven libraries). The package has
no dependencies beyond Lean core (`Std`).

## The idea: one syntax tree, several readings

A program is written once, with its variables, labels and functions left abstract
(parametric higher-order abstract syntax):

```lean
abbrev Program (as : List type) (r : type) : Type 1 :=
  ∀ (var : type → Type) (label : List type → Type) (fn : List type → type → Type),
    Module var label fn [(as, r)]
```

Each use of the program picks what those three parameters are:

| Reading | variables are | labels are | functions are |
|---|---|---|---|
| Program logic (`Body.Wp`, `Module.Wp`) | words | preconditions (`Pre`) | specs (`FnWp`) |
| Interpreter (`Body.run`, `Module.run`) | words | closures (`XLabel`) | closures (`XFn`) |
| Compiler ([`../wordloop_qbe`](../wordloop_qbe)) | IR variables | IR labels | symbol names |

There is no separate operational semantics. The program logic is the definition of what a program
does, and the other readings are proved against it.

## Reading `WordLoop.lean`

The file has few comments, so here is a map. It is split into named sections.

1. **The language and its logic** (`section var`).
   - `Body` is a function body. Every sub-body is in tail position, so a label is a join point and
     `goto` is a jump. `letin` applies one of six word operations (`Op`: `const`, `add`, `ceq`,
     `shl`, `lshr`, `cult`). `loop init body after` gives `body` two labels: its own (`continue`)
     and the one for `after` (`break`).
   - `Module` is a sequence of constant bindings (`letconst`) and function definitions (`letfn`)
     ending in the exported functions (`export_`).
   - `Body.Wp b Q` says: `b` returns some `v`, and `Q v` holds. `unreach` has no rule, so a
     program with a `Wp` never reaches it.
2. **The interpreter** (`section Interpreter`). Labels and functions become closures parameterized
   by remaining loop `fuel : Nat`; `Module.run` needs no fuel. Each loop round costs one unit of
   fuel, shared along the execution path and passed to calls, which is what makes `Body.run` a
   total Lean function. A run returns `Res.ok v`, `Res.stuck` (undefined behavior) or
   `Res.outOfFuel`.
3. **Relating two readings** (`section Simulation`). `Body.Sim` and `Module.Sim` say that two
   readings of a program are the same syntax tree, with related labels and functions. This is true
   of every program, but Lean cannot derive it from the type alone; the tactic `sim_auto` proves it
   for a given program.
4. **Soundness** (`section Soundness`). `Res.Sat Q r` says a run result `r` is acceptable: `Q v` if
   it is `Res.ok v`, never `Res.stuck`, and anything goes for `Res.outOfFuel`. `Module.sound` proves
   partial soundness for every `fuel`. `Res.Le`, `Body.mono`, `Body.sound_total`, and
   `Module.sound_total` prove total termination: for every precondition-respecting call there exist
   `v` with `Q v` and `fuel₀` such that `f fuel args = .ok v` for all `fuel ≥ fuel₀`.
5. **Programs** (`namespace Program`). The interface used by examples. `Program.Parametric` says
   any two readings of `m` are related by `Module.Sim`. `Program.run_total` proves total
   termination, `Program.run_mono` proves fuel monotonicity (`(m.run fuel₁ args).Le (m.run fuel₂ args)`
   for `fuel₁ ≤ fuel₂`, without needing a `Wp`), `Program.run_ne_outOfFuel` /
   `Program.run_terminates` rule out `.outOfFuel` and `.stuck` for `fuel ≥ fuel₀`, `Program.eval` /
   `Program.eval_sound` constructively find such a fuel and return `v : r.Interp` directly, and
   `Program.exec_sound` / `Program.exec_ne_stuck` handle fixed-fuel (`2 ^ 62`) runs for
   `word_exec` / `word_exec!`.
6. **Proof rules** (`section ProofRules`). Derived rules and tactics for writing `Wp` proofs.

### The loop rule

The rule for `loop` is the one unusual part of the logic:

```lean
| loop (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp (body P_c P_b arg) Q →
    (∀ arg_c, P_c arg_c → Wp (.loop arg_c body after) Q) →
    (∀ arg_b, P_b arg_b → Wp (after arg_b) Q) →
    Wp (.loop arg body after) Q
```

It proves one round from `arg`, in which `body` may continue only with arguments in `P_c`, and
then asks for a `Wp` of the loop restarted from each of those. The derivation therefore unrolls the
loop, and because derivations are well-founded, a loop that has a `Wp` terminates. No measure
appears in the rule.

Two theorems make this concrete:

- `Body.Wp.loop_measure` derives the familiar rule with an invariant and a decreasing measure.
- `Body.Wp.not_diverge` shows that the loop whose body is just `goto continue` has no `Wp` at all.

## Proof by execution

`Program.exec_sound` turns a run into a theorem. The tactics in `WordLoopExec.lean` supply the run:

```lean
theorem collatz_27 : collatzReachesOne 200 27 := by
  word_exec h := collatzMod (27, 200, ())   -- h : collatzMod.exec (27, 200, ()) = .ok 1
  exact collatz_of_exec h
```

| Tactic | The run is proved by | Trusted beyond the Lean kernel |
|---|---|---|
| `word_exec` | `decide +kernel` | nothing |
| `word_exec!` | `native_decide` | the Lean compiler and its evaluator |

Neither tactic is trusted: each only finds the returned value and then asks a standard tactic to
prove the run.

## Axioms

| Part | Axioms used |
|---|---|
| Everything in `WordLoop.lean`, including `Module.sound`, `Program.run_total`, `Program.eval`, and `Program.exec_sound` | none |
| A run proved by `word_exec` | none |
| The `Wp` proof of the Collatz example | `propext`, `Classical.choice`, `Quot.sound` (from `omega`, `bv_omega`, `simp`) |
| A run proved by `word_exec!` | one more, stating what the compiled run returned |

`WordLoopAxioms.lean` fails the build if a declaration of `WordLoop.lean` starts using an axiom. It
skips the `injEq` lemmas Lean generates for each constructor, which nothing here uses.

## Details worth knowing

- **`lshr64`.** Logical shift right is written out by hand because Lean core's definition of `>>>`
  on `BitVec` depends on `propext`, which would otherwise show up in every run.
- **Shifts.** `shl` and `lshr` leave the result unspecified when the shift amount is 64 or more.
- **Fuel.** `Program.run` takes an explicit loop `fuel : Nat`; `Program.exec` runs with
  `fuel = 2 ^ 62`, which no tactic run exhausts in practice.
- **Total correctness.** For any verified program and precondition-respecting call,
  `Program.run_total` proves there exist a return value `v` satisfying `Q v` and a fuel threshold
  `fuel₀` such that `m.run fuel args = .ok v` for all `fuel ≥ fuel₀` (never `Res.outOfFuel` and
  never `Res.stuck`). `Program.eval` constructively searches for such a fuel and returns
  `v : r.Interp` directly with zero axioms. Fixed-fuel `Program.exec` (`2 ^ 62`) cannot be proved
  `≠ .outOfFuel` for all verified programs because a verified `2 ^ 64`-round countdown loop needs
  more than `2 ^ 62` steps.
- **Module system.** `WordLoop.lean` is a Lean `module` whose contents sit in one
  `@[expose] public section`, so that other files can unfold its definitions.
