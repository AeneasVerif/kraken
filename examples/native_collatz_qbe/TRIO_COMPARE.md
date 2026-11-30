# Trio Compare: Machine-Code vs. Assembly vs. QBE-IR Trust Boundaries

All three tiers verify the exact same bounded-fuel single-input Collatz checker
(`collatz_check(n, fuel) -> rc`) against `collatzReachesOne fuel n`, execute native code via
`LeanQbe.Native` (`Code.load` + `Code.run`), and mint **only** a single non-unique execution
observation axiom when `rc = 1#64`.

## 1. Trust Boundary, Proof Burden, and TCB

| Tier | Verified in Lean (`<= std3`) | Added to TCB vs Tier Above | ISA Imports in Spec |
| :--- | :--- | :--- | :--- |
| **Trio 1: Machine-Code** (`CodeImage` bytes) | IR WP + verified compiler + verified assembler + decode/byte layout | Baseline (`LeanQbe.Native`, OS, CPU hardware, Lean kernel) | Yes (`Kraken.X64`) |
| **Trio 2: Assembly** (`Kraken.X64.Program`) | IR WP + verified compiler (`compileFunc`) to Kraken assembly | **Untrusted assembler** (`as`/encoder) | Yes (`Kraken.X64`) |
| **Trio 3: QBE-IR** (`LeanQbe.T.Module`) | **ONLY** QBE-IR `Func.wp` / `ModuleOk` (`collatzQbe_spec`) | **Untrusted compiler + untrusted assembler** | **Zero** (`0/14` arch-free) |

## 2. Observation Axiom Shapes

Every tier pairs a demonic `wp` specification (`Spec`, asserting every safe run satisfies `Q`) with
a **non-unique** return-observation predicate (`ObservedReturn` / `Returns`) and a 1-line
transfer theorem (`post_of_observed`):

- **Trio 1 (Machine-Code):** `Returns img entry abi ins rc := ∀ Q, CodeImage.Spec img ... Q → Q rc`
- **Trio 2 (Assembly):** `AsmProgram.ObservedReturn prog entry abi ins rc := ∀ Q, prog.Spec ... Q → Q ins rc`
- **Trio 3 (QBE-IR):** `QbeObservedReturn M fn args rc := ∀ Q, QbeSpec M fn args Q → Q rc`

In Trio 3, `#print axioms collatz_27_200` contains **only** the 3 standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) plus the single minted `_leanqbe.collatz_qbe.obs.*` axiom of type
`QbeObservedReturn collatzMod "collatz_check" [27#64, 200#64] 1#64` — zero `sorryAx`, zero
`ofReduceBool`, zero `trustCompiler`, and zero ISA symbols in the axiom or theorem statement.

## 3. Nondeterminism Semantics (Locked Principle)

Observing a single native execution returning `y` does **not** establish that every execution
returns `y`. Under demonic `wp`, `wp c Q` means *every* execution is safe and satisfies `Q`, so
observing `y` tells us **only** that `y` is a *possible* outcome (`∀ Q, Spec Q → Q y`), allowing
`post_of_observed` to deduce `Q y` without asserting uniqueness (`∀ y', ... → y' = y`).

`CollatzQbeDemo.nondet_observed_compat` proves this directly for a 2-outcome nondeterministic
QBE-IR module (`nondetMod` calling `$nondet_bit`): both `QbeObservedReturnIn ... 0#64` and
`QbeObservedReturnIn ... 1#64` hold simultaneously without contradiction, and `post_of_observed`
soundly transfers any `QbeSpecIn`-proved postcondition `Q` to each observed outcome.

## 4. Architecture Independence & Effort Tradeoff

Because `LeanQbe/T/Examples/CollatzQbeDemo.lean` (`< 200` lines) operates purely at the typed
QBE-IR level (`LeanQbe.T.Module`), it passes LeanQbe's `0/14` cross-ISA firewall with zero
architecture-specific imports (`Kraken.X64` / `Kraken.AArch64`), while `CollatzQbeExec.lean`
isolates the untrusted x86-64 compiler + `as` + `LeanQbe.Native` execution inside `meta section`.
Moving the trust boundary up to QBE-IR eliminates compiler and assembler verification proofs at the
exact cost of placing the compiler and assembler into the TCB.
