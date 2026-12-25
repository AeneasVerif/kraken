# Guidelines

## Code

- **No dead code.** All features, semantics, theorems, and definitions should be
  used either directly or by an example or test.
- **No defensive code.** If there is an internal bug (e.g. semantics added
  without extending the parsers, or malformed semantics that break fuzzing), it
  should fail loudly rather than be silently caught.
- **Be consistent.** Match the conventions of the surrounding file and codebase
  (naming, layout, and idioms) rather than mixing multiple ways of doing the
  same thing; consistent code reduces review friction and makes automation more
  reliable. Explicit rules in these guidelines take precedence over legacy code,
  so do not copy outdated patterns just for local consistency.

## Semantics

- **Do not model assembly validation.** Kraken does not model
  [which assembly programs are encodable](https://godbolt.org/z/Mb5YzbxMG): it
  is allowed to parse and interpret instructions that an assembler or machine
  would reject, provided that any program that *does* assemble for real hardware
  satisfies its proven specification.
  - **Prefer simple, uniform syntax and semantics over encoding ISA
    restrictions.** For example, x64 instructions such as `lea`, `cmov*`, and
    `adcx` have no 8-bit form on hardware (and `adcx` also has no 16-bit form),
    yet Kraken's AST and parser intentionally accept 8-bit registers for them
    (e.g. `lea (%rax), %al`, `adcx %al, %bl`) and interpret them uniformly rather
    than adding per-instruction width restrictions. Similarly, `mov` allows
    memory-to-memory moves in the semantics even though an assembler rejects
    them.
  - **Enforce operand restrictions to simplify the semantics, not to mimic an
    assembler.** For example, ruling out a memory operand in a register-only
    position (such as the destination of `lea` or `cmov*`) avoids modeling a
    memory write there.
  - **Never clash with real ISA behavior or assemblable undefined behavior.**
    Incidental extensions must not conflict with actual instructions or with
    forms that *do* assemble on hardware but have undefined behavior (e.g. x64
    `bswap r16`).
- **Keep semantics generic**. Many instructions come in multiple variants for
  different widths (e.g. the `b`, `w`, `d` and `q`) suffixes on x64. The same
  applies to vector instructions, and float-related instructions. Prefer a
  single case of the `Operation` inductive, with a `Width`, `AvxWidth`, or
  `FloatWidth` argument, rather than multiple cases of the inductive. Keeping in
  line with the instructions above, do so even if it means modeling instructions
  that do not exist in a specific width.
- **Keep parsing generic**. Agents will happily add new syntactic categories to
  encode the particular flavor of operands for a new instruction. Don't bother,
  and let your operation parse as a binop, if possible -- less code in the
  parser.
- **Keep semantics close to the SDM, if possible**. The [official
  reference](https://intel.github.io/SDM/sdm.html) has pseudocode. Whenever
  possible, make sure your definitions use the same naming convention and follow
  the pseudocode; as an example,
  [here](https://github.com/AeneasVerif/kraken/blob/0f865454c531a71bcc0eda820c206b62803f9c17/Kraken/X64/Semantics.lean#L894),
  `result`, `i` and `j` match the names used in the SDM, and the definition
  follows the SDM, using a fold over an accumulator instead of mutable variables.
  However, if there's a trivially
  easier way to write the semantics, that's fine, just explain it:
  [here](https://github.com/AeneasVerif/kraken/blob/0f865454c531a71bcc0eda820c206b62803f9c17/Kraken/X64/Semantics.lean#L869),
  the arithmetic + bitwise expression avoids a complicated loop.
- **Use helpers whenever possible.** For SIMD operations, `ofLanes` and the like
  are meant to make it easy to express the semantics, and to make it close to
  the way the SDM states those semantics. Do not hesitate to improve e.g.
  SIMD.lean if easy.
- **Don't add tests to SemanticsTest.lean, if possible.** The
  `SemanticsTests.lean` file is for things that cannot be easily tested at
  runtime (such as reading across the end of a page into unmapped memory).
  Everything else that can be tested at runtime should be in an individual .S
  file.

## Definitions, theorems, and proofs

- **Encapsulate complexity.** Unless necessary for automation, all definitions
  and theorems should encapsulate some data or proof complexity; do not add
  theorems with one-line rewrite proofs or similar.
- **Scope helper lemmas.** Start helper lemmas as `private` in the same file as
  the main lemma. When a general-purpose helper is needed across multiple files,
  move it to `Kraken/ForLean.lean` (or `Kraken/Data/...` for a standalone
  module) so review can ensure it is stated generally enough to eventually
  upstream to Lean.
- **Write resilient proofs.** Avoid scattering `have` statements across proofs,
  since they are brittle to changes in the theorem statement. In general, prefer
  backwards reasoning over forwards reasoning when it avoids spelling out
  intermediate steps. More generally, keep proofs resilient to change as long as
  this does not overly hurt performance (e.g. using non-terminal `simp only`,
  terminal `simp`, or `grind`).

## Tests, examples, and CI

- **Follow unit-test format.** Most tests and example proofs should test one
  thing, make clear what they test, and, if they fail, make clear why. This
  applies both to tests and to examples showing how to prove a particular kind
  of program (e.g. proving a jump), which themselves act as tests.
- **Keep CI deterministic.** Everything that runs in CI must either clearly pass
  or clearly fail. Do not add random functions, flaky tests, or tests or
  examples that can change due to unrelated changes.

## Pull requests

- **Keep PRs small.** Write small PRs when possible and split large changes into
  chains. This makes reviews faster and more reliable, and gets code merged
  faster.
