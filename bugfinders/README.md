# Bug finders

Developments that check Kraken against independent sources: Intel's SDM, Arm's ASL, and hardware.
Each looks for disagreements between Kraken's semantics and those sources; its findings become
issues upstream.

> [!IMPORTANT]
> **An exception to Kraken's usual rigor.** The developments here were written by an AI assistant
> and have not been reviewed line by line by a person, which Kraken otherwise requires of its code.
> Their being here is not a precedent for unreviewed code elsewhere in Kraken.
>
> Nothing in Kraken depends on them: Kraken builds and is tested without them, and none of their
> modules is imported by Kraken. They run nightly in CI, not on every push; a failure opens an
> issue and does not block Kraken's pull requests. A passing run means "no disagreement found",
> not that Kraken's semantics are correct.

- [`KrakenSDM/`](KrakenSDM/README.md): Kraken's x64 semantics against Intel's machine-readable SDM
  spec, with a Lean proof that every instruction in scope agrees with it, a differential test, an
  encoder check against the GNU assembler, and a comparison with hardware. The headline's challenge
  for `lake comparator` is [`KrakenSDMChallenge.lean`](KrakenSDMChallenge.lean).
- [`KrakenASL/`](KrakenASL/README.md): Kraken's AArch64 semantics against Arm's machine-readable
  ASL spec, with a Lean proof that every instruction in scope agrees with it, a differential test
  against the translated spec (itself tested against Arm's reference interpreter), an encoder check
  against GNU as and clang, and a comparison with hardware and QEMU. The headline's challenge for
  `lake comparator` is [`KrakenASLChallenge.lean`](KrakenASLChallenge.lean).

Commands in these developments' documentation run from the repository root.
