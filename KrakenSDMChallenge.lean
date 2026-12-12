module

public import KrakenSDM.Statement

/-!
# The KrakenSDM headline, as a challenge for `lake comparator`

This file is trusted, and is meant to be read. It states the headline of `KrakenSDM`
(`KrakenSDM/README.md`, "What is claimed") with `sorry` in place of the proof, and imports only
what the statement needs: `KrakenSDM.Statement` and, through it, Kraken's semantics, the generated
model of Intel's spec and the encoder (`KrakenSDM/TRUST.md` lists them). No proof file is imported.

`lake comparator` (configured by `comparator.json` at the repository root) builds this module and
the real development, `KrakenSDM.Proofs.Headline`, in a sandbox, and accepts only if the theorem
below has the same statement in both, every definition the statement uses (transitively) is the
same in both, the proof uses only Lean's standard axioms, and the kernel accepts it. So a proof file
cannot redefine or shadow anything the statement means, and the statement cannot change silently:
a change to the headline, or to anything it uses, has to be made here too
(`KrakenSDM/CONTRIBUTING.md`).

This module is its own library (`KrakenSDMChallenge` in `lakefile.toml`), outside `KrakenSDM`, so
`lake build KrakenSDM` never builds it; nothing imports it.
-/

namespace KrakenSDM.Spec

/-- Every Kraken x64 instruction outside `Instr.excluded` agrees with Intel's spec, with an
encoding of a fixed length (`Statement.lean`). Proved in `KrakenSDM/Proofs/Headline.lean`. -/
public theorem kraken_matches_sdm (i : Instr) (h : i.excluded = false) :
    MatchesSDM i ∧ Placeable i := by
  sorry

end KrakenSDM.Spec
