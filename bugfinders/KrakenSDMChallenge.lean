module

public import KrakenSDM.Statement
public import KrakenSDM.Scope

open Kraken.X64

/-!
# The KrakenSDM headline, as a challenge for `lake comparator`

This file is trusted, and is meant to be read. It states the headline of `KrakenSDM`
(`bugfinders/KrakenSDM/README.md`, "What is claimed") with `sorry` in place of the proof, together
with the two theorems that say what the headline leaves out: every instruction is in the encoder's
scope or in the ledger `Instr.knownGap`, and nothing is in both. It imports only what these
statements need: `KrakenSDM.Statement` and, through it, Kraken's semantics, the generated model of
Intel's spec and the encoder, and `KrakenSDM.Scope`, the ledger (`bugfinders/KrakenSDM/TRUST.md`
lists them). No proof file is imported.

`lake comparator --config bugfinders/KrakenSDM/comparator.json` builds this module and
the real development, `KrakenSDM.Proofs.Headline`, in a sandbox, and accepts only if each theorem
below has the same statement in both, every definition the statement uses (transitively) is the
same in both, the proof uses only Lean's standard axioms, and the kernel accepts it. So a proof file
cannot redefine or shadow anything the statement means, and the statement cannot change silently:
a change to the headline, or to anything it uses, has to be made here too
(`bugfinders/KrakenSDM/CONTRIBUTING.md`).

This module is its own library (`KrakenSDMChallenge` in `lakefile.toml`), outside `KrakenSDM`, so
`lake build KrakenSDM` never builds it; nothing imports it.
-/

namespace KrakenSDM.Spec

/-- Every Kraken x64 instruction outside `Instr.excluded` agrees with Intel's spec, with an encoding
of a fixed length (`Statement.lean`). Proved in `bugfinders/KrakenSDM/Proofs/Headline.lean`. -/
public theorem kraken_matches_sdm (i : Instr) (h : i.excluded = false) :
    MatchesSDM i ∧ Placeable i := by
  sorry

/-- The headline is vacuous outside the encoder's scope (`Instr.inScope`), so what it leaves out is
part of what is claimed: every instruction is in scope or listed, with its reason, in the ledger
`Instr.knownGap` (`Scope.lean`). A new Kraken constructor or operand shape that is in neither fails
the proof. Proved in `bugfinders/KrakenSDM/Proofs/Scope.lean`. -/
public theorem scope_total (i : Instr) : i.inScope = true ∨ i.knownGap = true := by
  sorry

/-- The ledger lists nothing that is in scope, so it is exactly what the headline leaves out. -/
public theorem knownGap_not_inScope (i : Instr) (h : i.knownGap = true) : i.inScope = false := by
  sorry

end KrakenSDM.Spec
