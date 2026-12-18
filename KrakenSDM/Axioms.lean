module

public import KrakenSDM.Proofs.Headline

/-!
# Axioms

The build fails if the headline depends on anything beyond Lean's standard axioms: no `sorry`, no
`native_decide`, no new axiom. `kraken_matches_sdm` uses `proved_matches`, which assembles every
per-instruction theorem, so this covers them all; `proved_matches` is checked on its own too.
-/

/--
info: 'KrakenSDM.Spec.kraken_matches_sdm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenSDM.Spec.kraken_matches_sdm

/--
info: 'KrakenSDM.Spec.proved_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenSDM.Spec.proved_matches
