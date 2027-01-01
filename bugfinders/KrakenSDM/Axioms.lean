module

public import KrakenSDM.Proofs.Headline
public import KrakenSDM.Proofs.Scope
public import KrakenSDM.Coverage

open Kraken.X64

/-!
# Axioms

The build fails if the headline depends on anything beyond Lean's standard axioms: no `sorry`, no
`native_decide`, no new axiom. `kraken_matches_sdm` uses `proved_matches`, which assembles every
per-instruction theorem, so this covers them all; `proved_matches` is checked on its own too, as
are the scope ledger (`scope_total`, `knownGap_not_inScope`) and the coverage witnesses
(`witnesses_ok`).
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

/--
info: 'KrakenSDM.Spec.scope_total' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenSDM.Spec.scope_total

/--
info: 'KrakenSDM.Spec.knownGap_not_inScope' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenSDM.Spec.knownGap_not_inScope

/--
info: 'KrakenSDM.Spec.witnesses_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenSDM.Spec.witnesses_ok
