module

public import KrakenASL.Proofs.Headline
public import KrakenASL.Proofs.Scope
public import KrakenASL.Proofs.Family
public import KrakenASL.Proofs.RecLimit
public import KrakenASL.Proofs.ShiftS
public import KrakenASL.Coverage

/-!
# Axioms

The build fails if a headline theorem depends on anything beyond Lean's standard axioms: no
`sorry`, no `native_decide`, no new axiom. Checked: the headline theorems of `Statement.lean`
(`kraken_matches_asl`, which assembles every per-instruction theorem, and its unfoldings
`kraken_sound` and `kraken_complete`; `scope_encoded`, `decode_covered`, `decode_unique_of_ne_nop`,
`witness_ok`, `witness_tbi_ok`, `witness_linux_ok`, `witness_linux_guest_ok`,
`unpredictable_justified`, `unpredictable_unsound`,
`features_needed`, `features_needed_unsound`, `completePre_needed`), the scope
ledger (`scope_total`, `knownGap_not_inScope`), the dead shapes (`deadShape_not_encodable`,
`encodable_of_not_deadShape`), the coverage witnesses (`witnesses_ok`), the
register-family theorem (`sctlr_elx_inv`, `ASL_FINDINGS.md`, finding 3), the recursion-limit
theorems (`unroll_indep`, `with_indep`, `ELUsingAArch32_rec_ge`, findings 9 and 22), and that the
encoder's shift helpers kept their meaning (`memShiftS_eq_wild`, `narrowShiftS_eq_wild`).

This file is part of `lake build KrakenASL`, so a changed axiom list fails the build.
-/

/--
info: 'KrakenASL.kraken_matches_asl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.kraken_matches_asl

/--
info: 'KrakenASL.kraken_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.kraken_sound

/--
info: 'KrakenASL.kraken_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.kraken_complete

/--
info: 'KrakenASL.scope_encoded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.scope_encoded

/--
info: 'KrakenASL.decode_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.decode_covered

/--
info: 'KrakenASL.decode_unique_of_ne_nop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.decode_unique_of_ne_nop

/--
info: 'KrakenASL.witness_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.witness_ok

/--
info: 'KrakenASL.witness_tbi_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.witness_tbi_ok

/--
info: 'KrakenASL.witness_linux_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.witness_linux_ok

/--
info: 'KrakenASL.witness_linux_guest_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.witness_linux_guest_ok

/--
info: 'KrakenASL.unpredictable_justified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.unpredictable_justified

/--
info: 'KrakenASL.unpredictable_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.unpredictable_unsound

/--
info: 'KrakenASL.features_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.features_needed

/--
info: 'KrakenASL.features_needed_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.features_needed_unsound

/--
info: 'KrakenASL.completePre_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.completePre_needed

/--
info: 'KrakenASL.scope_total' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenASL.scope_total

/--
info: 'KrakenASL.knownGap_not_inScope' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenASL.knownGap_not_inScope

/--
info: 'KrakenASL.deadShape_not_encodable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.deadShape_not_encodable

/--
info: 'KrakenASL.encodable_of_not_deadShape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.encodable_of_not_deadShape

/--
info: 'KrakenASL.witnesses_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.witnesses_ok

/--
info: 'KrakenASL.Proofs.sctlr_elx_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.Proofs.sctlr_elx_inv

/--
info: 'KrakenASL.Proofs.unroll_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.Proofs.unroll_indep

/--
info: 'KrakenASL.Proofs.with_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.Proofs.with_indep

/--
info: 'KrakenASL.Proofs.ELUsingAArch32_rec_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenASL.Proofs.ELUsingAArch32_rec_ge

/--
info: 'KrakenASL.Proofs.memShiftS_eq_wild' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenASL.Proofs.memShiftS_eq_wild

/--
info: 'KrakenASL.Proofs.narrowShiftS_eq_wild' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms KrakenASL.Proofs.narrowShiftS_eq_wild
