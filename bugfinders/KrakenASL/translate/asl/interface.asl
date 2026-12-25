// KrakenASL: the declarations that Arm's A-profile ASL (release 2026-12)
// uses but does not provide. The implementation-defined interface
// (`ImpDef*`, `Unimplemented`) is declared by the spec itself as `impdef`
// functions; these three are not declared anywhere.
//
// - `IsFeatureImplemented`: which architecture features the processor has.
//   Declared `impdef`, so the Lean translation makes it an oracle (a field of
//   the state, quantified over by the theorems); the body here is only for
//   type-checking, and `aslref` runs supply their own `implementation`.
// - `ReservedEncoding`, `See`: decode markers in instruction pseudocode
//   (a reserved encoding; "see another instruction"). Reaching either is a
//   model failure in the Lean translation.
//
// This file is our own text, not Arm's.

readonly impdef func IsFeatureImplemented(f : Feature) => boolean
begin
    return FALSE;
end;

noreturn func ReservedEncoding()
begin
    unreachable;
end;

func See(s : string)
begin
    return;
end;

// Register-family types. The shared pseudocode uses these as the type of
// an accessor that selects a register by exception level (`SCTLR_EL`,
// `ESR_EL`, ...), but the machine-readable release defines none of them.
// Each is given the layout of its EL1 (or, for stage 2, EL2) register.
// TRUSTED: where the registers of a family differ in layout, a field read
// through the family type uses the EL1 layout. Recorded in TRUST.md.
// translate/famcheck.py (CI) checks every field read or written through a
// family type in the slice against each member register's layout, pinned
// in translate/famcheck-expected.txt; the only differences are proved
// never selected under Inv (Proofs/Family.lean; ASL_FINDINGS.md, finding 3).
type SCTLRType of SCTLR_EL1_Type;
type ESRType of ESR_EL1_Type;
type MAIRType of bits(64);
type PMBSRType of PMBSR_EL1_Type;
type TRBSRType of TRBSR_EL1_Type;
type S1PIRType of PIR_EL1_Type;
type S2PIRType of PIR_EL2_Type;
type S1PORType of POR_EL1_Type;

// Implementation parameters the release uses but does not declare. ASL's
// `config` storage is the language's mechanism for values fixed by the
// implementation; in the Lean translation each becomes a field of the
// universally quantified parameter `C`, constrained only by the range
// written here. The defaults are placeholders for type-checking.
//
// Number of performance-monitor event counters (the PMU allows 0 to 31).
config NUM_PMU_COUNTERS : integer{0..31} = 31;

// The event number `BRBEBranch` passes to `PMUEvent`, which the release
// uses but does not declare. Left unconstrained: `PMUEvent` is cut
// (translate/cuts.txt), and is not reached while branch records are not
// enabled (Inv.noBrbe), so no theorem depends on the value.
config PMU_EVENT_BRB_FILTRATE : bits(16) = Zeros{16};


// Activity-monitor auxiliary counters implemented, as a bit mask (bit i set
// when counter i of group 1 exists; at most 16 counters).
config AMCG1IDR_COUNTER_MASK : integer{0..65535} = 0;
