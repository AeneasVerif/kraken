module

public import KrakenASL.Statement
public import KrakenASL.Scope

open Kraken.AArch64

/-!
# The KrakenASL headline, as a challenge for `lake comparator`

This file is trusted, and is meant to be read. It states the headline theorems of `KrakenASL`
(`bugfinders/KrakenASL/Statement.lean`, "How the pieces are named") with `sorry` in place of the
proofs, together with the two theorems that say what the headline leaves out: every instruction is
in the encoder's scope or in the ledger `Instr.knownGap`, and nothing is in both; and the two that
say which shapes in scope have no encoding at any placement (`Instr.deadShape`). It imports only
what these statements need: `KrakenASL.Statement` and, through it, Kraken's semantics, the
generated model of Arm's spec, the encoder and the table of features each class needs
(`KrakenASL.Features`), and `KrakenASL.Scope`, the ledger
(`bugfinders/KrakenASL/TRUST.md` lists them). No proof file is imported.

`lake comparator --config bugfinders/KrakenASL/comparator.json` builds this module and the real
development, `KrakenASL.Proofs.Headline`, in a sandbox, and accepts only if each theorem below has
the same statement in both, every definition the statement uses (transitively) is the same in both,
the proof uses only Lean's standard axioms, and the kernel accepts it. So a proof file cannot
redefine or shadow anything the statement means, and the statement cannot change silently: a change
to the headline, or to anything it uses, has to be made here too
(`bugfinders/KrakenASL/CONTRIBUTING.md`).

This module is its own library (`KrakenASLChallenge` in `lakefile.toml`), outside `KrakenASL`, so
`lake build KrakenASL` never builds it; nothing imports it.
-/

namespace KrakenASL

open Spec

/-- Every Kraken AArch64 instruction outside `Instr.excluded` agrees with Arm's spec
(`Statement.lean`, `MatchesASL`), for each of its encodings: so vacuously for an instruction the
encoder does not encode (`scope_encoded`, `scope_total` below). Proved in
`bugfinders/KrakenASL/Proofs/Headline.lean`. -/
public theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i := by
  sorry

/-- Soundness, `kraken_matches_asl` with its definitions unfolded (`Statement.lean`, "The theorems,
spelled out"). -/
public theorem kraken_sound [Labels] (i : Instr) (hx : i.excluded = false)
    (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)
    (e : Enc) (he : e ∈ encode i (·.interp! p))
    (s : MachineData) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ) (hfeat : FeaturesOK e σ)
    (post : MachineState → Prop) (hk : (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st)) :
    (Arm.run e σ).All
      (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ σ'.frame = σ.frame ∧
          ∃ st', Rel st' σ' ∧ post st')
      (fun _ => False) := by
  sorry

/-- Completeness, the converse, unfolded likewise. -/
public theorem kraken_complete [Labels] (i : Instr) (hx : i.excluded = false)
    (hp : imprecise i = false)
    (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)
    (e : Enc) (he : e ∈ encode i (·.interp! p))
    (s : MachineData) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ)
    (post : MachineState → Prop) (hpre : CompletePre i s σ)
    (hs : (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False)) :
    (Kraken.run i s p).All (fun st => Low st.pc.toBitVec → post st) := by
  sorry

/-- What is in scope, with constants that fit, has an encoding, and nothing else does: the
headline is not vacuous there. -/
public theorem scope_encoded : ScopeEncoded := by
  sorry

/-- Every encoding in Arm's XML that matches a word the encoder produces is of a class proved for
that word. -/
public theorem decode_covered : DecodeCovered := by
  sorry

/-- One class per word, but for `NOP`. -/
public theorem decode_unique_of_ne_nop : DecodeUniqueExceptNop := by
  sorry

/-- The hypotheses about states can be met. -/
public theorem witness_ok : Satisfiable := by
  sorry

/-- The hypotheses can also be met with top-byte-ignore on, as on Linux. -/
public theorem witness_tbi_ok : SatisfiableTBI := by
  sorry

/-- The hypotheses can also be met on a Linux host with VHE, EL3 and the features of a recent
processor, configured as Linux and firmware configure it. -/
public theorem witness_linux_ok : SatisfiableLinux := by
  sorry

/-- And in a KVM guest on such a processor, with EL0 in the EL1&0 regime. -/
public theorem witness_linux_guest_ok : SatisfiableLinuxGuest := by
  sorry

/-- Kraken is unsound for every instruction of `Instr.unpredictable` the encoder encodes, so the
exclusion is no wider than it must be. -/
public theorem unpredictable_justified : UnpredictableJustified := by
  sorry

/-- So no soundness theorem holds for an instruction of `Instr.unpredictable` at a user-space
placement (the next instruction's address is `Low`): `SoundFor` fails for each of its encodings. -/
public theorem unpredictable_unsound [Labels] (i : Instr) (hu : i.unpredictable = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode i (·.interp! p)) (hp : p.upper = p.lower + 4)
    (hl : Low p.upper.toBitVec) : ¬ SoundFor i e p := by
  sorry

/-- Every feature an encoding's class is assumed to need (`Cls.requires`) is needed: without it
the spec raises an Undefined Instruction exception where Kraken runs on. Vacuous today: no class
in scope needs a feature. -/
public theorem features_needed : FeaturesNeeded := by
  sorry

/-- Completeness's per-instruction assumption (`CompletePre`) is needed wherever it is made: without
it, completeness is false for that instruction. -/
public theorem completePre_needed : CompletePreNeeded := by
  sorry

/-- The headline is vacuous outside the encoder's scope (`Instr.inScope`), so what it leaves out is
part of what is claimed: every instruction is in scope or listed, with its reason, in the ledger
`Instr.knownGap` (`Scope.lean`). A new Kraken constructor or operand shape that is in neither fails
the build. Proved in `bugfinders/KrakenASL/Proofs/Scope.lean`. -/
public theorem scope_total (i : Instr) : i.inScope = true ∨ i.knownGap = true := by
  sorry

/-- The ledger lists nothing that is in scope, so it is exactly what the headline leaves out. -/
public theorem knownGap_not_inScope (i : Instr) (h : i.knownGap = true) : i.inScope = false := by
  sorry

/-- Inside the scope, the headline is also vacuous for a shape the encoder rejects at every
placement. `Instr.deadShape` (`Scope.lean`) lists those shapes with a reason each, and this
theorem proves that each has no encoding under the headline's valuation, whatever the labels and
wherever the instruction is. Proved in `bugfinders/KrakenASL/Proofs/Scope.lean`. -/
public theorem deadShape_not_encodable (i : Instr) (h : i.deadShape = true) :
    ∀ (_ : Kraken.Labels) (p : Std.Rco Int64), p.upper = p.lower + 4 →
      i.isEncodable (·.interp! p) = false := by
  sorry

/-- The converse, for an instruction whose constants are all literals (`Instr.literalOnly`): a
shape in scope that is not dead has an encoding at every placement, whatever the labels, so the
headline says something about it. A constant that mentions a label or `.` is never called dead,
and this theorem says nothing about it (`Scope.lean`, "Dead shapes": `l - l + 4096`). -/
public theorem encodable_of_not_deadShape (i : Instr) (hs : i.inScope = true)
    (hl : i.literalOnly = true) (h : i.deadShape = false) :
    ∀ (_ : Kraken.Labels) (p : Std.Rco Int64), p.upper = p.lower + 4 →
      i.isEncodable (·.interp! p) = true := by
  sorry

end KrakenASL
