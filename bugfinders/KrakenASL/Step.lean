module

public import KrakenASL.Generated.Encodings

/-!
# One instruction of the spec

Hand-written and trusted (`bugfinders/KrakenASL/TRUST.md`). Arm's ASL gives the decode and execute code of
each instruction class (`Cls.run`, generated), but not the loop that fetches an instruction, picks
its class and advances the PC (`ExecuteA64` is not implemented in the published spec). This file
is that loop for one instruction, given its word and class.

- The class is the encoder's (`Enc`), as Arm's decode tables are not executable ASL. The word is
  checked against the class's encodings from Arm's XML (`Cls.encodings`, generated): a mismatch is
  a model failure, so the theorems also prove that the encoder's word is an encoding of its class.
  A match honours Arm's constraints on fields (`Encoding.matches`: the fixed bits, and none of the
  encoding's exclusions), so the check rejects a word that a constraint excludes from the class.
  That every other encoding in the XML matching the word is of a class the encoder also gives the
  instruction is `decode_covered` (`bugfinders/KrakenASL/Statement.lean`), against every encoding in the XML
  (`Encoding.all`).
- The PC advances by 4 unless the instruction wrote it (`krakenBranched`, set by every write of
  `_PC` in the generated code).
- An instruction can end early by throwing `EndOfInstructionException`. Arm's ASL contains no
  handler for it: the shared pseudocode has no `try`/`catch`, and its top-level execute function
  is an unimplemented stub. This file catches the exception only with reason `Retired`, and takes
  that as the instruction completing normally. That is our reading, not Arm's code. It rests on
  three things: the Arm ARM describes `NOP` as doing nothing except advance the PC by 4, and `NOP`
  ends this way; the exception has two reasons, `Retired` and `Exception`, and `Exception` is
  raised only after exception entry; and the wait-for-interrupt hints raise `Retired` on their path
  with no further operation. The handler runs in the state at the throw (ASL does not undo side
  effects), and then the PC rule above applies. Every other exception, including reason
  `Exception`, stays a fault. In the slice every `Retired` site is reached before any
  architectural write: the `NOP` class and the `NOP` case of the generic hint `HINT` raise it in
  their execute sections, before touching the state, and a CONSTRAINED UNPREDICTABLE case resolved
  as a no-op raises it in decode. The
  differential test's `--step` harness mirrors this handler, so it is not independent evidence for
  the reading. `Proofs/Step.lean` proves that for a class none of whose behaviours throws the
  exception with reason `Retired`, `step` has exactly the outcome it had without the handler
  (`arm_run_noEoi`).
- Fetching is not modelled: the word is given, not read from memory, so instruction aborts,
  breakpoints and PC alignment faults are outside the model (`GAPS.md`).
-/

@[expose] public section

namespace KrakenASL

open Spec

/-- An encoding of an instruction: its class (the spec's decode and execute function) and word. -/
structure Enc where
  cls : Cls
  word : BitVec 32

/-- The handler `step` puts around the class's function: an end of the instruction with reason
`Retired` completes it normally, in the state at the throw; any other exception is rethrown. -/
def completeRetired : Exn → M Unit
  | .EndOfInstructionException { reason := .EndOfInstructionReason_Retired } => pure ()
  | x => throwExn x

/-- The spec's execution of the instruction `e`: decode and execute its class's function on its
word, taking an end of the instruction with reason `Retired` as normal completion (and any other
exception as a fault), then advance the PC by 4 unless the instruction branched. -/
def step (e : Enc) : M Unit := do
  unless e.cls.encodings.any (·.matches e.word) do
    Asl.fail "the word is not an encoding of its class"
  modifyThe St fun s => { s with krakenBranched := false }
  tryCatchExn (e.cls.run ⟨32, e.word⟩) completeRetired
  unless (← getThe St).krakenBranched do
    modifyThe St fun s => { s with «_PC» := Asl.Bits.add s.«_PC» (Asl.Bits.lit 64 4) }

/-- Every behaviour of the spec running `e` from `σ`: a final state, an ASL exception (a fault),
or a model failure, for each choice of the `ARBITRARY` values. -/
def Arm.run (e : Enc) (σ : St) : Asl.Outcome (Exn × St) (Unit × St) := (step e).run σ

end KrakenASL
