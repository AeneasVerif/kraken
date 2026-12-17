module

public import KrakenASL.Generated.Encodings

/-!
# One instruction of the spec

Hand-written and trusted (`KrakenASL/TRUST.md`). Arm's ASL gives the decode and execute code of
each instruction class (`Cls.run`, generated), but not the loop that fetches an instruction, picks
its class and advances the PC (`ExecuteA64` is not implemented in the published spec). This file
is that loop for one instruction, given its word and class.

- The class is the encoder's (`Enc`), as Arm's decode tables are not executable ASL. The word is
  checked against the class's encodings from Arm's XML (`Cls.encodings`, generated): a mismatch is
  a model failure, so the theorems also prove that the encoder's word is an encoding of its class.
  That no other instruction's encoding matches the word is `decode_unique`
  (`KrakenASL/Statement.lean`), against every encoding in the XML (`Encoding.all`).
- The PC advances by 4 unless the instruction wrote it (`krakenBranched`, set by every write of
  `_PC` in the generated code).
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

/-- The spec's execution of the instruction `e`: decode and execute its class's function on its
word, then advance the PC by 4 unless the instruction branched. -/
def step (e : Enc) : M Unit := do
  unless e.cls.encodings.any (·.matches e.word) do
    Asl.fail "the word is not an encoding of its class"
  modifyThe St fun s => { s with krakenBranched := false }
  e.cls.run ⟨32, e.word⟩
  unless (← getThe St).krakenBranched do
    modifyThe St fun s => { s with «_PC» := Asl.Bits.add s.«_PC» (Asl.Bits.lit 64 4) }

/-- Every behaviour of the spec running `e` from `σ`: a final state, an ASL exception (a fault),
or a model failure, for each choice of the `ARBITRARY` values. -/
def Arm.run (e : Enc) (σ : St) : Asl.Outcome (Exn × St) (Unit × St) := (step e).run σ

end KrakenASL
