module

public import KrakenASL.Scope

open Kraken.AArch64

/-!
# The scope ledger is the complement of the scope

`Instr.knownGap` (`Scope.lean`) lists the instructions outside `Instr.inScope` by reason. This file
proves that the list is exact: every instruction is in scope or in the ledger (`scope_total`), and
none is in both (`knownGap_not_inScope`). The proof splits on the constructor and on each operand
that `Instr.inScope` looks inside, so a new constructor or operand shape outside the scope and not
in the ledger breaks it.
-/

public section

namespace KrakenASL

/-- The ledger is exactly the complement of the scope. -/
theorem knownGap_eq (i : Instr) : i.knownGap = !i.inScope := by
  obtain ⟨w, op⟩ := i
  -- Split each operand that `Instr.inScope` looks inside into all of its forms.
  cases op with
  | LDR _ src | LDRSW _ src => rcases src with ⟨_, ⟨_, _ | ⟨_ | _⟩⟩ | _⟩ | (_ | _) <;> rfl
  | STR _ a | LDRB _ a | STRB _ a | LDRH _ a | STRH _ a | LDRSB _ a | LDRSH _ a | PRFM _ a
  | LDP _ _ a | STP _ _ a | LDPSW _ _ a => rcases a with ⟨_, ⟨_, _ | ⟨_ | _⟩⟩ | _⟩ <;> rfl
  | ADD_e _ _ s | ADDS_e _ _ s | SUB_e _ _ s | SUBS_e _ _ s => cases s <;> rfl
  | _ => rfl

/-- Every instruction is in the encoder's scope or in the ledger of known gaps, with its reason. -/
theorem scope_total (i : Instr) : i.inScope = true ∨ i.knownGap = true := by
  rw [knownGap_eq]; cases i.inScope <;> simp

/-- No instruction is both in scope and in the ledger. -/
theorem knownGap_not_inScope (i : Instr) (h : i.knownGap = true) : i.inScope = false := by
  rw [knownGap_eq] at h; simpa using h

end KrakenASL
