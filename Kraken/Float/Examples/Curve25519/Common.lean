module

public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Curve25519.Common: Field Prime $P = 2^{255}-19$, `Fin P` Homomorphisms & Shared Proof Helpers

Shared definitions and proof tactics for `Curve25519.FP64` and `Curve25519.FP80`.
Uses `@[grind hom]` on `Int → Fin P` casts so `grind` reduces modular polynomial goals via
`CommRing (Fin P)` Gröbner bases without explicit quotient witnesses.
-/

namespace Curve25519

open NondetFloatCore WPTactic

/-- The Curve25519 prime modulus $p = 2^{255} - 19$. -/
abbrev P : Nat := 2 ^ 255 - 19
instance : NeZero P := ⟨by decide⟩

section FinP
open Fin.IntCast
variable (a b : Int)

theorem mod_via_fin (h : (a : Fin P) = (b : Fin P)) : a % (P : Int) = b % (P : Int) := by
  grind

@[grind hom] theorem fin_intCast_add : ((a + b : Int) : Fin P) = (a : Fin P) + (b : Fin P) := by
  grind

@[grind hom] theorem fin_intCast_sub : ((a - b : Int) : Fin P) = (a : Fin P) - (b : Fin P) := by
  grind

@[grind hom] theorem fin_intCast_mul : ((a * b : Int) : Fin P) = (a : Fin P) * (b : Fin P) := by
  grind

end FinP

/-- Align a scaled-integer representation `Rep f e1 m1 x` to target exponent `e2`, unifying
equal-exponent rewriting, shifting up (`e1 ≤ e2`), and shifting down (`e1 > e2`). -/
theorem rep_align {f : Format} {e1 e2 m1 m2 : Int} {x : Bits f} (hRep : Rep f e1 m1 x)
    (hMant : if e1 ≤ e2 then m1 = m2 * 2 ^ (e2 - e1).toNat else m1 * 2 ^ (e1 - e2).toNat = m2) :
    Rep f e2 m2 x := by
  split at hMant
  · exact rep_cast_exp (by omega) (rep_shift_up _ hRep hMant)
  · exact rep_eq (rep_shift_down _ (rep_cast_exp (by omega) hRep)) hMant

/-- Split nested conjunction goals without unfolding semireducible predicates (`Rep`, `Bnd`). -/
macro "split_and" : tactic => `(tactic| repeat' with_reducible apply And.intro)

/-- Apply `Exists.intro` with a single-constructor struct witness `⟨?_, ..., ?_⟩`, placing the
proof subgoal first so subsequent `Rep*` hypotheses unify all witness fields automatically. -/
elab "exists_struct" : tactic => do
  let [proof, witness] ← (← Lean.Elab.Tactic.getMainGoal).apply
      (← Lean.Meta.mkConstWithFreshMVarLevels ``Exists.intro)
    | throwError "exists_struct: expected existential goal"
  let fields ← witness.constructor
  Lean.Elab.Tactic.replaceMainGoal (proof :: fields)

/-- Shared proof driver for modular reduction/multiplication theorems (`curve25519_modp`,
`curve25519_carry`, and `curve25519_athlon_mult`): steps the native-CPS kernel with `step_fp`,
unifies the output `IntLimbs*` witness from `Rep*`, checks `Reduced*` bounds, and discharges
the modular congruence via `Fin P` + `grobner`. -/
macro "prove_modp" fn:ident "[" defs:term,* "]" : tactic => `(tactic| (
  simp only [$[$defs:term],*, and_imp]
  intros
  unfold $fn
  step_fp
  try apply ‹∀ _, _ → _›
  exists_struct
  dsimp only [$[$defs:term],*]
  split_and <;> first
  | with_reducible assumption
  | (apply bnd_mono; with_reducible assumption; decide)
  | (apply mod_via_fin; open Fin.IntCast in grobner)))

end Curve25519
