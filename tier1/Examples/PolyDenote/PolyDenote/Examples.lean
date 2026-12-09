module

public import PolyDenote.Spec
public meta import Lean

/-!
# `PolyDenote.Examples`: open-term denotations checked by the kernel

Each example states that the kernel-fast denotation of a byte stream, given as one `Nat` literal,
is a concrete term over the atoms of an arbitrary commutative ring. `kernel_rfl` closes the goal
with `Eq.refl` without asking the elaborator, so the only check is the kernel's: it has to reduce
`denoteK ctx count n` (an open term, because of `ctx`) to the right-hand side.

A record is written as the hex literal `0x<coefficient:16 digits><monomial:16 digits>`; a monomial
slot is `<pow:2 digits><var:2 digits>`, slot 0 in the lowest digits.
-/

set_option autoImplicit false

namespace PolyDenote.Examples

open Lean Lean.Grind Lean.Grind.CommRing

attribute [local instance] Lean.Grind.Ring.intCast

public section

/-- Close `a = b` with `Eq.refl a`, checked by the kernel only. -/
syntax "kernel_rfl" : tactic

end

open Lean.Elab.Tactic Lean.Meta in
elab_rules : tactic
  | `(tactic| kernel_rfl) => withMainContext do
    let goal ← getMainGoal
    let some (_, lhs, _) := (← whnfR (← goal.getType)).eq?
      | throwError "kernel_rfl: the goal is not an equation"
    goal.assign (← mkEqRefl lhs)

variable {α : Type} [CommRing α]

/-- `3 • (x ^ 2 * y) + 5`, in the shape of `Poly.denote`. -/
example (x y : α) :
    denoteK (.branch 1 (.leaf x) (.leaf y)) 2
        0x0000000000000005_0000000000000000_0000000000000003_0000000001010200 =
      (3 : Int) • (x ^ 2 * (y * 1)) + Int.cast (5 : Int) := by
  kernel_rfl

/-- The same bytes in the shape of `Poly.denote'`. -/
example (x y : α) :
    denoteK' (.branch 1 (.leaf x) (.leaf y)) 2
        0x0000000000000005_0000000000000000_0000000000000003_0000000001010200 =
      (3 : Int) • (x ^ 2 * y) + Int.cast (5 : Int) := by
  kernel_rfl

/-- `x * y - 7 • z ^ 3`: a coefficient `1`, a negative coefficient, three atoms. -/
example (x y z : α) :
    denoteK' (.branch 1 (.leaf x) (.branch 2 (.leaf y) (.leaf z))) 2
        0xFFFFFFFFFFFFFFF9_0000000000000302_0000000000000001_0000000001010100 =
      x * y + (-7 : Int) • z ^ 3 := by
  kernel_rfl

/-- Zero records denote `0`. -/
example (x : α) : denoteK (.leaf x) 0 0 = Int.cast (0 : Int) := by
  kernel_rfl

/-- The two shapes agree as ring elements for every stream. -/
example (ctx : Context α) (count n : Nat) : denoteK' ctx count n = denoteK ctx count n :=
  denoteK'_eq_denoteK ctx count n

/-- The denotation is `Poly.denote` of the decoded structured polynomial. -/
example (ctx : Context α) (count n : Nat) :
    denoteK ctx count n = (polyOf count n).denote ctx :=
  denoteK_eq ctx count n

end PolyDenote.Examples
