module

/-!
# Track A Ideal-Integer Expression Trees (`FiatCrypto.Core.Expr`)

Pure expression trees `E` over input limbs with exact integer semantics `E.eval`
(using Euclidean division/modulo for `shr`/`low`, matching `⌊a / 2^k⌋` and `a mod 2^k`),
plus algebra-preserving smart constructors `E.mkAdd` and `E.mkMul` (which pre-scale
right-hand factors by constants, matching fiat-crypto's 64-bit `19 * b_j` form).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Core

/-- Ideal-integer expression over input limbs. -/
inductive E where
  | var (i : Nat)                 -- i-th input limb (lowered as a `load`)
  | const (c : Nat)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | shr (a : E) (k : Nat)         -- ⌊a / 2^k⌋
  | low (a : E) (k : Nat)         -- a mod 2^k
  deriving Repr

/-- Exposed fast structural equality on `E` (checks right child first on binary ops to
short-circuit left-spine carry chains quickly in kernel reduction). -/
def E.beq : E → E → Bool
  | .var i, .var j => i == j
  | .const a, .const b => a == b
  | .add a1 b1, .add a2 b2 => b1.beq b2 && a1.beq a2
  | .sub a1 b1, .sub a2 b2 => b1.beq b2 && a1.beq a2
  | .mul a1 b1, .mul a2 b2 => b1.beq b2 && a1.beq a2
  | .shr a1 k1, .shr a2 k2 => k1 == k2 && a1.beq a2
  | .low a1 k1, .low a2 k2 => k1 == k2 && a1.beq a2
  | _, _ => false

theorem E.beq_refl (e : E) : e.beq e = true := by
  induction e with
  | var i => simp [E.beq]
  | const c => simp [E.beq]
  | add a b iha ihb => simp [E.beq, iha, ihb]
  | sub a b iha ihb => simp [E.beq, iha, ihb]
  | mul a b iha ihb => simp [E.beq, iha, ihb]
  | shr a k iha => simp [E.beq, iha]
  | low a k iha => simp [E.beq, iha]

theorem E.eq_of_beq : ∀ {a b : E}, a.beq b = true → a = b
  | .var i, .var j, h => by simp [E.beq] at h; rw [h]
  | .const c1, .const c2, h => by simp [E.beq] at h; rw [h]
  | .add a1 b1, .add a2 b2, h => by
    simp only [E.beq, Bool.and_eq_true] at h
    rw [E.eq_of_beq h.2, E.eq_of_beq h.1]
  | .sub a1 b1, .sub a2 b2, h => by
    simp only [E.beq, Bool.and_eq_true] at h
    rw [E.eq_of_beq h.2, E.eq_of_beq h.1]
  | .mul a1 b1, .mul a2 b2, h => by
    simp only [E.beq, Bool.and_eq_true] at h
    rw [E.eq_of_beq h.2, E.eq_of_beq h.1]
  | .shr a1 k1, .shr a2 k2, h => by
    simp only [E.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [E.eq_of_beq h.2, h.1]
  | .low a1 k1, .low a2 k2, h => by
    simp only [E.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [E.eq_of_beq h.2, h.1]

theorem E.beq_iff (a b : E) : a.beq b = true ↔ a = b :=
  ⟨E.eq_of_beq, fun h => h ▸ E.beq_refl a⟩

instance : BEq E := ⟨E.beq⟩

instance : LawfulBEq E where
  eq_of_beq h := E.eq_of_beq h
  rfl := E.beq_refl _

instance : DecidableEq E := fun a b =>
  if h : a.beq b = true then isTrue (E.eq_of_beq h)
  else isFalse (fun heq => h ((E.beq_iff a b).mpr heq))

/-- Exact mathematical evaluation of an expression tree over `Int`. -/
def E.eval (ρ : Nat → Nat) : E → Int
  | .var i => (ρ i : Int)
  | .const c => (c : Int)
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .shr a k => (a.eval ρ) / ((2 ^ k : Nat) : Int)
  | .low a k => (a.eval ρ) % ((2 ^ k : Nat) : Int)

/-- Number of AST nodes in an expression tree (useful for cache keys and metrics). -/
def E.size : E → Nat
  | .var _ | .const _ => 1
  | .add a b | .sub a b | .mul a b => 1 + a.size + b.size
  | .shr a _ | .low a _ => 1 + a.size

/-- Algebra-preserving addition eliminating `.const 0`. -/
def E.mkAdd : E → E → E
  | .const 0, b => b
  | a, .const 0 => a
  | a, b => .add a b

/-- Algebra-preserving multiplication eliminating `0`/`1` and pushing constant scalars
onto the right factor of a product (`c * (a * b) ↦ a * (b * c)` for 64-bit pre-scaling). -/
def E.mkMul : E → E → E
  | .const 0, _ => .const 0
  | _, .const 0 => .const 0
  | .const 1, b => b
  | a, .const 1 => a
  | .const k, .mul a b => .mul a (.mul b (.const k))
  | .const k, e => .mul e (.const k)
  | a, b => .mul a b

theorem E.eval_mkAdd (ρ : Nat → Nat) (a b : E) :
    (E.mkAdd a b).eval ρ = a.eval ρ + b.eval ρ := by
  unfold E.mkAdd
  split <;> simp [E.eval]

theorem E.eval_mkMul (ρ : Nat → Nat) (a b : E) :
    (E.mkMul a b).eval ρ = a.eval ρ * b.eval ρ := by
  unfold E.mkMul
  split
  · simp [E.eval]
  · simp [E.eval]
  · simp [E.eval]
  · simp [E.eval]
  · simp only [E.eval]; grind
  · simp only [E.eval]; grind
  · simp [E.eval]

theorem E.eval_shr_add_low (ρ : Nat → Nat) (a : E) (k : Nat) :
    ((2 ^ k : Nat) : Int) * (E.shr a k).eval ρ + (E.low a k).eval ρ = a.eval ρ := by
  simp only [E.eval]
  have h := Int.emod_add_mul_ediv (a.eval ρ) ((2 ^ k : Nat) : Int)
  omega

end LeanQbe.T.Examples.FiatCrypto.Core
