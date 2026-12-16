module

public import WordLoop
import WordLoopExec

/-!
# Collatz in WordLoop, proved by running the program

1. **Specification**: `collatzReachesOne fuel n`.
2. **Program**: `collatzMod`, exporting `collatz_check(n, fuel)`.
3. **Verification** (`collatz_wp`): `collatz_check` terminates, and returns `1` only if `n`
   reaches `1` within `fuel` Collatz steps.
4. **Proof by execution** (`collatz_of_exec`): a run that returns `1` proves the specification.
   `word_exec` supplies the run, checked by the kernel; `word_exec!` supplies it through the Lean
   compiler.

Axioms: the kernel-checked run, `Module.sound` and `Program.exec_sound` use none. The WP proof of
this program uses `omega`, `bv_omega` and `simp`, which bring in `propext`, `Classical.choice` and
`Quot.sound`. `word_exec!` adds one axiom, stating what the compiled run returned.
-/

@[expose] public section

namespace WordLoop.Collatz

/-! ## Specification -/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `n` reaches `1` within `fuel` Collatz steps (false for `n = 0`). -/
def collatzReachesOne : (fuel n : Nat) → Prop
  | _, 1 => True
  | 0, _ => False
  | fuel + 1, n => n ≠ 0 ∧ collatzReachesOne fuel (collatzStep n)

theorem collatzReachesOne_succ {fuel n : Nat} (h1 : n ≠ 1) :
    collatzReachesOne (fuel + 1) n = (n ≠ 0 ∧ collatzReachesOne fuel (collatzStep n)) := by
  match n with
  | 0 => rfl
  | 1 => exact absurd rfl h1
  | _ + 2 => rfl

/-! ## Program -/

local notation "W" => type.word

section prog
variable (var : type → Type) (label : List type → Type) (fn : List type → type → Type)

/-- `is_even(x)`: nonzero iff `x` is even. -/
def isEvenBody (x : var W) : Body var label fn W :=
  .letin [] () (.const 0) fun c0 =>
  .letin [] () (.const 63) fun c63 =>
  .letin [W, W] (x, c63, ()) .shl fun lsb =>
  .letin [W, W] (lsb, c0, ()) .ceq fun even =>
  .ret even

/-- `collatz_check(n, fuel)`: `1` if `n` reaches `1` within `fuel` steps; `0` if it does not, or
if `3 * x + 1` would overflow. -/
def checkBody (isEven : fn [W] W) (n fuel : var W) : Body var label fn W :=
  .letin [] () (.const 0) fun c0 =>
  .letin [] () (.const 1) fun c1 =>
  .letin [] () (.const (-1)) fun m1 =>
  -- The largest `x` with `3 * x + 1 < 2 ^ 64`.
  .letin [] () (.const 6148914691236517204) fun xmax =>
  .loop (t_c := [W, W]) (t_b := []) (n, fuel, ())
    (fun continue_ _ (x, f, ()) =>
      .letin [W, W] (x, c1, ()) .ceq fun isOne =>
      .ifnz isOne (.ret c1) <|
      .letin [W, W] (x, c0, ()) .ceq fun isZero =>
      .ifnz isZero (.ret c0) <|
      .letin [W, W] (f, c0, ()) .ceq fun noFuel =>
      .ifnz noFuel (.ret c0) <|
      .letin [W, W] (f, m1, ()) .add fun f' =>
      .call isEven (x, ()) fun even =>
      .ifnz even
        (.letin [W, W] (x, c1, ()) .lshr fun x' =>
         .goto (t' := [W, W]) (x', f', ()) continue_)
        (.letin [W, W] (xmax, x, ()) .cult fun overflow =>
         .ifnz overflow (.ret c0) <|
         .letin [W, W] (x, x, ()) .add fun x2 =>
         .letin [W, W] (x2, x, ()) .add fun x3 =>
         .letin [W, W] (x3, c1, ()) .add fun x' =>
         .goto (t' := [W, W]) (x', f', ()) continue_))
    (fun _ => .unreach)

end prog

/-- The program: `is_even` is internal, `collatz_check` is exported. -/
def collatzMod : Program [W, W] W := fun var label fn =>
  .letfn [W] (fun (x, ()) => isEvenBody var label fn x) fun isEven =>
  .letfn [W, W] (fun (n, fuel, ()) => checkBody var label fn isEven n fuel) fun check =>
  .export_ (check, ())

theorem collatz_parametric : collatzMod.Parametric := by
  unfold Program.Parametric collatzMod isEvenBody checkBody
  sim_auto

/-! ## WP proof -/

theorem shl_63_eq_zero {x : BitVec 64} : x <<< (63 : BitVec 64) = 0 ↔ x.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change x.toNat * 2 ^ 63 % 2 ^ 64 = 0 ↔ _
  omega

theorem lshr64_one_toNat {x : BitVec 64} : (lshr64 x 1).toNat = x.toNat / 2 := by
  change x.toNat >>> 1 % 2 ^ 64 = _
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- `is_even` returns a nonzero word iff its argument is even. -/
def isEvenSpec : FnWp [W] W :=
  fun (x, ()) Q => ∀ r : BitVec 64, (r ≠ 0 ↔ x.toNat % 2 = 0) → Q r

/-- If `collatz_check` returns `1`, then `n` reaches `1` within `fuel` steps. -/
def checkSpec : FnWp [W, W] W :=
  fun (n, fuel, ()) Q => ∀ rc : BitVec 64, (rc = 1 → collatzReachesOne fuel.toNat n.toNat) → Q rc

theorem isEven_wp (x : BitVec 64) (Q : BitVec 64 → Prop) (hQ : isEvenSpec (x, ()) Q) :
    Body.Wp (isEvenBody type.Interp Pre FnWp x) Q := by
  unfold isEvenBody
  iterate 3 wp_let
  intro lsb hlsb
  obtain rfl := hlsb (by decide)
  wp_let
  exact .ret (hQ _ (flag_ne_zero.trans shl_63_eq_zero))

theorem check_wp (n fuel : BitVec 64) (Q : BitVec 64 → Prop) (hQ : checkSpec (n, fuel, ()) Q) :
    Body.Wp (checkBody type.Interp Pre FnWp isEvenSpec n fuel) Q := by
  unfold checkBody
  iterate 4 wp_let
  -- Invariant: the spec holds of the current `(x, f)`; measure: `f`. The break label is unused.
  refine .loop_measure (t_c := [W, W]) (fun k a => a.2.1.toNat = k ∧ checkSpec a Q)
    (fun _ => False) ⟨rfl, hQ⟩ ?_ (fun _ h => h.elim)
  clear hQ n fuel
  intro _ ⟨x, f, ⟨⟩⟩ ⟨rfl, hQ⟩
  have ret0 : Q 0 := hQ 0 (fun h => absurd h (by decide))
  dsimp only
  -- `x = 1`: return `1`.
  wp_let
  refine .ifnz (fun h => ?_) (fun hx1 => ?_)
  · obtain rfl := flag_ne_zero.mp h
    exact .ret (hQ 1 (fun _ => by simp [collatzReachesOne]))
  have hx1 : x.toNat ≠ 1 := by have := flag_eq_zero.mp hx1; bv_omega
  -- `x = 0` or `f = 0`: return `0`.
  wp_let
  refine .ifnz (fun _ => .ret ret0) (fun hx0 => ?_)
  have hx0 : x.toNat ≠ 0 := by have := flag_eq_zero.mp hx0; bv_omega
  wp_let
  refine .ifnz (fun _ => .ret ret0) (fun hf => ?_)
  have hf : (f + (-1)).toNat + 1 = f.toNat := by have := flag_eq_zero.mp hf; bv_omega
  wp_let
  -- One Collatz step to any `x'` re-establishes the invariant with one less fuel.
  have hstep (x' : BitVec 64) (hx' : x'.toNat = collatzStep x.toNat) :
      ∃ k, k < f.toNat ∧ (f + (-1)).toNat = k ∧ checkSpec (x', f + (-1), ()) Q := by
    refine ⟨_, by omega, rfl, fun rc hrc => hQ rc (fun h => ?_)⟩
    rw [← hf, collatzReachesOne_succ hx1, ← hx']
    exact ⟨hx0, hrc h⟩
  refine .call (Q' := fun r => r ≠ 0 ↔ x.toNat % 2 = 0) (fun _ hr => hr) (fun even heven => ?_)
  refine .ifnz (fun h => ?_) (fun h => ?_)
  · -- Even: halve.
    have heven : x.toNat % 2 = 0 := heven.mp h
    wp_let
    intro x' hx'
    obtain rfl := hx' (by decide)
    exact .goto (hstep (lshr64 x 1) (by rw [lshr64_one_toNat]; simp [collatzStep, heven]))
  · -- Odd: return `0` on overflow, else step to `3 * x + 1`.
    have hodd : x.toNat % 2 ≠ 0 := fun h' => heven.mpr h' h
    wp_let
    refine .ifnz (fun _ => .ret ret0) (fun hov => ?_)
    have hx' : (x + x + x + 1).toNat = 3 * x.toNat + 1 := by
      have := flag_eq_zero.mp hov
      bv_omega
    iterate 3 wp_let
    exact .goto (hstep (x + x + x + 1) (by rw [hx']; simp [collatzStep, hodd]))

theorem collatz_wp : collatzMod.Wp checkSpec :=
  ⟨isEvenSpec, fun (x, ()) Q h => isEven_wp x Q h,
   checkSpec, fun (n, fuel, ()) Q h => check_wp n fuel Q h,
   .cons (fun _ _ h => h) .nil⟩

/-! ## Proof by execution -/

/-- If a run on `(n, fuel)` returns `1`, then `n` reaches `1` within `fuel` steps. -/
theorem collatz_of_exec {n fuel : BitVec 64} (hrun : collatzMod.exec (n, fuel, ()) = .ok 1) :
    collatzReachesOne fuel.toNat n.toNat :=
  Program.exec_sound collatz_parametric collatz_wp (args := (n, fuel, ()))
    (Q := fun rc => rc = 1 → collatzReachesOne fuel.toNat n.toNat) (fun _ h => h) hrun rfl

/-- No run of `collatz_check` hits undefined behavior, whatever its arguments. -/
theorem collatz_ne_stuck (n fuel : BitVec 64) : collatzMod.exec (n, fuel, ()) ≠ .stuck :=
  Program.exec_ne_stuck collatz_parametric collatz_wp (args := (n, fuel, ()))
    (Q := fun _ => True) (fun _ _ => trivial)

/-- Every call to `collatz_check` terminates for sufficiently large fuel with a value satisfying
`checkSpec`. -/
theorem collatz_total (n fuel : BitVec 64) :
    ∃ v, (v = 1 → collatzReachesOne fuel.toNat n.toNat) ∧
      ∃ f₀, ∀ f, f₀ ≤ f → collatzMod.run f (n, fuel, ()) = .ok v :=
  Program.run_total collatz_parametric collatz_wp (args := (n, fuel, ()))
    (Q := fun rc => rc = 1 → collatzReachesOne fuel.toNat n.toNat) (fun _ h => h)

/-- For all sufficiently large loop fuel, `collatz_check` neither runs out of fuel nor gets
stuck. -/
theorem collatz_terminates (n fuel : BitVec 64) :
    ∃ f₀, ∀ f, f₀ ≤ f →
      collatzMod.run f (n, fuel, ()) ≠ .outOfFuel ∧
        collatzMod.run f (n, fuel, ()) ≠ .stuck :=
  Program.run_terminates collatz_parametric collatz_wp (args := (n, fuel, ()))
    (Q := fun _ => True) (fun _ _ => trivial)

/-- Fuel-free total evaluation of `collatz_check`. -/
def collatz_eval (n fuel : BitVec 64) : BitVec 64 :=
  Program.eval collatz_parametric collatz_wp (args := (n, fuel, ()))
    (Q := fun rc => rc = 1 → collatzReachesOne fuel.toNat n.toNat) (fun _ h => h)

theorem collatz_eval_sound (n fuel : BitVec 64) :
    collatz_eval n fuel = 1 → collatzReachesOne fuel.toNat n.toNat :=
  Program.eval_sound collatz_parametric collatz_wp (args := (n, fuel, ()))
    (Q := fun rc => rc = 1 → collatzReachesOne fuel.toNat n.toNat) (fun _ h => h)

/-- `27` reaches `1` (in 111 steps): the run is checked by the kernel. -/
theorem collatz_27 : collatzReachesOne 200 27 := by
  word_exec h := collatzMod (27, 200, ())
  exact collatz_of_exec h

set_option trustEvalAsAxioms true in
/-- `9780657630` reaches `1` (in 1132 steps): the run goes through the Lean compiler. -/
theorem collatz_9780657630 : collatzReachesOne 1200 9780657630 := by
  word_exec! h := collatzMod (9780657630, 1200, ())
  exact collatz_of_exec h

/-! ## What the tactics do and do not prove -/

/-- The hypothesis states what the run returned. With too little fuel that is `0`, from which
`collatz_of_exec` proves nothing. -/
example : True := by
  word_exec h := collatzMod (27, 50, ())
  guard_hyp h : collatzMod.exec (27, 50, ()) = .ok 0#64
  fail_if_success exact collatz_of_exec h
  trivial

/-- The arguments must be closed: there is nothing to run otherwise. -/
example (n : BitVec 64) : n = n := by
  fail_if_success word_exec h := collatzMod (n, 50, ())
  rfl

/-- The kernel-checked run depends on no axioms. -/
theorem collatzMod_exec_27 : collatzMod.exec (27, 200, ()) = .ok 1 := by
  word_exec h := collatzMod (27, 200, ())
  exact h

/-- info: 'WordLoop.Collatz.collatzMod_exec_27' does not depend on any axioms -/
#guard_msgs in
#print axioms collatzMod_exec_27

/--
info: 'WordLoop.Collatz.collatz_27' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms collatz_27

/--
info: 'WordLoop.Collatz.collatz_9780657630' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 collatz_9780657630._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms collatz_9780657630

end WordLoop.Collatz
