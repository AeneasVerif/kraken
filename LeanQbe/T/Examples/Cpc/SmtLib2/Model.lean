/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
import Init.Omega

/-!
# SMT-LIB 2.6 Models & Underspecified Division by Zero (`SmtLib2/Model.lean`)

Pure L0 specification of SMT-LIB 2.6 first-order models (`Model sig`), following
Ruling 5 of `final_cpc_phased_plan_fable.md`:

- A `Model sig` fixes:
  * an abstract real field carrier `R : Type` with `realField : RealField R`,
  * nonempty uninterpreted sort domains `U : Nat → Type`,
  * nonempty abstract datatype domains `D : Nat → Type`,
  * curried interpretations `sym` for every declared `FUN` symbol in `sig`,
  * uninterpreted division/modulo-by-zero functions `divZ`, `modZ : Int → Int`
    and `divR : R → R` (universally quantified in `Unsat`!).
- Integer `Model.intDiv` and `Model.intMod` agree with Boute Euclidean division
  (`Int.ediv` / `Int.emod`) on all nonzero divisors and delegate to `M.divZ` /
  `M.modZ` at `0` — completely computable and choice-free.
- Real `Model.realDiv` agrees with field division `a / b` on all nonzero divisors
  and delegates to `M.divR` at `0`.
- `Model.ratDefault` provides a concrete `Rat`-backed model for any signature,
  proving every signature has a model and witnessing that `(div a 0)`, `(mod a 0)`,
  and `(/ a 0.0)` are genuinely underspecified across models.
- Zero LeanQbe compiler imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.SmtLib2

/-- An SMT-LIB 2.6 first-order structure (model) for signature `sig`. -/
public structure Model (sig : Sig) : Type 1 where
  /-- Carrier type for `SmtSort.real`. -/
  R : Type
  /-- Ordered real field + floor axioms on `R`. -/
  realField : RealField R
  /-- Carrier types for uninterpreted sorts (`SmtSort.usort id`). -/
  U : Nat → Type
  /-- Every uninterpreted sort is nonempty. -/
  uNonempty : ∀ id, Nonempty (U id)
  /-- Carrier types for abstract datatype sorts (`SmtSort.dt id`, Phase 3). -/
  D : Nat → Type
  /-- Every datatype sort is nonempty. -/
  dNonempty : ∀ id, Nonempty (D id)
  /-- Curried interpretation of every declared `FUN` symbol in `sig`. -/
  sym : (i : Fin sig.funs.length) →
    FunVal R U D (sig.funs.get i).args (sig.funs.get i).ret
  /-- Uninterpreted value of integer `(div x 0)`. -/
  divZ : Int → Int
  /-- Uninterpreted value of integer `(mod x 0)`. -/
  modZ : Int → Int
  /-- Uninterpreted value of real `(/ x 0.0)`. -/
  divR : R → R

namespace Model

public instance instRealField {sig : Sig} (M : Model sig) : RealField M.R :=
  M.realField

/-- Value domain of sort `σ` in model `M`. -/
public abbrev Val {sig : Sig} (M : Model sig) (σ : SmtSort) : Type :=
  Value M.R M.U M.D σ

/-- Curried function value type for `f : FunSig` in model `M`. -/
public abbrev Fun {sig : Sig} (M : Model sig) (f : FunSig) : Type :=
  FunVal M.R M.U M.D f.args f.ret

/-- Heterogeneous argument tuple type for `dom : List SmtSort` in model `M`. -/
public abbrev Args {sig : Sig} (M : Model sig) (dom : List SmtSort) : Type :=
  ArgsVal M.R M.U M.D dom

/-- Every sort denotes a nonempty domain in every model `M`. -/
public theorem valNonempty {sig : Sig} (M : Model sig) (σ : SmtSort) : Nonempty (M.Val σ) :=
  @Value.nonempty M.R M.realField M.U M.D M.uNonempty M.dNonempty σ

/-- Classical default inhabitant of `M.Val σ` (via `Classical.choice`). -/
@[expose] public noncomputable def defaultVal {sig : Sig} (M : Model sig) (σ : SmtSort) :
    M.Val σ :=
  Classical.choice (M.valNonempty σ)

/-- Apply declared function symbol `i` in model `M` to matching argument tuple `args`. -/
@[expose] public def symApply {sig : Sig} (M : Model sig)
    (i : Fin sig.funs.length) (args : M.Args (sig.funs.get i).args) :
    M.Val (sig.funs.get i).ret :=
  FunVal.apply (M.sym i) args

/-! ### Model-dependent SMT-LIB 2.6 division and modulo -/

/-- SMT-LIB 2.6 integer division `(div a b)`: Boute Euclidean quotient for `b ≠ 0`,
uninterpreted `M.divZ a` for `b = 0`. Computable and choice-free. -/
@[expose] public def intDiv {sig : Sig} (M : Model sig) (a b : Int) : Int :=
  if b = 0 then M.divZ a else Int.ediv a b

/-- SMT-LIB 2.6 integer modulo `(mod a b)`: Boute Euclidean remainder for `b ≠ 0`,
uninterpreted `M.modZ a` for `b = 0`. Computable and choice-free. -/
@[expose] public def intMod {sig : Sig} (M : Model sig) (a b : Int) : Int :=
  if b = 0 then M.modZ a else Int.emod a b

/-- SMT-LIB 2.6 real division `(/ a b)`: field quotient `a / b` for `b ≠ 0`,
uninterpreted `M.divR a` for `b = 0`. -/
@[expose] public noncomputable def realDiv {sig : Sig} (M : Model sig) (a b : M.R) : M.R :=
  letI : RealField M.R := M.realField
  @ite M.R (b = 0) (Classical.propDecidable _) (M.divR a) (a / b)

/-! ### Model update combinators -/

/-- Replace the uninterpreted `(div x 0)` function in `M`. -/
@[expose] public def withDivZ {sig : Sig} (M : Model sig) (f : Int → Int) : Model sig :=
  { M with divZ := f }

/-- Replace the uninterpreted `(mod x 0)` function in `M`. -/
@[expose] public def withModZ {sig : Sig} (M : Model sig) (f : Int → Int) : Model sig :=
  { M with modZ := f }

/-- Replace the uninterpreted `(/ x 0.0)` function in `M`. -/
@[expose] public def withDivR {sig : Sig} (M : Model sig) (f : M.R → M.R) : Model sig :=
  { M with divR := f }

/-- Replace the interpretation of function symbols in `M`. -/
@[expose] public def withSym {sig : Sig} (M : Model sig)
    (s : (i : Fin sig.funs.length) →
      FunVal M.R M.U M.D (sig.funs.get i).args (sig.funs.get i).ret) :
    Model sig :=
  { M with sym := s }

/-! ### Concrete `Rat`-backed model constructor -/

/-- Canonical computable `Rat`-backed model for any signature `sig`, parameterized by the
division/modulo-by-zero interpretations `divZ`, `modZ`, `divR`. -/
@[expose] public noncomputable def ratDefault (sig : Sig)
    (divZ : Int → Int := fun _ => 0)
    (modZ : Int → Int := fun _ => 0)
    (divR : Rat → Rat := fun _ => 0) : Model sig where
  R := Rat
  realField := instRealFieldRat
  U := fun _ => PUnit
  uNonempty := fun _ => ⟨PUnit.unit⟩
  D := fun _ => PUnit
  dNonempty := fun _ => ⟨PUnit.unit⟩
  sym := fun i =>
    FunVal.const (sig.funs.get i).args
      (Value.defaultOf Rat (fun _ => PUnit) (fun _ => PUnit)
        (fun _ => PUnit.unit) (fun _ => PUnit.unit) (sig.funs.get i).ret)
  divZ := divZ
  modZ := modZ
  divR := divR

/-- Every signature admits at least one model (witnessed by `ratDefault`). -/
public theorem nonempty (sig : Sig) : Nonempty (Model sig) :=
  ⟨ratDefault sig⟩

/-! ### Integer division/modulo specification (Boute Euclidean) -/

public theorem intDiv_zero {sig : Sig} (M : Model sig) (a : Int) :
    M.intDiv a 0 = M.divZ a := by
  simp [intDiv]

public theorem intMod_zero {sig : Sig} (M : Model sig) (a : Int) :
    M.intMod a 0 = M.modZ a := by
  simp [intMod]

public theorem intDiv_of_ne_zero {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    M.intDiv a b = Int.ediv a b := by
  simp [intDiv, hb]

public theorem intMod_of_ne_zero {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    M.intMod a b = Int.emod a b := by
  simp [intMod, hb]

/-- SMT-LIB 2.6 Boute Euclidean division equation: `b * (a div b) + (a mod b) = a` for `b ≠ 0`. -/
public theorem intDiv_mod_spec {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    b * M.intDiv a b + M.intMod a b = a := by
  rw [intDiv_of_ne_zero M a hb, intMod_of_ne_zero M a hb]
  exact Int.mul_ediv_add_emod a b

/-- SMT-LIB 2.6 Boute Euclidean remainder lower bound: `0 ≤ a mod b` for `b ≠ 0`. -/
public theorem intMod_nonneg {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    0 ≤ M.intMod a b := by
  rw [intMod_of_ne_zero M a hb]
  exact Int.emod_nonneg a hb

/-- SMT-LIB 2.6 Boute Euclidean remainder upper bound: `a mod b < |b|` for `b ≠ 0`. -/
public theorem intMod_lt_natAbs {sig : Sig} (M : Model sig) (a : Int) {b : Int} (hb : b ≠ 0) :
    M.intMod a b < (b.natAbs : Int) := by
  rw [intMod_of_ne_zero M a hb]
  exact Int.emod_lt a hb

/-- Uniqueness of the Boute Euclidean quotient and remainder for `b ≠ 0`. -/
public theorem intDiv_mod_unique {sig : Sig} (M : Model sig) {a b q r : Int}
    (hb : b ≠ 0) (heq : b * q + r = a) (hlo : 0 ≤ r) (hhi : r < (b.natAbs : Int)) :
    q = M.intDiv a b ∧ r = M.intMod a b := by
  have hspec := M.intDiv_mod_spec a hb
  have hlo' := M.intMod_nonneg a hb
  have hhi' := M.intMod_lt_natAbs a hb
  have hdiff : b * (q - M.intDiv a b) = M.intMod a b - r := by
    rw [Int.mul_sub]
    omega
  have hlt : (M.intMod a b - r).natAbs < b.natAbs := by omega
  have hmul : b.natAbs * (q - M.intDiv a b).natAbs = (M.intMod a b - r).natAbs := by
    rw [← Int.natAbs_mul, hdiff]
  have hq0 : (q - M.intDiv a b).natAbs = 0 := by
    by_cases hne : (q - M.intDiv a b).natAbs = 0
    · exact hne
    · have hge : 1 ≤ (q - M.intDiv a b).natAbs := Nat.pos_of_ne_zero hne
      have hge' : b.natAbs * 1 ≤ b.natAbs * (q - M.intDiv a b).natAbs :=
        Nat.mul_le_mul_left b.natAbs hge
      rw [Nat.mul_one, hmul] at hge'
      omega
  have hq : q = M.intDiv a b := by omega
  have hr : r = M.intMod a b := by rw [hq] at heq; omega
  exact ⟨hq, hr⟩

/-! ### Real division specification -/

public theorem realDiv_zero {sig : Sig} (M : Model sig) (a : M.R) :
    letI : RealField M.R := M.realField
    M.realDiv a 0 = M.divR a := by
  letI : RealField M.R := M.realField
  simp [realDiv]

public theorem realDiv_of_ne_zero {sig : Sig} (M : Model sig) (a : M.R) {b : M.R}
    (hb : letI : RealField M.R := M.realField; b ≠ 0) :
    letI : RealField M.R := M.realField
    M.realDiv a b = a / b := by
  letI : RealField M.R := M.realField
  simp [realDiv, hb]

public theorem realDiv_mul_cancel {sig : Sig} (M : Model sig) (a : M.R) {b : M.R}
    (hb : letI : RealField M.R := M.realField; b ≠ 0) :
    letI : RealField M.R := M.realField
    M.realDiv a b * b = a := by
  letI : RealField M.R := M.realField
  rw [M.realDiv_of_ne_zero a hb]
  exact Lean.Grind.Field.div_mul_cancel hb

public theorem mul_realDiv_cancel {sig : Sig} (M : Model sig) (a : M.R) {b : M.R}
    (hb : letI : RealField M.R := M.realField; b ≠ 0) :
    letI : RealField M.R := M.realField
    M.realDiv (a * b) b = a := by
  letI : RealField M.R := M.realField
  rw [M.realDiv_of_ne_zero (a * b) hb, Lean.Grind.Field.div_eq_mul_inv,
      Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel hb,
      Lean.Grind.Semiring.mul_one]

/-! ### Underspecification witnesses (division/modulo by zero are not pinned!) -/

/-- `(div a 0)` is genuinely uninterpreted across models of `sig`. -/
public theorem intDiv_zero_underspecified (sig : Sig) (a : Int) :
    ∃ M₁ M₂ : Model sig, M₁.intDiv a 0 ≠ M₂.intDiv a 0 :=
  ⟨ratDefault sig (divZ := fun _ => 0), ratDefault sig (divZ := fun _ => 1), by
    simp [intDiv, ratDefault]⟩

/-- `(mod a 0)` is genuinely uninterpreted across models of `sig`. -/
public theorem intMod_zero_underspecified (sig : Sig) (a : Int) :
    ∃ M₁ M₂ : Model sig, M₁.intMod a 0 ≠ M₂.intMod a 0 :=
  ⟨ratDefault sig (modZ := fun _ => 0), ratDefault sig (modZ := fun _ => 1), by
    simp [intMod, ratDefault]⟩

/-- `(/ a 0.0)` is genuinely uninterpreted across `Rat` models of `sig`. -/
public theorem realDiv_zero_underspecified (sig : Sig) (a : Rat) :
    (ratDefault sig (divR := fun _ => 0)).realDiv a 0 ≠
    (ratDefault sig (divR := fun _ => 1)).realDiv a 0 := by
  have h0 : (ratDefault sig (divR := fun _ => 0)).realDiv a 0 = (0 : Rat) :=
    realDiv_zero (ratDefault sig (divR := fun _ => 0)) a
  have h1 : (ratDefault sig (divR := fun _ => 1)).realDiv a 0 = (1 : Rat) :=
    realDiv_zero (ratDefault sig (divR := fun _ => 1)) a
  rw [h0, h1]
  exact Lean.Grind.Field.zero_ne_one (α := Rat)

end Model

/-! ## Model-Theoretic Satisfiability, Validity, and Unsatisfiability -/

/-- A semantic formula `P : Model sig → Prop` is satisfiable iff some model satisfies it. -/
@[expose] public def Sat (sig : Sig) (P : Model sig → Prop) : Prop :=
  ∃ M : Model sig, P M

/-- A semantic formula `P : Model sig → Prop` is valid iff every model satisfies it. -/
@[expose] public def Valid (sig : Sig) (P : Model sig → Prop) : Prop :=
  ∀ M : Model sig, P M

/-- A semantic formula `P : Model sig → Prop` is unsatisfiable iff no model satisfies it. -/
@[expose] public def Unsat (sig : Sig) (P : Model sig → Prop) : Prop :=
  ∀ M : Model sig, ¬ P M

public theorem unsat_iff_not_sat {sig : Sig} {P : Model sig → Prop} :
    Unsat sig P ↔ ¬ Sat sig P := by
  simp [Unsat, Sat]

public theorem valid_iff_unsat_not {sig : Sig} {P : Model sig → Prop} :
    Valid sig P ↔ Unsat sig (fun M => ¬ P M) := by
  constructor
  · intro h M hnp; exact hnp (h M)
  · intro h M; exact Classical.byContradiction (h M)

end LeanQbe.T.Examples.Cpc.SmtLib2
